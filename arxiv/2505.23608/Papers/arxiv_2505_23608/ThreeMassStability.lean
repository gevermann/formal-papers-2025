module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Peichl, Matěj Kuře, Wim Michiels,
   Tomáš Vyhlídal, "Integrated design of system structure and delayed resonator towards
   efficient non-collocated vibration absorption", arXiv:2505.23608 (v1),
   https://arxiv.org/abs/2505.23608v1, DOI: https://doi.org/10.1016/j.jsv.2025.119101. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23608.Defs
public import Papers.arxiv_2505_23608.DelayedResonator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Constructive Three-Mass Non-Collocated Delayed Resonator Stability

Constructive feasibility and Lyapunov-certified exponential stability margin for a physically
positive three-mass non-collocated delayed-resonator setup (`d = 3`, absorber on mass `p = 0`,
target mass `s = 1`, harmonic excitation frequency `ω = 1`), formalized under standard Lean
axioms.

We construct explicit rational structural parameters `(feasibleThreeMassChain,
feasibleThreeMassResonator)` satisfying strict physical positivity and absorber mass budget
constraints, evaluate the Newtonian action-reaction synthesis transfer target
`drTransferQActionReaction` and canonical minimum-nonnegative-delay pair `drMinDelayPair` in
closed form, prove existence of a real characteristic root in `[-2, 0]`, and certify via an
exact `1 / 256`-scaled upper-triangular Cholesky factor `lyapFactor` and strict diagonal
dominance that every characteristic root `z : ℂ` satisfies `z.re ≤ -1 / 50`.

## Main declarations

- `Papers.arxiv_2505_23608.feasibleThreeMassChain`, `feasibleThreeMassResonator`,
  `feasibleThreeMassOmega`, `feasibleGain`: physically positive 3-mass non-collocated setup and
  synthesized feedback gain.
- `Papers.arxiv_2505_23608.feasibleThreeMass_drTransferQActionReaction`,
  `feasibleThreeMass_norm_drTransferQActionReaction`,
  `feasibleThreeMass_drMinDelayPair_fst`, `feasibleThreeMass_drMinDelayPair_snd_bounds`:
  exact synthesis target, Pythagorean norm, feedback gain, and strictly positive sub-millisecond
  delay bounds `0 < τ₀ < 1 / 1000`.
- `Papers.arxiv_2505_23608.feasibleM0`, `feasibleM1`: reduced `8 × 8` state-space matrices of
  the coupled 3-mass chain and delayed resonator under Newtonian action-reaction coupling.
- `Papers.arxiv_2505_23608.feasible_exists_charRoot`: existence of a real characteristic root
  in `[-2, 0]`.
- `Papers.arxiv_2505_23608.lyapFactor`, `feasible_charRoot_re_le`,
  `feasibleThreeMass_spectralAbscissa_le`: rational Cholesky Lyapunov certificate proving the
  uniform strict spectral margin `z.re ≤ -1 / 50` and bounded negative spectral abscissa.

## Source correspondence

- `main_revised.tex` lines 616–722 (`eq:stability-overline-x-vector`–
  `eq:stability:spectral-abscissa`): state-space delay differential equations, characteristic
  quasipolynomial determinant, and spectral abscissa stability criterion.
- `main_revised.tex` lines 784–845 (`section:composed-structural-optimization`,
  `eq:constraint-abscissa-stable`, `mini:multiobject-minimisation-problem-transformed`):
  joint feasibility of physical positivity, mass limits, exact delayed-resonator synthesis at
  minimum nonnegative delay, and strict negative spectral abscissa margin `α ≤ ξ_α < 0`.
- `main_revised.tex` lines 859–866 (`section:case-study-experimental`): three-mass
  non-collocated configuration (`d = 3`, attachment on first mass, suppression of middle mass).
-/

public section

namespace Papers.arxiv_2505_23608

open scoped Matrix ComplexConjugate

/-! ### Concrete 3-Mass Non-Collocated Setup and Physical Feasibility -/

/-- Physically positive 3-mass chain with masses `(8, 6, 6)`, link dampings `(1/2, 1/2, 10, 10)`,
and link stiffnesses `(7, 4, 8, 8)`. -/
noncomputable def feasibleThreeMassChain : MassSpringChain 3 where
  mass := ![8, 6, 6]
  damping := ![1 / 2, 1 / 2, 10, 10]
  stiffness := ![7, 4, 8, 8]

/-- Unfolding identity for `feasibleThreeMassChain`. -/
theorem feasibleThreeMassChain_def :
    feasibleThreeMassChain =
      { mass := ![8, 6, 6]
        damping := ![1 / 2, 1 / 2, 10, 10]
        stiffness := ![7, 4, 8, 8] } := by
  rfl

/-- Physically positive delayed resonator with absorber mass `100019996 / 25049999`, link damping
`1`, and link stiffness `1 / 2`. -/
noncomputable def feasibleThreeMassResonator : DelayedResonator where
  mass := 100019996 / 25049999
  damping := 1
  stiffness := 1 / 2

/-- Unfolding identity for `feasibleThreeMassResonator`. -/
theorem feasibleThreeMassResonator_def :
    feasibleThreeMassResonator =
      { mass := 100019996 / 25049999
        damping := 1
        stiffness := 1 / 2 } := by
  rfl

/-- Harmonic excitation frequency `ω = 1` of the constructive 3-mass configuration. -/
noncomputable def feasibleThreeMassOmega : ℝ := 1

/-- Simplification lemma for `feasibleThreeMassOmega`. -/
@[simp]
theorem feasibleThreeMassOmega_eq : feasibleThreeMassOmega = 1 := by
  rfl

/-- Synthesized negative-branch feedback gain `g₀ = -17307693 / 3853846` for the 3-mass setup. -/
noncomputable def feasibleGain : ℝ := -17307693 / 3853846

/-- Unfolding identity for `feasibleGain`. -/
theorem feasibleGain_def : feasibleGain = -17307693 / 3853846 := by
  rfl

/-- Strict physical positivity of all masses, dampings, and stiffnesses in
`feasibleThreeMassChain`. -/
theorem feasibleThreeMassChain_isPhysicallyPositive :
    feasibleThreeMassChain.IsPhysicallyPositive := by
  rw [MassSpringChain.isPhysicallyPositive_iff]
  refine ⟨fun i ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · fin_cases i <;> norm_num [feasibleThreeMassChain]
  · fin_cases ℓ <;> norm_num [feasibleThreeMassChain]
  · fin_cases ℓ <;> norm_num [feasibleThreeMassChain]

/-- Strict physical positivity of mass, damping, and stiffness in
`feasibleThreeMassResonator`. -/
theorem feasibleThreeMassResonator_isPhysicallyPositive :
    feasibleThreeMassResonator.IsPhysicallyPositive := by
  rw [DelayedResonator.isPhysicallyPositive_iff]
  norm_num [feasibleThreeMassResonator]

/-- The absorber mass does not exceed one fifth of the total primary chain mass, and is strictly
smaller than the attachment mass `m₀`. -/
theorem feasibleThreeMass_mass_budget :
    5 * feasibleThreeMassResonator.mass ≤
        feasibleThreeMassChain.mass 0 + feasibleThreeMassChain.mass 1 +
          feasibleThreeMassChain.mass 2 ∧
      feasibleThreeMassResonator.mass < feasibleThreeMassChain.mass 0 := by
  norm_num [feasibleThreeMassResonator, feasibleThreeMassChain]

/-! ### Closed-Form Synthesis Evaluation and Sub-Millisecond Positive Delay Bound -/

/-- Exact attachment receptance `e_{r,0}ᵀ A_R(1)⁻¹ D_a = 3 / 10 - (1 / 10) i` for
`feasibleThreeMassChain` with `p = 0`, `s = 1`, and `ω = 1`. -/
theorem feasibleThreeMass_absorberAttachmentReceptance :
    feasibleThreeMassChain.absorberAttachmentReceptance 0 1 feasibleThreeMassOmega =
      (3 / 10 : ℂ) - (1 / 10 : ℂ) * Complex.I := by
  have hDSM : feasibleThreeMassChain.resonatingDSM 1 feasibleThreeMassOmega =
      Matrix.of fun _ _ : Fin 1 ↦ (3 : ℂ) + Complex.I := by
    ext i j
    fin_cases i
    fin_cases j
    rw [MassSpringChain.resonatingDSM_apply, Matrix.of_apply, feasibleThreeMassOmega_eq,
      MassSpringChain.dynamicStiffness_apply]
    apply Complex.ext <;>
      norm_num [feasibleThreeMassChain, chainTridiagonal_apply]
  have hInv : (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℂ) + Complex.I)⁻¹ =
      Matrix.of fun _ _ : Fin 1 ↦ (3 / 10 : ℂ) - (1 / 10 : ℂ) * Complex.I := by
    have hdet : (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℂ) + Complex.I).det = (3 : ℂ) + Complex.I := by
      simp [Matrix.det_unique]
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.inv_def, hdet, Matrix.adjugate_fin_one]
    apply Complex.ext <;>
      norm_num [Matrix.smul_apply, Matrix.one_apply, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
  rw [MassSpringChain.absorberAttachmentReceptance_def, hDSM, hInv]
  simp [dotProduct, Matrix.mulVec]

/-- Closed-form Newtonian action-reaction synthesis target
`Q = -224999991 / 50099998 + (45000 / 25049999) i` for the 3-mass configuration. -/
theorem feasibleThreeMass_drTransferQActionReaction :
    drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
        feasibleThreeMassOmega =
      (-224999991 / 50099998 : ℂ) + (45000 / 25049999 : ℂ) * Complex.I := by
  rw [drTransferQActionReaction_def, feasibleThreeMass_absorberAttachmentReceptance,
    feasibleThreeMassOmega_eq, feasibleThreeMassResonator_def]
  apply Complex.ext <;>
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- Exact rational Euclidean norm `‖Q‖ = 17307693 / 3853846` via the `(5000, 1)` Pythagorean
triple. -/
theorem feasibleThreeMass_norm_drTransferQActionReaction :
    ‖drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
        feasibleThreeMassOmega‖ = 17307693 / 3853846 := by
  set Q := drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
    feasibleThreeMassOmega
  have hQ : Q = (-224999991 / 50099998 : ℂ) + (45000 / 25049999 : ℂ) * Complex.I :=
    feasibleThreeMass_drTransferQActionReaction
  have hsq : ‖Q‖ ^ 2 = (17307693 / 3853846 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hQ]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg Q) (by positivity)).mp hsq

/-- Second-quadrant argument bounds `π / 2 < arg Q < π` (in particular `0 < arg Q < π`) for the
3-mass synthesis target. -/
theorem feasibleThreeMass_arg_bounds :
    let Q := drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
      feasibleThreeMassOmega
    Real.pi / 2 < Complex.arg Q ∧ Complex.arg Q < Real.pi := by
  intro Q
  have hQ : Q = (-224999991 / 50099998 : ℂ) + (45000 / 25049999 : ℂ) * Complex.I :=
    feasibleThreeMass_drTransferQActionReaction
  have hre : Q.re < 0 := by rw [hQ]; norm_num
  have him : 0 < Q.im := by rw [hQ]; norm_num
  refine ⟨lt_of_not_ge fun hle ↦ ?_, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  rcases Complex.arg_le_pi_div_two_iff.mp hle with hre_nonneg | him_neg
  · linarith
  · linarith

/-- The canonical minimum-nonnegative-delay feedback gain equals `feasibleGain`. -/
theorem feasibleThreeMass_drMinDelayPair_fst :
    (drMinDelayPair
      (drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
        feasibleThreeMassOmega)
      feasibleThreeMassOmega).1 = feasibleGain := by
  set Q := drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
    feasibleThreeMassOmega
  obtain ⟨hgt, _⟩ := feasibleThreeMass_arg_bounds
  have harg_pos : 0 < Complex.arg Q := lt_trans (by positivity [Real.pi_pos]) hgt
  have hnorm : ‖Q‖ = 17307693 / 3853846 := feasibleThreeMass_norm_drTransferQActionReaction
  rw [drMinDelayPair_def, ite_eq_left_iff.mpr fun h ↦ absurd harg_pos h, drGainMinus_apply,
    hnorm, feasibleGain_def]
  ring

private theorem sin_one_div_1000_gt : (10000 / 25000001 : ℝ) < Real.sin (1 / 1000) := by
  let r : ℝ := 1 / 1000
  let z : ℂ := (r : ℂ) * Complex.I
  have hz_norm : ‖z‖ = r := by
    simp [z, r]
  have hbound : ‖Complex.exp z - 1 - z‖ ≤ r ^ 2 := by
    rw [← hz_norm]
    exact Complex.norm_exp_sub_one_sub_id_le (by rw [hz_norm]; norm_num [r])
  have him_eq : (Complex.exp z - 1 - z).im = Real.sin r - r := by
    have hexp : Complex.exp z = (Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I :=
      Complex.exp_ofReal_mul_I r
    have hz_im : z.im = r := by simp [z]
    rw [hexp]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.one_im, hz_im]
    ring
  have habs : |Real.sin r - r| ≤ r ^ 2 := by
    rw [← him_eq]
    exact le_trans (Complex.abs_im_le_norm _) hbound
  have hlo := (abs_le.mp habs).1
  norm_num [r] at hlo ⊢
  linarith

/-- The canonical minimum nonnegative delay `τ₀` of the 3-mass setup is strictly positive and
strictly below `1 / 1000`. -/
theorem feasibleThreeMass_drMinDelayPair_snd_bounds :
    let τ₀ := (drMinDelayPair
      (drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
        feasibleThreeMassOmega)
      feasibleThreeMassOmega).2
    0 < τ₀ ∧ τ₀ < 1 / 1000 := by
  intro τ₀
  set Q := drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
    feasibleThreeMassOmega
  obtain ⟨hgt, hlt_pi⟩ := feasibleThreeMass_arg_bounds
  have harg_pos : 0 < Complex.arg Q := lt_trans (by positivity [Real.pi_pos]) hgt
  have hQ : Q = (-224999991 / 50099998 : ℂ) + (45000 / 25049999 : ℂ) * Complex.I :=
    feasibleThreeMass_drTransferQActionReaction
  have hnorm : ‖Q‖ = 17307693 / 3853846 := feasibleThreeMass_norm_drTransferQActionReaction
  have hτ_eq : τ₀ = Real.pi - Complex.arg Q := by
    change (drMinDelayPair Q feasibleThreeMassOmega).2 = Real.pi - Complex.arg Q
    rw [drMinDelayPair_def, ite_eq_left_iff.mpr fun h ↦ absurd harg_pos h,
      drDelayMinus_def, feasibleThreeMassOmega_eq]
    simp
  have hτ_pos : 0 < τ₀ := by linarith
  have hτ_lt_half_pi : τ₀ < Real.pi / 2 := by linarith
  have hsin_τ : Real.sin τ₀ = 10000 / 25000001 := by
    rw [hτ_eq, Real.sin_pi_sub, Complex.sin_arg, hnorm, hQ]
    norm_num
  refine ⟨hτ_pos, lt_of_not_ge fun hge ↦ ?_⟩
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hmem1 : (1 / 1000 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hmem2 : τ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, hτ_lt_half_pi.le⟩
  have hsin_le : Real.sin (1 / 1000) ≤ Real.sin τ₀ :=
    Real.strictMonoOn_sin.monotoneOn hmem1 hmem2 hge
  linarith [sin_one_div_1000_gt]

/-! ### Reduced 8×8 Action-Reaction Closed-Loop State-Space Matrices -/

/-- Instantaneous `8 × 8` state-space matrix `M₀` of the coupled 3-mass chain and delayed
resonator in coordinates `(x₀, x₁, x₂, x'₀, x'₁, x'₂, x_a, x'_a)` under Newtonian
action-reaction coupling at `p = 0`. -/
noncomputable def feasibleM0 : Matrix (Fin 8) (Fin 8) ℝ :=
  let P := feasibleThreeMassChain
  let R := feasibleThreeMassResonator
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 3 then 1 else 0
    | 1 => if j.val = 4 then 1 else 0
    | 2 => if j.val = 5 then 1 else 0
    | 3 =>
      match j.val with
      | 0 => -(P.stiffness 0 + P.stiffness 1 + R.stiffness) / P.mass 0
      | 1 => P.stiffness 1 / P.mass 0
      | 3 => -(P.damping 0 + P.damping 1 + R.damping) / P.mass 0
      | 4 => P.damping 1 / P.mass 0
      | 6 => R.stiffness / P.mass 0
      | 7 => R.damping / P.mass 0
      | _ => 0
    | 4 =>
      match j.val with
      | 0 => P.stiffness 1 / P.mass 1
      | 1 => -(P.stiffness 1 + P.stiffness 2) / P.mass 1
      | 2 => P.stiffness 2 / P.mass 1
      | 3 => P.damping 1 / P.mass 1
      | 4 => -(P.damping 1 + P.damping 2) / P.mass 1
      | 5 => P.damping 2 / P.mass 1
      | _ => 0
    | 5 =>
      match j.val with
      | 1 => P.stiffness 2 / P.mass 2
      | 2 => -(P.stiffness 2 + P.stiffness 3) / P.mass 2
      | 4 => P.damping 2 / P.mass 2
      | 5 => -(P.damping 2 + P.damping 3) / P.mass 2
      | _ => 0
    | 6 => if j.val = 7 then 1 else 0
    | 7 =>
      match j.val with
      | 0 => R.stiffness / R.mass
      | 3 => R.damping / R.mass
      | 6 => -R.stiffness / R.mass
      | 7 => -R.damping / R.mass
      | _ => 0
    | _ => 0

/-- Delayed `8 × 8` state-space feedback matrix `M₁` of the coupled 3-mass chain and delayed
resonator at synthesized gain `feasibleGain`. -/
noncomputable def feasibleM1 : Matrix (Fin 8) (Fin 8) ℝ :=
  let P := feasibleThreeMassChain
  let R := feasibleThreeMassResonator
  Matrix.of fun i j ↦
    match i.val with
    | 3 => if j.val = 6 then -feasibleGain / P.mass 0 else 0
    | 7 => if j.val = 6 then feasibleGain / R.mass else 0
    | _ => 0

/-- Unfolding identity for `feasibleM0`. -/
theorem feasibleM0_def :
    feasibleM0 =
      let P := feasibleThreeMassChain
      let R := feasibleThreeMassResonator
      Matrix.of fun i j ↦
        match i.val with
        | 0 => if j.val = 3 then 1 else 0
        | 1 => if j.val = 4 then 1 else 0
        | 2 => if j.val = 5 then 1 else 0
        | 3 =>
          match j.val with
          | 0 => -(P.stiffness 0 + P.stiffness 1 + R.stiffness) / P.mass 0
          | 1 => P.stiffness 1 / P.mass 0
          | 3 => -(P.damping 0 + P.damping 1 + R.damping) / P.mass 0
          | 4 => P.damping 1 / P.mass 0
          | 6 => R.stiffness / P.mass 0
          | 7 => R.damping / P.mass 0
          | _ => 0
        | 4 =>
          match j.val with
          | 0 => P.stiffness 1 / P.mass 1
          | 1 => -(P.stiffness 1 + P.stiffness 2) / P.mass 1
          | 2 => P.stiffness 2 / P.mass 1
          | 3 => P.damping 1 / P.mass 1
          | 4 => -(P.damping 1 + P.damping 2) / P.mass 1
          | 5 => P.damping 2 / P.mass 1
          | _ => 0
        | 5 =>
          match j.val with
          | 1 => P.stiffness 2 / P.mass 2
          | 2 => -(P.stiffness 2 + P.stiffness 3) / P.mass 2
          | 4 => P.damping 2 / P.mass 2
          | 5 => -(P.damping 2 + P.damping 3) / P.mass 2
          | _ => 0
        | 6 => if j.val = 7 then 1 else 0
        | 7 =>
          match j.val with
          | 0 => R.stiffness / R.mass
          | 3 => R.damping / R.mass
          | 6 => -R.stiffness / R.mass
          | 7 => -R.damping / R.mass
          | _ => 0
        | _ => 0 := by rfl

/-- Unfolding identity for `feasibleM1`. -/
theorem feasibleM1_def :
    feasibleM1 =
      let P := feasibleThreeMassChain
      let R := feasibleThreeMassResonator
      Matrix.of fun i j ↦
        match i.val with
        | 3 => if j.val = 6 then -feasibleGain / P.mass 0 else 0
        | 7 => if j.val = 6 then feasibleGain / R.mass else 0
        | _ => 0 := by rfl

/-! ### Exact Integer-Scaled Linear Algebra Kernel -/

private def idx8 : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

private def intAbs (x : ℤ) : ℤ :=
  if x < 0 then -x else x

private theorem cast_intAbs (x : ℤ) : ((intAbs x : ℤ) : ℝ) = |(x : ℝ)| := by
  unfold intAbs
  split_ifs with h
  · push_cast; exact (abs_of_neg (Int.cast_lt_zero.mpr h)).symm
  · exact (abs_of_nonneg (by exact_mod_cast not_lt.mp h)).symm

private def intMul (A B : Fin 8 → Fin 8 → ℤ) (i j : Fin 8) : ℤ :=
  idx8.foldr (fun k acc ↦ A i k * B k j + acc) 0

private def intDiagMulLeft (d : Fin 8 → ℤ) (A : Fin 8 → Fin 8 → ℤ) (i j : Fin 8) : ℤ :=
  d i * A i j

private def intDiagMulRight (A : Fin 8 → Fin 8 → ℤ) (d : Fin 8 → ℤ) (i j : Fin 8) : ℤ :=
  A i j * d j

private noncomputable def toRealMat (A : Fin 8 → Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ (A i j : ℝ)

private theorem toRealMat_add (A B : Fin 8 → Fin 8 → ℤ) :
    toRealMat (fun i j ↦ A i j + B i j) = toRealMat A + toRealMat B := by
  ext i j; simp [toRealMat]

private theorem toRealMat_neg (A : Fin 8 → Fin 8 → ℤ) :
    toRealMat (fun i j ↦ -A i j) = -toRealMat A := by
  ext i j; simp [toRealMat]

private theorem toRealMat_smul (c : ℤ) (A : Fin 8 → Fin 8 → ℤ) :
    toRealMat (fun i j ↦ c * A i j) = (c : ℝ) • toRealMat A := by
  ext i j; simp [toRealMat]

private theorem toRealMat_transpose (A : Fin 8 → Fin 8 → ℤ) :
    (toRealMat A)ᵀ = toRealMat (fun i j ↦ A j i) := by
  ext i j; simp [toRealMat]

private theorem toRealMat_mul (A B : Fin 8 → Fin 8 → ℤ) :
    toRealMat A * toRealMat B = toRealMat (intMul A B) := by
  ext i j
  simp only [Matrix.mul_apply, toRealMat, Matrix.of_apply, Fin.sum_univ_eight, intMul, idx8,
    List.foldr]
  push_cast
  ring

private theorem toRealMat_diagLeft (d : Fin 8 → ℤ) (A : Fin 8 → Fin 8 → ℤ) :
    Matrix.diagonal (fun i ↦ (d i : ℝ)) * toRealMat A = toRealMat (intDiagMulLeft d A) := by
  ext i j
  simp [toRealMat, intDiagMulLeft]

private theorem toRealMat_diagRight (A : Fin 8 → Fin 8 → ℤ) (d : Fin 8 → ℤ) :
    toRealMat A * Matrix.diagonal (fun j ↦ (d j : ℝ)) = toRealMat (intDiagMulRight A d) := by
  ext i j
  simp [toRealMat, intDiagMulRight]

private def commonDenomD : ℤ := 2312769969027696

private def m0IntEntry (a b : ℕ) : ℤ :=
  match a with
  | 0 => if b = 3 then 2312769969027696 else 0
  | 1 => if b = 4 then 2312769969027696 else 0
  | 2 => if b = 5 then 2312769969027696 else 0
  | 3 =>
    match b with
    | 0 => -3324606830477313
    | 1 => 1156384984513848
    | 3 => -578192492256924
    | 4 => 144548123064231
    | 6 => 144548123064231
    | 7 => 289096246128462
    | _ => 0
  | 4 =>
    match b with
    | 0 => 1541846646018464
    | 1 => -4625539938055392
    | 2 => 3083693292036928
    | 3 => 192730830752308
    | 4 => -4047347445798468
    | 5 => 3854616615046160
    | _ => 0
  | 5 =>
    match b with
    | 1 => 3083693292036928
    | 2 => -6167386584073856
    | 4 => 3854616615046160
    | 5 => -7709233230092320
    | _ => 0
  | 6 => if b = 7 then 2312769969027696 else 0
  | 7 =>
    match b with
    | 0 => 289616515338462
    | 3 => 579233030676924
    | 6 => -289616515338462
    | 7 => -579233030676924
    | _ => 0
  | _ => 0

private def m0Int (i j : Fin 8) : ℤ :=
  m0IntEntry i.val j.val

private def m1IntEntry (a b : ℕ) : ℤ :=
  match a with
  | 3 => if b = 6 then 1298336538471921 else 0
  | 7 => if b = 6 then -2601346154053842 else 0
  | _ => 0

private def m1Int (i j : Fin 8) : ℤ :=
  m1IntEntry i.val j.val

private theorem feasibleM0_eq_int :
    feasibleM0 = (1 / (commonDenomD : ℝ)) • toRealMat m0Int := by
  ext ⟨a, _⟩ ⟨b, _⟩
  simp only [feasibleM0, toRealMat, m0Int, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  unfold m0IntEntry commonDenomD
  repeat' split
  all_goals norm_num [feasibleThreeMassChain, feasibleThreeMassResonator]

private theorem feasibleM1_eq_int :
    feasibleM1 = (1 / (commonDenomD : ℝ)) • toRealMat m1Int := by
  ext ⟨a, _⟩ ⟨b, _⟩
  simp only [feasibleM1, toRealMat, m1Int, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  unfold m1IntEntry commonDenomD
  repeat' split
  all_goals norm_num [feasibleThreeMassChain, feasibleThreeMassResonator, feasibleGain]

/-! ### Existence of a Real Characteristic Root in `[-2, 0]` -/

private noncomputable def qReal (τ₀ x : ℝ) : ℝ :=
  (x • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
    (feasibleM0 + Real.exp (-x * τ₀) • feasibleM1)).det

private theorem qReal_coe_complex (τ₀ x : ℝ) :
    (qReal τ₀ x : ℂ) =
      ((x : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) -
        (feasibleM0.map Complex.ofReal +
          Complex.exp (-(x : ℂ) * (τ₀ : ℂ)) • feasibleM1.map Complex.ofReal)).det := by
  change Complex.ofRealHom
    (x • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
      (feasibleM0 + Real.exp (-x * τ₀) • feasibleM1)).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, Complex.ofReal_exp]

private theorem continuous_qReal (τ₀ : ℝ) : Continuous (qReal τ₀) := by
  unfold qReal
  have hexp : Continuous fun x : ℝ ↦ Real.exp (-x * τ₀) :=
    Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
  exact ((continuous_id.smul continuous_const).sub
    (continuous_const.add (hexp.smul continuous_const))).matrix_det

private def mat8Int (rows : List (List ℤ)) (i j : Fin 8) : ℤ :=
  (rows.getD i.val []).getD j.val 0

private def vec8Int (vals : List ℤ) (i : Fin 8) : ℤ :=
  vals.getD i.val 0

private theorem isLowerTriangular_of_strictUpperZero {R : Type*} [Zero R]
    {M : Matrix (Fin 8) (Fin 8) R} (h : ∀ i j : Fin 8, i < j → M i j = 0) :
    M.IsLowerTriangular :=
  fun _ _ hij ↦ h _ _ (OrderDual.toDual_lt_toDual.mp hij)

private def zeroElimInt : Fin 8 → Fin 8 → ℤ :=
  mat8Int
    [[1, 0, 0, 0, 0, 0, 0, 0],
     [0, 1, 0, 0, 0, 0, 0, 0],
     [0, 0, 1, 0, 0, 0, 0, 0],
     [-1, 0, 0, 1, 0, 0, 0, 0],
     [0, -1, 0, 0, 1, 0, 0, 0],
     [0, 0, -1, 0, 0, 1, 0, 0],
     [0, 0, 0, 0, 0, 0, 1, 0],
     [0, 0, 0, 0, 0, 0, -1, 1]]

private def dl0Int : Fin 8 → ℤ :=
  vec8Int [1, 1, 1, 16, 276, 183, 1, 5332466066744]

private def du0Int : Fin 8 → ℤ :=
  vec8Int [1, 1, 1, 16, 138, 183, 64883351256, 15997398200232]

private def l0Int : Fin 8 → Fin 8 → ℤ :=
  mat8Int
    [[1, 0, 0, 0, 0, 0, 0, 0],
     [0, 1, 0, 0, 0, 0, 0, 0],
     [0, 0, 1, 0, 0, 0, 0, 0],
     [19, -7, 0, 16, 0, 0, 0, 0],
     [-161, 69, 92, -128, 276, 0, 0, 0],
     [0, 61, -122, 0, -138, 183, 0, 0],
     [0, 0, 0, 0, 0, 0, 1, 0],
     [667757823343, 0, 0, -464527181456, -131362194756, -105435445791,
      5049537552540, 5332466066744]]

private def u0Int : Fin 8 → Fin 8 → ℤ :=
  mat8Int
    [[1, 0, 0, -16, 0, 0, 0, 0],
     [0, 1, 0, 0, -138, 0, 0, 0],
     [0, 0, 1, 0, 0, -183, 0, 0],
     [0, 0, 0, 23, -69, 0, -32368830465, -1999674775029],
     [0, 0, 0, 0, 244, -244, -15011631520, -927385402912],
     [0, 0, 0, 0, 0, 304, -11320246720, -699339812032],
     [0, 0, 0, 0, 0, 0, 64883351256, -15997398200232],
     [0, 0, 0, 0, 0, 0, 0, 18944288706096]]

private theorem qReal_zero_pos (τ₀ : ℝ) : 0 < qReal τ₀ 0 := by
  have hfac_int :
      intDiagMulRight
        (intMul (intDiagMulLeft dl0Int (fun i j ↦ -(m0Int i j + m1Int i j))) zeroElimInt)
        du0Int =
      fun i j ↦ commonDenomD * intMul l0Int u0Int i j := by decide
  have hE_low : ∀ i j : Fin 8, i < j → zeroElimInt i j = 0 := by decide
  have hE_diag : ∀ i : Fin 8, zeroElimInt i i = 1 := by decide
  have hL_low : ∀ i j : Fin 8, i < j → l0Int i j = 0 := by decide
  have hL_pos : ∀ i : Fin 8, 0 < l0Int i i := by decide
  have hU_up : ∀ i j : Fin 8, j < i → u0Int i j = 0 := by decide
  have hU_pos : ∀ i : Fin 8, 0 < u0Int i i := by decide
  have hdl_pos : ∀ i : Fin 8, 0 < dl0Int i := by decide
  have hdu_pos : ∀ i : Fin 8, 0 < du0Int i := by decide
  have hE_det : (toRealMat zeroElimInt).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _
      (isLowerTriangular_of_strictUpperZero fun i j hij ↦ by simp [toRealMat, hE_low i j hij])]
    exact Finset.prod_eq_one fun i _ ↦ by simp [toRealMat, hE_diag i]
  have hL_det_pos : 0 < (toRealMat l0Int).det := by
    rw [Matrix.det_of_isLowerTriangular _
      (isLowerTriangular_of_strictUpperZero fun i j hij ↦ by simp [toRealMat, hL_low i j hij])]
    exact Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hL_pos i)
  have hU_det_pos : 0 < (toRealMat u0Int).det := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by simp [toRealMat, hU_up i j hij]]
    exact Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hU_pos i)
  have hdl_det_pos : 0 < (Matrix.diagonal fun i ↦ (dl0Int i : ℝ)).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hdl_pos i)
  have hdu_det_pos : 0 < (Matrix.diagonal fun i ↦ (du0Int i : ℝ)).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hdu_pos i)
  have hmat_eq := congrArg toRealMat hfac_int
  rw [← toRealMat_diagRight, ← toRealMat_mul, ← toRealMat_diagLeft, toRealMat_smul,
    ← toRealMat_mul] at hmat_eq
  have hdet_eq := congrArg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hE_det, mul_one, Matrix.det_smul,
    Matrix.det_mul, Fintype.card_fin] at hdet_eq
  have hD_pos : (0 : ℝ) < (commonDenomD : ℝ) := by norm_num [commonDenomD]
  have hA_pos : 0 < (toRealMat fun i j ↦ -(m0Int i j + m1Int i j)).det := by
    have hrhs_pos :
        0 < (commonDenomD : ℝ) ^ 8 * ((toRealMat l0Int).det * (toRealMat u0Int).det) := by
      positivity
    rw [← hdet_eq] at hrhs_pos
    have hpos_factors :
        0 < (Matrix.diagonal fun i ↦ (dl0Int i : ℝ)).det *
            (Matrix.diagonal fun i ↦ (du0Int i : ℝ)).det :=
      mul_pos hdl_det_pos hdu_det_pos
    nlinarith
  have hq0 : qReal τ₀ 0 =
      (1 / (commonDenomD : ℝ)) ^ 8 * (toRealMat fun i j ↦ -(m0Int i j + m1Int i j)).det := by
    have hsub :
        (0 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - (feasibleM0 + Real.exp (-0 * τ₀) • feasibleM1) =
          (1 / (commonDenomD : ℝ)) • toRealMat (fun i j ↦ -(m0Int i j + m1Int i j)) := by
      simp only [zero_smul, zero_sub, neg_zero, zero_mul, Real.exp_zero, one_smul,
        feasibleM0_eq_int, feasibleM1_eq_int, toRealMat_neg, toRealMat_add, ← smul_add, smul_neg]
    rw [qReal, hsub, Matrix.det_smul, Fintype.card_fin]
  rw [hq0]
  positivity

private def dl2Int : Fin 8 → ℤ :=
  vec8Int [1, 1, 1, 32, 237, 1167, 1, 12294857988304]

private def du2Int : Fin 8 → ℤ :=
  vec8Int [1, 1, 1, 32, 1264, 389, 947460331408, 6147428994152]

private def la2Int : Fin 8 → Fin 8 → ℤ :=
  mat8Int
    [[1, 0, 0, 0, 0, 0, 0, 0],
     [0, 1, 0, 0, 0, 0, 0, 0],
     [0, 0, 1, 0, 0, 0, 0, 0],
     [-23, 8, 0, 32, 0, 0, 0, 0],
     [79, -237, 158, -24, 237, 0, 0, 0],
     [0, 778, -1556, 0, 948, 1167, 0, 0],
     [0, 0, 0, 0, 0, 0, 1, 0],
     [769811519269, 0, 0, 935467162656, 142484394312, 175400092998,
      -799044868102, 12294857988304]]

private def lb2Int (i j : Fin 8) : ℤ :=
  if i.val = 7 ∧ j.val = 6 then -7177050287082 else 0

private def ua2Int : Fin 8 → Fin 8 → ℤ :=
  mat8Int
    [[-2, 0, 0, -32, 0, 0, 0, 0],
     [0, -2, 0, 0, -1264, 0, 0, 0],
     [0, 0, -2, 0, 0, -389, 0, 0],
     [0, 0, 0, -79, 237, 0, -59216270713, -768428624269],
     [0, 0, 0, 0, -1556, -389, -5996584376, -77815556888],
     [0, 0, 0, 0, 0, 316, 4871261344, 63212637472],
     [0, 0, 0, 0, 0, 0, -1894920662816, -6147428994152],
     [0, 0, 0, 0, 0, 0, 0, -11096290686151]]

private def ub2Int (i j : Fin 8) : ℤ :=
  match i.val with
  | 3 => if j.val = 6 then -531882713583 else 0
  | 4 => if j.val = 6 then -53861540616 else 0
  | 5 => if j.val = 6 then 43753847904 else 0
  | 7 => if j.val = 7 then -3588525143541 else 0
  | _ => 0

private def id8Int (i j : Fin 8) : ℤ :=
  if i = j then 1 else 0

private theorem toRealMat_id8 : toRealMat id8Int = (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [toRealMat, id8Int, Matrix.one_apply, hij]

private theorem qReal_neg_two_neg (τ₀ : ℝ) : qReal τ₀ (-2) < 0 := by
  set t : ℝ := Real.exp (2 * τ₀)
  have ht_pos : 0 < t := Real.exp_pos (2 * τ₀)
  have hmul0 :
      intDiagMulRight
        (intDiagMulLeft dl2Int (fun i j ↦ -2 * commonDenomD * id8Int i j - m0Int i j))
        du2Int =
      fun i j ↦ commonDenomD * intMul la2Int ua2Int i j := by decide
  have hmul1 :
      intDiagMulRight (intDiagMulLeft dl2Int (fun i j ↦ -m1Int i j)) du2Int =
      fun i j ↦ commonDenomD * (intMul la2Int ub2Int i j + intMul lb2Int ua2Int i j) := by decide
  have hmul2 : intMul lb2Int ub2Int = fun _ _ ↦ 0 := by decide
  have hLA_low : ∀ i j : Fin 8, i < j → la2Int i j = 0 := by decide
  have hLB_low : ∀ i j : Fin 8, i < j → lb2Int i j = 0 := by decide
  have hLA_pos : ∀ i : Fin 8, 0 < la2Int i i := by decide
  have hLB_diag : ∀ i : Fin 8, lb2Int i i = 0 := by decide
  have hUA_up : ∀ i j : Fin 8, j < i → ua2Int i j = 0 := by decide
  have hUB_up : ∀ i j : Fin 8, j < i → ub2Int i j = 0 := by decide
  have hUB_diag7 : ∀ i : Fin 8, i ≠ 7 → ub2Int i i = 0 := by decide
  have hUA_prod7 :
      (([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] : List (Fin 8)).foldr
        (fun i acc ↦ ua2Int i i * acc) 1) > 0 := by decide
  have hUA_77 : ua2Int 7 7 < 0 := by decide
  have hUB_77 : ub2Int 7 7 < 0 := by decide
  have hdl_pos : ∀ i : Fin 8, 0 < dl2Int i := by decide
  have hdu_pos : ∀ i : Fin 8, 0 < du2Int i := by decide
  let Lt : Matrix (Fin 8) (Fin 8) ℝ := toRealMat la2Int + t • toRealMat lb2Int
  let Ut : Matrix (Fin 8) (Fin 8) ℝ := toRealMat ua2Int + t • toRealMat ub2Int
  have hLt_det_pos : 0 < Lt.det := by
    have hlow : Lt.IsLowerTriangular :=
      isLowerTriangular_of_strictUpperZero fun i j hij ↦ by
        simp [Lt, toRealMat, hLA_low i j hij, hLB_low i j hij]
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    refine Finset.prod_pos fun i _ ↦ ?_
    simp only [Lt, toRealMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hLB_diag i,
      Int.cast_zero, smul_zero, add_zero]
    exact Int.cast_pos.mpr (hLA_pos i)
  have hUt_det_neg : Ut.det < 0 := by
    have hup : Ut.IsUpperTriangular := fun i j hij ↦ by
      simp [Ut, toRealMat, hUA_up i j hij, hUB_up i j hij]
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_eight]
    have hd : ∀ i : Fin 8, i ≠ 7 → Ut i i = (ua2Int i i : ℝ) := fun i hi ↦ by
      simp [Ut, toRealMat, hUB_diag7 i hi]
    rw [hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
      hd 4 (by decide), hd 5 (by decide), hd 6 (by decide)]
    have hp7 : (0 : ℝ) <
        (ua2Int 0 0 : ℝ) * (ua2Int 1 1 : ℝ) * (ua2Int 2 2 : ℝ) * (ua2Int 3 3 : ℝ) *
          (ua2Int 4 4 : ℝ) * (ua2Int 5 5 : ℝ) * (ua2Int 6 6 : ℝ) := by
      have hp_int := Int.cast_pos (R := ℝ).mpr hUA_prod7
      simp only [List.foldr, mul_one, Int.cast_mul] at hp_int
      change (0 : ℝ) <
        (ua2Int 0 0 : ℝ) * ((ua2Int 1 1 : ℝ) * ((ua2Int 2 2 : ℝ) * ((ua2Int 3 3 : ℝ) *
          ((ua2Int 4 4 : ℝ) * ((ua2Int 5 5 : ℝ) * (ua2Int 6 6 : ℝ)))))) at hp_int
      linarith
    have h7_neg : Ut 7 7 < 0 := by
      have ha : (ua2Int 7 7 : ℝ) < 0 := Int.cast_lt_zero.mpr hUA_77
      have hb : (ub2Int 7 7 : ℝ) < 0 := Int.cast_lt_zero.mpr hUB_77
      simp only [Ut, toRealMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      nlinarith
    nlinarith
  let Dl := Matrix.diagonal fun i ↦ (dl2Int i : ℝ)
  let Du := Matrix.diagonal fun i ↦ (du2Int i : ℝ)
  let B0 := toRealMat fun i j ↦ -2 * commonDenomD * id8Int i j - m0Int i j
  let B1 := toRealMat fun i j ↦ -m1Int i j
  have hm0 := congrArg toRealMat hmul0
  rw [← toRealMat_diagRight, ← toRealMat_diagLeft, toRealMat_smul, ← toRealMat_mul] at hm0
  have hm1 := congrArg toRealMat hmul1
  rw [← toRealMat_diagRight, ← toRealMat_diagLeft, toRealMat_smul, toRealMat_add,
    ← toRealMat_mul, ← toRealMat_mul] at hm1
  have hm2 := congrArg toRealMat hmul2
  rw [← toRealMat_mul] at hm2
  have hzero_mat : toRealMat (fun _ _ ↦ 0) = 0 := by ext i j; simp [toRealMat]
  rw [hzero_mat] at hm2
  have hfac : Dl * (B0 + t • B1) * Du = (commonDenomD : ℝ) • (Lt * Ut) := by
    calc Dl * (B0 + t • B1) * Du
        = Dl * B0 * Du + t • (Dl * B1 * Du) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (commonDenomD : ℝ) • (toRealMat la2Int * toRealMat ua2Int) +
            t • ((commonDenomD : ℝ) •
              (toRealMat la2Int * toRealMat ub2Int + toRealMat lb2Int * toRealMat ua2Int)) := by
          rw [hm0, hm1]
      _ = (commonDenomD : ℝ) • (Lt * Ut) := by
          dsimp only [Lt, Ut]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul (t : ℝ) (t : ℝ), hm2, smul_zero, add_zero,
            smul_comm t (commonDenomD : ℝ)]
          simp only [smul_add]
          abel
  have hdet_eq := congrArg Matrix.det hfac
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at hdet_eq
  have hDl_pos : 0 < Dl.det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hdl_pos i)
  have hDu_pos : 0 < Du.det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hdu_pos i)
  have hD_pos : (0 : ℝ) < (commonDenomD : ℝ) := by norm_num [commonDenomD]
  have hB_neg : (B0 + t • B1).det < 0 := by
    have hrhs_neg : (commonDenomD : ℝ) ^ 8 * (Lt.det * Ut.det) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hLt_det_pos hUt_det_neg)
    rw [← hdet_eq] at hrhs_neg
    have hpos_factors : 0 < Dl.det * Du.det := mul_pos hDl_pos hDu_pos
    nlinarith
  have hq : qReal τ₀ (-2) = (1 / (commonDenomD : ℝ)) ^ 8 * (B0 + t • B1).det := by
    have hexp_eq : Real.exp (-(-2 : ℝ) * τ₀) = t := by
      congr 1; ring
    have hmat_rel :
        (-2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) -
            (feasibleM0 + Real.exp (-(-2 : ℝ) * τ₀) • feasibleM1) =
          (1 / (commonDenomD : ℝ)) • (B0 + t • B1) := by
      rw [hexp_eq, feasibleM0_eq_int, feasibleM1_eq_int]
      have hB0 : B0 = (-2 * (commonDenomD : ℝ)) • 1 - toRealMat m0Int := by
        ext i j
        by_cases hij : i = j <;> simp [B0, toRealMat, id8Int, hij]
      have hB1 : B1 = -toRealMat m1Int := toRealMat_neg m1Int
      rw [hB0, hB1]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.one_apply, smul_eq_mul]
      have hD_ne : (commonDenomD : ℝ) ≠ 0 := hD_pos.ne'
      field_simp [hD_ne]
      ring
    rw [qReal, hmat_rel, Matrix.det_smul, Fintype.card_fin]
  rw [hq]
  exact mul_neg_of_pos_of_neg (by positivity) hB_neg

/-- For every delay `τ₀ : ℝ`, the closed-loop 3-mass delayed-resonator system possesses a real
characteristic root `x ∈ [-2, 0]`. -/
theorem feasible_exists_charRoot (τ₀ : ℝ) :
    ∃ x ∈ Set.Icc (-2 : ℝ) 0,
      ((x : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) -
        (feasibleM0.map Complex.ofReal +
          Complex.exp (-(x : ℂ) * (τ₀ : ℂ)) • feasibleM1.map Complex.ofReal)).det = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (qReal τ₀ (-2)) (qReal τ₀ 0) :=
    ⟨(qReal_neg_two_neg τ₀).le, (qReal_zero_pos τ₀).le⟩
  obtain ⟨x, hxIcc, hx0⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 0) (continuous_qReal τ₀).continuousOn hmem
  refine ⟨x, hxIcc, ?_⟩
  rw [← qReal_coe_complex, hx0, Complex.ofReal_zero]

/-! ### Rational Cholesky Lyapunov Certificate and Strict Spectral Margin `Re(z) ≤ -1 / 50` -/

private def sInt : Fin 8 → Fin 8 → ℤ :=
  mat8Int
    [[711, -170, -46, -89, -195, -103, 470, -468],
     [0, 442, 80, 333, 107, 32, 272, 495],
     [0, 0, 298, 9, 88, 92, -68, 29],
     [0, 0, 0, 499, 44, 20, 337, 457],
     [0, 0, 0, 0, 304, 177, -307, -55],
     [0, 0, 0, 0, 0, 109, -45, -27],
     [0, 0, 0, 0, 0, 0, 717, 91],
     [0, 0, 0, 0, 0, 0, 0, 588]]

/-- Exact `1 / 256`-scaled upper-triangular Cholesky factor certifying the shifted Lyapunov
inequality for the 3-mass non-collocated delayed-resonator system. -/
noncomputable def lyapFactor : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 256 : ℝ) • Matrix.of fun i j : Fin 8 ↦
    ((([[711, -170, -46, -89, -195, -103, 470, -468],
        [0, 442, 80, 333, 107, 32, 272, 495],
        [0, 0, 298, 9, 88, 92, -68, 29],
        [0, 0, 0, 499, 44, 20, 337, 457],
        [0, 0, 0, 0, 304, 177, -307, -55],
        [0, 0, 0, 0, 0, 109, -45, -27],
        [0, 0, 0, 0, 0, 0, 717, 91],
        [0, 0, 0, 0, 0, 0, 0, 588]] : List (List ℤ)).getD i.val []).getD j.val 0 : ℝ)

/-- Unfolding identity for `lyapFactor`. -/
theorem lyapFactor_def :
    lyapFactor =
      (1 / 256 : ℝ) • Matrix.of fun i j : Fin 8 ↦
        ((([[711, -170, -46, -89, -195, -103, 470, -468],
            [0, 442, 80, 333, 107, 32, 272, 495],
            [0, 0, 298, 9, 88, 92, -68, 29],
            [0, 0, 0, 499, 44, 20, 337, 457],
            [0, 0, 0, 0, 304, 177, -307, -55],
            [0, 0, 0, 0, 0, 109, -45, -27],
            [0, 0, 0, 0, 0, 0, 717, 91],
            [0, 0, 0, 0, 0, 0, 0, 588]] : List (List ℤ)).getD i.val []).getD j.val 0 : ℝ) := by
  rfl

private theorem lyapFactor_eq_int : lyapFactor = (1 / 256 : ℝ) • toRealMat sInt := by
  rw [lyapFactor_def]; rfl

private noncomputable def lyapP : Matrix (Fin 8) (Fin 8) ℝ :=
  lyapFactorᵀ * lyapFactor

private noncomputable def shiftedA : Matrix (Fin 8) (Fin 8) ℝ :=
  feasibleM0 + feasibleM1 - (-1 / 50 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)

private noncomputable def lyapQ : Matrix (Fin 8) (Fin 8) ℝ :=
  -(shiftedAᵀ * lyapP + lyapP * shiftedA + (1 / 200 : ℝ) • lyapP +
    ((1 / 99 : ℝ) ^ 2 / (1 / 200 : ℝ)) • (feasibleM1ᵀ * lyapP * feasibleM1))

private def pInt : Fin 8 → Fin 8 → ℤ :=
  intMul (fun i j ↦ sInt j i) sInt

private def ashInt (i j : Fin 8) : ℤ :=
  25 * (m0Int i j + m1Int i j) + (commonDenomD / 2) * id8Int i j

private def qInt (i j : Fin 8) : ℤ :=
  -(9801 * commonDenomD *
      (intMul (fun r c ↦ ashInt c r) pInt i j + intMul pInt ashInt i j) +
    9801 * ((25 * commonDenomD * commonDenomD) / 200) * pInt i j +
    5000 * intMul (intMul (fun r c ↦ m1Int c r) pInt) m1Int i j)

private def qScale : ℝ :=
  65536 * 25 * 9801 * (commonDenomD : ℝ) ^ 2

private theorem qScale_pos : 0 < qScale := by
  norm_num [qScale, commonDenomD]

private theorem qScale_smul_lyapQ : qScale • lyapQ = toRealMat qInt := by
  have hP : lyapP = (1 / 65536 : ℝ) • toRealMat pInt := by
    rw [lyapP, lyapFactor_eq_int, Matrix.transpose_smul, toRealMat_transpose,
      Matrix.smul_mul, Matrix.mul_smul, toRealMat_mul, smul_smul]
    norm_num [pInt]
  have hD2 : ((commonDenomD / 2 : ℤ) : ℝ) = (commonDenomD : ℝ) / 2 := by
    norm_num [commonDenomD]
  have hD_ne : (commonDenomD : ℝ) ≠ 0 := by norm_num [commonDenomD]
  have hA : shiftedA = (1 / (25 * (commonDenomD : ℝ))) • toRealMat ashInt := by
    rw [shiftedA, feasibleM0_eq_int, feasibleM1_eq_int, ← toRealMat_id8]
    ext i j
    simp only [toRealMat, ashInt, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, hD2]
    field_simp [hD_ne]
    ring
  have hD200 :
      (((25 * commonDenomD * commonDenomD) / 200 : ℤ) : ℝ) =
        25 * (commonDenomD : ℝ) ^ 2 / 200 := by
    norm_num [commonDenomD]
  have hAT_P : shiftedAᵀ * lyapP =
      (1 / (65536 * 25 * (commonDenomD : ℝ))) •
        toRealMat (intMul (fun r c ↦ ashInt c r) pInt) := by
    rw [hA, hP, Matrix.transpose_smul, toRealMat_transpose, Matrix.smul_mul, Matrix.mul_smul,
      toRealMat_mul, smul_smul]
    congr 1; ring
  have hP_A : lyapP * shiftedA =
      (1 / (65536 * 25 * (commonDenomD : ℝ))) • toRealMat (intMul pInt ashInt) := by
    rw [hP, hA, Matrix.smul_mul, Matrix.mul_smul, toRealMat_mul, smul_smul]
    congr 1; ring
  have hM1_P_M1 : feasibleM1ᵀ * lyapP * feasibleM1 =
      (1 / (65536 * (commonDenomD : ℝ) ^ 2)) •
        toRealMat (intMul (intMul (fun r c ↦ m1Int c r) pInt) m1Int) := by
    have h1 : feasibleM1ᵀ * lyapP =
        ((1 / (commonDenomD : ℝ)) * (1 / 65536 : ℝ)) •
          toRealMat (intMul (fun r c ↦ m1Int c r) pInt) := by
      rw [feasibleM1_eq_int, hP, Matrix.transpose_smul, toRealMat_transpose,
        Matrix.smul_mul, Matrix.mul_smul, toRealMat_mul, smul_smul]
    rw [h1, feasibleM1_eq_int, Matrix.smul_mul, Matrix.mul_smul, toRealMat_mul, smul_smul]
    congr 1; ring
  rw [lyapQ, hAT_P, hP_A, hM1_P_M1, hP]
  ext i j
  simp only [toRealMat, qInt, qScale, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.of_apply, smul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_mul, hD200]
  field_simp [hD_ne]
  ring

private theorem lyapQ_transpose : lyapQᵀ = lyapQ := by
  have hsym_int : ∀ i j : Fin 8, qInt j i = qInt i j := by decide
  have hsym_mat : (toRealMat qInt)ᵀ = toRealMat qInt := by
    ext i j; simp [toRealMat, hsym_int i j]
  have hq : lyapQ = qScale⁻¹ • toRealMat qInt := by
    rw [← qScale_smul_lyapQ, inv_smul_smul₀ qScale_pos.ne']
  rw [hq, Matrix.transpose_smul, hsym_mat]

private theorem lyapQ_strictDiagDom :
    ∀ i : Fin 8, ∑ j ∈ Finset.univ.erase i, |lyapQ i j| < lyapQ i i := by
  have hdom_int : ∀ i : Fin 8,
      idx8.foldr (fun j acc ↦ (if j = i then 0 else intAbs (qInt i j)) + acc) 0 < qInt i i := by
    decide
  have hq : lyapQ = qScale⁻¹ • toRealMat qInt := by
    rw [← qScale_smul_lyapQ, inv_smul_smul₀ qScale_pos.ne']
  have hinv_pos : 0 < qScale⁻¹ := inv_pos.mpr qScale_pos
  intro i
  have hcast :
      ((idx8.foldr (fun j acc ↦ (if j = i then 0 else intAbs (qInt i j)) + acc) 0 : ℤ) : ℝ) <
        (qInt i i : ℝ) :=
    Int.cast_lt.mpr (hdom_int i)
  have hsum_eq :
      ∑ j ∈ Finset.univ.erase i, |(qInt i j : ℝ)| =
        ((idx8.foldr (fun j acc ↦ (if j = i then 0 else intAbs (qInt i j)) + acc) 0 : ℤ) : ℝ) := by
    have herase :
        ∑ j ∈ Finset.univ.erase i, |(qInt i j : ℝ)| =
          ∑ j ∈ Finset.univ.erase i, if j = i then (0 : ℝ) else |(qInt i j : ℝ)| :=
      Finset.sum_congr rfl fun j hj ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)).symm
    have huniv :
        (∑ j : Fin 8, if j = i then (0 : ℝ) else |(qInt i j : ℝ)|) =
          ∑ j ∈ Finset.univ.erase i, if j = i then (0 : ℝ) else |(qInt i j : ℝ)| := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
    rw [herase, ← huniv, Fin.sum_univ_eight]
    simp only [idx8, List.foldr, Int.cast_add, Int.cast_zero]
    have hite : ∀ j : Fin 8,
        (if j = i then (0 : ℝ) else |(qInt i j : ℝ)|) =
          ((if j = i then (0 : ℤ) else intAbs (qInt i j) : ℤ) : ℝ) := fun j ↦ by
      split_ifs <;> simp [cast_intAbs]
    simp only [hite, add_zero, add_assoc]
    rfl
  rw [← hsum_eq] at hcast
  have hmul := mul_lt_mul_of_pos_left hcast hinv_pos
  rw [Finset.mul_sum] at hmul
  have hdiag_eq : qScale⁻¹ * (qInt i i : ℝ) = lyapQ i i := by simp [hq, toRealMat]
  rw [hdiag_eq] at hmul
  refine lt_of_eq_of_lt ?_ hmul
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hq]
  simp [toRealMat, abs_mul, abs_of_pos hinv_pos]

/-! ### Hermitian Quadratic Form Estimates and Proof of `feasible_charRoot_re_le` -/

private noncomputable def realQuadForm (M : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 8 → ℂ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, M i j * (conj (w i) * w j).re

private theorem realQuadForm_add (M₁ M₂ : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 8 → ℂ) :
    realQuadForm (M₁ + M₂) w = realQuadForm M₁ w + realQuadForm M₂ w := by
  simp only [realQuadForm, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem realQuadForm_neg (M : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 8 → ℂ) :
    realQuadForm (-M) w = -realQuadForm M w := by
  simp only [realQuadForm, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem realQuadForm_smul (c : ℝ) (M : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 8 → ℂ) :
    realQuadForm (c • M) w = c * realQuadForm M w := by
  simp only [realQuadForm, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem conj_mul_self_re (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem realQuadForm_pos_of_strictDiagDom {Q : Matrix (Fin 8) (Fin 8) ℝ}
    (hSym : Qᵀ = Q)
    (hDom : ∀ i : Fin 8, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i)
    {w : Fin 8 → ℂ} (hw : w ≠ 0) :
    0 < realQuadForm Q w := by
  let off : Fin 8 → Fin 8 → ℝ := fun i j ↦ if j = i then 0 else |Q i j|
  have hoff_symm : ∀ i j : Fin 8, off i j = off j i := fun i j ↦ by
    have hQij : Q j i = Q i j := by
      simpa [Matrix.transpose_apply] using congr_arg (fun M ↦ M i j) hSym
    by_cases h : j = i
    · subst h; simp [off]
    · have h' : i ≠ j := Ne.symm h
      simp [off, h, h', hQij]
  have hterm : ∀ i j : Fin 8,
      (if j = i then Q i i * ‖w i‖ ^ 2 else 0) -
          (1 / 2 : ℝ) * off i j * ‖w i‖ ^ 2 - (1 / 2 : ℝ) * off i j * ‖w j‖ ^ 2 ≤
        Q i j * (conj (w i) * w j).re := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp only [off, ↓reduceIte, mul_zero, zero_mul, sub_zero, conj_mul_self_re]
      exact le_rfl
    · simp only [off, hji, ↓reduceIte, zero_sub]
      have habs_re : |(conj (w i) * w j).re| ≤ ‖w i‖ * ‖w j‖ := by
        calc |(conj (w i) * w j).re|
            ≤ ‖conj (w i) * w j‖ := Complex.abs_re_le_norm _
          _ = ‖w i‖ * ‖w j‖ := by rw [norm_mul, Complex.norm_conj]
      have hprod : -(|Q i j| * (‖w i‖ * ‖w j‖)) ≤ Q i j * (conj (w i) * w j).re := by
        have h1 : -|Q i j * (conj (w i) * w j).re| ≤ Q i j * (conj (w i) * w j).re :=
          neg_abs_le _
        rw [abs_mul] at h1
        have h2 : |Q i j| * |(conj (w i) * w j).re| ≤ |Q i j| * (‖w i‖ * ‖w j‖) :=
          mul_le_mul_of_nonneg_left habs_re (abs_nonneg _)
        linarith
      nlinarith [sq_nonneg (‖w i‖ - ‖w j‖), abs_nonneg (Q i j)]
  have hsum_ge :
      ∑ i : Fin 8, (Q i i - ∑ j : Fin 8, off i j) * ‖w i‖ ^ 2 ≤ realQuadForm Q w := by
    have hstep := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
    have heq_lhs :
        ∑ i : Fin 8, (Q i i - ∑ j : Fin 8, off i j) * ‖w i‖ ^ 2 =
          ∑ i : Fin 8, ∑ j : Fin 8,
            ((if j = i then Q i i * ‖w i‖ ^ 2 else 0) -
              (1 / 2 : ℝ) * off i j * ‖w i‖ ^ 2 - (1 / 2 : ℝ) * off i j * ‖w j‖ ^ 2) := by
      have hswap :
          (∑ i : Fin 8, ∑ j : Fin 8, (1 / 2 : ℝ) * off i j * ‖w j‖ ^ 2) =
            ∑ i : Fin 8, ∑ j : Fin 8, (1 / 2 : ℝ) * off i j * ‖w i‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hoff_symm j i]
      simp_rw [Finset.sum_sub_distrib]
      rw [hswap]
      have hpart : ∀ i : Fin 8,
          (Q i i - ∑ j : Fin 8, off i j) * ‖w i‖ ^ 2 =
            (∑ j : Fin 8, if j = i then Q i i * ‖w i‖ ^ 2 else 0) -
              (∑ j : Fin 8, (1 / 2 : ℝ) * off i j * ‖w i‖ ^ 2) -
              (∑ j : Fin 8, (1 / 2 : ℝ) * off i j * ‖w i‖ ^ 2) := fun i ↦ by
        have hdiag :
            (∑ j : Fin 8, if j = i then Q i i * ‖w i‖ ^ 2 else 0) = Q i i * ‖w i‖ ^ 2 := by
          simp
        rw [hdiag, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      simp_rw [hpart, Finset.sum_sub_distrib]
    rwa [← heq_lhs] at hstep
  have hoff_erase : ∀ i : Fin 8, (∑ j : Fin 8, off i j) = ∑ j ∈ Finset.univ.erase i, |Q i j| := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : off i i = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hpos_sum : 0 < ∑ i : Fin 8, (Q i i - ∑ j : Fin 8, off i j) * ‖w i‖ ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [hoff_erase i]
      exact mul_nonneg (sub_nonneg.mpr (hDom i).le) (sq_nonneg _)
    · rw [hoff_erase i₀]
      exact mul_pos (sub_pos.mpr (hDom i₀)) (pow_pos (norm_pos_iff.mpr hi₀) 2)
  exact lt_of_lt_of_le hpos_sum hsum_ge

private theorem realQuadForm_transpose (M : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 8 → ℂ) :
    realQuadForm Mᵀ w = realQuadForm M w := by
  unfold realQuadForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hre : (conj (w j) * w i).re = (conj (w i) * w j).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp [Matrix.transpose_apply, hre]

private theorem re_dot_eq_realQuadForm (A B : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 8 → ℂ) :
    (∑ k : Fin 8,
        (conj ((A.map Complex.ofReal *ᵥ w) k) * ((B.map Complex.ofReal *ᵥ w) k)).re) =
      realQuadForm (Aᵀ * B) w := by
  have hexpand : ∀ k : Fin 8,
      (conj ((A.map Complex.ofReal *ᵥ w) k) * ((B.map Complex.ofReal *ᵥ w) k)).re =
        ∑ i : Fin 8, ∑ j : Fin 8, A k i * B k j * (conj (w i) * w j).re := by
    intro k
    have hu : (A.map Complex.ofReal *ᵥ w) k = ∑ i : Fin 8, (A k i : ℂ) * w i := by
      simp [Matrix.mulVec, dotProduct]
    have hv : (B.map Complex.ofReal *ᵥ w) k = ∑ j : Fin 8, (B k j : ℂ) * w j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hu, hv, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal]
    have hmul :
        (A k i : ℂ) * conj (w i) * ((B k j : ℂ) * w j) =
          ((A k i * B k j : ℝ) : ℂ) * (conj (w i) * w j) := by
      push_cast
      ring
    rw [hmul, Complex.re_ofReal_mul]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  unfold realQuadForm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, Finset.sum_mul]

private theorem norm_sq_mulVec_eq_realQuadForm (A : Matrix (Fin 8) (Fin 8) ℝ) (w : Fin 8 → ℂ) :
    (∑ k : Fin 8, ‖(A.map Complex.ofReal *ᵥ w) k‖ ^ 2) = realQuadForm (Aᵀ * A) w := by
  simp_rw [← conj_mul_self_re]
  exact re_dot_eq_realQuadForm A A w

/-- Every complex characteristic root `z : ℂ` of the 3-mass delayed-resonator state-space system
for any delay `0 ≤ τ₀ ≤ 1 / 1000` satisfies the strict spectral margin `z.re ≤ -1 / 50`. -/
theorem feasible_charRoot_re_le {τ₀ : ℝ} (hτ0 : 0 ≤ τ₀) (hτ1 : τ₀ ≤ 1 / 1000) {z : ℂ}
    (hdet :
      (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) -
        (feasibleM0.map Complex.ofReal +
          Complex.exp (-z * (τ₀ : ℂ)) • feasibleM1.map Complex.ofReal)).det = 0) :
    z.re ≤ -1 / 50 := by
  by_contra hnot
  push Not at hnot
  set ζ : ℂ := Complex.exp (-z * (τ₀ : ℂ))
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hw_eig :
      (feasibleM0.map Complex.ofReal + ζ • feasibleM1.map Complex.ofReal) *ᵥ w = z • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw0
    exact hw0.symm
  -- Step A: Row-sum norm bound ‖z‖ ≤ 10
  have hζ_norm : ‖ζ‖ ≤ 50000 / 49999 := by
    have hprod : -z.re * τ₀ ≤ 1 / 50000 := by nlinarith
    have hre_arg : (-z * (τ₀ : ℂ)).re = -z.re * τ₀ := by simp
    rw [Complex.norm_exp, hre_arg]
    have hexp_le : Real.exp (-z.re * τ₀) ≤ Real.exp (1 / 50000) := Real.exp_le_exp.mpr hprod
    have h1 : (49999 / 50000 : ℝ) ≤ Real.exp (-(1 / 50000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 50000 : ℝ))]
    have h2 : Real.exp (-(1 / 50000 : ℝ)) * Real.exp (1 / 50000 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 50000 : ℝ) := Real.exp_pos _
    nlinarith
  obtain ⟨r₀, _, hr₀⟩ :=
    Finset.exists_max_image Finset.univ (fun r : Fin 8 ↦ ‖w r‖) Finset.univ_nonempty
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hwr0_pos : 0 < ‖w r₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (hr₀ i₀ (Finset.mem_univ i₀))
  have hrow_max :
      ∑ c : Fin 8, (|feasibleM0 r₀ c| + (50000 / 49999 : ℝ) * |feasibleM1 r₀ c|) ≤ 10 := by
    have hrow_int : ∀ r : Fin 8,
        idx8.foldr
          (fun c acc ↦ (49999 * intAbs (m0Int r c) + 50000 * intAbs (m1Int r c)) + acc) 0 ≤
          10 * 49999 * commonDenomD := by decide
    have hcast :
        ((idx8.foldr
            (fun c acc ↦ (49999 * intAbs (m0Int r₀ c) + 50000 * intAbs (m1Int r₀ c)) + acc)
            0 : ℤ) : ℝ) ≤ ((10 * 49999 * commonDenomD : ℤ) : ℝ) :=
      Int.cast_le.mpr (hrow_int r₀)
    have hD_pos : (0 : ℝ) < (commonDenomD : ℝ) := by norm_num [commonDenomD]
    have hsum_eq :
        ∑ c : Fin 8, (|feasibleM0 r₀ c| + (50000 / 49999 : ℝ) * |feasibleM1 r₀ c|) =
          (1 / (49999 * (commonDenomD : ℝ))) *
            ((idx8.foldr
              (fun c acc ↦ (49999 * intAbs (m0Int r₀ c) + 50000 * intAbs (m1Int r₀ c)) + acc)
              0 : ℤ) : ℝ) := by
      have hinv_pos : 0 < (1 / (commonDenomD : ℝ)) := by positivity
      rw [feasibleM0_eq_int, feasibleM1_eq_int, Fin.sum_univ_eight]
      simp only [idx8, List.foldr, toRealMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        abs_mul, abs_of_pos hinv_pos, Int.cast_add, Int.cast_mul, Int.cast_zero, cast_intAbs]
      norm_num
      ring
    rw [hsum_eq]
    have hD_ne : (commonDenomD : ℝ) ≠ 0 := hD_pos.ne'
    have hscale_pos : 0 < (1 / (49999 * (commonDenomD : ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcast hscale_pos.le
    refine le_trans hmul ?_
    push_cast
    field_simp [hD_ne]
    norm_num
  have hz_norm : ‖z‖ ≤ 10 := by
    have hr0_eq :
        z * w r₀ =
          ∑ c : Fin 8, ((feasibleM0 r₀ c : ℂ) + ζ * (feasibleM1 r₀ c : ℂ)) * w c := by
      have h := (congr_fun hw_eig r₀).symm
      simpa [Matrix.mulVec, dotProduct] using h
    have hnorm_lhs : ‖z‖ * ‖w r₀‖ ≤
        (∑ c : Fin 8, (|feasibleM0 r₀ c| + (50000 / 49999 : ℝ) * |feasibleM1 r₀ c|)) * ‖w r₀‖ := by
      calc ‖z‖ * ‖w r₀‖
          = ‖z * w r₀‖ := (norm_mul z (w r₀)).symm
        _ = ‖∑ c : Fin 8,
              ((feasibleM0 r₀ c : ℂ) + ζ * (feasibleM1 r₀ c : ℂ)) * w c‖ := by rw [hr0_eq]
        _ ≤ ∑ c : Fin 8,
              ‖((feasibleM0 r₀ c : ℂ) + ζ * (feasibleM1 r₀ c : ℂ)) * w c‖ := norm_sum_le _ _
        _ ≤ ∑ c : Fin 8,
              (|feasibleM0 r₀ c| + (50000 / 49999 : ℝ) * |feasibleM1 r₀ c|) * ‖w r₀‖ := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [norm_mul]
          have hc1 : ‖(feasibleM0 r₀ c : ℂ) + ζ * (feasibleM1 r₀ c : ℂ)‖ ≤
              |feasibleM0 r₀ c| + (50000 / 49999 : ℝ) * |feasibleM1 r₀ c| := by
            calc ‖(feasibleM0 r₀ c : ℂ) + ζ * (feasibleM1 r₀ c : ℂ)‖
                ≤ ‖(feasibleM0 r₀ c : ℂ)‖ + ‖ζ * (feasibleM1 r₀ c : ℂ)‖ := norm_add_le _ _
              _ = |feasibleM0 r₀ c| + ‖ζ‖ * |feasibleM1 r₀ c| := by
                simp [Complex.norm_real]
              _ ≤ |feasibleM0 r₀ c| + (50000 / 49999 : ℝ) * |feasibleM1 r₀ c| := by
                gcongr
          exact mul_le_mul hc1 (hr₀ c (Finset.mem_univ c)) (norm_nonneg _) (by positivity)
        _ = (∑ c : Fin 8,
              (|feasibleM0 r₀ c| + (50000 / 49999 : ℝ) * |feasibleM1 r₀ c|)) * ‖w r₀‖ :=
          (Finset.sum_mul _ _ _).symm
    nlinarith
  -- Step B: Delay perturbation bound ‖ζ - 1‖ ≤ 1 / 99
  have hζ_sub : ‖ζ - 1‖ ≤ 1 / 99 := by
    set u : ℂ := -z * (τ₀ : ℂ)
    have hu_norm : ‖u‖ ≤ 1 / 100 := by
      have h1 : ‖u‖ = ‖z‖ * τ₀ := by
        simp [u, Complex.norm_real, abs_of_nonneg hτ0]
      nlinarith [norm_nonneg z]
    have hexp_u : ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by linarith)
    have hsplit : ζ - 1 = (Complex.exp u - 1 - u) + u := by simp [ζ, u]
    rw [hsplit]
    linarith [norm_add_le (Complex.exp u - 1 - u) u,
      show ‖u‖ ^ 2 + ‖u‖ ≤ 1 / 99 by nlinarith [norm_nonneg u]]
  -- Step C: Rational Cholesky Lyapunov contradiction
  set Sc : Matrix (Fin 8) (Fin 8) ℂ := lyapFactor.map Complex.ofReal
  set uVec : Fin 8 → ℂ := Sc *ᵥ w
  set yVec : Fin 8 → ℂ := (lyapFactor * shiftedA).map Complex.ofReal *ᵥ w
  set vVec : Fin 8 → ℂ := (lyapFactor * feasibleM1).map Complex.ofReal *ᵥ w
  have hu_ne : uVec ≠ 0 := by
    have hS_up_int : ∀ i j : Fin 8, j < i → sInt i j = 0 := by decide
    have hS_pos_int : ∀ i : Fin 8, 0 < sInt i i := by decide
    have hS_det_pos : 0 < (toRealMat sInt).det := by
      rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by simp [toRealMat, hS_up_int i j hij]]
      exact Finset.prod_pos fun i _ ↦ Int.cast_pos.mpr (hS_pos_int i)
    have hS_det : lyapFactor.det ≠ 0 := by
      rw [lyapFactor_eq_int, Matrix.det_smul, Fintype.card_fin]
      positivity
    have hSc_det : Sc.det ≠ 0 := by
      change (Complex.ofRealHom.mapMatrix lyapFactor).det ≠ 0
      rw [← RingHom.map_det]
      exact Complex.ofReal_ne_zero.mpr hS_det
    exact fun hu0 ↦ hSc_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hu0⟩)
  have hP_pos : 0 < realQuadForm lyapP w := by
    rw [lyapP, ← norm_sq_mulVec_eq_realQuadForm]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, pow_pos (norm_pos_iff.mpr hk₀) 2⟩
  have hshift_eq : yVec + (ζ - 1) • vVec = (z + (1 / 50 : ℂ)) • uVec := by
    have hmat :
        shiftedA.map Complex.ofReal + (ζ - 1) • feasibleM1.map Complex.ofReal =
          (feasibleM0.map Complex.ofReal + ζ • feasibleM1.map Complex.ofReal) -
            ((-1 / 50 : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      ext i j
      by_cases hij : i = j <;>
        simp only [shiftedA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.map_apply, Matrix.one_apply, hij, ↓reduceIte, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_zero] <;>
        ring
    have hw_shift :
        (shiftedA.map Complex.ofReal + (ζ - 1) • feasibleM1.map Complex.ofReal) *ᵥ w =
          (z + (1 / 50 : ℂ)) • w := by
      rw [hmat, Matrix.sub_mulVec, hw_eig, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have hmul := congrArg (Sc *ᵥ ·) hw_shift
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hmul
    have hSA : Sc * shiftedA.map Complex.ofReal = (lyapFactor * shiftedA).map Complex.ofReal :=
      (Complex.ofRealHom.mapMatrix.map_mul lyapFactor shiftedA).symm
    have hSM1 :
        Sc * feasibleM1.map Complex.ofReal = (lyapFactor * feasibleM1).map Complex.ofReal :=
      (Complex.ofRealHom.mapMatrix.map_mul lyapFactor feasibleM1).symm
    simpa [uVec, yVec, vVec, hSA, hSM1] using hmul
  have hrhs_eq :
      2 * (∑ k : Fin 8, (conj (uVec k) * ((z + (1 / 50 : ℂ)) • uVec) k).re) =
        2 * (z.re + 1 / 50) * realQuadForm lyapP w := by
    have hterm : ∀ k : Fin 8,
        (conj (uVec k) * ((z + (1 / 50 : ℂ)) * uVec k)).re =
          (z.re + 1 / 50) * ‖uVec k‖ ^ 2 := by
      intro k
      have hmul :
          conj (uVec k) * ((z + (1 / 50 : ℂ)) * uVec k) =
            (z + (1 / 50 : ℂ)) * ((‖uVec k‖ ^ 2 : ℝ) : ℂ) := by
        calc conj (uVec k) * ((z + (1 / 50 : ℂ)) * uVec k)
            = (z + (1 / 50 : ℂ)) * (conj (uVec k) * uVec k) := by ring
          _ = (z + (1 / 50 : ℂ)) * ((‖uVec k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hmul, mul_comm, Complex.re_ofReal_mul]
      norm_num
      ring
    simp only [Pi.smul_apply, smul_eq_mul, hterm, ← Finset.mul_sum]
    rw [norm_sq_mulVec_eq_realQuadForm, ← lyapP]
    ring
  have hlhs1 :
      2 * (∑ k : Fin 8, (conj (uVec k) * yVec k).re) =
        realQuadForm (shiftedAᵀ * lyapP + lyapP * shiftedA) w := by
    rw [re_dot_eq_realQuadForm]
    have hPA : lyapFactorᵀ * (lyapFactor * shiftedA) = lyapP * shiftedA := by
      rw [← Matrix.mul_assoc, lyapP]
    have hPA_tr : (lyapP * shiftedA)ᵀ = shiftedAᵀ * lyapP := by
      rw [Matrix.transpose_mul, lyapP, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hPA, realQuadForm_add, ← hPA_tr, realQuadForm_transpose]
    ring
  have hlhs2 :
      2 * (∑ k : Fin 8, (conj (uVec k) * (((ζ - 1) • vVec) k)).re) ≤
        (1 / 200 : ℝ) * realQuadForm lyapP w +
          ((1 / 99 : ℝ) ^ 2 / (1 / 200 : ℝ)) *
            realQuadForm (feasibleM1ᵀ * lyapP * feasibleM1) w := by
    rw [Finset.mul_sum]
    have hcs : ∀ k : Fin 8,
        2 * (conj (uVec k) * ((ζ - 1) * vVec k)).re ≤
          (1 / 200 : ℝ) * ‖uVec k‖ ^ 2 + ((1 / 99 : ℝ) ^ 2 / (1 / 200 : ℝ)) * ‖vVec k‖ ^ 2 := by
      intro k
      have h1 : (conj (uVec k) * ((ζ - 1) * vVec k)).re ≤
          ‖uVec k‖ * ((1 / 99 : ℝ) * ‖vVec k‖) := by
        calc (conj (uVec k) * ((ζ - 1) * vVec k)).re
            ≤ |(conj (uVec k) * ((ζ - 1) * vVec k)).re| := le_abs_self _
          _ ≤ ‖conj (uVec k) * ((ζ - 1) * vVec k)‖ := Complex.abs_re_le_norm _
          _ = ‖uVec k‖ * (‖ζ - 1‖ * ‖vVec k‖) := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
          _ ≤ ‖uVec k‖ * ((1 / 99 : ℝ) * ‖vVec k‖) := by gcongr
      nlinarith [sq_nonneg (‖uVec k‖ - ((1 / 99 : ℝ) / (1 / 200 : ℝ)) * ‖vVec k‖)]
    calc ∑ k : Fin 8, 2 * (conj (uVec k) * (((ζ - 1) • vVec) k)).re
        ≤ ∑ k : Fin 8, ((1 / 200 : ℝ) * ‖uVec k‖ ^ 2 +
            ((1 / 99 : ℝ) ^ 2 / (1 / 200 : ℝ)) * ‖vVec k‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hcs k
      _ = (1 / 200 : ℝ) * (∑ k : Fin 8, ‖uVec k‖ ^ 2) +
            ((1 / 99 : ℝ) ^ 2 / (1 / 200 : ℝ)) * (∑ k : Fin 8, ‖vVec k‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 / 200 : ℝ) * realQuadForm lyapP w +
            ((1 / 99 : ℝ) ^ 2 / (1 / 200 : ℝ)) *
              realQuadForm (feasibleM1ᵀ * lyapP * feasibleM1) w := by
          rw [norm_sq_mulVec_eq_realQuadForm, norm_sq_mulVec_eq_realQuadForm]
          have hM1P :
              (lyapFactor * feasibleM1)ᵀ * (lyapFactor * feasibleM1) =
                feasibleM1ᵀ * lyapP * feasibleM1 := by
            rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc feasibleM1ᵀ, lyapP]
          rw [← lyapP, hM1P]
  have hlhs_split :
      2 * (∑ k : Fin 8, (conj (uVec k) * ((z + (1 / 50 : ℂ)) • uVec) k).re) =
        2 * (∑ k : Fin 8, (conj (uVec k) * yVec k).re) +
          2 * (∑ k : Fin 8, (conj (uVec k) * (((ζ - 1) • vVec) k)).re) := by
    rw [← hshift_eq]
    simp only [Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib, mul_add]
  have hQ_pos : 0 < realQuadForm lyapQ w :=
    realQuadForm_pos_of_strictDiagDom lyapQ_transpose lyapQ_strictDiagDom hw
  have hQ_rel :
      realQuadForm lyapQ w =
        -(realQuadForm (shiftedAᵀ * lyapP + lyapP * shiftedA) w +
          (1 / 200 : ℝ) * realQuadForm lyapP w +
          ((1 / 99 : ℝ) ^ 2 / (1 / 200 : ℝ)) *
            realQuadForm (feasibleM1ᵀ * lyapP * feasibleM1) w) := by
    simp only [lyapQ, realQuadForm_neg, realQuadForm_add, realQuadForm_smul]
  have hrhs_pos : 0 < 2 * (z.re + 1 / 50) * realQuadForm lyapP w := by nlinarith
  linarith

/-- Joint feasibility and negative spectral abscissa theorem for the synthesized 3-mass
non-collocated delayed-resonator system: at the unique minimum-nonnegative-delay pair
`(g₀, τ₀) = drMinDelayPair Q 1`, the characteristic root set is nonempty, bounded above in real
part, and its spectral abscissa satisfies `sSup ≤ -1 / 50 < 0`. -/
theorem feasibleThreeMass_spectralAbscissa_le :
    let Q := drTransferQActionReaction feasibleThreeMassChain feasibleThreeMassResonator 0 1
      feasibleThreeMassOmega
    let τ₀ := (drMinDelayPair Q feasibleThreeMassOmega).2
    let specRe : Set ℝ :=
      Complex.re '' {z : ℂ |
        (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) -
          (feasibleM0.map Complex.ofReal +
            Complex.exp (-z * (τ₀ : ℂ)) • feasibleM1.map Complex.ofReal)).det = 0}
    specRe.Nonempty ∧ BddAbove specRe ∧ sSup specRe ≤ -1 / 50 := by
  intro Q τ₀ specRe
  obtain ⟨hτ_pos, hτ_lt⟩ := feasibleThreeMass_drMinDelayPair_snd_bounds
  obtain ⟨x₀, _, hx₀⟩ := feasible_exists_charRoot τ₀
  have hne : specRe.Nonempty := ⟨x₀, ⟨(x₀ : ℂ), hx₀, Complex.ofReal_re x₀⟩⟩
  have hub : ∀ r ∈ specRe, r ≤ -1 / 50 := by
    rintro _ ⟨z, hz, rfl⟩
    exact feasible_charRoot_re_le hτ_pos.le hτ_lt.le hz
  exact ⟨hne, ⟨-1 / 50, hub⟩, csSup_le hne hub⟩

end Papers.arxiv_2505_23608
