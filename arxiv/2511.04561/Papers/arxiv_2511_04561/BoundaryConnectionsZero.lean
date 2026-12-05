module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.MobiusAction
public import Papers.arxiv_2511_04561.StableNodalCurves

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Boundary Connections on `A₀`, `Q⁰`, `Q^∞`, and `B₀¹` (`Section 4.3`, Part 1)

Formalization of Section 4.3 (`\label{cononbou}`, lines 1080–1221) of Mattia Morbello's paper
`arXiv:2511.04561`: gauge normalizations, Möbius pullback and fraction-cancellation limit helpers
(`div_sub_eq_div`), and boundary limit connections and nodal residual spectral data on `A₀`, `Q⁰`,
`Q^∞`, and `B₀¹` under standard Lean axioms. See `BoundaryConnectionsInfty.lean` for `Q¹`, `B_∞⁰`,
`B_∞^∞`, and `A_∞`.
-/

public section

open Complex Filter Function Matrix Set Topology

namespace Papers.arxiv_2511_04561

/-! ### 1. Gauge Normalizations, Möbius Pullbacks, and Limit Helpers -/

/-- Constant diagonal holomorphic gauge matrix `G(s) = diag(1, s) ∈ GL₂(ℂ)` for `s ≠ 0`. -/
noncomputable def diagGauge (s : ℂ) (hs : s ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℂ), 0; 0, s]
    (by simpa [Matrix.det_fin_two] using hs)

/-- Constant-diagonal gauge conjugation `G(s)⁻¹ M G(s)` for `G(s) = diag(1, s)`: fixes diagonal
entries, scales `(0, 1)` by `s`, and scales `(1, 0)` by `s⁻¹`. -/
noncomputable def diagConj (s : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 0 0, s * M 0 1; s⁻¹ * M 1 0, M 1 1]

theorem diagConj_def (s : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagConj s M = !![M 0 0, s * M 0 1; s⁻¹ * M 1 0, M 1 1] := by rfl

/-- For `s ≠ 0`, `diagConj s M` equals the matrix conjugation `G(s)⁻¹ * M * G(s)`. -/
theorem diagConj_eq_gauge (s : ℂ) (hs : s ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagConj s M =
      ((diagGauge s hs)⁻¹ : GL (Fin 2) ℂ) * M * (diagGauge s hs : GL (Fin 2) ℂ) := by
  let B : GL (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℂ), 0; 0, s⁻¹]
      (by simpa [Matrix.det_fin_two] using inv_ne_zero hs)
  have hinv : (diagGauge s hs)⁻¹ = B := by
    refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, diagGauge, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hs]
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagConj, B, diagGauge, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      mul_comm, mul_inv_cancel_left₀ hs]

/-- Pointwise evaluation of the pullback `f^* Ω` of a matrix-valued `1`-form `Ω(x) dx` along a
coordinate map `x = f(X)` with derivative `df(X) = f'(X)`: `(f^* Ω)(X) = f'(X) • Ω(f(X))`. -/
noncomputable def pullbackEval (f df : ℂ → ℂ) (Ω : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (X : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  df X • Ω (f X)

theorem pullbackEval_def (f df : ℂ → ℂ) (Ω : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (X : ℂ) :
    pullbackEval f df Ω X = df X • Ω (f X) := by rfl

/-- Forward Möbius map `x ↦ (a x + b) / (c x + d)`. -/
noncomputable def mobiusEval (a b c d x : ℂ) : ℂ := (a * x + b) / (c * x + d)

/-- Inverse Möbius map `X ↦ (d X - b) / (-c X + a)` solving `mobiusEval a b c d x = X`. -/
noncomputable def mobiusInvEval (a b c d X : ℂ) : ℂ := (d * X - b) / (-c * X + a)

/-- Complex derivative `(a d - b c) / (-c X + a)²` of `mobiusInvEval a b c d`. -/
noncomputable def mobiusInvDeriv (a b c d X : ℂ) : ℂ := (a * d - b * c) / (-c * X + a) ^ 2

theorem mobiusInvEval_eq (a b c d X : ℂ) :
    mobiusInvEval a b c d X = (d * X - b) / (a - c * X) := by
  rw [mobiusInvEval]; congr 1; ring

theorem mobiusInvDeriv_eq (a b c d X : ℂ) :
    mobiusInvDeriv a b c d X = (a * d - b * c) / (a - c * X) ^ 2 := by
  rw [mobiusInvDeriv]; congr 1; ring

theorem mobiusEval_mobiusInvEval {a b c d X : ℂ} (hdet : a * d - b * c ≠ 0)
    (hden : -c * X + a ≠ 0) :
    mobiusEval a b c d (mobiusInvEval a b c d X) = X := by
  have hden' : a - c * X ≠ 0 := by rwa [show a - c * X = -c * X + a by ring]
  have heq : c * ((d * X - b) / (a - c * X)) + d = (a * d - b * c) / (a - c * X) := by
    field_simp [hden']; ring
  rw [mobiusEval, mobiusInvEval_eq, heq]
  have hnum : a * ((d * X - b) / (a - c * X)) + b = (a * d - b * c) * X / (a - c * X) := by
    rw [mul_div_assoc', div_add' _ _ _ hden']; congr 1; ring
  rw [hnum, div_div_div_cancel_right₀ hden', mul_div_cancel_left₀ X hdet]

theorem hasDerivAt_mobiusInvEval (a b c d : ℂ) {X : ℂ} (hden : -c * X + a ≠ 0) :
    HasDerivAt (mobiusInvEval a b c d) (mobiusInvDeriv a b c d X) X := by
  have h1 : HasDerivAt (fun z : ℂ ↦ d * z - b) d X := by
    simpa using ((hasDerivAt_id' X).const_mul d).sub_const b
  have h2 : HasDerivAt (fun z : ℂ ↦ -c * z + a) (-c) X := by
    simpa using ((hasDerivAt_id' X).const_mul (-c)).add_const a
  refine (h1.div h2 hden).congr_deriv ?_
  rw [mobiusInvDeriv]; ring

/-- Unconstrained accessory parameter `K̂(t, q, pHat)` extending `hatK` to `(t, q, pHat) ∈ ℂ³`. -/
noncomputable def hatKRaw (κ : SpectralData) (t q pHat : ℂ) : ℂ :=
  pHat ^ 2 / (q * (q - 1) ^ 2) +
    (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * pHat / (q * (q - 1) ^ 2) +
    κ.rhoV * q

/-- Unconstrained Diarra–Loray connection matrix `Ω₀(x; t, q, pHat)` for `(t, q, pHat, x) ∈ ℂ⁴`. -/
noncomputable def pvOmegaRaw (κ : SpectralData) (t q pHat x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1) ^ 2);
     -κ.rhoV * x + pHat / (x - q) + hatKRaw κ t q pHat,
     t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q)]

/-- On the open moduli locus (`t ∈ ℂˣ`, `q ≠ 0, 1`, `x ≠ 0, 1`), `pvOmegaRaw` agrees identically
with `pvOmegaZeroEval`. -/
theorem pvOmegaRaw_eq_pvOmegaZeroEval (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat x : ℂ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    pvOmegaRaw κ (t : ℂ) q.1 pHat x = pvOmegaZeroEval κ t q pHat x := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  rw [pvOmegaZeroEval_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pvOmegaRaw]
  · simp only [pvOmegaRaw, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hx0, hx1']; ring
  · simp only [pvOmegaRaw, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hatK_eq, hatKRaw]
  · simp [pvOmegaRaw]

/-- Leading order-`2` Laurent coefficient `c₂ = lim_{x → a} (x - a)² R(Ω(x))` of the quadratic
discriminant `R(Ω) = (tr Ω)² - 4 det Ω` at a regular/simple-pole nodal singularity `x = a`. -/
def HasSimplePoleDiscCoeff (Ω : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (a c₂ : ℂ) : Prop :=
  Tendsto (fun x : ℂ ↦ (x - a) ^ 2 * connDiscriminant (Ω x)) (𝓝[≠] a) (𝓝 c₂)

/-- Order-`4` and order-`3` Laurent coefficients `(c₄, c₃)` of `R(Ω) = c₄ (x - a)⁻⁴ + c₃ (x - a)⁻³
+ O((x - a)⁻²)` at a double-pole nodal singularity `x = a` (`\label{formresspec}`). -/
def HasDoublePoleDiscLaurent (Ω : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (a c₄ c₃ : ℂ) : Prop :=
  Tendsto (fun x : ℂ ↦ (x - a) ^ 4 * connDiscriminant (Ω x)) (𝓝[≠] a) (𝓝 c₄) ∧
  Tendsto (fun x : ℂ ↦ ((x - a) ^ 4 * connDiscriminant (Ω x) - c₄) / (x - a)) (𝓝[≠] a) (𝓝 c₃)

theorem hasDoublePoleDiscLaurent_iff (Ω : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (a c₄ c₃ : ℂ) :
    HasDoublePoleDiscLaurent Ω a c₄ c₃ ↔
      Tendsto (fun x : ℂ ↦ (x - a) ^ 4 * connDiscriminant (Ω x)) (𝓝[≠] a) (𝓝 c₄) ∧
      Tendsto (fun x : ℂ ↦ ((x - a) ^ 4 * connDiscriminant (Ω x) - c₄) / (x - a)) (𝓝[≠] a)
        (𝓝 c₃) := by rfl

/-- Extracting the residual spectral datum `α₁ = -c₃ / (2 α₂)` from `HasDoublePoleDiscLaurent`
under the PV sign convention `λ - μ = α₂ (x - a)⁻² - α₁ (x - a)⁻¹ + O(1)`, matching
`doublePole_laurent_discriminant_eq` and `main.tex` eq. `\label{formresspec}`. -/
theorem doublePole_residualSpectralDatum_of_laurent {Ω : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {a α₂ α₁ : ℂ} (hα₂ : α₂ ≠ 0)
    (h : HasDoublePoleDiscLaurent Ω a (α₂ ^ 2) (-2 * α₂ * α₁)) :
    Tendsto (fun x : ℂ ↦
      -(((x - a) ^ 4 * connDiscriminant (Ω x) - α₂ ^ 2) / (x - a)) / (2 * α₂))
      (𝓝[≠] a) (𝓝 α₁) := by
  have hlim : Tendsto (fun x : ℂ ↦
      -(((x - a) ^ 4 * connDiscriminant (Ω x) - α₂ ^ 2) / (x - a)) / (2 * α₂))
      (𝓝[≠] a) (𝓝 (-(-2 * α₂ * α₁) / (2 * α₂))) :=
    h.2.neg.div_const (2 * α₂)
  rwa [show -(-2 * α₂ * α₁) / (2 * α₂) = α₁ by field_simp [hα₂]] at hlim

theorem tendsto_matrix2_iff {l : Filter ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {L : Matrix (Fin 2) (Fin 2) ℂ} :
    Tendsto F l (𝓝 L) ↔
      Tendsto (fun u ↦ F u 0 0) l (𝓝 (L 0 0)) ∧
      Tendsto (fun u ↦ F u 0 1) l (𝓝 (L 0 1)) ∧
      Tendsto (fun u ↦ F u 1 0) l (𝓝 (L 1 0)) ∧
      Tendsto (fun u ↦ F u 1 1) l (𝓝 (L 1 1)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact ((continuous_apply _).comp (continuous_apply _)).continuousAt.tendsto.comp h
  · rintro ⟨h00, h01, h10, h11⟩
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;> assumption

theorem tendsto_nhdsNE_of_continuousAt {f g : ℂ → ℂ} {a L : ℂ}
    (hg : ContinuousAt g a) (hga : g a = L) (hfg : f =ᶠ[𝓝[≠] a] g) :
    Tendsto f (𝓝[≠] a) (𝓝 L) :=
  (hga ▸ hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg.symm

theorem eventually_ne_self_nhdsNE (a : ℂ) : ∀ᶠ u : ℂ in 𝓝[≠] a, u ≠ a :=
  self_mem_nhdsWithin

theorem eventually_sub_ne_zero_nhdsNE (a : ℂ) : ∀ᶠ u : ℂ in 𝓝[≠] a, u - a ≠ 0 :=
  (eventually_ne_self_nhdsNE a).mono fun _ h ↦ sub_ne_zero.mpr h

theorem eventually_ne_zero_nhdsNE {p : ℂ → ℂ} {a : ℂ}
    (hp : ContinuousAt p a) (ha : p a ≠ 0) :
    ∀ᶠ u in 𝓝[≠] a, p u ≠ 0 :=
  nhdsWithin_le_nhds (hp.eventually_ne ha)

theorem tendsto_nhdsNE_one_of_continuousAt {f g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 1) (hg1 : g 1 = L)
    (h : ∀ q : ℂ, q ≠ 0 → q - 1 ≠ 0 → f q = g q) :
    Tendsto f (𝓝[≠] 1) (𝓝 L) :=
  tendsto_nhdsNE_of_continuousAt hg hg1 (by
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1,
      eventually_ne_zero_nhdsNE (p := fun q : ℂ ↦ q) continuous_id.continuousAt one_ne_zero]
      with q hq1 hq0
    exact h q hq0 hq1)

private theorem tendsto_nhdsNE_zero_of_continuousAt {f g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 0) (hg0 : g 0 = L)
    (h : ∀ q : ℂ, q ≠ 0 → q - 1 ≠ 0 → f q = g q) :
    Tendsto f (𝓝[≠] 0) (𝓝 L) :=
  tendsto_nhdsNE_of_continuousAt hg hg0 (by
    filter_upwards [eventually_ne_self_nhdsNE 0,
      eventually_ne_zero_nhdsNE (p := fun q : ℂ ↦ q - 1) (by fun_prop) (by norm_num)]
      with q hq0 hq1
    exact h q hq0 hq1)

theorem div_sub_eq_div {a b d c : ℂ} (hd : d ≠ 0) (h : a - b * d = c) :
    a / d - b = c / d := by
  rw [div_sub' hd, mul_comm d b, h]

private theorem pvOmegaRaw_apply_00 (κ : SpectralData) (t q pHat x : ℂ) :
    pvOmegaRaw κ t q pHat x 0 0 = 0 := by rfl

theorem pvOmegaRaw_apply_01 (κ : SpectralData) (t q pHat x : ℂ) :
    pvOmegaRaw κ t q pHat x 0 1 = 1 / (x * (x - 1) ^ 2) := by rfl

theorem pvOmegaRaw_apply_10 (κ : SpectralData) (t q pHat x : ℂ) :
    pvOmegaRaw κ t q pHat x 1 0 = -κ.rhoV * x + pHat / (x - q) + hatKRaw κ t q pHat := by rfl

theorem pvOmegaRaw_apply_11 (κ : SpectralData) (t q pHat x : ℂ) :
    pvOmegaRaw κ t q pHat x 1 1 =
      t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q) := by rfl

private theorem diagConj_apply_00 (s : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagConj s M 0 0 = M 0 0 := by rfl

theorem diagConj_apply_01 (s : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagConj s M 0 1 = s * M 0 1 := by rfl

theorem diagConj_apply_10 (s : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagConj s M 1 0 = s⁻¹ * M 1 0 := by rfl

theorem diagConj_apply_11 (s : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagConj s M 1 1 = M 1 1 := by rfl

theorem pullbackEval_apply (f df : ℂ → ℂ) (Ω : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (X : ℂ) (i j : Fin 2) :
    pullbackEval f df Ω X i j = df X * Ω (f X) i j := by rfl

theorem tendsto_mul_sub_zero_of_tendsto {f : ℂ → ℂ} {a L : ℂ}
    (hL : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun u ↦ (u - a) * f u) (𝓝[≠] a) (𝓝 0) := by
  have hsub : Tendsto (fun u : ℂ ↦ u - a) (𝓝[≠] a) (𝓝 0) := by
    simpa using ((continuous_sub_right a).continuousAt (x := a)).tendsto.mono_left
      nhdsWithin_le_nhds
  simpa using hsub.mul hL

theorem tendsto_mul_sub_sq_zero_of_tendsto {f : ℂ → ℂ} {a L : ℂ}
    (hL : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun u ↦ (u - a) ^ 2 * f u) (𝓝[≠] a) (𝓝 0) := by
  have hsub : Tendsto (fun u : ℂ ↦ (u - a) ^ 2) (𝓝[≠] a) (𝓝 0) := by
    have hc : Continuous (fun u : ℂ ↦ (u - a) ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds
  simpa using hsub.mul hL

theorem connDiscriminant_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    connDiscriminant M = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by
  rw [connDiscriminant_def, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-! ### 2. Connections on `A₀` (`main.tex`, lines 1089–1121) -/

/-- Direct limit connection `Ω₀^{t=0} = lim_{t → 0} Ω₀` on the upper component of `A₀`
(`main.tex`, line 1092). -/
noncomputable def omegaA0Direct (κ : SpectralData) (q pHat x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1) ^ 2);
     -κ.rhoV * x + pHat / (x - q) + hatKRaw κ 0 q pHat,
     -κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q)]

/-- Direct limit `lim_{t → 0} Ω₀(x; t, q, pHat) = Ω₀^{t=0}` (`main.tex`, line 1092). -/
theorem tendsto_omegaA0Direct (κ : SpectralData) {q x : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (pHat : ℂ) :
    Tendsto (fun t : ℂ ↦ pvOmegaRaw κ t q pHat x) (𝓝[≠] 0) (𝓝 (omegaA0Direct κ q pHat x)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [tendsto_matrix2_iff]
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun t ↦ -κ.rhoV * x + pHat / (x - q) + hatKRaw κ t q pHat) ?_ rfl .rfl
    unfold hatKRaw
    fun_prop (disch := simp [hq0, hq1'])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun t ↦ t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q)) ?_
      (by simp [omegaA0Direct]; ring) .rfl
    fun_prop

/-- Connection matrix obtained from `Ω₀^{t=0}` after the elementary transformation `diag(1, x - 1)`
based at `x = 1`, reducing the double pole at `x = 1` to a simple pole (`main.tex`, line 1093). -/
noncomputable def omegaA0DirectElm (κ : SpectralData) (q pHat x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1));
     (-κ.rhoV * x + pHat / (x - q) + hatKRaw κ 0 q pHat) / (x - 1),
     (-κ.κ₁ + 1) / (x - 1) - κ.κ₀ / x - 1 / (x - q)]

/-- Exact elementary gauge identity `G⁻¹ Ω₀^{t=0} G + G⁻¹ G' = omegaA0DirectElm` for
`G(x) = diag(1, x - 1)`, confirming that `x = 1` becomes a simple pole (`main.tex`, line 1093). -/
theorem omegaA0DirectElm_eq (κ : SpectralData) {q x : ℂ} (hx1 : x ≠ 1) (pHat : ℂ) :
    let hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    let G := diagGauge (x - 1) hx1'
    let dG : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    (G⁻¹ : GL (Fin 2) ℂ) * omegaA0Direct κ q pHat x * (G : GL (Fin 2) ℂ) +
        (G⁻¹ : GL (Fin 2) ℂ) * dG =
      omegaA0DirectElm κ q pHat x := by
  intro hx1' G dG
  rw [← diagConj_eq_gauge (x - 1) hx1']
  have hinv : ((G⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * dG =
      !![0, 0; 0, (x - 1)⁻¹] := by
    let B : GL (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℂ), 0; 0, (x - 1)⁻¹]
        (by simpa [Matrix.det_fin_two] using inv_ne_zero hx1')
    have hGinv : G⁻¹ = B := by
      refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, G, diagGauge, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hx1']
    rw [hGinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, dG, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagConj, omegaA0Direct, omegaA0DirectElm]
  · simp only [Matrix.add_apply, diagConj, omegaA0Direct, omegaA0DirectElm, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero]
    field_simp [hx1']
  · simp only [Matrix.add_apply, diagConj, omegaA0Direct, omegaA0DirectElm, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero]
    ring
  · simp only [Matrix.add_apply, diagConj, omegaA0Direct, omegaA0DirectElm, Matrix.of_apply,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : -κ.κ₁ / (x - 1) + (x - 1)⁻¹ = (-κ.κ₁ + 1) / (x - 1) := by
      rw [← one_div, ← add_div]
    linear_combination h1

/-- Pullback limit connection `Ω₀^{f_{A₀}} = lim_{t → 0} diagConj t (f_{A₀}^* Ω₀)` on the rigid
component of `A₀` (`main.tex`, lines 1095–1099). -/
noncomputable def omegaA0Pullback (κ : SpectralData) (q pHat X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (X - 1) ^ 2;
     κ.rhoV * (q - 1) / X ^ 2 - pHat * (pHat - κ.κ₁ + 1) / ((q - 1) * X ^ 2) +
       pHat ^ 2 / ((q - 1) ^ 2 * X ^ 2) + pHat * (pHat + κ.κ₀) / (q * X ^ 2),
     1 / (X - 1) ^ 2 + κ.κ₁ / X - κ.κ₁ / (X - 1)]

theorem fA0_eq_mobiusEval (t x : ℂ) :
    fA0 t x = mobiusEval t t (t - 2) (t + 2) x := by
  rw [fA0_def, mobiusEval]; congr 1 <;> ring

/-- Pullback limit on `A₀` (`main.tex`, lines 1095–1099) under the constant diagonal gauge
normalization `G(t) = diag(1, t)`. -/
theorem tendsto_omegaA0Pullback (κ : SpectralData) {q X : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) (pHat : ℂ) :
    Tendsto
      (fun t : ℂ ↦ diagConj t (pullbackEval (mobiusInvEval t t (t - 2) (t + 2))
        (mobiusInvDeriv t t (t - 2) (t + 2)) (pvOmegaRaw κ t q pHat) X))
      (𝓝[≠] 0) (𝓝 (omegaA0Pullback κ q pHat X)) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h2X : (2 : ℂ) * X ≠ 0 := mul_ne_zero two_ne_zero hX0
  have h2X1q : (2 : ℂ) * X - q * (2 * X) ≠ 0 := by
    rw [show (2 : ℂ) * X - q * (2 * X) = 2 * X * (1 - q) by ring]
    exact mul_ne_zero h2X (sub_ne_zero.mpr hq1.symm)
  have hD : ∀ᶠ t : ℂ in 𝓝[≠] 0, t - (t - 2) * X ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using h2X)
  have hN : ∀ᶠ t : ℂ in 𝓝[≠] 0, (t + 2) * X - t ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using h2X)
  have hQ : ∀ᶠ t : ℂ in 𝓝[≠] 0, ((t + 2) * X - t) - q * (t - (t - 2) * X) ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using h2X1q)
  rw [tendsto_matrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ by
      simp [diagConj, pullbackEval, pvOmegaRaw, omegaA0Pullback])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun t ↦ (t - (t - 2) * X) / (((t + 2) * X - t) * (X - 1) ^ 2))
      (by fun_prop (disch := simp [h2X, hX1']))
      (by simp [omegaA0Pullback]; field_simp [hX0, hX1']) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hN] with t ht hDt hNt
    rw [diagConj_apply_01, pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDt (c := 2 * t * (X - 1)) (by ring)]
    field_simp [ht, hDt, hNt, hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun t ↦ (4 / (t - (t - 2) * X) ^ 2) *
        (-κ.rhoV * (((t + 2) * X - t) / (t - (t - 2) * X)) +
          pHat * (t - (t - 2) * X) / (((t + 2) * X - t) - q * (t - (t - 2) * X)) +
          hatKRaw κ t q pHat))
      (by unfold hatKRaw; fun_prop (disch := simp [h2X, h2X1q, hq0, hq1']))
      (by
        simp only [omegaA0Pullback, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, hatKRaw]
        have h1 : (0 + 2) * X - 0 - q * (0 - (0 - 2) * X) = 2 * X * (1 - q) := by ring
        have h2 : (0 : ℂ) - (0 - 2) * X = 2 * X := by ring
        rw [h1, h2]
        field_simp [hq0, hq1', hX0, sub_ne_zero.mpr hq1.symm]; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hQ] with t ht hDt hQt
    rw [diagConj_apply_10, pullbackEval_apply, pvOmegaRaw_apply_10, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDt (c := ((t + 2) * X - t) - q * (t - (t - 2) * X)) (by ring)]
    field_simp [ht, hDt, hQt]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun t ↦ 1 / (X - 1) ^ 2 - 2 * κ.κ₁ / ((t - (t - 2) * X) * (X - 1)) -
        4 * t * κ.κ₀ / ((t - (t - 2) * X) * ((t + 2) * X - t)) -
        4 * t / ((t - (t - 2) * X) * (((t + 2) * X - t) - q * (t - (t - 2) * X))))
      (by fun_prop (disch := simp [h2X, h2X1q, hX1']))
      (by
        simp only [omegaA0Pullback, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hX0, hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hD, hN, hQ] with t ht hDt hNt hQt
    rw [diagConj_apply_11, pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    rw [div_sub_eq_div hDt (c := 2 * t * (X - 1)) (by ring)]
    rw [div_sub_eq_div hDt (c := ((t + 2) * X - t) - q * (t - (t - 2) * X)) (by ring)]
    field_simp [ht, hDt, hNt, hQt, hX1']; ring

/-- Connection matrix obtained from `Ω₀^{f_{A₀}}` after the elementary transformation `diag(1, 1/X)`
based at `X = 0` (`main.tex`, lines 1107–1111 verbatim). -/
noncomputable def omegaA0PullbackElm (κ : SpectralData) (q pHat X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (X * (X - 1) ^ 2);
     κ.rhoV * (q - 1) / X - pHat * (pHat - κ.κ₁ + 1) / ((q - 1) * X) +
       pHat ^ 2 / ((q - 1) ^ 2 * X) + pHat * (pHat + κ.κ₀) / (q * X),
     1 / (X - 1) ^ 2 + (κ.κ₁ - 1) / X - κ.κ₁ / (X - 1)]

/-- Exact elementary gauge identity `G⁻¹ Ω₀^{f_{A₀}} G + G⁻¹ G' = omegaA0PullbackElm` for
`G(X) = diag(1, 1/X)`, matching `main.tex`, lines 1107–1111 verbatim. -/
theorem omegaA0PullbackElm_eq (κ : SpectralData) {q X : ℂ} (hX0 : X ≠ 0) (pHat : ℂ) :
    let G := diagGauge X⁻¹ (inv_ne_zero hX0)
    let dG : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, -1 / X ^ 2]
    (G⁻¹ : GL (Fin 2) ℂ) * omegaA0Pullback κ q pHat X * (G : GL (Fin 2) ℂ) +
        (G⁻¹ : GL (Fin 2) ℂ) * dG =
      omegaA0PullbackElm κ q pHat X := by
  intro G dG
  rw [← diagConj_eq_gauge X⁻¹ (inv_ne_zero hX0)]
  have hinv : ((G⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * dG = !![0, 0; 0, -1 / X] := by
    let B : GL (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℂ), 0; 0, X]
        (by simpa [Matrix.det_fin_two] using hX0)
    have hGinv : G⁻¹ = B := by
      refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, G, diagGauge, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hX0]
    rw [hGinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, dG, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hX0]
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagConj, omegaA0Pullback, omegaA0PullbackElm]
  · simp only [Matrix.add_apply, diagConj, omegaA0Pullback, omegaA0PullbackElm, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero]
    field_simp [hX0]
  · simp only [Matrix.add_apply, diagConj, omegaA0Pullback, omegaA0PullbackElm, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero, inv_inv]
    have h1 : ∀ a b : ℂ, X * (a / (b * X ^ 2)) = a / (b * X) := fun a b ↦ by
      rw [mul_div_assoc', mul_comm b (X ^ 2), pow_two, mul_assoc,
        mul_div_mul_left _ _ hX0, mul_comm X b]
    have h2 : ∀ a : ℂ, X * (a / X ^ 2) = a / X := fun a ↦ by
      rw [pow_two, mul_div_assoc', mul_div_mul_left _ _ hX0]
    rw [mul_add, mul_add, mul_sub, h2, h1, h1, h1]
  · simp only [Matrix.add_apply, diagConj, omegaA0Pullback, omegaA0PullbackElm, Matrix.of_apply,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : κ.κ₁ / X + -1 / X = (κ.κ₁ - 1) / X := by rw [← add_div]; ring
    linear_combination h1

/-- Nodal quadratic discriminant spectral datum on `A₀` (`main.tex`, line 1117). -/
noncomputable def nodalSpectralDatumA0 (κ : SpectralData) (q pHat : ℂ) : ℂ :=
  4 * κ.rhoV * (q - 1) + κ.κ₁ ^ 2 - 4 * pHat * (pHat - κ.κ₁ + 1) / (q - 1) +
    4 * pHat ^ 2 / (q - 1) ^ 2 + 4 * pHat * (pHat + κ.κ₀) / q

/-- **Proposition (Nodal residual spectral datum on `A₀`, `main.tex`, lines 1115–1121).** Both
`Ω₀^{t=0}` at `x = 1` and `Ω₀^{f_{A₀}}` at `X = 0` share the exact same nodal quadratic
discriminant leading term `nodalSpectralDatumA0 κ q pHat`. -/
theorem nodalSpectralDatum_A0 (κ : SpectralData) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (pHat : ℂ) :
    HasSimplePoleDiscCoeff (omegaA0Direct κ q pHat) 1 (nodalSpectralDatumA0 κ q pHat) ∧
    HasSimplePoleDiscCoeff (omegaA0Pullback κ q pHat) 0 (nodalSpectralDatumA0 κ q pHat) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  constructor
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun x ↦ (-κ.κ₁ - κ.κ₀ * (x - 1) / x - (x - 1) / (x - q)) ^ 2 +
        4 * (-κ.rhoV * x + pHat / (x - q) + hatKRaw κ 0 q pHat) / x)
      (by fun_prop (disch := simp))
      (by
        simp only [nodalSpectralDatumA0, hatKRaw]
        field_simp [hq0, hq1', h1q]; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1,
      eventually_ne_zero_nhdsNE (p := fun x : ℂ ↦ x) continuous_id.continuousAt one_ne_zero,
      eventually_ne_zero_nhdsNE (p := fun x ↦ x - q) (by fun_prop) h1q] with x hx1' hx0 hxq
    rw [connDiscriminant_fin_two]
    simp only [omegaA0Direct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hx0, hx1', hxq]; ring
  · set c : ℂ := κ.rhoV * (q - 1) - pHat * (pHat - κ.κ₁ + 1) / (q - 1) +
      pHat ^ 2 / (q - 1) ^ 2 + pHat * (pHat + κ.κ₀) / q
    refine tendsto_nhdsNE_zero_of_continuousAt
      (g := fun X ↦ (X / (X - 1) ^ 2 + κ.κ₁ - κ.κ₁ * X / (X - 1)) ^ 2 +
        4 * c / (X - 1) ^ 2)
      (by fun_prop (disch := norm_num))
      (by simp only [c, nodalSpectralDatumA0]; field_simp [hq0, hq1']; ring) fun X hX0 hX1 ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaA0Pullback, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    have hc_eq : κ.rhoV * (q - 1) / X ^ 2 - pHat * (pHat - κ.κ₁ + 1) / ((q - 1) * X ^ 2) +
        pHat ^ 2 / ((q - 1) ^ 2 * X ^ 2) + pHat * (pHat + κ.κ₀) / (q * X ^ 2) = c / X ^ 2 := by
      dsimp only [c]; field_simp [hq0, hq1', hX0]
    rw [hc_eq]
    field_simp [hX0, hX1]; ring

/-! ### 3. Connections on `Q⁰` and `Q^∞` (`main.tex`, lines 1124–1180) -/

/-- Direct limit connection on `Q⁰` along `pHat = α₀⁻ q` (`β = 0`, `main.tex`, lines 1136–1140). -/
noncomputable def omegaQ0DirectMinus (κ : SpectralData) (t α₀m x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1) ^ 2);
     α₀m * κ.κ₀ - x * κ.rhoV,
     (-κ.κ₀ - 1) / x - κ.κ₁ / (x - 1) + t / (x - 1) ^ 2]

/-- Direct limit connection on `Q⁰` along `pHat = α₀⁺ q - κ₀` (`β = -κ₀`, `main.tex`,
lines 1143–1147). -/
noncomputable def omegaQ0DirectPlus (κ : SpectralData) (t α₀p x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1) ^ 2);
     2 * κ.κ₀ ^ 2 + (-α₀p + t + κ.κ₁ - 1 / x) * κ.κ₀ - x * κ.rhoV,
     (-κ.κ₀ - 1) / x + (-κ.κ₁) / (x - 1) + t / (x - 1) ^ 2]

/-- **Lemma (`\label{Q0}`, `β = 0` branch, `main.tex`, lines 1136–1140).** -/
theorem tendsto_omegaQ0DirectMinus (κ : SpectralData) (t α₀m : ℂ) {x : ℂ} (hx0 : x ≠ 0) :
    Tendsto (fun q : ℂ ↦ pvOmegaRaw κ t q (α₀m * q) x) (𝓝[≠] 0)
      (𝓝 (omegaQ0DirectMinus κ t α₀m x)) := by
  rw [tendsto_matrix2_iff]
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · refine tendsto_nhdsNE_zero_of_continuousAt
      (g := fun q ↦ -κ.rhoV * x + α₀m * q / (x - q) +
        (α₀m ^ 2 * q + (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * α₀m) / (q - 1) ^ 2 +
        κ.rhoV * q)
      (by fun_prop (disch := simp [hx0]))
      (by simp [omegaQ0DirectMinus]; ring) fun q hq0 hq1 ↦ ?_
    rw [pvOmegaRaw_apply_10, hatKRaw]
    field_simp [hq0, hq1]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q))
      (by fun_prop (disch := simp [hx0]))
      (by
        simp only [omegaQ0DirectMinus, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, sub_zero]
        ring) .rfl

/-- **Lemma (`\label{Q0}`, `β = -κ₀` branch, `main.tex`, lines 1143–1147).** -/
theorem tendsto_omegaQ0DirectPlus (κ : SpectralData) (t α₀p : ℂ) {x : ℂ} (hx0 : x ≠ 0) :
    Tendsto (fun q : ℂ ↦ pvOmegaRaw κ t q (α₀p * q - κ.κ₀) x) (𝓝[≠] 0)
      (𝓝 (omegaQ0DirectPlus κ t α₀p x)) := by
  rw [tendsto_matrix2_iff]
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · refine tendsto_nhdsNE_zero_of_continuousAt
      (g := fun q ↦ -κ.rhoV * x + (α₀p * q - κ.κ₀) / (x - q) +
        (α₀p ^ 2 * q - 2 * α₀p * κ.κ₀ +
          (κ.κ₀ * (q - 2) + κ.κ₁ * (q - 1) - t) * (α₀p * q - κ.κ₀) + κ.κ₀ * α₀p) / (q - 1) ^ 2 +
        κ.rhoV * q)
      (by fun_prop (disch := simp [hx0]))
      (by
        simp only [omegaQ0DirectPlus, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_fin_one]
        field_simp [hx0]; ring) fun q hq0 hq1 ↦ ?_
    rw [pvOmegaRaw_apply_10, hatKRaw]
    field_simp [hq0, hq1]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q))
      (by fun_prop (disch := simp [hx0]))
      (by
        simp only [omegaQ0DirectPlus, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, sub_zero]
        ring) .rfl

/-- **Lemma (`\label{Q0}`, existence criterion, `main.tex`, lines 1129–1149).** Along a linear
trajectory `pHat = α q + β`, `lim_{q → 0} Ω₀(x; t, q, α q + β)` exists if and only if
`β = 0 ∨ β = -κ₀`. -/
theorem exists_tendsto_omegaQ0Direct_iff (κ : SpectralData) (t α β : ℂ) {x : ℂ} (hx0 : x ≠ 0) :
    (∃ L : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun q : ℂ ↦ pvOmegaRaw κ t q (α * q + β) x) (𝓝[≠] 0) (𝓝 L)) ↔
      β = 0 ∨ β = -κ.κ₀ := by
  constructor
  · rintro ⟨L, hL⟩
    have h10 : Tendsto (fun q : ℂ ↦ pvOmegaRaw κ t q (α * q + β) x 1 0) (𝓝[≠] 0) (𝓝 (L 1 0)) :=
      (tendsto_matrix2_iff.mp hL).2.2.1
    have hmul0 : Tendsto (fun q : ℂ ↦ q * pvOmegaRaw κ t q (α * q + β) x 1 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_mul_sub_zero_of_tendsto h10
    have hmul_val : Tendsto (fun q : ℂ ↦ q * pvOmegaRaw κ t q (α * q + β) x 1 0) (𝓝[≠] 0)
        (𝓝 (β * (β + κ.κ₀))) := by
      refine tendsto_nhdsNE_zero_of_continuousAt
        (g := fun q ↦ q * (-κ.rhoV * x + (α * q + β) / (x - q)) +
          ((α * q + β) ^ 2 +
            (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * (α * q + β)) / (q - 1) ^ 2 +
          κ.rhoV * q ^ 2)
        (by fun_prop (disch := simp [hx0])) (by simp; ring) fun q hq0 hq1 ↦ ?_
      rw [pvOmegaRaw_apply_10, hatKRaw]
      field_simp [hq0, hq1]; ring
    have hprod : β * (β + κ.κ₀) = 0 := tendsto_nhds_unique hmul_val hmul0
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  · rintro (rfl | rfl)
    · exact ⟨omegaQ0DirectMinus κ t α x, by simpa using tendsto_omegaQ0DirectMinus κ t α hx0⟩
    · exact ⟨omegaQ0DirectPlus κ t α x, by
        simpa [sub_eq_add_neg] using tendsto_omegaQ0DirectPlus κ t α hx0⟩

/-- Pullback limit connection `Ω₀^{f_{Q⁰}} = lim_{q → 0} f_{Q⁰}^* Ω₀` (`main.tex`,
lines 1159–1163). -/
noncomputable def omegaQ0Pullback (κ : SpectralData) (pHat X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1 / (X * (X - 1));
     -pHat / (X - 1) + -pHat * (pHat + κ.κ₀) / (X - 1) ^ 2,
     -κ.κ₀ / X + (κ.κ₀ + 1) / (X - 1)]

theorem fQ0_eq_mobiusEval (q x : ℂ) :
    fQ0 q x = mobiusEval 1 0 1 (-q) x := by
  rw [fQ0_def, mobiusEval]; simp [sub_eq_add_neg]

/-- **Lemma (`Q⁰` pullback limit, `main.tex`, lines 1154–1165).** Here `s = 1` (no diagonal
rescaling). -/
theorem tendsto_omegaQ0Pullback (κ : SpectralData) (t pHat : ℂ) {X : ℂ}
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) :
    Tendsto
      (fun q : ℂ ↦ pullbackEval (mobiusInvEval 1 0 1 (-q)) (mobiusInvDeriv 1 0 1 (-q))
        (pvOmegaRaw κ t q pHat) X)
      (𝓝[≠] 0) (𝓝 (omegaQ0Pullback κ pHat X)) := by
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have h1X : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX1.symm
  have hq1 : ∀ᶠ q : ℂ in 𝓝[≠] 0, q - 1 ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by norm_num)
  have hx1 : ∀ᶠ q : ℂ in 𝓝[≠] 0, (-q * X) / (1 - X) - 1 ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop (disch := simp [h1X])) (by norm_num)
  rw [tendsto_matrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun q ↦ by
      simp [pullbackEval, pvOmegaRaw, omegaQ0Pullback])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ 1 / (X * (1 - X) * ((-q * X) / (1 - X) - 1) ^ 2))
      (by fun_prop (disch := simp [hX0, h1X]))
      (by
        simp [omegaQ0Pullback]
        field_simp [hX0, hX1', h1X]; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hx1] with q hq0 hxq1
    rw [pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    field_simp [hq0, hX0, h1X, hxq1]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ (-q / (1 - X) ^ 2) * (-κ.rhoV * (-q * X / (1 - X))) - pHat / (X - 1) -
        ((pHat ^ 2 + (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * pHat) / (q - 1) ^ 2 +
          κ.rhoV * q ^ 2) / (1 - X) ^ 2)
      (by fun_prop (disch := simp [h1X]))
      (by
        simp [omegaQ0Pullback]
        field_simp [h1X, hX1']; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hq1] with q hq0 hq1'
    rw [pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div (b := q) h1X (c := -q) (by ring)]
    field_simp [hq0, hq1', h1X, hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ (-q / (1 - X) ^ 2) *
        (t / (-q * X / (1 - X) - 1) ^ 2 - κ.κ₁ / (-q * X / (1 - X) - 1)) -
        κ.κ₀ / (X * (1 - X)) - 1 / (1 - X))
      (by fun_prop (disch := simp [h1X]))
      (by
        simp [omegaQ0Pullback]
        field_simp [hX0, hX1', h1X]; ring) ?_
    filter_upwards [eventually_ne_self_nhdsNE 0, hx1] with q hq0 hxq1
    rw [pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq, mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div (b := q) h1X (c := -q) (by ring)]
    field_simp [hq0, hX0, h1X, hxq1]; ring

/-- **Proposition (`Q⁰` nodal spectral datum for `pHat = 0`, `main.tex`, lines 1170–1175).** -/
theorem nodalSpectralDatum_Q0_zero (κ : SpectralData) (t α₀m : ℂ) :
    HasSimplePoleDiscCoeff (omegaQ0DirectMinus κ t α₀m) 0 ((κ.κ₀ + 1) ^ 2) ∧
    HasSimplePoleDiscCoeff (omegaQ0Pullback κ 0) 1 ((κ.κ₀ + 1) ^ 2) := by
  constructor
  · refine tendsto_nhdsNE_zero_of_continuousAt
      (g := fun x ↦ (-κ.κ₀ - 1 - κ.κ₁ * x / (x - 1) + t * x / (x - 1) ^ 2) ^ 2 +
        4 * x * (α₀m * κ.κ₀ - x * κ.rhoV) / (x - 1) ^ 2)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun x hx0 hx1 ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ0DirectMinus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    field_simp [hx0, hx1]; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ (-κ.κ₀ * (X - 1) / X + (κ.κ₀ + 1)) ^ 2)
      (by fun_prop (disch := norm_num)) (by simp) fun X hX0 hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ0Pullback, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0, hX1']; ring

/-- **Proposition (`Q⁰` nodal spectral datum for `pHat = -κ₀`, `main.tex`, lines 1170–1175).** -/
theorem nodalSpectralDatum_Q0_neg_k0 (κ : SpectralData) (t α₀p : ℂ) :
    HasSimplePoleDiscCoeff (omegaQ0DirectPlus κ t α₀p) 0 ((κ.κ₀ - 1) ^ 2) ∧
    HasSimplePoleDiscCoeff (omegaQ0Pullback κ (-κ.κ₀)) 1 ((κ.κ₀ - 1) ^ 2) := by
  constructor
  · refine tendsto_nhdsNE_zero_of_continuousAt
      (g := fun x ↦ (-κ.κ₀ - 1 + (-κ.κ₁) * x / (x - 1) + t * x / (x - 1) ^ 2) ^ 2 +
        4 * ((2 * κ.κ₀ ^ 2 + (-α₀p + t + κ.κ₁) * κ.κ₀ - x * κ.rhoV) * x - κ.κ₀) / (x - 1) ^ 2)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun x hx0 hx1 ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ0DirectPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    field_simp [hx0, hx1]; ring
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun X ↦ (-κ.κ₀ * (X - 1) / X + (κ.κ₀ + 1)) ^ 2 - 4 * κ.κ₀ / X)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun X hX0 hX1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaQ0Pullback, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hX0, hX1']; ring

/-- Vertical coordinate `P^∞ = -pHat / (1 / Q - 1)²` on `Q^∞` (`Q = 1 / q`, `main.tex`,
line 1179). -/
noncomputable def coordPInf (Q pHat : ℂ) : ℂ := -pHat / (1 / Q - 1) ^ 2

theorem coordPInf_inv_q (q pHat : ℂ) :
    coordPInf (1 / q) pHat = -pHat / (q - 1) ^ 2 := by
  simp [coordPInf]

theorem pHat_eq_of_coordPInf {Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : Q ≠ 1) (pHat : ℂ) :
    pHat = -coordPInf Q pHat * (1 / Q - 1) ^ 2 := by
  have h1Q : (1 : ℂ) / Q - 1 ≠ 0 := by
    intro h
    exact hQ1 ((div_eq_one_iff_eq hQ0).mp (sub_eq_zero.mp h)).symm
  rw [coordPInf, neg_div, neg_neg, div_mul_cancel₀ _ (pow_ne_zero 2 h1Q)]

/-! ### 4. Connections on `B₀¹` (`main.tex`, lines 1183–1221) -/

/-- Vertical coordinate `P₀¹ = -pHat / (q - 1)` on `B₀¹` (`main.tex`, line 1186). -/
noncomputable def coordP01 (q pHat : ℂ) : ℂ := -pHat / (q - 1)

/-- Direct limit connection on `B₀¹` (`main.tex`, eq. `\ref{eqlimb011}`, lines 1191–1197). -/
noncomputable def omegaB01Direct (κ : SpectralData) (B P01 x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (x * (x - 1) ^ 2);
     P01 ^ 2 + P01 * (B - κ.κ₁) - κ.rhoV * (x - 1),
     -(κ.κ₁ + 1) / (x - 1) - κ.κ₀ / x]

/-- **Lemma (`B₀¹` direct limit, `main.tex`, lines 1185–1199).** With `t = B (q - 1)` and
`pHat = -P₀¹ (q - 1)`, `lim_{q → 1} Ω₀` equals eq. `\ref{eqlimb011}` verbatim. -/
theorem tendsto_omegaB01Direct (κ : SpectralData) (B P01 : ℂ) {x : ℂ} (hx1 : x ≠ 1) :
    Tendsto (fun q : ℂ ↦ pvOmegaRaw κ (B * (q - 1)) q (-P01 * (q - 1)) x) (𝓝[≠] 1)
      (𝓝 (omegaB01Direct κ B P01 x)) := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  rw [tendsto_matrix2_iff]
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun q ↦ -κ.rhoV * x + (-P01 * (q - 1)) / (x - q) +
        (P01 ^ 2 - (κ.κ₀ * (q - 1) + κ.κ₁ * q - B * q) * P01) / q + κ.rhoV * q)
      (by fun_prop (disch := simp))
      (by simp [omegaB01Direct]; ring) fun q hq0 hq1' ↦ ?_
    rw [pvOmegaRaw_apply_10, hatKRaw]
    field_simp [hq0, hq1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ B * (q - 1) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q))
      (by fun_prop (disch := simp [hx1']))
      (by
        simp only [omegaB01Direct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring) .rfl

/-- Pullback limit connection on `B₀¹` (`main.tex`, eq. `\ref{eqlimb012}`, lines 1207–1211,
repairing the typo `A / (X - 1)²` on line 1210 to `B / (X - 1)²`). -/
noncomputable def omegaB01Pullback (κ : SpectralData) (B P01 X : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / (X - 1) ^ 2;
     P01 / X + P01 * (B + P01 - κ.κ₁) / X ^ 2,
     -κ.κ₁ / (X - 1) + (κ.κ₁ + 1) / X + B / (X - 1) ^ 2]

theorem fB01_eq_mobiusEval (q x : ℂ) :
    fB01 q x = mobiusEval (1 - q) 0 1 (-q) x := by
  rw [fB01_def, mobiusEval]; simp [sub_eq_add_neg]

/-- **Lemma (`B₀¹` pullback limit, `main.tex`, lines 1201–1214).** Under
`G(q - 1) = diag(1, q - 1)`, `lim_{q → 1} diagConj (q - 1) (f_{B₀¹}^* Ω₀)` equals eq.
`\ref{eqlimb012}` (with `B / (X - 1)²`, correcting the line-1210 misprint `A`). -/
theorem tendsto_omegaB01Pullback (κ : SpectralData) (B P01 : ℂ) {X : ℂ}
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) :
    Tendsto
      (fun q : ℂ ↦ diagConj (q - 1)
        (pullbackEval (mobiusInvEval (1 - q) 0 1 (-q)) (mobiusInvDeriv (1 - q) 0 1 (-q))
          (pvOmegaRaw κ (B * (q - 1)) q (-P01 * (q - 1))) X))
      (𝓝[≠] 1) (𝓝 (omegaB01Pullback κ B P01 X)) := by
  have hX1' : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hD : ∀ᶠ q : ℂ in 𝓝[≠] 1, (1 - q) - X ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) (by simpa using neg_ne_zero.mpr hX0)
  have hq0 : ∀ᶠ q : ℂ in 𝓝[≠] 1, q ≠ 0 :=
    eventually_ne_zero_nhdsNE (by fun_prop) one_ne_zero
  rw [tendsto_matrix2_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun q ↦ by
      simp [diagConj, pullbackEval, pvOmegaRaw, omegaB01Pullback])
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ (X + q - 1) / (X * (X - 1) ^ 2))
      (by fun_prop (disch := simp [hX0, hX1']))
      (by simp [omegaB01Pullback]; field_simp [hX0, hX1']) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hD, hq0] with q hq1' hDq hq0'
    have hXqm : X + q - 1 ≠ 0 := fun h ↦ hDq (by linear_combination -h)
    rw [diagConj_apply_01, pullbackEval_apply, pvOmegaRaw_apply_01, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDq (c := -(q - 1) * (X - 1)) (by ring)]
    field_simp [hq0', hq1', hDq, hXqm, hX0, hX1']; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ (q / (X + q - 1) ^ 2) *
        (-κ.rhoV * (q * X / (X + q - 1)) + P01 * (X + q - 1) / q +
          (P01 ^ 2 - (κ.κ₀ * (q - 1) + κ.κ₁ * q - B * q) * P01) / q + κ.rhoV * q))
      (by fun_prop (disch := simp [hX0]))
      (by
        simp [omegaB01Pullback]
        field_simp [hX0]; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hD, hq0] with q hq1' hDq hq0'
    have hXqm : X + q - 1 ≠ 0 := fun h ↦ hDq (by linear_combination -h)
    rw [diagConj_apply_10, pullbackEval_apply, pvOmegaRaw_apply_10, hatKRaw, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDq (c := q * (q - 1)) (by ring)]
    field_simp [hq0', hq1', hDq, hXqm]; ring
  · refine tendsto_nhdsNE_of_continuousAt
      (g := fun q ↦ q * B / (X - 1) ^ 2 - κ.κ₁ * q / ((X + q - 1) * (X - 1)) -
        κ.κ₀ * (q - 1) / (X * (X + q - 1)) + 1 / (X + q - 1))
      (by fun_prop (disch := simp [hX0, hX1']))
      (by
        simp [omegaB01Pullback]
        field_simp [hX0, hX1']; ring) ?_
    filter_upwards [eventually_sub_ne_zero_nhdsNE 1, hD, hq0] with q hq1' hDq hq0'
    have hXqm : X + q - 1 ≠ 0 := fun h ↦ hDq (by linear_combination -h)
    rw [diagConj_apply_11, pullbackEval_apply, pvOmegaRaw_apply_11, mobiusInvEval_eq,
      mobiusInvDeriv_eq]
    simp only [one_mul, sub_zero]
    rw [div_sub_eq_div hDq (c := -(q - 1) * (X - 1)) (by ring)]
    rw [div_sub_eq_div hDq (c := q * (q - 1)) (by ring)]
    field_simp [hq0', hq1', hDq, hXqm, hX0, hX1']; ring

/-- **Proposition (`B₀¹` nodal residual spectral datum, `main.tex`, lines 1215–1221).** Both
eq. `\ref{eqlimb011}` at `x = 1` and eq. `\ref{eqlimb012}` at `X = 0` share the exact same nodal
spectral datum `(κ₁ + 1)² + 4 P₀¹ (B + P₀¹ - κ₁)`. -/
theorem nodalSpectralDatum_B01 (κ : SpectralData) (B P01 : ℂ) :
    HasSimplePoleDiscCoeff (omegaB01Direct κ B P01) 1
      ((κ.κ₁ + 1) ^ 2 + 4 * P01 * (B + P01 - κ.κ₁)) ∧
    HasSimplePoleDiscCoeff (omegaB01Pullback κ B P01) 0
      ((κ.κ₁ + 1) ^ 2 + 4 * P01 * (B + P01 - κ.κ₁)) := by
  constructor
  · refine tendsto_nhdsNE_one_of_continuousAt
      (g := fun x ↦ (-(κ.κ₁ + 1) - κ.κ₀ * (x - 1) / x) ^ 2 +
        4 * (P01 ^ 2 + P01 * (B - κ.κ₁) - κ.rhoV * (x - 1)) / x)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun x hx0 hx1' ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaB01Direct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hx0, hx1']; ring
  · refine tendsto_nhdsNE_zero_of_continuousAt
      (g := fun X ↦ (-κ.κ₁ * X / (X - 1) + (κ.κ₁ + 1) + B * X / (X - 1) ^ 2) ^ 2 +
        4 * (P01 * X + P01 * (B + P01 - κ.κ₁)) / (X - 1) ^ 2)
      (by fun_prop (disch := norm_num)) (by simp; ring) fun X hX0 hX1 ↦ ?_
    rw [connDiscriminant_fin_two]
    simp only [omegaB01Pullback, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero]
    field_simp [hX0, hX1]; ring


theorem mobiusEval_def (a b c d x : ℂ) :
    mobiusEval a b c d x = (a * x + b) / (c * x + d) := by rfl

theorem hatKRaw_def (κ : SpectralData) (t q pHat : ℂ) :
    hatKRaw κ t q pHat =
      pHat ^ 2 / (q * (q - 1) ^ 2) +
        (κ.κ₀ * (q - 1) ^ 2 + κ.κ₁ * q * (q - 1) - t * q) * pHat / (q * (q - 1) ^ 2) +
        κ.rhoV * q := by rfl

theorem pvOmegaRaw_def (κ : SpectralData) (t q pHat x : ℂ) :
    pvOmegaRaw κ t q pHat x =
      !![0, 1 / (x * (x - 1) ^ 2);
         -κ.rhoV * x + pHat / (x - q) + hatKRaw κ t q pHat,
         t / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q)] := by rfl

end Papers.arxiv_2511_04561
