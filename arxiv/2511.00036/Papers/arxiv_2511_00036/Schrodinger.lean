module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Bongiornoa, Alireza Khalili
   Golmankhanehb, "Exact Solutions for Classes of Nonlinear Differential Equations on Fractal
   Supports", arXiv:2511.00036 (v1), https://arxiv.org/abs/2511.00036. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00036.Calculus
public import Papers.arxiv_2511_00036.CantorSupport

/-!
# Fractal Riccati Formulation of the Time-Independent Schrödinger Equation

Formalization of the supersymmetric factorization of the time-independent $\alpha$-dimensional
fractal Schrödinger equation, the ground-state logarithmic derivative Riccati relation, and the
fractal harmonic oscillator and hydrogen-atom Coulomb examples on $\alpha$-perfect fractal
supports (including explicit realizations on the ternary Cantor set and counterexamples for the
unscaled harmonic oscillator and sign-inverted Coulomb superpotential formulas).

## Main declarations

- `Papers.arxiv_2511_00036.IsFractalSchrodingerSolution`: the time-independent
  $\alpha$-dimensional fractal Schrödinger equation on $F \cap [a, b]$.
- `Papers.arxiv_2511_00036.factorOpA`, `Papers.arxiv_2511_00036.factorOpADag`,
  `Papers.arxiv_2511_00036.factorOpADag_comp_factorOpA`,
  `Papers.arxiv_2511_00036.factorOpA_comp_factorOpADag`: first-$\alpha$-order factorization
  operators $A = D_F^\alpha + W$ and $A^\dagger = -D_F^\alpha + W$ and their operator products.
- `Papers.arxiv_2511_00036.superpotential_riccati_of_groundState`: derivation of the
  Riccati-type fractal differential equation from the ground-state logarithmic derivative
  $W = -D_F^\alpha \ln \psi_0$.
- `Papers.arxiv_2511_00036.harmonicOscillatorPotential`,
  `Papers.arxiv_2511_00036.harmonicOscillatorGroundState`,
  `Papers.arxiv_2511_00036.neg_fractalDeriv_log_harmonicOscillatorGroundState`,
  `Papers.arxiv_2511_00036.harmonicOscillator_riccati_general`,
  `Papers.arxiv_2511_00036.harmonicOscillator_riccati_scaled`,
  `Papers.arxiv_2511_00036.harmonicOscillatorGroundState_isSchrodingerSolution`,
  `Papers.arxiv_2511_00036.harmonicOscillator_cantorSet`,
  `Papers.arxiv_2511_00036.harmonicOscillator_unscaled_counterexample`: fractal harmonic
  oscillator superpotential, Riccati identities, Schrödinger eigenvalue verification, ternary
  Cantor set instantiation, and counterexample to the unscaled coefficient.
- `Papers.arxiv_2511_00036.coulombSuperpotential`,
  `Papers.arxiv_2511_00036.coulombPartnerMinus`, `Papers.arxiv_2511_00036.coulombPartnerPlus`,
  `Papers.arxiv_2511_00036.coulombRadialGroundState`,
  `Papers.arxiv_2511_00036.neg_fractalDeriv_log_coulombRadialGroundState`,
  `Papers.arxiv_2511_00036.coulombSuperpotential_riccati`,
  `Papers.arxiv_2511_00036.coulombPartnerPlus_eq`,
  `Papers.arxiv_2511_00036.coulomb_shape_invariance`,
  `Papers.arxiv_2511_00036.coulombRadialGroundState_isSchrodingerSolution`,
  `Papers.arxiv_2511_00036.coulomb_cantorSet`,
  `Papers.arxiv_2511_00036.coulombSuperpotentialRaw_ne_partnerMinus_cantorSet`: radial hydrogen
  Coulomb superpotential, partner potentials, shape invariance, ternary Cantor set realization,
  and counterexample for the sign-flipped formula.

## Source correspondence

Corresponds to Section 5 of `arXiv:2511.00036v1`:
- Equation `\label{SchrodingerFractal}`: `Papers.arxiv_2511_00036.IsFractalSchrodingerSolution`.
- Factorization & Equation `\label{FractalRiccati}`: `factorOpA`, `factorOpADag`,
  `factorOpADag_comp_factorOpA`, `superpotential_riccati_of_groundState`.
- First example in `\label{S-5}`: fractal harmonic oscillator declarations and counterexample.
- Second example in `\label{S-5}`: fractal Coulomb potential,
  partner potentials $V_-$, $V_+$, shape invariance, and sign-flipped counterexample.

## Formalization notes

See `Papers/arxiv_2511_00036/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_00036

/-! ### Time-independent fractal Schrödinger equation and factorization -/

/-- Time-independent $\alpha$-dimensional fractal Schrödinger equation
$-\frac{\hbar^2}{2m} D_F^{2\alpha} \psi(t) + V(t)\psi(t) = E\psi(t)$ on $F \cap [a, b]$. -/
def IsFractalSchrodingerSolution (F : Set ℝ) (α p a b hbar m E : ℝ) (V ψ : ℝ → ℝ) : Prop :=
  ∀ t ∈ F ∩ Icc a b,
    -(hbar ^ 2 / (2 * m)) * fractalDeriv2 F α p a b ψ t + V t * ψ t = E * ψ t

theorem isFractalSchrodingerSolution_def (F : Set ℝ) (α p a b hbar m E : ℝ) (V ψ : ℝ → ℝ) :
    IsFractalSchrodingerSolution F α p a b hbar m E V ψ =
      (∀ t ∈ F ∩ Icc a b,
        -(hbar ^ 2 / (2 * m)) * fractalDeriv2 F α p a b ψ t + V t * ψ t = E * ψ t) := by rfl

@[simp, grind =]
theorem isFractalSchrodingerSolution_iff {F : Set ℝ} {α p a b hbar m E : ℝ} {V ψ : ℝ → ℝ} :
    IsFractalSchrodingerSolution F α p a b hbar m E V ψ ↔
      ∀ t ∈ F ∩ Icc a b,
        -(hbar ^ 2 / (2 * m)) * fractalDeriv2 F α p a b ψ t + V t * ψ t = E * ψ t := by rfl

/-- First-$\alpha$-order annihilation operator $(A\psi)(t) = D_F^\alpha \psi(t) + W(t)\psi(t)$. -/
noncomputable def factorOpA (F : Set ℝ) (α p a b : ℝ) (W ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  fractalDeriv F α p a b ψ t + W t * ψ t

theorem factorOpA_def (F : Set ℝ) (α p a b : ℝ) (W ψ : ℝ → ℝ) :
    factorOpA F α p a b W ψ = fun t ↦ fractalDeriv F α p a b ψ t + W t * ψ t := by rfl

@[simp, grind =]
theorem factorOpA_apply (F : Set ℝ) (α p a b : ℝ) (W ψ : ℝ → ℝ) (t : ℝ) :
    factorOpA F α p a b W ψ t = fractalDeriv F α p a b ψ t + W t * ψ t := by rfl

/-- First-$\alpha$-order creation operator
$(A^\dagger \varphi)(t) = -D_F^\alpha \varphi(t) + W(t)\varphi(t)$. -/
noncomputable def factorOpADag (F : Set ℝ) (α p a b : ℝ) (W φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -fractalDeriv F α p a b φ t + W t * φ t

theorem factorOpADag_def (F : Set ℝ) (α p a b : ℝ) (W φ : ℝ → ℝ) :
    factorOpADag F α p a b W φ = fun t ↦ -fractalDeriv F α p a b φ t + W t * φ t := by rfl

@[simp, grind =]
theorem factorOpADag_apply (F : Set ℝ) (α p a b : ℝ) (W φ : ℝ → ℝ) (t : ℝ) :
    factorOpADag F α p a b W φ t = -fractalDeriv F α p a b φ t + W t * φ t := by rfl

/-- Product expansion
$(A^\dagger A \psi)(t) = -D_F^{2\alpha}\psi(t) + (W(t)^2 - D_F^\alpha W(t))\psi(t)$
for all $t \in F \cap [a, b]$. -/
theorem factorOpADag_comp_factorOpA {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {W ψ : ℝ → ℝ}
    (hW_deriv : IsFractalDerivableOn F α p a b W)
    (hψ_deriv : IsFractalDerivableOn F α p a b ψ)
    (hdψ_deriv : IsFractalDerivableOn F α p a b (fractalDeriv F α p a b ψ))
    {t : ℝ} (ht : t ∈ F ∩ Icc a b) :
    factorOpADag F α p a b W (factorOpA F α p a b W ψ) t =
      -fractalDeriv2 F α p a b ψ t + ((W t) ^ 2 - fractalDeriv F α p a b W t) * ψ t := by
  rw [isFractalDerivableOn_def] at hW_deriv hψ_deriv hdψ_deriv
  obtain ⟨dW, hdW⟩ := hW_deriv t ht.2
  obtain ⟨dψ, hdψ⟩ := hψ_deriv t ht.2
  obtain ⟨d₂ψ, hd₂ψ⟩ := hdψ_deriv t ht.2
  have hprod : HasFractalDerivAt F α p a b (fun y ↦ W y * ψ y) t (W t * dψ + ψ t * dW) :=
    hdW.mul hF hp hdψ
  have hsum : HasFractalDerivAt F α p a b (factorOpA F α p a b W ψ) t
      (d₂ψ + (W t * dψ + ψ t * dW)) :=
    hd₂ψ.add hprod
  have hd_eq : fractalDeriv F α p a b (factorOpA F α p a b W ψ) t =
      fractalDeriv2 F α p a b ψ t +
        (W t * fractalDeriv F α p a b ψ t + ψ t * fractalDeriv F α p a b W t) := by
    rw [hsum.fractalDeriv_eq hF hp, fractalDeriv2_def, hd₂ψ.fractalDeriv_eq hF hp,
      hdψ.fractalDeriv_eq hF hp, hdW.fractalDeriv_eq hF hp]
  rw [factorOpADag_apply, hd_eq, factorOpA_apply]
  ring

/-- Partner product expansion
$(A A^\dagger \varphi)(t) = -D_F^{2\alpha}\varphi(t) + (W(t)^2 + D_F^\alpha W(t))\varphi(t)$
for all $t \in F \cap [a, b]$. -/
theorem factorOpA_comp_factorOpADag {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {W φ : ℝ → ℝ}
    (hW_deriv : IsFractalDerivableOn F α p a b W)
    (hφ_deriv : IsFractalDerivableOn F α p a b φ)
    (hdφ_deriv : IsFractalDerivableOn F α p a b (fractalDeriv F α p a b φ))
    {t : ℝ} (ht : t ∈ F ∩ Icc a b) :
    factorOpA F α p a b W (factorOpADag F α p a b W φ) t =
      -fractalDeriv2 F α p a b φ t + ((W t) ^ 2 + fractalDeriv F α p a b W t) * φ t := by
  rw [isFractalDerivableOn_def] at hW_deriv hφ_deriv hdφ_deriv
  obtain ⟨dW, hdW⟩ := hW_deriv t ht.2
  obtain ⟨dφ, hdφ⟩ := hφ_deriv t ht.2
  obtain ⟨d₂φ, hd₂φ⟩ := hdφ_deriv t ht.2
  have hprod : HasFractalDerivAt F α p a b (fun y ↦ W y * φ y) t (W t * dφ + φ t * dW) :=
    hdW.mul hF hp hdφ
  have hsum : HasFractalDerivAt F α p a b (factorOpADag F α p a b W φ) t
      (-d₂φ + (W t * dφ + φ t * dW)) :=
    hd₂φ.neg.add hprod
  have hd_eq : fractalDeriv F α p a b (factorOpADag F α p a b W φ) t =
      -fractalDeriv2 F α p a b φ t +
        (W t * fractalDeriv F α p a b φ t + φ t * fractalDeriv F α p a b W t) := by
    rw [hsum.fractalDeriv_eq hF hp, fractalDeriv2_def, hd₂φ.fractalDeriv_eq hF hp,
      hdφ.fractalDeriv_eq hF hp, hdW.fractalDeriv_eq hF hp]
  rw [factorOpA_apply, hd_eq, factorOpADag_apply]
  ring

private lemma HasFractalDerivAt.congr_on_fractal {F : Set ℝ} {α p a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    {t d : ℝ} (ht : t ∈ F ∩ Icc a b) (h : HasFractalDerivAt F α p a b f₁ t d)
    (heq : ∀ y ∈ F ∩ Icc a b, f₁ y = f₂ y) :
    HasFractalDerivAt F α p a b f₂ t d :=
  (hasFractalDerivAt_of_mem ht).mpr
    (((hasFractalDerivAt_of_mem ht).mp h).congr heq (heq t ht))

private lemma HasFractalDerivAt.congr_nhds_on_fractal {F : Set ℝ} {α p a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    {t d : ℝ} (ht : t ∈ F ∩ Icc a b) (h : HasFractalDerivAt F α p a b f₁ t d)
    {δ : ℝ} (hδ : 0 < δ) (heq : ∀ y ∈ F ∩ Icc a b, ‖y - t‖ < δ → f₁ y = f₂ y) :
    HasFractalDerivAt F α p a b f₂ t d := by
  rw [hasFractalDerivAt_of_mem ht, FractalCurveCalculus.hasFDerivCurveAt_iff] at h ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hlt⟩ := h ε hε
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun y hy hSne hdist ↦ ?_⟩
  rw [← heq y hy (hdist.trans_le (min_le_left _ _)), ← heq t ht (by simp [hδ])]
  exact hlt y hy hSne (hdist.trans_le (min_le_right _ _))

/-- Ground-state superpotential and fractal Riccati equation: if $\psi_0 > 0$ on $F \cap [a, b]$
and $W(t) = -D_F^\alpha \ln \psi_0(t)$, then $W(t) = -D_F^\alpha \psi_0(t) / \psi_0(t)$ and
$W(t)^2 - D_F^\alpha W(t) = D_F^{2\alpha}\psi_0(t) / \psi_0(t)$ on $F \cap [a, b]$; consequently,
if $-D_F^{2\alpha}\psi_0(t) + V(t)\psi_0(t) = E_0 \psi_0(t)$, then
$W(t)^2 - D_F^\alpha W(t) = V(t) - E_0$. -/
theorem superpotential_riccati_of_groundState {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {W ψ₀ : ℝ → ℝ}
    (hψ₀_pos : ∀ t ∈ F ∩ Icc a b, 0 < ψ₀ t)
    (hψ₀_deriv : IsFractalDerivableOn F α p a b ψ₀)
    (hdψ₀_deriv : IsFractalDerivableOn F α p a b (fractalDeriv F α p a b ψ₀))
    (hW : ∀ t, W t = -fractalDeriv F α p a b (Real.log ∘ ψ₀) t) :
    (∀ t ∈ F ∩ Icc a b, W t = -fractalDeriv F α p a b ψ₀ t / ψ₀ t) ∧
      (∀ t ∈ F ∩ Icc a b,
        (W t) ^ 2 - fractalDeriv F α p a b W t = fractalDeriv2 F α p a b ψ₀ t / ψ₀ t) ∧
      (∀ {V : ℝ → ℝ} {E₀ : ℝ},
        (∀ t ∈ F ∩ Icc a b, -fractalDeriv2 F α p a b ψ₀ t + V t * ψ₀ t = E₀ * ψ₀ t) →
          ∀ t ∈ F ∩ Icc a b, (W t) ^ 2 - fractalDeriv F α p a b W t = V t - E₀) := by
  rw [isFractalDerivableOn_def] at hψ₀_deriv hdψ₀_deriv
  have hW_eq : ∀ y ∈ F ∩ Icc a b, W y = -fractalDeriv F α p a b ψ₀ y / ψ₀ y := by
    intro y hy
    obtain ⟨dψ, hdψ⟩ := hψ₀_deriv y hy.2
    have hlog := fractalDeriv_log hF hp hdψ (hψ₀_pos y hy).ne'
    rw [hW y]
    change -fractalDeriv F α p a b (fun z ↦ Real.log (ψ₀ z)) y = _
    rw [hlog]
    ring
  have hriccati : ∀ t ∈ F ∩ Icc a b,
      (W t) ^ 2 - fractalDeriv F α p a b W t = fractalDeriv2 F α p a b ψ₀ t / ψ₀ t := by
    intro t ht
    obtain ⟨dψ, hdψ⟩ := hψ₀_deriv t ht.2
    obtain ⟨d₂ψ, hd₂ψ⟩ := hdψ₀_deriv t ht.2
    have hne : ψ₀ t ≠ 0 := (hψ₀_pos t ht).ne'
    have hquot : HasFractalDerivAt F α p a b
        (fun y ↦ -fractalDeriv F α p a b ψ₀ y / ψ₀ y) t
        ((ψ₀ t * (-d₂ψ) - (-fractalDeriv F α p a b ψ₀ t) * dψ) / (ψ₀ t) ^ 2) :=
      hd₂ψ.neg.div hF hp hdψ hne
    have hW_deriv : HasFractalDerivAt F α p a b W t
        ((ψ₀ t * (-d₂ψ) - (-fractalDeriv F α p a b ψ₀ t) * dψ) / (ψ₀ t) ^ 2) :=
      hquot.congr_on_fractal ht fun y hy ↦ (hW_eq y hy).symm
    rw [hW_eq t ht, hW_deriv.fractalDeriv_eq hF hp, fractalDeriv2_def,
      hd₂ψ.fractalDeriv_eq hF hp, hdψ.fractalDeriv_eq hF hp]
    set u₀ := ψ₀ t
    set u₁ := fractalDeriv F α p a b ψ₀ t
    set u₂ := fractalDeriv F α p a b (fractalDeriv F α p a b ψ₀) t
    field_simp [hne]
    ring
  refine ⟨hW_eq, hriccati, fun {V E₀} hsch t ht ↦ ?_⟩
  rw [hriccati t ht]
  have hne : ψ₀ t ≠ 0 := (hψ₀_pos t ht).ne'
  have hlin : fractalDeriv2 F α p a b ψ₀ t = (V t - E₀) * ψ₀ t := by
    linarith [hsch t ht]
  rw [hlin, mul_div_cancel_right₀ _ hne]

/-! ### Fractal harmonic oscillator -/

/-- Fractal harmonic oscillator potential $V(x) = \frac{1}{2} m \omega^2 S_F^\alpha(x)^2$. -/
noncomputable def harmonicOscillatorPotential (F : Set ℝ) (α p m ω x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * ω ^ 2 * (staircase F α p x) ^ 2

theorem harmonicOscillatorPotential_def (F : Set ℝ) (α p m ω : ℝ) :
    harmonicOscillatorPotential F α p m ω =
      fun x ↦ (1 / 2 : ℝ) * m * ω ^ 2 * (staircase F α p x) ^ 2 := by rfl

@[simp, grind =]
theorem harmonicOscillatorPotential_apply (F : Set ℝ) (α p m ω x : ℝ) :
    harmonicOscillatorPotential F α p m ω x =
      (1 / 2 : ℝ) * m * ω ^ 2 * (staircase F α p x) ^ 2 := by rfl

/-- Ground-state wavefunction $\psi_0(x) = C \exp(-\frac{m\omega}{2\hbar} S_F^\alpha(x)^2)$
of the fractal harmonic oscillator. -/
noncomputable def harmonicOscillatorGroundState (F : Set ℝ) (α p C hbar m ω x : ℝ) : ℝ :=
  C * Real.exp (-(m * ω / (2 * hbar)) * (staircase F α p x) ^ 2)

theorem harmonicOscillatorGroundState_def (F : Set ℝ) (α p C hbar m ω : ℝ) :
    harmonicOscillatorGroundState F α p C hbar m ω =
      fun x ↦ C * Real.exp (-(m * ω / (2 * hbar)) * (staircase F α p x) ^ 2) := by rfl

@[simp, grind =]
theorem harmonicOscillatorGroundState_apply (F : Set ℝ) (α p C hbar m ω x : ℝ) :
    harmonicOscillatorGroundState F α p C hbar m ω x =
      C * Real.exp (-(m * ω / (2 * hbar)) * (staircase F α p x) ^ 2) := by rfl

/-- Positivity of `harmonicOscillatorGroundState` for $C > 0$. -/
theorem harmonicOscillatorGroundState_pos (F : Set ℝ) (α p : ℝ) {C : ℝ} (hC : 0 < C)
    (hbar m ω x : ℝ) :
    0 < harmonicOscillatorGroundState F α p C hbar m ω x :=
  mul_pos hC (Real.exp_pos _)

/-- Logarithmic $F^\alpha$-derivative of the harmonic oscillator ground state:
$-D_F^\alpha \ln \psi_0(x) = \frac{m\omega}{\hbar} S_F^\alpha(x)$ for all $x \in F \cap [a, b]$. -/
theorem neg_fractalDeriv_log_harmonicOscillatorGroundState {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {C hbar m ω x : ℝ}
    (hC : 0 < C) (hhbar : hbar ≠ 0) (hx : x ∈ F ∩ Icc a b) :
    -fractalDeriv F α p a b
        (fun y ↦ Real.log (harmonicOscillatorGroundState F α p C hbar m ω y)) x =
      (m * ω / hbar) * staircase F α p x := by
  have hlog_eq : (fun y ↦ Real.log (harmonicOscillatorGroundState F α p C hbar m ω y)) =
      (fun y ↦ Real.log C + (-(m * ω / (2 * hbar))) * (staircase F α p y) ^ 2) := by
    ext y
    rw [harmonicOscillatorGroundState_apply,
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hpow : HasFractalDerivAt F α p a b (fun y ↦ (staircase F α p y) ^ 2) x
      ((2 : ℝ) * (staircase F α p x) ^ 1 * charFun F a b x) :=
    hasFractalDerivAt_comp_staircase hF hp (hasDerivAt_pow 2 (staircase F α p x))
  have hsum : HasFractalDerivAt F α p a b
      (fun y ↦ Real.log C + (-(m * ω / (2 * hbar))) * (staircase F α p y) ^ 2) x
      (0 + (-(m * ω / (2 * hbar))) * ((2 : ℝ) * (staircase F α p x) ^ 1 * charFun F a b x)) :=
    (hasFractalDerivAt_const F α p a b (Real.log C) x).add
      (hpow.const_mul (-(m * ω / (2 * hbar))))
  rw [hlog_eq, hsum.fractalDeriv_eq hF hp, charFun_of_mem hx]
  set S := staircase F α p x
  field_simp [hhbar]
  ring

/-- General linear superpotential $W(x) = \kappa S_F^\alpha(x)$ solves the Riccati combination
$W(x)^2 - D_F^\alpha W(x) = \kappa^2 S_F^\alpha(x)^2 - \kappa$ on $F \cap [a, b]$. -/
theorem harmonicOscillator_riccati_general {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (κ : ℝ) {x : ℝ} (hx : x ∈ F ∩ Icc a b) :
    (κ * staircase F α p x) ^ 2 -
        fractalDeriv F α p a b (fun y ↦ κ * staircase F α p y) x =
      κ ^ 2 * (staircase F α p x) ^ 2 - κ := by
  have hS : HasFractalDerivAt F α p a b (staircase F α p) x 1 :=
    (hasFractalDerivAt_of_mem hx).mpr
      (FractalCurveCalculus.hasFDerivCurveAt_staircase (F ∩ Icc a b) (staircase F α p) x)
  rw [(hS.const_mul κ).fractalDeriv_eq hF hp]
  ring

/-- With the properly scaled superpotential $W(x) = \frac{m\omega}{\hbar} S_F^\alpha(x)$ and
ground-state energy $E_0 = \frac{1}{2}\hbar\omega$,
$\frac{\hbar^2}{2m}(W(x)^2 - D_F^\alpha W(x)) = \frac{1}{2}m\omega^2 S_F^\alpha(x)^2 - E_0$ on
$F \cap [a, b]$. -/
theorem harmonicOscillator_riccati_scaled {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {hbar m ω x : ℝ}
    (hhbar : hbar ≠ 0) (hm : m ≠ 0) (hx : x ∈ F ∩ Icc a b) :
    (hbar ^ 2 / (2 * m)) *
        (((m * ω / hbar) * staircase F α p x) ^ 2 -
          fractalDeriv F α p a b (fun y ↦ (m * ω / hbar) * staircase F α p y) x) =
      harmonicOscillatorPotential F α p m ω x - (1 / 2 : ℝ) * hbar * ω := by
  rw [harmonicOscillator_riccati_general hF hp (m * ω / hbar) hx,
    harmonicOscillatorPotential_apply]
  set S := staircase F α p x
  field_simp [hhbar, hm]

/-- Direct eigenvalue verification for the fractal harmonic oscillator ground state:
$\psi_0(x) = C \exp(-\frac{m\omega}{2\hbar} S_F^\alpha(x)^2)$ solves the time-independent
$\alpha$-dimensional fractal Schrödinger equation with $V(x) = \frac{1}{2}m\omega^2 S_F^\alpha(x)^2$
and ground-state energy $E_0 = \frac{1}{2}\hbar\omega$ on $F \cap [a, b]$. -/
theorem harmonicOscillatorGroundState_isSchrodingerSolution {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {C hbar m ω : ℝ}
    (hhbar : hbar ≠ 0) (hm : m ≠ 0) :
    IsFractalSchrodingerSolution F α p a b hbar m ((1 / 2 : ℝ) * hbar * ω)
      (harmonicOscillatorPotential F α p m ω)
      (harmonicOscillatorGroundState F α p C hbar m ω) := by
  let ψ₀ := harmonicOscillatorGroundState F α p C hbar m ω
  let d₁ : ℝ → ℝ := fun y ↦ -(m * ω / hbar) * staircase F α p y * ψ₀ y
  have hψ_at : ∀ y ∈ Icc a b,
      HasFractalDerivAt F α p a b ψ₀ y (d₁ y * charFun F a b y) := by
    intro y _
    set S := staircase F α p y
    have hpow : HasDerivAt (fun s : ℝ ↦ -(m * ω / (2 * hbar)) * s ^ 2)
        (-(m * ω / (2 * hbar)) * ((2 : ℝ) * S ^ 1)) S :=
      (hasDerivAt_pow 2 S).const_mul (-(m * ω / (2 * hbar)))
    have hexp : HasDerivAt (fun s : ℝ ↦ C * Real.exp (-(m * ω / (2 * hbar)) * s ^ 2))
        (C * (Real.exp (-(m * ω / (2 * hbar)) * S ^ 2) *
          (-(m * ω / (2 * hbar)) * ((2 : ℝ) * S ^ 1)))) S :=
      ((Real.hasDerivAt_exp _).comp S hpow).const_mul C
    have hfd := hasFractalDerivAt_comp_staircase hF hp hexp
    convert hfd using 1
    · ext z
      rfl
    · dsimp only [d₁, ψ₀]
      rw [harmonicOscillatorGroundState_apply]
      set S' := staircase F α p y
      field_simp [hhbar]
      ring
  have hdψ_on : ∀ y ∈ F ∩ Icc a b, fractalDeriv F α p a b ψ₀ y = d₁ y := by
    intro y hy
    rw [(hψ_at y hy.2).fractalDeriv_eq hF hp, charFun_of_mem hy, mul_one]
  intro x hx
  have hS_at : HasFractalDerivAt F α p a b (staircase F α p) x 1 :=
    (hasFractalDerivAt_of_mem hx).mpr
      (FractalCurveCalculus.hasFDerivCurveAt_staircase (F ∩ Icc a b) (staircase F α p) x)
  have hψ_x : HasFractalDerivAt F α p a b ψ₀ x (d₁ x) := by
    have h := hψ_at x hx.2
    rwa [charFun_of_mem hx, mul_one] at h
  have hd₁_x : HasFractalDerivAt F α p a b d₁ x
      ((-(m * ω / hbar) * staircase F α p x) * d₁ x + ψ₀ x * (-(m * ω / hbar) * 1)) := by
    have hleft := hS_at.const_mul (-(m * ω / hbar))
    convert hleft.mul hF hp hψ_x using 1
  have hd₂_x : HasFractalDerivAt F α p a b (fractalDeriv F α p a b ψ₀) x
      ((-(m * ω / hbar) * staircase F α p x) * d₁ x + ψ₀ x * (-(m * ω / hbar) * 1)) :=
    hd₁_x.congr_on_fractal hx fun y hy ↦ (hdψ_on y hy).symm
  rw [fractalDeriv2_def, hd₂_x.fractalDeriv_eq hF hp, harmonicOscillatorPotential_apply]
  dsimp only [d₁, ψ₀]
  rw [harmonicOscillatorGroundState_apply]
  set S := staircase F α p x
  field_simp [hhbar, hm]
  ring

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  refine mem_iInter.mpr fun n ↦ ?_
  induction n with
  | zero => simp [preCantorSet]
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

/-- Realization of the fractal harmonic oscillator superpotential and Riccati identity on the
ternary Cantor set $C \subset [0, 1]$ at $\alpha = \log 2 / \log 3$. -/
theorem harmonicOscillator_cantorSet {C hbar m ω x : ℝ}
    (hC : 0 < C) (hhbar : hbar ≠ 0) (hm : m ≠ 0) (hx : x ∈ cantorSet ∩ Icc 0 1) :
    -fractalDeriv cantorSet cantorDim 0 0 1
        (fun y ↦ Real.log (harmonicOscillatorGroundState cantorSet cantorDim 0 C hbar m ω y)) x =
      (m * ω / hbar) * staircase cantorSet cantorDim 0 x ∧
    (hbar ^ 2 / (2 * m)) *
        (((m * ω / hbar) * staircase cantorSet cantorDim 0 x) ^ 2 -
          fractalDeriv cantorSet cantorDim 0 0 1
            (fun y ↦ (m * ω / hbar) * staircase cantorSet cantorDim 0 y) x) =
      harmonicOscillatorPotential cantorSet cantorDim 0 m ω x - (1 / 2 : ℝ) * hbar * ω :=
  ⟨neg_fractalDeriv_log_harmonicOscillatorGroundState isAlphaPerfectOn_cantorSet
      ⟨le_rfl, zero_le_one⟩ hC hhbar hx,
    harmonicOscillator_riccati_scaled isAlphaPerfectOn_cantorSet
      ⟨le_rfl, zero_le_one⟩ hhbar hm hx⟩

/-- Counterexample on the ternary Cantor set: when $m, \hbar, \omega > 0$ and $\omega \neq 1/\hbar$,
there is no constant $E_0 \in \mathbb{R}$ for which the unscaled superpotential
$W(x) = \sqrt{\frac{m\omega}{2\hbar}} S_C^\alpha(x)$ satisfies
$W(x)^2 - D_C^\alpha W(x) = \frac{1}{2} m \omega^2 S_C^\alpha(x)^2 - E_0$ across
$x \in C \cap [0, 1]$. -/
theorem harmonicOscillator_unscaled_counterexample {m hbar ω : ℝ}
    (hm : 0 < m) (hhbar : 0 < hbar) (hω : 0 < ω) (hne : ω ≠ 1 / hbar) :
    ¬ ∃ E₀ : ℝ, ∀ x ∈ cantorSet ∩ Icc 0 1,
      (Real.sqrt (m * ω / (2 * hbar)) * staircase cantorSet cantorDim 0 x) ^ 2 -
          fractalDeriv cantorSet cantorDim 0 0 1
            (fun y ↦ Real.sqrt (m * ω / (2 * hbar)) * staircase cantorSet cantorDim 0 y) x =
        harmonicOscillatorPotential cantorSet cantorDim 0 m ω x - E₀ := by
  rintro ⟨E₀, hall⟩
  let κ := Real.sqrt (m * ω / (2 * hbar))
  have h0_mem : (0 : ℝ) ∈ cantorSet ∩ Icc 0 1 := ⟨zero_mem_cantorSet, ⟨le_rfl, zero_le_one⟩⟩
  have h1_mem : (1 : ℝ) ∈ cantorSet ∩ Icc 0 1 := ⟨one_mem_cantorSet, ⟨zero_le_one, le_rfl⟩⟩
  have h0 := hall 0 h0_mem
  rw [harmonicOscillator_riccati_general isAlphaPerfectOn_cantorSet ⟨le_rfl, zero_le_one⟩ κ h0_mem,
    harmonicOscillatorPotential_apply, staircase_base cantorSet cantorDim_pos 0] at h0
  have hE₀ : E₀ = κ := by linarith
  have h1 := hall 1 h1_mem
  rw [harmonicOscillator_riccati_general isAlphaPerfectOn_cantorSet ⟨le_rfl, zero_le_one⟩ κ h1_mem,
    harmonicOscillatorPotential_apply, hE₀] at h1
  have hS1_pos : 0 < staircase cantorSet cantorDim 0 1 :=
    staircase_cantorSet_pos_of_mem_Ioc ⟨one_mem_cantorSet, ⟨zero_lt_one, le_rfl⟩⟩
  have hκ_sq : κ ^ 2 = m * ω / (2 * hbar) := Real.sq_sqrt (by positivity)
  set S₁ := staircase cantorSet cantorDim 0 1
  have hS1_sq_ne : S₁ ^ 2 ≠ 0 := pow_ne_zero 2 hS1_pos.ne'
  have hcoeff : m * ω / (2 * hbar) = (1 / 2 : ℝ) * m * ω ^ 2 := by
    have hmul : (κ ^ 2 - (1 / 2 : ℝ) * m * ω ^ 2) * S₁ ^ 2 = 0 := by linarith
    have hdiff : κ ^ 2 - (1 / 2 : ℝ) * m * ω ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hS1_sq_ne
    linarith
  apply hne
  have h1_sub : 1 - hbar * ω = 0 := by
    have h2 := congrArg (fun z ↦ 2 * hbar * z) hcoeff
    field_simp [hhbar.ne', hm.ne', hω.ne'] at h2
    linarith
  field_simp [hhbar.ne']
  linarith [mul_comm ω hbar]

/-! ### Fractal Coulomb potential for the hydrogen atom -/

/-- Superpotential $W_\ell(r) = -\frac{\ell+1}{S_F^\alpha(r)} + \frac{1}{\ell+1}$ for the
fractal radial Coulomb problem in atomic units. -/
noncomputable def coulombSuperpotential (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  -((l + 1 : ℝ) / staircase F α p r) + 1 / (l + 1 : ℝ)

theorem coulombSuperpotential_def (F : Set ℝ) (α p : ℝ) (l : ℕ) :
    coulombSuperpotential F α p l =
      fun r ↦ -((l + 1 : ℝ) / staircase F α p r) + 1 / (l + 1 : ℝ) := by rfl

@[simp, grind =]
theorem coulombSuperpotential_apply (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) :
    coulombSuperpotential F α p l r =
      -((l + 1 : ℝ) / staircase F α p r) + 1 / (l + 1 : ℝ) := by rfl

/-- Lower supersymmetric partner potential
$V_-(r) = \frac{\ell(\ell+1)}{S_F^\alpha(r)^2} - \frac{2}{S_F^\alpha(r)} + \frac{1}{(\ell+1)^2}$. -/
noncomputable def coulombPartnerMinus (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (l * (l + 1) : ℝ) / (staircase F α p r) ^ 2 - 2 / staircase F α p r + 1 / (l + 1 : ℝ) ^ 2

theorem coulombPartnerMinus_def (F : Set ℝ) (α p : ℝ) (l : ℕ) :
    coulombPartnerMinus F α p l =
      fun r ↦
        (l * (l + 1) : ℝ) / (staircase F α p r) ^ 2 - 2 / staircase F α p r +
          1 / (l + 1 : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem coulombPartnerMinus_apply (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) :
    coulombPartnerMinus F α p l r =
      (l * (l + 1) : ℝ) / (staircase F α p r) ^ 2 - 2 / staircase F α p r +
        1 / (l + 1 : ℝ) ^ 2 := by rfl

/-- Upper supersymmetric partner potential
$V_+(r) = \frac{(\ell+1)(\ell+2)}{S_F^\alpha(r)^2} - \frac{2}{S_F^\alpha(r)} +
\frac{1}{(\ell+1)^2}$. -/
noncomputable def coulombPartnerPlus (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  ((l + 1) * (l + 2) : ℝ) / (staircase F α p r) ^ 2 - 2 / staircase F α p r +
    1 / (l + 1 : ℝ) ^ 2

theorem coulombPartnerPlus_def (F : Set ℝ) (α p : ℝ) (l : ℕ) :
    coulombPartnerPlus F α p l =
      fun r ↦
        ((l + 1) * (l + 2) : ℝ) / (staircase F α p r) ^ 2 - 2 / staircase F α p r +
          1 / (l + 1 : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem coulombPartnerPlus_apply (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) :
    coulombPartnerPlus F α p l r =
      ((l + 1) * (l + 2) : ℝ) / (staircase F α p r) ^ 2 - 2 / staircase F α p r +
        1 / (l + 1 : ℝ) ^ 2 := by rfl

/-- Radial wavefunction $u_{\ell+1,\ell}(r) = C \cdot S_F^\alpha(r)^{\ell+1}
\exp(-S_F^\alpha(r)/(\ell+1))$ of the lowest state with angular momentum $\ell$. -/
noncomputable def coulombRadialGroundState (F : Set ℝ) (α p C : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  C * (staircase F α p r) ^ (l + 1) * Real.exp (-staircase F α p r / (l + 1 : ℝ))

theorem coulombRadialGroundState_def (F : Set ℝ) (α p C : ℝ) (l : ℕ) :
    coulombRadialGroundState F α p C l =
      fun r ↦ C * (staircase F α p r) ^ (l + 1) *
        Real.exp (-staircase F α p r / (l + 1 : ℝ)) := by rfl

@[simp, grind =]
theorem coulombRadialGroundState_apply (F : Set ℝ) (α p C : ℝ) (l : ℕ) (r : ℝ) :
    coulombRadialGroundState F α p C l r =
      C * (staircase F α p r) ^ (l + 1) * Real.exp (-staircase F α p r / (l + 1 : ℝ)) := by rfl

/-- Logarithmic $F^\alpha$-derivative of $u_{\ell+1,\ell}(r)$ yields $W_\ell(r)$ at every
$r \in F \cap [a, b]$ with $S_F^\alpha(r) > 0$. -/
theorem neg_fractalDeriv_log_coulombRadialGroundState {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {C : ℝ} (hC : 0 < C)
    (l : ℕ) {r : ℝ} (hr : r ∈ F ∩ Icc a b) (hrS : 0 < staircase F α p r) :
    -fractalDeriv F α p a b
        (fun y ↦ Real.log (coulombRadialGroundState F α p C l y)) r =
      coulombSuperpotential F α p l r := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousOn_iff.mp (continuousOn_staircase hF hp) r hr.2
      (staircase F α p r / 2) (half_pos hrS)
  have hS_nhds_pos : ∀ y ∈ F ∩ Icc a b, ‖y - r‖ < δ → 0 < staircase F α p y := by
    intro y hy hdist
    have hlt := hclose y hy.2 (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hdist)
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hlt.1]
  let g : ℝ → ℝ := fun y ↦
    Real.log C + (l + 1 : ℝ) * Real.log (staircase F α p y) + (-staircase F α p y / (l + 1 : ℝ))
  have hlog_nhds : ∀ y ∈ F ∩ Icc a b, ‖y - r‖ < δ →
      g y = Real.log (coulombRadialGroundState F α p C l y) := by
    intro y hy hdist
    have hSy_pos : 0 < staircase F α p y := hS_nhds_pos y hy hdist
    have hpow_pos : 0 < (staircase F α p y) ^ (l + 1) := pow_pos hSy_pos (l + 1)
    rw [coulombRadialGroundState_apply,
      Real.log_mul (mul_pos hC hpow_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hC.ne' hpow_pos.ne', Real.log_pow, Real.log_exp]
    dsimp only [g]
    push_cast
    ring
  have hS_deriv : HasFractalDerivAt F α p a b (staircase F α p) r 1 :=
    (hasFractalDerivAt_of_mem hr).mpr
      (FractalCurveCalculus.hasFDerivCurveAt_staircase (F ∩ Icc a b) (staircase F α p) r)
  have hlogS : HasFractalDerivAt F α p a b (fun y ↦ Real.log (staircase F α p y)) r
      ((staircase F α p r)⁻¹ * charFun F a b r) :=
    hasFractalDerivAt_comp_staircase hF hp (Real.hasDerivAt_log hrS.ne')
  have hlin : HasFractalDerivAt F α p a b (fun y ↦ -staircase F α p y / (l + 1 : ℝ)) r
      (-(1 / (l + 1 : ℝ)) * 1) := by
    have heq : (fun y ↦ -staircase F α p y / (l + 1 : ℝ)) =
        (fun y ↦ -(1 / (l + 1 : ℝ)) * staircase F α p y) := by
      ext y
      ring
    rw [heq]
    exact hS_deriv.const_mul (-(1 / (l + 1 : ℝ)))
  have hg_deriv : HasFractalDerivAt F α p a b g r
      (0 + (l + 1 : ℝ) * ((staircase F α p r)⁻¹ * charFun F a b r) +
        (-(1 / (l + 1 : ℝ)) * 1)) :=
    ((hasFractalDerivAt_const F α p a b (Real.log C) r).add
      (hlogS.const_mul (l + 1 : ℝ))).add hlin
  have hu_deriv := hg_deriv.congr_nhds_on_fractal hr hδ hlog_nhds
  rw [hu_deriv.fractalDeriv_eq hF hp, charFun_of_mem hr, coulombSuperpotential_apply]
  ring

/-- Ground-state ($\ell = 0$) specialization of `neg_fractalDeriv_log_coulombRadialGroundState`. -/
theorem neg_fractalDeriv_log_coulombRadialGroundState_zero {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {C : ℝ} (hC : 0 < C)
    {r : ℝ} (hr : r ∈ F ∩ Icc a b) (hrS : 0 < staircase F α p r) :
    -fractalDeriv F α p a b
        (fun y ↦ Real.log (coulombRadialGroundState F α p C 0 y)) r =
      coulombSuperpotential F α p 0 r :=
  neg_fractalDeriv_log_coulombRadialGroundState hF hp hC 0 hr hrS

/-- Riccati-type fractal differential equation for the Coulomb superpotential $W_\ell(r)$:
$W_\ell(r)^2 - D_F^\alpha W_\ell(r) = V_-(r)$ at every $r \in F \cap [a, b]$ with
$S_F^\alpha(r) \neq 0$. -/
theorem coulombSuperpotential_riccati {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (l : ℕ)
    {r : ℝ} (hr : r ∈ F ∩ Icc a b) (hrS : staircase F α p r ≠ 0) :
    (coulombSuperpotential F α p l r) ^ 2 -
        fractalDeriv F α p a b (coulombSuperpotential F α p l) r =
      coulombPartnerMinus F α p l r := by
  have hinv : HasFractalDerivAt F α p a b (fun y ↦ (staircase F α p y)⁻¹) r
      (-((staircase F α p r) ^ 2)⁻¹ * charFun F a b r) :=
    hasFractalDerivAt_comp_staircase hF hp (hasDerivAt_inv hrS)
  have hW_deriv : HasFractalDerivAt F α p a b (coulombSuperpotential F α p l) r
      (-(l + 1 : ℝ) * (-((staircase F α p r) ^ 2)⁻¹ * charFun F a b r) + 0) := by
    have heq : coulombSuperpotential F α p l =
        fun y ↦ -(l + 1 : ℝ) * (staircase F α p y)⁻¹ + 1 / (l + 1 : ℝ) := by
      ext y
      rw [coulombSuperpotential_apply]
      ring
    rw [heq]
    exact (hinv.const_mul (-(l + 1 : ℝ))).add
      (hasFractalDerivAt_const F α p a b (1 / (l + 1 : ℝ)) r)
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  rw [hW_deriv.fractalDeriv_eq hF hp, charFun_of_mem hr, coulombSuperpotential_apply,
    coulombPartnerMinus_apply]
  set S := staircase F α p r
  field_simp [hrS, hl1]
  ring

/-- Upper partner potential identity $W_\ell(r)^2 + D_F^\alpha W_\ell(r) = V_+(r)$ at every
$r \in F \cap [a, b]$ with $S_F^\alpha(r) \neq 0$. -/
theorem coulombPartnerPlus_eq {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (l : ℕ)
    {r : ℝ} (hr : r ∈ F ∩ Icc a b) (hrS : staircase F α p r ≠ 0) :
    (coulombSuperpotential F α p l r) ^ 2 +
        fractalDeriv F α p a b (coulombSuperpotential F α p l) r =
      coulombPartnerPlus F α p l r := by
  have hinv : HasFractalDerivAt F α p a b (fun y ↦ (staircase F α p y)⁻¹) r
      (-((staircase F α p r) ^ 2)⁻¹ * charFun F a b r) :=
    hasFractalDerivAt_comp_staircase hF hp (hasDerivAt_inv hrS)
  have hW_deriv : HasFractalDerivAt F α p a b (coulombSuperpotential F α p l) r
      (-(l + 1 : ℝ) * (-((staircase F α p r) ^ 2)⁻¹ * charFun F a b r) + 0) := by
    have heq : coulombSuperpotential F α p l =
        fun y ↦ -(l + 1 : ℝ) * (staircase F α p y)⁻¹ + 1 / (l + 1 : ℝ) := by
      ext y
      rw [coulombSuperpotential_apply]
      ring
    rw [heq]
    exact (hinv.const_mul (-(l + 1 : ℝ))).add
      (hasFractalDerivAt_const F α p a b (1 / (l + 1 : ℝ)) r)
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  rw [hW_deriv.fractalDeriv_eq hF hp, charFun_of_mem hr, coulombSuperpotential_apply,
    coulombPartnerPlus_apply]
  set S := staircase F α p r
  field_simp [hrS, hl1]
  ring

/-- Shape invariance of the fractal Coulomb partner potentials:
$V_{+, \ell}(r) = V_{-, \ell+1}(r) + \left(\frac{1}{(\ell+1)^2} - \frac{1}{(\ell+2)^2}\right)$. -/
theorem coulomb_shape_invariance (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) :
    coulombPartnerPlus F α p l r =
      coulombPartnerMinus F α p (l + 1) r +
        (1 / (l + 1 : ℝ) ^ 2 - 1 / (l + 2 : ℝ) ^ 2) := by
  rw [coulombPartnerPlus_apply, coulombPartnerMinus_apply]
  push_cast
  ring

/-- Direct eigenvalue verification for the fractal Coulomb radial wavefunction:
$u_{\ell+1,\ell}(r) = C\,S_F^\alpha(r)^{\ell+1} \exp(-S_F^\alpha(r)/(\ell+1))$ solves the
effective radial fractal Schrödinger equation in atomic units with energy
$E_\ell = -\frac{1}{2(\ell+1)^2}$ at every $r \in F \cap [a, b]$ where $S_F^\alpha(r) \neq 0$. -/
theorem coulombRadialGroundState_isSchrodingerSolution {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (C : ℝ) (l : ℕ)
    {r : ℝ} (hr : r ∈ F ∩ Icc a b) (hrS : staircase F α p r ≠ 0) :
    -(1 / 2 : ℝ) * fractalDeriv2 F α p a b (coulombRadialGroundState F α p C l) r +
        ((l * (l + 1) : ℝ) / (2 * (staircase F α p r) ^ 2) - 1 / staircase F α p r) *
          coulombRadialGroundState F α p C l r =
      -(1 / (2 * (l + 1 : ℝ) ^ 2)) * coulombRadialGroundState F α p C l r := by
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  let u := coulombRadialGroundState F α p C l
  let g₁ : ℝ → ℝ := fun s ↦
    C * (((l + 1 : ℝ) * s ^ l - s ^ (l + 1) / (l + 1 : ℝ)) *
      Real.exp (-s / (l + 1 : ℝ)))
  have hg₀ : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ C * x ^ (l + 1) * Real.exp (-x / (l + 1 : ℝ))) (g₁ s) s := by
    intro s
    have hpow : HasDerivAt (fun x : ℝ ↦ C * x ^ (l + 1))
        (C * (((l + 1 : ℕ) : ℝ) * s ^ l)) s := by
      simpa using (hasDerivAt_pow (l + 1) s).const_mul C
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / (l + 1 : ℝ)) (-(1 / (l + 1 : ℝ))) s := by
      have heq : (fun x : ℝ ↦ -x / (l + 1 : ℝ)) = fun x ↦ -(1 / (l + 1 : ℝ)) * x := by
        ext x
        ring
      rw [heq]
      simpa using (hasDerivAt_id s).const_mul (-(1 / (l + 1 : ℝ)))
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / (l + 1 : ℝ)))
        (Real.exp (-s / (l + 1 : ℝ)) * (-(1 / (l + 1 : ℝ)))) s :=
      (Real.hasDerivAt_exp _).comp s hlin
    convert hpow.mul hexp using 1
    dsimp only [g₁]
    push_cast
    field_simp [hl1]
    ring
  have hu_at : ∀ y ∈ Icc a b,
      HasFractalDerivAt F α p a b u y (g₁ (staircase F α p y) * charFun F a b y) := by
    intro y _
    exact hasFractalDerivAt_comp_staircase hF hp (hg₀ (staircase F α p y))
  have hdu_on : ∀ y ∈ F ∩ Icc a b,
      fractalDeriv F α p a b u y = g₁ (staircase F α p y) := by
    intro y hy
    rw [(hu_at y hy.2).fractalDeriv_eq hF hp, charFun_of_mem hy, mul_one]
  set S := staircase F α p r
  have hg₁_deriv : HasDerivAt g₁
      (C * (((((l + 1 : ℝ) * ((l : ℝ) * S ^ (l - 1)) -
          ((l + 1 : ℝ) * S ^ l) / (l + 1 : ℝ)) * Real.exp (-S / (l + 1 : ℝ))) +
        (((l + 1 : ℝ) * S ^ l - S ^ (l + 1) / (l + 1 : ℝ)) *
          (Real.exp (-S / (l + 1 : ℝ)) * (-(1 / (l + 1 : ℝ)))))))) S := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (l + 1 : ℝ) * x ^ l)
        ((l + 1 : ℝ) * ((l : ℝ) * S ^ (l - 1))) S := by
      simpa using (hasDerivAt_pow l S).const_mul (l + 1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (l + 1) / (l + 1 : ℝ))
        (((l + 1 : ℕ) : ℝ) * S ^ l / (l + 1 : ℝ)) S := by
      simpa using (hasDerivAt_pow (l + 1) S).div_const (l + 1 : ℝ)
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / (l + 1 : ℝ)) (-(1 / (l + 1 : ℝ))) S := by
      have heq : (fun x : ℝ ↦ -x / (l + 1 : ℝ)) = fun x ↦ -(1 / (l + 1 : ℝ)) * x := by
        ext x
        ring
      rw [heq]
      simpa using (hasDerivAt_id S).const_mul (-(1 / (l + 1 : ℝ)))
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / (l + 1 : ℝ)))
        (Real.exp (-S / (l + 1 : ℝ)) * (-(1 / (l + 1 : ℝ)))) S :=
      (Real.hasDerivAt_exp _).comp S hlin
    convert ((h1.sub h2).mul hexp).const_mul C using 1
    dsimp only [Pi.sub_apply]
    push_cast
    rfl
  have hd₁_at : HasFractalDerivAt F α p a b (fun y ↦ g₁ (staircase F α p y)) r
      ((C * (((((l + 1 : ℝ) * ((l : ℝ) * S ^ (l - 1)) -
          ((l + 1 : ℝ) * S ^ l) / (l + 1 : ℝ)) * Real.exp (-S / (l + 1 : ℝ))) +
        (((l + 1 : ℝ) * S ^ l - S ^ (l + 1) / (l + 1 : ℝ)) *
          (Real.exp (-S / (l + 1 : ℝ)) * (-(1 / (l + 1 : ℝ)))))))) * charFun F a b r) :=
    hasFractalDerivAt_comp_staircase hF hp hg₁_deriv
  have hd₂_at : HasFractalDerivAt F α p a b (fractalDeriv F α p a b u) r
      ((C * (((((l + 1 : ℝ) * ((l : ℝ) * S ^ (l - 1)) -
          ((l + 1 : ℝ) * S ^ l) / (l + 1 : ℝ)) * Real.exp (-S / (l + 1 : ℝ))) +
        (((l + 1 : ℝ) * S ^ l - S ^ (l + 1) / (l + 1 : ℝ)) *
          (Real.exp (-S / (l + 1 : ℝ)) * (-(1 / (l + 1 : ℝ)))))))) * charFun F a b r) :=
    hd₁_at.congr_on_fractal hr fun y hy ↦ (hdu_on y hy).symm
  rw [fractalDeriv2_def, hd₂_at.fractalDeriv_eq hF hp, charFun_of_mem hr, mul_one,
    coulombRadialGroundState_apply]
  cases l with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zero_mul, pow_zero, pow_one, one_mul, div_one]
    field_simp [hrS]
    ring
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hS_pow : S ^ (k + 1) = S * S ^ k := pow_succ' S k
    have hS_pow1 : S ^ (k + 1 + 1) = S ^ 2 * S ^ k := by
      rw [pow_succ', hS_pow]
      ring
    rw [hS_pow1, hS_pow]
    field_simp [hrS, hl1]
    ring

/-- Realization of the fractal Coulomb superpotential, Riccati equation, partner potentials, and
shape invariance on the ternary Cantor set $C \subset [0, 1]$ at every $r \in C \cap (0, 1]$. -/
theorem coulomb_cantorSet {C : ℝ} (hC : 0 < C) (l : ℕ) {r : ℝ} (hr : r ∈ cantorSet ∩ Ioc 0 1) :
    -fractalDeriv cantorSet cantorDim 0 0 1
        (fun y ↦ Real.log (coulombRadialGroundState cantorSet cantorDim 0 C l y)) r =
      coulombSuperpotential cantorSet cantorDim 0 l r ∧
    (coulombSuperpotential cantorSet cantorDim 0 l r) ^ 2 -
        fractalDeriv cantorSet cantorDim 0 0 1
          (coulombSuperpotential cantorSet cantorDim 0 l) r =
      coulombPartnerMinus cantorSet cantorDim 0 l r ∧
    (coulombSuperpotential cantorSet cantorDim 0 l r) ^ 2 +
        fractalDeriv cantorSet cantorDim 0 0 1
          (coulombSuperpotential cantorSet cantorDim 0 l) r =
      coulombPartnerPlus cantorSet cantorDim 0 l r ∧
    coulombPartnerPlus cantorSet cantorDim 0 l r =
      coulombPartnerMinus cantorSet cantorDim 0 (l + 1) r +
        (1 / (l + 1 : ℝ) ^ 2 - 1 / (l + 2 : ℝ) ^ 2) := by
  have hr_icc : r ∈ cantorSet ∩ Icc 0 1 := ⟨hr.1, Ioc_subset_Icc_self hr.2⟩
  have hrS_pos : 0 < staircase cantorSet cantorDim 0 r := staircase_cantorSet_pos_of_mem_Ioc hr
  exact ⟨neg_fractalDeriv_log_coulombRadialGroundState isAlphaPerfectOn_cantorSet
      ⟨le_rfl, zero_le_one⟩ hC l hr_icc hrS_pos,
    coulombSuperpotential_riccati isAlphaPerfectOn_cantorSet
      ⟨le_rfl, zero_le_one⟩ l hr_icc hrS_pos.ne',
    coulombPartnerPlus_eq isAlphaPerfectOn_cantorSet
      ⟨le_rfl, zero_le_one⟩ l hr_icc hrS_pos.ne',
    coulomb_shape_invariance cantorSet cantorDim 0 l r⟩

/-- Sign-inverted Coulomb superpotential formula
$W_\ell^{\mathrm{raw}}(r) = \frac{\ell+1}{S_F^\alpha(r)} - \frac{1}{\ell+1}$. -/
noncomputable def coulombSuperpotentialRaw (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  ((l + 1 : ℝ) / staircase F α p r) - 1 / (l + 1 : ℝ)

theorem coulombSuperpotentialRaw_def (F : Set ℝ) (α p : ℝ) (l : ℕ) :
    coulombSuperpotentialRaw F α p l =
      fun r ↦ ((l + 1 : ℝ) / staircase F α p r) - 1 / (l + 1 : ℝ) := by rfl

@[simp, grind =]
theorem coulombSuperpotentialRaw_apply (F : Set ℝ) (α p : ℝ) (l : ℕ) (r : ℝ) :
    coulombSuperpotentialRaw F α p l r =
      ((l + 1 : ℝ) / staircase F α p r) - 1 / (l + 1 : ℝ) := by rfl

/-- The sign-inverted formula $W_\ell^{\mathrm{raw}} = -W_\ell$ satisfies
$(W_\ell^{\mathrm{raw}}(r))^2 - D_F^\alpha W_\ell^{\mathrm{raw}}(r) = V_+(r)$ rather than
$V_-(r)$, and therefore fails to solve the lower Coulomb Riccati equation at $r = 1$ on the
ternary Cantor set for every $\ell \in \mathbb{N}$. -/
theorem coulombSuperpotentialRaw_ne_partnerMinus_cantorSet (l : ℕ) :
    (coulombSuperpotentialRaw cantorSet cantorDim 0 l 1) ^ 2 -
        fractalDeriv cantorSet cantorDim 0 0 1
          (coulombSuperpotentialRaw cantorSet cantorDim 0 l) 1 =
      coulombPartnerPlus cantorSet cantorDim 0 l 1 ∧
    (coulombSuperpotentialRaw cantorSet cantorDim 0 l 1) ^ 2 -
        fractalDeriv cantorSet cantorDim 0 0 1
          (coulombSuperpotentialRaw cantorSet cantorDim 0 l) 1 ≠
      coulombPartnerMinus cantorSet cantorDim 0 l 1 := by
  have h1_ioc : (1 : ℝ) ∈ cantorSet ∩ Ioc 0 1 := ⟨one_mem_cantorSet, ⟨zero_lt_one, le_rfl⟩⟩
  have h1_icc : (1 : ℝ) ∈ cantorSet ∩ Icc 0 1 := ⟨one_mem_cantorSet, ⟨zero_le_one, le_rfl⟩⟩
  have hS1_pos : 0 < staircase cantorSet cantorDim 0 1 :=
    staircase_cantorSet_pos_of_mem_Ioc h1_ioc
  have hraw_eq : coulombSuperpotentialRaw cantorSet cantorDim 0 l =
      fun y ↦ -coulombSuperpotential cantorSet cantorDim 0 l y := by
    ext y
    rw [coulombSuperpotentialRaw_apply, coulombSuperpotential_apply]
    ring
  have hinv : HasFractalDerivAt cantorSet cantorDim 0 0 1
      (fun y ↦ (staircase cantorSet cantorDim 0 y)⁻¹) 1
      (-((staircase cantorSet cantorDim 0 1) ^ 2)⁻¹ * charFun cantorSet 0 1 1) :=
    hasFractalDerivAt_comp_staircase isAlphaPerfectOn_cantorSet ⟨le_rfl, zero_le_one⟩
      (hasDerivAt_inv hS1_pos.ne')
  have hW_deriv : HasFractalDerivAt cantorSet cantorDim 0 0 1
      (coulombSuperpotential cantorSet cantorDim 0 l) 1
      (-(l + 1 : ℝ) *
          (-((staircase cantorSet cantorDim 0 1) ^ 2)⁻¹ * charFun cantorSet 0 1 1) + 0) := by
    have heq : coulombSuperpotential cantorSet cantorDim 0 l =
        fun y ↦ -(l + 1 : ℝ) * (staircase cantorSet cantorDim 0 y)⁻¹ + 1 / (l + 1 : ℝ) := by
      ext y
      rw [coulombSuperpotential_apply]
      ring
    rw [heq]
    exact (hinv.const_mul (-(l + 1 : ℝ))).add
      (hasFractalDerivAt_const cantorSet cantorDim 0 0 1 (1 / (l + 1 : ℝ)) 1)
  have hplus : (coulombSuperpotentialRaw cantorSet cantorDim 0 l 1) ^ 2 -
      fractalDeriv cantorSet cantorDim 0 0 1
        (coulombSuperpotentialRaw cantorSet cantorDim 0 l) 1 =
      coulombPartnerPlus cantorSet cantorDim 0 l 1 := by
    rw [hraw_eq, fractalDeriv_neg isAlphaPerfectOn_cantorSet ⟨le_rfl, zero_le_one⟩ hW_deriv,
      neg_sq, sub_neg_eq_add]
    exact coulombPartnerPlus_eq isAlphaPerfectOn_cantorSet ⟨le_rfl, zero_le_one⟩ l
      h1_icc hS1_pos.ne'
  refine ⟨hplus, ?_⟩
  rw [hplus, coulombPartnerPlus_apply, coulombPartnerMinus_apply]
  intro heq
  set S₁ := staircase cantorSet cantorDim 0 1
  have hS1_sq_pos : 0 < S₁ ^ 2 := sq_pos_of_pos hS1_pos
  have hdiff : (2 * ((l : ℝ) + 1)) / S₁ ^ 2 = 0 := by
    have hsub : (((l + 1) * (l + 2) : ℝ) / S₁ ^ 2 -
          2 / S₁ + 1 / (l + 1 : ℝ) ^ 2) -
        ((l * (l + 1) : ℝ) / S₁ ^ 2 -
          2 / S₁ + 1 / (l + 1 : ℝ) ^ 2) = 0 :=
      sub_eq_zero.mpr heq
    calc
      (2 * ((l : ℝ) + 1)) / S₁ ^ 2 =
          (((l + 1) * (l + 2) : ℝ) / S₁ ^ 2 -
            2 / S₁ + 1 / (l + 1 : ℝ) ^ 2) -
          ((l * (l + 1) : ℝ) / S₁ ^ 2 -
            2 / S₁ + 1 / (l + 1 : ℝ) ^ 2) := by
        ring
      _ = 0 := hsub
  have hnum_pos : 0 < 2 * ((l : ℝ) + 1) := by positivity
  have hpos : 0 < (2 * ((l : ℝ) + 1)) / S₁ ^ 2 := div_pos hnum_pos hS1_sq_pos
  linarith

end Papers.arxiv_2511_00036
