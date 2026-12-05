module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz El Ghazouani, Fouad Ibrahim Abdou
   Amir, Khoulane Mohamed, M'hamed Elomari, "Time Reparametrization, Not Fractional Calculus: A
   Reassessment of the Conformable Derivative", arXiv:2512.22366,
   https://arxiv.org/abs/2512.22366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22366.Defs
public import Papers.arxiv_2512_22366.DampedWaveBesselKernel
public import PaperLib.Analysis.Semigroups.DampedSecondOrder
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Identity

/-!
# $C_0$-Semigroup Time Reparametrization and Damped Wave Equation (`arXiv:2512.22366v1`, §4.3)

Formalizes Section 4.3 of El Ghazouani, Amir, Mohamed, and Elomari (`arXiv:2512.22366v1`) under
standard Lean axioms:

1. **Theorem 3 — $C_0$-Semigroup Time Reparametrization**:
   - `reparamSemigroupOp` defines the time-reparametrized semigroup family
     $T^\psi_t := T_{\phi_\alpha(t)}$.
   - `theorem3_pointwise_conformable_generator` proves that for $u \in D(A)$ and $t > 0$,
     $T^\psi_t u \in D(A)$, $\frac{d}{dt}(T^\psi_t u) = \psi_\alpha(t)^{-1} A(T^\psi_t u)$, and
     $D^\alpha_\psi(T^\psi_t u) = A(T^\psi_t u)$.
   - `theorem3_generator_at_zero_right` proves that when $\psi_\alpha(t) \to \psi_0 > 0$ as
     $t \to 0^+$, the right-hand infinitesimal generator of $T^\psi_t$ at $t = 0$ is
     $\psi_0^{-1} A$ (resolving the reciprocal factor $\psi_\alpha(0^+) A$ vs
     $\psi_\alpha(0^+)^{-1} A$), witnessed concretely by `theorem3_erratum_counterexample`.
2. **Damped Wave Equation**:
   - `dampedWaveSemigroup_reparam_hasWeightedConformableDerivAt` instantiates Theorem 3 on the
     abstract Hilbert-space damped wave contraction semigroup
     `TauCeti.Semigroups.dampedWaveSemigroup`.
   - `IsConformableDampedWave1D`, `conformableDampedWave1D_iff_classical`,
     `dampedWaveZeroDispSol_reparam_isConformableDampedWave1D`, and
     `dampedWaveZeroDispSol_khalil_isConformableDampedWave1D` prove the exact equivalence between
     the conformable damped wave equation $D_\psi^{2\alpha} u + \beta D_\psi^\alpha u = c^2
     \partial_x^2 u$ and $\partial_\tau^2 v + \beta \partial_\tau v = c^2 \partial_x^2 v$ under
     $u(t, x) = v(\phi_\alpha(t), x)$, and verify the modified Bessel $I_0$ solution for zero
     initial displacement ($f = 0$).
   - `paperDampedWaveFormula` and `dampedWaveFormula_nonzero_f_counterexample` demonstrate that
     the paper's formula for $f \neq 0$ omits the $I_1$ derivative term.

## Main declarations

- `reparamSemigroupOp`, `theorem3_pointwise_conformable_generator`,
  `theorem3_generator_at_zero_right`, `theorem3_erratum_counterexample`: Theorem 3 and
  reciprocal generator counterexample.
- `dampedWaveSemigroup_reparam_hasWeightedConformableDerivAt`: abstract damped wave semigroup
  reduction.
- `IsConformableDampedWave1D`, `conformableDampedWave1D_iff_classical`,
  `dampedWaveZeroDispSol_reparam_isConformableDampedWave1D`,
  `dampedWaveZeroDispSol_khalil_isConformableDampedWave1D`: 1D conformable damped wave equivalence
  and Bessel $I_0$ solution.
- `paperDampedWaveFormula`, `dampedWaveFormula_nonzero_f_counterexample`: nonzero initial
  displacement counterexample.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 4.3, lines 387–450).

## Formalization Notes

1. Theorem 3 (`Critical.tex`, lines 391 and 401) writes $B = \psi_\alpha(0^+) A$ after computing
   $\lim_{h \to 0} \phi_\alpha(h)/h = \psi_\alpha(0^+)^{-1}$; the true generator is
   $\psi_\alpha(0^+)^{-1} A$, proved in `theorem3_generator_at_zero_right` and witnessed by
   `theorem3_erratum_counterexample`.
2. Line 414 writes $D_t^\alpha u + \beta D_t^\alpha u = c^2 \partial_x^2 u$ (a typographical slip
   for $D_t^{2\alpha} u + \beta D_t^\alpha u = c^2 \partial_x^2 u$), and lines 443–444 omit the
   $I_1$ derivative term when $f \neq 0$, witnessed by
   `dampedWaveFormula_nonzero_f_counterexample`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_22366

open Filter FractionalCalculus MeasureTheory Set TauCeti.Semigroups
open scoped ContDiff InnerProductSpace Topology

public section

noncomputable section

/-! ### Part 1: $C_0$-Semigroup Time Reparametrization (Theorem 3) -/

section SemigroupReparam

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The time-reparametrized semigroup operator family $T^\psi_t := T_{\phi_\alpha(t)}$
associated to a strongly continuous semigroup `S` and time reparametrization `R`
(`arXiv:2512.22366v1`, Section 4.3, Theorem 3). -/
def reparamSemigroupOp (S : StronglyContinuousSemigroup X) (R : TimeReparam) (t : ℝ) :
    X →L[ℝ] X :=
  S.realOperator (R.φ t)

/-- Definitional unfolding of `reparamSemigroupOp`. -/
theorem reparamSemigroupOp_def (S : StronglyContinuousSemigroup X) (R : TimeReparam) (t : ℝ) :
    reparamSemigroupOp S R t = S.realOperator (R.φ t) := by
  rfl

/-- Pointwise evaluation of `reparamSemigroupOp`. -/
@[simp]
theorem reparamSemigroupOp_apply (S : StronglyContinuousSemigroup X) (R : TimeReparam)
    (t : ℝ) (x : X) :
    reparamSemigroupOp S R t x = S.realOperator (R.φ t) x := by
  rfl

/-- At `t = 0`, `reparamSemigroupOp S R 0` is the identity operator. -/
@[simp]
theorem reparamSemigroupOp_zero (S : StronglyContinuousSemigroup X) (R : TimeReparam) :
    reparamSemigroupOp S R 0 = ContinuousLinearMap.id ℝ X := by
  rw [reparamSemigroupOp_def, R.φ_zero, S.realOperator_zero]

/-- At `t = 0`, `reparamSemigroupOp S R 0 x = x`. -/
theorem reparamSemigroupOp_apply_zero (S : StronglyContinuousSemigroup X) (R : TimeReparam)
    (x : X) :
    reparamSemigroupOp S R 0 x = x := by
  rw [reparamSemigroupOp_zero, ContinuousLinearMap.id_apply]

/-- Domain invariance along reparametrized orbits: if `u ∈ S.domain`, then
`S.realOperator (R.φ t) (u : X) ∈ S.domain` for every `t : ℝ`. -/
theorem reparamSemigroupOp_mem_domain (S : StronglyContinuousSemigroup X) (R : TimeReparam)
    (u : S.domain) (t : ℝ) :
    S.realOperator (R.φ t) (u : X) ∈ S.domain :=
  S.realOperator_mem_domain u.property

/-- **Theorem 3 (Pointwise Conformable & Classical Generator, `arXiv:2512.22366v1`, §4.3)**:
For $u \in D(A)$ and $t > 0$, the reparametrized orbit $s \mapsto T_{\phi_\alpha(s)} u$ stays in
$D(A)$, has classical derivative $\psi_\alpha(t)^{-1} A(T_{\phi_\alpha(t)} u)$, and has
conformable derivative $A(T_{\phi_\alpha(t)} u)$. -/
theorem theorem3_pointwise_conformable_generator [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (R : TimeReparam) (u : S.domain)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ S.realOperator (R.φ s) (u : X))
        ((R.ψ t)⁻¹ • (S.generator ⟨S.realOperator (R.φ t) (u : X),
          by rw [S.generator_domain]; exact reparamSemigroupOp_mem_domain S R u t⟩ : X)) t ∧
      HasWeightedConformableDerivAt R.ψ (fun s : ℝ ↦ S.realOperator (R.φ s) (u : X))
        (S.generator ⟨S.realOperator (R.φ t) (u : X),
          by rw [S.generator_domain]; exact reparamSemigroupOp_mem_domain S R u t⟩ : X) t := by
  let g : X := S.generator ⟨S.realOperator (R.φ t) (u : X),
    by rw [S.generator_domain]; exact reparamSemigroupOp_mem_domain S R u t⟩
  have hφt : 0 < R.φ t := R.φ_pos ht
  have horbit : HasDerivAt (fun τ : ℝ ↦ S.realOperator τ (u : X)) g (R.φ t) :=
    (S.realOperator_hasDerivWithinAt_Ici u hφt.le).hasDerivAt (Ici_mem_nhds hφt)
  have hderiv : HasDerivAt (fun s : ℝ ↦ S.realOperator (R.φ s) (u : X)) ((R.ψ t)⁻¹ • g) t :=
    horbit.scomp t (R.hasDerivAt_φ ht)
  refine ⟨hderiv, ?_⟩
  have hconf := HasWeightedConformableDerivAt.of_hasDerivAt R.ψ hderiv
  have hsmul : R.ψ t • ((R.ψ t)⁻¹ • g) = g := by
    rw [smul_smul, mul_inv_cancel₀ (R.ψ_ne_zero ht), one_smul]
  rwa [hsmul] at hconf

private lemma tendsto_φ_nhdsGT_zero (R : TimeReparam) :
    Tendsto R.φ (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨R.φInv ε, R.φInv_pos hε, fun {h} hh hdist ↦ ?_⟩
  have hh_pos : 0 < h := hh
  have hh_lt : h < R.φInv ε := by
    simpa [Real.dist_eq, abs_of_pos hh_pos] using hdist
  have hφ_pos : 0 < R.φ h := R.φ_pos hh_pos
  have hφ_lt : R.φ h < ε := by
    calc R.φ h < R.φ (R.φInv ε) := R.strictMonoOn_φ_Ioi hh_pos (R.φInv_pos hε) hh_lt
      _ = ε := R.φ_φInv hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hφ_pos]
  exact hφ_lt

private lemma continuousOn_φ_Ici (R : TimeReparam) : ContinuousOn R.φ (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [ContinuousWithinAt, R.φ_zero, ← insert_Ioi, nhdsWithin_insert]
    have hpure : Tendsto R.φ (pure 0) (nhds 0) := by
      simpa only [R.φ_zero] using tendsto_pure_nhds R.φ 0
    exact tendsto_sup.mpr ⟨hpure, tendsto_φ_nhdsGT_zero R⟩
  · exact (R.hasDerivAt_φ ht_pos).continuousAt.continuousWithinAt

private lemma tendsto_φ_div_self_nhdsGT_zero (R : TimeReparam) {ψ₀ : ℝ} (hψ₀ : 0 < ψ₀)
    (hψ : Tendsto R.ψ (nhdsWithin 0 (Ioi 0)) (nhds ψ₀)) :
    Tendsto (fun h : ℝ ↦ R.φ h / h) (nhdsWithin 0 (Ioi 0)) (nhds ψ₀⁻¹) := by
  have hinv : Tendsto (fun x : ℝ ↦ (R.ψ x)⁻¹) (nhdsWithin 0 (Ioi 0)) (nhds ψ₀⁻¹) :=
    hψ.inv₀ hψ₀.ne'
  rw [Metric.tendsto_nhdsWithin_nhds] at hinv ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hinv ε hε
  refine ⟨δ, hδ, fun {h} hh hdist ↦ ?_⟩
  have hh_pos : 0 < h := hh
  have hh_lt : h < δ := by
    simpa [Real.dist_eq, abs_of_pos hh_pos] using hdist
  have hcont : ContinuousOn R.φ (Icc 0 h) :=
    (continuousOn_φ_Ici R).mono Icc_subset_Ici_self
  obtain ⟨c, hc_mem, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope R.φ (fun x ↦ (R.ψ x)⁻¹) hh_pos hcont
      (fun x hx ↦ R.hasDerivAt_φ hx.1)
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact lt_trans hc_mem.2 hh_lt
  have hslope_eq : R.φ h / h = (R.ψ c)⁻¹ := by
    rw [hc_slope, R.φ_zero, sub_zero, sub_zero]
  rw [hslope_eq]
  exact hδ_bound hc_mem.1 hc_dist

/-- **Theorem 3 (Right-Hand Generator at $t = 0^+$, `arXiv:2512.22366v1`, §4.3)**:
If $\psi_\alpha(t) \to \psi_0 > 0$ as $t \to 0^+$, then for every $u \in D(A)$,
$$\lim_{h \to 0^+} h^{-1}(T_{\phi_\alpha(h)} u - u) = \psi_0^{-1} A u,$$
correcting the reciprocal scalar $\psi_\alpha(0^+) A$ to $\psi_\alpha(0^+)^{-1} A$. -/
theorem theorem3_generator_at_zero_right (S : StronglyContinuousSemigroup X)
    (R : TimeReparam) {ψ₀ : ℝ} (hψ₀ : 0 < ψ₀)
    (hψ : Tendsto R.ψ (nhdsWithin 0 (Ioi 0)) (nhds ψ₀)) (u : S.domain) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (S.realOperator (R.φ h) (u : X) - (u : X)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (ψ₀⁻¹ • (S.generator ⟨(u : X),
        by rw [S.generator_domain]; exact u.property⟩ : X))) := by
  have hφ_within : Tendsto R.φ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within R.φ (tendsto_φ_nhdsGT_zero R)
      (eventually_nhdsWithin_of_forall fun _ hh ↦ R.φ_pos hh)
  have hgen : Tendsto (fun h : ℝ ↦ (1 / R.φ h) • (S.realOperator (R.φ h) (u : X) - (u : X)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (S.generator ⟨(u : X), by rw [S.generator_domain]; exact u.property⟩ : X)) :=
    (S.generator_tendsto u).comp hφ_within
  have hratio : Tendsto (fun h : ℝ ↦ R.φ h / h) (nhdsWithin 0 (Ioi 0)) (nhds ψ₀⁻¹) :=
    tendsto_φ_div_self_nhdsGT_zero R hψ₀ hψ
  have hprod := hratio.smul hgen
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
  dsimp only
  rw [smul_smul]
  congr 1
  field_simp [(R.φ_pos hh).ne']

private def constTwoTimeReparam : TimeReparam where
  ψ _ := 2
  φ t := t / 2
  φInv τ := 2 * τ
  ψ_pos _ := by norm_num
  φ_zero := by norm_num
  φInv_zero := by norm_num
  mapsTo_Ioi _ ht := div_pos ht (by norm_num)
  mapsTo_φInv_Ioi _ hτ := mul_pos (by norm_num) hτ
  leftInvOn_Ioi _ _ := by dsimp only; ring
  rightInvOn_Ioi _ _ := by dsimp only; ring
  hasDerivAt_φ _ := by
    simpa using ((hasDerivAt_id _).div_const (2 : ℝ))
  hasDerivAt_φInv _ := by
    simpa using ((hasDerivAt_id _).const_mul (2 : ℝ))

/-- **Theorem 3 Erratum Counterexample**: For $T_\tau = e^\tau \mathrm{id}$ on $\mathbb{R}$
(infinitesimal generator $A = \mathrm{id}$, so $A(1) = 1$) and constant weight $\psi(t) = 2$
($\phi(t) = t / 2$), the right-hand generator of $T^\psi_t = T_{t / 2}$ at $t = 0$ evaluated on
$1 \in \mathbb{R}$ is $\psi(0^+)^{-1} A(1) = \frac{1}{2} \neq 2 = \psi(0^+) A(1)$. -/
theorem theorem3_erratum_counterexample :
    ∃ (S : StronglyContinuousSemigroup ℝ) (R : TimeReparam)
      (h1 : (1 : ℝ) ∈ S.domain),
      Tendsto R.ψ (nhdsWithin 0 (Ioi 0)) (nhds 2) ∧
      S.generator ⟨1, by rw [S.generator_domain]; exact h1⟩ = (1 : ℝ) ∧
      Tendsto (fun h : ℝ ↦ h⁻¹ • (reparamSemigroupOp S R h 1 - 1))
        (nhdsWithin 0 (Ioi 0))
        (nhds ((2 : ℝ)⁻¹ • (S.generator ⟨1, by rw [S.generator_domain]; exact h1⟩ : ℝ))) ∧
      (2 : ℝ)⁻¹ • (S.generator ⟨1, by rw [S.generator_domain]; exact h1⟩ : ℝ) ≠
        (2 : ℝ) • (S.generator ⟨1, by rw [S.generator_domain]; exact h1⟩ : ℝ) := by
  let S : StronglyContinuousSemigroup ℝ := (StronglyContinuousSemigroup.id ℝ).expShift (-1)
  let R : TimeReparam := constTwoTimeReparam
  have hexp_deriv : Tendsto (fun τ : ℝ ↦ (1 / τ) • (S.realOperator τ (1 : ℝ) - (1 : ℝ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 : ℝ)) := by
    have h0 : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at h0
    have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hτ ↦ (mem_Ioi.mp hτ).ne'
    have h0' := h0.mono_left (nhdsWithin_mono 0 hsub)
    refine h0'.congr' (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) ↦ ?_)
    have hid_op : (StronglyContinuousSemigroup.id ℝ).realOperator τ (1 : ℝ) = 1 := by
      have hcoe := StronglyContinuousSemigroup.realOperator_coe
        (StronglyContinuousSemigroup.id ℝ) ⟨τ, hτ.le⟩
      exact (congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) hcoe).trans
        (StronglyContinuousSemigroup.id_apply_apply ⟨τ, hτ.le⟩ 1)
    dsimp only [S]
    rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ _ hτ.le, hid_op]
    simp [smul_eq_mul, one_div]
  have h1 : (1 : ℝ) ∈ S.domain := (S.mem_domain_iff_tendsto 1).mpr ⟨1, hexp_deriv⟩
  have hgen1 : S.generator ⟨1, by rw [S.generator_domain]; exact h1⟩ = (1 : ℝ) :=
    S.generator_eq_of_tendsto h1 hexp_deriv
  refine ⟨S, R, h1, tendsto_const_nhds, hgen1, ?_, ?_⟩
  · simpa only [reparamSemigroupOp_apply] using
      theorem3_generator_at_zero_right S R (by norm_num : (0 : ℝ) < 2) tendsto_const_nhds ⟨1, h1⟩
  · rw [hgen1]
    norm_num

end SemigroupReparam

/-! ### Part 2: Abstract Damped Wave Semigroup Reduction -/

section AbstractDampedWave

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Abstract Damped Wave Semigroup Reduction (`arXiv:2512.22366v1`, §4.3)**:
If $U_0 \in D(\mathcal{A})$ for the first-order damped wave generator
$\mathcal{A} = \mathrm{dampedWaveGenerator}\;j\;L\;B$ on $V \times H$, then the reparametrized
orbit $U(t) = T_{\phi_\alpha(t)} U_0$ satisfies $U(t) \in D(\mathcal{A})$ and
$D^\alpha_\psi U(t) = \mathcal{A} U(t)$ for every $t > 0$. -/
theorem dampedWaveSemigroup_reparam_hasWeightedConformableDerivAt
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {B : H →L[ℂ] H}
    (hB_acc : ∀ v : H, 0 ≤ (⟪v, B v⟫_ℂ).re)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j)
    (R : TimeReparam) (U₀ : (dampedWaveGenerator hj L B).domain)
    {t : ℝ} (ht : 0 < t) :
    let S := (dampedWaveSemigroup hj hL_symm hL_surj hB_acc hdenseL
      hdensej).toStronglyContinuousSemigroup
    ∃ (hUt : S.realOperator (R.φ t) (U₀ : WithLp 2 (V × H)) ∈ (dampedWaveGenerator hj L B).domain),
      HasWeightedConformableDerivAt R.ψ
        (fun s : ℝ ↦ S.realOperator (R.φ s) (U₀ : WithLp 2 (V × H)))
        (dampedWaveGenerator hj L B
          ⟨S.realOperator (R.φ t) (U₀ : WithLp 2 (V × H)), hUt⟩ : WithLp 2 (V × H)) t := by
  intro S
  have hgen := dampedWaveSemigroup_generator hj hL_symm hL_surj hB_acc hdenseL hdensej
  have hU₀_mem : (U₀ : WithLp 2 (V × H)) ∈ S.domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr U₀.2
  have hUt_S : S.realOperator (R.φ t) (U₀ : WithLp 2 (V × H)) ∈ S.domain :=
    reparamSemigroupOp_mem_domain S R ⟨(U₀ : WithLp 2 (V × H)), hU₀_mem⟩ t
  have hUt_A : S.realOperator (R.φ t) (U₀ : WithLp 2 (V × H)) ∈
      (dampedWaveGenerator hj L B).domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mp hUt_S
  refine ⟨hUt_A, ?_⟩
  have hconf := (theorem3_pointwise_conformable_generator S R
    ⟨(U₀ : WithLp 2 (V × H)), hU₀_mem⟩ ht).2
  rwa [LinearPMap.congr_fun_restrictScalars ℝ hgen _ hUt_A] at hconf

end AbstractDampedWave

/-! ### Part 3: 1D Conformable & Classical Damped Wave Reduction -/

section DampedWave1DReduction

/-- One-dimensional conformable damped wave equation
$D_\psi^{2\alpha} u + \beta D_\psi^\alpha u = c^2 \partial_x^2 u$ for
$(t, x) \in (0, \infty) \times \mathbb{R}$
(`arXiv:2512.22366v1`, Section 4.3, repairing the second-order conformable time derivative). -/
def IsConformableDampedWave1D (R : TimeReparam) (β c : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, 0 < t →
    weightedConformableDeriv R.ψ (fun s ↦ weightedConformableDeriv R.ψ (fun r ↦ u r x) s) t +
      β * weightedConformableDeriv R.ψ (fun s ↦ u s x) t =
    c ^ 2 * deriv (deriv (u t)) x

/-- Definitional unfolding of `IsConformableDampedWave1D`. -/
theorem isConformableDampedWave1D_def (R : TimeReparam) (β c : ℝ) (u : ℝ → ℝ → ℝ) :
    IsConformableDampedWave1D R β c u =
      (∀ t x : ℝ, 0 < t →
        weightedConformableDeriv R.ψ (fun s ↦ weightedConformableDeriv R.ψ (fun r ↦ u r x) s) t +
          β * weightedConformableDeriv R.ψ (fun s ↦ u s x) t =
        c ^ 2 * deriv (deriv (u t)) x) := by
  rfl

/-- Characterization of `IsConformableDampedWave1D`. -/
@[simp]
theorem isConformableDampedWave1D_iff (R : TimeReparam) (β c : ℝ) (u : ℝ → ℝ → ℝ) :
    IsConformableDampedWave1D R β c u ↔
      ∀ t x : ℝ, 0 < t →
        weightedConformableDeriv R.ψ (fun s ↦ weightedConformableDeriv R.ψ (fun r ↦ u r x) s) t +
          β * weightedConformableDeriv R.ψ (fun s ↦ u s x) t =
        c ^ 2 * deriv (deriv (u t)) x := by
  rfl

private lemma weightedConformableDeriv_comp_φ_eq_deriv_1d (R : TimeReparam) (w : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) :
    weightedConformableDeriv R.ψ (fun s ↦ w (R.φ s)) t = deriv w (R.φ t) := by
  rw [R.weightedConformableDeriv_eq_deriv_comp_inv (fun s ↦ w (R.φ s)) ht]
  have heq : ((fun s ↦ w (R.φ s)) ∘ R.φInv) =ᶠ[𝓝 (R.φ t)] w := by
    filter_upwards [isOpen_Ioi.mem_nhds (R.φ_pos ht)] with τ hτ
    simp only [Function.comp_apply, R.φ_φInv hτ]
  exact heq.deriv_eq

private lemma weightedConformableDeriv_twice_comp_φ_eq_deriv_deriv (R : TimeReparam) (w : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    weightedConformableDeriv R.ψ
        (fun s ↦ weightedConformableDeriv R.ψ (fun r ↦ w (R.φ r)) s) t =
      deriv (deriv w) (R.φ t) := by
  have heq : (fun s ↦ weightedConformableDeriv R.ψ (fun r ↦ w (R.φ r)) s) =ᶠ[𝓝 t]
      (fun s ↦ deriv w (R.φ s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact weightedConformableDeriv_comp_φ_eq_deriv_1d R w hs
  rw [weightedConformableDeriv_eq_smul_deriv, heq.deriv_eq,
    ← weightedConformableDeriv_eq_smul_deriv]
  exact weightedConformableDeriv_comp_φ_eq_deriv_1d R (deriv w) ht

/-- **1D Conformable-to-Classical Damped Wave Equivalence (`arXiv:2512.22366v1`, §4.3)**:
Under $u(t, x) = v(\phi_\alpha(t), x)$, $u$ solves the 1D conformable damped wave equation on
$(0, \infty) \times \mathbb{R}$ if and only if $v$ solves the 1D classical damped wave equation on
$(0, \infty) \times \mathbb{R}$. -/
theorem conformableDampedWave1D_iff_classical (R : TimeReparam) (β c : ℝ) (v : ℝ → ℝ → ℝ) :
    IsConformableDampedWave1D R β c (fun t x ↦ v (R.φ t) x) ↔ IsClassicalDampedWave1D β c v := by
  rw [isConformableDampedWave1D_iff, isClassicalDampedWave1D_iff]
  constructor
  · intro hconf τ x hτ
    have ht : 0 < R.φInv τ := R.φInv_pos hτ
    have h := hconf (R.φInv τ) x ht
    rw [weightedConformableDeriv_twice_comp_φ_eq_deriv_deriv R (fun r ↦ v r x) ht,
      weightedConformableDeriv_comp_φ_eq_deriv_1d R (fun r ↦ v r x) ht, R.φ_φInv hτ] at h
    exact h
  · intro hclass t x ht
    rw [weightedConformableDeriv_twice_comp_φ_eq_deriv_deriv R (fun r ↦ v r x) ht,
      weightedConformableDeriv_comp_φ_eq_deriv_1d R (fun r ↦ v r x) ht]
    exact hclass (R.φ t) x (R.φ_pos ht)

/-- **Reparametrized Conformable Damped Wave Solution (`arXiv:2512.22366v1`, §4.3)**:
Under $u(t, x) = \mathrm{dampedWaveZeroDispSol}\;\beta\;c\;g\;(\phi_\alpha(t))\;x$, $u$ solves the
1D conformable damped wave equation
$D_\psi^{2\alpha} u + \beta D_\psi^\alpha u = c^2 \partial_x^2 u$
on $(0, \infty) \times \mathbb{R}$. -/
theorem dampedWaveZeroDispSol_reparam_isConformableDampedWave1D (R : TimeReparam)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    IsConformableDampedWave1D R β c (fun t x ↦ dampedWaveZeroDispSol β c g (R.φ t) x) :=
  (conformableDampedWave1D_iff_classical R β c (dampedWaveZeroDispSol β c g)).mpr
    (dampedWaveZeroDispSol_isClassicalDampedWave1D hβ hc hg)

/-- **Khalil Conformable Damped Wave Solution (`arXiv:2512.22366v1`, §4.3)**:
For $\alpha, \beta, c > 0$ and $g \in C^2(\mathbb{R})$,
$u(t, x) = \mathrm{dampedWaveZeroDispSol}\;\beta\;c\;g\;(t^\alpha / \alpha)\;x$ satisfies
$T_\alpha^2 u + \beta T_\alpha u = c^2 \partial_x^2 u$ in terms of the sequential Khalil
conformable derivative `_root_.iteratedConformableDeriv`. -/
theorem dampedWaveZeroDispSol_khalil_isConformableDampedWave1D {α β c : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hc : 0 < c) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    let u : ℝ → ℝ → ℝ := fun t x ↦ dampedWaveZeroDispSol β c g (t ^ α / α) x
    ∀ t x : ℝ, 0 < t →
      iteratedConformableDeriv 2 α (fun r ↦ u r x) t +
        β * conformableDeriv α (fun r ↦ u r x) t =
      c ^ 2 * deriv (deriv (u t)) x := by
  intro u t x ht
  have hsol := dampedWaveZeroDispSol_reparam_isConformableDampedWave1D
    (khalilTimeReparam hα) hβ hc hg t x ht
  have hψ : (khalilTimeReparam hα).ψ = fun s : ℝ ↦ s ^ (1 - α) :=
    funext (khalilTimeReparam_ψ hα)
  have hφ : ∀ r : ℝ, (khalilTimeReparam hα).φ r = r ^ α / α := khalilTimeReparam_φ hα
  have h1 : weightedConformableDeriv (khalilTimeReparam hα).ψ (fun r ↦ u r x) t =
      conformableDeriv α (fun r ↦ u r x) t := by
    rw [hψ, weightedConformableDeriv_khalil_eq]
  have h2 : weightedConformableDeriv (khalilTimeReparam hα).ψ
      (fun s ↦ weightedConformableDeriv (khalilTimeReparam hα).ψ (fun r ↦ u r x) s) t =
      iteratedConformableDeriv 2 α (fun r ↦ u r x) t := by
    have h2' : iteratedWeightedConformableDeriv (fun s : ℝ ↦ s ^ (1 - α)) 2
        (fun r ↦ u r x) t =
        iteratedConformableDeriv 2 α (fun r ↦ u r x) t :=
      iteratedWeightedConformableDeriv_khalil_eq α 2 (fun r ↦ u r x) t
    rw [← h2', iteratedWeightedConformableDeriv_succ, iteratedWeightedConformableDeriv_one, ← hψ]
  have hu_eq : (fun r ↦ dampedWaveZeroDispSol β c g ((khalilTimeReparam hα).φ r) x) =
      fun r ↦ u r x := by
    ext r
    simp only [u, hφ]
  rw [hu_eq, h2, h1] at hsol
  simpa only [u, hφ t] using hsol

end DampedWave1DReduction

/-! ### Part 4: Nonzero Initial Displacement Counterexample (`f ≠ 0`) -/

section NonzeroDisplacementCounterexample

/-- Paper's formula (`arXiv:2512.22366v1`, Section 4.3, equation for $u(t, x)$ at
$\tau = \phi_\alpha(t)$) including the initial displacement $f$:
$$v_{\mathrm{paper}}(\tau, x) = e^{-\beta\tau/2}\frac{f(x + c\tau) + f(x - c\tau)}{2}
+ \frac{e^{-\beta\tau/2}}{2c}\int_{x - c\tau}^{x + c\tau}
\left(\frac{\beta}{2}f(y) + g(y)\right)
I_0\!\left(\frac{\beta}{2}\sqrt{\tau^2 - \frac{(y-x)^2}{c^2}}\right) dy.$$ -/
def paperDampedWaveFormula (β c : ℝ) (f g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  Real.exp (-β * τ / 2) * ((f (x + c * τ) + f (x - c * τ)) / 2) +
    (Real.exp (-β * τ / 2) / (2 * c)) *
      ∫ y in (x - c * τ)..(x + c * τ),
        ((β / 2) * f y + g y) * Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2))

/-- Definitional unfolding of `paperDampedWaveFormula`. -/
theorem paperDampedWaveFormula_def (β c : ℝ) (f g : ℝ → ℝ) (τ x : ℝ) :
    paperDampedWaveFormula β c f g τ x =
      Real.exp (-β * τ / 2) * ((f (x + c * τ) + f (x - c * τ)) / 2) +
        (Real.exp (-β * τ / 2) / (2 * c)) *
          ∫ y in (x - c * τ)..(x + c * τ),
            ((β / 2) * f y + g y) *
              Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2)) := by
  rfl

/-- Evaluation lemma for `paperDampedWaveFormula`. -/
@[simp]
theorem paperDampedWaveFormula_apply (β c : ℝ) (f g : ℝ → ℝ) (τ x : ℝ) :
    paperDampedWaveFormula β c f g τ x =
      Real.exp (-β * τ / 2) * ((f (x + c * τ) + f (x - c * τ)) / 2) +
        (Real.exp (-β * τ / 2) / (2 * c)) *
          ∫ y in (x - c * τ)..(x + c * τ),
            ((β / 2) * f y + g y) *
              Real.besselI 0 ((β / 2) * Real.sqrt (τ ^ 2 - (y - x) ^ 2 / c ^ 2)) := by
  rfl

private lemma besselI_zero_le_five_fourths {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    Real.besselI 0 r ≤ 5 / 4 := by
  have hsum := Real.hasSum_besselI_natCast 0 r
  simp only [Nat.cast_zero, add_zero, pow_mul] at hsum
  have hgeom : HasSum (fun j : ℕ ↦ (1 / 16 : ℝ) ^ j) (1 - 1 / 16)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hle : Real.besselI 0 r ≤ (1 - 1 / 16)⁻¹ := by
    refine hasSum_le (fun j ↦ ?_) hsum hgeom
    have hr2 : (r / 2) ^ 2 ≤ 1 / 16 := by nlinarith
    have hnum : ((r / 2) ^ 2) ^ j ≤ (1 / 16 : ℝ) ^ j :=
      pow_le_pow_left₀ (sq_nonneg _) hr2 j
    have hden : (1 : ℝ) ≤ (Nat.factorial j : ℝ) * (Nat.factorial j : ℝ) := by
      have hj1 : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      nlinarith
    calc ((r / 2) ^ 2) ^ j / ((Nat.factorial j : ℝ) * (Nat.factorial j : ℝ))
        ≤ ((r / 2) ^ 2) ^ j / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = ((r / 2) ^ 2) ^ j := div_one _
      _ ≤ (1 / 16 : ℝ) ^ j := hnum
  linarith

private lemma paperDampedWaveFormula_counterexample_bound :
    paperDampedWaveFormula 2 1 (fun _ ↦ 1) (fun _ ↦ 0) (1 / 2) 0 ≤
      (13 / 8) * Real.exp (-1 / 2) := by
  have hformula :
      paperDampedWaveFormula 2 1 (fun _ ↦ 1) (fun _ ↦ 0) (1 / 2) 0 =
        Real.exp (-1 / 2) + (Real.exp (-1 / 2) / 2) *
          ∫ y in (-1 / 2 : ℝ)..(1 / 2),
            Real.besselI 0 (Real.sqrt ((1 / 2) ^ 2 - (y - 0) ^ 2 / 1 ^ 2)) := by
    simp only [paperDampedWaveFormula_def]
    norm_num
  have hint_le :
      (∫ y in (-1 / 2 : ℝ)..(1 / 2),
        Real.besselI 0 (Real.sqrt ((1 / 2) ^ 2 - (y - 0) ^ 2 / 1 ^ 2))) ≤ 5 / 4 := by
    have harg_cont : Continuous (fun y : ℝ ↦ (1 / 2 : ℝ) ^ 2 - (y - 0) ^ 2 / 1 ^ 2) :=
      continuous_const.sub (((continuous_id.sub continuous_const).pow 2).div_const _)
    have hcont0 : Continuous (Real.besselI (0 : ℝ)) := by
      simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0
    have hcont : Continuous (fun y : ℝ ↦
        Real.besselI 0 (Real.sqrt ((1 / 2) ^ 2 - (y - 0) ^ 2 / 1 ^ 2))) :=
      hcont0.comp harg_cont.sqrt
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun y hy ↦ by
        have hr0 : 0 ≤ Real.sqrt ((1 / 2) ^ 2 - (y - 0) ^ 2 / 1 ^ 2) := Real.sqrt_nonneg _
        have hr1 : Real.sqrt ((1 / 2) ^ 2 - (y - 0) ^ 2 / 1 ^ 2) ≤ 1 / 2 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          nlinarith [hy.1, hy.2]
        exact besselI_zero_le_five_fourths hr0 hr1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  rw [hformula]
  have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  nlinarith

/-- **Damped Wave Nonzero-Displacement Erratum Counterexample (`arXiv:2512.22366v1`, §4.3)**:
For $\beta = 2$, $c = 1$, $f(x) = 1$, and $g(x) = 0$, the true solution of
$\partial_\tau^2 v + 2 \partial_\tau v = \partial_x^2 v$ with $v(0, x) = 1$ and
$\partial_\tau v(0, x) = 0$ is the constant function $v(\tau, x) = 1$, whereas the paper's
formula evaluates at $(\tau, x) = (1 / 2, 0)$ to at most
$\frac{13}{8} e^{-1/2} < 1$ because it omits the $I_1$ derivative term generated by $f \neq 0$. -/
theorem dampedWaveFormula_nonzero_f_counterexample :
    let v_true : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsClassicalDampedWave1D 2 1 v_true ∧
      (∀ x : ℝ, v_true 0 x = 1) ∧
      (∀ x : ℝ, deriv (fun τ ↦ v_true τ x) 0 = 0) ∧
      paperDampedWaveFormula 2 1 (fun _ ↦ 1) (fun _ ↦ 0) (1 / 2) 0 ≤
        (13 / 8) * Real.exp (-1 / 2) ∧
      paperDampedWaveFormula 2 1 (fun _ ↦ 1) (fun _ ↦ 0) (1 / 2) 0 < 1 := by
  intro v_true
  refine ⟨(isClassicalDampedWave1D_iff 2 1 v_true).mpr fun τ x _ ↦ by simp [v_true],
    fun _ ↦ rfl, fun _ ↦ by simp [v_true], paperDampedWaveFormula_counterexample_bound, ?_⟩
  have hexp_bound : (13 / 8 : ℝ) < Real.exp (1 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hmul : (13 / 8 : ℝ) * Real.exp (-1 / 2) < 1 := by
    have hneg : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [hneg]
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    calc (13 / 8 : ℝ) * (Real.exp (1 / 2))⁻¹
        < Real.exp (1 / 2) * (Real.exp (1 / 2))⁻¹ :=
          mul_lt_mul_of_pos_right hexp_bound (inv_pos.mpr hpos)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  exact paperDampedWaveFormula_counterexample_bound.trans_lt hmul

end NonzeroDisplacementCounterexample

end

end

end Papers.arxiv_2512_22366
