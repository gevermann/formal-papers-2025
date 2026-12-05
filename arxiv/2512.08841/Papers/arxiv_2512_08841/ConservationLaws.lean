module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08841.LagrangianContinuum
public import Papers.arxiv_2512_08841.SpaceTimeBasis
public import Papers.arxiv_2512_08841.AlgebraicReduction
public import Papers.arxiv_2512_08841.NonzeroPressureSolvability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservation Properties of the Space-Time Variational Formulation

This module formalizes (under standard Lean axioms) Section 6 of Mukthesh Mahadev and Marc
Gerritsma, *"Space-time discretization for barotropic flow stemming from a multisymplectic
variational formulation"*, `arXiv:2512.08841v1`: exact conservation of mass, linear momentum,
angular momentum, and continuous total energy for both the continuous weak formulation and the
discrete space-time spectral-element system (including multi-element time stacking, explicit
inductive construction of multi-slab time-stacked solutions, and conservation instantiations;
discrete work-energy and trace kinetic-energy identities appear in `DiscreteEnergy.lean`).

## Main declarations

- **Mass**: `totalReferenceMass`, `totalDeformedMass`, `continuous_mass_conservation`,
  `continuous_mass_conservation_Icc`, `continuous_mass_conservation_time_invariant`.
- **Linear momentum**: `continuousLinearMomentum`, `continuous_linear_momentum_conservation`,
  `continuous_linear_momentum_nonconst_ext`, `discreteTotalMomentum`,
  `discreteTotalMomentum_eq_sum`, `discrete_linear_momentum_conservation_single`,
  `IsTimeStackedSolution`, `discrete_linear_momentum_conservation_stacked`.
- **Angular momentum**: `continuousAngularMomentum`, `matInner_adjugate_transpose_rot_grad`,
  `continuous_angular_momentum_conservation`, `discreteAngularMomentum`,
  `discreteAngularMomentum_eq_spatialRefIntegral`, `discreteTotalAngularMomentum`,
  `discreteTotalAngularMomentum_eq_spatialRefIntegral`,
  `discrete_angular_momentum_conservation_single`,
  `discrete_angular_momentum_conservation_stacked`.
- **Continuous energy**: `continuousKineticEnergy`, `continuousPotentialEnergy`,
  `continuousTotalEnergy`, `hasDerivAt_totalEnergyDensity`, `continuous_energy_conservation`.
- **Multi-slab time-stacked construction & conservation**: `exists_isTimeStackedSolution_of_step`,
  `exists_isTimeStackedSolution_zero_pressure`, `exists_isTimeStackedSolution_of_coercive`,
  `symmGLLNodes_exists_isTimeStackedSolution_zero_pressure`,
  `exists_isTimeStackedSolution_small_pressure`, `exists_isTimeStackedSolution_spatialOrder_zero`,
  `exists_timeStacked_zero_pressure_conservation`, `exists_timeStacked_small_pressure_conservation`,
  `exists_nontrivial_timeStacked_nonzero_pressure_gll`.

## Source correspondence

- `main.tex`, Sec. 2 & Sec. 7: `totalReferenceMass`, `totalDeformedMass`,
  `continuous_mass_conservation`.
- Sec. 5.4 & Sec. 6.1:
  `continuousLinearMomentum`, `continuous_linear_momentum_conservation`,
  `continuous_linear_momentum_nonconst_ext`, `discreteTotalMomentum`,
  `discrete_linear_momentum_conservation_single`, `IsTimeStackedSolution`,
  `discrete_linear_momentum_conservation_stacked`.
- Sec. 6.2: `continuousAngularMomentum`, `matInner_adjugate_transpose_rot_grad`,
  `continuous_angular_momentum_conservation`, `discreteAngularMomentum`,
  `discreteTotalAngularMomentum`, `discrete_angular_momentum_conservation_single`,
  `discrete_angular_momentum_conservation_stacked`.
- Sec. 6.3: `continuousKineticEnergy`, `continuousPotentialEnergy`, `continuousTotalEnergy`,
  `hasDerivAt_totalEnergyDensity`, `continuous_energy_conservation` (with discrete Section 6.3
  identities formalized in `Papers.arxiv_2512_08841.DiscreteEnergy`).
- Sec. 5.4, 6.1 & 6.2 (time-stacking construction & conservation):
  `exists_isTimeStackedSolution_of_step`, `exists_isTimeStackedSolution_zero_pressure`,
  `symmGLLNodes_exists_isTimeStackedSolution_zero_pressure`,
  `exists_isTimeStackedSolution_of_coercive`, `exists_isTimeStackedSolution_small_pressure`,
  `exists_isTimeStackedSolution_spatialOrder_zero`, `exists_timeStacked_zero_pressure_conservation`,
  `exists_timeStacked_small_pressure_conservation`,
  `exists_nontrivial_timeStacked_nonzero_pressure_gll`.

## Source discrepancies

In `arXiv:2512.08841v1` Section 6:
1. In Section 6.2, the discrete constitutive relation is written as
   $\widetilde{\bm{\pi}} = \mathbb{M}_{\rho_0}^{-1} \dot{\bm{\varphi}}$; in the assembled
   system `\eqref{eq:square_discrete_system}` (`IsDiscreteSpaceTimeSolution`),
   $\mathbb{M}_{\rho_0}^{-1}\overline{\widetilde{\bm{\pi}}} =
   \mathbb{E}_t^{1,0}\overline{\bm{\varphi}}$, so the inner product is
   $(\mathbb{E}_t^{1,0}\overline{\bm{\varphi}}_y)^\top\overline{\widetilde{\bm{\pi}}}_x -
   (\mathbb{E}_t^{1,0}\overline{\bm{\varphi}}_x)^\top\overline{\widetilde{\bm{\pi}}}_y =
   \overline{\widetilde{\bm{\pi}}}_y^\top\mathbb{M}_{\rho_0}^{-1}
   \overline{\widetilde{\bm{\pi}}}_x -
   \overline{\widetilde{\bm{\pi}}}_x^\top\mathbb{M}_{\rho_0}^{-1}
   \overline{\widetilde{\bm{\pi}}}_y = 0$, which vanishes by symmetry of
   $\mathbb{M}_{\rho_0}^{-1}$.
2. In Section 6.3, integrating $\int_{\mathcal{B}\times T} \widetilde{\bm{\pi}} \cdot
   \partial_t \dot{\bm{\varphi}}$ by parts in time yields $-\int_{\mathcal{B}\times T}
   \partial_t(\frac{1}{2}\rho_0\|\dot{\bm{\varphi}}\|^2)$ (opposite sign to the intermediate
   display), while $P_W = -\rho_0 \partial W/\partial J$ gives $(P_W - P_{ext})J\bm{F}^{-T} :
   \dot{\bm{F}} = -\partial_t(\rho_0 W + P_{ext} J)$ (also opposite sign, plus the ambient
   pressure potential $P_{ext} J$). Both minus signs cancel in the sum, yielding conservation of
   $\int_{\mathcal{B}} (\frac{1}{2}\rho_0\|\dot{\bm{\varphi}}\|^2 + \rho_0 W + P_{ext} J)$.
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped BigOperators Interval Polynomial ContDiff

public section

/-! ### Internal Calculus, Continuity, Integral, and Matrix Helpers -/

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x :=
  continuous_finsetSum _ fun i _ ↦ hf i

private lemma contDiff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {f : E → Fin n → ℝ} (hf : ContDiff ℝ m f) (i : Fin n) :
    ContDiff ℝ m (fun x ↦ f x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hf

private lemma hasDerivAt_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (X : E) :
    HasDerivAt (fun s ↦ u (s, X)) (fderiv ℝ u (t, X) (1, 0)) t :=
  (hu (t, X)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))

private lemma deriv_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (X : E) :
    deriv (fun s ↦ u (s, X)) t = fderiv ℝ u (t, X) (1, 0) :=
  (hasDerivAt_uncurry_fst hu t X).deriv

private lemma deriv_uncurry_snd_real_at {u : ℝ × ℝ → ℝ} {r J : ℝ}
    (hu : DifferentiableAt ℝ u (r, J)) :
    deriv (fun s ↦ u (r, s)) J = fderiv ℝ u (r, J) (0, 1) :=
  (hu.hasFDerivAt.comp_hasDerivAt J
    ((hasDerivAt_const J r).prodMk (hasDerivAt_id J))).deriv

private lemma fderiv_uncurry_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (X v : E) :
    fderiv ℝ (fun Y ↦ u (t, Y)) X v = fderiv ℝ u (t, X) (0, v) :=
  congr($(((hu (t, X)).hasFDerivAt.comp X
    ((hasFDerivAt_const t X).prodMk (hasFDerivAt_id X))).fderiv) v)

private lemma contDiff_fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (k + 1) u) (v : E) :
    ContDiff ℝ k (fun x ↦ fderiv ℝ u x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (contDiff_succ_iff_fderiv.mp hu).2.2

private lemma continuous_fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (v : E) : Continuous (fun x ↦ fderiv ℝ u x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hu.continuous_fderiv one_ne_zero)

private lemma contDiff_det_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ m (fun x ↦ M x i j)) : ContDiff ℝ m (fun x ↦ (M x).det) := by
  rw [show (fun x ↦ (M x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, M x (σ j) j from
    funext fun x ↦ Matrix.det_apply' (M x)]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun j _ ↦ hM (σ j) j)

private lemma contDiff_adjugate_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ m (fun x ↦ M x i j)) (i j : Fin n) :
    ContDiff ℝ m (fun x ↦ (M x).adjugate i j) := by
  rw [show (fun x ↦ (M x).adjugate i j) = fun x ↦ ((M x).updateRow j (Pi.single i 1)).det from
    funext fun x ↦ Matrix.adjugate_apply (M x) i j]
  refine contDiff_det_matrix fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simpa [Matrix.updateRow_self] using (contDiff_const : ContDiff ℝ m fun _ : E ↦ _)
  · simpa [Matrix.updateRow_ne hr] using hM r c

private lemma contDiff_materialVelocity_coord {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (i : Fin 2) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ materialVelocity φ p.1 p.2 i) := by
  have hi := contDiff_coord hφ i
  rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ materialVelocity φ p.1 p.2 i) =
      fun p ↦ fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ φ q.1 q.2 i) p (1, 0) from funext fun p ↦ by
    rw [materialVelocity_apply]
    exact deriv_uncurry_fst (hi.differentiable (by norm_num)) p.1 p.2]
  exact contDiff_fderiv_apply_const (k := 1) hi (1, 0)

private lemma contDiff_deformGrad_entry {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (i j : Fin 2) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ deformGrad φ p.1 p.2 i j) := by
  have hi := contDiff_coord hφ i
  rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ deformGrad φ p.1 p.2 i j) =
      fun p ↦ fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ φ q.1 q.2 i) p (0, Pi.single j 1) from
    funext fun p ↦ by
      rw [deformGrad_apply]
      exact fderiv_uncurry_snd (hi.differentiable (by norm_num)) p.1 p.2 (Pi.single j 1)]
  exact contDiff_fderiv_apply_const (k := 1) hi (0, Pi.single j 1)

private lemma integrable_ref2 {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma spatialRefIntegral_eq_prodIntegral {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) :
    spatialRefIntegral g = ∫ p, g p.1 p.2 ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
  rw [spatialRefIntegral_apply, MeasureTheory.integral_prod _ (integrable_ref2 hg)]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma spatialRefIntegral_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) :
    spatialRefIntegral (fun x y ↦ f x y - g x y) =
      spatialRefIntegral f - spatialRefIntegral g := by
  rw [spatialRefIntegral_eq_prodIntegral (hf.sub hg), spatialRefIntegral_eq_prodIntegral hf,
    spatialRefIntegral_eq_prodIntegral hg]
  exact MeasureTheory.integral_sub (integrable_ref2 hf) (integrable_ref2 hg)

private lemma integrable_prod_Ioc_Icc {n : ℕ} {a b : Fin n → ℝ} {T : ℝ}
    {f : ℝ × (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (Set.uIcc 0 T ×ˢ Set.Icc a b)) :
    Integrable f ((volume.restrict (Set.uIoc 0 T)).prod (volume.restrict (Set.Icc a b))) := by
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Subset.rfl)

private lemma isOpen_pos_pair : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)

private lemma contDiffOn_deriv_snd_pos {W : ℝ → ℝ → ℝ} {k : ℕ}
    (hW : ContDiffOn ℝ (k + 1) (Function.uncurry W) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) :
    ContDiffOn ℝ k (fun q : ℝ × ℝ ↦ deriv (W q.1) q.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  have hf : ContDiffOn ℝ k (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry W) q (0, 1))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hW.fderiv_of_isOpen isOpen_pos_pair (by simp))
  exact hf.congr fun q hq ↦ deriv_uncurry_snd_real_at
    ((hW.contDiffAt (isOpen_pos_pair.mem_nhds hq)).differentiableAt (by simp))

private lemma constitutive_eq_on_Icc {W : ℝ → ℝ → ℝ} {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {a b : Fin 2 → ℝ} {T P_ext : ℝ} {φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hT : 0 < T) (hab : ∀ i : Fin 2, a i < b i)
    (hsol : IsGaugeWeakSolution W ρ₀ a b T P_ext φ π_tilde)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hρ₀ : Continuous ρ₀) (hπ : Continuous (Function.uncurry π_tilde)) :
    ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Set.Icc a b,
      π_tilde t X = ρ₀ X • materialVelocity φ t X := by
  have hvel_c : ∀ i : Fin 2,
      Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ materialVelocity φ p.1 p.2 i) := fun i ↦ by
    have hi := contDiff_coord hφ i
    rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ materialVelocity φ p.1 p.2 i) =
        fun p ↦ fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ φ q.1 q.2 i) p (1, 0) from funext fun p ↦ by
      rw [materialVelocity_apply]
      exact deriv_uncurry_fst (hi.differentiable one_ne_zero) p.1 p.2]
    exact continuous_fderiv_apply_const hi (1, 0)
  let δπ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t X ↦ π_tilde t X - ρ₀ X • materialVelocity φ t X
  have hδπ_c : Continuous (Function.uncurry δπ) :=
    continuous_pi fun i ↦
      ((continuous_apply i).comp hπ).sub ((hρ₀.comp continuous_snd).mul (hvel_c i))
  have hweak := ((isGaugeWeakSolution_iff W ρ₀ a b T P_ext φ π_tilde).mp hsol).2.2.2 δπ hδπ_c
  let g : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ δπ p.1 p.2 ⬝ᵥ δπ p.1 p.2
  have hg_c : Continuous g := continuous_sum_univ fun i ↦
    ((continuous_apply i).comp hδπ_c).mul ((continuous_apply i).comp hδπ_c)
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ by
    have hge : g p = δπ p.1 p.2 0 * δπ p.1 p.2 0 + δπ p.1 p.2 1 * δπ p.1 p.2 1 := by
      simp [g, dotProduct, Fin.sum_univ_two]
    rw [hge]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  let S : Set (ℝ × (Fin 2 → ℝ)) := Set.Ioc 0 T ×ˢ Set.Icc a b
  let U : Set (ℝ × (Fin 2 → ℝ)) := Set.Ioo 0 T ×ˢ Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)
  have hUS : U ⊆ S := fun ⟨t, X⟩ ⟨ht, hX⟩ ↦
    ⟨Set.Ioo_subset_Ioc_self ht, ⟨fun i ↦ (hX i trivial).1.le, fun i ↦ (hX i trivial).2.le⟩⟩
  have hmeas_S : (volume.restrict S : Measure (ℝ × (Fin 2 → ℝ))) =
      (volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Icc a b)) := by
    rw [Measure.volume_eq_prod ℝ (Fin 2 → ℝ), Measure.prod_restrict]
  have hint_g : Integrable g (volume.restrict S) := by
    rw [hmeas_S, ← Set.uIoc_of_le hT.le]
    exact integrable_prod_Ioc_Icc hg_c.continuousOn
  have hint_0 : ∫ p, g p ∂(volume.restrict S) = 0 := by
    rw [hmeas_S, MeasureTheory.integral_prod g (by rw [← hmeas_S]; exact hint_g),
      ← intervalIntegral.integral_of_le hT.le]
    refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun X _ ↦ ?_) hweak
    simp only [g, δπ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have hU_zero : ∀ p ∈ U, g p = 0 := by
    intro p hp
    by_contra hp_ne
    have hp_pos : 0 < g p := lt_of_le_of_ne (hg_nn p) (Ne.symm hp_ne)
    let V : Set (ℝ × (Fin 2 → ℝ)) := U ∩ g ⁻¹' Set.Ioi 0
    have hV_open : IsOpen V :=
      (isOpen_Ioo.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)).inter
        (isOpen_Ioi.preimage hg_c)
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨p, hp, hp_pos⟩
    have hV_sub : V ⊆ Function.support g ∩ S :=
      fun q ⟨hqU, hq_pos⟩ ↦ ⟨ne_of_gt hq_pos, hUS hqU⟩
    have hsupp_m : MeasurableSet (Function.support g) :=
      (isClosed_eq hg_c continuous_const).isOpen_compl.measurableSet
    have hsupp_pos : 0 < (volume.restrict S) (Function.support g) := by
      rw [Measure.restrict_apply hsupp_m]
      exact hV_pos.trans_le (measure_mono hV_sub)
    have hint_pos := (MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn hint_g).mpr hsupp_pos
    linarith
  have hcl_U : closure U = Set.uIcc 0 T ×ˢ Set.Icc a b := by
    have hpi : (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (a i) (b i)) = Set.Icc a b := by
      ext X; simp [Set.mem_Icc]
    rw [show U = Set.Ioo 0 T ×ˢ Set.univ.pi fun i ↦ Set.Ioo (a i) (b i) from rfl,
      closure_prod_eq, closure_Ioo hT.ne, closure_pi_set, Set.uIcc_of_le hT.le]
    congr 1; rw [← hpi]
    exact congrArg (Set.pi Set.univ) (funext fun i ↦ closure_Ioo (hab i).ne)
  have hcl_zero : ∀ p ∈ closure U, g p = 0 :=
    (isClosed_eq hg_c continuous_const).closure_subset_iff.mpr hU_zero
  intro t ht X hX
  have hgx := hcl_zero (t, X) (hcl_U ▸ ⟨ht, hX⟩)
  have hsq : δπ t X 0 * δπ t X 0 + δπ t X 1 * δπ t X 1 = 0 := by
    simpa [g, dotProduct, Fin.sum_univ_two] using hgx
  have h0 : δπ t X 0 = 0 := by nlinarith
  have h1 : δπ t X 1 = 0 := by nlinarith
  ext i; fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (A : Matrix α β ℝ) (v : β → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma sum_fin_succ_endpoints {Nt : ℕ} (hNt : 1 ≤ Nt) (f : Fin (Nt + 1) → ℝ)
    (hf : ∀ k : Fin (Nt + 1), k ≠ 0 → k ≠ Fin.last Nt → f k = 0) :
    (∑ k : Fin (Nt + 1), f k) = f 0 + f (Fin.last Nt) := by
  have hne : (0 : Fin (Nt + 1)) ≠ Fin.last Nt := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (Fin.last Nt)),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ 0⟩)]
  have hrest : (∑ k ∈ (Finset.univ.erase (Fin.last Nt)).erase 0, f k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      hf k (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
  rw [hrest, add_zero, add_comm]

private lemma dotProduct_temporalTrace_sub {N Nt : ℕ} (hNt : 1 ≤ Nt)
    (v : PrimalNodeIdx N Nt → ℝ) (p₁ p₀ : SpatialNodeIdx N → ℝ) :
    v ⬝ᵥ (temporalTraceFinal N Nt *ᵥ p₁ - temporalTraceInit N Nt *ᵥ p₀) =
      ((temporalTraceFinal N Nt)ᵀ *ᵥ v) ⬝ᵥ p₁ - ((temporalTraceInit N Nt)ᵀ *ᵥ v) ⬝ᵥ p₀ := by
  have htr : v ⬝ᵥ (temporalTraceFinal N Nt *ᵥ p₁ - temporalTraceInit N Nt *ᵥ p₀) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (v (i, j, Fin.last Nt) * p₁ (i, j) - v (i, j, 0) * p₀ (i, j)) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htf : ∀ k : Fin (Nt + 1), (temporalTraceFinal N Nt *ᵥ p₁) (i, j, k) =
        if k = Fin.last Nt then p₁ (i, j) else 0 := fun k ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [temporalTraceFinal_apply, hi'.symm]) (fun h ↦ (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [temporalTraceFinal_apply, hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      by_cases hk : k = Fin.last Nt <;> simp [temporalTraceFinal_apply, hk]
    have hti : ∀ k : Fin (Nt + 1), (temporalTraceInit N Nt *ᵥ p₀) (i, j, k) =
        if k = 0 then p₀ (i, j) else 0 := fun k ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [temporalTraceInit_apply, hi'.symm]) (fun h ↦ (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [temporalTraceInit_apply, hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      by_cases hk : k = 0 <;> simp [temporalTraceInit_apply, hk]
    have hne : (0 : Fin (Nt + 1)) ≠ Fin.last Nt := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
    rw [sum_fin_succ_endpoints hNt _ (fun k hk0 hkl ↦ by
        simp [Pi.sub_apply, htf k, hti k, hk0, hkl])]
    simp only [Pi.sub_apply, htf, hti, ↓reduceIte, hne, hne.symm, sub_zero, zero_sub]
    ring
  rw [htr, dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [transpose_temporalTraceFinal_mulVec, transpose_temporalTraceInit_mulVec]

private lemma continuous_spatial_sum {N : ℕ} (c : SpatialNodeIdx N → ℝ)
    (px py : Fin (N + 1) → ℝ[X]) :
    Continuous fun q : ℝ × ℝ ↦ ∑ idx : SpatialNodeIdx N,
      c idx * (px idx.1).eval q.1 * (py idx.2).eval q.2 :=
  continuous_sum_univ fun _ ↦ (continuous_const.mul
    ((poly_eval_continuous _).comp continuous_fst)).mul
      ((poly_eval_continuous _).comp continuous_snd)

private lemma continuous_spatialPrimalExpand {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (u : SpatialNodeIdx N → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ spatialPrimalExpand ξ η u q.1 q.2 := by
  simp_rw [spatialPrimalExpand_apply, ← mul_assoc]; exact continuous_spatial_sum u _ _

private lemma continuous_spatialDualExpand {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (p : SpatialNodeIdx N → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ spatialDualExpand ξ η p q.1 q.2 := by
  simp_rw [spatialDualExpand_apply, ← mul_assoc]; exact continuous_spatial_sum p _ _

/-! ## 1. Conservation of Mass -/

/-- Total reference mass `∫_B ρ₀(X) dX` contained in a reference region `B ⊆ ℝ²`. -/
noncomputable def totalReferenceMass (ρ₀ : (Fin 2 → ℝ) → ℝ) (B : Set (Fin 2 → ℝ)) : ℝ :=
  ∫ X in B, ρ₀ X

/-- Unapplied definitional unfolding of `totalReferenceMass`. -/
theorem totalReferenceMass_def (ρ₀ : (Fin 2 → ℝ) → ℝ) (B : Set (Fin 2 → ℝ)) :
    totalReferenceMass ρ₀ B = ∫ X in B, ρ₀ X := by rfl

/-- Evaluation formula for `totalReferenceMass`. -/
@[simp, grind =] theorem totalReferenceMass_apply (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (B : Set (Fin 2 → ℝ)) : totalReferenceMass ρ₀ B = ∫ X in B, ρ₀ X := by rfl

/-- Total deformed mass `∫_B ρ(t, X) J(t, X) dX` pulled back to the reference region `B`. -/
noncomputable def totalDeformedMass (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  ∫ X in B, deformedDensity ρ₀ φ t X * jacobianDet φ t X

/-- Unapplied definitional unfolding of `totalDeformedMass`. -/
theorem totalDeformedMass_def (ρ₀ : (Fin 2 → ℝ) → ℝ) (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : Set (Fin 2 → ℝ)) : totalDeformedMass ρ₀ φ B =
      fun t ↦ ∫ X in B, deformedDensity ρ₀ φ t X * jacobianDet φ t X := by rfl

/-- Evaluation formula for `totalDeformedMass`. -/
@[simp, grind =] theorem totalDeformedMass_apply (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) :
    totalDeformedMass ρ₀ φ B t = ∫ X in B, deformedDensity ρ₀ φ t X * jacobianDet φ t X := by rfl

/-- Continuous mass conservation on any measurable reference domain `B` with nonvanishing
Jacobian determinant `J(t, X) ≠ 0`. -/
theorem continuous_mass_conservation {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {B : Set (Fin 2 → ℝ)} {t : ℝ}
    (hB : MeasurableSet B) (hJ : ∀ X ∈ B, jacobianDet φ t X ≠ 0) :
    totalDeformedMass ρ₀ φ B t = totalReferenceMass ρ₀ B := by
  rw [totalDeformedMass_apply, totalReferenceMass_apply]
  refine MeasureTheory.setIntegral_congr_fun hB fun X hX ↦ ?_
  have hJX : (deformGrad φ t X).det ≠ 0 := by simpa only [jacobianDet_apply] using hJ X hX
  rw [deformedDensity_apply, jacobianDet_apply]; exact div_mul_cancel₀ (ρ₀ X) hJX

/-- Continuous mass conservation specialized to rectangular domains `Set.Icc a b`. -/
theorem continuous_mass_conservation_Icc {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {a b : Fin 2 → ℝ} {t : ℝ}
    (hJ : ∀ X ∈ Set.Icc a b, jacobianDet φ t X ≠ 0) :
    totalDeformedMass ρ₀ φ (Set.Icc a b) t = totalReferenceMass ρ₀ (Set.Icc a b) :=
  continuous_mass_conservation measurableSet_Icc hJ

/-- Time invariance of total deformed mass across all `t : ℝ`. -/
theorem continuous_mass_conservation_time_invariant {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {B : Set (Fin 2 → ℝ)}
    (hB : MeasurableSet B) (hJ : ∀ t : ℝ, ∀ X ∈ B, jacobianDet φ t X ≠ 0) (t : ℝ) :
    totalDeformedMass ρ₀ φ B t = totalDeformedMass ρ₀ φ B 0 := by
  rw [continuous_mass_conservation hB (hJ t), continuous_mass_conservation hB (hJ 0)]

/-! ## 2. Conservation of Linear Momentum -/

/-- Total continuous linear momentum `∫_B π̃(t, X) dX ∈ ℝ²` over a reference region `B`. -/
noncomputable def continuousLinearMomentum (π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : Set (Fin 2 → ℝ)) (t : ℝ) : Fin 2 → ℝ := fun i ↦ ∫ X in B, π_tilde t X i

/-- Unapplied definitional unfolding of `continuousLinearMomentum`. -/
theorem continuousLinearMomentum_def (π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : Set (Fin 2 → ℝ)) :
    continuousLinearMomentum π_tilde B = fun t i ↦ ∫ X in B, π_tilde t X i := by rfl

/-- Componentwise evaluation formula for `continuousLinearMomentum`. -/
@[simp, grind =] theorem continuousLinearMomentum_apply
    (π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) (i : Fin 2) :
    continuousLinearMomentum π_tilde B t i = ∫ X in B, π_tilde t X i := by rfl

private lemma const_field_vel0 (c : Fin 2 → ℝ) (t : ℝ) (X : Fin 2 → ℝ) :
    materialVelocity (fun _ _ ↦ c) t X = 0 := by
  ext j; rw [materialVelocity_apply, deriv_const]; rfl

private lemma const_field_grad0 (c : Fin 2 → ℝ) (X : Fin 2 → ℝ) :
    spatialGradVec (fun _ ↦ c) X = 0 := by
  ext j k; simp [spatialGradVec_apply]

/-- Continuous conservation of total linear momentum under constant external pressure, obtained
by testing `IsGaugeWeakSolution` with constant rigid-body translations `δφ(t, X) = eᵢ`. -/
theorem continuous_linear_momentum_conservation {W : ℝ → ℝ → ℝ} {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {a b : Fin 2 → ℝ} {T P_ext : ℝ} {φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsol : IsGaugeWeakSolution W ρ₀ a b T P_ext φ π_tilde) :
    continuousLinearMomentum π_tilde (Set.Icc a b) T =
      continuousLinearMomentum π_tilde (Set.Icc a b) 0 := by
  ext i
  have hdot : ∀ t X, π_tilde t X ⬝ᵥ (Pi.single i 1 : Fin 2 → ℝ) = π_tilde t X i := fun t X ↦ by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
  have htest := ((isGaugeWeakSolution_iff W ρ₀ a b T P_ext φ π_tilde).mp hsol).2.2.1
    (fun _ _ ↦ Pi.single i 1) contDiff_const
  simp_rw [const_field_vel0, const_field_grad0, dotProduct_zero, matInner_apply,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, MeasureTheory.integral_zero,
    intervalIntegral.integral_zero, hdot] at htest
  rw [continuousLinearMomentum_apply, continuousLinearMomentum_apply]; linarith

/-- Linear momentum balance under spatially and temporally varying external boundary pressure
`P̂_ext(t, X)`, obtained by testing `IsFinalWeakSolution` with constant translations `c`. -/
theorem continuous_linear_momentum_nonconst_ext {W : ℝ → ℝ → ℝ} {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {a b : Fin 2 → ℝ} {T : ℝ} {P_ext_hat : ℝ → (Fin 2 → ℝ) → ℝ}
    {φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsol : IsFinalWeakSolution W ρ₀ a b T P_ext_hat φ π_tilde) (c : Fin 2 → ℝ) :
    (∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ c) - (∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ c) =
      -∫ t in 0..T,
        rectBoundaryTractionIntegral a b (P_ext_hat t) (deformGrad φ t) (fun _ ↦ c) := by
  have htest := ((isFinalWeakSolution_iff W ρ₀ a b T P_ext_hat φ π_tilde).mp hsol).2.2.1
    (fun _ _ ↦ c) contDiff_const
  simp_rw [const_field_vel0, const_field_grad0, dotProduct_zero, matInner_apply,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, MeasureTheory.integral_zero,
    intervalIntegral.integral_zero] at htest
  change 0 - ((∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ c) -
    ∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ c) = _ at htest; linarith

/-- Discrete total linear momentum `∫_{[-1, 1]^2} π̂^h(x, y) dx dy` on a spatial trace slice. -/
noncomputable def discreteTotalMomentum {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (πhat : SpatialNodeIdx N → ℝ) : ℝ := spatialRefIntegral (spatialDualExpand ξ η πhat)

/-- Unapplied definitional unfolding of `discreteTotalMomentum`. -/
theorem discreteTotalMomentum_def {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (πhat : SpatialNodeIdx N → ℝ) :
    discreteTotalMomentum ξ η πhat = spatialRefIntegral (spatialDualExpand ξ η πhat) := by rfl

/-- Evaluation formula for `discreteTotalMomentum`. -/
@[simp, grind =] theorem discreteTotalMomentum_apply {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (πhat : SpatialNodeIdx N → ℝ) :
    discreteTotalMomentum ξ η πhat = spatialRefIntegral (spatialDualExpand ξ η πhat) := by rfl

/-- Discrete total momentum equals the sum of nodal dual momentum degrees of freedom. -/
theorem discreteTotalMomentum_eq_sum {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (πhat : SpatialNodeIdx N → ℝ) :
    discreteTotalMomentum ξ η πhat = ∑ idx : SpatialNodeIdx N, πhat idx :=
  spatialRefIntegral_dual_eq_sum hξ hη πhat

/-- Single-element discrete conservation of total linear momentum in `x` and `y` for any
solution of the `6 × 6` discrete space-time algebraic system with `1 ≤ Nt`, `0 < ρ₀`, and
injective grids `ξ, η, τ`. -/
theorem discrete_linear_momentum_conservation_single {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N Nt → ℝ} {φx φy : PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀)
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    discreteTotalMomentum ξ η πhat1_x = discreteTotalMomentum ξ η πhat0_x ∧
      discreteTotalMomentum ξ η πhat1_y = discreteTotalMomentum ξ η πhat0_y := by
  rcases (isDiscreteSpaceTimeSolution_iff ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
    πx πy φx φy πhat1_x πhat1_y).mp hsol with ⟨hc_x, hc_y, hm_x, hm_y, _, _⟩
  have hπx := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πx φx).mp hc_x
  have hπy := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πy φy).mp hc_y
  have het : ∀ φ : PrimalNodeIdx N Nt → ℝ,
      (fun _ : PrimalNodeIdx N Nt ↦ (1 : ℝ)) ⬝ᵥ
        ((spaceTimeEt N Nt)ᵀ *ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φ))) = 0 :=
    fun φ ↦ by
      rw [dotProduct_mulVec_eq, Matrix.transpose_transpose, spaceTimeEt_mulVec_const,
        zero_dotProduct]
  rw [hπx] at hm_x; rw [hπy] at hm_y
  have hx_eq := congrArg (fun v ↦ (fun _ : PrimalNodeIdx N Nt ↦ (1 : ℝ)) ⬝ᵥ v) hm_x
  have hy_eq := congrArg (fun v ↦ (fun _ : PrimalNodeIdx N Nt ↦ (1 : ℝ)) ⬝ᵥ v) hm_y
  have htr : ∀ p₁ p₀ : SpatialNodeIdx N → ℝ,
      (fun _ : PrimalNodeIdx N Nt ↦ (1 : ℝ)) ⬝ᵥ (temporalTraceFinal N Nt *ᵥ p₁) -
      (fun _ : PrimalNodeIdx N Nt ↦ (1 : ℝ)) ⬝ᵥ (temporalTraceInit N Nt *ᵥ p₀) =
      ∑ idx : SpatialNodeIdx N, p₁ idx - ∑ idx : SpatialNodeIdx N, p₀ idx := fun p₁ p₀ ↦ by
    rw [← dotProduct_sub, dotProduct_temporalTrace_sub hNt]
    simp only [dotProduct, transpose_temporalTraceFinal_mulVec, transpose_temporalTraceInit_mulVec,
      one_mul]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, het φx, het φy,
    const_dotProduct_discretePKMatrix_mulVec, zero_add] at hx_eq hy_eq
  have htx := htr πhat1_x πhat0_x
  have hty := htr πhat1_y πhat0_y
  simp only [discreteTotalMomentum_eq_sum hξ hη]
  exact ⟨by linarith, by linarith⟩

/-- Multi-element time-stacked discrete space-time solution across `K + 1` sequential elements
`0, 1, ..., K`, where element `m + 1` takes the final traces of element `m` as initial data. -/
def IsTimeStackedSolution {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ)
    (Pw : ℕ → ℝ → ℝ → ℝ → ℝ) (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ)
    (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
    (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ) (K : ℕ) : Prop :=
  IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw 0) φ0_x φ0_y πhat0_x πhat0_y
    (πx 0) (πy 0) (φx 0) (φy 0) (πhat1_x 0) (πhat1_y 0) ∧
  ∀ m : ℕ, m < K → IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw (m + 1))
    ((temporalTraceFinal N Nt)ᵀ *ᵥ φx m) ((temporalTraceFinal N Nt)ᵀ *ᵥ φy m)
    (πhat1_x m) (πhat1_y m) (πx (m + 1)) (πy (m + 1))
    (φx (m + 1)) (φy (m + 1)) (πhat1_x (m + 1)) (πhat1_y (m + 1))

/-- Unapplied definitional unfolding of `IsTimeStackedSolution`. -/
theorem isTimeStackedSolution_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (ρ₀ : ℝ) (Pw : ℕ → ℝ → ℝ → ℝ → ℝ) (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ)
    (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
    (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ) :
    IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y =
      fun K ↦ IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw 0) φ0_x φ0_y πhat0_x πhat0_y
          (πx 0) (πy 0) (φx 0) (φy 0) (πhat1_x 0) (πhat1_y 0) ∧
        ∀ m : ℕ, m < K → IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw (m + 1))
          ((temporalTraceFinal N Nt)ᵀ *ᵥ φx m) ((temporalTraceFinal N Nt)ᵀ *ᵥ φy m)
          (πhat1_x m) (πhat1_y m) (πx (m + 1)) (πy (m + 1))
          (φx (m + 1)) (φy (m + 1)) (πhat1_x (m + 1)) (πhat1_y (m + 1)) := by rfl

/-- Pointwise characterization of `IsTimeStackedSolution`. -/
@[simp, grind =] theorem isTimeStackedSolution_iff {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℕ → ℝ → ℝ → ℝ → ℝ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) (πx πy : ℕ → TauEdgeIdx N Nt → ℝ)
    (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ) (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ) (K : ℕ) :
    IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y K ↔
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw 0) φ0_x φ0_y πhat0_x πhat0_y
        (πx 0) (πy 0) (φx 0) (φy 0) (πhat1_x 0) (πhat1_y 0) ∧
      ∀ m : ℕ, m < K → IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw (m + 1))
        ((temporalTraceFinal N Nt)ᵀ *ᵥ φx m) ((temporalTraceFinal N Nt)ᵀ *ᵥ φy m)
        (πhat1_x m) (πhat1_y m) (πx (m + 1)) (πy (m + 1))
        (φx (m + 1)) (φy (m + 1)) (πhat1_x (m + 1)) (πhat1_y (m + 1)) := by rfl

/-- Multi-element time-stacked conservation of total linear momentum across arbitrary sequences
of space-time elements for `1 ≤ Nt`, `0 < ρ₀`, and injective grids `ξ, η, τ`. -/
theorem discrete_linear_momentum_conservation_stacked {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℕ → ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : ℕ → TauEdgeIdx N Nt → ℝ} {φx φy : ℕ → PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀)
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ) :
    ∀ {K : ℕ}, IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K →
      discreteTotalMomentum ξ η (πhat1_x K) = discreteTotalMomentum ξ η πhat0_x ∧
        discreteTotalMomentum ξ η (πhat1_y K) = discreteTotalMomentum ξ η πhat0_y
  | 0, hstack =>
    discrete_linear_momentum_conservation_single hNt hρ hξ hη hτ
      ((isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0).mp hstack).1
  | K + 1, hstack => by
    have hiff := (isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (K + 1)).mp hstack
    have ih := discrete_linear_momentum_conservation_stacked hNt hρ hξ hη hτ
      ((isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K).mpr
        ⟨hiff.1, fun m hm ↦ hiff.2 m (Nat.lt_succ_of_lt hm)⟩)
    have hstep := discrete_linear_momentum_conservation_single hNt hρ hξ hη hτ
      (hiff.2 K (Nat.lt_succ_self K))
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩

/-! ## 3. Conservation of Angular Momentum -/

/-- Total continuous angular momentum `∫_B (π̃_x φ_y - π̃_y φ_x) dX` over a region `B`. -/
noncomputable def continuousAngularMomentum (φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : Set (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  ∫ X in B, (π_tilde t X 0 * φ t X 1 - π_tilde t X 1 * φ t X 0)

/-- Unapplied definitional unfolding of `continuousAngularMomentum`. -/
theorem continuousAngularMomentum_def (φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : Set (Fin 2 → ℝ)) : continuousAngularMomentum φ π_tilde B =
      fun t ↦ ∫ X in B, (π_tilde t X 0 * φ t X 1 - π_tilde t X 1 * φ t X 0) := by rfl

/-- Evaluation formula for `continuousAngularMomentum`. -/
@[simp, grind =] theorem continuousAngularMomentum_apply
    (φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) :
    continuousAngularMomentum φ π_tilde B t =
      ∫ X in B, (π_tilde t X 0 * φ t X 1 - π_tilde t X 1 * φ t X 0) := by rfl

/-- Skew-symmetric Piola contraction identity: for any planar map `ψ`, `(∇ψ).adjugateᵀ` is
Frobenius-orthogonal to the gradient of the rotated field `rotψ(Y) = [ψ₁(Y), -ψ₀(Y)]ᵀ`. -/
theorem matInner_adjugate_transpose_rot_grad (ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (X : Fin 2 → ℝ) :
    let rotψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ ![ψ Y 1, -ψ Y 0]
    matInner (spatialGradVec ψ X).adjugateᵀ (spatialGradVec rotψ X) = 0 := by
  intro rotψ
  have hrow0 : ∀ j : Fin 2, spatialGradVec rotψ X 0 j = spatialGradVec ψ X 1 j := fun _ ↦ by
    rw [spatialGradVec_apply, spatialGradVec_apply]; rfl
  have hrow1 : ∀ j : Fin 2, spatialGradVec rotψ X 1 j = -spatialGradVec ψ X 0 j := fun j ↦ by
    have hfun : (fun Y ↦ rotψ Y 1) = -(fun Y ↦ ψ Y 0) := rfl
    rw [spatialGradVec_apply, hfun, fderiv_neg, neg_apply, spatialGradVec_apply]
  rw [matInner_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    adjugate_transpose_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hrow0, hrow1]
  ring

/-- Continuous conservation of total angular momentum under constant external pressure, deriving
`π_tilde = ρ₀ • φ̇` on `[0, T] × Set.Icc a b` from `hsol.2.2.2` and testing `IsGaugeWeakSolution`
with the infinitesimal planar rotation `δφ = [φ_y, -φ_x]ᵀ`. -/
theorem continuous_angular_momentum_conservation {W : ℝ → ℝ → ℝ} {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {a b : Fin 2 → ℝ} {T P_ext : ℝ} {φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsol : IsGaugeWeakSolution W ρ₀ a b T P_ext φ π_tilde)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hρ₀ : Continuous ρ₀) (hπ : Continuous (Function.uncurry π_tilde)) :
    continuousAngularMomentum φ π_tilde (Set.Icc a b) T =
      continuousAngularMomentum φ π_tilde (Set.Icc a b) 0 := by
  have hsol_iff := (isGaugeWeakSolution_iff W ρ₀ a b T P_ext φ π_tilde).mp hsol
  rcases hsol_iff.1.eq_or_lt with hT0 | hT_pos
  · subst hT0; rfl
  · by_cases hab_lt : ∀ i : Fin 2, a i < b i
    · have hconst := constitutive_eq_on_Icc hT_pos hab_lt hsol hφ hρ₀ hπ
      let δφ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t X ↦ ![φ t X 1, -φ t X 0]
      have hδφ_cd : ContDiff ℝ 1 (Function.uncurry δφ) := by
        rw [contDiff_pi]; intro i; fin_cases i
        · exact contDiff_coord hφ 1
        · exact (contDiff_coord hφ 0).neg
      have hstress0 : ∀ (t : ℝ) (X : Fin 2 → ℝ),
          matInner ((materialPressure W (ρ₀ X) (jacobianDet φ t X) - P_ext) •
            (deformGrad φ t X).adjugateᵀ) (spatialGradVec (δφ t) X) = 0 := fun t X ↦ by
        rw [matInner_smul_left, congrFun₂ (deformGrad_def φ) t X]
        exact mul_eq_zero_of_right _ (matInner_adjugate_transpose_rot_grad (φ t) X)
      have hkin0 : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Set.Icc a b,
          π_tilde t X ⬝ᵥ materialVelocity δφ t X = 0 := fun t ht X hX ↦ by
        have hv0 : materialVelocity δφ t X 0 = materialVelocity φ t X 1 := by
          rw [materialVelocity_apply, materialVelocity_apply]; rfl
        have hv1 : materialVelocity δφ t X 1 = -materialVelocity φ t X 0 := by
          have hd : HasDerivAt (fun s ↦ φ s X 0)
              (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ φ q.1 q.2 0) (t, X) (1, 0)) t :=
            hasDerivAt_uncurry_fst ((contDiff_coord hφ 0).differentiable one_ne_zero) t X
          rw [materialVelocity_apply, materialVelocity_apply]
          change deriv (-fun s ↦ φ s X 0) t = _
          rw [hd.neg.deriv, hd.deriv]
        rw [hconst t ht X hX, dotProduct, Fin.sum_univ_two, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, hv0, hv1]; ring
      have hkin_int : (∫ t in 0..T, ∫ X in Set.Icc a b,
          π_tilde t X ⬝ᵥ materialVelocity δφ t X) = 0 := by
        rw [intervalIntegral.integral_congr fun t ht ↦
            MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ hkin0 t ht X hX,
          intervalIntegral.integral_zero]
      have hbdry : ∀ (t : ℝ) (X : Fin 2 → ℝ),
          π_tilde t X ⬝ᵥ δφ t X = π_tilde t X 0 * φ t X 1 - π_tilde t X 1 * φ t X 0 := fun t X ↦ by
        simp [δφ, dotProduct, Fin.sum_univ_two]; ring
      have htest := hsol_iff.2.2.1 δφ hδφ_cd
      simp_rw [hstress0, MeasureTheory.integral_zero, intervalIntegral.integral_zero,
        hkin_int, hbdry] at htest
      rw [continuousAngularMomentum_apply, continuousAngularMomentum_apply]; linarith
    · have hex : ∃ i : Fin 2, a i = b i := by
        by_contra hne
        exact hab_lt fun i ↦ lt_of_le_of_ne (hsol_iff.2.1 i) fun heq ↦ hne ⟨i, heq⟩
      rcases hex with ⟨i₀, hi₀⟩
      have hvol : volume (Set.Icc a b) = 0 := by
        rw [Real.volume_Icc_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp only [continuousAngularMomentum_apply, Measure.restrict_eq_zero.mpr hvol,
        MeasureTheory.integral_zero_measure]

/-- Single-component discrete angular momentum pairing `φ_slice ⬝ᵥ πhat` on a spatial slice. -/
def discreteAngularMomentum {N : ℕ} (φ_slice πhat : SpatialNodeIdx N → ℝ) : ℝ := φ_slice ⬝ᵥ πhat

/-- Unapplied definitional unfolding of `discreteAngularMomentum`. -/
theorem discreteAngularMomentum_def {N : ℕ} :
    discreteAngularMomentum (N := N) = fun φ_slice πhat ↦ φ_slice ⬝ᵥ πhat := by rfl

/-- Evaluation formula for `discreteAngularMomentum`. -/
@[simp, grind =] theorem discreteAngularMomentum_apply {N : ℕ}
    (φ_slice πhat : SpatialNodeIdx N → ℝ) :
    discreteAngularMomentum φ_slice πhat = φ_slice ⬝ᵥ πhat := by rfl

/-- Integral representation of `discreteAngularMomentum` on `[-1, 1]^2`. -/
theorem discreteAngularMomentum_eq_spatialRefIntegral {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (φ_slice πhat : SpatialNodeIdx N → ℝ) :
    discreteAngularMomentum φ_slice πhat = spatialRefIntegral (fun x y ↦
      spatialPrimalExpand ξ η φ_slice x y * spatialDualExpand ξ η πhat x y) :=
  (spatialRefIntegral_primal_mul_dual hξ hη φ_slice πhat).symm

/-- Discrete total planar angular momentum `φ_y ⬝ᵥ π̂_x - φ_x ⬝ᵥ π̂_y` on a spatial slice. -/
def discreteTotalAngularMomentum {N : ℕ}
    (φx_slice φy_slice πhat_x πhat_y : SpatialNodeIdx N → ℝ) : ℝ :=
  φy_slice ⬝ᵥ πhat_x - φx_slice ⬝ᵥ πhat_y

/-- Unapplied definitional unfolding of `discreteTotalAngularMomentum`. -/
theorem discreteTotalAngularMomentum_def {N : ℕ} : discreteTotalAngularMomentum (N := N) =
    fun φx_slice φy_slice πhat_x πhat_y ↦ φy_slice ⬝ᵥ πhat_x - φx_slice ⬝ᵥ πhat_y := by rfl

/-- Evaluation formula for `discreteTotalAngularMomentum`. -/
@[simp, grind =] theorem discreteTotalAngularMomentum_apply {N : ℕ}
    (φx_slice φy_slice πhat_x πhat_y : SpatialNodeIdx N → ℝ) :
    discreteTotalAngularMomentum φx_slice φy_slice πhat_x πhat_y =
      φy_slice ⬝ᵥ πhat_x - φx_slice ⬝ᵥ πhat_y := by rfl

/-- Integral representation of `discreteTotalAngularMomentum` on `[-1, 1]^2`. -/
theorem discreteTotalAngularMomentum_eq_spatialRefIntegral {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (φx_slice φy_slice πhat_x πhat_y : SpatialNodeIdx N → ℝ) :
    discreteTotalAngularMomentum φx_slice φy_slice πhat_x πhat_y =
      spatialRefIntegral (fun x y ↦
        spatialDualExpand ξ η πhat_x x y * spatialPrimalExpand ξ η φy_slice x y -
        spatialDualExpand ξ η πhat_y x y * spatialPrimalExpand ξ η φx_slice x y) := by
  have hswap : ∀ p u : SpatialNodeIdx N → ℝ,
      (fun x y ↦ spatialDualExpand ξ η p x y * spatialPrimalExpand ξ η u x y) =
      fun x y ↦ spatialPrimalExpand ξ η u x y * spatialDualExpand ξ η p x y :=
    fun p u ↦ by ext x y; ring
  rw [spatialRefIntegral_sub
      ((continuous_spatialDualExpand ξ η πhat_x).mul
        (continuous_spatialPrimalExpand ξ η φy_slice))
      ((continuous_spatialDualExpand ξ η πhat_y).mul
        (continuous_spatialPrimalExpand ξ η φx_slice)),
    hswap πhat_x φy_slice, hswap πhat_y φx_slice,
    spatialRefIntegral_primal_mul_dual hξ hη, spatialRefIntegral_primal_mul_dual hξ hη,
    discreteTotalAngularMomentum_apply]

/-- Single-element discrete conservation of total angular momentum for `1 ≤ Nt`, `0 < ρ₀`, and
injective grids `ξ, η, τ`, obtained by eliminating `πx, πy` via `velocityMassMatrix` and testing
the discrete `x`- and `y`-momentum equations against `φy` and `-φx`. -/
theorem discrete_angular_momentum_conservation_single {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N Nt → ℝ} {φx φy : PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀)
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx)
        ((temporalTraceFinal N Nt)ᵀ *ᵥ φy) πhat1_x πhat1_y =
      discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y := by
  rcases (isDiscreteSpaceTimeSolution_iff ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
    πx πy φx φy πhat1_x πhat1_y).mp hsol with ⟨hc_x, hc_y, hm_x, hm_y, hi_x, hi_y⟩
  have hπx := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πx φx).mp hc_x
  have hπy := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πy φy).mp hc_y
  have hkin_symm : φy ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πx) = φx ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πy) := by
    rw [hπx, hπy, dotProduct_mulVec_eq, Matrix.transpose_transpose]
    conv_rhs => rw [dotProduct_mulVec_eq, Matrix.transpose_transpose]
    rw [dotProduct_mulVec_eq (spaceTimeEt N Nt *ᵥ φy), (isSymm_velocityMassMatrix ξ η τ ρ₀).eq,
      dotProduct_comm _ _]
  have hx_eq := congrArg (fun v ↦ φy ⬝ᵥ v) hm_x
  have hy_eq := congrArg (fun v ↦ φx ⬝ᵥ v) hm_y
  simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_discretePKMatrix_self,
    add_zero, sub_zero] at hx_eq hy_eq
  have htx : φy ⬝ᵥ (temporalTraceFinal N Nt *ᵥ πhat1_x) -
      φy ⬝ᵥ (temporalTraceInit N Nt *ᵥ πhat0_x) =
      ((temporalTraceFinal N Nt)ᵀ *ᵥ φy) ⬝ᵥ πhat1_x - φ0_y ⬝ᵥ πhat0_x := by
    rw [← dotProduct_sub, dotProduct_temporalTrace_sub hNt φy πhat1_x πhat0_x, hi_y]
  have hty : φx ⬝ᵥ (temporalTraceFinal N Nt *ᵥ πhat1_y) -
      φx ⬝ᵥ (temporalTraceInit N Nt *ᵥ πhat0_y) =
      ((temporalTraceFinal N Nt)ᵀ *ᵥ φx) ⬝ᵥ πhat1_y - φ0_x ⬝ᵥ πhat0_y := by
    rw [← dotProduct_sub, dotProduct_temporalTrace_sub hNt φx πhat1_y πhat0_y, hi_x]
  rw [discreteTotalAngularMomentum_apply, discreteTotalAngularMomentum_apply]; linarith

/-- Multi-element time-stacked conservation of total angular momentum across sequential
space-time elements for `1 ≤ Nt`, `0 < ρ₀`, and injective grids `ξ, η, τ`. -/
theorem discrete_angular_momentum_conservation_stacked {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℕ → ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : ℕ → TauEdgeIdx N Nt → ℝ} {φx φy : ℕ → PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀)
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ) :
    ∀ {K : ℕ}, IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K →
      discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
          ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
        discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y
  | 0, hstack =>
    discrete_angular_momentum_conservation_single hNt hρ hξ hη hτ
      ((isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0).mp hstack).1
  | K + 1, hstack => by
    have hiff := (isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (K + 1)).mp hstack
    have ih := discrete_angular_momentum_conservation_stacked hNt hρ hξ hη hτ
      ((isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K).mpr
        ⟨hiff.1, fun m hm ↦ hiff.2 m (Nat.lt_succ_of_lt hm)⟩)
    exact (discrete_angular_momentum_conservation_single hNt hρ hξ hη hτ
      (hiff.2 K (Nat.lt_succ_self K))).trans ih

/-! ## 4. Conservation of Energy -/

/-- Continuous total kinetic energy `∫_B (1 / 2) ρ₀(X) |φ̇(t, X)|² dX`. -/
noncomputable def continuousKineticEnergy (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  ∫ X in B, (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity φ t X)

/-- Unapplied definitional unfolding of `continuousKineticEnergy`. -/
theorem continuousKineticEnergy_def (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) :
    continuousKineticEnergy ρ₀ φ B = fun t ↦
      ∫ X in B, (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity φ t X) := by rfl

/-- Evaluation formula for `continuousKineticEnergy`. -/
@[simp, grind =] theorem continuousKineticEnergy_apply (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) :
    continuousKineticEnergy ρ₀ φ B t =
      ∫ X in B, (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity φ t X) := by rfl

/-- Continuous total potential energy `∫_B (ρ₀(X) W(ρ₀(X), J(t, X)) + P_ext J(t, X)) dX`. -/
noncomputable def continuousPotentialEnergy (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (P_ext : ℝ) (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  ∫ X in B, (ρ₀ X * W (ρ₀ X) (jacobianDet φ t X) + P_ext * jacobianDet φ t X)

/-- Unapplied definitional unfolding of `continuousPotentialEnergy`. -/
theorem continuousPotentialEnergy_def (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ) (P_ext : ℝ)
    (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) :
    continuousPotentialEnergy W ρ₀ P_ext φ B = fun t ↦
      ∫ X in B, (ρ₀ X * W (ρ₀ X) (jacobianDet φ t X) + P_ext * jacobianDet φ t X) := by rfl

/-- Evaluation formula for `continuousPotentialEnergy`. -/
@[simp, grind =] theorem continuousPotentialEnergy_apply (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (P_ext : ℝ) (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) :
    continuousPotentialEnergy W ρ₀ P_ext φ B t =
      ∫ X in B, (ρ₀ X * W (ρ₀ X) (jacobianDet φ t X) + P_ext * jacobianDet φ t X) := by rfl

/-- Continuous total energy `E(t) = E_kin(t) + E_pot(t)` under ambient pressure `P_ext`. -/
noncomputable def continuousTotalEnergy (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (P_ext : ℝ) (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  continuousKineticEnergy ρ₀ φ B t + continuousPotentialEnergy W ρ₀ P_ext φ B t

/-- Unapplied definitional unfolding of `continuousTotalEnergy`. -/
theorem continuousTotalEnergy_def (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ) (P_ext : ℝ)
    (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) :
    continuousTotalEnergy W ρ₀ P_ext φ B = fun t ↦
      continuousKineticEnergy ρ₀ φ B t + continuousPotentialEnergy W ρ₀ P_ext φ B t := by rfl

/-- Evaluation formula for `continuousTotalEnergy`. -/
@[simp, grind =] theorem continuousTotalEnergy_apply (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (P_ext : ℝ) (φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Set (Fin 2 → ℝ)) (t : ℝ) :
    continuousTotalEnergy W ρ₀ P_ext φ B t =
      continuousKineticEnergy ρ₀ φ B t + continuousPotentialEnergy W ρ₀ P_ext φ B t := by rfl

private lemma hasDerivAt_deformGrad_entry {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (X : Fin 2 → ℝ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s ↦ deformGrad φ s X i j)
      (spatialGradVec (materialVelocity φ t) X i j) t := by
  let u : ℝ × (Fin 2 → ℝ) → ℝ := fun q ↦ φ q.1 q.2 i
  have hu : ContDiff ℝ 2 u := contDiff_coord hφ i
  have hdf : Differentiable ℝ (fderiv ℝ u) :=
    (contDiff_succ_iff_fderiv.mp hu).2.2.differentiable one_ne_zero
  let v₁ : ℝ × (Fin 2 → ℝ) := (1, 0)
  let v₂ : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hfd : ∀ v w, fderiv ℝ (fun p ↦ fderiv ℝ u p v) (t, X) w =
      fderiv ℝ (fderiv ℝ u) (t, X) w v := fun v w ↦
    congr($(((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (t, X)
      (hdf (t, X)).hasFDerivAt).fderiv) w)
  have hd_t := hasDerivAt_uncurry_fst
    ((contDiff_fderiv_apply_const (k := 1) hu v₂).differentiable one_ne_zero) t X
  rw [hfd v₂ v₁] at hd_t
  have his : IsSymmSndFDerivAt ℝ u (t, X) :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [show (fun s ↦ deformGrad φ s X i j) = fun s ↦ fderiv ℝ u (s, X) v₂ from funext fun s ↦ by
      rw [deformGrad_apply]
      exact fderiv_uncurry_snd (hu.differentiable (by norm_num)) s X (Pi.single j 1),
    spatialGradVec_apply,
    show (fun Y ↦ materialVelocity φ t Y i) = fun Y ↦ fderiv ℝ u (t, Y) v₁ from funext fun Y ↦ by
      rw [materialVelocity_apply]; exact deriv_uncurry_fst (hu.differentiable (by norm_num)) t Y,
    fderiv_uncurry_snd ((contDiff_fderiv_apply_const (k := 1) hu v₁).differentiable one_ne_zero)
      t X (Pi.single j 1), hfd v₁ v₂, his.eq v₂ v₁]
  exact hd_t

private lemma hasDerivAt_kineticEnergyDensity {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (X : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ s X ⬝ᵥ materialVelocity φ s X))
      (ρ₀ X * (materialAccel φ t X ⬝ᵥ materialVelocity φ t X)) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin 2, materialVelocity φ s X i * materialVelocity φ s X i)
      (∑ i : Fin 2, (materialAccel φ t X i * materialVelocity φ t X i +
        materialVelocity φ t X i * materialAccel φ t X i)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd := (contDiff_materialVelocity_coord hφ i).differentiable one_ne_zero
    have hv : HasDerivAt (fun s ↦ materialVelocity φ s X i) (materialAccel φ t X i) t := by
      rw [show materialAccel φ t X i =
          fderiv ℝ (fun p ↦ materialVelocity φ p.1 p.2 i) (t, X) (1, 0) by
        rw [congrFun₂ (materialAccel_def φ) t X]; exact deriv_uncurry_fst hd t X]
      exact hasDerivAt_uncurry_fst hd t X
    exact hv.mul hv
  change HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * ρ₀ X) *
      ∑ i : Fin 2, materialVelocity φ s X i * materialVelocity φ s X i) _ t
  convert hsum.const_mul ((1 / 2 : ℝ) * ρ₀ X) using 1
  simp only [dotProduct, Fin.sum_univ_two]; ring

/-- Pointwise time-derivative identity for `(1/2) ρ₀ |φ̇|² + ρ₀ W(ρ₀, J) + P_ext J` along any
`C²` flow `φ` and `C¹` internal energy `W` on `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}`. -/
theorem hasDerivAt_totalEnergyDensity {W : ℝ → ℝ → ℝ} {φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (ρ₀ : (Fin 2 → ℝ) → ℝ) (P_ext : ℝ) (X : Fin 2 → ℝ) (t : ℝ)
    (hρ_pos : 0 < ρ₀ X) (hJ_pos : 0 < jacobianDet φ t X) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ s X ⬝ᵥ materialVelocity φ s X) +
        ρ₀ X * W (ρ₀ X) (jacobianDet φ s X) + P_ext * jacobianDet φ s X)
      (ρ₀ X * (materialAccel φ t X ⬝ᵥ materialVelocity φ t X) -
        matInner ((materialPressure W (ρ₀ X) (jacobianDet φ t X) - P_ext) •
          (deformGrad φ t X).adjugateᵀ) (spatialGradVec (materialVelocity φ t) X)) t := by
  have hF_d := hasDerivAt_deformGrad_entry hφ X t
  have hpt : (ρ₀ X, (deformGrad φ t X).det) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    ⟨hρ_pos, by simpa [jacobianDet_apply] using hJ_pos⟩
  have hW_diff : DifferentiableAt ℝ (Function.uncurry W) (ρ₀ X, (deformGrad φ t X).det) :=
    (hW.contDiffAt (isOpen_pos_pair.mem_nhds hpt)).differentiableAt one_ne_zero
  have hW_r : DifferentiableAt ℝ (W (ρ₀ X)) (deformGrad φ t X).det :=
    hW_diff.comp (deformGrad φ t X).det ((differentiableAt_const (ρ₀ X)).prodMk differentiableAt_id)
  have hint : HasDerivAt (fun s ↦ ρ₀ X * W (ρ₀ X) (jacobianDet φ s X))
      (-matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X))
        (spatialGradVec (materialVelocity φ t) X)) t := by
    have hneg := (hasDerivAt_neg_internalEnergy_det
      (F := fun s ↦ deformGrad φ s X)
      (F' := fun s ↦ spatialGradVec (materialVelocity φ t) X) hF_d hW_r).neg
    exact (show (fun s ↦ -(-ρ₀ X * W (ρ₀ X) (deformGrad φ s X).det)) =
      fun s ↦ ρ₀ X * W (ρ₀ X) (jacobianDet φ s X) from
        funext fun s ↦ (by rw [jacobianDet_apply]; ring)) ▸ hneg
  have hext : HasDerivAt (fun s ↦ P_ext * jacobianDet φ s X)
      (P_ext * matInner (deformGrad φ t X).adjugateᵀ
        (spatialGradVec (materialVelocity φ t) X)) t :=
    (show (fun s ↦ P_ext * (deformGrad φ s X).det) =
      fun s ↦ P_ext * jacobianDet φ s X from funext fun s ↦ by rw [jacobianDet_apply]) ▸
      ((hasDerivAt_matrix_det (F := fun s ↦ deformGrad φ s X)
        (F' := fun s ↦ spatialGradVec (materialVelocity φ t) X) hF_d).const_mul P_ext)
  convert ((hasDerivAt_kineticEnergyDensity hφ ρ₀ X t).add hint).add hext using 1
  rw [congrFun₂ (piolaKirchhoffStress_def W) (ρ₀ X) (deformGrad φ t X), sub_smul]
  simp only [jacobianDet_apply, matInner_sub_left, matInner_smul_left]; ring

/-- Continuous conservation of total energy `E(T) = E(0)` under constant external pressure,
deriving `π_tilde = ρ₀ • φ̇` on `[0, T] × Set.Icc a b` from the weak constitutive law and
testing `IsGaugeWeakSolution` with `δφ = materialVelocity φ`. -/
theorem continuous_energy_conservation {W : ℝ → ℝ → ℝ} {ρ₀ : (Fin 2 → ℝ) → ℝ}
    {a b : Fin 2 → ℝ} {T P_ext : ℝ} {φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsol : IsGaugeWeakSolution W ρ₀ a b T P_ext φ π_tilde)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ₀ : Continuous ρ₀) (hπ : Continuous (Function.uncurry π_tilde))
    (hρ_pos : ∀ X ∈ Set.Icc a b, 0 < ρ₀ X)
    (hJ_pos : ∀ t ∈ Set.Icc 0 T, ∀ X ∈ Set.Icc a b, 0 < jacobianDet φ t X) :
    continuousTotalEnergy W ρ₀ P_ext φ (Set.Icc a b) T =
      continuousTotalEnergy W ρ₀ P_ext φ (Set.Icc a b) 0 := by
  have hsol_iff := (isGaugeWeakSolution_iff W ρ₀ a b T P_ext φ π_tilde).mp hsol
  rcases hsol_iff.1.eq_or_lt with hT0 | hT_pos
  · subst hT0; rfl
  · by_cases hab_lt : ∀ i : Fin 2, a i < b i
    · have hconst := constitutive_eq_on_Icc hT_pos hab_lt hsol (hφ.of_le one_le_two) hρ₀ hπ
      have hvel_cd := contDiff_materialVelocity_coord hφ
      have hgrad_cd := contDiff_deformGrad_entry hφ
      have haccel_c : ∀ i : Fin 2,
          Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ materialAccel φ p.1 p.2 i) := fun i ↦ by
        rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ materialAccel φ p.1 p.2 i) =
            fun p ↦ fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ materialVelocity φ q.1 q.2 i) p (1, 0) from
          funext fun p ↦ by
            rw [congrFun₂ (materialAccel_def φ) p.1 p.2]
            exact deriv_uncurry_fst ((hvel_cd i).differentiable one_ne_zero) p.1 p.2]
        exact continuous_fderiv_apply_const (hvel_cd i) (1, 0)
      have hJ_c : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ jacobianDet φ p.1 p.2) := by
        rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ jacobianDet φ p.1 p.2) =
            fun p ↦ (deformGrad φ p.1 p.2).det from funext fun p ↦ jacobianDet_apply _ _ _]
        exact (contDiff_det_matrix hgrad_cd).continuous
      let D : Set (ℝ × (Fin 2 → ℝ)) := {p | 0 < ρ₀ p.2 ∧ 0 < jacobianDet φ p.1 p.2}
      have huIcc_sub_D : Set.uIcc 0 T ×ˢ Set.Icc a b ⊆ D := by
        rw [Set.uIcc_of_le hT_pos.le]
        exact fun ⟨t, X⟩ ⟨ht, hX⟩ ↦ ⟨hρ_pos X hX, hJ_pos t ht X hX⟩
      have hPW_c : ContinuousOn
          (fun p : ℝ × (Fin 2 → ℝ) ↦ materialPressure W (ρ₀ p.2) (jacobianDet φ p.1 p.2)) D := by
        have hW_d : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (W q.1) q.2)
            {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
          (contDiffOn_deriv_snd_pos (k := 0) (by simpa using hW)).continuousOn
        rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ materialPressure W (ρ₀ p.2) (jacobianDet φ p.1 p.2)) =
            fun p ↦ -(ρ₀ p.2 * deriv (W (ρ₀ p.2)) (jacobianDet φ p.1 p.2)) from
          funext fun _ ↦ materialPressure_apply _ _ _]
        exact ((hρ₀.comp continuous_snd).continuousOn.mul
          (hW_d.comp ((hρ₀.comp continuous_snd).prodMk hJ_c).continuousOn fun p hp ↦ hp)).neg
      have hvgrad_c : ∀ i j : Fin 2,
          Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ spatialGradVec (materialVelocity φ p.1) p.2 i j) :=
        fun i j ↦ by
          rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ spatialGradVec (materialVelocity φ p.1) p.2 i j) =
              fun p ↦ fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦ materialVelocity φ q.1 q.2 i)
                p (0, Pi.single j 1) from funext fun p ↦ by
            rw [spatialGradVec_apply]
            exact fderiv_uncurry_snd ((hvel_cd i).differentiable one_ne_zero) p.1 p.2
              (Pi.single j 1)]
          exact continuous_fderiv_apply_const (hvel_cd i) (0, Pi.single j 1)
      let A : ℝ × (Fin 2 → ℝ) → ℝ :=
        fun p ↦ ρ₀ p.2 * (materialAccel φ p.1 p.2 ⬝ᵥ materialVelocity φ p.1 p.2)
      let B_str : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ matInner
        ((materialPressure W (ρ₀ p.2) (jacobianDet φ p.1 p.2) - P_ext) •
          (deformGrad φ p.1 p.2).adjugateᵀ) (spatialGradVec (materialVelocity φ p.1) p.2)
      have hA_c : Continuous A := (hρ₀.comp continuous_snd).mul
        (continuous_sum_univ fun i ↦ (haccel_c i).mul (hvel_cd i).continuous)
      have hB_c : ContinuousOn B_str D := by
        rw [show B_str = fun p ↦ ∑ i : Fin 2, ∑ j : Fin 2,
            ((materialPressure W (ρ₀ p.2) (jacobianDet φ p.1 p.2) - P_ext) *
              (deformGrad φ p.1 p.2).adjugate j i) *
              spatialGradVec (materialVelocity φ p.1) p.2 i j from funext fun p ↦ (by
          simp only [B_str, matInner_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.transpose_apply])]
        exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
          ((hPW_c.sub continuousOn_const).mul
            (contDiff_adjugate_entry hgrad_cd j i).continuous.continuousOn).mul
            (hvgrad_c i j).continuousOn
      let eKin (t₀ : ℝ) (X : Fin 2 → ℝ) : ℝ :=
        (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ t₀ X ⬝ᵥ materialVelocity φ t₀ X)
      let ePot (t₀ : ℝ) (X : Fin 2 → ℝ) : ℝ :=
        ρ₀ X * W (ρ₀ X) (jacobianDet φ t₀ X) + P_ext * jacobianDet φ t₀ X
      have hiKin : ∀ t₀, IntegrableOn (eKin t₀) (Set.Icc a b) := fun t₀ ↦
        ((continuous_const.mul hρ₀).mul (continuous_sum_univ fun i ↦
          ((hvel_cd i).continuous.comp (Continuous.prodMk_right t₀)).mul
            ((hvel_cd i).continuous.comp (Continuous.prodMk_right t₀)))).integrableOn_Icc
      have hiPot : ∀ t₀ ∈ Set.Icc 0 T, IntegrableOn (ePot t₀) (Set.Icc a b) := fun t₀ ht₀ ↦ by
        have hpair : ContinuousOn (fun X : Fin 2 → ℝ ↦ (ρ₀ X, jacobianDet φ t₀ X))
            (Set.Icc a b) :=
          (hρ₀.prodMk (hJ_c.comp (Continuous.prodMk_right t₀))).continuousOn
        have hW_c : ContinuousOn (fun X ↦ W (ρ₀ X) (jacobianDet φ t₀ X)) (Set.Icc a b) :=
          hW.continuousOn.comp hpair fun X hX ↦ ⟨hρ_pos X hX, hJ_pos t₀ ht₀ X hX⟩
        exact ((hρ₀.continuousOn.mul hW_c).add
          (continuousOn_const.mul
            (hJ_c.comp (Continuous.prodMk_right t₀)).continuousOn)).integrableOn_Icc
      have hkin_ftc : (∫ t in 0..T, ∫ X in Set.Icc a b, A (t, X)) =
          continuousKineticEnergy ρ₀ φ (Set.Icc a b) T -
            continuousKineticEnergy ρ₀ φ (Set.Icc a b) 0 := by
        rw [MeasureTheory.intervalIntegral_integral_swap
          (integrable_prod_Ioc_Icc hA_c.continuousOn)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun X _ ↦
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ ↦ hasDerivAt_kineticEnergyDensity hφ ρ₀ X t)
              ((hA_c.comp (Continuous.prodMk_left X)).intervalIntegrable 0 T),
          MeasureTheory.integral_sub (hiKin T) (hiKin 0)]; rfl
      have htot_ftc : (∫ t in 0..T, ∫ X in Set.Icc a b, (A (t, X) - B_str (t, X))) =
          continuousTotalEnergy W ρ₀ P_ext φ (Set.Icc a b) T -
            continuousTotalEnergy W ρ₀ P_ext φ (Set.Icc a b) 0 := by
        rw [MeasureTheory.intervalIntegral_integral_swap
          (integrable_prod_Ioc_Icc ((hA_c.continuousOn.sub hB_c).mono huIcc_sub_D))]
        have hinner : ∀ X ∈ Set.Icc a b, (∫ t in 0..T, (A (t, X) - B_str (t, X))) =
            (eKin T + ePot T) X - (eKin 0 + ePot 0) X := fun X hX ↦ by
          have hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt
              (fun s ↦ (1 / 2 : ℝ) * ρ₀ X *
                (materialVelocity φ s X ⬝ᵥ materialVelocity φ s X) +
                ρ₀ X * W (ρ₀ X) (jacobianDet φ s X) + P_ext * jacobianDet φ s X)
              (A (t, X) - B_str (t, X)) t := fun t ht ↦ by
            have ht' : t ∈ Set.Icc 0 T := Set.uIcc_of_le hT_pos.le ▸ ht
            exact hasDerivAt_totalEnergyDensity hφ hW ρ₀ P_ext X t (hρ_pos X hX)
              (hJ_pos t ht' X hX)
          have hint : IntervalIntegrable (fun s ↦ A (s, X) - B_str (s, X)) volume 0 T :=
            ((hA_c.continuousOn.sub hB_c).comp (Continuous.prodMk_left X).continuousOn
              (fun s hs ↦ huIcc_sub_D ⟨hs, hX⟩)).intervalIntegrable
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
          dsimp only [A, B_str] at hftc ⊢; rw [hftc]; dsimp only [Pi.add_apply, eKin, ePot]; ring
        have hT_mem : T ∈ Set.Icc 0 T := ⟨hT_pos.le, le_rfl⟩
        have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hinner,
          MeasureTheory.integral_sub ((hiKin T).add (hiPot T hT_mem))
            ((hiKin 0).add (hiPot 0 h0_mem))]
        simp only [Pi.add_apply]
        rw [MeasureTheory.integral_add (hiKin T) (hiPot T hT_mem),
          MeasureTheory.integral_add (hiKin 0) (hiPot 0 h0_mem)]; rfl
      have hsub_int : (∫ t in 0..T, ∫ X in Set.Icc a b, (A (t, X) - B_str (t, X))) =
          (∫ t in 0..T, ∫ X in Set.Icc a b, A (t, X)) -
            ∫ t in 0..T, ∫ X in Set.Icc a b, B_str (t, X) := by
        rw [← intervalIntegral.integral_sub
            (intervalIntegrable_iff.mpr
              (integrable_prod_Ioc_Icc hA_c.continuousOn).integral_prod_left)
            (intervalIntegrable_iff.mpr
              (integrable_prod_Ioc_Icc (hB_c.mono huIcc_sub_D)).integral_prod_left)]
        exact intervalIntegral.integral_congr fun t ht ↦ MeasureTheory.integral_sub
          ((hA_c.comp (Continuous.prodMk_right t)).integrableOn_Icc)
          ((hB_c.comp (Continuous.prodMk_right t).continuousOn
            fun X hX ↦ huIcc_sub_D ⟨ht, hX⟩).integrableOn_Icc)
      have htest := ((isGaugeWeakSolution_iff W ρ₀ a b T P_ext φ π_tilde).mp hsol).2.2.1
        (materialVelocity φ) (contDiff_pi.mpr hvel_cd)
      have hterm1 : (∫ t in 0..T, ∫ X in Set.Icc a b,
          π_tilde t X ⬝ᵥ materialVelocity (materialVelocity φ) t X) =
          ∫ t in 0..T, ∫ X in Set.Icc a b, A (t, X) := by
        refine intervalIntegral.integral_congr fun t ht ↦
          MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun X hX ↦ ?_
        have hma : materialVelocity (materialVelocity φ) t X = materialAccel φ t X := by
          ext i; simp
        rw [hconst t ht X hX, smul_dotProduct, smul_eq_mul, hma, dotProduct_comm]
      have hterm : ∀ t₀ ∈ Set.uIcc 0 T,
          (∫ X in Set.Icc a b, π_tilde t₀ X ⬝ᵥ materialVelocity φ t₀ X) =
          2 * continuousKineticEnergy ρ₀ φ (Set.Icc a b) t₀ := fun t₀ ht₀ ↦ by
        rw [continuousKineticEnergy_apply, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun X hX ↦ ?_
        rw [hconst t₀ ht₀ X hX, smul_dotProduct]; ring
      rw [hterm1, hterm T Set.right_mem_uIcc, hterm 0 Set.left_mem_uIcc] at htest
      change (∫ t in 0..T, ∫ X in Set.Icc a b, A (t, X)) - _ + _ +
        (∫ t in 0..T, ∫ X in Set.Icc a b, B_str (t, X)) = 0 at htest; linarith
    · have hex : ∃ i : Fin 2, a i = b i := by
        by_contra hne
        exact hab_lt fun i ↦ lt_of_le_of_ne (hsol_iff.2.1 i) fun heq ↦ hne ⟨i, heq⟩
      rcases hex with ⟨i₀, hi₀⟩
      have hvol : volume (Set.Icc a b) = 0 := by
        rw [Real.volume_Icc_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp only [continuousTotalEnergy_apply, continuousKineticEnergy_apply,
        continuousPotentialEnergy_apply, Measure.restrict_eq_zero.mpr hvol,
        MeasureTheory.integral_zero_measure]

/-! ## 5. Multi-Slab Time-Stacked Solution Construction and Conservation Instantiations -/

/-- Inductive construction of a multi-slab `IsTimeStackedSolution` across `K + 1` sequential
space-time elements from a slab-wise unique solvability hypothesis `hstep`, with uniqueness on
every slab `m ≤ K`. -/
theorem exists_isTimeStackedSolution_of_step {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℕ → ℝ → ℝ → ℝ → ℝ} (K : ℕ)
    (hstep : ∀ m : ℕ, m ≤ K → ∀ φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ,
      ∃! sol : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
          (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
          (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ),
        IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw m) φ0_x φ0_y πhat0_x πhat0_y
          sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1 sol.2.2.2.2.1 sol.2.2.2.2.2)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) :
    ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
      IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
        IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
          πx' πy' φx' φy' πhat1_x' πhat1_y' K →
        ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧ φy' m = φy m ∧
          πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m := by
  classical
  let step : ℕ → (SpatialNodeIdx N → ℝ) → (SpatialNodeIdx N → ℝ) →
      (SpatialNodeIdx N → ℝ) → (SpatialNodeIdx N → ℝ) → _ := fun m ax ay bx by_ ↦
    if hm : m ≤ K then (hstep m hm ax ay bx by_).choose else (0, 0, 0, 0, 0, 0)
  have hspec : ∀ m (hm : m ≤ K) ax ay bx by_,
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw m) ax ay bx by_
        (step m ax ay bx by_).1 (step m ax ay bx by_).2.1 (step m ax ay bx by_).2.2.1
        (step m ax ay bx by_).2.2.2.1 (step m ax ay bx by_).2.2.2.2.1
        (step m ax ay bx by_).2.2.2.2.2 := fun m hm ax ay bx by_ ↦ by
    simp only [step, hm, ↓reduceDIte]; exact (hstep m hm ax ay bx by_).choose_spec.1
  have huniq : ∀ m (hm : m ≤ K) ax ay bx by_ sol,
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (Pw m) ax ay bx by_
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1 sol.2.2.2.2.1 sol.2.2.2.2.2 →
      sol = step m ax ay bx by_ := fun m hm ax ay bx by_ sol hsol ↦ by
    simp only [step, hm, ↓reduceDIte]; exact (hstep m hm ax ay bx by_).choose_spec.2 sol hsol
  let seq : ℕ → _ := Nat.rec (step 0 φ0_x φ0_y πhat0_x πhat0_y) fun m prev ↦
    step (m + 1) ((temporalTraceFinal N Nt)ᵀ *ᵥ prev.2.2.1)
      ((temporalTraceFinal N Nt)ᵀ *ᵥ prev.2.2.2.1) prev.2.2.2.2.1 prev.2.2.2.2.2
  refine ⟨fun m ↦ (seq m).1, fun m ↦ (seq m).2.1, fun m ↦ (seq m).2.2.1,
    fun m ↦ (seq m).2.2.2.1, fun m ↦ (seq m).2.2.2.2.1, fun m ↦ (seq m).2.2.2.2.2, ?_, ?_⟩
  · rw [isTimeStackedSolution_iff]
    exact ⟨hspec 0 (Nat.zero_le K) φ0_x φ0_y πhat0_x πhat0_y,
      fun m hm ↦ hspec (m + 1) hm _ _ _ _⟩
  · intro πx' πy' φx' φy' πhat1_x' πhat1_y' hstack'
    have hiff' := (isTimeStackedSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K).mp hstack'
    have heq_all : ∀ m : ℕ, m ≤ K →
        (πx' m, πy' m, φx' m, φy' m, πhat1_x' m, πhat1_y' m) = seq m := by
      intro m; induction m with
      | zero => exact fun _ ↦ huniq 0 (Nat.zero_le K) φ0_x φ0_y πhat0_x πhat0_y _ hiff'.1
      | succ m ih =>
        intro hm
        have hp := ih (Nat.le_of_succ_le hm)
        have hsol_m := hiff'.2 m hm
        have h1 : φx' m = (seq m).2.2.1 := congrArg (fun t ↦ t.2.2.1) hp
        have h2 : φy' m = (seq m).2.2.2.1 := congrArg (fun t ↦ t.2.2.2.1) hp
        have h3 : πhat1_x' m = (seq m).2.2.2.2.1 := congrArg (fun t ↦ t.2.2.2.2.1) hp
        have h4 : πhat1_y' m = (seq m).2.2.2.2.2 := congrArg (fun t ↦ t.2.2.2.2.2) hp
        rw [h1, h2, h3, h4] at hsol_m
        exact huniq (m + 1) hm _ _ _ _ _ hsol_m
    intro m hm; have h := heq_all m hm
    exact ⟨congrArg (fun t ↦ t.1) h, congrArg (fun t ↦ t.2.1) h,
      congrArg (fun t ↦ t.2.2.1) h, congrArg (fun t ↦ t.2.2.2.1) h,
      congrArg (fun t ↦ t.2.2.2.2.1) h, congrArg (fun t ↦ t.2.2.2.2.2) h⟩

/-- Existence and slab-wise uniqueness (on `m ≤ K`) of a multi-slab `IsTimeStackedSolution`
under zero gauge pressure for `1 ≤ Nt`, `0 < ρ₀`, injective grids `ξ, η, τ`, and arbitrary
initial data. -/
theorem exists_isTimeStackedSolution_zero_pressure {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) (K : ℕ) :
    ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
      IsTimeStackedSolution ξ η τ ρ₀ (fun _ _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
        IsTimeStackedSolution ξ η τ ρ₀ (fun _ _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
          πx' πy' φx' φy' πhat1_x' πhat1_y' K →
        ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧ φy' m = φy m ∧
          πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m :=
  exists_isTimeStackedSolution_of_step K
    (fun _ _ ↦ existsUnique_isDiscreteSpaceTimeSolution_zero_pressure hNt hρ hξ hη hτ)
    φ0_x φ0_y πhat0_x πhat0_y

/-- Concrete Gauss–Lobatto–Legendre specialization of multi-slab zero-pressure solvability on
`FiniteElement.symmGLLNodes N` and `FiniteElement.symmGLLNodes Nt`, asserting endpoint pinning
`τ 0 = -1`, `τ (Fin.last Nt) = 1`, and unique time-stacked solution on slabs `m ≤ K`. -/
theorem symmGLLNodes_exists_isTimeStackedSolution_zero_pressure (N : ℕ) {Nt : ℕ}
    (hNt : 1 ≤ Nt) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) (K : ℕ) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    τ 0 = -1 ∧ τ (Fin.last Nt) = 1 ∧
    ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
      IsTimeStackedSolution ξ ξ τ ρ₀ (fun _ _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
        IsTimeStackedSolution ξ ξ τ ρ₀ (fun _ _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
          πx' πy' φx' φy' πhat1_x' πhat1_y' K →
        ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧ φy' m = φy m ∧
          πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m := by
  have hbase := symmGLLNodes_existsUnique_isDiscreteSpaceTimeSolution_zero_pressure N hNt hρ
  exact ⟨(hbase φ0_x φ0_y πhat0_x πhat0_y).1, (hbase φ0_x φ0_y πhat0_x πhat0_y).2.1,
    exists_isTimeStackedSolution_of_step K (fun _ _ ax ay bx by_ ↦ (hbase ax ay bx by_).2.2)
      φ0_x φ0_y πhat0_x πhat0_y⟩

/-- Existence and slab-wise uniqueness (on `m ≤ K`) of a multi-slab `IsTimeStackedSolution` for
any gauge-pressure sequence `Pw` with coercive reduced block operators on slabs `m ≤ K`. -/
theorem exists_isTimeStackedSolution_of_coercive {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (Pw : ℕ → ℝ → ℝ → ℝ → ℝ) (K : ℕ)
    (hcoerc : ∀ m : ℕ, m ≤ K → ∀ Vx Vy : TauEdgeIdx N Nt → ℝ, (Vx ≠ 0 ∨ Vy ≠ 0) →
      0 < Vx ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ Vx) +
        Vy ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ Vy) +
        2 * (Vx ⬝ᵥ (reducedPKMatrix ξ η τ (Pw m) *ᵥ Vy)))
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) :
    ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
      IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
        IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
          πx' πy' φx' φy' πhat1_x' πhat1_y' K →
        ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧ φy' m = φy m ∧
          πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m :=
  exists_isTimeStackedSolution_of_step K
    (fun m hm ↦ existsUnique_isDiscreteSpaceTimeSolution_of_coercive hρ hξ hη hτ (Pw m)
      (hcoerc m hm))
    φ0_x φ0_y πhat0_x πhat0_y

/-- Existence and slab-wise uniqueness (on `m ≤ K`) of a multi-slab `IsTimeStackedSolution` for
any sequence of continuous gauge pressures `Pw` uniformly bounded by a positive threshold `δ` on
`[-1, 1]^3`. -/
theorem exists_isTimeStackedSolution_small_pressure {N Nt : ℕ} (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (K : ℕ) :
    ∃ δ > (0 : ℝ), ∀ (Pw : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ m : ℕ, m ≤ K → Continuous (fun p : ℝ × ℝ × ℝ ↦ Pw m p.1 p.2.1 p.2.2) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          |Pw m x y t| ≤ δ) →
      ∀ φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ,
      ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
        (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
        IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
          πx πy φx φy πhat1_x πhat1_y K ∧
        ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
          IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
            πx' πy' φx' φy' πhat1_x' πhat1_y' K →
          ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧ φy' m = φy m ∧
            πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m := by
  obtain ⟨δ, hδ, hsol⟩ := existsUnique_isDiscreteSpaceTimeSolution_small_pressure hNt hρ hξ hη hτ
  exact ⟨δ, hδ, fun Pw hPw φ0_x φ0_y πhat0_x πhat0_y ↦
    exists_isTimeStackedSolution_of_step K (fun m hm ↦ hsol (Pw m) (hPw m hm).1 (hPw m hm).2)
      φ0_x φ0_y πhat0_x πhat0_y⟩

/-- Existence and slab-wise uniqueness (on `m ≤ K`) of a multi-slab `IsTimeStackedSolution` at
spatial polynomial degree `N = 0` for an arbitrary sequence of gauge pressures `Pw`. -/
theorem exists_isTimeStackedSolution_spatialOrder_zero {Nt : ℕ}
    {ξ η : Fin 1 → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (Pw : ℕ → ℝ → ℝ → ℝ → ℝ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx 0 → ℝ) (K : ℕ) :
    ∃ (πx πy : ℕ → TauEdgeIdx 0 Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx 0 Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx 0 → ℝ),
      IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      ∀ πx' πy' φx' φy' πhat1_x' πhat1_y',
        IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
          πx' πy' φx' φy' πhat1_x' πhat1_y' K →
        ∀ m : ℕ, m ≤ K → πx' m = πx m ∧ πy' m = πy m ∧ φx' m = φx m ∧ φy' m = φy m ∧
          πhat1_x' m = πhat1_x m ∧ πhat1_y' m = πhat1_y m :=
  exists_isTimeStackedSolution_of_step K
    (fun m _ ↦ existsUnique_isDiscreteSpaceTimeSolution_spatialOrder_zero hρ hξ hη hτ (Pw m))
    φ0_x φ0_y πhat0_x πhat0_y

/-- Combined multi-slab existence and exact linear and angular momentum conservation under zero
gauge pressure across `K + 1` sequential space-time elements. -/
theorem exists_timeStacked_zero_pressure_conservation {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) (K : ℕ) :
    ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
      IsTimeStackedSolution ξ η τ ρ₀ (fun _ _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      (discreteTotalMomentum ξ η (πhat1_x K) = discreteTotalMomentum ξ η πhat0_x ∧
        discreteTotalMomentum ξ η (πhat1_y K) = discreteTotalMomentum ξ η πhat0_y) ∧
      discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
          ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
        discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y := by
  obtain ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack, _⟩ :=
    exists_isTimeStackedSolution_zero_pressure hNt hρ hξ hη hτ φ0_x φ0_y πhat0_x πhat0_y K
  exact ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack,
    discrete_linear_momentum_conservation_stacked hNt hρ hξ hη hτ hstack,
    discrete_angular_momentum_conservation_stacked hNt hρ hξ hη hτ hstack⟩

/-- Combined multi-slab existence and exact linear and angular momentum conservation for any
sequence of small continuous nonzero gauge pressures `Pw` across `K + 1` sequential elements. -/
theorem exists_timeStacked_small_pressure_conservation {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (K : ℕ) :
    ∃ δ > (0 : ℝ), ∀ (Pw : ℕ → ℝ → ℝ → ℝ → ℝ),
      (∀ m : ℕ, m ≤ K → Continuous (fun p : ℝ × ℝ × ℝ ↦ Pw m p.1 p.2.1 p.2.2) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          |Pw m x y t| ≤ δ) →
      ∀ φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ,
      ∃ (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
        (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
        IsTimeStackedSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
          πx πy φx φy πhat1_x πhat1_y K ∧
        (discreteTotalMomentum ξ η (πhat1_x K) = discreteTotalMomentum ξ η πhat0_x ∧
          discreteTotalMomentum ξ η (πhat1_y K) = discreteTotalMomentum ξ η πhat0_y) ∧
        discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
            ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
          discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y := by
  obtain ⟨δ, hδ, hstack_all⟩ := exists_isTimeStackedSolution_small_pressure hNt hρ hξ hη hτ K
  refine ⟨δ, hδ, fun Pw hPw φ0_x φ0_y πhat0_x πhat0_y ↦ ?_⟩
  obtain ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack, _⟩ :=
    hstack_all Pw hPw φ0_x φ0_y πhat0_x πhat0_y
  exact ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack,
    discrete_linear_momentum_conservation_stacked hNt hρ hξ hη hτ hstack,
    discrete_angular_momentum_conservation_stacked hNt hρ hξ hη hτ hstack⟩

/-- Unconditional non-degenerate Gauss–Lobatto–Legendre witness of a multi-slab time-stacked
solution with strictly positive constant gauge pressure `c > 0`, nontrivial initial linear
momentum `1 ≠ 0`, and nontrivial initial angular momentum `-1 ≠ 0`, conserving both invariants
across all `K + 1` sequential space-time elements. -/
theorem exists_nontrivial_timeStacked_nonzero_pressure_gll (N : ℕ) {Nt K : ℕ}
    (hNt : 1 ≤ Nt) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    let φ0_x : SpatialNodeIdx N → ℝ := fun (i, _) ↦ ξ i
    let φ0_y : SpatialNodeIdx N → ℝ := fun (_, j) ↦ ξ j
    let πhat0_x : SpatialNodeIdx N → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let πhat0_y : SpatialNodeIdx N → ℝ := 0
    τ 0 = -1 ∧ τ (Fin.last Nt) = 1 ∧
    discreteTotalMomentum ξ ξ πhat0_x = 1 ∧
    discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y = -1 ∧
    ∃ (c : ℝ) (πx πy : ℕ → TauEdgeIdx N Nt → ℝ) (φx φy : ℕ → PrimalNodeIdx N Nt → ℝ)
      (πhat1_x πhat1_y : ℕ → SpatialNodeIdx N → ℝ),
      0 < c ∧
      IsTimeStackedSolution ξ ξ τ ρ₀ (fun _ _ _ _ ↦ c) φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y K ∧
      (discreteTotalMomentum ξ ξ (πhat1_x K) = discreteTotalMomentum ξ ξ πhat0_x ∧
        discreteTotalMomentum ξ ξ (πhat1_y K) = discreteTotalMomentum ξ ξ πhat0_y) ∧
      discreteTotalAngularMomentum ((temporalTraceFinal N Nt)ᵀ *ᵥ φx K)
          ((temporalTraceFinal N Nt)ᵀ *ᵥ φy K) (πhat1_x K) (πhat1_y K) =
        discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y := by
  dsimp only
  let ξ := FiniteElement.symmGLLNodes N
  let τ := FiniteElement.symmGLLNodes Nt
  let φ0_x : SpatialNodeIdx N → ℝ := fun (i, _) ↦ ξ i
  let φ0_y : SpatialNodeIdx N → ℝ := fun (_, j) ↦ ξ j
  let πhat0_x : SpatialNodeIdx N → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  let πhat0_y : SpatialNodeIdx N → ℝ := 0
  have hξ : Function.Injective ξ := FiniteElement.injective_symmGLLNodes N
  have hτ : Function.Injective τ := FiniteElement.injective_symmGLLNodes Nt
  have hlin0 : discreteTotalMomentum ξ ξ πhat0_x = 1 := by
    rw [discreteTotalMomentum_eq_sum hξ hξ]; simp [πhat0_x]
  have hang0 : discreteTotalAngularMomentum φ0_x φ0_y πhat0_x πhat0_y = -1 := by
    rw [discreteTotalAngularMomentum_apply]
    simp [πhat0_y, dotProduct, πhat0_x, φ0_y, ξ, FiniteElement.symmGLLNodes_zero]
  obtain ⟨δ, hδ, hcons⟩ := exists_timeStacked_small_pressure_conservation hNt hρ hξ hξ hτ K
  have hPw : ∀ m : ℕ, m ≤ K → Continuous (fun _ : ℝ × ℝ × ℝ ↦ δ) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |δ| ≤ δ :=
    fun _ _ ↦ ⟨continuous_const, fun _ _ _ _ _ _ ↦ (abs_of_pos hδ).le⟩
  obtain ⟨πx, πy, φx, φy, πhat1_x, πhat1_y, hstack, hlin, hang⟩ :=
    hcons (fun _ _ _ _ ↦ δ) hPw φ0_x φ0_y πhat0_x πhat0_y
  exact ⟨FiniteElement.symmGLLNodes_zero Nt, FiniteElement.symmGLLNodes_last hNt, hlin0, hang0,
    δ, πx, πy, φx, φy, πhat1_x, πhat1_y, hδ, hstack, hlin, hang⟩

end

end Papers.arxiv_2512_08841
