module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, "The
   Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property",
   arXiv:2505.07244 (v2), https://arxiv.org/abs/2505.07244. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07244.Architecture

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Approximation Foundations, Parameterized Neural DDEs, and Basic Neural DDEs

Formalization of Sections 3.1 (`\label{sec:universal}`: *Universal Embedding and Universal
Approximation*) and 3.2 (`\label{sec:nonaugmentedbasic}`: *Basic Non-Augmented Neural DDEs*) of
Christian Kuehn and Sara-Viola Kuntz, *The Influence of the Memory Capacity of Neural DDEs on the
Universal Approximation Property*, `arXiv:2505.07244v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_07244.HasUniversalApproximation`,
  `Papers.arxiv_2505_07244.HasUniversalEmbedding`,
  `Papers.arxiv_2505_07244.HasUniversalApproximationOn`,
  `Papers.arxiv_2505_07244.HasUniversalEmbeddingOn`,
  `Papers.arxiv_2505_07244.CkOnSpace`, `Papers.arxiv_2505_07244.CkbOnSpace`,
  `Papers.arxiv_2505_07244.IsLipschitzOnWith`,
  `Papers.arxiv_2505_07244.InNDDEWithLipWeights`:
  universal approximation, universal embedding, and target smoothness spaces $C^k(\mathcal{X},
  \mathbb{R}^q)$
  and $C^k_b(\mathcal{X}, \mathbb{R}^q)$.
- `Papers.arxiv_2505_07244.thm_dde_general_parameterized_a`,
  `Papers.arxiv_2505_07244.thm_dde_general_parameterized_b`,
  `Papers.arxiv_2505_07244.NDDEDimLipCont`,
  `Papers.arxiv_2505_07244.thm_dde_general_parameterized_b_of_hasUniversalApproximationOn`,
  `Papers.arxiv_2505_07244.exists_thm_dde_general_parameterized_b_witness`,
  `Papers.arxiv_2505_07244.ex_dde_general_parameterized_b_nonlipschitz_divergence`,
  `Papers.arxiv_2505_07244.ndde_exists_uniform_fderiv_bound`,
  `Papers.arxiv_2505_07244.not_hasUniversalApproximationOn_nddeClass_ck_univ`:
  relationship between general and parameterized neural DDEs, non-Lipschitz
  trajectory divergence counterexample, and uniform derivative bound for $k \ge 1$.
- `Papers.arxiv_2505_07244.ex_minus_x_not_embedded_ode`,
  `Papers.arxiv_2505_07244.ex_minus_x_embedded_dde`,
  `Papers.arxiv_2505_07244.thm_universal_zhu_c0`,
  `Papers.arxiv_2505_07244.thm_universal_zhu_cb`,
  `Papers.arxiv_2505_07244.ex_universal_zhu_sq_counterexample`:
  basic non-augmented neural ODEs vs. neural DDEs with $\tau = T$.

## Source correspondence

- `\label{def:universalapproximation}`,
  `\label{th:DDEgerenalparameterized}`: Section 3.1.
- `\label{ex:minusxembedding_a}`, `\label{th:universal_zhu}`:
  Section 3.2.

## Formalization Notes

- `\label{th:DDEgerenalparameterized_b}` (`paper.tex:807`): writes
  $f_{\textup{DDE}}(y_t, \theta(t))$ along $y_t$ instead of $(y_\theta)_t$, omitting the Grönwall
  factor $e^{L T}$. Without a spatial Lipschitz bound on $F$, $\delta$-close vector fields on
  $[0, 1]$ can produce unbounded time-$1$ trajectory divergence on $\mathbb{R}^2$
  (`ex_dde_general_parameterized_b_nonlipschitz_divergence`); moreover for $k \ge 1$ every
  $\Phi \in \textup{NDDE}^k_\tau(\mathbb{R}^n, \mathbb{R}^q)$ has uniformly bounded derivative
  (`ndde_exists_uniform_fderiv_bound`), precluding universal approximation of unrestricted
  $C^j(\mathbb{R}^n, \mathbb{R}^q)$
  (`not_hasUniversalApproximationOn_nddeClass_ck_univ`). The repaired Grönwall transfer is proved
  in `thm_dde_general_parameterized_b`.
- `\label{th:universal_zhu}` (`paper.tex:851-853`): holds unconditionally for $k = 0$ on any open
  $\mathcal{X} \subset \mathbb{R}^n$ (`thm_universal_zhu_c0`), whereas for $k \ge 1$ Definition 2.5
  requires $F \in C^{0,k}_b(\Omega, \mathbb{R}^n)$, so $\Psi(x) = x^2$ on $\mathbb{R}$ cannot be
  embedded (`ex_universal_zhu_sq_counterexample`) while every
  $\Psi \in C^k_b(\mathcal{X}, \mathbb{R}^n)$ embeds cleanly (`thm_universal_zhu_cb`).
-/

public section

namespace Papers.arxiv_2505_07244

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff NNReal Topology

local notation "H[" τ ", " m "]" => C(Icc (-τ) 0, Fin m → ℝ)

/-! ### 1. Universal Approximation, Universal Embedding, and Smoothness Classes -/

section Definitions

/-- **Definition 3.1** (*Universal Approximation*). -/
@[expose] def HasUniversalApproximation {X Y : Type*} [PseudoMetricSpace Y]
    (C_net G : Set (X → Y)) : Prop :=
  ∀ ε > 0, ∀ Ψ ∈ G, ∃ Φ ∈ C_net, ∀ x : X, dist (Φ x) (Ψ x) < ε

/-- **Definition 3.2** (*Universal Embedding*). -/
@[expose] def HasUniversalEmbedding {X Y : Type*} (C_net G : Set (X → Y)) : Prop :=
  ∀ Ψ ∈ G, ∃ Φ ∈ C_net, ∀ x : X, Φ x = Ψ x

/-- Domain-restricted universal approximation on $\mathcal{X} \subset \mathbb{R}^n$ in the
$\ell^\infty$ norm. -/
@[expose] def HasUniversalApproximationOn {n q : ℕ} (X : Set (Fin n → ℝ))
    (C_net G : Set ((Fin n → ℝ) → (Fin q → ℝ))) : Prop :=
  ∀ ε > 0, ∀ Ψ ∈ G, ∃ Φ ∈ C_net, ∀ x ∈ X, ‖Φ x - Ψ x‖ < ε

/-- Domain-restricted universal embedding on $\mathcal{X} \subset \mathbb{R}^n$. -/
@[expose] def HasUniversalEmbeddingOn {n q : ℕ} (X : Set (Fin n → ℝ))
    (C_net G : Set ((Fin n → ℝ) → (Fin q → ℝ))) : Prop :=
  ∀ Ψ ∈ G, ∃ Φ ∈ C_net, EqOn Φ Ψ X

theorem HasUniversalEmbeddingOn.hasUniversalApproximationOn {n q : ℕ} {X : Set (Fin n → ℝ)}
    {C_net G : Set ((Fin n → ℝ) → (Fin q → ℝ))} (h : HasUniversalEmbeddingOn X C_net G) :
    HasUniversalApproximationOn X C_net G := by
  intro ε hε Ψ hΨ
  obtain ⟨Φ, hΦ, heq⟩ := h Ψ hΨ
  exact ⟨Φ, hΦ, fun x hx ↦ by rw [heq hx, sub_self, norm_zero]; exact hε⟩

/-- Space $C^j(\mathcal{X}, \mathbb{R}^q)$ of $j$-times continuously differentiable maps on
$\mathcal{X}$. -/
@[expose] def CkOnSpace (j : ℕ∞) (n q : ℕ) (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Ψ | ContDiffOn ℝ j Ψ X}

/-- Space $C^k_b(\mathcal{X}, \mathbb{R}^q)$ of $k$-times continuously differentiable maps on
$\mathcal{X}$ whose derivatives of orders $1 \le j \le k$ are uniformly bounded on $\mathcal{X}$
(`paper.tex:894`). -/
@[expose] def CkbOnSpace (k : ℕ∞) (n q : ℕ) (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Ψ | ContDiffOn ℝ k Ψ X ∧
    ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k → ∃ M ≥ 0, ∀ x ∈ X, ‖iteratedFDerivWithin ℝ j Ψ X x‖ ≤ M}

/-- Global $K_\Psi$-Lipschitz continuity on $\mathcal{X} \subset \mathbb{R}^n$ in the $\ell^\infty$
norm. -/
@[expose] def IsLipschitzOnWith {n q : ℕ} (KΨ : ℝ) (X : Set (Fin n → ℝ))
    (Ψ : (Fin n → ℝ) → (Fin q → ℝ)) : Prop :=
  0 ≤ KΨ ∧ ∀ x ∈ X, ∀ y ∈ X, ‖Ψ x - Ψ y‖ ≤ KΨ * ‖x - y‖

/-- Neural DDE at dimension $m$ with $\Omega_t = \mathbb{R}$, $K$-Lipschitz vector field on
$\mathbb{R} \times \Omega_0$, and prescribed weight norms $\|W\|_\infty = w$,
$\|\widetilde{W}\|_\infty = \tilde{w}$. -/
@[expose] def InNDDEWithLipWeights (k : ℕ∞) (n m q : ℕ) (τ T K w wtilde : ℝ)
    (X : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → (Fin q → ℝ)) : Prop :=
  ∃ D : NDDEData n m q τ T X, D.Ω_t = univ ∧ D.IsValid k ∧ D.IsLipschitzSndOn D.initSet K ∧
    matrixSupNorm D.W = w ∧ matrixSupNorm D.Wtilde = wtilde ∧ EqOn Φ D.eval X

end Definitions

/-! ### 2. Smooth Composition Helpers for Neural DDE Vector Fields -/

section SmoothHelpers

/-- Continuous linear map induced by matrix multiplication $x \mapsto A x$. -/
@[expose] noncomputable def matrixCLM {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) :
    (Fin s → ℝ) →L[ℝ] (Fin r → ℝ) :=
  (Matrix.toLin' A).toContinuousLinearMap

@[simp, grind =]
theorem matrixCLM_apply {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) (x : Fin s → ℝ) :
    matrixCLM A x = A.mulVec x := rfl

theorem norm_matrixCLM_le {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) :
    ‖matrixCLM A‖ ≤ matrixSupNorm A :=
  ContinuousLinearMap.opNorm_le_bound _ (matrixSupNorm_nonneg A) (norm_mulVec_le_matrixSupNorm A)

theorem hasFDerivAt_affineMap {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) (b : Fin r → ℝ)
    (x : Fin s → ℝ) :
    HasFDerivAt (affineMap W b) (matrixCLM W) x := by
  have hd : HasFDerivAt (fun z : Fin s → ℝ ↦ matrixCLM W z + b) (matrixCLM W) x := by
    simpa using (matrixCLM W).hasFDerivAt.add (hasFDerivAt_const b x)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [affineMap_apply])

theorem isContDiffBoundedSnd_smul_autonomous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ B : ℝ} {k : ℕ∞} {Ω_y : Set C(Icc (-τ) 0, E)} (hΩ_y : IsOpen Ω_y)
    {φ : ℝ → ℝ} (hφ_c : Continuous φ) (hB : 0 ≤ B) (hφ_bd : ∀ t : ℝ, |φ t| ≤ B)
    {G : C(Icc (-τ) 0, E) → E} (hG_cd : ContDiffOn ℝ k G Ω_y)
    (hG_bd : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
      ∃ M ≥ 0, ∀ u ∈ Ω_y, ‖iteratedFDeriv ℝ j G u‖ ≤ M) :
    ODE.IsContDiffBoundedSnd k (univ ×ˢ Ω_y) (fun p ↦ φ p.1 • G p.2) := by
  rw [ODE.isContDiffBoundedSnd_iff_of_isOpen (isOpen_univ.prod hΩ_y)]
  refine ⟨(hφ_c.comp continuous_fst).continuousOn.smul
      (hG_cd.continuousOn.comp continuous_snd.continuousOn fun p hp ↦ (mem_prod.mp hp).2),
    fun p hp ↦ (hG_cd.contDiffAt (hΩ_y.mem_nhds (mem_prod.mp hp).2)).const_smul (φ p.1),
    fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨M, hM, hbd⟩ := hG_bd j hj₁ hjk
  have hG_j : ContDiffOn ℝ j G Ω_y := hG_cd.of_le (by exact_mod_cast hjk)
  have hG_it_c : ContinuousOn (fun u ↦ iteratedFDeriv ℝ j G u) Ω_y := by
    have hc := hG_j.continuousOn_iteratedFDerivWithin (le_refl (j : ℕ∞ω)) hΩ_y.uniqueDiffOn
    exact hc.congr fun u hu ↦ (iteratedFDerivWithin_of_isOpen j hΩ_y hu).symm
  have hsmul_eq : ∀ p ∈ (univ ×ˢ Ω_y : Set (ℝ × C(Icc (-τ) 0, E))),
      iteratedFDeriv ℝ j (fun v ↦ φ p.1 • G v) p.2 = φ p.1 • iteratedFDeriv ℝ j G p.2 := by
    intro p hp
    have hat : ContDiffAt ℝ j G p.2 := hG_j.contDiffAt (hΩ_y.mem_nhds (mem_prod.mp hp).2)
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_const_smul_apply hat.contDiffWithinAt uniqueDiffOn_univ trivial
  refine ⟨((hφ_c.comp continuous_fst).continuousOn.smul
      (hG_it_c.comp continuous_snd.continuousOn fun p hp ↦ (mem_prod.mp hp).2)).congr
        fun p hp ↦ hsmul_eq p hp,
    B * M, mul_nonneg hB hM, fun p hp ↦ ?_⟩
  rw [hsmul_eq p hp, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hφ_bd p.1) (hbd p.2 (mem_prod.mp hp).2) (norm_nonneg _) hB

theorem contDiffOn_and_bound_clm_comp {n m q : ℕ} {τ : ℝ} {k : ℕ∞}
    {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    (L_in : H[τ, m] →L[ℝ] (Fin n → ℝ)) (L_out : (Fin q → ℝ) →L[ℝ] (Fin m → ℝ))
    (L_sub : H[τ, m] →L[ℝ] (Fin m → ℝ))
    {Ψ : (Fin n → ℝ) → (Fin q → ℝ)} (hΨ : Ψ ∈ CkbOnSpace k n q X) :
    let Ω_y : Set H[τ, m] := L_in ⁻¹' X
    ContDiffOn ℝ k (fun u ↦ L_out (Ψ (L_in u)) - L_sub u) Ω_y ∧
      ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) ≤ k →
        ∃ M ≥ 0, ∀ u ∈ Ω_y,
          ‖iteratedFDeriv ℝ j (fun u ↦ L_out (Ψ (L_in u)) - L_sub u) u‖ ≤ M := by
  intro Ω_y
  have hΩ_y : IsOpen Ω_y := hX.preimage L_in.continuous
  obtain ⟨hΨ_cd, hΨ_bd⟩ := hΨ
  let H₁ : H[τ, m] → (Fin m → ℝ) := L_out ∘ (Ψ ∘ L_in)
  have hΨL_cd : ContDiffOn ℝ k (Ψ ∘ L_in) Ω_y :=
    hΨ_cd.comp L_in.contDiff.contDiffOn fun _ hu ↦ hu
  have hH₁_cd : ContDiffOn ℝ k H₁ Ω_y := L_out.contDiff.comp_contDiffOn hΨL_cd
  refine ⟨hH₁_cd.sub L_sub.contDiff.contDiffOn, fun j hj₁ hjk ↦ ?_⟩
  obtain ⟨M₁, hM₁, hbd₁⟩ := hΨ_bd j hj₁ hjk
  obtain ⟨_, M₂, hM₂, hbd₂⟩ :=
    ((ODE.isContDiffBoundedSnd_univ_iff.mp (ODE.isContDiffBoundedSnd_clm L_sub)).2.2 j hj₁ le_top)
  let M_tot := ‖L_out‖ * (M₁ * ‖L_in‖ ^ j) + M₂
  refine ⟨M_tot, by dsimp [M_tot]; positivity, fun u hu ↦ ?_⟩
  have hH₁_at : ContDiffAt ℝ j H₁ u :=
    (hH₁_cd.contDiffAt (hΩ_y.mem_nhds hu)).of_le (by exact_mod_cast hjk)
  have hsub_at : ContDiffAt ℝ j L_sub u := L_sub.contDiff.contDiffAt
  have hdiff_eq : iteratedFDeriv ℝ j (fun v ↦ H₁ v - L_sub v) u =
      iteratedFDeriv ℝ j H₁ u - iteratedFDeriv ℝ j L_sub u := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_sub_apply hH₁_at.contDiffWithinAt hsub_at.contDiffWithinAt
      uniqueDiffOn_univ trivial
  have hH₁_norm : ‖iteratedFDeriv ℝ j H₁ u‖ ≤ ‖L_out‖ * (M₁ * ‖L_in‖ ^ j) := by
    rw [← iteratedFDerivWithin_of_isOpen j hΩ_y hu]
    have hleft := L_out.norm_iteratedFDerivWithin_comp_left
      (hΨL_cd.contDiffWithinAt hu) hΩ_y.uniqueDiffOn hu (by exact_mod_cast hjk)
    refine hleft.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L_out))
    have hright : iteratedFDerivWithin ℝ j (Ψ ∘ L_in) Ω_y u =
        (iteratedFDerivWithin ℝ j Ψ X (L_in u)).compContinuousLinearMap fun _ ↦ L_in :=
      L_in.iteratedFDerivWithin_comp_right hΨ_cd hX.uniqueDiffOn hΩ_y.uniqueDiffOn hu
        (by exact_mod_cast hjk)
    rw [hright]
    have hml := (iteratedFDerivWithin ℝ j Ψ X (L_in u)).norm_compContinuousLinearMap_le
      (fun _ : Fin j ↦ L_in)
    simp only [Finset.prod_const, Finset.card_fin] at hml
    exact hml.trans (mul_le_mul_of_nonneg_right (hbd₁ (L_in u) hu) (pow_nonneg (norm_nonneg _) j))
  change ‖iteratedFDeriv ℝ j (fun v ↦ H₁ v - L_sub v) u‖ ≤ M_tot
  rw [hdiff_eq]
  exact (norm_sub_le _ _).trans (add_le_add hH₁_norm (hbd₂ (0, u)))

end SmoothHelpers

/-! ### 3. Section 3.1: General vs. Parameterized Neural DDEs (`th:DDEgerenalparameterized`) -/

section GeneralVsParameterized

/-- **Theorem 3.4(a)**: if the general architecture
$\textup{NDDE}^k_\tau(\mathcal{X}, \mathbb{R}^q)$ lacks universal approximation (or universal
embedding) with respect to a target function class $\mathcal{G}$ (in particular
$C^j(\mathcal{X}, \mathbb{R}^q)$), then every parameterized architecture
$\textup{NDDE}^k_{\tau, \theta}(\mathcal{X}, \mathbb{R}^q)$ also lacks it. -/
theorem thm_dde_general_parameterized_a {n m q p : ℕ} (hm : 0 < m) (k : ℕ∞) (τ T : ℝ)
    (X : Set (Fin n → ℝ)) (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ))
    (G : Set ((Fin n → ℝ) → (Fin q → ℝ))) :
    (¬ HasUniversalApproximationOn X (NDDEClass k n q τ T X) G →
      ¬ HasUniversalApproximationOn X (NDDEParamClass k τ T X fDDE) G) ∧
    (¬ HasUniversalEmbeddingOn X (NDDEClass k n q τ T X) G →
      ¬ HasUniversalEmbeddingOn X (NDDEParamClass k τ T X fDDE) G) := by
  have hsub := nddeParamClass_subset_nddeClass (q := q) k hm τ T X fDDE
  refine ⟨fun hnot hua ↦ hnot fun ε hε Ψ hΨ ↦ ?_, fun hnot hue ↦ hnot fun Ψ hΨ ↦ ?_⟩
  · obtain ⟨Φ, hΦ, hεΦ⟩ := hua ε hε Ψ hΨ
    exact ⟨Φ, hsub hΦ, hεΦ⟩
  · obtain ⟨Φ, hΦ, heq⟩ := hue Ψ hΨ
    exact ⟨Φ, hsub hΦ, heq⟩

/-- **Uniform derivative bound for $C^k$ neural DDEs ($k \ge 1$)**: every valid neural DDE
`D : NDDEData n m q τ T X` with $k \ge 1$ on an open set $\mathcal{X} \subset \mathbb{R}^n$ has
uniformly bounded Fréchet derivative on $\mathcal{X}$. -/
theorem ndde_exists_uniform_fderiv_bound {n m q : ℕ} {τ T : ℝ} {k : ℕ∞} {X : Set (Fin n → ℝ)}
    (hX : IsOpen X) (hk : (1 : ℕ∞) ≤ k) (D : NDDEData n m q τ T X) (hD : D.IsValid k) :
    ∃ C ≥ 0, ∀ x ∈ X, ‖fderiv ℝ D.eval x‖ ≤ C := by
  rcases hD with ⟨hτ, hτT, hass, _, _, hF_imp⟩
  have hT : 0 ≤ T := hτ.trans hτT
  have hF := hF_imp hk
  rcases hass with ⟨hΩt, hΩy, hIcc_t, _, hsol_D⟩
  have hΩ : IsOpen (D.Ω_t ×ˢ D.Ω_y) := hΩt.prod hΩy
  obtain ⟨M, hM_nn, hM_bd⟩ := hF.exists_norm_fderiv_le
    (fun _ _ ↦ hΩ.preimage (continuous_const.prodMk continuous_id)) hk
  let C := matrixSupNorm D.Wtilde * (Real.exp (M * T) * matrixSupNorm D.W)
  refine ⟨C, mul_nonneg (matrixSupNorm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (matrixSupNorm_nonneg _)), fun x₀ hx₀ ↦ ?_⟩
  let y₀ := D.inputLayer x₀
  obtain ⟨hy_sol, hy_y⟩ := hsol_D y₀ ⟨x₀, hx₀, rfl⟩
  have hyΩ : ∀ t ∈ Icc 0 T, (t, ODE.historySlice τ (D.sol y₀) t) ∈ D.Ω_t ×ˢ D.Ω_y :=
    fun t ht ↦ ⟨hIcc_t ht, hy_y t ht⟩
  obtain ⟨U, sol', _, hU, hu₀U, hprop, _, _, hpt, _⟩ :=
    ODE.exists_isOpen_contDiffOn_isNonautRetardedSolOn hτ hT hΩ hk hF hy_sol hyΩ
  have hT_mem : T ∈ Icc (0 - τ) T := ⟨by linarith, le_rfl⟩
  have hT_icc : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hsol'_diff : DifferentiableAt ℝ (fun u ↦ sol' u T) (ODE.constHistory τ y₀) :=
    ((hpt T hT_mem).contDiffAt (hU.mem_nhds hu₀U)).differentiableAt
      (fun h ↦ not_le_of_gt zero_lt_one ((by exact_mod_cast h : k = 0) ▸ hk))
  have hsol'_bd : ‖fderiv ℝ (fun u ↦ sol' u T) (ODE.constHistory τ y₀)‖ ≤ Real.exp (M * T) := by
    simpa using ODE.norm_fderiv_isNonautRetardedSolOn_le hτ hT hΩ hk hF hU hu₀U
      (fun u hu ↦ ⟨(hprop u hu).2.1, (hprop u hu).2.2.1⟩) hM_nn
      (fun s hs ↦ hM_bd (s, ODE.historySlice τ (sol' (ODE.constHistory τ y₀)) s)
        ((hprop _ hu₀U).2.2.1 s hs)) hT_icc
  let initMap : (Fin n → ℝ) → H[τ, m] := fun x ↦
    ODE.constHistoryCLM (E := Fin m → ℝ) τ (D.inputLayer x)
  have hin_hd : HasFDerivAt initMap
      ((ODE.constHistoryCLM (E := Fin m → ℝ) τ).comp (matrixCLM D.W)) x₀ :=
    (ODE.constHistoryCLM (E := Fin m → ℝ) τ).hasFDerivAt.comp x₀
      (hasFDerivAt_affineMap D.W D.b x₀)
  have hin_norm : ‖(ODE.constHistoryCLM (E := Fin m → ℝ) τ).comp (matrixCLM D.W)‖ ≤
      matrixSupNorm D.W := by
    refine ContinuousLinearMap.opNorm_le_bound _ (matrixSupNorm_nonneg _) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ODE.constHistoryCLM_apply,
      ODE.norm_constHistory hτ, matrixCLM_apply]
    exact norm_mulVec_le_matrixSupNorm D.W v
  have hout_hd : HasFDerivAt D.outputLayer (matrixCLM D.Wtilde)
      (sol' (ODE.constHistory τ y₀) T) :=
    hasFDerivAt_affineMap D.Wtilde D.btilde (sol' (ODE.constHistory τ y₀) T)
  have hmid_hd : HasFDerivAt (fun x ↦ sol' (initMap x) T)
      ((fderiv ℝ (fun u ↦ sol' u T) (ODE.constHistory τ y₀)).comp
        ((ODE.constHistoryCLM (E := Fin m → ℝ) τ).comp (matrixCLM D.W))) x₀ :=
    HasFDerivAt.comp (g := fun u ↦ sol' u T) x₀ hsol'_diff.hasFDerivAt hin_hd
  have hcomp_hd : HasFDerivAt (fun x ↦ D.outputLayer (sol' (initMap x) T))
      ((matrixCLM D.Wtilde).comp ((fderiv ℝ (fun u ↦ sol' u T) (ODE.constHistory τ y₀)).comp
        ((ODE.constHistoryCLM (E := Fin m → ℝ) τ).comp (matrixCLM D.W)))) x₀ :=
    HasFDerivAt.comp (g := D.outputLayer) x₀ hout_hd hmid_hd
  have hev : (fun x ↦ D.outputLayer (sol' (initMap x) T)) =ᶠ[𝓝 x₀] D.eval := by
    have hnhds : X ∩ initMap ⁻¹' U ∈ 𝓝 x₀ :=
      Filter.inter_mem (hX.mem_nhds hx₀)
        (hin_hd.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [initMap, y₀] using hu₀U)))
    filter_upwards [hnhds] with x ⟨hxX, hxU⟩
    obtain ⟨hx_sol, hx_y⟩ := hsol_D (D.inputLayer x) ⟨x, hxX, rfl⟩
    have heq := (hprop (initMap x) hxU).2.2.2 (D.sol (D.inputLayer x)) hx_sol
      (fun t ht ↦ ⟨hIcc_t ht, hx_y t ht⟩) hT_mem
    simp [NDDEData.eval_apply, initMap, heq]
  rw [(hcomp_hd.congr_of_eventuallyEq hev.symm).fderiv]
  calc ‖(matrixCLM D.Wtilde).comp ((fderiv ℝ (fun u ↦ sol' u T) (ODE.constHistory τ y₀)).comp
          ((ODE.constHistoryCLM (E := Fin m → ℝ) τ).comp (matrixCLM D.W)))‖
      ≤ ‖matrixCLM D.Wtilde‖ * ‖(fderiv ℝ (fun u ↦ sol' u T) (ODE.constHistory τ y₀)).comp
          ((ODE.constHistoryCLM (E := Fin m → ℝ) τ).comp (matrixCLM D.W))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ matrixSupNorm D.Wtilde * (‖fderiv ℝ (fun u ↦ sol' u T) (ODE.constHistory τ y₀)‖ *
          ‖(ODE.constHistoryCLM (E := Fin m → ℝ) τ).comp (matrixCLM D.W)‖) :=
        mul_le_mul (norm_matrixCLM_le _) (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) (matrixSupNorm_nonneg _)
    _ ≤ C := mul_le_mul_of_nonneg_left
        (mul_le_mul hsol'_bd hin_norm (norm_nonneg _) (Real.exp_pos _).le)
        (matrixSupNorm_nonneg _)

/-- **Bounded-derivative obstruction to universal approximation on $\mathbb{R}^n$ for $k \ge 1$**:
for $n, q \ge 1$ and $k \ge 1$, $\textup{NDDE}^k_\tau(\mathbb{R}^n, \mathbb{R}^q)$ never has the
universal approximation property with respect to unrestricted $C^j(\mathbb{R}^n, \mathbb{R}^q)$
($j \ge 0$), because quadratic polynomials grow faster than every globally Lipschitz map. -/
theorem not_hasUniversalApproximationOn_nddeClass_ck_univ {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {τ T : ℝ} {k j : ℕ∞} (hk : (1 : ℕ∞) ≤ k) :
    ¬ HasUniversalApproximationOn univ (NDDEClass k n q τ T univ) (CkOnSpace j n q univ) := by
  intro hua
  let i₀ : Fin n := ⟨0, hn⟩
  let j₀ : Fin q := ⟨0, hq⟩
  let Ψ : (Fin n → ℝ) → (Fin q → ℝ) := fun x ↦ Pi.single j₀ ((x i₀) ^ 2)
  have hΨ : Ψ ∈ CkOnSpace j n q univ := by
    refine contDiffOn_pi.mpr fun r ↦ ?_
    by_cases hr : r = j₀
    · subst hr
      simpa [Ψ] using ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i₀).pow 2).contDiffOn
    · have h0 : (fun x : Fin n → ℝ ↦ Ψ x r) = fun _ ↦ 0 := by ext x; simp [Ψ, hr]
      rw [h0]; exact contDiffOn_const
  obtain ⟨Φ, ⟨m, _, D, hD, heq⟩, happrox⟩ := hua 1 zero_lt_one Ψ hΨ
  obtain ⟨C, _, hC_bd⟩ := ndde_exists_uniform_fderiv_bound isOpen_univ hk D hD
  have hD_smooth : ContDiffOn ℝ k D.eval univ :=
    (lem_ndde_regularity D hD.1 (hD.1.trans hD.2.1) isOpen_univ hk hD.2.2.1 (hD.2.2.2.2.2 hk)).2
  have hD_diff : ∀ x ∈ (univ : Set (Fin n → ℝ)), DifferentiableAt ℝ D.eval x := fun x _ ↦
    (hD_smooth.contDiffAt univ_mem).differentiableAt
      (fun h ↦ not_le_of_gt zero_lt_one ((by exact_mod_cast h : k = 0) ▸ hk))
  let R : ℝ := C + 3
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let xR : Fin n → ℝ := fun _ ↦ R
  have hxR_norm : ‖xR‖ = R := le_antisymm
    ((pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun _ ↦ by simp [xR, abs_of_pos hR_pos])
    (by simpa [xR, abs_of_pos hR_pos] using norm_le_pi_norm xR i₀)
  have hlip : ‖D.eval xR - D.eval 0‖ ≤ C * R := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le hD_diff hC_bd
      (x := 0) (y := xR) trivial trivial
    simpa [hxR_norm] using hmvt
  have h0_lt : ‖D.eval 0 - Ψ 0‖ < 1 := by rw [← heq trivial]; exact happrox 0 trivial
  have hR_lt : ‖D.eval xR - Ψ xR‖ < 1 := by rw [← heq trivial]; exact happrox xR trivial
  have hΨ_diff : R ^ 2 ≤ ‖Ψ xR - Ψ 0‖ := by
    have hle := norm_le_pi_norm (Ψ xR - Ψ 0) j₀
    simpa [Ψ, xR] using hle
  have htri : ‖Ψ xR - Ψ 0‖ ≤ ‖D.eval xR - Ψ xR‖ + ‖D.eval xR - D.eval 0‖ + ‖D.eval 0 - Ψ 0‖ := by
    calc ‖Ψ xR - Ψ 0‖
        = ‖-(D.eval xR - Ψ xR) + (D.eval xR - D.eval 0) + (D.eval 0 - Ψ 0)‖ := by abel_nf
      _ ≤ ‖-(D.eval xR - Ψ xR) + (D.eval xR - D.eval 0)‖ + ‖D.eval 0 - Ψ 0‖ := norm_add_le _ _
      _ ≤ ‖D.eval xR - Ψ xR‖ + ‖D.eval xR - D.eval 0‖ + ‖D.eval 0 - Ψ 0‖ := by
          rw [← norm_neg (D.eval xR - Ψ xR)]; exact add_le_add (norm_add_le _ _) le_rfl
  have hsq_lt : R ^ 2 < C * R + 2 := by linarith
  dsimp [R] at hsq_lt
  nlinarith

/-- **Counterexample to unconditioned non-Lipschitz defect integration (`paper.tex:807`)**:
on $\mathbb{R}^2$ with $T = 1$, $F(t, u) = (0, u_1(0)^2)$ and $F_\eta(t, u) = (\eta, u_1(0)^2)$
satisfy $\|F - F_\eta\|_\infty = |\eta|$ everywhere on $\mathbb{R} \times \mathcal{C}$, yet for
any $\eta \ne 0$ the exact time-$1$ solutions starting from $c_{(x, 0)}$ diverge unboundedly as
$|x| \to \infty$. -/
theorem ex_dde_general_parameterized_b_nonlipschitz_divergence {τ η M : ℝ} (hτ : 0 ≤ τ)
    (hη : η ≠ 0) (hM : 0 < M) :
    let z0 : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
    let F : ℝ × H[τ, 2] → (Fin 2 → ℝ) := fun p ↦ ![0, (p.2 z0 0) ^ 2]
    let Fη : ℝ × H[τ, 2] → (Fin 2 → ℝ) := fun p ↦ ![η, (p.2 z0 0) ^ 2]
    (∀ t : ℝ, ∀ u : H[τ, 2], ‖F (t, u) - Fη (t, u)‖ = |η|) ∧
      ∃ x : ℝ, ∃ y yη : ℝ → (Fin 2 → ℝ),
        ODE.IsNonautRetardedSolOn τ F 0 1 (ODE.constHistory τ ![x, 0]) y ∧
        ODE.IsNonautRetardedSolOn τ Fη 0 1 (ODE.constHistory τ ![x, 0]) yη ∧
        M < ‖yη 1 - y 1‖ := by
  intro z0 F Fη
  refine ⟨fun t u ↦ ?_, ?_⟩
  · apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg η)).mpr fun i ↦ ?_
      fin_cases i <;> simp [F, Fη]
    · simpa [F, Fη] using norm_le_pi_norm (F (t, u) - Fη (t, u)) 0
  · let x : ℝ := if 0 < η then (M + 1) / η else -(M + 1) / (-η)
    let y : ℝ → (Fin 2 → ℝ) := fun t ↦ ![x, x ^ 2 * max t 0]
    let yη : ℝ → (Fin 2 → ℝ) := fun t ↦
      ![x + η * max t 0, x ^ 2 * max t 0 + x * η * (max t 0) ^ 2 + η ^ 2 * (max t 0) ^ 3 / 3]
    have hy_eq : EqOn y (fun t ↦ ![x, x ^ 2 * t]) (Icc 0 1) :=
      fun t ht ↦ by simp [y, max_eq_left ht.1]
    have hyη_eq : EqOn yη (fun t ↦ ![x + η * t, x ^ 2 * t + x * η * t ^ 2 + η ^ 2 * t ^ 3 / 3])
        (Icc 0 1) := fun t ht ↦ by simp [yη, max_eq_left ht.1]
    have hy_cont : Continuous y := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
    have hyη_cont : Continuous yη := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
    have hy_sol : ODE.IsNonautRetardedSolOn τ F 0 1 (ODE.constHistory τ ![x, 0]) y := by
      refine ⟨hτ, zero_le_one, hy_cont.continuousOn,
        fun s ↦ by simp [y, max_eq_right s.2.2], fun t ht ↦ ?_⟩
      have hd : HasDerivAt (fun s : ℝ ↦ (![x, x ^ 2 * s] : Fin 2 → ℝ)) ![0, x ^ 2] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa using hasDerivAt_const t x
        · simpa using (hasDerivAt_id' t).const_mul (x ^ 2)
      have hsl : F (t, ODE.historySlice τ y t) = ![0, x ^ 2] := by
        simp [F, ODE.historySlice_apply_of_continuous hy_cont, z0, hy_eq ht]
      rw [hsl]
      exact hd.hasDerivWithinAt.congr hy_eq (hy_eq ht)
    have hyη_sol : ODE.IsNonautRetardedSolOn τ Fη 0 1 (ODE.constHistory τ ![x, 0]) yη := by
      refine ⟨hτ, zero_le_one, hyη_cont.continuousOn,
        fun s ↦ by simp [yη, max_eq_right s.2.2], fun t ht ↦ ?_⟩
      have hd : HasDerivAt
          (fun s : ℝ ↦ (![x + η * s, x ^ 2 * s + x * η * s ^ 2 + η ^ 2 * s ^ 3 / 3] : Fin 2 → ℝ))
          ![η, (x + η * t) ^ 2] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · exact (((hasDerivAt_const t x).add
            ((hasDerivAt_id' t).const_mul η)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
        · have h1 : HasDerivAt (fun s : ℝ ↦ x ^ 2 * s) (x ^ 2) t := by
            simpa using (hasDerivAt_id' t).const_mul (x ^ 2)
          have h2 : HasDerivAt (fun s : ℝ ↦ x * η * s ^ 2) (2 * x * η * t) t := by
            refine (((hasDerivAt_id' t).pow 2).const_mul (x * η)).congr_deriv ?_; ring
          have h3 : HasDerivAt (fun s : ℝ ↦ η ^ 2 * s ^ 3 / 3) (η ^ 2 * t ^ 2) t := by
            refine ((((hasDerivAt_id' t).pow 3).const_mul (η ^ 2)).div_const 3).congr_deriv ?_
            ring
          exact (((h1.add h2).add h3).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp; ring)
      have hsl : Fη (t, ODE.historySlice τ yη t) = ![η, (x + η * t) ^ 2] := by
        simp [Fη, ODE.historySlice_apply_of_continuous hyη_cont, z0, hyη_eq ht]
      rw [hsl]
      exact hd.hasDerivWithinAt.congr hyη_eq (hyη_eq ht)
    refine ⟨x, y, yη, hy_sol, hyη_sol, ?_⟩
    have hcoord : x * η + η ^ 2 / 3 ≤ ‖yη 1 - y 1‖ := by
      have hle := norm_le_pi_norm (yη 1 - y 1) 1
      have hval : (yη 1 - y 1) 1 = x * η + η ^ 2 / 3 := by
        change yη 1 1 - y 1 1 = _
        rw [hyη_eq ⟨zero_le_one, le_rfl⟩, hy_eq ⟨zero_le_one, le_rfl⟩]
        simp; ring
      rw [hval] at hle
      exact (le_abs_self _).trans hle
    have hxη : x * η = M + 1 := by
      dsimp [x]
      split_ifs with hpos
      · exact div_mul_cancel₀ _ hpos.ne'
      · have hneg : η < 0 := lt_of_le_of_ne (not_lt.mp hpos) hη
        field_simp [hneg.ne]
    have hsq_nn : 0 ≤ η ^ 2 / 3 := by positivity
    linarith

/-- **Theorem 3.4(b), Grönwall-repaired**: if a target
class $\mathcal{G}$ can be approximated by general neural DDEs whose vector fields $F$ are
continuous and $L$-Lipschitz on $[0, T] \times \Omega_y$, and $f_{\textup{DDE}}(\cdot, \theta(t))$
approximates each such $F$ uniformly on $[0, T] \times \Omega_y$ within any $\delta > 0$, then
$\textup{NDDE}^i_{\tau, \theta}(\mathcal{X}, \mathbb{R}^q)$ has the universal approximation
property with respect to $\mathcal{G}$. -/
theorem thm_dde_general_parameterized_b {n m q p : ℕ} (k i : ℕ∞) (τ T : ℝ)
    (X : Set (Fin n → ℝ)) (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ))
    (G : Set ((Fin n → ℝ) → (Fin q → ℝ)))
    (happrox_gen : ∀ ε₀ > 0, ∀ Ψ ∈ G, ∃ D : NDDEData n m q τ T X, ∃ L ≥ 0,
      D.IsValid k ∧ ContinuousOn D.F (D.Ω_t ×ˢ D.Ω_y) ∧
      (∀ t ∈ Icc 0 T, ∀ u ∈ D.Ω_y, ∀ v ∈ D.Ω_y, ‖D.F (t, u) - D.F (t, v)‖ ≤ L * ‖u - v‖) ∧
      (∀ x ∈ X, ‖D.eval x - Ψ x‖ < ε₀) ∧
      ∀ δ > 0, ∃ θ : ℝ → (Fin p → ℝ), ∃ Dθ : NDDEData n m q τ T X,
        Dθ.F = paramField fDDE θ ∧ Dθ.W = D.W ∧ Dθ.Wtilde = D.Wtilde ∧
        Dθ.b = D.b ∧ Dθ.btilde = D.btilde ∧ Dθ.Ω_y ⊆ D.Ω_y ∧ Dθ.IsValid i ∧
        ContinuousOn Dθ.F (Dθ.Ω_t ×ˢ Dθ.Ω_y) ∧
        ∀ t ∈ Icc 0 T, ∀ u ∈ D.Ω_y, ‖D.F (t, u) - fDDE (u, θ t)‖ < δ) :
    HasUniversalApproximationOn X (NDDEParamClass i τ T X fDDE) G := by
  intro ε hε Ψ hΨ
  obtain ⟨D, L, hL_nn, hD_val, hDF_c, hDF_lip, hD_err, hparam⟩ :=
    happrox_gen (ε / 2) (half_pos hε) Ψ hΨ
  have hT_nn : 0 ≤ T := hD_val.1.trans hD_val.2.1
  let denom : ℝ := matrixSupNorm D.Wtilde * T * Real.exp (L * T) + 1
  have hden_pos : 0 < denom := by
    dsimp [denom]; have := matrixSupNorm_nonneg D.Wtilde; positivity
  let δ : ℝ := (ε / 2) / denom
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hden_pos
  obtain ⟨θ, Dθ, hDθ_F, hW, hWtilde, hb, hbtilde, hΩ_sub, hDθ_val, hDθF_c, hδ_bd⟩ :=
    hparam δ hδ_pos
  refine ⟨Dθ.eval, ⟨θ, Dθ, hDθ_F, hDθ_val, fun _ _ ↦ rfl⟩, fun x hx ↦ ?_⟩
  have hin_eq : Dθ.inputLayer x = D.inputLayer x := by
    simp [NDDEData.inputLayer_apply, hW, hb]
  let y₀ := D.inputLayer x
  have hy₀_D : y₀ ∈ D.activatedSet := ⟨x, hx, rfl⟩
  have hy₀_Dθ : y₀ ∈ Dθ.activatedSet := ⟨x, hx, hin_eq⟩
  obtain ⟨hy_sol, hy_Ω⟩ := hD_val.2.2.1.2.2.2.2 y₀ hy₀_D
  obtain ⟨hyθ_sol, hyθ_Ω⟩ := hDθ_val.2.2.1.2.2.2.2 y₀ hy₀_Dθ
  have hFc_path : ContinuousOn (fun s ↦ D.F (s, ODE.historySlice τ (D.sol y₀) s)) (Icc 0 T) :=
    hDF_c.comp (continuousOn_id.prodMk (ODE.continuousOn_historySlice hy_sol.continuousOn))
      fun s hs ↦ ⟨hD_val.2.2.1.2.2.1 hs, hy_Ω s hs⟩
  have hGc_path : ContinuousOn (fun s ↦ Dθ.F (s, ODE.historySlice τ (Dθ.sol y₀) s)) (Icc 0 T) :=
    hDθF_c.comp (continuousOn_id.prodMk (ODE.continuousOn_historySlice hyθ_sol.continuousOn))
      fun s hs ↦ ⟨hDθ_val.2.2.1.2.2.1 hs, hyθ_Ω s hs⟩
  have hgron := ODE.norm_sub_le_of_perturbed_isNonautRetardedSolOn hy_sol hyθ_sol hFc_path hGc_path
    hL_nn hδ_pos.le
    (fun s hs ↦ hDF_lip s hs _ (hy_Ω s hs) _ (hΩ_sub (hyθ_Ω s hs)))
    (fun s hs ↦ by rw [hDθ_F]; exact (hδ_bd s hs _ (hΩ_sub (hyθ_Ω s hs))).le)
    ⟨hT_nn, le_rfl⟩
  simp only [sub_self, norm_zero, zero_add] at hgron
  rw [sub_zero] at hgron
  have hout_diff : ‖Dθ.eval x - D.eval x‖ < ε / 2 := by
    have heq_out : Dθ.eval x - D.eval x = D.Wtilde.mulVec (Dθ.sol y₀ T - D.sol y₀ T) := by
      simp [NDDEData.eval_apply, NDDEData.outputLayer_apply, hin_eq, hWtilde, hbtilde, y₀,
        Matrix.mulVec_sub]
    rw [heq_out]
    calc ‖D.Wtilde.mulVec (Dθ.sol y₀ T - D.sol y₀ T)‖
        ≤ matrixSupNorm D.Wtilde * ‖Dθ.sol y₀ T - D.sol y₀ T‖ :=
          norm_mulVec_le_matrixSupNorm _ _
      _ ≤ matrixSupNorm D.Wtilde * (δ * T * Real.exp (L * T)) :=
          mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hgron) (matrixSupNorm_nonneg _)
      _ = δ * (matrixSupNorm D.Wtilde * T * Real.exp (L * T)) := by ring
      _ < δ * denom := mul_lt_mul_of_pos_left (by dsimp [denom]; linarith) hδ_pos
      _ = ε / 2 := div_mul_cancel₀ _ hden_pos.ne'
  calc ‖Dθ.eval x - Ψ x‖
      = ‖(Dθ.eval x - D.eval x) + (D.eval x - Ψ x)‖ := by abel_nf
    _ ≤ ‖Dθ.eval x - D.eval x‖ + ‖D.eval x - Ψ x‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hout_diff (hD_err x hx)
    _ = ε := add_halves ε

/-- Maps realized by general neural DDEs in hidden dimension $m$ with regularity $k$, continuous
vector field on $\Omega_t \times \Omega_y$, and spatial Lipschitz bound on
$[0, T] \times \Omega_y$. -/
@[expose] def NDDEDimLipCont (k : ℕ∞) (n m q : ℕ) (τ T : ℝ) (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) → (Fin q → ℝ)) :=
  {Φ | ∃ D : NDDEData n m q τ T X, D.IsValid k ∧ ContinuousOn D.F (D.Ω_t ×ˢ D.Ω_y) ∧
    (∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ u ∈ D.Ω_y, ∀ v ∈ D.Ω_y, ‖D.F (t, u) - D.F (t, v)‖ ≤ L * ‖u - v‖) ∧
    EqOn Φ D.eval X}

/-- Decoupled universal-approximation formulation of `\label{th:DDEgerenalparameterized_b}`: for
any family `S` of valid general neural DDEs in hidden dimension $m$ whose vector fields are
continuous on $\Omega_t \times \Omega_y$ and spatially Lipschitz on $[0, T] \times \Omega_y$ (in
particular, the full family realizing `NDDEDimLipCont k n m q τ T X`), if the maps realized by `S`
have the universal approximation property with respect to `G` on `X`, and every vector field in `S`
can be uniformly approximated on $[0, T] \times \Omega_y$ by $f_{\textup{DDE}}(\cdot, \theta(t))$
with admissible $\theta \in \Theta^i(\mathbb{R}, \mathbb{R}^p)$ (`ThetaSpace`), then
$\textup{NDDE}^i_{\tau, \theta}(\mathcal{X}, \mathbb{R}^q)$ has the universal approximation
property with respect to `G` on `X`. -/
theorem thm_dde_general_parameterized_b_of_hasUniversalApproximationOn {n m q p : ℕ} (k i : ℕ∞)
    (τ T : ℝ) (X : Set (Fin n → ℝ)) (fDDE : H[τ, m] × (Fin p → ℝ) → (Fin m → ℝ))
    (G : Set ((Fin n → ℝ) → (Fin q → ℝ))) (S : Set (NDDEData n m q τ T X))
    (hS : ∀ D ∈ S, D.IsValid k ∧ ContinuousOn D.F (D.Ω_t ×ˢ D.Ω_y) ∧
      ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ u ∈ D.Ω_y, ∀ v ∈ D.Ω_y, ‖D.F (t, u) - D.F (t, v)‖ ≤ L * ‖u - v‖)
    (hua_gen : HasUniversalApproximationOn X {Φ | ∃ D ∈ S, EqOn Φ D.eval X} G)
    (hvf_approx : ∀ D ∈ S, ∀ δ > 0,
      ∃ θ ∈ ThetaSpace i τ T X fDDE D.W D.Wtilde D.b D.btilde, ∃ Dθ : NDDEData n m q τ T X,
        Dθ.F = paramField fDDE θ ∧ Dθ.W = D.W ∧ Dθ.Wtilde = D.Wtilde ∧ Dθ.b = D.b ∧
        Dθ.btilde = D.btilde ∧ Dθ.Ω_y ⊆ D.Ω_y ∧ Dθ.IsValid i ∧
        ContinuousOn Dθ.F (Dθ.Ω_t ×ˢ Dθ.Ω_y) ∧
        ∀ t ∈ Icc 0 T, ∀ u ∈ D.Ω_y, ‖D.F (t, u) - fDDE (u, θ t)‖ < δ) :
    HasUniversalApproximationOn X (NDDEParamClass i τ T X fDDE) G := by
  refine thm_dde_general_parameterized_b k i τ T X fDDE G fun ε₀ hε₀ Ψ hΨ ↦ ?_
  obtain ⟨Φ, ⟨D, hDS, hΦD⟩, hΦerr⟩ := hua_gen ε₀ hε₀ Ψ hΨ
  obtain ⟨hD_val, hDF_c, L, hL_nn, hDF_lip⟩ := hS D hDS
  refine ⟨D, L, hL_nn, hD_val, hDF_c, hDF_lip, fun x hx ↦ by rw [← hΦD hx]; exact hΦerr x hx,
    fun δ hδ ↦ ?_⟩
  obtain ⟨θ, _, Dθ, hF, hW, hWt, hb, hbt, hΩ, hval, hFc, hbd⟩ := hvf_approx D hDS δ hδ
  exact ⟨θ, Dθ, hF, hW, hWt, hb, hbt, hΩ, hval, hFc, hbd⟩

/-- Joint-hypothesis non-vacuity witness for
`thm_dde_general_parameterized_b_of_hasUniversalApproximationOn` (and hence
`thm_dde_general_parameterized_b`): exhibits the concrete delayed parameterized vector field
$f_{\textup{DDE}}(u, \theta) = u(-1) + \theta$ on $\mathbb{R}^2$, a nonempty family `S` of valid
$C^\infty$ spatially Lipschitz neural DDEs, and a nontrivial target family `G` containing
$x \mapsto 2 x + (1, 1)$ satisfying all hypotheses and conclusion simultaneously. -/
theorem exists_thm_dde_general_parameterized_b_witness :
    ∃ (fDDE : H[(1 : ℝ), 2] × (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (G : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)))
      (S : Set (NDDEData 2 2 2 1 1 univ)),
      S.Nonempty ∧
      (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x + fun _ ↦ 1) ∈ G ∧
      (∀ D ∈ S, D.IsValid ⊤ ∧ ContinuousOn D.F (D.Ω_t ×ˢ D.Ω_y) ∧
        ∃ L ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ D.Ω_y, ∀ v ∈ D.Ω_y,
          ‖D.F (t, u) - D.F (t, v)‖ ≤ L * ‖u - v‖) ∧
      HasUniversalApproximationOn univ {Φ | ∃ D ∈ S, EqOn Φ D.eval univ} G ∧
      (∀ D ∈ S, ∀ δ > 0,
        ∃ θ ∈ ThetaSpace ⊤ 1 1 univ fDDE D.W D.Wtilde D.b D.btilde,
        ∃ Dθ : NDDEData 2 2 2 1 1 univ,
          Dθ.F = paramField fDDE θ ∧ Dθ.W = D.W ∧ Dθ.Wtilde = D.Wtilde ∧ Dθ.b = D.b ∧
          Dθ.btilde = D.btilde ∧ Dθ.Ω_y ⊆ D.Ω_y ∧ Dθ.IsValid ⊤ ∧
          ContinuousOn Dθ.F (Dθ.Ω_t ×ˢ Dθ.Ω_y) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ D.Ω_y, ‖D.F (t, u) - fDDE (u, θ t)‖ < δ) ∧
      HasUniversalApproximationOn univ (NDDEParamClass ⊤ 1 1 univ fDDE) G := by
  let pt1 : Icc (-1 : ℝ) 0 := ⟨-1, le_rfl, by norm_num⟩
  let ev : H[(1 : ℝ), 2] →L[ℝ] (Fin 2 → ℝ) := ContinuousMap.evalCLM (R := ℝ) pt1
  let fDDE : H[(1 : ℝ), 2] × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ ev p.1 + p.2
  let D : (Fin 2 → ℝ) → NDDEData 2 2 2 1 1 univ := fun c ↦
    { Ω_t := univ
      Ω_y := univ
      F := fun p ↦ ev p.2 + c
      W := 1
      Wtilde := 1
      b := 0
      btilde := 0
      sol := fun y₀ t ↦ y₀ + max t 0 • (y₀ + c) }
  let G : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {Ψ | ∃ c : Fin 2 → ℝ, Ψ = fun x ↦ (2 : ℝ) • x + c}
  let S : Set (NDDEData 2 2 2 1 1 univ) := range D
  have heval : ∀ c x, (D c).eval x = (2 : ℝ) • x + c := fun c x ↦ by
    simp only [NDDEData.eval_apply, NDDEData.inputLayer_apply, NDDEData.outputLayer_apply,
      affineMap_apply, D, Matrix.one_mulVec, add_zero, max_eq_left zero_le_one, one_smul]
    rw [two_smul, add_assoc]
  have hD_valid : ∀ c, (D c).IsValid ⊤ := by
    intro c
    have hsol_cont : ∀ y₀ : Fin 2 → ℝ, Continuous ((D c).sol y₀) := fun y₀ ↦ by
      dsimp [D]; fun_prop
    have hass : (D c).AssVectorField := by
      refine ⟨isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun y₀ _ ↦ ?_⟩
      refine ⟨⟨zero_le_one, zero_le_one, (hsol_cont y₀).continuousOn,
        fun s ↦ by simp [D, max_eq_right s.2.2], fun t ht ↦ ?_⟩, fun _ _ ↦ trivial⟩
      have heq_on : EqOn ((D c).sol y₀) (fun s ↦ y₀ + s • (y₀ + c)) (Icc 0 1) := fun s hs ↦ by
        simp [D, max_eq_left hs.1]
      have hd : HasDerivAt (fun s : ℝ ↦ y₀ + s • (y₀ + c)) (y₀ + c) t :=
        (((hasDerivAt_const t y₀).add ((hasDerivAt_id' t).smul_const (y₀ +
          c))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hsl_val : (D c).F (t, ODE.historySlice 1 ((D c).sol y₀) t) = y₀ + c := by
        have ht_le : t + -1 ≤ 0 := by linarith [ht.2]
        change ODE.historySlice 1 ((D c).sol y₀) t pt1 + c = y₀ + c
        rw [ODE.historySlice_apply_of_continuous (hsol_cont y₀)]
        simp [D, pt1, max_eq_right ht_le]
      rw [hsl_val]
      exact hd.hasDerivWithinAt.congr heq_on (heq_on ht)
    have huniq : (D c).HasUniqueSol := by
      intro y₀ _ z hz _
      have hFz : ∀ s ∈ Icc (0 : ℝ) 1, (D c).F (s, ODE.historySlice 1 z s) = y₀ + c := by
        intro s hs
        let θs : Icc (-1 : ℝ) 0 := ⟨s - 1, by linarith [hs.1], by linarith [hs.2]⟩
        have hsl : ODE.historySlice 1 z s pt1 = z (s - 1) := by
          simpa [pt1, sub_eq_add_neg] using ODE.historySlice_apply_of_continuousOn
            (hz.continuousOn.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)) pt1
        have hz_val : z (s - 1) = y₀ := by simpa [θs] using hz.init_apply θs
        change ODE.historySlice 1 z s pt1 + c = y₀ + c
        rw [hsl, hz_val]
      have hFc : ContinuousOn (fun s ↦ (D c).F (s, ODE.historySlice 1 z s)) (Icc 0 1) :=
        continuousOn_const.congr fun s hs ↦ hFz s hs
      have hint := ((ODE.isNonautRetardedSolOn_iff_integral zero_le_one zero_le_one
        hz.continuousOn hFc).mp hz).2
      intro r hr
      by_cases hr0 : r ≤ 0
      · let θr : Icc (-1 : ℝ) 0 := ⟨r, hr.1, hr0⟩
        have h1 : z r = y₀ := by simpa [θr] using hz.init_apply θr
        simp [D, max_eq_right hr0, h1]
      · push Not at hr0
        rw [hint r ⟨hr0.le, hr.2⟩]
        have hcongr : ∫ s in (0 : ℝ)..r, (D c).F (s, ODE.historySlice 1 z s) =
            ∫ _ in (0 : ℝ)..r, (y₀ + c) :=
          intervalIntegral.integral_congr fun s hs ↦
            hFz s ⟨(uIcc_of_le hr0.le ▸ hs).1, (uIcc_of_le hr0.le ▸ hs).2.trans hr.2⟩
        rw [hcongr, intervalIntegral.integral_const]
        simp [D, max_eq_left hr0.le]
    have hcont_eval : ContinuousOn (D c).eval univ := by
      have hfun : (D c).eval = fun x ↦ (2 : ℝ) • x + c := funext (heval c)
      rw [hfun]
      fun_prop
    have hF_cd : ODE.IsContDiffBoundedSnd ⊤ ((D c).Ω_t ×ˢ (D c).Ω_y) (D c).F := by
      have hfderiv : fderiv ℝ (fun v ↦ ev v + c) = fun _ ↦ ev := funext fun u ↦ by
        have hd : HasFDerivAt (fun v ↦ ev v + c) ev u := by
          simpa using ev.hasFDerivAt.add (hasFDerivAt_const c u)
        exact hd.fderiv
      have hsm := isContDiffBoundedSnd_smul_autonomous (τ := 1) (k := ⊤) isOpen_univ
        (φ := fun _ ↦ (1 : ℝ)) continuous_const zero_le_one (fun _ ↦ by norm_num)
        (G := fun u ↦ ev u + c) (ev.contDiff.add contDiff_const).contDiffOn
        (fun j hj₁ _ ↦ by
          refine ⟨‖ev‖, norm_nonneg _, fun u _ ↦ ?_⟩
          rcases Nat.exists_eq_add_of_le hj₁ with ⟨r, rfl⟩
          cases r with
          | zero =>
            simp only [Nat.add_zero, norm_iteratedFDeriv_one, hfderiv, le_rfl]
          | succ r =>
            rw [show 1 + (r + 1) = (r + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right,
              Function.comp_apply, hfderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]
            simp)
      simpa only [D, one_smul] using hsm
    exact ⟨zero_le_one, le_rfl, hass, huniq, hcont_eval, fun _ ↦ hF_cd⟩
  have hS_prop : ∀ D' ∈ S, D'.IsValid ⊤ ∧ ContinuousOn D'.F (D'.Ω_t ×ˢ D'.Ω_y) ∧
      ∃ L ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ D'.Ω_y, ∀ v ∈ D'.Ω_y,
        ‖D'.F (t, u) - D'.F (t, v)‖ ≤ L * ‖u - v‖ := by
    rintro _ ⟨c, rfl⟩
    refine ⟨hD_valid c, ((ev.continuous.comp continuous_snd).add continuous_const).continuousOn,
      ‖ev‖, norm_nonneg _, fun _ _ u _ v _ ↦ ?_⟩
    rw [show (D c).F (_, u) - (D c).F (_, v) = ev (u - v) by simp [D, map_sub]]
    exact ev.le_opNorm (u - v)
  have hua_gen : HasUniversalApproximationOn univ {Φ | ∃ D' ∈ S, EqOn Φ D'.eval univ} G := by
    refine HasUniversalEmbeddingOn.hasUniversalApproximationOn fun Ψ hΨ ↦ ?_
    rcases hΨ with ⟨c, rfl⟩
    exact ⟨fun x ↦ (2 : ℝ) • x + c, ⟨D c, ⟨c, rfl⟩, fun x _ ↦ (heval c x).symm⟩, fun _ _ ↦ rfl⟩
  have hvf_approx : ∀ D' ∈ S, ∀ δ > 0,
      ∃ θ ∈ ThetaSpace ⊤ 1 1 univ fDDE D'.W D'.Wtilde D'.b D'.btilde,
      ∃ Dθ : NDDEData 2 2 2 1 1 univ,
        Dθ.F = paramField fDDE θ ∧ Dθ.W = D'.W ∧ Dθ.Wtilde = D'.Wtilde ∧ Dθ.b = D'.b ∧
        Dθ.btilde = D'.btilde ∧ Dθ.Ω_y ⊆ D'.Ω_y ∧ Dθ.IsValid ⊤ ∧
        ContinuousOn Dθ.F (Dθ.Ω_t ×ˢ Dθ.Ω_y) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ D'.Ω_y, ‖D'.F (t, u) - fDDE (u, θ t)‖ < δ := by
    rintro _ ⟨c, rfl⟩ δ hδ
    let θ : ℝ → (Fin 2 → ℝ) := fun _ ↦ c
    have hF_eq : (D c).F = paramField fDDE θ := rfl
    have hθ_mem : θ ∈ ThetaSpace ⊤ 1 1 univ fDDE (D c).W (D c).Wtilde (D c).b (D c).btilde :=
      ⟨D c, hF_eq, rfl, rfl, rfl, rfl, hD_valid c⟩
    exact ⟨θ, hθ_mem, D c, hF_eq, rfl, rfl, rfl, rfl, Subset.rfl, hD_valid c,
      ((ev.continuous.comp continuous_snd).add continuous_const).continuousOn,
      fun t _ u _ ↦ by simpa [D, fDDE, θ] using hδ⟩
  have hua_param : HasUniversalApproximationOn univ (NDDEParamClass ⊤ 1 1 univ fDDE) G :=
    thm_dde_general_parameterized_b_of_hasUniversalApproximationOn ⊤ ⊤ 1 1 univ fDDE G S
      hS_prop hua_gen hvf_approx
  exact ⟨fDDE, G, S, ⟨D (fun _ ↦ 1), fun _ ↦ 1, rfl⟩, ⟨fun _ ↦ 1, rfl⟩,
    hS_prop, hua_gen, hvf_approx, hua_param⟩

end GeneralVsParameterized

/-! ### 4. Section 3.2: Basic Non-Augmented Neural DDEs (`ex:minusxembedding_*`,
`th:universal_zhu`) -/

section BasicNonAugmented

/-- Predicate identifying a basic non-augmented neural DDE architecture with $\lambda =
\tilde{\lambda} = \mathrm{id}_{\mathbb{R}^n}$ (`paper.tex:826`). -/
@[expose] def IsBasicNDDEData {n : ℕ} {τ T : ℝ} {X : Set (Fin n → ℝ)}
    (D : NDDEData n n n τ T X) : Prop :=
  D.W = 1 ∧ D.Wtilde = 1 ∧ D.b = 0 ∧ D.btilde = 0

/-- **Example 3.5**: the reflection $\Psi(x) = -x$ cannot be
embedded in any basic neural ODE ($\tau = 0, \lambda = \tilde{\lambda} = \mathrm{id}_\mathbb{R}$)
for any regularity $k \ge 0$, because continuous trajectories on $[0, T]$ must cross. -/
theorem ex_minus_x_not_embedded_ode {T : ℝ} (k : ℕ∞) (D : NDDEData 1 1 1 0 T univ)
    (hbasic : IsBasicNDDEData D) (hD : D.IsValid k) :
    ¬ EqOn D.eval (fun x ↦ -x) univ := by
  intro hemb
  rcases hbasic with ⟨hW, hWtilde, hb, hbtilde⟩
  rcases hD with ⟨_, hT, hass, huniq, _, _⟩
  rcases hass with ⟨_, _, _, _, hsol_D⟩
  have hin_id : ∀ x : Fin 1 → ℝ, D.inputLayer x = x := fun x ↦ by
    simp [NDDEData.inputLayer_apply, hW, hb]
  have hout_id : ∀ y : Fin 1 → ℝ, D.outputLayer y = y := fun y ↦ by
    simp [NDDEData.outputLayer_apply, hWtilde, hbtilde]
  let x₀ : Fin 1 → ℝ := 0
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨hsol₀, hΩ₀⟩ := hsol_D x₀ ⟨x₀, trivial, hin_id x₀⟩
  obtain ⟨hsol₁, hΩ₁⟩ := hsol_D x₁ ⟨x₁, trivial, hin_id x₁⟩
  have hy₀_0 : D.sol x₀ 0 = x₀ := by
    simpa using hsol₀.init_apply ⟨0, by simp, le_rfl⟩
  have hy₁_0 : D.sol x₁ 0 = x₁ := by
    simpa using hsol₁.init_apply ⟨0, by simp, le_rfl⟩
  have hy₀_T : D.sol x₀ T = 0 := by
    have h := hemb (x := x₀) trivial
    simpa [NDDEData.eval_apply, hin_id, hout_id, x₀] using h
  have hy₁_T : D.sol x₁ T = -x₁ := by
    have h := hemb (x := x₁) trivial
    simpa [NDDEData.eval_apply, hin_id, hout_id] using h
  have hg_cont : ContinuousOn (fun t : ℝ ↦ D.sol x₁ t 0 - D.sol x₀ t 0) (Icc 0 T) :=
    ((continuous_apply 0).comp_continuousOn (hsol₁.continuousOn.mono
      (Icc_subset_Icc (by simp) le_rfl))).sub
      ((continuous_apply 0).comp_continuousOn (hsol₀.continuousOn.mono
        (Icc_subset_Icc (by simp) le_rfl)))
  have hg0 : D.sol x₁ 0 0 - D.sol x₀ 0 0 = 1 := by simp [hy₁_0, hy₀_0, x₁, x₀]
  have hgT : D.sol x₁ T 0 - D.sol x₀ T 0 = -1 := by simp [hy₁_T, hy₀_T, x₁]
  obtain ⟨tc, htc, hgtc⟩ : ∃ tc ∈ Icc 0 T, D.sol x₁ tc 0 - D.sol x₀ tc 0 = 0 := by
    have hmem : (0 : ℝ) ∈ Icc (D.sol x₁ T 0 - D.sol x₀ T 0) (D.sol x₁ 0 0 - D.sol x₀ 0 0) := by
      rw [hgT, hg0]; exact ⟨by norm_num, by norm_num⟩
    exact intermediate_value_Icc' hT hg_cont hmem
  have hcross : D.sol x₁ tc = D.sol x₀ tc := by
    have h0 := sub_eq_zero.mp hgtc
    ext i; fin_cases i; exact h0
  let z : ℝ → (Fin 1 → ℝ) := fun t ↦ if t ≤ tc then D.sol x₀ t else D.sol x₁ t
  have hz_c : ContinuousOn z (Icc (0 - 0) T) := by
    rw [sub_zero, continuousOn_iff_continuous_domRestrict]
    have hc0 : Continuous (fun s : Icc 0 T ↦ D.sol x₀ s.1) :=
      (hsol₀.continuousOn.mono (Icc_subset_Icc (by simp) le_rfl)).comp_continuous
        continuous_subtype_val fun s ↦ s.2
    have hc1 : Continuous (fun s : Icc 0 T ↦ D.sol x₁ s.1) :=
      (hsol₁.continuousOn.mono (Icc_subset_Icc (by simp) le_rfl)).comp_continuous
        continuous_subtype_val fun s ↦ s.2
    exact continuous_if_le continuous_subtype_val continuous_const hc0.continuousOn
      hc1.continuousOn fun s hs ↦ by rw [hs, hcross]
  have hsl_zero : ∀ w : ℝ → (Fin 1 → ℝ), ∀ s ∈ Icc (0 : ℝ) T,
      ContinuousOn w (Icc 0 T) → ODE.historySlice 0 w s = ODE.constHistory 0 (w s) := by
    intro w s hs hwc; ext θ
    have hθ : θ.1 = 0 := le_antisymm θ.2.2 (by simpa using θ.2.1)
    rw [ODE.historySlice_apply_of_continuousOn
      (hwc.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)), hθ, add_zero]
    rfl
  have hz_slice : ∀ s ∈ Icc 0 T, ODE.historySlice 0 z s =
      if s ≤ tc then ODE.historySlice 0 (D.sol x₀) s else ODE.historySlice 0 (D.sol x₁) s := by
    intro s hs
    have hzc0 : ContinuousOn z (Icc 0 T) := by simpa using hz_c
    rw [hsl_zero z s hs hzc0,
      hsl_zero (D.sol x₀) s hs (hsol₀.continuousOn.mono (Icc_subset_Icc (by simp) le_rfl)),
      hsl_zero (D.sol x₁) s hs (hsol₁.continuousOn.mono (Icc_subset_Icc (by simp) le_rfl))]
    dsimp [z]; split_ifs <;> rfl
  have hz_Ω : ∀ s ∈ Icc 0 T, ODE.historySlice 0 z s ∈ D.Ω_y := by
    intro s hs; rw [hz_slice s hs]; split_ifs
    · exact hΩ₀ s hs
    · exact hΩ₁ s hs
  have hz_le : ∀ r ≤ tc, z r = D.sol x₀ r := fun r hr ↦ by simp [z, hr]
  have hz_gt : ∀ r > tc, z r = D.sol x₁ r := fun r hr ↦ by simp [z, not_le.mpr hr]
  have hz_sol : ODE.IsNonautRetardedSolOn 0 D.F 0 T (ODE.constHistory 0 x₀) z := by
    refine ⟨le_rfl, hT, hz_c, fun s ↦ ?_, fun t ht ↦ ?_⟩
    · have hs0 : s.1 = 0 := le_antisymm s.2.2 (by simpa using s.2.1)
      simp [z, hs0, htc.1, hy₀_0, x₀]
    · rcases lt_trichotomy t tc with httc | rfl | httc
      · have hev : z =ᶠ[𝓝[Icc 0 T] t] D.sol x₀ :=
          eventually_nhdsWithin_of_eventually_nhds
            (Filter.mem_of_superset (Iio_mem_nhds httc) fun r hr ↦ hz_le r hr.le)
        have hsl_t : ODE.historySlice 0 z t = ODE.historySlice 0 (D.sol x₀) t := by
          rw [hz_slice t ht]; simp [httc.le]
        rw [hsl_t]
        exact (hsol₀.hasDerivWithinAt ht).congr_of_eventuallyEq hev (hz_le t httc.le)
      · have hsl_t : ODE.historySlice 0 z t = ODE.historySlice 0 (D.sol x₀) t := by
          rw [hz_slice t ht]; simp
        have hleft : HasDerivWithinAt z (D.F (t, ODE.historySlice 0 z t)) (Icc 0 t) t := by
          rw [hsl_t]
          exact ((hsol₀.hasDerivWithinAt ht).mono (Icc_subset_Icc_right ht.2)).congr
            (fun r hr ↦ hz_le r hr.2) (hz_le t le_rfl)
        have hright : HasDerivWithinAt z (D.F (t, ODE.historySlice 0 z t)) (Icc t T) t := by
          have hsl_eq : ODE.historySlice 0 (D.sol x₁) t = ODE.historySlice 0 (D.sol x₀) t := by
            rw [hsl_zero (D.sol x₁) t ht
                (hsol₁.continuousOn.mono (Icc_subset_Icc (by simp) le_rfl)),
              hsl_zero (D.sol x₀) t ht
                (hsol₀.continuousOn.mono (Icc_subset_Icc (by simp) le_rfl)), hcross]
          rw [hsl_t, ← hsl_eq]
          exact ((hsol₁.hasDerivWithinAt ht).mono (Icc_subset_Icc_left ht.1)).congr
            (fun r hr ↦ by
              rcases eq_or_lt_of_le hr.1 with rfl | hgt
              · simp [z, hcross]
              · exact hz_gt r hgt)
            (by simp [z, hcross])
        have hunion : Icc 0 t ∪ Icc t T = Icc 0 T := Icc_union_Icc_eq_Icc ht.1 ht.2
        exact hunion ▸ hleft.union hright
      · have hev : z =ᶠ[𝓝[Icc 0 T] t] D.sol x₁ :=
          eventually_nhdsWithin_of_eventually_nhds
            (Filter.mem_of_superset (Ioi_mem_nhds httc) fun r hr ↦ hz_gt r hr)
        have hsl_t : ODE.historySlice 0 z t = ODE.historySlice 0 (D.sol x₁) t := by
          rw [hz_slice t ht]; simp [not_le.mpr httc]
        rw [hsl_t]
        exact (hsol₁.hasDerivWithinAt ht).congr_of_eventuallyEq hev (hz_gt t httc)
  have hz_eq := huniq x₀ ⟨x₀, trivial, hin_id x₀⟩ z hz_sol hz_Ω ⟨by linarith, le_rfl⟩
  rcases eq_or_lt_of_le htc.2 with htcT | htcT
  · subst htcT
    have h01 := congrFun hcross 0
    simp [hy₁_T, hy₀_T, x₁] at h01
  · rw [hz_gt T htcT, hy₁_T, hy₀_T] at hz_eq
    have h01 := congrFun hz_eq 0
    simp [x₁] at h01

private noncomputable def zhuData {n : ℕ} {T : ℝ} (hT : 0 < T) (X : Set (Fin n → ℝ))
    (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) : NDDEData n n n T T X :=
  let ptT : Icc (-T) 0 := ⟨-T, le_rfl, by linarith⟩
  let evT : H[T, n] →L[ℝ] (Fin n → ℝ) := ContinuousMap.evalCLM (R := ℝ) ptT
  { Ω_t := univ
    Ω_y := evT ⁻¹' X
    F := fun p ↦ (1 / T) • (Ψ (evT p.2) - evT p.2)
    W := 1
    Wtilde := 1
    b := 0
    btilde := 0
    sol := fun x t ↦ x + (max t 0 / T) • (Ψ x - x) }

private lemma zhu_core_embed {n : ℕ} {T : ℝ} (hT : 0 < T) {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    (Ψ : (Fin n → ℝ) → (Fin n → ℝ)) (hΨ_c : ContinuousOn Ψ X) :
    let D := zhuData hT X Ψ
    IsBasicNDDEData D ∧ D.Ω_t = univ ∧ D.AssVectorField ∧ D.HasUniqueSol ∧
      EqOn Ψ D.eval X ∧ ContinuousOn D.eval X := by
  intro D
  let ptT : Icc (-T) 0 := ⟨-T, le_rfl, by linarith⟩
  let evT : H[T, n] →L[ℝ] (Fin n → ℝ) := ContinuousMap.evalCLM (R := ℝ) ptT
  have hΩ_y : IsOpen D.Ω_y := hX.preimage evT.continuous
  have hin_id : ∀ x : Fin n → ℝ, D.inputLayer x = x := fun x ↦ by
    simp [NDDEData.inputLayer_apply, D, zhuData]
  have hout_id : ∀ y : Fin n → ℝ, D.outputLayer y = y := fun y ↦ by
    simp [NDDEData.outputLayer_apply, D, zhuData]
  have hsol_cont : ∀ x : Fin n → ℝ, Continuous (D.sol x) := fun x ↦ by
    dsimp [D, zhuData]; fun_prop
  have hass : D.AssVectorField := by
    refine ⟨isOpen_univ, hΩ_y, subset_univ _, ?_, fun y₀ hy₀ ↦ ?_⟩
    · rintro _ ⟨y₀, ⟨x, hx, rfl⟩, rfl⟩
      rw [hin_id x]
      simpa [D, zhuData] using hx
    · rcases hy₀ with ⟨x, hx, rfl⟩
      rw [hin_id x]
      have hsol_on : ODE.IsNonautRetardedSolOn T D.F 0 T (ODE.constHistory T x) (D.sol x) := by
        refine ⟨hT.le, hT.le, (hsol_cont x).continuousOn,
          fun s ↦ by simp [D, zhuData, max_eq_right s.2.2], fun t ht ↦ ?_⟩
        have heq_on : EqOn (D.sol x) (fun s ↦ x + (s / T) • (Ψ x - x)) (Icc 0 T) := fun s hs ↦ by
          simp [D, zhuData, max_eq_left hs.1]
        have hd : HasDerivAt (fun s : ℝ ↦ x + (s / T) • (Ψ x - x))
            ((1 / T) • (Ψ x - x)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := by
            simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const T⁻¹
          exact (((hasDerivAt_const t x).add (hlin.smul_const (Ψ x - x))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_add _)
        have hsl_val : D.F (t, ODE.historySlice T (D.sol x) t) = (1 / T) • (Ψ x - x) := by
          have ht_le : t + -T ≤ 0 := by linarith [ht.2]
          change (1 / T) • (Ψ (ODE.historySlice T (D.sol x) t ptT) -
            ODE.historySlice T (D.sol x) t ptT) = _
          rw [ODE.historySlice_apply_of_continuous (hsol_cont x)]
          simp [D, zhuData, ptT, max_eq_right ht_le]
        rw [hsl_val]
        exact hd.hasDerivWithinAt.congr heq_on (heq_on ht)
      refine ⟨hsol_on, fun t ht ↦ ?_⟩
      have ht_le : t + -T ≤ 0 := by linarith [ht.2]
      change ODE.historySlice T (D.sol x) t ptT ∈ X
      rw [ODE.historySlice_apply_of_continuous (hsol_cont x)]
      simpa [D, zhuData, ptT, max_eq_right ht_le] using hx
  have huniq : D.HasUniqueSol := by
    rintro y₀ ⟨x, hx, rfl⟩ z hz _
    rw [hin_id x] at hz ⊢
    have hFz : ∀ s ∈ Icc 0 T, D.F (s, ODE.historySlice T z s) = (1 / T) • (Ψ x - x) := by
      intro s hs
      let θs : Icc (-T) 0 := ⟨s - T, by linarith [hs.1], by linarith [hs.2]⟩
      have hz_init := hz.init_apply θs
      have hsl : ODE.historySlice T z s ptT = z (s - T) := by
        simpa [ptT, sub_eq_add_neg] using ODE.historySlice_apply_of_continuousOn
          (hz.continuousOn.mono (Icc_subset_Icc (by linarith [hs.1]) hs.2)) ptT
      have hz_val : z (s - T) = x := by simpa [θs] using hz_init
      change (1 / T) • (Ψ (ODE.historySlice T z s ptT) - ODE.historySlice T z s ptT) = _
      rw [hsl, hz_val]
    have hFc : ContinuousOn (fun s ↦ D.F (s, ODE.historySlice T z s)) (Icc 0 T) :=
      continuousOn_const.congr fun s hs ↦ hFz s hs
    have hint := ((ODE.isNonautRetardedSolOn_iff_integral hT.le hT.le hz.continuousOn hFc).mp hz).2
    intro r hr
    by_cases hr0 : r ≤ 0
    · let θr : Icc (-T) 0 := ⟨r, hr.1, hr0⟩
      have h1 : z r = x := by simpa [θr] using hz.init_apply θr
      simp [D, zhuData, max_eq_right hr0, h1]
    · push Not at hr0
      have hr_icc : r ∈ Icc 0 T := ⟨hr0.le, hr.2⟩
      rw [hint r hr_icc]
      have hcongr : ∫ s in (0 : ℝ)..r, D.F (s, ODE.historySlice T z s) =
          ∫ _ in (0 : ℝ)..r, (1 / T) • (Ψ x - x) :=
        intervalIntegral.integral_congr fun s hs ↦
          hFz s ⟨(uIcc_of_le hr0.le ▸ hs).1, (uIcc_of_le hr0.le ▸ hs).2.trans hr.2⟩
      rw [hcongr, intervalIntegral.integral_const]
      simp [D, zhuData, max_eq_left hr0.le, sub_zero, smul_smul, div_eq_mul_inv]
  have heval_eq : EqOn Ψ D.eval X := fun x _ ↦ by
    rw [NDDEData.eval_apply, hin_id, hout_id]
    simp [D, zhuData, max_eq_left hT.le, div_self hT.ne']
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, hass, huniq, heval_eq, hΨ_c.congr heval_eq.symm⟩

/-- **Theorem 3.7 for $k = 0$**: every continuous map
$\Psi \in C^0(\mathcal{X}, \mathbb{R}^n)$ on an open set $\mathcal{X} \subset \mathbb{R}^n$ ($n \ge
1, T > 0$) embeds into a basic non-augmented neural DDE in
$\textup{NDDE}^0_{T,\textup{N}}(\mathcal{X}, \mathbb{R}^n)$ with
$\lambda = \tilde{\lambda} = \mathrm{id}_{\mathbb{R}^n}$. -/
theorem thm_universal_zhu_c0 {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {X : Set (Fin n → ℝ)} (hX : IsOpen X) {Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hΨ : Ψ ∈ CkOnSpace 0 n n X) :
    ∃ D : NDDEData n n n T T X, IsBasicNDDEData D ∧ D.IsValid 0 ∧ EqOn D.eval Ψ X ∧
      Ψ ∈ NDDENonAug 0 n n T T X := by
  obtain ⟨hbasic, _, hass, huniq, heq, hcont⟩ :=
    zhu_core_embed hT hX Ψ (contDiffOn_zero.mp hΨ)
  have hval : (zhuData hT X Ψ).IsValid 0 :=
    ⟨hT.le, le_rfl, hass, huniq, hcont, fun hk ↦ by simp at hk⟩
  exact ⟨zhuData hT X Ψ, hbasic, hval, heq.symm,
    ⟨n, hn, le_max_left n n, zhuData hT X Ψ, hval, heq⟩⟩

/-- **Theorem 3.7 for $k \ge 1$ on $C^k_b$**: every
$\Psi \in C^k_b(\mathcal{X}, \mathbb{R}^n)$ ($k \ge 1$) on an open set $\mathcal{X} \subset
\mathbb{R}^n$ ($n \ge 1, T > 0$) embeds into a basic non-augmented neural DDE in
$\textup{NDDE}^k_{T,\textup{N}}(\mathcal{X}, \mathbb{R}^n)$ with
$\lambda = \tilde{\lambda} = \mathrm{id}_{\mathbb{R}^n}$. -/
theorem thm_universal_zhu_cb {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) {k : ℕ∞}
    (_hk : (1 : ℕ∞) ≤ k) {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    {Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hΨ : Ψ ∈ CkbOnSpace k n n X) :
    ∃ D : NDDEData n n n T T X, IsBasicNDDEData D ∧ D.IsValid k ∧ EqOn D.eval Ψ X ∧
      Ψ ∈ NDDENonAug k n n T T X := by
  let ptT : Icc (-T) 0 := ⟨-T, le_rfl, by linarith⟩
  let evT : H[T, n] →L[ℝ] (Fin n → ℝ) := ContinuousMap.evalCLM (R := ℝ) ptT
  obtain ⟨hbasic, _, hass, huniq, heq, hcont⟩ := zhu_core_embed hT hX Ψ hΨ.1.continuousOn
  obtain ⟨hG_cd, hG_bd⟩ := contDiffOn_and_bound_clm_comp hX evT
    (ContinuousLinearMap.id ℝ (Fin n → ℝ)) evT hΨ
  have hF_cd : ODE.IsContDiffBoundedSnd k ((zhuData hT X Ψ).Ω_t ×ˢ (zhuData hT X Ψ).Ω_y)
      (zhuData hT X Ψ).F := by
    have hsm := isContDiffBoundedSnd_smul_autonomous (hX.preimage evT.continuous)
      (φ := fun _ ↦ 1 / T) continuous_const (by positivity : 0 ≤ 1 / T)
      (fun _ ↦ le_of_eq (abs_of_pos (by positivity))) hG_cd hG_bd
    dsimp only [zhuData]; exact hsm
  have hval : (zhuData hT X Ψ).IsValid k :=
    ⟨hT.le, le_rfl, hass, huniq, hcont, fun _ ↦ hF_cd⟩
  exact ⟨zhuData hT X Ψ, hbasic, hval, heq.symm,
    ⟨n, hn, le_max_left n n, zhuData hT X Ψ, hval, heq⟩⟩

/-- **Example 3.6**: the reflection $\Psi(x) = -x$ embeds into a
basic $C^\infty$ neural DDE in $\textup{NDDE}^\infty_{1,\textup{N}}(\mathbb{R}, \mathbb{R})$ via
$y'(t) = -2 y(t - 1)$. -/
theorem ex_minus_x_embedded_dde :
    ∃ D : NDDEData 1 1 1 1 1 univ, IsBasicNDDEData D ∧ D.IsValid ⊤ ∧
      EqOn D.eval (fun x ↦ -x) univ ∧ (fun x : Fin 1 → ℝ ↦ -x) ∈ NDDENonAug ⊤ 1 1 1 1 univ := by
  have hΨ : (fun x : Fin 1 → ℝ ↦ -x) ∈ CkbOnSpace ⊤ 1 1 univ := by
    refine ⟨contDiff_neg.contDiffOn, fun j hj₁ _ ↦ ?_⟩
    let negCLM : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := -ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    refine ⟨‖negCLM‖, norm_nonneg _, fun x _ ↦ ?_⟩
    rw [iteratedFDerivWithin_univ]
    have hfun : (fun z : Fin 1 → ℝ ↦ -z) = ⇑negCLM := rfl
    rw [hfun]
    rcases Nat.exists_eq_add_of_le hj₁ with ⟨r, rfl⟩
    cases r with
    | zero =>
      simp only [Nat.add_zero, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv, le_rfl]
    | succ r =>
      have hconst : fderiv ℝ (⇑negCLM) = fun _ ↦ negCLM := funext fun _ ↦ negCLM.fderiv
      rw [show 1 + (r + 1) = (r + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right,
        Function.comp_apply, hconst, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]
      simp
  exact thm_universal_zhu_cb Nat.one_pos zero_lt_one (by simp) isOpen_univ hΨ

/-- **Counterexample for $k \ge 1$ in Theorem 3.7**: the smooth map
$\Psi(x) = x^2$ on $\mathbb{R}$ does not belong to $\textup{NDDE}^k_T(\mathbb{R}, \mathbb{R})$ for
any $k \ge 1$ (in particular not to $\textup{NDDE}^k_{T,\textup{N}}(\mathbb{R}, \mathbb{R})$),
because $F \in C^{0,k}_b(\Omega, \mathbb{R})$ forces uniformly bounded derivative of $\Phi$. -/
theorem ex_universal_zhu_sq_counterexample {T : ℝ} {k : ℕ∞} (hk : (1 : ℕ∞) ≤ k) :
    (fun x : Fin 1 → ℝ ↦ fun _ ↦ (x 0) ^ 2) ∈ CkOnSpace ⊤ 1 1 univ ∧
      (fun x : Fin 1 → ℝ ↦ fun _ ↦ (x 0) ^ 2) ∉ NDDEClass k 1 1 T T univ := by
  let Ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ (x 0) ^ 2
  have hΨ_smooth : Ψ ∈ CkOnSpace ⊤ 1 1 univ :=
    contDiffOn_pi.mpr fun _ ↦ ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2).contDiffOn
  refine ⟨hΨ_smooth, ?_⟩
  rintro ⟨m, _, D, hD, heq⟩
  obtain ⟨C, _, hC_bd⟩ := ndde_exists_uniform_fderiv_bound isOpen_univ hk D hD
  have hD_smooth : ContDiffOn ℝ k D.eval univ :=
    (lem_ndde_regularity D hD.1 (hD.1.trans hD.2.1) isOpen_univ hk hD.2.2.1 (hD.2.2.2.2.2 hk)).2
  have hD_diff : ∀ x ∈ (univ : Set (Fin 1 → ℝ)), DifferentiableAt ℝ D.eval x := fun x _ ↦
    (hD_smooth.contDiffAt univ_mem).differentiableAt
      (fun h ↦ not_le_of_gt zero_lt_one ((by exact_mod_cast h : k = 0) ▸ hk))
  let R : ℝ := C + 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let xR : Fin 1 → ℝ := fun _ ↦ R
  have hxR_norm : ‖xR‖ = R := le_antisymm
    ((pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun _ ↦ by simp [xR, abs_of_pos hR_pos])
    (by simp [xR, abs_of_pos hR_pos])
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le hD_diff hC_bd (x := 0) (y := xR)
    trivial trivial
  rw [← heq trivial, ← heq trivial, sub_zero, hxR_norm] at hmvt
  have hsq : R ^ 2 ≤ ‖Ψ xR - Ψ 0‖ := by
    simpa [Ψ, xR] using norm_le_pi_norm (Ψ xR - Ψ 0) 0
  have hlt : R ^ 2 ≤ C * R := hsq.trans hmvt
  dsimp [R] at hlt
  nlinarith

end BasicNonAugmented

end Papers.arxiv_2505_07244
