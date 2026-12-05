module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.EntropyPairs
public import Papers.arxiv_2502_17205.ConvexEntropyDefs
public import Papers.arxiv_2502_17205.ConvexEntropyRQuad
public import Papers.arxiv_2502_17205.ConvexEntropySymm
public import Papers.arxiv_2502_17205.ConvexEntropyPair
public import Papers.arxiv_2502_17205.ConvexEntropyPosDef
public import Papers.arxiv_2502_17205.ConvexEntropyConvexity
public import Papers.arxiv_2502_17205.ConvexEntropySymmetrizer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Convex Entropy Pair and Friedrichs Symmetrizability

Section 4.2 (Theorem 4.4, Remark 4.5) and Section 4.3 Local Well-Posedness
(`arXiv:2502.17205v2`, `main.tex:1110–1148`): re-exports `ConvexEntropyDefs`,
`ConvexEntropyRQuad`, `ConvexEntropySymm`, `ConvexEntropyPair`, `ConvexEntropyPosDef`,
`ConvexEntropyConvexity`, and `ConvexEntropySymmetrizer`, and proves compact coercivity, the
Friedrichs energy identity, and `friedrichs_symmetrizable`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

private abbrev proj4 (i : Fin 4) : State →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

/-! ### Section 4.3: compact coercivity and energy identity (`main.tex:1146–1147`) -/

/-- Uniform coercivity of $A_0(\mathbf{U})$ on any nonempty compact $K \subseteq \mathcal{U}$. -/
theorem exists_symmetrizer_coercive_on_compact {K : Set State} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKU : K ⊆ {U : State | InStateSpace U}) :
    ∃ c > 0, ∀ U ∈ K, ∀ v : State, c * ‖v‖ ^ 2 ≤ dotProduct v (symmetrizerA0 U *ᵥ v) := by
  let S : Set State := Metric.sphere (0 : State) 1
  let φ : State × State → ℝ := fun p ↦ dotProduct p.2 (symmetrizerA0 p.1 *ᵥ p.2)
  have hsum4 : ∀ f : Fin 4 → State × State → ℝ, (∀ i, ContinuousOn (f i) (K ×ˢ S)) →
      ContinuousOn (fun p ↦ ∑ i : Fin 4, f i p) (K ×ˢ S) := fun f hf ↦ by
    simp only [Fin.sum_univ_four]
    exact (((hf 0).fun_add (hf 1)).fun_add (hf 2)).fun_add (hf 3)
  have hφ : ContinuousOn φ (K ×ˢ S) := by
    simpa only [φ, dotProduct, Matrix.mulVec, Finset.mul_sum] using
      hsum4 (fun i p ↦ ∑ j : Fin 4, p.2 i * (symmetrizerA0 p.1 i j * p.2 j)) fun i ↦
        hsum4 (fun j p ↦ p.2 i * (symmetrizerA0 p.1 i j * p.2 j)) fun j ↦
          ((continuous_apply i).comp continuous_snd).continuousOn.mul
            (((contDiffOn_symmetrizerA0 i j).continuousOn.comp continuous_fst.continuousOn
              fun p (hp : p ∈ K ×ˢ S) ↦ hKU hp.1).mul ((continuous_apply j).comp
              continuous_snd).continuousOn)
  obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod (isCompact_sphere (0 : State) 1)).exists_isMinOn
    (hKne.prod ⟨Pi.single 0 1, by simp [Pi.norm_single]⟩) hφ
  have hp₀_ne : p₀.2 ≠ 0 := fun h0 ↦ by have hm : p₀.2 ∈ S := hp₀.2; simp [S, h0] at hm
  refine ⟨φ p₀, (Matrix.posDef_iff_dotProduct_mulVec.mp
    (symmetrizerA0_posDef (hKU hp₀.1))).2 hp₀_ne, fun U hU v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hle : φ p₀ ≤ φ (U, ‖v‖⁻¹ • v) := hmin ⟨hU, by simp [norm_smul, inv_mul_cancel₀ hnv]⟩
    simp only [φ, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hle
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
    nlinarith [show ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * dotProduct v (symmetrizerA0 U *ᵥ v))) =
      dotProduct v (symmetrizerA0 U *ᵥ v) by field_simp [hnv]]

/-- Friedrichs energy identity for any differentiable perturbation $\mathbf{V}(x, t)$ solving the
symmetrized system $A_0 \mathbf{V}_t + A_1 \mathbf{V}_x = 0$ with symmetric coefficients. -/
theorem friedrichs_energy_identity {A0 A1 : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {V : ℝ → ℝ → State} {x t : ℝ} {A0t A1x : Matrix (Fin 4) (Fin 4) ℝ} {Vt Vx : State}
    (hA0s : (A0 x t).IsSymm) (hA1s : (A1 x t).IsSymm)
    (hA0t : ∀ i j, HasDerivAt (fun s ↦ A0 x s i j) (A0t i j) t)
    (hA1x : ∀ i j, HasDerivAt (fun y ↦ A1 y t i j) (A1x i j) x)
    (hVt : HasDerivAt (fun s ↦ V x s) Vt t) (hVx : HasDerivAt (fun y ↦ V y t) Vx x)
    (hpde : A0 x t *ᵥ Vt + A1 x t *ᵥ Vx = 0) :
    deriv (fun s ↦ (1 / 2 : ℝ) * dotProduct (V x s) (A0 x s *ᵥ V x s)) t +
        deriv (fun y ↦ (1 / 2 : ℝ) * dotProduct (V y t) (A1 y t *ᵥ V y t)) x =
      (1 / 2 : ℝ) * dotProduct (V x t) ((A0t + A1x) *ᵥ V x t) := by
  have hquad : ∀ {B : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {W : ℝ → State} {r : ℝ}
      {Bt : Matrix (Fin 4) (Fin 4) ℝ} {Wt : State}, (B r).IsSymm →
      (∀ i j, HasDerivAt (fun z ↦ B z i j) (Bt i j) r) → HasDerivAt W Wt r →
      deriv (fun z ↦ (1 / 2 : ℝ) * dotProduct (W z) (B z *ᵥ W z)) r =
        dotProduct (W r) (B r *ᵥ Wt) + (1 / 2 : ℝ) * dotProduct (W r) (Bt *ᵥ W r) := by
    intro B W r Bt Wt hBs hBt hWt
    have hWc := fun i ↦ (proj4 i).hasFDerivAt.comp_hasDerivAt r hWt
    have hsum : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * dotProduct (W z) (B z *ᵥ W z)) _ r :=
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hWc i).mul
        (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hBt i j).mul (hWc j))).const_mul
        (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
          simp only [dotProduct, Matrix.mulVec, Function.comp_apply, ContinuousLinearMap.proj_apply,
            Pi.mul_apply])
    have hsym : ∑ i : Fin 4, Wt i * ∑ j, B r i j * W r j =
        ∑ i : Fin 4, W r i * ∑ j, B r i j * Wt j := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hBs.apply i j]; ring
    rw [hsum.deriv]
    simp only [ContinuousLinearMap.proj_apply, Function.comp_apply, Pi.mul_apply,
      Finset.sum_add_distrib, mul_add]; rw [hsym]
    simp only [dotProduct, Matrix.mulVec]; ring
  rw [hquad hA0s hA0t hVt, hquad (B := fun y ↦ A1 y t) hA1s hA1x hVx, Matrix.add_mulVec,
    dotProduct_add]
  linarith [show dotProduct (V x t) (A0 x t *ᵥ Vt) + dotProduct (V x t) (A1 x t *ᵥ Vx) = 0 by
    rw [← dotProduct_add, hpde, dotProduct_zero]]

/-- **Section 4.3 (Friedrichs symmetrizability)**: on $\mathcal{U}$, `symmetrizerA0` and
`symmetrizerA1` satisfy all hypotheses for Kato–Majda $H^s(\mathbb{R})$ ($s > 3/2$) local
well-posedness. -/
theorem friedrichs_symmetrizable :
    (∀ U : State, symmetrizerA1 U = symmetrizerA0 U * fluxJacobian U) ∧
    (∀ U : State, InStateSpace U → (symmetrizerA0 U).IsSymm ∧ (symmetrizerA0 U).PosDef) ∧
    (∀ U : State, InStateSpace U → (symmetrizerA1 U).IsSymm) ∧
    (∀ i j : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA0 U i j) {U : State | InStateSpace U} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun U : State ↦ symmetrizerA1 U i j) {U : State | InStateSpace U}) ∧
    (∀ K : Set State, IsCompact K → K.Nonempty → K ⊆ {U : State | InStateSpace U} →
      ∃ c > 0, ∀ U ∈ K, ∀ v : State, c * ‖v‖ ^ 2 ≤ dotProduct v (symmetrizerA0 U *ᵥ v)) :=
  ⟨fun _ ↦ rfl, fun _ hU ↦ ⟨symmetrizerA0_isSymm _, symmetrizerA0_posDef hU⟩,
   fun _ hU ↦ symmetrizerA1_isSymm hU,
   fun i j ↦ ⟨contDiffOn_symmetrizerA0 i j, contDiffOn_symmetrizerA1 i j⟩,
   fun _ hK hKne hKU ↦ exists_symmetrizer_coercive_on_compact hK hKne hKU⟩

end Papers.arxiv_2502_17205
