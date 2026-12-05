module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.Stability

import Mathlib.Topology.Order.IntermediateValue

/-!
# Transcritical Bifurcation Analysis

Formalization of Subsections 6.1 and 6.2 (`sec:3iscdbifur`) of D Bhanu Prakash and D K K Vamsi,
*Dynamics and Control of Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III
Functional Response and Intra-specific Competition among Predators* (`arXiv:2504.18035v1`):

- **Subsection 6.1 (Transcritical bifurcation around `E₁ = (γ, 0)`)**:
  critical threshold `transcriticalXiOne`, left and right null eigenvectors `transcriticalVecW`
  and `transcriticalVecV`, exact Sotomayor transversality/nondegeneracy derivatives
  (`sotomayor_eqOne_W_dot_Hxi`, `sotomayor_eqOne_W_dot_DHxi_V`, `sotomayor_eqOne_W_dot_D2H_VV`),
  direct exchange of stability and emergence of an interior equilibrium across `ξ^*`
  (`transcritical_eqOne_stability_exchange`), and the benchmark witness at
  `γ = 1, α = 1, ε = 0.5, δ = 8, m = 6` (`ξ^* = 2`).
- **Subsection 6.2 (Critical transcritical collision `E₂(ξ^*) = E₀`)**:
  critical threshold `criticalXiTwo`, evaluation at `E₂(ξ^*) = E₀ = (0, 0)` showing
  `Wᵀ H_ξ = 0`, `Wᵀ DH_ξ V ≠ 0`, `Wᵀ D²H(V, V) ≠ 0` (transcritical crossing along the invariant
  `y`-axis rather than a saddle-node bifurcation; see `Errata.lean`), and exact evaluation at
  the benchmark `γ = 1, α = 1, ε = 0.5, δ = 8, m = 6` (`ξ^* = 3`).

## Main declarations

- `Papers.arxiv_2504_18035.transcriticalXiOne`,
  `Papers.arxiv_2504_18035.transcriticalVecV`, `Papers.arxiv_2504_18035.transcriticalVecW`,
  `Papers.arxiv_2504_18035.sotomayor_eqOne_W_dot_Hxi`,
  `Papers.arxiv_2504_18035.sotomayor_eqOne_W_dot_DHxi_V`,
  `Papers.arxiv_2504_18035.sotomayor_eqOne_W_dot_D2H_VV`,
  `Papers.arxiv_2504_18035.transcritical_eqOne_stability_exchange`,
  `Papers.arxiv_2504_18035.transcritical_eqOne_benchmark_witness`: Subsection 6.1.
- `Papers.arxiv_2504_18035.criticalXiTwo`,
  `Papers.arxiv_2504_18035.sotomayor_eqTwo_collision_derivatives`,
  `Papers.arxiv_2504_18035.criticalXiTwo_benchmark_witness`: Subsection 6.2.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 6 (`sec:3iscdbifur`): Subsection 6.1 (`transcriticalXiOne`, `transcriticalVecV`,
  `transcriticalVecW`, `sotomayor_eqOne_*`, `transcritical_eqOne_*`) and Subsection 6.2
  (`criticalXiTwo`, `sotomayor_eqTwo_collision_derivatives`, `criticalXiTwo_benchmark_witness`).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2504_18035

/-! ### 1. Transcritical Bifurcation around `E₁ = (γ, 0)` (Subsection 6.1) -/

section TranscriticalEqOne

/-- Critical additional food quantity `ξ^* = (m(1 + γ^2) - δγ^2) / (δ - mα)` at which
`J(E₁)` acquires a zero eigenvalue (`φ₂(α, ξ^*) = 0`). -/
noncomputable def transcriticalXiOne (γ δ m α : ℝ) : ℝ :=
  (m * (1 + γ ^ 2) - δ * γ ^ 2) / (δ - m * α)

theorem transcriticalXiOne_def (γ δ m α : ℝ) :
    transcriticalXiOne γ δ m α = (m * (1 + γ ^ 2) - δ * γ ^ 2) / (δ - m * α) := rfl

/-- At `ξ = transcriticalXiOne γ δ m α` (with `δ - m * α ≠ 0`),
`δ * ξ - m * (1 + α * ξ) = -(δ - m) * γ ^ 2`. -/
theorem transcriticalXiOne_threshold_eq {γ δ m α : ℝ} (hne : δ - m * α ≠ 0) :
    let ξ := transcriticalXiOne γ δ m α
    δ * ξ - m * (1 + α * ξ) = -(δ - m) * γ ^ 2 := by
  dsimp only
  rw [transcriticalXiOne_def]
  field_simp [hne]
  ring

/-- Right null eigenvector `V = (1, -(1 + α * ξ + γ^2) / γ^2)` of `J(E₁; ξ^*)`. -/
noncomputable def transcriticalVecV (γ α ξ : ℝ) : Fin 2 → ℝ :=
  ![1, -(1 + α * ξ + γ ^ 2) / γ ^ 2]

theorem transcriticalVecV_def (γ α ξ : ℝ) :
    transcriticalVecV γ α ξ = ![1, -(1 + α * ξ + γ ^ 2) / γ ^ 2] := rfl

/-- Left null eigenvector `W = (0, 1)` of `J(E₁; ξ^*)` (`J(E₁; ξ^*)ᵀ W = 0`). -/
def transcriticalVecW : Fin 2 → ℝ := ![0, 1]

theorem transcriticalVecW_def : transcriticalVecW = ![0, 1] := rfl

/-- For `γ ≠ 0` and `0 ≤ α, ξ`, the second component `V₂ = -(1 + αξ + γ^2) / γ^2` is strictly
negative. -/
theorem transcriticalVecV_snd_neg {γ α ξ : ℝ} (hγ : γ ≠ 0) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    transcriticalVecV γ α ξ 1 < 0 := by
  rw [transcriticalVecV_def]
  simp only [Matrix.cons_val_one]
  have hnum : 0 < 1 + α * ξ + γ ^ 2 := by
    nlinarith [mul_nonneg hα hξ, sq_pos_of_ne_zero hγ]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_ne_zero hγ)

/-- At `ξ = transcriticalXiOne γ δ m α`, `J(E₁; ξ) *ᵥ V = 0` and `(J(E₁; ξ))ᵀ *ᵥ W = 0`. -/
theorem rescaledJacobian_eqOne_null_eigenvectors {γ δ m ε α : ℝ}
    (hγ : γ ≠ 0) (hne : δ - m * α ≠ 0)
    (hden : 1 + γ ^ 2 + α * transcriticalXiOne γ δ m α ≠ 0) :
    let ξ := transcriticalXiOne γ δ m α
    rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2 *ᵥ transcriticalVecV γ α ξ = 0 ∧
    (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2)ᵀ *ᵥ transcriticalVecW = 0 := by
  dsimp only
  have hthr := transcriticalXiOne_threshold_eq (γ := γ) hne
  rw [rescaledJacobian_eqOne hγ hden, transcriticalVecV_def, transcriticalVecW_def]
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]
      have hden' : 1 + α * transcriticalXiOne γ δ m α + γ ^ 2 ≠ 0 := by
        intro h0; apply hden; linarith
      field_simp [hγ, hden']
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]
      have hnum : (δ - m) * γ ^ 2 + δ * transcriticalXiOne γ δ m α -
          m * (1 + α * transcriticalXiOne γ δ m α) = 0 := by linarith
      rw [hnum, zero_div]
      ring
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
        Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
        Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      have hnum : (δ - m) * γ ^ 2 + δ * transcriticalXiOne γ δ m α -
          m * (1 + α * transcriticalXiOne γ δ m α) = 0 := by linarith
      rw [hnum, zero_div]
      ring

/-- First Sotomayor condition at `E₁ = (γ, 0)`: `∂_ξ H(E₁; ξ) = (0, 0)` and
`W ⬝ᵥ ∂_ξ H(E₁; ξ) = 0`. -/
theorem sotomayor_eqOne_W_dot_Hxi {γ : ℝ} (hγ : γ ≠ 0) (δ m ε α ξ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ rescaledField γ δ m ε α u (eqOne γ)) (0, 0) ξ ∧
    transcriticalVecW ⬝ᵥ ![0, 0] = 0 := by
  have hconst : (fun u : ℝ ↦ rescaledField γ δ m ε α u (eqOne γ)) = fun _ ↦ (0, 0) := by
    ext u <;> simp [rescaledField_def, rescaledFst_def, rescaledSnd_def, eqOne_def, div_self hγ]
  refine ⟨?_, by simp [transcriticalVecW_def]⟩
  rw [hconst]
  exact hasDerivAt_const ξ (0, 0)

/-- Second Sotomayor condition at `E₁ = (γ, 0)`: directional parameter-state derivative
`DH_ξ(E₁; ξ) V = (-α / (1 + αξ + γ^2), -δ (1 + (1 - α) γ^2) / (γ^2 (1 + αξ + γ^2)))`,
so `W ⬝ᵥ DH_ξ(E₁; ξ) V = -δ (1 + (1 - α) γ^2) / (γ^2 (1 + αξ + γ^2)) ≠ 0` when
`δ ≠ 0`, `γ ≠ 0`, `1 + αξ + γ^2 ≠ 0`, and `1 + (1 - α) γ^2 ≠ 0`. -/
theorem sotomayor_eqOne_W_dot_DHxi_V {γ δ m α ξ : ℝ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hden : 1 + α * ξ + γ ^ 2 ≠ 0)
    (hnondeg : 1 + (1 - α) * γ ^ 2 ≠ 0) :
    let dHxiV : Fin 2 → ℝ :=
      ![-α / (1 + α * ξ + γ ^ 2),
        -δ * (1 + (1 - α) * γ ^ 2) / (γ ^ 2 * (1 + α * ξ + γ ^ 2))]
    HasDerivAt (fun u : ℝ ↦
        (rescaledJacobian γ δ m 0 α u (eqOne γ).1 (eqOne γ).2 *ᵥ transcriticalVecV γ α ξ) 0)
      (dHxiV 0) ξ ∧
    HasDerivAt (fun u : ℝ ↦
        (rescaledJacobian γ δ m 0 α u (eqOne γ).1 (eqOne γ).2 *ᵥ transcriticalVecV γ α ξ) 1)
      (dHxiV 1) ξ ∧
    transcriticalVecW ⬝ᵥ dHxiV =
      -δ * (1 + (1 - α) * γ ^ 2) / (γ ^ 2 * (1 + α * ξ + γ ^ 2)) ∧
    transcriticalVecW ⬝ᵥ dHxiV ≠ 0 := by
  dsimp only
  have hf0 : (fun u : ℝ ↦
      (rescaledJacobian γ δ m 0 α u (eqOne γ).1 (eqOne γ).2 *ᵥ transcriticalVecV γ α ξ) 0) =
      fun u : ℝ ↦ -1 + (1 + α * ξ + γ ^ 2) / (1 + γ ^ 2 + α * u) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      rescaledJacobian_apply_00, rescaledJacobian_apply_01, eqOne_fst, eqOne_snd,
      transcriticalVecV_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hγ]
    ring
  have hf1 : (fun u : ℝ ↦
      (rescaledJacobian γ δ m 0 α u (eqOne γ).1 (eqOne γ).2 *ᵥ transcriticalVecV γ α ξ) 1) =
      fun u : ℝ ↦
        (-(1 + α * ξ + γ ^ 2) / γ ^ 2) *
          (δ * (γ ^ 2 + u) / (1 + γ ^ 2 + α * u) - m) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      rescaledJacobian_apply_10, rescaledJacobian_apply_11, eqOne_fst, eqOne_snd,
      transcriticalVecV_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hden_comm : 1 + γ ^ 2 + α * ξ = 1 + α * ξ + γ ^ 2 := by ring
  have hden' : 1 + γ ^ 2 + α * ξ ≠ 0 := hden_comm ▸ hden
  have hden_d : HasDerivAt (fun u : ℝ ↦ 1 + γ ^ 2 + α * u) α ξ := by
    simpa using (hasDerivAt_const ξ (1 + γ ^ 2)).fun_add ((hasDerivAt_id ξ).const_mul α)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf0]
    have hd := ((hasDerivAt_const ξ (1 + α * ξ + γ ^ 2)).div hden_d hden').const_add (-1 : ℝ)
    refine hd.congr_deriv ?_
    simp only [Matrix.cons_val_zero]
    rw [hden_comm]
    field_simp [hden]
    ring
  · rw [hf1]
    have hnum_d : HasDerivAt (fun u : ℝ ↦ δ * (γ ^ 2 + u)) δ ξ := by
      have h0 : HasDerivAt (fun u : ℝ ↦ γ ^ 2 + u) 1 ξ := by
        simpa using (hasDerivAt_const ξ (γ ^ 2)).fun_add (hasDerivAt_id ξ)
      simpa using h0.const_mul δ
    have hq_d := ((hnum_d.div hden_d hden').sub_const m).const_mul
      (-(1 + α * ξ + γ ^ 2) / γ ^ 2)
    refine hq_d.congr_deriv ?_
    change -(1 + α * ξ + γ ^ 2) / γ ^ 2 *
        ((δ * (1 + γ ^ 2 + α * ξ) - δ * (γ ^ 2 + ξ) * α) / (1 + γ ^ 2 + α * ξ) ^ 2) =
      -δ * (1 + (1 - α) * γ ^ 2) / (γ ^ 2 * (1 + α * ξ + γ ^ 2))
    rw [hden_comm]
    field_simp [hγ, hden]
    ring
  · simp [transcriticalVecW_def]
  · simp only [transcriticalVecW_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add, ne_eq, div_eq_zero_iff,
      mul_eq_zero, neg_eq_zero, not_or]
    exact ⟨⟨hδ, hnondeg⟩, pow_ne_zero 2 hγ, hden⟩

/-- Third Sotomayor condition at `E₁ = (γ, 0)`: second directional derivative
`D²H(E₁; ξ)(V, V)` along `V = (1, -(1 + αξ + γ^2) / γ^2)` has components
`2(1 + αξ - γ^2) / (γ(1 + αξ + γ^2))` and
`(-2ε(1 + αξ + γ^2)^3 - 4δγ^3(1 + αξ - ξ)) / (γ^4(1 + αξ + γ^2))`.
In particular `W ⬝ᵥ D²H(E₁; ξ)(V, V) = D²H(E₁; ξ)(V, V) 1 ≠ 0` whenever the numerator is nonzero. -/
theorem sotomayor_eqOne_W_dot_D2H_VV {γ δ m ε α ξ : ℝ}
    (hγ : γ ≠ 0) (hden : 1 + α * ξ + γ ^ 2 ≠ 0)
    (hnum_ne : -2 * ε * (1 + α * ξ + γ ^ 2) ^ 3 - 4 * δ * γ ^ 3 * (1 + α * ξ - ξ) ≠ 0) :
    let d2HVV : Fin 2 → ℝ :=
      ![2 * (1 + α * ξ - γ ^ 2) / (γ * (1 + α * ξ + γ ^ 2)),
        (-2 * ε * (1 + α * ξ + γ ^ 2) ^ 3 - 4 * δ * γ ^ 3 * (1 + α * ξ - ξ)) /
          (γ ^ 4 * (1 + α * ξ + γ ^ 2))]
    let V := transcriticalVecV γ α ξ
    let g : ℝ → ℝ × ℝ := fun t ↦
      rescaledField γ δ m ε α ξ ((eqOne γ).1 + t * V 0, (eqOne γ).2 + t * V 1)
    let g' : ℝ → ℝ × ℝ := fun t ↦
      (rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 0 0 * V 0 +
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 0 1 * V 1,
       rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 1 0 * V 0 +
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 1 1 * V 1)
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) ∧
    HasDerivAt g' (d2HVV 0, d2HVV 1) 0 ∧
    transcriticalVecW ⬝ᵥ d2HVV =
      (-2 * ε * (1 + α * ξ + γ ^ 2) ^ 3 - 4 * δ * γ ^ 3 * (1 + α * ξ - ξ)) /
        (γ ^ 4 * (1 + α * ξ + γ ^ 2)) ∧
    transcriticalVecW ⬝ᵥ d2HVV ≠ 0 := by
  dsimp only
  let V := transcriticalVecV γ α ξ
  have hV0 : V 0 = 1 := by simp [V, transcriticalVecV_def]
  have hV1 : V 1 = -(1 + α * ξ + γ ^ 2) / γ ^ 2 := by simp [V, transcriticalVecV_def]
  have hopen : {t : ℝ | 1 + ((eqOne γ).1 + t * V 0) ^ 2 + α * ξ ≠ 0} ∈ 𝓝 (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 + ((eqOne γ).1 + t * V 0) ^ 2 + α * ξ) := by
      fun_prop
    refine hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds ?_)
    simp only [mem_ofPred_eq, eqOne_fst, zero_mul, add_zero]
    intro h0; apply hden; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hopen] with t ht
    have hline : HasDerivAt (fun s : ℝ ↦ ((eqOne γ).1 + s * V 0, (eqOne γ).2 + s * V 1))
        (V 0, V 1) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ (eqOne γ).1 + s * V 0) (V 0) t := by
        simpa using (hasDerivAt_const t (eqOne γ).1).fun_add ((hasDerivAt_id t).mul_const (V 0))
      have hb : HasDerivAt (fun s : ℝ ↦ (eqOne γ).2 + s * V 1) (V 1) t := by
        simpa using (hasDerivAt_const t (eqOne γ).2).fun_add ((hasDerivAt_id t).mul_const (V 1))
      exact ha.prodMk hb
    have hcomp := (hasFDerivAt_rescaledField (γ := γ) (δ := δ) (m := m) (ε := ε) (α := α)
      (ξ := ξ) (p := ((eqOne γ).1 + t * V 0, (eqOne γ).2 + t * V 1)) ht).comp_hasDerivAt t hline
    refine hcomp.congr_deriv ?_
    simp only [ODE.prodMatrixCLM_apply, Fin.isValue]
    rfl
  · let D : ℝ → ℝ := fun t ↦ 1 + (γ + t) ^ 2 + α * ξ
    have hD0 : D 0 = 1 + α * ξ + γ ^ 2 := by simp only [D]; ring
    have hD_d : HasDerivAt D (2 * γ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ γ + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) γ).fun_add (hasDerivAt_id 0)
      have h2 := (hasDerivAt_pow 2 (γ + 0)).comp 0 h1
      have h3 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add h2).fun_add
        (hasDerivAt_const (0 : ℝ) (α * ξ))
      refine h3.congr_deriv ?_
      ring
    have hg0_eq : (fun t : ℝ ↦
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 0 0 * V 0 +
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 0 1 * V 1) =
        fun t : ℝ ↦
          (1 - 2 * (γ + t) / γ) -
          (2 * (γ + t) * (t * V 1) * (1 + α * ξ)) / (D t) ^ 2 -
          ((γ + t) ^ 2 * V 1) / D t := by
      ext t
      simp only [rescaledJacobian_apply_00, rescaledJacobian_apply_01, eqOne_fst, eqOne_snd,
        hV0, mul_one, zero_add, D]
      ring
    have hg1_eq : (fun t : ℝ ↦
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 1 0 * V 0 +
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 1 1 * V 1) =
        fun t : ℝ ↦
          (2 * δ * (γ + t) * (t * V 1) * (1 + (α - 1) * ξ)) / (D t) ^ 2 +
          (δ * ((γ + t) ^ 2 + ξ) * V 1) / D t -
          m * V 1 - 2 * ε * V 1 ^ 2 * t := by
      ext t
      simp only [rescaledJacobian_apply_10, rescaledJacobian_apply_11, eqOne_fst, eqOne_snd,
        hV0, mul_one, zero_add, D]
      ring
    have hD2_d : HasDerivAt (fun t : ℝ ↦ (D t) ^ 2) (2 * (1 + α * ξ + γ ^ 2) * (2 * γ)) 0 := by
      have h := (hasDerivAt_pow 2 (D 0)).comp 0 hD_d
      refine h.congr_deriv ?_; rw [hD0]; ring
    have hD2_ne : (D 0) ^ 2 ≠ 0 := pow_ne_zero 2 (hD0 ▸ hden)
    have hD_ne : D 0 ≠ 0 := hD0 ▸ hden
    have hd0 : HasDerivAt (fun t : ℝ ↦
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 0 0 * V 0 +
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 0 1 * V 1)
        (2 * (1 + α * ξ - γ ^ 2) / (γ * (1 + α * ξ + γ ^ 2))) 0 := by
      rw [hg0_eq]
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * (γ + t) / γ) (-(2 / γ)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (γ + t) / γ) (2 / γ) 0 := by
          have ha : HasDerivAt (fun t : ℝ ↦ γ + t) 1 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) γ).fun_add (hasDerivAt_id 0)
          simpa using (ha.const_mul 2).div_const γ
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
      have hq1 : HasDerivAt (fun t : ℝ ↦ (2 * (γ + t) * (t * V 1) * (1 + α * ξ)) / (D t) ^ 2)
          ((2 * γ * V 1 * (1 + α * ξ)) / (1 + α * ξ + γ ^ 2) ^ 2) 0 := by
        have hn : HasDerivAt (fun t : ℝ ↦ 2 * (γ + t) * (t * V 1) * (1 + α * ξ))
            (2 * γ * V 1 * (1 + α * ξ)) 0 := by
          have ha : HasDerivAt (fun t : ℝ ↦ γ + t) 1 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) γ).fun_add (hasDerivAt_id 0)
          have hb : HasDerivAt (fun t : ℝ ↦ t * V 1) (V 1) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const (V 1)
          have hc := ((ha.const_mul 2).fun_mul hb).mul_const (1 + α * ξ)
          refine hc.congr_deriv ?_; ring
        have hq := hn.div hD2_d hD2_ne
        refine hq.congr_deriv ?_
        rw [hD0]
        field_simp [hden]
        ring
      have hq2 : HasDerivAt (fun t : ℝ ↦ ((γ + t) ^ 2 * V 1) / D t)
          ((2 * γ * V 1 * (1 + α * ξ + γ ^ 2) - γ ^ 2 * V 1 * (2 * γ)) /
            (1 + α * ξ + γ ^ 2) ^ 2) 0 := by
        have hn : HasDerivAt (fun t : ℝ ↦ (γ + t) ^ 2 * V 1) (2 * γ * V 1) 0 := by
          have ha : HasDerivAt (fun t : ℝ ↦ γ + t) 1 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) γ).fun_add (hasDerivAt_id 0)
          have hb := ((hasDerivAt_pow 2 (γ + 0)).comp 0 ha).mul_const (V 1)
          refine hb.congr_deriv ?_; ring
        have hq := hn.div hD_d hD_ne
        refine hq.congr_deriv ?_; rw [hD0]; ring
      refine ((hlin.fun_sub hq1).fun_sub hq2).congr_deriv ?_
      rw [hV1]
      field_simp [hγ, hden]
      ring
    have hd1 : HasDerivAt (fun t : ℝ ↦
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 1 0 * V 0 +
        rescaledJacobian γ δ m ε α ξ ((eqOne γ).1 + t * V 0) ((eqOne γ).2 + t * V 1) 1 1 * V 1)
        ((-2 * ε * (1 + α * ξ + γ ^ 2) ^ 3 - 4 * δ * γ ^ 3 * (1 + α * ξ - ξ)) /
          (γ ^ 4 * (1 + α * ξ + γ ^ 2))) 0 := by
      rw [hg1_eq]
      have hq1 : HasDerivAt (fun t : ℝ ↦
          (2 * δ * (γ + t) * (t * V 1) * (1 + (α - 1) * ξ)) / (D t) ^ 2)
          ((2 * δ * γ * V 1 * (1 + (α - 1) * ξ)) / (1 + α * ξ + γ ^ 2) ^ 2) 0 := by
        have hn : HasDerivAt (fun t : ℝ ↦
            2 * δ * (γ + t) * (t * V 1) * (1 + (α - 1) * ξ))
            (2 * δ * γ * V 1 * (1 + (α - 1) * ξ)) 0 := by
          have ha : HasDerivAt (fun t : ℝ ↦ γ + t) 1 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) γ).fun_add (hasDerivAt_id 0)
          have hb : HasDerivAt (fun t : ℝ ↦ t * V 1) (V 1) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const (V 1)
          have hc := ((ha.const_mul (2 * δ)).fun_mul hb).mul_const (1 + (α - 1) * ξ)
          refine hc.congr_deriv ?_; ring
        have hq := hn.div hD2_d hD2_ne
        refine hq.congr_deriv ?_
        rw [hD0]
        field_simp [hden]
        ring
      have hq2 : HasDerivAt (fun t : ℝ ↦ (δ * ((γ + t) ^ 2 + ξ) * V 1) / D t)
          ((2 * δ * γ * V 1 * (1 + α * ξ + γ ^ 2) - δ * (γ ^ 2 + ξ) * V 1 * (2 * γ)) /
            (1 + α * ξ + γ ^ 2) ^ 2) 0 := by
        have hn : HasDerivAt (fun t : ℝ ↦ δ * ((γ + t) ^ 2 + ξ) * V 1)
            (2 * δ * γ * V 1) 0 := by
          have ha : HasDerivAt (fun t : ℝ ↦ γ + t) 1 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) γ).fun_add (hasDerivAt_id 0)
          have hb := (((hasDerivAt_pow 2 (γ + 0)).comp 0 ha).add_const ξ).const_mul δ
          have hc := hb.mul_const (V 1)
          refine hc.congr_deriv ?_; ring
        have hq := hn.div hD_d hD_ne
        refine hq.congr_deriv ?_; rw [hD0]; ring
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * ε * V 1 ^ 2 * t) (2 * ε * V 1 ^ 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ε * V 1 ^ 2)
      refine (((hq1.fun_add hq2).sub_const (m * V 1)).fun_sub hlin).congr_deriv ?_
      rw [hV1]
      field_simp [hγ, hden]
      ring
    rw [hasDerivAt_iff_hasFDerivAt]
    have hclm : (ContinuousLinearMap.toSpanSingleton ℝ
          (2 * (1 + α * ξ - γ ^ 2) / (γ * (1 + α * ξ + γ ^ 2)))).prod
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((-2 * ε * (1 + α * ξ + γ ^ 2) ^ 3 - 4 * δ * γ ^ 3 * (1 + α * ξ - ξ)) /
            (γ ^ 4 * (1 + α * ξ + γ ^ 2)))) =
        ContinuousLinearMap.toSpanSingleton ℝ
          (![2 * (1 + α * ξ - γ ^ 2) / (γ * (1 + α * ξ + γ ^ 2)),
            (-2 * ε * (1 + α * ξ + γ ^ 2) ^ 3 - 4 * δ * γ ^ 3 * (1 + α * ξ - ξ)) /
              (γ ^ 4 * (1 + α * ξ + γ ^ 2))] 0,
           ![2 * (1 + α * ξ - γ ^ 2) / (γ * (1 + α * ξ + γ ^ 2)),
            (-2 * ε * (1 + α * ξ + γ ^ 2) ^ 3 - 4 * δ * γ ^ 3 * (1 + α * ξ - ξ)) /
              (γ ^ 4 * (1 + α * ξ + γ ^ 2))] 1) := by
      ext <;> simp
    rw [← hclm]
    exact hd0.prodMk hd1
  · simp [transcriticalVecW_def]
  · simp only [transcriticalVecW_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add, ne_eq, div_eq_zero_iff,
      not_or]
    exact ⟨hnum_ne, mul_ne_zero (pow_ne_zero 4 hγ) hden⟩

/-- **Transcritical stability exchange & branch emergence at `E₁ = (γ, 0)`**:
when `0 < γ, ε`, `0 ≤ α`, `0 < δ - m * α`,
- for `0 ≤ ξ < transcriticalXiOne γ δ m α`, `E₁` is locally asymptotically stable;
- for `ξ > transcriticalXiOne γ δ m α`, `E₁` becomes a saddle (`Det J(E₁) < 0`) and at least one
  coexistence equilibrium `(x^*, y^*) ∈ posQuad` exists. -/
theorem transcritical_eqOne_stability_exchange {γ δ m ε α : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hslope : 0 < δ - m * α) :
    let ξ_c := transcriticalXiOne γ δ m α
    (∀ ξ : ℝ, 0 ≤ ξ → ξ < ξ_c →
      ODE.IsLocallyAsymptoticallyStable (rescaledField γ δ m ε α ξ) (eqOne γ)) ∧
    (∀ ξ : ℝ, 0 ≤ ξ → ξ_c < ξ →
      (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).det < 0 ∧
      ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqOne γ) ∧
      ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField γ δ m ε α ξ (x, y) = 0) := by
  dsimp only
  have hthr := transcriticalXiOne_threshold_eq (γ := γ) hslope.ne'
  refine ⟨fun ξ hξ hlt ↦ ?_, fun ξ hξ hgt ↦ ?_⟩
  · have h1 : (δ - m * α) * ξ < (δ - m * α) * transcriticalXiOne γ δ m α :=
      mul_lt_mul_of_pos_left hlt hslope
    have h2 : (δ - m * α) * transcriticalXiOne γ δ m α = m - (δ - m) * γ ^ 2 := by
      have h3 : (δ - m * α) * transcriticalXiOne γ δ m α - m =
          δ * transcriticalXiOne γ δ m α - m * (1 + α * transcriticalXiOne γ δ m α) := by ring
      linarith
    exact isLocallyAsymptoticallyStable_eqOne hγ hα hξ (by linarith)
  · have h1 : (δ - m * α) * transcriticalXiOne γ δ m α < (δ - m * α) * ξ :=
      mul_lt_mul_of_pos_left hgt hslope
    have h2 : (δ - m * α) * transcriticalXiOne γ δ m α = m - (δ - m) * γ ^ 2 := by
      have h3 : (δ - m * α) * transcriticalXiOne γ δ m α - m =
          δ * transcriticalXiOne γ δ m α - m * (1 + α * transcriticalXiOne γ δ m α) := by ring
      linarith
    have hcond1 : -(δ - m) * γ ^ 2 < δ * ξ - m * (1 + α * ξ) := by linarith
    have hcond2 : -(γ ^ 2 * (δ - m)) < δ * ξ - m * (1 + α * ξ) := by
      have : γ ^ 2 * (δ - m) = (δ - m) * γ ^ 2 := by ring
      linarith
    obtain ⟨hdet, hnstab⟩ := not_isLyapunovStable_eqOne (ε := ε) hγ hα hξ hcond1
    obtain ⟨x, y, hx, _, hy, _, _, _, heq⟩ :=
      exists_interiorEquilibrium hγ hε hα hξ hcond2
    exact ⟨hdet, hnstab, x, y, ⟨hx, hy⟩, heq⟩

/-- **Benchmark verification for Subsection 6.1 (line 471)**:
at `γ = 1, α = 1, ε = 1/2, δ = 8, m = 6`, `transcriticalXiOne = 2`, all three Sotomayor
transcritical conditions hold (`W ⬝ᵥ H_ξ = 0`, `W ⬝ᵥ DH_ξ V = -2 ≠ 0`, `W ⬝ᵥ D²H(V, V) = -24 ≠ 0`),
and stability exchanges between `E₁` and `E^*` at `ξ = 2`. -/
theorem transcritical_eqOne_benchmark_witness :
    transcriticalXiOne 1 8 6 1 = 2 ∧
    transcriticalVecW ⬝ᵥ ![(-1 : ℝ) / 4, -8 * (1 + (1 - 1) * 1 ^ 2) / (1 ^ 2 * 4)] = -2 ∧
    transcriticalVecW ⬝ᵥ
      ![2 * (1 + 1 * 2 - 1 ^ 2) / (1 * 4),
        (-2 * (1 / 2) * 4 ^ 3 - 4 * 8 * 1 ^ 3 * (1 + 1 * 2 - 2)) / (1 ^ 4 * 4)] = -24 ∧
    ODE.IsLocallyAsymptoticallyStable (rescaledField 1 8 6 (1 / 2) 1 (3 / 2)) (eqOne 1) ∧
    (¬ ODE.IsLyapunovStable (rescaledField 1 8 6 (1 / 2) 1 (5 / 2)) (eqOne 1) ∧
      ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField 1 8 6 (1 / 2) 1 (5 / 2) (x, y) = 0) := by
  have hxi : transcriticalXiOne 1 8 6 1 = 2 := by rw [transcriticalXiOne_def]; norm_num
  have hexch := transcritical_eqOne_stability_exchange (γ := 1) (δ := 8) (m := 6)
    (ε := 1 / 2) (α := 1) one_pos (by norm_num) zero_le_one (by norm_num)
  rw [hxi] at hexch
  refine ⟨hxi, ?_, ?_, hexch.1 (3 / 2) (by norm_num) (by norm_num), ?_⟩
  · simp [transcriticalVecW_def]; norm_num
  · simp [transcriticalVecW_def]; norm_num
  · obtain ⟨_, hnstab, hint⟩ := hexch.2 (5 / 2) (by norm_num) (by norm_num)
    exact ⟨hnstab, hint⟩

end TranscriticalEqOne

/-! ### 2. Critical Transcritical Collision `E₂(ξ^*) = E₀` (Subsection 6.2) -/

section CriticalCollisionEqTwo

/-- Critical threshold `ξ^* = m / (δ - m * α)` at which `φ₁(α, ξ^*) = 0` and
`E₂(ξ^*) = (0, 0) = E₀`. -/
noncomputable def criticalXiTwo (δ m α : ℝ) : ℝ :=
  m / (δ - m * α)

theorem criticalXiTwo_def (δ m α : ℝ) :
    criticalXiTwo δ m α = m / (δ - m * α) := rfl

/-- At `ξ = criticalXiTwo δ m α` (with `δ - m * α ≠ 0`), `δ * ξ - m * (1 + α * ξ) = 0` and
`eqTwo δ m ε α ξ = eqZero`. -/
theorem eqTwo_at_criticalXiTwo {δ m α : ℝ} (ε : ℝ) (hne : δ - m * α ≠ 0) :
    let ξ := criticalXiTwo δ m α
    δ * ξ - m * (1 + α * ξ) = 0 ∧ eqTwo δ m ε α ξ = eqZero := by
  dsimp only
  have hthr : δ * criticalXiTwo δ m α - m * (1 + α * criticalXiTwo δ m α) = 0 := by
    rw [criticalXiTwo_def]; field_simp [hne]; ring
  refine ⟨hthr, ?_⟩
  ext <;> simp [eqTwo_def, eqZero_def, hthr]

/-- **Sotomayor derivatives at the critical collision `(E₂(ξ^*), ξ^*) = ((0, 0), ξ^*)`**:
along the null eigenvectors `V = (0, 1)` and `W = (0, 1)` of `J(0, 0; ξ^*) = diag(1, 0)`,
- `W ⬝ᵥ ∂_ξ H(0, 0; ξ^*) = 0` (transcritical degeneracy rather than saddle-node),
- `W ⬝ᵥ DH_ξ(0, 0; ξ^*) V = δ / (1 + α * ξ^*)^2 ≠ 0`,
- `W ⬝ᵥ D²H(0, 0; ξ^*)(V, V) = -2 * ε ≠ 0`.
Thus the prey-free equilibrium `E₂(ξ) = (0, (δξ - m(1 + αξ)) / (ε(1 + αξ)))` crosses `E₀ = (0, 0)`
transversely in a transcritical bifurcation along the invariant `y`-axis `x = 0`. -/
theorem sotomayor_eqTwo_collision_derivatives {γ δ m ε α : ℝ}
    (hδ : δ ≠ 0) (hε : ε ≠ 0)
    (hden : 1 + α * criticalXiTwo δ m α ≠ 0) :
    let ξ := criticalXiTwo δ m α
    let V : Fin 2 → ℝ := ![0, 1]
    let W : Fin 2 → ℝ := ![0, 1]
    HasDerivAt (fun u : ℝ ↦ rescaledField γ δ m ε α u eqZero) (0, 0) ξ ∧
    HasDerivAt (fun u : ℝ ↦
        (rescaledJacobian γ δ m ε α u 0 0 *ᵥ V) 1) (δ / (1 + α * ξ) ^ 2) ξ ∧
    HasDerivAt (fun t : ℝ ↦
        (rescaledJacobian γ δ m ε α ξ 0 (0 + t) *ᵥ V) 1) (-2 * ε) 0 ∧
    W ⬝ᵥ ![0, 0] = 0 ∧
    W ⬝ᵥ ![0, δ / (1 + α * ξ) ^ 2] ≠ 0 ∧
    W ⬝ᵥ ![0, -2 * ε] ≠ 0 := by
  dsimp only
  let ξ := criticalXiTwo δ m α
  have hconst : (fun u : ℝ ↦ rescaledField γ δ m ε α u eqZero) = fun _ ↦ (0, 0) := by
    ext u <;> simp [rescaledField_def, rescaledFst_def, rescaledSnd_def, eqZero_def]
  have hf_u : (fun u : ℝ ↦ (rescaledJacobian γ δ m ε α u 0 0 *ᵥ ![0, 1]) 1) =
      fun u : ℝ ↦ δ * u / (1 + α * u) - m := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      rescaledJacobian_apply_10, rescaledJacobian_apply_11, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hf_t : (fun t : ℝ ↦ (rescaledJacobian γ δ m ε α ξ 0 (0 + t) *ᵥ ![0, 1]) 1) =
      fun t : ℝ ↦ δ * ξ / (1 + α * ξ) - m - 2 * ε * t := by
    ext t
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      rescaledJacobian_apply_10, rescaledJacobian_apply_11, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  refine ⟨?_, ?_, ?_, by simp, ?_, ?_⟩
  · rw [hconst]; exact hasDerivAt_const ξ (0, 0)
  · rw [hf_u]
    have hn : HasDerivAt (fun u : ℝ ↦ δ * u) δ ξ := by
      simpa using (hasDerivAt_id ξ).const_mul δ
    have hd : HasDerivAt (fun u : ℝ ↦ 1 + α * u) α ξ := by
      simpa using (hasDerivAt_const ξ (1 : ℝ)).fun_add ((hasDerivAt_id ξ).const_mul α)
    have hq := (hn.div hd hden).sub_const m
    refine hq.congr_deriv ?_
    change (δ * (1 + α * criticalXiTwo δ m α) - δ * criticalXiTwo δ m α * α) /
        (1 + α * criticalXiTwo δ m α) ^ 2 = δ / (1 + α * criticalXiTwo δ m α) ^ 2
    field_simp [hden]
    ring
  · rw [hf_t]
    have hd := (hasDerivAt_const (0 : ℝ) (δ * ξ / (1 + α * ξ) - m)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ε))
    refine hd.congr_deriv ?_
    ring
  · simp [div_ne_zero hδ (pow_ne_zero 2 hden)]
  · simp [mul_ne_zero two_ne_zero hε]

/-- **Benchmark verification for Subsection 6.2 (line 540)**:
at `γ = 1, α = 1, ε = 1/2, δ = 8, m = 6`, `criticalXiTwo 8 6 1 = 3`, `E₂(3) = (0, 0) = E₀`
(not a positive interior equilibrium), and for `ξ > 3` (e.g. `ξ = 4`), `E₂(4) = (0, 4/5)`
lies on the positive `y`-axis and is a saddle while a strictly positive interior equilibrium
`(x^*, y^*) ∈ posQuad` also exists. -/
theorem criticalXiTwo_benchmark_witness :
    criticalXiTwo 8 6 1 = 3 ∧
    eqTwo 8 6 (1 / 2) 1 3 = eqZero ∧
    eqTwo 8 6 (1 / 2) 1 4 = (0, 4 / 5) ∧
    ¬ ODE.IsLyapunovStable (rescaledField 1 8 6 (1 / 2) 1 4) (eqTwo 8 6 (1 / 2) 1 4) ∧
    ∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField 1 8 6 (1 / 2) 1 4 (x, y) = 0 := by
  have hxi : criticalXiTwo 8 6 1 = 3 := by rw [criticalXiTwo_def]; norm_num
  have hcol : eqTwo 8 6 (1 / 2) 1 3 = eqZero := by
    simpa [hxi] using (eqTwo_at_criticalXiTwo (δ := 8) (m := 6) (α := 1) (1 / 2)
      (by norm_num)).2
  have heq4 : eqTwo 8 6 (1 / 2) 1 4 = (0, 4 / 5) := by
    ext <;> simp [eqTwo_def]
    norm_num
  refine ⟨hxi, hcol, heq4,
    (not_isLyapunovStable_eqTwo_of_pos (by norm_num) zero_le_one (by norm_num)
      (by norm_num)).2.2, ?_⟩
  obtain ⟨x, y, hx, _, hy, _, _, _, heq⟩ :=
    exists_interiorEquilibrium (γ := 1) (δ := 8) (m := 6) (ε := 1 / 2) (α := 1) (ξ := 4)
      one_pos (by norm_num) zero_le_one (by norm_num) (by norm_num)
  exact ⟨x, y, ⟨hx, hy⟩, heq⟩

end CriticalCollisionEqTwo

end Papers.arxiv_2504_18035

end
