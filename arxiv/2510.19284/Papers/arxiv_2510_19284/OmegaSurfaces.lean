module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.FirstKindReductions
public import Papers.arxiv_2510_19284.SecondKindReductions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relation with Demoulin's `Ω` Surfaces

Formalization of the Appendix (`\label{sec:appendix}` / Section 6, `main.tex:915-965`) of Yoshiki
Jikumaru, *On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Demoulin's `Ω`-surface equation (`\eqref{eq:appendix_Omega}`, `main.tex:470-471`)** and direct
   corollaries for membrane O surfaces of the 1st and 2nd kind (`cor_demoulin_omega_firstKind`,
   `cor_demoulin_omega_secondKind`).
2. **Combescure triplet characterization (`\eqref{eq:appendix_Omega}`,
   `\eqref{eq:appendix_orthogonality}`, `main.tex:918-957`)**:
   equivalence between the principal-curvature-radii relation
   `1 / (κ₁ \overline{κ}_2) + 1 / (\overline{κ}_1 κ₂) = 1 / l₁ + 1 / l₂`
   and the `4 × 4` `Λ`-orthogonality condition `H Λ K^T = 0` for
   `H = (H₁, H₂, H₃, H₀)`, `K = (K₁, K₂, K₃, K₀)`.
3. **Specialization to membrane equilibrium (`main.tex:958-965`)**:
   when `(H₂, K₂) = -(q_n / 2)(H₁, K₁)`, `(H₁, K₁) = (A₁, A₂)`, and
   `(H₃, K₃) = (\overline{A}_1, \overline{A}_2)`, `H Λ K^T = 0` reduces to
   `-q_n A₁ A₂ + \overline{A}_1 K₀ + H₀ \overline{A}_2 = 0`, which is equivalent to out-of-plane
   membrane equilibrium (`\eqref{eq:membrane_equilibrium}`$_3$).

## Main declarations

- `Papers.arxiv_2510_19284.IsDemoulinOmegaSurface`,
  `Papers.arxiv_2510_19284.membraneOSurfaceFirstKind_isDemoulinOmegaSurface`,
  `Papers.arxiv_2510_19284.membraneOSurfaceSecondKind_isDemoulinOmegaSurface`.
- `Papers.arxiv_2510_19284.CombescureTripletCurvatureCondition`,
  `Papers.arxiv_2510_19284.omegaTripletMetric`,
  `Papers.arxiv_2510_19284.omegaTripletPairing`,
  `Papers.arxiv_2510_19284.omegaTripletPairing_eq`,
  `Papers.arxiv_2510_19284.omegaTriplet_orthogonality_iff`,
  `Papers.arxiv_2510_19284.omegaTriplet_membrane_specialization`,
  `Papers.arxiv_2510_19284.omegaTriplet_membrane_specialization_iff`.

## Source correspondence

- `main.tex` (`\eqref{eq:appendix_Omega}`,
  `\eqref{eq:appendix_orthogonality}`, Appendix `main.tex:915-965`).

## Formalization Notes

None (see `main.tex:941` note on the `\kappa_1` vs `\kappa_2` subscript typo in the intermediate
display `K_\circ = -\kappa_1 K_1`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Demoulin's `Ω`-surface equation and Combescure triplet `4 × 4` formulation -/

/-- **Demoulin's `Ω`-surface condition (`\eqref{eq:appendix_Omega}`, `main.tex:470-471`)**:
a surface with principal curvatures `κ₁, κ₂` and Lamé coefficients `A₁, A₂` is an `Ω` surface if
there exist `U = U(x)`, `V = V(y)` and `εSq ∈ {1, -1}` (`ε ∈ {1, i}`) satisfying
`((κ₁)_x / (κ₁ - κ₂) * (U A₁) / (V A₂))_y + εSq * ((κ₂)_y / (κ₁ - κ₂) * (V A₂) / (U A₁))_x = 0`.
-/
def IsDemoulinOmegaSurface (U : Set Plane2) (κ₁ κ₂ A₁ A₂ Ufn Vfn : Plane2 → ℝ)
    (εSq : ℝ) : Prop :=
  DependsOnlyOnX U Ufn ∧
  DependsOnlyOnY U Vfn ∧
  (εSq = 1 ∨ εSq = -1) ∧
  ∀ pt ∈ U,
    partialY (fun z ↦ (partialX κ₁ z / (κ₁ z - κ₂ z)) * ((Ufn z * A₁ z) / (Vfn z * A₂ z))) pt +
      εSq *
        partialX (fun z ↦ (partialY κ₂ z / (κ₁ z - κ₂ z)) * ((Vfn z * A₂ z) / (Ufn z * A₁ z)))
          pt = 0

theorem IsDemoulinOmegaSurface_def (U : Set Plane2) (κ₁ κ₂ A₁ A₂ Ufn Vfn : Plane2 → ℝ)
    (εSq : ℝ) :
    IsDemoulinOmegaSurface U κ₁ κ₂ A₁ A₂ Ufn Vfn εSq ↔
      DependsOnlyOnX U Ufn ∧
      DependsOnlyOnY U Vfn ∧
      (εSq = 1 ∨ εSq = -1) ∧
      ∀ pt ∈ U,
        partialY
            (fun z ↦ (partialX κ₁ z / (κ₁ z - κ₂ z)) * ((Ufn z * A₁ z) / (Vfn z * A₂ z))) pt +
          εSq *
            partialX
              (fun z ↦ (partialY κ₂ z / (κ₁ z - κ₂ z)) * ((Vfn z * A₂ z) / (Ufn z * A₁ z)))
              pt = 0 :=
  Iff.rfl

/-- Every membrane O surface of the 1st kind is a Demoulin `Ω` surface with `U = V = 1` and
`ε^2 = 1` (`Corollary 4.8`, `main.tex:475-481`). -/
theorem membraneOSurfaceFirstKind_isDemoulinOmegaSurface {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) :
    IsDemoulinOmegaSurface U M.κ₁ M.κ₂ M.A₁ M.A₂ (fun _ ↦ 1) (fun _ ↦ 1) 1 := by
  rw [IsDemoulinOmegaSurface_def, DependsOnlyOnX_def, DependsOnlyOnY_def]
  refine ⟨fun pt _ ↦ ?_, fun pt _ ↦ ?_, Or.inl rfl, ?_⟩
  · simp [partialY_def]
  · simp [partialX_def]
  · intro pt hpt
    have h := (cor_demoulin_omega_firstKind M).2 pt hpt
    simpa only [one_mul] using h

/-- Every membrane O surface of the 2nd kind is a Demoulin `Ω` surface with `U = V = 1` and
`ε^2 = -1` (`Corollary 4.8`, `main.tex:482-488`). -/
theorem membraneOSurfaceSecondKind_isDemoulinOmegaSurface {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) :
    IsDemoulinOmegaSurface U M.κ₁ M.κ₂ M.A₁ M.A₂ (fun _ ↦ 1) (fun _ ↦ 1) (-1) := by
  rw [IsDemoulinOmegaSurface_def, DependsOnlyOnX_def, DependsOnlyOnY_def]
  refine ⟨fun pt _ ↦ ?_, fun pt _ ↦ ?_, Or.inr rfl, ?_⟩
  · simp [partialY_def]
  · simp [partialX_def]
  · intro pt hpt
    have h := (cor_demoulin_omega_secondKind M).2 pt hpt
    simpa only [one_mul] using h

/-- **Combescure triplet curvature-radii condition (`\eqref{eq:appendix_Omega}`,
`main.tex:920-924`)**: for a Combescure triplet `r₁, r₂, r₃` with principal curvatures
`(κ₁, κ₂)`, `(\overline{κ}_1, \overline{κ}_2)`, `(l₁, l₂)`,
`1 / (κ₁ \overline{κ}_2) + 1 / (\overline{κ}_1 κ₂) = 1 / l₁ + 1 / l₂`. -/
def CombescureTripletCurvatureCondition (κ₁ κ₂ κ₁b κ₂b l₁ l₂ : ℝ) : Prop :=
  1 / (κ₁ * κ₂b) + 1 / (κ₁b * κ₂) = 1 / l₁ + 1 / l₂

theorem CombescureTripletCurvatureCondition_def (κ₁ κ₂ κ₁b κ₂b l₁ l₂ : ℝ) :
    CombescureTripletCurvatureCondition κ₁ κ₂ κ₁b κ₂b l₁ l₂ ↔
      1 / (κ₁ * κ₂b) + 1 / (κ₁b * κ₂) = 1 / l₁ + 1 / l₂ :=
  Iff.rfl

/-- The `4 × 4` symmetric signature matrix `Λ` (`main.tex:948-954`). -/
def omegaTripletMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

theorem omegaTripletMetric_def :
    omegaTripletMetric =
      !![0, 1, 0, 0;
         1, 0, 0, 0;
         0, 0, 0, 1;
         0, 0, 1, 0] := by rfl

/-- The `4 × 4` bilinear pairing `H Λ K^T` (`main.tex:956`). -/
def omegaTripletPairing (H K : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, H i * omegaTripletMetric i j * K j

theorem omegaTripletPairing_def (H K : Fin 4 → ℝ) :
    omegaTripletPairing H K = ∑ i, ∑ j, H i * omegaTripletMetric i j * K j := by rfl

/-- Explicit expansion of `H Λ K^T` (`\eqref{eq:appendix_orthogonality}`, `main.tex:934`). -/
theorem omegaTripletPairing_eq (H₁ H₂ H₃ H₀ K₁ K₂ K₃ K₀ : ℝ) :
    omegaTripletPairing ![H₁, H₂, H₃, H₀] ![K₁, K₂, K₃, K₀] =
      H₁ * K₂ + H₂ * K₁ + H₃ * K₀ + H₀ * K₃ := by
  rw [omegaTripletPairing_def, omegaTripletMetric_def]
  simp only [Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Appendix equivalence (`\eqref{eq:appendix_orthogonality}`, `main.tex:930-957`)**:
Under the Gauss-map relations `H₀ = -κ₁ H₁ = -\overline{κ}_1 H₂ = -l₁ H₃` and
`K₀ = -κ₂ K₁ = -\overline{κ}_2 K₂ = -l₂ K₃`, the Combescure-triplet `Ω`-surface condition
`1 / (κ₁ \overline{κ}_2) + 1 / (\overline{κ}_1 κ₂) = 1 / l₁ + 1 / l₂` is equivalent to
the `4 × 4` `Λ`-orthogonality `H Λ K^T = 0`. -/
theorem omegaTriplet_orthogonality_iff
    {H₁ H₂ H₃ H₀ K₁ K₂ K₃ K₀ κ₁ κ₂ κ₁b κ₂b l₁ l₂ : ℝ}
    (hH₀ : H₀ ≠ 0) (hK₀ : K₀ ≠ 0)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hκ₁b : κ₁b ≠ 0) (hκ₂b : κ₂b ≠ 0)
    (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hH1 : H₀ = -κ₁ * H₁) (hH2 : H₀ = -κ₁b * H₂) (hH3 : H₀ = -l₁ * H₃)
    (hK1 : K₀ = -κ₂ * K₁) (hK2 : K₀ = -κ₂b * K₂) (hK3 : K₀ = -l₂ * K₃) :
    CombescureTripletCurvatureCondition κ₁ κ₂ κ₁b κ₂b l₁ l₂ ↔
      omegaTripletPairing ![H₁, H₂, H₃, H₀] ![K₁, K₂, K₃, K₀] = 0 := by
  rw [CombescureTripletCurvatureCondition_def, omegaTripletPairing_eq]
  have hH₁_eq : H₁ = -H₀ / κ₁ := by rw [eq_div_iff hκ₁]; linarith
  have hH₂_eq : H₂ = -H₀ / κ₁b := by rw [eq_div_iff hκ₁b]; linarith
  have hH₃_eq : H₃ = -H₀ / l₁ := by rw [eq_div_iff hl₁]; linarith
  have hK₁_eq : K₁ = -K₀ / κ₂ := by rw [eq_div_iff hκ₂]; linarith
  have hK₂_eq : K₂ = -K₀ / κ₂b := by rw [eq_div_iff hκ₂b]; linarith
  have hK₃_eq : K₃ = -K₀ / l₂ := by rw [eq_div_iff hl₂]; linarith
  rw [hH₁_eq, hH₂_eq, hH₃_eq, hK₁_eq, hK₂_eq, hK₃_eq]
  have hprod : H₀ * K₀ ≠ 0 := mul_ne_zero hH₀ hK₀
  have halg :
      (-H₀ / κ₁) * (-K₀ / κ₂b) + (-H₀ / κ₁b) * (-K₀ / κ₂) +
          (-H₀ / l₁) * K₀ + H₀ * (-K₀ / l₂) =
        (H₀ * K₀) * ((1 / (κ₁ * κ₂b) + 1 / (κ₁b * κ₂)) - (1 / l₁ + 1 / l₂)) := by
    field_simp [hκ₁, hκ₂, hκ₁b, hκ₂b, hl₁, hl₂]
    ring
  rw [halg, mul_eq_zero, or_iff_right hprod, sub_eq_zero]

/-- **Appendix specialization to membrane equilibrium (`main.tex:958-965`)**:
When `(H₂, K₂) = -(q_n / 2)(H₁, K₁)` with `(H₁, K₁) = (A₁, A₂)` and
`(H₃, K₃) = (\overline{A}_1, \overline{A}_2)`,
`H Λ K^T = -q_n A₁ A₂ + \overline{A}_1 K₀ + H₀ \overline{A}_2`,
which vanishes if and only if the out-of-plane membrane equilibrium equation
`\eqref{eq:membrane_equilibrium}`$_3$ holds. -/
theorem omegaTriplet_membrane_specialization {q_n A₁ A₂ A₁b A₂b H₀ K₀ : ℝ} :
    omegaTripletPairing ![A₁, -(q_n / 2) * A₁, A₁b, H₀] ![A₂, -(q_n / 2) * A₂, A₂b, K₀] =
      -q_n * A₁ * A₂ + A₁b * K₀ + H₀ * A₂b := by
  rw [omegaTripletPairing_eq]
  ring

/-- **Appendix equivalence to out-of-plane membrane equilibrium (`main.tex:958-963`)**:
under `(H_2, K_2) = -(q_n / 2)(A_1, A_2)`, `(H_3, K_3) = (T_2 A_1, T_1 A_2)`, and
`(H_0, K_0) = (-\kappa_1 A_1, -\kappa_2 A_2)` with `A_1, A_2 \ne 0`, `H \Lambda K^T = 0` holds
if and only if `\kappa_1 T_1 + \kappa_2 T_2 + q_n = 0`. -/
theorem omegaTriplet_membrane_specialization_iff
    {A₁ A₂ κ₁ κ₂ T₁ T₂ q_n : ℝ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    κ₁ * T₁ + κ₂ * T₂ + q_n = 0 ↔
      omegaTripletPairing ![A₁, -(q_n / 2) * A₁, T₂ * A₁, -κ₁ * A₁]
        ![A₂, -(q_n / 2) * A₂, T₁ * A₂, -κ₂ * A₂] = 0 := by
  rw [omegaTriplet_membrane_specialization]
  have hid : -q_n * A₁ * A₂ + (T₂ * A₁) * (-κ₂ * A₂) + (-κ₁ * A₁) * (T₁ * A₂) =
      -(A₁ * A₂) * (κ₁ * T₁ + κ₂ * T₂ + q_n) := by ring
  rw [hid, neg_mul, neg_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (mul_ne_zero hA₁ hA₂)⟩

end Papers.arxiv_2510_19284

end
