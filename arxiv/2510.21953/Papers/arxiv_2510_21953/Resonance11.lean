module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21953.KeplerAveraging
public import Papers.arxiv_2510_21953.PotentialExpansion
public import Papers.arxiv_2510_21953.ResonantCoupling
public import Papers.arxiv_2510_21953.SpectralCriteria

/-!
# Equilibria and Linear Stability for the `(1:1, 1:1)` Keplerian Spin-Spin Resonance

Formalization of Section 5 (`\label{sec:res11}`, lines 401–667)
of Bustamante, Celletti, and Lhotka (`CNSNS_2024.tex`,
`arXiv:2510.21953`).

## Main declarations

- **Vector field and equilibria**: `Papers.arxiv_2510_21953.res11State`,
  `Papers.arxiv_2510_21953.res11Field`,
  `Papers.arxiv_2510_21953.res11ConsField`, `Papers.arxiv_2510_21953.IsRes11ConsEquilibrium`,
  `Papers.arxiv_2510_21953.IsRes11DissEquilibrium`,
  `Papers.arxiv_2510_21953.res11Field_eq_zero_iff`,
  `Papers.arxiv_2510_21953.res11ConsField_eq_zero_iff`,
  `Papers.arxiv_2510_21953.res11_consEquilibrium_pi_points`.
- **Linearization & Fréchet derivative bridge**: `Papers.arxiv_2510_21953.res11LinA₁`,
  `Papers.arxiv_2510_21953.res11LinB₁`, `Papers.arxiv_2510_21953.res11LinA₂`,
  `Papers.arxiv_2510_21953.res11LinB₂`,
  `Papers.arxiv_2510_21953.hasFDerivAt_res11Field`,
  `Papers.arxiv_2510_21953.fderiv_res11Field_eq`,
  `Papers.arxiv_2510_21953.toMatrix'_fderiv_res11Field_eq`,
  `Papers.arxiv_2510_21953.fderiv_res11ConsField_eq`,
  `Papers.arxiv_2510_21953.toMatrix'_fderiv_res11ConsField_eq`.
- **Section 5.1 Conservative Propositions**:
  `Papers.arxiv_2510_21953.res11_spinOrbit_eigenvalues_re_zero`,
  `Papers.arxiv_2510_21953.res11_spinOrbit_eigenvalues_purelyImag`,
  `Papers.arxiv_2510_21953.res11_spinOrbit_instability_witness`,
  `Papers.arxiv_2510_21953.res11_spinOrbit_instability_elliptic_witness`,
  `Papers.arxiv_2510_21953.res11_origin_det_eq`, `Papers.arxiv_2510_21953.res11_origin_det_ge`,
  `Papers.arxiv_2510_21953.res11_origin_det_pos`,
  `Papers.arxiv_2510_21953.res11_spinSpin_eigenvalues_re_zero`,
  `Papers.arxiv_2510_21953.res11_spinSpin_eigenvalues_purelyImag`,
  `Papers.arxiv_2510_21953.res11_symmetric_disc_zero_witness`,
  `Papers.arxiv_2510_21953.patroclusMenoetius_res11_conservative_witness`.
- **Section 5.2 Dissipative Proposition, Remark, and Witnesses**:
  `Papers.arxiv_2510_21953.res11_dissipative_spinOrbit_stable_at`,
  `Papers.arxiv_2510_21953.res11_dissipative_spinOrbit_stable`,
  `Papers.arxiv_2510_21953.res11_singleDissipative_boundary`,
  `Papers.arxiv_2510_21953.res11_dissipative_spinSpin_charpoly_eq`,
  `Papers.arxiv_2510_21953.patroclusMenoetius_res11_dissipative_witness`,
  `Papers.arxiv_2510_21953.patroclusMenoetius_res11_dissipative_equilibrium_witness`.

## Source correspondence

Corresponds to `CNSNS_2024.tex` (`arXiv:2510.21953`):
- Section 5 preamble (lines 401–439): `\eqref{eqall}` and `\eqref{KL}` (`coupling11`).
- Section 5.1 (`\label{cons11}`, lines 441–592): `\eqref{eq1}`/`\eqref{eqcons}`,
  `\eqref{eq:crit-conservative}`, Remark (lines 460–462), `\eqref{eqlincons}`, `\eqref{EMlin}`,
  Propositions 1–2, `\eqref{ab12}`, `\eqref{ab2}`,
  `\eqref{seceq}`, `\eqref{511bis}`, `\eqref{ab}`, and Patroclus–Menoetius (`lines 579–591`).
- Section 5.2 (`\label{diss11}`, lines 595–667): `\eqref{eq:crit-dis-1:1}`, Proposition 3
  (`\label{pro:SS}` at line 609), `\eqref{eqdiss}`, `\eqref{g12}`, Figure 1 (`lines 587–589`,
  `653–654`), and Remark (`lines 656–666`).

## Formalization Notes

- In `\eqref{511bis}` (lines 562–564), the proof asserts $\alpha^2 - 4\beta > 0$ via
  $(a_1/C_1 - b_2/C_2)^2 > 0$ and $a_2 b_1 > 0$; on `symmetricBinary` at
  $e = \sqrt{2}/5 < 1/\sqrt{11}$, all three quantities equal $0$
  (`res11_symmetric_disc_zero_witness`), though $\alpha^2 - 4\beta \ge 0$ suffices for
  Proposition 2 (`res11_spinSpin_eigenvalues_purelyImag`).
- Formalization notes: combining Section 5.2's standing condition $\bar\gamma_j \ne 0$
  (line 596) with `\eqref{g12}` ($0 \le \bar\gamma_j$) gives $0 < \bar\gamma_j$ for Proposition 3
  (as the boundary $\bar\gamma_2 = 0$ fails Hurwitz stability,
  `res11_singleDissipative_boundary`), and at $e = 0.02$ with $\bar\mu_j > 1$ the exact
  dissipative equilibrium of `\eqref{eq:crit-dis-1:1}` sits near but slightly shifted from
  `(0, 0)` (`patroclusMenoetius_res11_dissipative_equilibrium_witness`).
-/

@[expose] public section

noncomputable section

open Matrix Polynomial

namespace Papers.arxiv_2510_21953

/-! ### 1. State Coordinates, Vector Field, and Equilibrium Equations -/

/-- State vector `(φ₁, φ₂, J₁, J₂)` in `Fin 2 ⊕ Fin 2 → ℝ`. -/
def res11State (φ₁ φ₂ J₁ J₂ : ℝ) : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![φ₁, φ₂] ![J₁, J₂]
/-- Definitional expansion of `res11State`. -/
theorem res11State_def (φ₁ φ₂ J₁ J₂ : ℝ) :
    res11State φ₁ φ₂ J₁ J₂ = Sum.elim ![φ₁, φ₂] ![J₁, J₂] := rfl
/-- Coordinate `Sum.inl 0` (`φ₁`) of `res11State`. -/
@[simp] theorem res11State_inl_zero (φ₁ φ₂ J₁ J₂ : ℝ) : res11State φ₁ φ₂ J₁ J₂ (.inl 0) = φ₁ := rfl
/-- Coordinate `Sum.inl 1` (`φ₂`) of `res11State`. -/
@[simp] theorem res11State_inl_one (φ₁ φ₂ J₁ J₂ : ℝ) : res11State φ₁ φ₂ J₁ J₂ (.inl 1) = φ₂ := rfl
/-- Coordinate `Sum.inr 0` (`J₁`) of `res11State`. -/
@[simp] theorem res11State_inr_zero (φ₁ φ₂ J₁ J₂ : ℝ) : res11State φ₁ φ₂ J₁ J₂ (.inr 0) = J₁ := rfl
/-- Coordinate `Sum.inr 1` (`J₂`) of `res11State`. -/
@[simp] theorem res11State_inr_one (φ₁ φ₂ J₁ J₂ : ℝ) : res11State φ₁ φ₂ J₁ J₂ (.inr 1) = J₂ := rfl
/-- Reconstruction of any vector `x : Fin 2 ⊕ Fin 2 → ℝ` as `res11State`. -/
theorem res11State_eta (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res11State (x (Sum.inl 0)) (x (Sum.inl 1)) (x (Sum.inr 0)) (x (Sum.inr 1)) = x := by
  ext (i | i) <;> fin_cases i <;> rfl

/-- First-order averaged vector field on `Fin 2 ⊕ Fin 2 → ℝ` (`\eqref{eqall}`). -/
def res11Field (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    Fin 2 ⊕ Fin 2 → ℝ :=
  let C := coupling11 P G a e; Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
    ![-C.torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) - γ₁ * (x (Sum.inr 0) / P.C₁ + 1 - μ₁),
      -C.torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) - γ₂ * (x (Sum.inr 1) / P.C₂ + 1 - μ₂)]
/-- Definitional expansion of `res11Field`. -/
theorem res11Field_def (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ x =
      Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
        ![-(coupling11 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
            γ₁ * (x (Sum.inr 0) / P.C₁ + 1 - μ₁),
          -(coupling11 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
            γ₂ * (x (Sum.inr 1) / P.C₂ + 1 - μ₂)] := rfl
/-- Coordinate `Sum.inl 0` ($\dot\varphi_1$) of `res11Field`. -/
@[simp] theorem res11Field_inl_zero (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ x (Sum.inl 0) =
      2 / P.C₁ * x (Sum.inr 0) := rfl
/-- Coordinate `Sum.inl 1` ($\dot\varphi_2$) of `res11Field`. -/
@[simp] theorem res11Field_inl_one (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ x (Sum.inl 1) =
      2 / P.C₂ * x (Sum.inr 1) := rfl
/-- Coordinate `Sum.inr 0` ($\dot J_1$) of `res11Field`. -/
@[simp] theorem res11Field_inr_zero (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ x (Sum.inr 0) =
      -(coupling11 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
        γ₁ * (x (Sum.inr 0) / P.C₁ + 1 - μ₁) := rfl
/-- Coordinate `Sum.inr 1` ($\dot J_2$) of `res11Field`. -/
@[simp] theorem res11Field_inr_one (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ x (Sum.inr 1) =
      -(coupling11 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
        γ₂ * (x (Sum.inr 1) / P.C₂ + 1 - μ₂) := rfl

/-- Conservative `(1:1, 1:1)` averaged vector field (`\eqref{eq1}`, `\eqref{eqcons}`). -/
def res11ConsField (P : BinaryEllipsoids) (G a e χ : ℝ) :
    (Fin 2 ⊕ Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ) := res11Field P G a e χ 0 0 0 0
/-- Definitional expansion of `res11ConsField`. -/
theorem res11ConsField_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res11ConsField P G a e χ = res11Field P G a e χ 0 0 0 0 := rfl
/-- Pointwise evaluation of `res11ConsField`. -/
@[simp] theorem res11ConsField_apply (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11ConsField P G a e χ x = res11Field P G a e χ 0 0 0 0 x := rfl
/-- Coordinate `Sum.inr 0` ($\dot J_1$) of `res11ConsField`. -/
@[simp] theorem res11ConsField_inr_zero (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11ConsField P G a e χ x (Sum.inr 0) =
      -(coupling11 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) := by simp
/-- Coordinate `Sum.inr 1` ($\dot J_2$) of `res11ConsField`. -/
@[simp] theorem res11ConsField_inr_one (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11ConsField P G a e χ x (Sum.inr 1) =
      -(coupling11 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) := by simp

/-- Conservative `(1:1, 1:1)` equilibrium angle condition (`\eqref{eq:crit-conservative}`). -/
def IsRes11ConsEquilibrium (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) : Prop :=
  (coupling11 P G a e).torque₁ χ φ₁ φ₂ = 0 ∧ (coupling11 P G a e).torque₂ χ φ₁ φ₂ = 0
/-- Definitional expansion of `IsRes11ConsEquilibrium`. -/
theorem isRes11ConsEquilibrium_def (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    IsRes11ConsEquilibrium P G a e χ φ₁ φ₂ = ((coupling11 P G a e).torque₁ χ φ₁ φ₂ = 0 ∧
      (coupling11 P G a e).torque₂ χ φ₁ φ₂ = 0) := rfl
/-- Equational characterization of `IsRes11ConsEquilibrium`. -/
@[simp, grind =] theorem isRes11ConsEquilibrium_iff (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    IsRes11ConsEquilibrium P G a e χ φ₁ φ₂ ↔ (coupling11 P G a e).torque₁ χ φ₁ φ₂ = 0 ∧
      (coupling11 P G a e).torque₂ χ φ₁ φ₂ = 0 := Iff.rfl

/-- Dissipative `(1:1, 1:1)` equilibrium angle condition (`\eqref{eq:crit-dis-1:1}`). -/
def IsRes11DissEquilibrium (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ φ₁ φ₂ : ℝ) : Prop :=
  (coupling11 P G a e).torque₁ χ φ₁ φ₂ + γ₁ * (1 - μ₁) = 0 ∧
    (coupling11 P G a e).torque₂ χ φ₁ φ₂ + γ₂ * (1 - μ₂) = 0
/-- Definitional expansion of `IsRes11DissEquilibrium`. -/
theorem isRes11DissEquilibrium_def (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ φ₁ φ₂ : ℝ) :
    IsRes11DissEquilibrium P G a e χ γ₁ γ₂ μ₁ μ₂ φ₁ φ₂ =
      ((coupling11 P G a e).torque₁ χ φ₁ φ₂ + γ₁ * (1 - μ₁) = 0 ∧
        (coupling11 P G a e).torque₂ χ φ₁ φ₂ + γ₂ * (1 - μ₂) = 0) := rfl
/-- Equational characterization of `IsRes11DissEquilibrium`. -/
@[simp, grind =] theorem isRes11DissEquilibrium_iff (P : BinaryEllipsoids)
    (G a e χ γ₁ γ₂ μ₁ μ₂ φ₁ φ₂ : ℝ) : IsRes11DissEquilibrium P G a e χ γ₁ γ₂ μ₁ μ₂ φ₁ φ₂ ↔
      (coupling11 P G a e).torque₁ χ φ₁ φ₂ + γ₁ * (1 - μ₁) = 0 ∧
        (coupling11 P G a e).torque₂ χ φ₁ φ₂ + γ₂ * (1 - μ₂) = 0 := Iff.rfl
/-- At zero damping `γ₁ = γ₂ = 0`, `IsRes11DissEquilibrium` coincides with
`IsRes11ConsEquilibrium`. -/
theorem isRes11DissEquilibrium_zero_damping (P : BinaryEllipsoids)
    (G a e χ μ₁ μ₂ φ₁ φ₂ : ℝ) : IsRes11DissEquilibrium P G a e χ 0 0 μ₁ μ₂ φ₁ φ₂ ↔
      IsRes11ConsEquilibrium P G a e χ φ₁ φ₂ := by
  simp [isRes11DissEquilibrium_iff, isRes11ConsEquilibrium_iff]

/-- Equivalence between zeros of `res11Field` and `(J₁ = 0, J₂ = 0)` together with
`IsRes11DissEquilibrium`. -/
theorem res11Field_eq_zero_iff (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ x = 0 ↔
      x (Sum.inr 0) = 0 ∧ x (Sum.inr 1) = 0 ∧
        IsRes11DissEquilibrium P G a e χ γ₁ γ₂ μ₁ μ₂ (x (Sum.inl 0)) (x (Sum.inl 1)) := by
  have hc1 := div_ne_zero two_ne_zero P.C₁_pos.ne'
  have hc2 := div_ne_zero two_ne_zero P.C₂_pos.ne'
  constructor
  · intro h
    have h0 : x (Sum.inr 0) = 0 := by simpa [hc1] using congrFun h (Sum.inl 0)
    have h1 : x (Sum.inr 1) = 0 := by simpa [hc2] using congrFun h (Sum.inl 1)
    have hj0 := congrFun h (Sum.inr 0); have hj1 := congrFun h (Sum.inr 1)
    simp only [Pi.zero_apply, res11Field_inr_zero, res11Field_inr_one, h0, h1, zero_div,
      zero_add] at hj0 hj1
    exact ⟨h0, h1, by rw [isRes11DissEquilibrium_iff]; exact ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h0, h1, heq⟩; rw [isRes11DissEquilibrium_iff] at heq
    ext (i | i) <;> fin_cases i <;> [simp [h0]; simp [h1];
      (simp [h0]; linarith [heq.1]); (simp [h1]; linarith [heq.2])]
/-- Specialization of `res11Field_eq_zero_iff` at `res11State φ₁ φ₂ 0 0`. -/
@[simp] theorem res11Field_state_zero_eq_zero_iff (P : BinaryEllipsoids)
    (G a e χ γ₁ γ₂ μ₁ μ₂ φ₁ φ₂ : ℝ) :
    res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ (res11State φ₁ φ₂ 0 0) = 0 ↔
      IsRes11DissEquilibrium P G a e χ γ₁ γ₂ μ₁ μ₂ φ₁ φ₂ := by rw [res11Field_eq_zero_iff]; simp
/-- Equivalence between zeros of `res11ConsField` and `(J₁ = 0, J₂ = 0)` together with
`IsRes11ConsEquilibrium`. -/
theorem res11ConsField_eq_zero_iff (P : BinaryEllipsoids) (G a e χ : ℝ) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res11ConsField P G a e χ x = 0 ↔ x (Sum.inr 0) = 0 ∧ x (Sum.inr 1) = 0 ∧
      IsRes11ConsEquilibrium P G a e χ (x (Sum.inl 0)) (x (Sum.inl 1)) := by
  rw [res11ConsField_def, res11Field_eq_zero_iff, isRes11DissEquilibrium_zero_damping]
/-- Specialization of `res11ConsField_eq_zero_iff` at `res11State φ₁ φ₂ 0 0`. -/
theorem res11ConsField_state_zero_eq_zero_iff (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    res11ConsField P G a e χ (res11State φ₁ φ₂ 0 0) = 0 ↔
      IsRes11ConsEquilibrium P G a e χ φ₁ φ₂ := by rw [res11ConsField_eq_zero_iff]; simp

/-- **Conservative equilibrium Remark** (lines 460–462): `(0, 0)`, `(0, π)`, `(π, 0)`, and `(π, π)`
satisfy `IsRes11ConsEquilibrium` for all `P, G, a, e, χ`. -/
theorem res11_consEquilibrium_pi_points (P : BinaryEllipsoids) (G a e χ : ℝ) :
    IsRes11ConsEquilibrium P G a e χ 0 0 ∧ IsRes11ConsEquilibrium P G a e χ 0 Real.pi ∧
      IsRes11ConsEquilibrium P G a e χ Real.pi 0 ∧
      IsRes11ConsEquilibrium P G a e χ Real.pi Real.pi := by
  have hnpi : Real.sin (-Real.pi) = 0 := by simp [Real.sin_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [IsRes11ConsEquilibrium, ResonantCoupling.torque₁_def, ResonantCoupling.torque₂_def,
      show (0 : ℝ) + Real.pi = Real.pi by ring, show (0 : ℝ) - Real.pi = -Real.pi by ring,
      show Real.pi + (0 : ℝ) = Real.pi by ring, show Real.pi - (0 : ℝ) = Real.pi by ring,
      show Real.pi + Real.pi = 2 * Real.pi by ring, Real.sin_zero, Real.sin_pi, Real.sin_two_pi,
      hnpi]
/-- Vanishing of `res11ConsField` at `(0, 0, 0, 0)`, `(0, π, 0, 0)`, `(π, 0, 0, 0)`, and
`(π, π, 0, 0)` for all `P, G, a, e, χ`. -/
theorem res11ConsField_pi_points_eq_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res11ConsField P G a e χ (res11State 0 0 0 0) = 0 ∧
      res11ConsField P G a e χ (res11State 0 Real.pi 0 0) = 0 ∧
      res11ConsField P G a e χ (res11State Real.pi 0 0 0) = 0 ∧
      res11ConsField P G a e χ (res11State Real.pi Real.pi 0 0) = 0 := by
  simpa using res11_consEquilibrium_pi_points P G a e χ

/-! ### 2. Linearization Coefficients and Fréchet Derivative Bridge -/

/-- Equilibrium linearization coefficient `a₁` at `(φ₁, φ₂)` (`\eqref{eqlincons}`, `\eqref{ab}`). -/
def res11LinA₁ (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) : ℝ :=
  let C := coupling11 P G a e; -((C.K₁ + χ * C.K₂) * Real.cos φ₁ +
    2 * χ * C.K₃ * Real.cos (2 * φ₁) + χ * C.K₄ * Real.cos (φ₁ + φ₂) +
    χ * C.K₅ * Real.cos (φ₁ - φ₂))
/-- Equilibrium linearization coefficient `b₁` at `(φ₁, φ₂)` (`\eqref{eqlincons}`, `\eqref{ab}`). -/
def res11LinB₁ (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) : ℝ :=
  let C := coupling11 P G a e; -χ * (C.K₄ * Real.cos (φ₁ + φ₂) - C.K₅ * Real.cos (φ₁ - φ₂))
/-- Equilibrium linearization coefficient `a₂` at `(φ₁, φ₂)` (`\eqref{eqlincons}`, `\eqref{ab}`). -/
def res11LinA₂ (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) : ℝ :=
  let C := coupling11 P G a e; -χ * (C.L₄ * Real.cos (φ₁ + φ₂) - C.L₅ * Real.cos (φ₁ - φ₂))
/-- Equilibrium linearization coefficient `b₂` at `(φ₁, φ₂)` (`\eqref{eqlincons}`, `\eqref{ab}`). -/
def res11LinB₂ (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) : ℝ :=
  let C := coupling11 P G a e; -((C.L₁ + χ * C.L₂) * Real.cos φ₂ +
    2 * χ * C.L₃ * Real.cos (2 * φ₂) + χ * C.L₄ * Real.cos (φ₁ + φ₂) +
    χ * C.L₅ * Real.cos (φ₁ - φ₂))
/-- Definitional expansion of `res11LinA₁`. -/
theorem res11LinA₁_def (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    res11LinA₁ P G a e χ φ₁ φ₂ = -(((coupling11 P G a e).K₁ + χ * (coupling11 P G a e).K₂) *
      Real.cos φ₁ + 2 * χ * (coupling11 P G a e).K₃ * Real.cos (2 * φ₁) +
      χ * (coupling11 P G a e).K₄ * Real.cos (φ₁ + φ₂) +
      χ * (coupling11 P G a e).K₅ * Real.cos (φ₁ - φ₂)) := rfl
/-- Definitional expansion of `res11LinB₁`. -/
theorem res11LinB₁_def (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    res11LinB₁ P G a e χ φ₁ φ₂ = -χ * ((coupling11 P G a e).K₄ * Real.cos (φ₁ + φ₂) -
      (coupling11 P G a e).K₅ * Real.cos (φ₁ - φ₂)) := rfl
/-- Definitional expansion of `res11LinA₂`. -/
theorem res11LinA₂_def (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    res11LinA₂ P G a e χ φ₁ φ₂ = -χ * ((coupling11 P G a e).L₄ * Real.cos (φ₁ + φ₂) -
      (coupling11 P G a e).L₅ * Real.cos (φ₁ - φ₂)) := rfl
/-- Definitional expansion of `res11LinB₂`. -/
theorem res11LinB₂_def (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    res11LinB₂ P G a e χ φ₁ φ₂ = -(((coupling11 P G a e).L₁ + χ * (coupling11 P G a e).L₂) *
      Real.cos φ₂ + 2 * χ * (coupling11 P G a e).L₃ * Real.cos (2 * φ₂) +
      χ * (coupling11 P G a e).L₄ * Real.cos (φ₁ + φ₂) +
      χ * (coupling11 P G a e).L₅ * Real.cos (φ₁ - φ₂)) := rfl
/-- Symmetry `a₂ = b₁` of the off-diagonal linearization entries (`L₄ = K₄`, `L₅ = K₅`). -/
theorem res11LinA₂_eq_res11LinB₁ (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ) :
    res11LinA₂ P G a e χ φ₁ φ₂ = res11LinB₁ P G a e χ φ₁ φ₂ := by
  rw [res11LinA₂_def, res11LinB₁_def, coupling11_L₄, coupling11_K₄, coupling11_L₅, coupling11_K₅]
/-- Uncoupled (`χ = 0`) simplification of `res11LinA₁`. -/
@[simp] theorem res11LinA₁_chi_zero (P : BinaryEllipsoids) (G a e φ₁ φ₂ : ℝ) :
    res11LinA₁ P G a e 0 φ₁ φ₂ = -(coupling11 P G a e).K₁ * Real.cos φ₁ := by
  rw [res11LinA₁_def]; ring
/-- Uncoupled (`χ = 0`) vanishing of `res11LinB₁`. -/
@[simp] theorem res11LinB₁_chi_zero (P : BinaryEllipsoids) (G a e φ₁ φ₂ : ℝ) :
    res11LinB₁ P G a e 0 φ₁ φ₂ = 0 := by rw [res11LinB₁_def]; ring
/-- Uncoupled (`χ = 0`) vanishing of `res11LinA₂`. -/
@[simp] theorem res11LinA₂_chi_zero (P : BinaryEllipsoids) (G a e φ₁ φ₂ : ℝ) :
    res11LinA₂ P G a e 0 φ₁ φ₂ = 0 := by rw [res11LinA₂_def]; ring
/-- Uncoupled (`χ = 0`) simplification of `res11LinB₂`. -/
@[simp] theorem res11LinB₂_chi_zero (P : BinaryEllipsoids) (G a e φ₁ φ₂ : ℝ) :
    res11LinB₂ P G a e 0 φ₁ φ₂ = -(coupling11 P G a e).L₁ * Real.cos φ₂ := by
  rw [res11LinB₂_def]; ring
/-- Coupled (`χ = 1`) linearization formulas matching `\eqref{ab}` (lines 574–577). -/
theorem res11Lin_chi_one (P : BinaryEllipsoids) (G a e φ₁ φ₂ : ℝ) :
    let C := coupling11 P G a e
    res11LinA₁ P G a e 1 φ₁ φ₂ = -((C.K₁ + C.K₂) * Real.cos φ₁ + 2 * C.K₃ * Real.cos (2 * φ₁) +
        C.K₄ * Real.cos (φ₁ + φ₂) + C.K₅ * Real.cos (φ₁ - φ₂)) ∧
      res11LinB₁ P G a e 1 φ₁ φ₂ = -(C.K₄ * Real.cos (φ₁ + φ₂) - C.K₅ * Real.cos (φ₁ - φ₂)) ∧
      res11LinA₂ P G a e 1 φ₁ φ₂ = -(C.L₄ * Real.cos (φ₁ + φ₂) - C.L₅ * Real.cos (φ₁ - φ₂)) ∧
      res11LinB₂ P G a e 1 φ₁ φ₂ = -((C.L₁ + C.L₂) * Real.cos φ₂ + 2 * C.L₃ * Real.cos (2 * φ₂) +
        C.L₄ * Real.cos (φ₁ + φ₂) + C.L₅ * Real.cos (φ₁ - φ₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [res11LinA₁_def]; rw [res11LinB₁_def];
    rw [res11LinA₂_def]; rw [res11LinB₂_def]] <;> ring
/-- Origin (`(0, 0)`) coupled (`χ = 1`) linearization coefficients (`\eqref{ab12}`). -/
theorem res11Lin_zero_zero_chi_one (P : BinaryEllipsoids) (G a e : ℝ) :
    let C := coupling11 P G a e
    res11LinA₁ P G a e 1 0 0 = -(C.K₁ + C.K₂ + 2 * C.K₃ + C.K₄ + C.K₅) ∧
      res11LinB₁ P G a e 1 0 0 = -(C.K₄ - C.K₅) ∧ res11LinA₂ P G a e 1 0 0 = -(C.L₄ - C.L₅) ∧
      res11LinB₂ P G a e 1 0 0 = -(C.L₁ + C.L₂ + 2 * C.L₃ + C.L₄ + C.L₅) := by
  simpa [Real.cos_zero] using res11Lin_chi_one P G a e 0 0

private lemma hasFDerivAt_sin_linear (c k₁ k₂ : ℝ) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    HasFDerivAt
      (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ c * Real.sin (k₁ * y (Sum.inl 0) + k₂ * y (Sum.inl 1)))
      ((c * k₁ * Real.cos (k₁ * x (Sum.inl 0) + k₂ * x (Sum.inl 1))) •
          ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0) +
        (c * k₂ * Real.cos (k₁ * x (Sum.inl 0) + k₂ * x (Sum.inl 1))) •
          ContinuousLinearMap.proj (R := ℝ) (Sum.inl 1)) x := by
  have hp0 : HasFDerivAt (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ k₁ * y (Sum.inl 0))
      (k₁ • ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0)) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0)).hasFDerivAt (x := x).const_mul k₁)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hp1 : HasFDerivAt (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ k₂ * y (Sum.inl 1))
      (k₂ • ContinuousLinearMap.proj (R := ℝ) (Sum.inl 1)) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (Sum.inl 1)).hasFDerivAt (x := x).const_mul k₂)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsin := Real.hasDerivAt_sin (k₁ * x (Sum.inl 0) + k₂ * x (Sum.inl 1))
  refine ((hsin.comp_hasFDerivAt x (hp0.fun_add hp1)).const_mul c).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_damping (γ C μ : ℝ) (j : Fin 2) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ -(γ * (y (Sum.inr j) / C + 1 - μ)))
      ((-(γ / C)) • ContinuousLinearMap.proj (R := ℝ) (Sum.inr j)) x := by
  refine (((ContinuousLinearMap.proj (R := ℝ) (Sum.inr j)).hasFDerivAt (x := x).const_mul
    (-(γ / C))).sub_const (γ * (1 - μ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [ContinuousLinearMap.proj_apply]; ring)

private lemma dissipativeSpinSpinMatrix_mulVec_inr (C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ)
    (v : Fin 2 ⊕ Fin 2 → ℝ) :
    (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ *ᵥ v) (Sum.inr 0) =
        a₁ * v (Sum.inl 0) + b₁ * v (Sum.inl 1) - (γ₁ / C₁) * v (Sum.inr 0) ∧
      (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ *ᵥ v) (Sum.inr 1) =
        a₂ * v (Sum.inl 0) + b₂ * v (Sum.inl 1) - (γ₂ / C₂) * v (Sum.inr 1) := by
  constructor <;>
  · rw [dissipativeSpinSpinMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma hasFDerivAt_res11Field_inr (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) (j : Fin 2) :
    HasFDerivAt (fun y ↦ res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ y (Sum.inr j))
      ((ContinuousLinearMap.proj (R := ℝ) (Sum.inr j)).comp
        (Matrix.toLin' (dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂
          (res11LinA₁ P G a e χ (x (Sum.inl 0)) (x (Sum.inl 1)))
          (res11LinB₁ P G a e χ (x (Sum.inl 0)) (x (Sum.inl 1)))
          (res11LinA₂ P G a e χ (x (Sum.inl 0)) (x (Sum.inl 1)))
          (res11LinB₂ P G a e χ (x (Sum.inl 0)) (x (Sum.inl 1))))).toContinuousLinearMap) x := by
  let C := coupling11 P G a e
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have hsum := ((((hasFDerivAt_sin_linear (-(C.K₁ + χ * C.K₂)) 1 0 x).fun_add
        (hasFDerivAt_sin_linear (-(χ * C.K₃)) 2 0 x)).fun_add
        (hasFDerivAt_sin_linear (-(χ * C.K₄)) 1 1 x)).fun_add
        (hasFDerivAt_sin_linear (-(χ * C.K₅)) 1 (-1) x)).fun_add
        (hasFDerivAt_damping γ₁ P.C₁ μ₁ 0 x)
    have hfun : (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ y (Sum.inr 0)) =
        fun y ↦ -(C.K₁ + χ * C.K₂) * Real.sin (1 * y (Sum.inl 0) + 0 * y (Sum.inl 1)) +
          -(χ * C.K₃) * Real.sin (2 * y (Sum.inl 0) + 0 * y (Sum.inl 1)) +
          -(χ * C.K₄) * Real.sin (1 * y (Sum.inl 0) + 1 * y (Sum.inl 1)) +
          -(χ * C.K₅) * Real.sin (1 * y (Sum.inl 0) + -1 * y (Sum.inl 1)) +
          -(γ₁ * (y (Sum.inr 0) / P.C₁ + 1 - μ₁)) := by
      ext y; simp only [res11Field_inr_zero, ResonantCoupling.torque₁_def, one_mul, zero_mul,
        add_zero, neg_mul, ← sub_eq_add_neg]; ring
    rw [hfun]; refine hsum.congr_fderiv ?_; ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      smul_eq_mul, one_mul, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
    rw [(dissipativeSpinSpinMatrix_mulVec_inr _ _ _ _ _ _ _ _ v).1, res11LinA₁_def,
      res11LinB₁_def]; ring
  · have hsum := ((((hasFDerivAt_sin_linear (-(C.L₁ + χ * C.L₂)) 0 1 x).fun_add
        (hasFDerivAt_sin_linear (-(χ * C.L₃)) 0 2 x)).fun_add
        (hasFDerivAt_sin_linear (-(χ * C.L₄)) 1 1 x)).fun_add
        (hasFDerivAt_sin_linear (χ * C.L₅) 1 (-1) x)).fun_add
        (hasFDerivAt_damping γ₂ P.C₂ μ₂ 1 x)
    have hfun : (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ y (Sum.inr 1)) =
        fun y ↦ -(C.L₁ + χ * C.L₂) * Real.sin (0 * y (Sum.inl 0) + 1 * y (Sum.inl 1)) +
          -(χ * C.L₃) * Real.sin (0 * y (Sum.inl 0) + 2 * y (Sum.inl 1)) +
          -(χ * C.L₄) * Real.sin (1 * y (Sum.inl 0) + 1 * y (Sum.inl 1)) +
          (χ * C.L₅) * Real.sin (1 * y (Sum.inl 0) + -1 * y (Sum.inl 1)) +
          -(γ₂ * (y (Sum.inr 1) / P.C₂ + 1 - μ₂)) := by
      ext y; simp only [res11Field_inr_one, ResonantCoupling.torque₂_def, one_mul, zero_mul,
        zero_add, neg_mul, ← sub_eq_add_neg]; ring
    rw [hfun]; refine hsum.congr_fderiv ?_; ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      smul_eq_mul, one_mul, zero_mul, zero_add, neg_mul, ← sub_eq_add_neg]
    rw [(dissipativeSpinSpinMatrix_mulVec_inr _ _ _ _ _ _ _ _ v).2, res11LinA₂_def,
      res11LinB₂_def]; ring

/-- **Fréchet derivative of `res11Field`**: at every point `x : Fin 2 ⊕ Fin 2 → ℝ`, the
averaged `(1:1, 1:1)` vector field has exact Fréchet derivative equal to the linear map of
`dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ a₁ b₁ a₂ b₂` (`\eqref{eqdiss}`). -/
theorem hasFDerivAt_res11Field (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    let φ₁ := x (Sum.inl 0); let φ₂ := x (Sum.inl 1)
    HasFDerivAt (res11Field P G a e χ γ₁ γ₂ μ₁ μ₂)
      (Matrix.toLin' (dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ (res11LinA₁ P G a e χ φ₁ φ₂)
        (res11LinB₁ P G a e χ φ₁ φ₂) (res11LinA₂ P G a e χ φ₁ φ₂)
        (res11LinB₂ P G a e χ φ₁ φ₂))).toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']; rintro (i | i)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine (((ContinuousLinearMap.proj (R := ℝ) (Sum.inr 0)).hasFDerivAt (x := x)).const_mul
        (2 / P.C₁)).congr_fderiv (by ext v; simp [ContinuousLinearMap.proj_apply,
        Matrix.toLin'_apply, dissipativeSpinSpinMatrix_def, Matrix.fromBlocks_mulVec,
        Matrix.mulVec_diagonal, smul_eq_mul])
    · refine (((ContinuousLinearMap.proj (R := ℝ) (Sum.inr 1)).hasFDerivAt (x := x)).const_mul
        (2 / P.C₂)).congr_fderiv (by ext v; simp [ContinuousLinearMap.proj_apply,
        Matrix.toLin'_apply, dissipativeSpinSpinMatrix_def, Matrix.fromBlocks_mulVec,
        Matrix.mulVec_diagonal, smul_eq_mul])
  · exact hasFDerivAt_res11Field_inr P G a e χ γ₁ γ₂ μ₁ μ₂ x i
/-- Exact `fderiv` evaluation of `res11Field` at any point `x : Fin 2 ⊕ Fin 2 → ℝ`. -/
theorem fderiv_res11Field_eq (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    let φ₁ := x (Sum.inl 0); let φ₂ := x (Sum.inl 1)
    fderiv ℝ (res11Field P G a e χ γ₁ γ₂ μ₁ μ₂) x =
      (Matrix.toLin' (dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ (res11LinA₁ P G a e χ φ₁ φ₂)
        (res11LinB₁ P G a e χ φ₁ φ₂) (res11LinA₂ P G a e χ φ₁ φ₂)
        (res11LinB₂ P G a e χ φ₁ φ₂))).toContinuousLinearMap :=
  (hasFDerivAt_res11Field P G a e χ γ₁ γ₂ μ₁ μ₂ x).fderiv
/-- Exact Jacobian matrix of `res11Field` at any point `x : Fin 2 ⊕ Fin 2 → ℝ`. -/
theorem toMatrix'_fderiv_res11Field_eq (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    let φ₁ := x (Sum.inl 0); let φ₂ := x (Sum.inl 1)
    LinearMap.toMatrix' (fderiv ℝ (res11Field P G a e χ γ₁ γ₂ μ₁ μ₂) x).toLinearMap =
      dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ (res11LinA₁ P G a e χ φ₁ φ₂)
        (res11LinB₁ P G a e χ φ₁ φ₂) (res11LinA₂ P G a e χ φ₁ φ₂) (res11LinB₂ P G a e χ φ₁ φ₂) := by
  dsimp only
  rw [fderiv_res11Field_eq, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']
/-- Fréchet derivative of `res11ConsField` at `x` (`\eqref{eqlincons}`, `\eqref{EMlin}`). -/
theorem hasFDerivAt_res11ConsField (P : BinaryEllipsoids) (G a e χ : ℝ) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    let φ₁ := x (Sum.inl 0); let φ₂ := x (Sum.inl 1)
    HasFDerivAt (res11ConsField P G a e χ)
      (Matrix.toLin' (conservativeSpinSpinMatrix P.C₁ P.C₂ (res11LinA₁ P G a e χ φ₁ φ₂)
        (res11LinB₁ P G a e χ φ₁ φ₂) (res11LinA₂ P G a e χ φ₁ φ₂)
        (res11LinB₂ P G a e χ φ₁ φ₂))).toContinuousLinearMap x := by
  dsimp only; rw [res11ConsField_def, ← dissipativeSpinSpinMatrix_zero_damping]
  exact hasFDerivAt_res11Field P G a e χ 0 0 0 0 x
/-- Exact `fderiv` evaluation of `res11ConsField` at `x` (`\eqref{eqlincons}`, `\eqref{EMlin}`). -/
theorem fderiv_res11ConsField_eq (P : BinaryEllipsoids) (G a e χ : ℝ) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    let φ₁ := x (Sum.inl 0); let φ₂ := x (Sum.inl 1)
    fderiv ℝ (res11ConsField P G a e χ) x =
      (Matrix.toLin' (conservativeSpinSpinMatrix P.C₁ P.C₂ (res11LinA₁ P G a e χ φ₁ φ₂)
        (res11LinB₁ P G a e χ φ₁ φ₂) (res11LinA₂ P G a e χ φ₁ φ₂)
        (res11LinB₂ P G a e χ φ₁ φ₂))).toContinuousLinearMap :=
  (hasFDerivAt_res11ConsField P G a e χ x).fderiv
/-- Exact Jacobian matrix of `res11ConsField` at any point `x : Fin 2 ⊕ Fin 2 → ℝ`. -/
theorem toMatrix'_fderiv_res11ConsField_eq (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    let φ₁ := x (Sum.inl 0); let φ₂ := x (Sum.inl 1)
    LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e χ) x).toLinearMap =
      conservativeSpinSpinMatrix P.C₁ P.C₂ (res11LinA₁ P G a e χ φ₁ φ₂)
        (res11LinB₁ P G a e χ φ₁ φ₂) (res11LinA₂ P G a e χ φ₁ φ₂) (res11LinB₂ P G a e χ φ₁ φ₂) := by
  dsimp only
  rw [fderiv_res11ConsField_eq, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']

/-! ### 3. Section 5.1 Conservative Stability Propositions -/

private lemma sq_lt_of_nonneg_of_lt_sqrt {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hlt : e < Real.sqrt r) : e ^ 2 < r := by
  calc e ^ 2 < (Real.sqrt r) ^ 2 := by nlinarith [Real.sqrt_nonneg r]
    _ = r := Real.sq_sqrt hr

private lemma coupling11_K₁_L₁_nonneg {P : BinaryEllipsoids} {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < Real.sqrt (2 / 5)) :
    0 ≤ (coupling11 P G a e).K₁ ∧ 0 ≤ (coupling11 P G a e).L₁ := by
  have h1 : 0 < 1 - 5 / 2 * e ^ 2 := by linarith [sq_lt_of_nonneg_of_lt_sqrt he0 (by norm_num) he]
  have hM₁ := P.M₁_pos.le; have hM₂ := P.M₂_pos.le
  have hd₁ := P.d₁_nonneg; have hd₂ := P.d₂_nonneg
  rw [coupling11_K₁, coupling11_L₁]; exact ⟨by positivity, by positivity⟩

/-- **Proposition 1 (weak form, lines 503–518)**: for `0 < G`, `0 < a`, and
`0 ≤ e < √(2/5)`, every complex eigenvalue `μ` of the `fderiv` matrix of `res11ConsField P G a e 0`
at `(0, 0, 0, 0)` has `μ.re = 0`. -/
theorem res11_spinOrbit_eigenvalues_re_zero (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < Real.sqrt (2 / 5)) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 0)
      (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ.re = 0 := by
  rw [toMatrix'_fderiv_res11ConsField_eq] at hμ
  simp only [res11State_inl_zero, res11State_inl_one, res11LinA₁_chi_zero, res11LinB₁_chi_zero,
    res11LinA₂_chi_zero, res11LinB₂_chi_zero, Real.cos_zero, mul_one] at hμ
  obtain ⟨hK₁, hL₁⟩ := coupling11_K₁_L₁_nonneg hG ha he0 he
  exact re_eq_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled P.C₁_pos P.C₂_pos
    (neg_nonpos.mpr hK₁) (neg_nonpos.mpr hL₁) hμ

/-- **Proposition 1 (strict triaxial form, lines 503–518)**: for `0 < G`,
`0 < a`, `0 ≤ e < √(2/5)`, and strictly triaxial ellipsoids, every complex eigenvalue `μ` of the
`fderiv` matrix of `res11ConsField P G a e 0` at `(0, 0, 0, 0)` has `μ.re = 0 ∧ μ.im ≠ 0`. -/
theorem res11_spinOrbit_eigenvalues_purelyImag (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < Real.sqrt (2 / 5))
    (hp₁ : P.primary.IsStrictlyTriaxial) (hp₂ : P.secondary.IsStrictlyTriaxial) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 0)
      (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 ∧ μ.im ≠ 0 := by
  rw [toMatrix'_fderiv_res11ConsField_eq] at hμ
  simp only [res11State_inl_zero, res11State_inl_one, res11LinA₁_chi_zero, res11LinB₁_chi_zero,
    res11LinA₂_chi_zero, res11LinB₂_chi_zero, Real.cos_zero, mul_one] at hμ
  have hd₁ : 0 < P.d₁ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp hp₁
  have hd₂ : 0 < P.d₂ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp hp₂
  obtain ⟨hK₁, hL₁⟩ := (coupling11_pos_of_lt_sqrt (e := e) hd₁ hd₂ hG ha he0).1 he
  exact re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled P.C₁_pos P.C₂_pos
    (neg_lt_zero.mpr hK₁) (neg_lt_zero.mpr hL₁) hμ

/-- **Sharpness of Proposition 1**: for `0 < G`, `0 < a`, `√(2/5) < e` (in
particular across `√(2/5) < e < 1`), and strictly triaxial primary, the `fderiv` matrix of
`res11ConsField P G a e 0` at `(0, 0, 0, 0)` admits an eigenvalue `μ` with `0 < μ.re`. -/
theorem res11_spinOrbit_instability_witness (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he : Real.sqrt (2 / 5) < e)
    (hp₁ : P.primary.IsStrictlyTriaxial) :
    ∃ μ : ℂ, 0 < μ.re ∧ ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 0)
      (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  have hd₁ : 0 < P.d₁ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp hp₁
  have hsq : 2 / 5 < e ^ 2 := by
    have hs : (0 : ℝ) < Real.sqrt (2 / 5) := Real.sqrt_pos.mpr (by norm_num)
    calc (2 / 5 : ℝ) = Real.sqrt (2 / 5) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < e ^ 2 := by nlinarith
  have hK₁_neg : (coupling11 P G a e).K₁ < 0 := by
    rw [coupling11_K₁]; have hM₂ := P.M₂_pos
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  obtain ⟨μ, hre, hroot⟩ := exists_re_pos_of_conservativeSpinSpinMatrix_uncoupled_pos
    P.C₁_pos P.C₂_pos (a₁ := -(coupling11 P G a e).K₁) (b₂ := -(coupling11 P G a e).L₁)
    (Or.inl (neg_pos.mpr hK₁_neg))
  refine ⟨μ, hre, ?_⟩; rw [toMatrix'_fderiv_res11ConsField_eq]
  simpa only [res11State_inl_zero, res11State_inl_one, res11LinA₁_chi_zero, res11LinB₁_chi_zero,
    res11LinA₂_chi_zero, res11LinB₂_chi_zero, Real.cos_zero, mul_one] using hroot

/-- Concrete physical elliptic witness (`√(2/5) < 7/10 < 1`) for spin-orbit instability on
`patroclusMenoetius` (`a = 18.2`, `e = 0.7`). -/
theorem res11_spinOrbit_instability_elliptic_witness :
    let a : ℝ := 182 / 10; let G : ℝ := patroclusMenoetius.gravConst a; let e : ℝ := 7 / 10
    Real.sqrt (2 / 5) < e ∧ e < 1 ∧ ∃ μ : ℂ, 0 < μ.re ∧
      ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField patroclusMenoetius G a e 0)
        (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  intro a G e
  have hlt : Real.sqrt (2 / 5) < e := by
    calc Real.sqrt (2 / 5) < Real.sqrt (e ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num [e])
      _ = e := Real.sqrt_sq (by norm_num [e])
  have hG : 0 < G := by dsimp [G]; rw [patroclusMenoetius.gravConst_eq]; norm_num [a]
  exact ⟨hlt, by norm_num [e], res11_spinOrbit_instability_witness patroclusMenoetius hG
    (by norm_num [a]) hlt patroclusMenoetius_params.2.1⟩

/-- Exact determinant identity at `(0, 0)` with `χ = 1`:
`a₁ * b₂ - a₂ * b₁ = (K₁ + K₂ + 2K₃)(L₁ + L₂ + 2L₃) + (K₁ + K₂ + 2K₃ + L₁ + L₂ + 2L₃)(K₄ + K₅) +
4 K₄ K₅`. -/
theorem res11_origin_det_eq (P : BinaryEllipsoids) (G a e : ℝ) :
    let C := coupling11 P G a e
    res11LinA₁ P G a e 1 0 0 * res11LinB₂ P G a e 1 0 0 -
        res11LinA₂ P G a e 1 0 0 * res11LinB₁ P G a e 1 0 0 =
      (C.K₁ + C.K₂ + 2 * C.K₃) * (C.L₁ + C.L₂ + 2 * C.L₃) +
        (C.K₁ + C.K₂ + 2 * C.K₃ + (C.L₁ + C.L₂ + 2 * C.L₃)) * (C.K₄ + C.K₅) +
        4 * C.K₄ * C.K₅ := by
  obtain ⟨ha₁, hb₁, ha₂, hb₂⟩ := res11Lin_zero_zero_chi_one P G a e
  rw [ha₁, hb₁, ha₂, hb₂, coupling11_L₄, ← coupling11_K₄, coupling11_L₅, ← coupling11_K₅]; ring

private lemma coupling11_all_nonneg_of_lt_sqrt {P : BinaryEllipsoids} {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < 1 / Real.sqrt 11) :
    let C := coupling11 P G a e
    0 ≤ C.K₁ ∧ 0 ≤ C.K₂ ∧ 0 ≤ C.K₃ ∧ 0 ≤ C.K₄ ∧ 0 ≤ C.K₅ ∧
      0 ≤ C.L₁ ∧ 0 ≤ C.L₂ ∧ 0 ≤ C.L₃ ∧ 0 ≤ C.L₄ ∧ 0 ≤ C.L₅ := by
  have he_sqrt : e < Real.sqrt (1 / 11) := by rwa [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hsq11 := sq_lt_of_nonneg_of_lt_sqrt he0 (by norm_num) he_sqrt
  have h1_5 : 0 < 1 - 5 / 2 * e ^ 2 := by linarith
  have h1_11 : 0 < 1 - 11 * e ^ 2 := by linarith
  have hM₁ := P.M₁_pos.le; have hM₂ := P.M₂_pos.le
  have hd₁ := P.d₁_nonneg; have hd₂ := P.d₂_nonneg
  have hq₁ := le_trans hd₁ P.d₁_le_q₁; have hq₂ := le_trans hd₂ P.d₂_le_q₂
  dsimp only; rw [coupling11_K₁, coupling11_K₂, coupling11_K₃, coupling11_K₄, coupling11_K₅,
    coupling11_L₁, coupling11_L₂, coupling11_L₃, coupling11_L₄, coupling11_L₅]
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- General nonnegativity and lower bound `a₁ * b₂ - a₂ * b₁ ≥ 4 * K₄ * K₅ ≥ 0` at `(0, 0)`
with `χ = 1` whenever `0 < G`, `0 < a`, and `0 ≤ e < 1 / √11`. -/
theorem res11_origin_det_ge (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < 1 / Real.sqrt 11) :
    let C := coupling11 P G a e
    4 * C.K₄ * C.K₅ ≤ res11LinA₁ P G a e 1 0 0 * res11LinB₂ P G a e 1 0 0 -
        res11LinA₂ P G a e 1 0 0 * res11LinB₁ P G a e 1 0 0 ∧
      0 ≤ res11LinA₁ P G a e 1 0 0 * res11LinB₂ P G a e 1 0 0 -
        res11LinA₂ P G a e 1 0 0 * res11LinB₁ P G a e 1 0 0 := by
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅, hL₁, hL₂, hL₃, -, -⟩ :=
    coupling11_all_nonneg_of_lt_sqrt hG ha he0 he
  rw [res11_origin_det_eq]
  set u := (coupling11 P G a e).K₁ + (coupling11 P G a e).K₂ + 2 * (coupling11 P G a e).K₃
  set v := (coupling11 P G a e).L₁ + (coupling11 P G a e).L₂ + 2 * (coupling11 P G a e).L₃
  have h1 : 0 ≤ u * v := by positivity
  have h2 : 0 ≤ (u + v) * ((coupling11 P G a e).K₄ + (coupling11 P G a e).K₅) := by positivity
  have h3 : 0 ≤ 4 * (coupling11 P G a e).K₄ * (coupling11 P G a e).K₅ := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Strict determinant lower bound `a₁ * b₂ - a₂ * b₁ ≥ 4 * K₄ * K₅ > 0` at `(0, 0)` with `χ = 1`
for `0 < P.d₁`, `0 < P.d₂`, `0 < G`, `0 < a`, and `0 ≤ e < 1 / √11`. -/
theorem res11_origin_det_pos (P : BinaryEllipsoids) {G a e : ℝ}
    (hd₁ : 0 < P.d₁) (hd₂ : 0 < P.d₂) (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e)
    (he : e < 1 / Real.sqrt 11) :
    let C := coupling11 P G a e
    0 < 4 * C.K₄ * C.K₅ ∧ 4 * C.K₄ * C.K₅ ≤ res11LinA₁ P G a e 1 0 0 * res11LinB₂ P G a e 1 0 0 -
        res11LinA₂ P G a e 1 0 0 * res11LinB₁ P G a e 1 0 0 ∧
      0 < res11LinA₁ P G a e 1 0 0 * res11LinB₂ P G a e 1 0 0 -
        res11LinA₂ P G a e 1 0 0 * res11LinB₁ P G a e 1 0 0 := by
  have hK₄ := ((coupling11_pos_of_lt_sqrt (e := e) hd₁ hd₂ hG ha he0).2 he).2.2.1
  have hK₅ := (coupling11_K₂_L₂_K₅_L₅_pos (e := e) hd₁ hd₂ hG ha).2.2.1
  have h4pos : 0 < 4 * (coupling11 P G a e).K₄ * (coupling11 P G a e).K₅ := by positivity
  exact ⟨h4pos, (res11_origin_det_ge P hG ha he0 he).1,
    lt_of_lt_of_le h4pos (res11_origin_det_ge P hG ha he0 he).1⟩

/-- **Proposition 2 (weak form, lines 538–565)**: for `0 < G`, `0 < a`, and
`0 ≤ e < 1 / √11`, every complex eigenvalue `μ` of the `fderiv` matrix of `res11ConsField P G a e 1`
at `(0, 0, 0, 0)` satisfies `μ.re = 0`. -/
theorem res11_spinSpin_eigenvalues_re_zero (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < 1 / Real.sqrt 11) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 1)
      (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ.re = 0 := by
  rw [toMatrix'_fderiv_res11ConsField_eq] at hμ; simp only [res11State_inl_zero,
    res11State_inl_one] at hμ
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅, hL₁, hL₂, hL₃, hL₄, hL₅⟩ :=
    coupling11_all_nonneg_of_lt_sqrt hG ha he0 he
  obtain ⟨ha₁_eq, -, -, hb₂_eq⟩ := res11Lin_zero_zero_chi_one P G a e
  have hcoup : 0 ≤ res11LinA₂ P G a e 1 0 0 * res11LinB₁ P G a e 1 0 0 := by
    rw [res11LinA₂_eq_res11LinB₁, ← sq]; exact sq_nonneg _
  exact re_eq_zero_of_isRoot_conservativeSpinSpinMatrix_of_nonpos P.C₁_pos P.C₂_pos
    (by rw [ha₁_eq]; linarith) (by rw [hb₂_eq]; linarith)
    (res11_origin_det_ge P hG ha he0 he).2 hcoup hμ

/-- **Proposition 2 (strict triaxial form, lines 538–565)**: for `0 < G`,
`0 < a`, `0 ≤ e < 1 / √11`, and strictly triaxial ellipsoids, every complex eigenvalue `μ` of the
`fderiv` matrix of `res11ConsField P G a e 1` at `(0, 0, 0, 0)` has `μ.re = 0 ∧ μ.im ≠ 0`. -/
theorem res11_spinSpin_eigenvalues_purelyImag (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < 1 / Real.sqrt 11)
    (hp₁ : P.primary.IsStrictlyTriaxial) (hp₂ : P.secondary.IsStrictlyTriaxial) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 1)
      (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 ∧ μ.im ≠ 0 := by
  rw [toMatrix'_fderiv_res11ConsField_eq] at hμ; simp only [res11State_inl_zero,
    res11State_inl_one] at hμ
  have hd₁ : 0 < P.d₁ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp hp₁
  have hd₂ : 0 < P.d₂ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp hp₂
  have he25 : e < Real.sqrt (2 / 5) := lt_trans he <| by
    rw [show (1 : ℝ) / Real.sqrt 11 = Real.sqrt (1 / 11) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨hK₁, hL₁⟩ := (coupling11_pos_of_lt_sqrt (e := e) hd₁ hd₂ hG ha he0).1 he25
  obtain ⟨hK₂, hL₂, hK₅, hL₅⟩ := coupling11_K₂_L₂_K₅_L₅_pos (e := e) hd₁ hd₂ hG ha
  obtain ⟨hK₃, hL₃, hK₄, hL₄⟩ := (coupling11_pos_of_lt_sqrt (e := e) hd₁ hd₂ hG ha he0).2 he
  obtain ⟨ha₁_eq, -, -, hb₂_eq⟩ := res11Lin_zero_zero_chi_one P G a e
  have hcoup : 0 ≤ res11LinA₂ P G a e 1 0 0 * res11LinB₁ P G a e 1 0 0 := by
    rw [res11LinA₂_eq_res11LinB₁, ← sq]; exact sq_nonneg _
  exact re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_of_neg P.C₁_pos P.C₂_pos
    (by rw [ha₁_eq]; linarith) (by rw [hb₂_eq]; linarith)
    (res11_origin_det_pos P hd₁ hd₂ hG ha he0 he).2.2 hcoup hμ

/-- **Proof-step strictness witness** (line 562, `\eqref{511bis}`): on `symmetricBinary` at
`e = √2 / 5` (`0 ≤ e < 1 / √11`), `alphaCoeff^2 - 4 * betaCoeff = 0`, while every eigenvalue of
the `fderiv` matrix of `res11ConsField symmetricBinary G a e 1` at `(0,0,0,0)` has
`μ.re = 0 ∧ μ.im ≠ 0`. -/
theorem res11_symmetric_disc_zero_witness {G a : ℝ} (hG : 0 < G) (ha : 0 < a) :
    let e : ℝ := Real.sqrt 2 / 5
    let a₁ := res11LinA₁ symmetricBinary G a e 1 0 0
    let b₁ := res11LinB₁ symmetricBinary G a e 1 0 0
    let a₂ := res11LinA₂ symmetricBinary G a e 1 0 0
    let b₂ := res11LinB₂ symmetricBinary G a e 1 0 0
    (0 ≤ e ∧ e < 1 / Real.sqrt 11) ∧
      alphaCoeff symmetricBinary.C₁ symmetricBinary.C₂ a₁ b₂ ^ 2 -
          4 * betaCoeff symmetricBinary.C₁ symmetricBinary.C₂ a₁ b₁ a₂ b₂ = 0 ∧
      ∀ μ : ℂ, ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField symmetricBinary G a e 1)
        (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
          μ.re = 0 ∧ μ.im ≠ 0 := by
  intro e a₁ b₁ a₂ b₂
  have he0 : 0 ≤ e := div_nonneg (Real.sqrt_nonneg 2) (by norm_num)
  have hesq : e ^ 2 = 2 / 25 := by dsimp [e]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have he_lt : e < 1 / Real.sqrt 11 := by
    rw [show (1 : ℝ) / Real.sqrt 11 = Real.sqrt (1 / 11) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one], ← Real.sqrt_sq he0, hesq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsp := symmetricBinary_params
  have ha₁_b₂ : a₁ = b₂ := by
    obtain ⟨ha₁_eq, -, -, hb₂_eq⟩ := res11Lin_zero_zero_chi_one symmetricBinary G a e
    dsimp [a₁, b₂]; rw [ha₁_eq, hb₂_eq, coupling11_K₁, coupling11_K₂, coupling11_K₃,
      coupling11_K₄, coupling11_K₅, coupling11_L₁, coupling11_L₂, coupling11_L₃, coupling11_L₄,
      coupling11_L₅, hsp.1, hsp.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.1]
  have hb₁_zero : b₁ = 0 := by
    dsimp [b₁]; rw [(res11Lin_zero_zero_chi_one symmetricBinary G a e).2.1, coupling11_K₄,
      coupling11_K₅, hesq]; ring
  have hdisc : alphaCoeff symmetricBinary.C₁ symmetricBinary.C₂ a₁ b₂ ^ 2 -
      4 * betaCoeff symmetricBinary.C₁ symmetricBinary.C₂ a₁ b₁ a₂ b₂ = 0 := by
    have ha₂_zero : a₂ = 0 := (res11LinA₂_eq_res11LinB₁ _ G a e 1 0 0).trans hb₁_zero
    rw [alphaCoeff_sq_sub_four_mul_betaCoeff symmetricBinary.C₁_pos.ne'
      symmetricBinary.C₂_pos.ne', ha₁_b₂, hsp.2.2.1, hsp.2.2.2.1, sub_self, hb₁_zero,
      ha₂_zero]; ring
  exact ⟨⟨he0, he_lt⟩, hdisc, fun μ hμ ↦ res11_spinSpin_eigenvalues_purelyImag symmetricBinary
    hG ha he0 he_lt hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2.2 hμ⟩

/-- **Patroclus–Menoetius conservative instantiation** (lines 579–591, Figure 1 left panel): at
`a = 18.2`, `G = gravConst a`, `e = 0.02`, `(0, 0)` is linearly stable for `χ = 0` and `χ = 1`,
while `(0, π)` (`χ = 1`) has `a₁ < 0`, `0 < b₂`, `0 < a₂`, `0 < b₁`, `a₁ * b₂ - a₂ * b₁ < 0`,
and an unstable eigenvalue `0 < μ.re`. -/
theorem patroclusMenoetius_res11_conservative_witness :
    let P := patroclusMenoetius; let a : ℝ := 182 / 10; let G : ℝ := P.gravConst a
    let e : ℝ := 2 / 100
    (∀ μ : ℂ, ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 0)
      (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
        μ.re = 0 ∧ μ.im ≠ 0) ∧
    (∀ μ : ℂ, ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 1)
      (res11State 0 0 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
        μ.re = 0 ∧ μ.im ≠ 0) ∧
    (res11LinA₁ P G a e 1 0 Real.pi < 0 ∧ 0 < res11LinB₂ P G a e 1 0 Real.pi ∧
      0 < res11LinA₂ P G a e 1 0 Real.pi ∧ 0 < res11LinB₁ P G a e 1 0 Real.pi ∧
      res11LinA₁ P G a e 1 0 Real.pi * res11LinB₂ P G a e 1 0 Real.pi -
        res11LinA₂ P G a e 1 0 Real.pi * res11LinB₁ P G a e 1 0 Real.pi < 0 ∧
      ∃ μ : ℂ, 0 < μ.re ∧ ((LinearMap.toMatrix' (fderiv ℝ (res11ConsField P G a e 1)
        (res11State 0 Real.pi 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) := by
  intro P a G e
  have hG : 0 < G := by dsimp [G]; rw [P.gravConst_eq]; norm_num [a]
  have he25 : e < Real.sqrt (2 / 5) := Real.lt_sqrt_of_sq_lt (by norm_num [e])
  have he11 : e < 1 / Real.sqrt 11 := by
    rw [show (1 : ℝ) / Real.sqrt 11 = Real.sqrt (1 / 11) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
    exact Real.lt_sqrt_of_sq_lt (by norm_num [e])
  have hp := patroclusMenoetius_params
  have ha₁_neg : res11LinA₁ P G a e 1 0 Real.pi < 0 := by
    rw [(res11Lin_chi_one P G a e 0 Real.pi).1, coupling11_K₁, coupling11_K₂, coupling11_K₃,
      coupling11_K₄, coupling11_K₅]; dsimp only [P, G]
    simp only [Real.cos_zero, Real.cos_pi, mul_zero, zero_add, zero_sub, Real.cos_neg, mul_one,
      BinaryEllipsoids.gravConst_eq, patroclusMenoetius_M₁, patroclusMenoetius_M₂,
      patroclusMenoetius_d₁, patroclusMenoetius_d₂, patroclusMenoetius_q₁, patroclusMenoetius_q₂]
    norm_num [a, e]
  have hb₂_pos : 0 < res11LinB₂ P G a e 1 0 Real.pi := by
    rw [(res11Lin_chi_one P G a e 0 Real.pi).2.2.2, coupling11_L₁, coupling11_L₂, coupling11_L₃,
      coupling11_L₄, coupling11_L₅]; dsimp only [P, G]
    simp only [Real.cos_pi, Real.cos_two_pi, zero_add, zero_sub, Real.cos_neg, mul_one,
      BinaryEllipsoids.gravConst_eq, patroclusMenoetius_M₁, patroclusMenoetius_M₂,
      patroclusMenoetius_d₁, patroclusMenoetius_d₂, patroclusMenoetius_q₁, patroclusMenoetius_q₂]
    norm_num [a, e]
  have hb₁_pos : 0 < res11LinB₁ P G a e 1 0 Real.pi := by
    rw [(res11Lin_chi_one P G a e 0 Real.pi).2.1, coupling11_K₄, coupling11_K₅]; dsimp only [P, G]
    simp only [zero_add, zero_sub, Real.cos_pi, Real.cos_neg, BinaryEllipsoids.gravConst_eq,
      patroclusMenoetius_d₁, patroclusMenoetius_d₂]; norm_num [a, e]
  have ha₂_pos : 0 < res11LinA₂ P G a e 1 0 Real.pi :=
    (res11LinA₂_eq_res11LinB₁ P G a e 1 0 Real.pi).symm ▸ hb₁_pos
  have hdet_neg : res11LinA₁ P G a e 1 0 Real.pi * res11LinB₂ P G a e 1 0 Real.pi -
      res11LinA₂ P G a e 1 0 Real.pi * res11LinB₁ P G a e 1 0 Real.pi < 0 := by
    nlinarith [mul_neg_of_neg_of_pos ha₁_neg hb₂_pos, mul_pos ha₂_pos hb₁_pos]
  obtain ⟨μ, hre, hroot⟩ := exists_re_pos_of_conservativeSpinSpinMatrix_of_det_neg
    P.C₁_pos P.C₂_pos hdet_neg
  refine ⟨fun μ hμ ↦ res11_spinOrbit_eigenvalues_purelyImag P hG (by norm_num [a])
      (by norm_num [e]) he25 hp.2.1 hp.2.2.1 hμ,
    fun μ hμ ↦ res11_spinSpin_eigenvalues_purelyImag P hG (by norm_num [a]) (by norm_num [e])
      he11 hp.2.1 hp.2.2.1 hμ, ha₁_neg, hb₂_pos, ha₂_pos, hb₁_pos, hdet_neg,
    ⟨μ, hre, by rw [toMatrix'_fderiv_res11ConsField_eq]; simpa using hroot⟩⟩

/-! ### 4. Section 5.2 Dissipative Stability, Boundary, Quartic Remark, and Witnesses -/

/-- Underdamped Hurwitz stability and complex-conjugate negative-real-part eigenvalues at any
`(φ₁₀, φ₂₀)` with `χ = 0`, `K₁ cos φ₁₀ > 0`, `L₁ cos φ₂₀ > 0`, and
`0 < γⱼ < √(8 * K₁/L₁ * Cⱼ * cos φⱼ₀)` (`\label{pro:SS}` at line 609, `\eqref{g12}`). -/
theorem res11_dissipative_spinOrbit_stable_at (P : BinaryEllipsoids)
    {G a e γ₁ γ₂ μ₁ μ₂ φ₁₀ φ₂₀ : ℝ} (hK₁ : 0 < (coupling11 P G a e).K₁ * Real.cos φ₁₀)
    (hL₁ : 0 < (coupling11 P G a e).L₁ * Real.cos φ₂₀) (hγ₁ : 0 < γ₁)
    (hγ₁_lt : γ₁ < Real.sqrt (8 * (coupling11 P G a e).K₁ * P.C₁ * Real.cos φ₁₀)) (hγ₂ : 0 < γ₂)
    (hγ₂_lt : γ₂ < Real.sqrt (8 * (coupling11 P G a e).L₁ * P.C₂ * Real.cos φ₂₀)) :
    let J := LinearMap.toMatrix'
      (fderiv ℝ (res11Field P G a e 0 γ₁ γ₂ μ₁ μ₂) (res11State φ₁₀ φ₂₀ 0 0)).toLinearMap
    J.IsHurwitzStable ∧ ∀ μ : ℂ, (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
      μ.re < 0 ∧ μ.im ≠ 0 ∧ (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) := by
  intro J
  have hJ : J = dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂
      (-((coupling11 P G a e).K₁ * Real.cos φ₁₀)) 0 0
      (-((coupling11 P G a e).L₁ * Real.cos φ₂₀)) := by
    dsimp [J]; rw [toMatrix'_fderiv_res11Field_eq]
    simp only [res11State_inl_zero, res11State_inl_one, res11LinA₁_chi_zero, res11LinB₁_chi_zero,
      res11LinA₂_chi_zero, res11LinB₂_chi_zero, neg_mul]
  have hγ₁_lt' : γ₁ < Real.sqrt (-8 * (-((coupling11 P G a e).K₁ * Real.cos φ₁₀)) * P.C₁) := by
    convert hγ₁_lt using 2; ring
  have hγ₂_lt' : γ₂ < Real.sqrt (-8 * (-((coupling11 P G a e).L₁ * Real.cos φ₂₀)) * P.C₂) := by
    convert hγ₂_lt using 2; ring
  rw [hJ]
  exact ⟨isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled P.C₁_pos P.C₂_pos
      (neg_lt_zero.mpr hK₁) (neg_lt_zero.mpr hL₁) hγ₁ hγ₂,
    fun μ hμ ↦ re_neg_and_im_ne_zero_of_isRoot_dissipativeSpinSpinMatrix_uncoupled P.C₁_pos P.C₂_pos
      (neg_lt_zero.mpr hK₁) (neg_lt_zero.mpr hL₁) hγ₁ hγ₁_lt' hγ₂ hγ₂_lt' hμ⟩

/-- **Proposition 3 (`\label{pro:SS}` at line 609, lines 609–649)**: for `χ = 0`, at any
equilibrium `(φ₁₀, φ₂₀)` satisfying `IsRes11DissEquilibrium` with `K₁ cos φ₁₀ > 0`,
`L₁ cos φ₂₀ > 0`, `0 < γ₁ < √(8 * K₁ * C₁ * cos φ₁₀)`, and `0 < γ₂ < √(8 * L₁ * C₂ * cos φ₂₀)`,
`(φ₁₀, φ₂₀, 0, 0)` is a zero of `res11Field`, its `fderiv` matrix is `IsHurwitzStable`, every
eigenvalue `μ : ℂ` satisfies `μ.re < 0 ∧ μ.im ≠ 0`, and `starRingEnd ℂ μ` is an eigenvalue. -/
theorem res11_dissipative_spinOrbit_stable (P : BinaryEllipsoids)
    {G a e γ₁ γ₂ μ₁ μ₂ φ₁₀ φ₂₀ : ℝ} (heq : IsRes11DissEquilibrium P G a e 0 γ₁ γ₂ μ₁ μ₂ φ₁₀ φ₂₀)
    (hK₁ : 0 < (coupling11 P G a e).K₁ * Real.cos φ₁₀)
    (hL₁ : 0 < (coupling11 P G a e).L₁ * Real.cos φ₂₀) (hγ₁ : 0 < γ₁)
    (hγ₁_lt : γ₁ < Real.sqrt (8 * (coupling11 P G a e).K₁ * P.C₁ * Real.cos φ₁₀)) (hγ₂ : 0 < γ₂)
    (hγ₂_lt : γ₂ < Real.sqrt (8 * (coupling11 P G a e).L₁ * P.C₂ * Real.cos φ₂₀)) :
    let J := LinearMap.toMatrix'
      (fderiv ℝ (res11Field P G a e 0 γ₁ γ₂ μ₁ μ₂) (res11State φ₁₀ φ₂₀ 0 0)).toLinearMap
    res11Field P G a e 0 γ₁ γ₂ μ₁ μ₂ (res11State φ₁₀ φ₂₀ 0 0) = 0 ∧ J.IsHurwitzStable ∧
      ∀ μ : ℂ, (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
        μ.re < 0 ∧ μ.im ≠ 0 ∧ (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) := by
  have hstab := res11_dissipative_spinOrbit_stable_at P (μ₁ := μ₁) (μ₂ := μ₂)
    hK₁ hL₁ hγ₁ hγ₁_lt hγ₂ hγ₂_lt
  exact ⟨(res11Field_state_zero_eq_zero_iff P G a e 0 γ₁ γ₂ μ₁ μ₂ φ₁₀ φ₂₀).mpr heq,
    hstab.1, hstab.2⟩

/-- **Single-dissipative boundary lemma (`γ₂ = 0`)**: when `χ = 0`, `γ₂ = 0`, and
`0 < L₁ cos φ₂₀`, the `fderiv` matrix of `res11Field` at `(φ₁₀, φ₂₀, 0, 0)` has a nonzero purely
imaginary eigenvalue (`μ.re = 0 ∧ μ.im ≠ 0`) and fails `IsHurwitzStable`. -/
theorem res11_singleDissipative_boundary (P : BinaryEllipsoids) {G a e γ₁ μ₁ μ₂ φ₁₀ φ₂₀ : ℝ}
    (hL₁ : 0 < (coupling11 P G a e).L₁ * Real.cos φ₂₀) :
    let J := LinearMap.toMatrix'
      (fderiv ℝ (res11Field P G a e 0 γ₁ 0 μ₁ μ₂) (res11State φ₁₀ φ₂₀ 0 0)).toLinearMap
    (∃ μ : ℂ, μ.re = 0 ∧ μ.im ≠ 0 ∧ (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) ∧
      ¬ J.IsHurwitzStable := by
  intro J
  have hJ : J = dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ 0
      (-((coupling11 P G a e).K₁ * Real.cos φ₁₀)) 0 0
      (-((coupling11 P G a e).L₁ * Real.cos φ₂₀)) := by
    dsimp [J]; rw [toMatrix'_fderiv_res11Field_eq]
    simp only [res11State_inl_zero, res11State_inl_one, res11LinA₁_chi_zero, res11LinB₁_chi_zero,
      res11LinA₂_chi_zero, res11LinB₂_chi_zero, neg_mul]
  rw [hJ]
  exact exists_re_eq_zero_isRoot_dissipativeSpinSpinMatrix_uncoupled_right_zero
    P.C₁ P.C₂_pos γ₁ (-((coupling11 P G a e).K₁ * Real.cos φ₁₀)) (neg_lt_zero.mpr hL₁)

/-- **Dissipative coupled characteristic polynomial Remark** (lines 656–666): for `χ = 1`,
evaluating the complexified characteristic polynomial of the `fderiv` matrix of `res11Field` at
`(φ₁₀, φ₂₀, 0, 0)` yields
`(μ^2 + (γ₁/C₁)*μ - 2*a₁/C₁) * (μ^2 + (γ₂/C₂)*μ - 2*b₂/C₂) - 4*a₂*b₁/(C₁*C₂)`. -/
theorem res11_dissipative_spinSpin_charpoly_eq
    (P : BinaryEllipsoids) (G a e γ₁ γ₂ μ₁ μ₂ φ₁₀ φ₂₀ : ℝ) (μ : ℂ) :
    let J := LinearMap.toMatrix'
      (fderiv ℝ (res11Field P G a e 1 γ₁ γ₂ μ₁ μ₂) (res11State φ₁₀ φ₂₀ 0 0)).toLinearMap
    let a₁ := res11LinA₁ P G a e 1 φ₁₀ φ₂₀; let b₁ := res11LinB₁ P G a e 1 φ₁₀ φ₂₀
    let a₂ := res11LinA₂ P G a e 1 φ₁₀ φ₂₀; let b₂ := res11LinB₂ P G a e 1 φ₁₀ φ₂₀
    (J.map (algebraMap ℝ ℂ)).charpoly.eval μ =
      (μ ^ 2 + (γ₁ / P.C₁ : ℂ) * μ - (2 * a₁ / P.C₁ : ℂ)) *
        (μ ^ 2 + (γ₂ / P.C₂ : ℂ) * μ - (2 * b₂ / P.C₂ : ℂ)) -
      (4 / (P.C₁ * P.C₂) * a₂ * b₁ : ℂ) := by
  intro J a₁ b₁ a₂ b₂
  have hJ : J = dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ := by
    dsimp [J, a₁, b₁, a₂, b₂]; rw [toMatrix'_fderiv_res11Field_eq]; simp
  rw [hJ]; exact eval_charpoly_dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ μ

private lemma patroclusMenoetius_avgGamma_and_KL_bounds :
    (0 < avgGamma (1 / 1000) patroclusMenoetius.C₁ (2 / 100) ∧
      avgGamma (1 / 1000) patroclusMenoetius.C₁ (2 / 100) < 24 / 10000) ∧
    (0 < avgGamma (2 / 1000) patroclusMenoetius.C₂ (2 / 100) ∧
      avgGamma (2 / 1000) patroclusMenoetius.C₂ (2 / 100) < 32 / 10000) ∧
    3 / 100 < (coupling11 patroclusMenoetius
      (patroclusMenoetius.gravConst (182 / 10)) (182 / 10) (2 / 100)).K₁ ∧
    2 / 100 < (coupling11 patroclusMenoetius
      (patroclusMenoetius.gravConst (182 / 10)) (182 / 10) (2 / 100)).L₁ ∧
    1 ≤ avgMu 1 (2 / 100) ∧ avgMu 1 (2 / 100) < 2 := by
  have hpow5 : (1 / 2 : ℝ) < (1 - (2 / 100 : ℝ) ^ 2) ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hrpow9 := lt_of_lt_of_le hpow5
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num : (9 : ℝ) / 2 ≤ 5))
  have hpow2 : (9 / 10 : ℝ) < (1 - (2 / 100 : ℝ) ^ 2) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hrpow3 := lt_of_lt_of_le hpow2
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) / 2 ≤ 2))
  have hpoly4_lt : 1 + 3 * (2 / 100 : ℝ) ^ 2 + (3 / 8 : ℝ) * (2 / 100 : ℝ) ^ 4 < 2 := by norm_num
  have hγ_lt (δ C b : ℝ) (hδC : 0 < δ * C) (hb : 4 * (δ * C) = b) : avgGamma δ C (2 / 100) < b := by
    rw [avgGamma_def]
    have hdiv := div_lt_div_of_pos_left hδC (by norm_num) hrpow9
    nlinarith [div_pos hδC (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hrpow9)]
  have hK₁ : 3 / 100 < (coupling11 patroclusMenoetius
      (patroclusMenoetius.gravConst (182 / 10)) (182 / 10) (2 / 100)).K₁ := by
    rw [coupling11_K₁]; simp only [BinaryEllipsoids.gravConst_eq, patroclusMenoetius_M₂,
      patroclusMenoetius_d₁]; norm_num
  have hL₁ : 2 / 100 < (coupling11 patroclusMenoetius
      (patroclusMenoetius.gravConst (182 / 10)) (182 / 10) (2 / 100)).L₁ := by
    rw [coupling11_L₁]; simp only [BinaryEllipsoids.gravConst_eq, patroclusMenoetius_M₁,
      patroclusMenoetius_d₂]; norm_num
  have hinv_lt : (1 : ℝ) / (1 - (2 / 100 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) < 10 / 9 := by
    rw [div_lt_iff₀ (lt_trans (by norm_num) hrpow3)]; linarith
  have hrat_lt : (1 + (15 / 2 : ℝ) * (2 / 100) ^ 2 + (45 / 8 : ℝ) * (2 / 100) ^ 4 +
      (5 / 16 : ℝ) * (2 / 100) ^ 6) /
      (1 + 3 * (2 / 100 : ℝ) ^ 2 + (3 / 8 : ℝ) * (2 / 100) ^ 4) < 11 / 10 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) zero_lt_one (by norm_num)) (by norm_num)
  have hμ_lt : avgMu 1 (2 / 100) < 2 := by
    rw [avgMu_def]; nlinarith [div_pos one_pos (lt_trans (by norm_num : (0 : ℝ) < 9 / 10) hrpow3)]
  exact ⟨⟨avgGamma_pos (by norm_num) patroclusMenoetius.C₁_pos (by norm_num) (by norm_num),
      by rw [patroclusMenoetius_C₁]; exact hγ_lt _ _ _ (by norm_num) (by norm_num)⟩,
    ⟨avgGamma_pos (by norm_num) patroclusMenoetius.C₂_pos (by norm_num) (by norm_num),
      by rw [patroclusMenoetius_C₂]; exact hγ_lt _ _ _ (by norm_num) (by norm_num)⟩,
    hK₁, hL₁, one_le_avgMu_one (by norm_num) (by norm_num), hμ_lt⟩

/-- **Patroclus–Menoetius dissipative witness** (lines 587–589, 653–654): using `avgGamma` and
`avgMu` with `δ₁ = 10⁻³`, `δ₂ = 2 * 10⁻³`, `a = 18.2`, `e = 0.02`, `\eqref{g12}` holds strictly
at `(0, 0)`, the `fderiv` matrix for `χ = 0` is `IsHurwitzStable` with complex-conjugate
negative-real-part eigenvalues, and setting `γ₂ = 0` destroys Hurwitz stability. -/
theorem patroclusMenoetius_res11_dissipative_witness :
    let P := patroclusMenoetius; let a : ℝ := 182 / 10; let G : ℝ := P.gravConst a
    let e : ℝ := 2 / 100
    let γ₁ := avgGamma (1 / 1000) P.C₁ e; let γ₂ := avgGamma (2 / 1000) P.C₂ e
    let μ₁ := avgMu 1 e; let μ₂ := avgMu 1 e
    let J := LinearMap.toMatrix'
      (fderiv ℝ (res11Field P G a e 0 γ₁ γ₂ μ₁ μ₂) (res11State 0 0 0 0)).toLinearMap
    let Jsingle := LinearMap.toMatrix'
      (fderiv ℝ (res11Field P G a e 0 γ₁ 0 μ₁ 0) (res11State 0 0 0 0)).toLinearMap
    (0 < γ₁ ∧ γ₁ < Real.sqrt (8 * (coupling11 P G a e).K₁ * P.C₁ * Real.cos 0)) ∧
    (0 < γ₂ ∧ γ₂ < Real.sqrt (8 * (coupling11 P G a e).L₁ * P.C₂ * Real.cos 0)) ∧
    J.IsHurwitzStable ∧
    (∀ μ : ℂ, (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
      μ.re < 0 ∧ μ.im ≠ 0 ∧ (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ)) ∧
    ¬ Jsingle.IsHurwitzStable := by
  intro P a G e γ₁ γ₂ μ₁ μ₂ J Jsingle
  obtain ⟨⟨hγ₁_pos, hγ₁_ub⟩, ⟨hγ₂_pos, hγ₂_ub⟩, hK₁_val, hL₁_val, -, -⟩ :=
    patroclusMenoetius_avgGamma_and_KL_bounds
  change 0 < γ₁ at hγ₁_pos; change γ₁ < 24 / 10000 at hγ₁_ub
  change 0 < γ₂ at hγ₂_pos; change γ₂ < 32 / 10000 at hγ₂_ub
  change 3 / 100 < (coupling11 P G a e).K₁ at hK₁_val
  change 2 / 100 < (coupling11 P G a e).L₁ at hL₁_val
  have hK₁_pos : 0 < (coupling11 P G a e).K₁ * Real.cos 0 := by
    rw [Real.cos_zero, mul_one]; exact lt_trans (by norm_num) hK₁_val
  have hL₁_pos : 0 < (coupling11 P G a e).L₁ * Real.cos 0 := by
    rw [Real.cos_zero, mul_one]; exact lt_trans (by norm_num) hL₁_val
  have hγ₁_lt : γ₁ < Real.sqrt (8 * (coupling11 P G a e).K₁ * P.C₁ * Real.cos 0) :=
    Real.lt_sqrt_of_sq_lt (lt_trans (by nlinarith : γ₁ ^ 2 < (24 / 10000 : ℝ) ^ 2)
      (by rw [Real.cos_zero, mul_one, show P.C₁ = 6 / 10 from patroclusMenoetius_C₁]; linarith))
  have hγ₂_lt : γ₂ < Real.sqrt (8 * (coupling11 P G a e).L₁ * P.C₂ * Real.cos 0) :=
    Real.lt_sqrt_of_sq_lt (lt_trans (by nlinarith : γ₂ ^ 2 < (32 / 10000 : ℝ) ^ 2)
      (by rw [Real.cos_zero, mul_one, show P.C₂ = 4 / 10 from patroclusMenoetius_C₂]; linarith))
  have hstab := res11_dissipative_spinOrbit_stable_at P (μ₁ := μ₁) (μ₂ := μ₂)
    hK₁_pos hL₁_pos hγ₁_pos hγ₁_lt hγ₂_pos hγ₂_lt
  have hbd := res11_singleDissipative_boundary (γ₁ := γ₁) (μ₁ := μ₁) (μ₂ := 0) (φ₁₀ := 0) P hL₁_pos
  exact ⟨⟨hγ₁_pos, hγ₁_lt⟩, ⟨hγ₂_pos, hγ₂_lt⟩, hstab.1, hstab.2, hbd.2⟩

/-- Exact shifted dissipative equilibrium witness on `patroclusMenoetius` (`δ₁ = 10⁻³`,
`δ₂ = 2 * 10⁻³`, `a = 18.2`, `e = 0.02`), proving joint non-vacuity of
`res11_dissipative_spinOrbit_stable`. -/
theorem patroclusMenoetius_res11_dissipative_equilibrium_witness :
    let P := patroclusMenoetius; let a : ℝ := 182 / 10; let G : ℝ := P.gravConst a
    let e : ℝ := 2 / 100; let γ₁ := avgGamma (1 / 1000) P.C₁ e
    let γ₂ := avgGamma (2 / 1000) P.C₂ e; let μ₁ := avgMu 1 e; let μ₂ := avgMu 1 e
    ∃ φ₁₀ φ₂₀ : ℝ, IsRes11DissEquilibrium P G a e 0 γ₁ γ₂ μ₁ μ₂ φ₁₀ φ₂₀ ∧
      res11Field P G a e 0 γ₁ γ₂ μ₁ μ₂ (res11State φ₁₀ φ₂₀ 0 0) = 0 ∧
      (LinearMap.toMatrix' (fderiv ℝ (res11Field P G a e 0 γ₁ γ₂ μ₁ μ₂)
        (res11State φ₁₀ φ₂₀ 0 0)).toLinearMap).IsHurwitzStable ∧
      ∀ μ : ℂ, ((LinearMap.toMatrix' (fderiv ℝ (res11Field P G a e 0 γ₁ γ₂ μ₁ μ₂)
        (res11State φ₁₀ φ₂₀ 0 0)).toLinearMap).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
          μ.re < 0 ∧ μ.im ≠ 0 := by
  intro P a G e γ₁ γ₂ μ₁ μ₂
  obtain ⟨⟨hγ₁_pos, hγ₁_ub⟩, ⟨hγ₂_pos, hγ₂_ub⟩, hK₁_val, hL₁_val, hμ_ge, hμ_lt⟩ :=
    patroclusMenoetius_avgGamma_and_KL_bounds
  change 0 < γ₁ at hγ₁_pos; change γ₁ < 24 / 10000 at hγ₁_ub
  change 0 < γ₂ at hγ₂_pos; change γ₂ < 32 / 10000 at hγ₂_ub
  change 3 / 100 < (coupling11 P G a e).K₁ at hK₁_val
  change 2 / 100 < (coupling11 P G a e).L₁ at hL₁_val
  change 1 ≤ μ₁ at hμ_ge; change μ₁ < 2 at hμ_lt
  have hK₁_pos0 : 0 < (coupling11 P G a e).K₁ := lt_trans (by norm_num) hK₁_val
  have hL₁_pos0 : 0 < (coupling11 P G a e).L₁ := lt_trans (by norm_num) hL₁_val
  let s₁ : ℝ := -(γ₁ * (1 - μ₁)) / (coupling11 P G a e).K₁
  let s₂ : ℝ := -(γ₂ * (1 - μ₂)) / (coupling11 P G a e).L₁
  have hs₁_abs : |s₁| < 1 / 10 := by
    rw [show s₁ = -(γ₁ * (1 - μ₁)) / (coupling11 P G a e).K₁ from rfl, abs_div, abs_neg, abs_mul,
      abs_of_pos hγ₁_pos, abs_of_nonpos (by linarith), abs_of_pos hK₁_pos0, div_lt_iff₀ hK₁_pos0]
    nlinarith
  have hs₂_abs : |s₂| < 2 / 10 := by
    rw [show s₂ = -(γ₂ * (1 - μ₂)) / (coupling11 P G a e).L₁ from rfl, abs_div, abs_neg, abs_mul,
      abs_of_pos hγ₂_pos, abs_of_nonpos (by linarith), abs_of_pos hL₁_pos0, div_lt_iff₀ hL₁_pos0]
    nlinarith
  obtain ⟨hs₁_lo, hs₁_hi⟩ := abs_lt.mp hs₁_abs; obtain ⟨hs₂_lo, hs₂_hi⟩ := abs_lt.mp hs₂_abs
  let φ₁₀ : ℝ := Real.arcsin s₁; let φ₂₀ : ℝ := Real.arcsin s₂
  have hcos₁_ge : 9 / 10 < Real.cos φ₁₀ :=
    Real.cos_arcsin s₁ ▸ Real.lt_sqrt_of_sq_lt (by nlinarith [sq_abs s₁])
  have hcos₂_ge : 9 / 10 < Real.cos φ₂₀ :=
    Real.cos_arcsin s₂ ▸ Real.lt_sqrt_of_sq_lt (by nlinarith [sq_abs s₂])
  have heq : IsRes11DissEquilibrium P G a e 0 γ₁ γ₂ μ₁ μ₂ φ₁₀ φ₂₀ := by
    rw [isRes11DissEquilibrium_iff, ResonantCoupling.torque₁_def, ResonantCoupling.torque₂_def,
      Real.sin_arcsin (by linarith) (by linarith), Real.sin_arcsin (by linarith) (by linarith)]
    simp only [zero_mul, add_zero]; dsimp [s₁, s₂]
    exact ⟨by field_simp [hK₁_pos0.ne']; ring, by field_simp [hL₁_pos0.ne']; ring⟩
  have hγ₁_lt : γ₁ < Real.sqrt (8 * (coupling11 P G a e).K₁ * P.C₁ * Real.cos φ₁₀) :=
    Real.lt_sqrt_of_sq_lt (lt_trans (by nlinarith : γ₁ ^ 2 < (24 / 10000 : ℝ) ^ 2)
      (by rw [show P.C₁ = 6 / 10 from patroclusMenoetius_C₁]; nlinarith [hK₁_val, hcos₁_ge]))
  have hγ₂_lt : γ₂ < Real.sqrt (8 * (coupling11 P G a e).L₁ * P.C₂ * Real.cos φ₂₀) :=
    Real.lt_sqrt_of_sq_lt (lt_trans (by nlinarith : γ₂ ^ 2 < (32 / 10000 : ℝ) ^ 2)
      (by rw [show P.C₂ = 4 / 10 from patroclusMenoetius_C₂]; nlinarith [hL₁_val, hcos₂_ge]))
  obtain ⟨hf0, hH, hspec⟩ := res11_dissipative_spinOrbit_stable P heq
    (mul_pos hK₁_pos0 (lt_trans (by norm_num) hcos₁_ge))
    (mul_pos hL₁_pos0 (lt_trans (by norm_num) hcos₂_ge)) hγ₁_pos hγ₁_lt hγ₂_pos hγ₂_lt
  exact ⟨φ₁₀, φ₂₀, heq, hf0, hH, fun μ hμ ↦ ⟨(hspec μ hμ).1, (hspec μ hμ).2.1⟩⟩

end Papers.arxiv_2510_21953

end
