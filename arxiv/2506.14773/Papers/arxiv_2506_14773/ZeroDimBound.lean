module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Colangelo, "Configurations in the
   Euclidean plane associated to a system of equations", arXiv:2506.14773,
   https://arxiv.org/abs/2506.14773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2506_14773.Examples
public import Papers.arxiv_2506_14773.PlaneCurveBranches
public import Papers.arxiv_2506_14773.ZeroDimElimination

import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_2506_14773.CurveFiniteness
import TauCeti.Algebra.Polynomial.Bivariate

/-!
# Zero-Dimensional Algebraic Set and Finiteness Theorems

Formalizes Section 5, Subsection 5.2 (`Case dim(V) = 0`, lines 433–547) of Francesco Colangelo,
*"Configurations in the Euclidean plane associated to a system of equations"*
(`arXiv:2506.14773v1`):

- Counterexamples on the normalized unit square for compiled leading coefficients (lines 509, 543):
  `normalizedFirstExamplePoints`, `normalizedFirstExampleK`,
  `elimPolyHTopCoeff_ne_compiled_display`, `elimPolyFTopCoeff_ne_compiled_display`.
- Algebraic set in $\mathbb{C}^4$ and eliminated polynomial relations (line 546):
  `gammaBarAlgebraicSet`, `gammaBarTuple`, `elimLinearDNumer`, `elimPolyFReduced`, `elimQuadC`,
  `elimQuadResultant`.
- Unconditional finiteness of `systemVariety` and `gammaBarAlgebraicSet` under general position
  and non-concurrence (`finite_systemVariety`, `finite_gammaBarAlgebraicSet`), together with the
  cardinality transfer `ncard_complexSystemSolutions_le_of_gammaBarAlgebraicSet`.
-/

@[expose] public section

namespace Papers.arxiv_2506_14773

private lemma totalDegree_sub_le' {σ : Type*} (p q : MvPolynomial σ ℂ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (le_max_left _ _) ((MvPolynomial.totalDegree_neg q).le.trans (le_max_right _ _)))

/-! ### 1. Compiled-display counterexamples on normalized `firstExample` -/

/-- Similarity-normalized unit-square configuration `[(0, 0), (1, 0), (1, 1), (0, 1)]` obtained
from the vertices `firstExampleA, firstExampleC, firstExampleD, firstExampleB` of `firstExample`. -/
def normalizedFirstExamplePoints : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  normConfigPoints 1 1 0 1

/-- Rescaled parameters `2 ^ 2 * (11 / 10) = 22 / 5` on `normalizedFirstExamplePoints`. -/
noncomputable def normalizedFirstExampleK : Fin 4 → ℝ := fun _ ↦ 22 / 5

/-- `normalizedFirstExamplePoints` and `normalizedFirstExampleK` arise directly from applying
`normalizeSimil` and `normalizeK` to the unit-square vertices
`![firstExampleA, firstExampleC, firstExampleD, firstExampleB]`. -/
theorem normalizedFirstExample_eq_normalizeSimil :
    let sq := ![firstExampleA, firstExampleC, firstExampleD, firstExampleB]
    normalizedFirstExamplePoints = normalizeSimil sq ∘ sq ∧
      normalizedFirstExampleK = normalizeK sq firstExampleK := by
  dsimp only
  let sq := ![firstExampleA, firstExampleC, firstExampleD, firstExampleB]
  have hnorm : ‖sq 1 - sq 0‖ ^ 2 = 4 := by
    rw [norm_sub_sq_eq_coords]
    simp [sq]
    norm_num
  refine ⟨?_, ?_⟩
  · ext i j
    rw [normalizedFirstExamplePoints]
    change (![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i j =
      normalizeSimil sq (sq i) j
    fin_cases i <;> fin_cases j <;>
      simp only [sq, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, normalizeSimil_apply_zero, normalizeSimil_apply_one, neg_sub] <;>
      rw [norm_sub_sq_eq_coords] <;>
      norm_num
  · ext i
    simp only [normalizedFirstExampleK, normalizeK_apply, firstExampleK_apply]
    rw [norm_sub_sq_eq_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- `normalizedFirstExamplePoints` satisfies `NoThreeCollinear`. -/
theorem normalizedFirstExample_noThreeCollinear :
    NoThreeCollinear normalizedFirstExamplePoints := by
  rw [noThreeCollinear_def]
  intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  rw [not_collinear_triple_iff_planarDet_ne_zero, normalizedFirstExamplePoints]
  change planarDet
    ((![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i₁)
    ((![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i₂)
    ((![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i₃) ≠ 0
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    simp at h₁₂ h₁₃ h₂₃ <;>
    simp [planarDet_def]

/-- `normalizedFirstExamplePoints` with `normalizedFirstExampleK` satisfies
`NoThreeCirclesCommonPoint`. -/
theorem normalizedFirstExample_noThreeCirclesCommonPoint :
    NoThreeCirclesCommonPoint normalizedFirstExamplePoints normalizedFirstExampleK := by
  let sq := ![firstExampleA, firstExampleC, firstExampleD, firstExampleB]
  have h01 : sq 0 ≠ sq 1 := by
    intro h
    have h0 := congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) h
    simp [sq] at h0
    norm_num at h0
  have hCsq : NoThreeCirclesCommonPoint sq firstExampleK := by
    rw [noThreeCirclesCommonPoint_def]
    intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
    let σ : Fin 4 → Fin 4 := ![0, 2, 3, 1]
    have hσ : Function.Injective σ := by decide
    have hsq_eq : ∀ i : Fin 4, sq i = firstExamplePoints (σ i) := fun i ↦ by
      fin_cases i <;> rfl
    simp only [hsq_eq, firstExampleK_apply]
    simpa [firstExampleK_apply] using
      firstExample_noThreeCirclesCommonPoint (hσ.ne h₁₂) (hσ.ne h₁₃) (hσ.ne h₂₃)
  obtain ⟨hP, hK⟩ := normalizedFirstExample_eq_normalizeSimil
  rw [hP, hK]
  exact noThreeCirclesCommonPoint_normalizeSimil h01 hCsq

/-- Counterexample on the normalized unit square (`c₁ = 1, c₂ = 1, k = 22/5`) showing that
`elimPolyHTopCoeff` (`123687168 / 15625`) differs from the compiled display
`(c₁^2 + c₂^2 - 2 c₁ + 1)((c₁^2 + c₂^2) k_A - 2 c₁ k_A + 1)` (`1`) at line 509. -/
theorem elimPolyHTopCoeff_ne_compiled_display :
    elimPolyHTopCoeff 1 1 (22 / 5) (22 / 5) (22 / 5) ≠
      (((1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 + 1) *
        ((1 ^ 2 + 1 ^ 2) * (22 / 5) - 2 * 1 * (22 / 5) + 1) : ℂ) := by
  rw [elimPolyHTopCoeff_def]
  norm_num

/-- Counterexample on the normalized unit square (`c₁ = 1, c₂ = 1, d₁ = 0, d₂ = 1, k = 22/5`)
showing that `elimPolyFTopCoeff` (`0`) differs from the compiled display (`-10648 / 125`) in
`\label{eq091224}` at line 543. -/
theorem elimPolyFTopCoeff_ne_compiled_display :
    elimPolyFTopCoeff 1 1 0 1 (22 / 5) (22 / 5) (22 / 5) (22 / 5) ≠
      ((22 / 5 : ℂ) * (22 / 5) * (22 / 5) * (22 / 5) *
          (((1 : ℝ) ^ 2 + 1 ^ 2) * 1 - (0 ^ 2 + 1 ^ 2) * 1 - 1 * 1 + 1 * 0) +
        (22 / 5) * (22 / 5) * (22 / 5) * (1 * 0 - 1 * 1 + 1 - 1)) := by
  rw [elimPolyFTopCoeff_def]
  norm_num

/-! ### 2. Zero-dimensional algebraic set `gammaBarAlgebraicSet` and finiteness theorems -/

/-- Algebraic set in `ℂ⁴` cut out by `elimPolyH = 0`, `elimPolyF = 0`, the $4 \times 4$ linear
determinant syzygy `(\ref{eqEB1071224})`, and the quadratic relation `(\ref{eqG1071224})`. -/
def gammaBarAlgebraicSet (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) : Set (Fin 4 → ℂ) :=
  {g | MvPolynomial.eval ![g 0, g 1, g 2] (elimPolyH c₁ c₂ kA kB kC) = 0 ∧
    MvPolynomial.eval g (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD) = 0 ∧
    (gammaMatrix (normConfigPoints c₁ c₂ d₁ d₂)
      ![g 0, g 1 - 1, g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ),
        g 3 - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ)]).det = 0 ∧
    gammaQuadRel (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![c₁, c₂])
      (g 0) (g 1 - 1) (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) = 0}

/-- Tuple `(gammaBarVal (P 0) (k 0) Y, ..., gammaBarVal (P 3) (k 3) Y)` in `Fin 4 → ℂ`. -/
noncomputable def gammaBarTuple (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ)
    (Y : Fin 2 → ℂ) : Fin 4 → ℂ :=
  fun i ↦ gammaBarVal (P i) (k i) Y

/-- For any normalized complex solution `(X, Y)` of System (*) with `c₂ ≠ 0`, `gammaBarTuple ... Y`
lies in `gammaBarAlgebraicSet`. -/
theorem IsComplexSystemSolution.gammaBarTuple_mem_gammaBarAlgebraicSet
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X Y) :
    gammaBarTuple (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] Y ∈
      gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD := by
  have hvec4 : gammaBarTuple (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] Y =
      ![gammaBarVal (WithLp.toLp 2 ![0, 0]) kA Y, gammaBarVal (WithLp.toLp 2 ![1, 0]) kB Y,
        gammaBarVal (WithLp.toLp 2 ![c₁, c₂]) kC Y,
        gammaBarVal (WithLp.toLp 2 ![d₁, d₂]) kD Y] := by ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.eval_elimPolyH_eq_zero hc₂
  · rw [hvec4]; exact h.eval_elimPolyF_eq_zero
  · exact h.normalized_det_gammaMatrix_eq_zero
  · exact h.normalized_gammaQuadRel_eq_zero

/-- The map `(X, Y) ↦ gammaBarTuple ... Y` is injective on normalized complex solutions of
System (*) whenever `c₂ ≠ 0`. -/
theorem injOn_gammaBarTuple_normalized {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) :
    Set.InjOn
      (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        gammaBarTuple (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] p.2)
      {p : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
        IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] p.1 p.2} := by
  rintro ⟨X₁, Y₁⟩ h₁ ⟨X₂, Y₂⟩ h₂ heq
  have hsol₁ : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X₁ Y₁ := h₁
  have hsol₂ : IsComplexSystemSolution (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] X₂ Y₂ := h₂
  have hg0 : gammaBarVal !₂[0, 0] kA Y₁ = gammaBarVal !₂[0, 0] kA Y₂ := congr_fun heq 0
  have hg1 : gammaBarVal !₂[1, 0] kB Y₁ = gammaBarVal !₂[1, 0] kB Y₂ := congr_fun heq 1
  have hg2 : gammaBarVal !₂[c₁, c₂] kC Y₁ = gammaBarVal !₂[c₁, c₂] kC Y₂ := congr_fun heq 2
  have hY0 : Y₁ 0 = Y₂ 0 := by
    rw [hsol₁.normalized_coord_zero_eq, hsol₂.normalized_coord_zero_eq, hg0, hg1]
  have hY1 : Y₁ 1 = Y₂ 1 := by
    rw [hsol₁.normalized_coord_one_eq hc₂, hsol₂.normalized_coord_one_eq hc₂, hg0, hg2, hY0]
  have hY : Y₁ = Y₂ := funext (Fin.forall_fin_two.mpr ⟨hY0, hY1⟩)
  have hcol : ¬ Collinear ℝ ({(normConfigPoints c₁ c₂ d₁ d₂) 0, (normConfigPoints c₁ c₂ d₁ d₂) 1,
      (normConfigPoints c₁ c₂ d₁ d₂) 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [not_collinear_triple_iff_planarDet_ne_zero]
    change planarDet (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![c₁, c₂]) ≠ 0
    simpa [planarDet_def] using hc₂
  exact Prod.ext (eq_of_isComplexSystemSolution_of_not_collinear hcol hsol₁ (hY ▸ hsol₂)) hY

/-- Linear polynomial expressing $c_2 \bar{\Gamma}_D$ in terms of $(\bar{\Gamma}_A, \bar{\Gamma}_B,
\bar{\Gamma}_C)$ from `(\ref{eqEB1071224})`. -/
noncomputable def elimLinearDNumer (c₁ c₂ d₁ d₂ : ℝ) : MvPolynomial (Fin 3) ℂ :=
  let gA := MvPolynomial.X (0 : Fin 3)
  let gB := MvPolynomial.X (1 : Fin 3)
  let gC := MvPolynomial.X (2 : Fin 3)
  MvPolynomial.C (((c₂ - d₂ + c₁ * d₂ - c₂ * d₁ : ℝ) : ℂ)) * gA -
    MvPolynomial.C (((c₁ * d₂ - c₂ * d₁ : ℝ) : ℂ)) * (gB - 1) +
    MvPolynomial.C ((d₂ : ℂ)) * (gC - MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) +
    MvPolynomial.C ((c₂ : ℂ) * ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ))

private lemma totalDegree_elimLinearDNumer_le (c₁ c₂ d₁ d₂ : ℝ) :
    (elimLinearDNumer c₁ c₂ d₁ d₂).totalDegree ≤ 1 := by
  have hC : ∀ a : ℂ, (MvPolynomial.C a : MvPolynomial (Fin 3) ℂ).totalDegree ≤ 1 := fun a ↦ by
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  dsimp only [elimLinearDNumer]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hC _))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_C_mul_le _ _).trans (by simp)
    · exact (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le' _ _).trans (by simp))
  · exact (totalDegree_C_mul_le _ _).trans
      ((totalDegree_sub_le' _ _).trans (max_le (by simp) (hC _)))

/-- Vanishing of the $4 \times 4$ determinant `(\ref{eqEB1071224})` is equivalent to the linear
equation $c_2 \bar{\Gamma}_D = \mathrm{elimLinearDNumer}(\bar{\Gamma}_A, \bar{\Gamma}_B,
\bar{\Gamma}_C)$. -/
theorem det_gammaMatrix_normConfig_eq_zero_iff (c₁ c₂ d₁ d₂ : ℝ) (g : Fin 4 → ℂ) :
    (gammaMatrix (normConfigPoints c₁ c₂ d₁ d₂)
      ![g 0, g 1 - 1, g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ),
        g 3 - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ)]).det = 0 ↔
      (c₂ : ℂ) * g 3 = MvPolynomial.eval ![g 0, g 1, g 2] (elimLinearDNumer c₁ c₂ d₁ d₂) := by
  rw [det_gammaMatrix_eq]
  change (planarDet (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![c₁, c₂])
        (WithLp.toLp 2 ![d₁, d₂]) : ℂ) * g 0 -
      (planarDet (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![c₁, c₂])
        (WithLp.toLp 2 ![d₁, d₂]) : ℂ) * (g 1 - 1) +
      (planarDet (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0])
        (WithLp.toLp 2 ![d₁, d₂]) : ℂ) * (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) -
      (planarDet (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0])
        (WithLp.toLp 2 ![c₁, c₂]) : ℂ) * (g 3 - ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ)) = 0 ↔ _
  dsimp only [elimLinearDNumer]
  simp only [planarDet_def, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
    map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  push_cast
  constructor <;> intro h <;> linear_combination -h

/-- The projection `g ↦ ![g 0, g 1, g 2]` is injective on `gammaBarAlgebraicSet` when `c₂ ≠ 0`. -/
theorem injOn_proj3_gammaBarAlgebraicSet {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) :
    Set.InjOn (fun g : Fin 4 → ℂ ↦ ![g 0, g 1, g 2])
      (gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD) := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  intro g₁ hg₁ g₂ hg₂ hproj
  have h0 : g₁ 0 = g₂ 0 := congr_fun hproj 0
  have h1 : g₁ 1 = g₂ 1 := congr_fun hproj 1
  have h2 : g₁ 2 = g₂ 2 := congr_fun hproj 2
  have hd₁ := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g₁).mp hg₁.2.2.1
  have hd₂ := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g₂).mp hg₂.2.2.1
  have h3 : g₁ 3 = g₂ 3 := mul_left_cancel₀ hc₂C (by rw [hd₁, hd₂, h0, h1, h2])
  ext i; fin_cases i <;> assumption

/-- Reduced degree-$4$ polynomial in `(Γ̄_A, Γ̄_B, Γ̄_C)` obtained by eliminating `Γ̄_D` from
`elimPolyF` via `c₂ * Γ̄_D = elimLinearDNumer`. -/
noncomputable def elimPolyFReduced (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) : MvPolynomial (Fin 3) ℂ :=
  let gA := MvPolynomial.X (0 : Fin 3)
  let gB := MvPolynomial.X (1 : Fin 3)
  let gC := MvPolynomial.X (2 : Fin 3)
  let dA := MvPolynomial.C (kA : ℂ) * gA - 1
  let dB := MvPolynomial.C (kB : ℂ) * gB - 1
  let dC := MvPolynomial.C (kC : ℂ) * gC - 1
  let dD_scaled := MvPolynomial.C (kD : ℂ) * elimLinearDNumer c₁ c₂ d₁ d₂ - MvPolynomial.C (c₂ : ℂ)
  let numY1 := gA * dB - gB * dA + dA * dB
  let u0 := dB * (-MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC + gC * dA - gA * dC) +
    MvPolynomial.C (c₁ : ℂ) * dC * numY1
  let v0_scaled := dB * (-MvPolynomial.C ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) * dA * dD_scaled +
      elimLinearDNumer c₁ c₂ d₁ d₂ * dA - gA * dD_scaled) +
    MvPolynomial.C (d₁ : ℂ) * dD_scaled * numY1
  MvPolynomial.C (c₂ : ℂ) * dC * v0_scaled - MvPolynomial.C (d₂ : ℂ) * dD_scaled * u0

/-- `elimPolyFReduced` has total degree at most `4`. -/
theorem totalDegree_elimPolyFReduced_le (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) :
    (elimPolyFReduced c₁ c₂ d₁ d₂ kA kB kC kD).totalDegree ≤ 4 := by
  dsimp only [elimPolyFReduced]
  have hdA := totalDegree_linear_sub_one kA (0 : Fin 3)
  have hdB := totalDegree_linear_sub_one kB (1 : Fin 3)
  have hdC := totalDegree_linear_sub_one kC (2 : Fin 3)
  have hL := totalDegree_elimLinearDNumer_le c₁ c₂ d₁ d₂
  have hdD : (MvPolynomial.C (kD : ℂ) * elimLinearDNumer c₁ c₂ d₁ d₂ -
      MvPolynomial.C (c₂ : ℂ)).totalDegree ≤ 1 :=
    (totalDegree_sub_le' _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans hL) (by simp))
  have hY1 := totalDegree_elimCross_le (i := (0 : Fin 3)) (j := (1 : Fin 3)) hdA hdB
  have hu := totalDegree_elimTermU_le (gA := MvPolynomial.X (0 : Fin 3))
    (gT := MvPolynomial.X (2 : Fin 3)) c₁ c₂ hdA hdB hdC (by simp) (by simp) hY1
  have hv := totalDegree_elimTermU_le (gA := MvPolynomial.X (0 : Fin 3))
    (gT := elimLinearDNumer c₁ c₂ d₁ d₂) d₁ d₂ hdA hdB hdD (by simp) hL hY1
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  · rw [mul_assoc]
    exact (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_mul _ _).trans (by omega))

/-- `elimPolyFReduced` vanishes on `![g 0, g 1, g 2]` for every `g ∈ gammaBarAlgebraicSet`. -/
theorem eval_elimPolyFReduced_eq_zero_of_mem_gammaBarAlgebraicSet
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} {g : Fin 4 → ℂ}
    (hg : g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD) :
    MvPolynomial.eval ![g 0, g 1, g 2] (elimPolyFReduced c₁ c₂ d₁ d₂ kA kB kC kD) = 0 := by
  have hL := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g).mp hg.2.2.1
  have hv0 : (![g 0, g 1, g 2] : Fin 3 → ℂ) 0 = g 0 := rfl
  have hv1 : (![g 0, g 1, g 2] : Fin 3 → ℂ) 1 = g 1 := rfl
  have hv2 : (![g 0, g 1, g 2] : Fin 3 → ℂ) 2 = g 2 := rfl
  have hscaled : MvPolynomial.eval ![g 0, g 1, g 2] (elimPolyFReduced c₁ c₂ d₁ d₂ kA kB kC kD) =
      (c₂ : ℂ) * MvPolynomial.eval g (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD) := by
    change MvPolynomial.eval ![g 0, g 1, g 2] (elimPolyFReduced c₁ c₂ d₁ d₂ kA kB kC kD) =
      (c₂ : ℂ) * MvPolynomial.eval g
        (MvPolynomial.C (c₂ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
            ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
              (-MvPolynomial.C ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) *
                (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) +
                MvPolynomial.X 3 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
                MvPolynomial.X 0 * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1)) +
              MvPolynomial.C (d₁ : ℂ) * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) *
                (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
                  MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
                  (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                    (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1))) -
          MvPolynomial.C (d₂ : ℂ) * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) *
            ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
              (-MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
                (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) +
                MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
                MvPolynomial.X 0 * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) +
              MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
                (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
                  MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
                  (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                    (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1))))
    dsimp only [elimPolyFReduced]
    simp only [map_add, map_sub, map_mul, map_neg, map_one,
      MvPolynomial.eval_C, MvPolynomial.eval_X, hv0, hv1, hv2, ← hL]
    ring
  rw [hscaled, hg.2.1, mul_zero]

/-- Linear coefficient in $\bar{\Gamma}_C$ of the quadratic relation `(\ref{eqG1071224})`. -/
noncomputable def elimQuadCLinear (c₁ c₂ : ℝ) : MvPolynomial (Fin 2) ℂ :=
  let gA := MvPolynomial.X (0 : Fin 2)
  let gB := MvPolynomial.X (1 : Fin 2)
  MvPolynomial.C (-2 : ℂ) *
    (MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + gA + MvPolynomial.C (c₁ : ℂ) * (gB - 1 - gA))

/-- Constant term (independent of $\bar{\Gamma}_C$) in the quadratic relation
`(\ref{eqG1071224})`. -/
noncomputable def elimQuadCConst (c₁ c₂ : ℝ) : MvPolynomial (Fin 2) ℂ :=
  let gA := MvPolynomial.X (0 : Fin 2)
  let gB := MvPolynomial.X (1 : Fin 2)
  let s :=
    MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + gA + MvPolynomial.C (c₁ : ℂ) * (gB - 1 - gA)
  (-MvPolynomial.C (c₂ : ℂ) * (gB - 1 - gA)) ^ 2 + s ^ 2 - MvPolynomial.C (4 * (c₂ : ℂ) ^ 2) * gA

/-- Monic quadratic polynomial in $X_2 = \bar{\Gamma}_C$ representing `(\ref{eqG1071224})`. -/
noncomputable def elimQuadC (c₁ c₂ : ℝ) : MvPolynomial (Fin 3) ℂ :=
  let ι : Fin 2 → Fin 3 := Fin.castLE (by decide)
  MvPolynomial.X 2 ^ 2 +
    MvPolynomial.rename ι (elimQuadCLinear c₁ c₂) * MvPolynomial.X 2 +
    MvPolynomial.rename ι (elimQuadCConst c₁ c₂)

private lemma eval_rename_castLE (u : Fin 3 → ℂ) (q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval u (MvPolynomial.rename (Fin.castLE (by decide)) q) =
      MvPolynomial.eval ![u 0, u 1] q := by
  have hcomp : u ∘ Fin.castLE (by decide) = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [MvPolynomial.eval_rename, hcomp]

/-- Evaluating `elimQuadC c₁ c₂` at `![g₀, g₁, g₂]` reproduces `(\ref{eqG1071224})`. -/
theorem eval_elimQuadC_eq_gammaQuadRel (c₁ c₂ : ℝ) (g₀ g₁ g₂ : ℂ) :
    MvPolynomial.eval ![g₀, g₁, g₂] (elimQuadC c₁ c₂) =
      gammaQuadRel (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![c₁, c₂])
        g₀ (g₁ - 1) (g₂ - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) := by
  have hnorm0 : ‖(WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by
    have h0 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i; fin_cases i <;> rfl
    rw [h0, norm_zero, sq, mul_zero]
  dsimp only [elimQuadC, elimQuadCLinear, elimQuadCConst]
  simp only [gammaQuadRel_def, cramerDetX0_eq, cramerDetX1_eq,
    planarDet_def, map_add, map_sub, map_mul, map_pow, map_neg, map_one, eval_rename_castLE,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm0]
  push_cast
  ring

/-- Bivariate resultant eliminating $\bar{\Gamma}_C$ between a linear remainder
$A \bar{\Gamma}_C + B$ and the monic quadratic `elimQuadC`. -/
noncomputable def elimQuadResultant (c₁ c₂ : ℝ) (A B : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  B ^ 2 - elimQuadCLinear c₁ c₂ * A * B + elimQuadCConst c₁ c₂ * A ^ 2

/-- `elimQuadResultant` vanishes at `(u 0, u 1)` whenever `elimQuadC` and `A * u 2 + B` vanish. -/
theorem eval_elimQuadResultant_eq_zero {c₁ c₂ : ℝ} {A B : MvPolynomial (Fin 2) ℂ}
    {u : Fin 3 → ℂ} (hq : MvPolynomial.eval u (elimQuadC c₁ c₂) = 0)
    (hlin : MvPolynomial.eval ![u 0, u 1] A * u 2 + MvPolynomial.eval ![u 0, u 1] B = 0) :
    MvPolynomial.eval ![u 0, u 1] (elimQuadResultant c₁ c₂ A B) = 0 := by
  have hq' : u 2 ^ 2 + MvPolynomial.eval ![u 0, u 1] (elimQuadCLinear c₁ c₂) * u 2 +
      MvPolynomial.eval ![u 0, u 1] (elimQuadCConst c₁ c₂) = 0 := by
    simpa [elimQuadC, eval_rename_castLE] using hq
  simp only [elimQuadResultant, map_sub, map_add, map_mul, map_pow]
  linear_combination
    (MvPolynomial.eval ![u 0, u 1] B - MvPolynomial.eval ![u 0, u 1] A * u 2 -
      MvPolynomial.eval ![u 0, u 1] (elimQuadCLinear c₁ c₂) * MvPolynomial.eval ![u 0, u 1] A) *
      hlin +
    (MvPolynomial.eval ![u 0, u 1] A ^ 2) * hq'

/-- Transfer of any finite cardinality bound `≤ N` on `gammaBarAlgebraicSet` to the complex
solution set of System (*) under `NoThreeCollinear P`. -/
theorem ncard_complexSystemSolutions_le_of_gammaBarAlgebraicSet
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} (hP : NoThreeCollinear P) {N : ℕ}
    (halg_fin :
      (gammaBarAlgebraicSet ((normalizeSimil P (P 2)) 0) ((normalizeSimil P (P 2)) 1)
        ((normalizeSimil P (P 3)) 0) ((normalizeSimil P (P 3)) 1)
        (normalizeK P k 0) (normalizeK P k 1) (normalizeK P k 2) (normalizeK P k 3)).Finite)
    (halg_card :
      (gammaBarAlgebraicSet ((normalizeSimil P (P 2)) 0) ((normalizeSimil P (P 2)) 1)
        ((normalizeSimil P (P 3)) 0) ((normalizeSimil P (P 3)) 1)
        (normalizeK P k 0) (normalizeK P k 1) (normalizeK P k 2) (normalizeK P k 3)).ncard ≤ N) :
    {p : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k p.1 p.2}.Finite ∧
      {p : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k p.1 p.2}.ncard ≤ N := by
  have h01 : P 0 ≠ P 1 := hP.injective.ne (by decide)
  have hc₂ : (normalizeSimil P (P 2)) 1 ≠ 0 := normalizeSimil_apply_two_one_ne_zero hP
  let P' := normalizeSimil P ∘ P
  let k' := normalizeK P k
  have hk'_eq : k' = ![normalizeK P k 0, normalizeK P k 1, normalizeK P k 2, normalizeK P k 3] := by
    ext i; fin_cases i <;> rfl
  let Sol := {p : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k p.1 p.2}
  let Sol' := {p : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P' k' p.1 p.2}
  let φ : (Fin 2 → ℂ) × (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
    fun p ↦ (normalizeComplexSimil P p.1, normalizeComplexSimil P p.2)
  have hφ_inj : Function.Injective φ :=
    (normalizeComplexSimil_leftInverse h01).injective.prodMap
      (normalizeComplexSimil_leftInverse h01).injective
  have hφ_maps : Set.MapsTo φ Sol Sol' := fun p hp ↦
    (isComplexSystemSolution_normalizeComplexSimil_iff h01).mpr hp
  let ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ) → Fin 4 → ℂ :=
    fun p ↦ gammaBarTuple (normConfigPoints ((normalizeSimil P (P 2)) 0)
      ((normalizeSimil P (P 2)) 1) ((normalizeSimil P (P 3)) 0) ((normalizeSimil P (P 3)) 1))
      ![normalizeK P k 0, normalizeK P k 1, normalizeK P k 2, normalizeK P k 3] p.2
  have hSol'_eq : Sol' = {p : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
      IsComplexSystemSolution
        (normConfigPoints ((normalizeSimil P (P 2)) 0) ((normalizeSimil P (P 2)) 1)
          ((normalizeSimil P (P 3)) 0) ((normalizeSimil P (P 3)) 1))
        ![normalizeK P k 0, normalizeK P k 1, normalizeK P k 2, normalizeK P k 3] p.1 p.2} := by
    ext p
    simp [Sol', P', normConfigPoints_of_normalizeSimil h01, hk'_eq]
  have hψ_inj : Set.InjOn ψ Sol' := by
    rw [hSol'_eq]; exact injOn_gammaBarTuple_normalized hc₂
  have hψ_maps : Set.MapsTo ψ Sol'
      (gammaBarAlgebraicSet ((normalizeSimil P (P 2)) 0) ((normalizeSimil P (P 2)) 1)
        ((normalizeSimil P (P 3)) 0) ((normalizeSimil P (P 3)) 1)
        (normalizeK P k 0) (normalizeK P k 1) (normalizeK P k 2) (normalizeK P k 3)) := by
    intro p hp
    rw [hSol'_eq] at hp
    exact hp.gammaBarTuple_mem_gammaBarAlgebraicSet hc₂
  have hcomp_inj : Set.InjOn (ψ ∘ φ) Sol := hψ_inj.comp hφ_inj.injOn hφ_maps
  have hcomp_maps : Set.MapsTo (ψ ∘ φ) Sol
      (gammaBarAlgebraicSet ((normalizeSimil P (P 2)) 0) ((normalizeSimil P (P 2)) 1)
        ((normalizeSimil P (P 3)) 0) ((normalizeSimil P (P 3)) 1)
        (normalizeK P k 0) (normalizeK P k 1) (normalizeK P k 2) (normalizeK P k 3)) :=
    fun p hp ↦ hψ_maps (hφ_maps hp)
  exact ⟨(halg_fin.subset hcomp_maps.image_subset).of_finite_image hcomp_inj,
    (Set.ncard_le_ncard_of_injOn (ψ ∘ φ) hcomp_maps hcomp_inj halg_fin).trans halg_card⟩

/-! ### 3. Unconditional finiteness of `systemVariety` and `gammaBarAlgebraicSet` -/

private lemma eval_isotropicLine_gammaDenomPoly2
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ)
    (i m : Fin 4) {ε : ℂ} (hε : ε ^ 2 = -1) (t : ℂ) :
    MvPolynomial.eval ![(P i 0 : ℂ) + t, (P i 1 : ℂ) + ε * t]
        (gammaDenomPoly2 (P m) (k m)) =
      2 * (k m : ℂ) * (((P i 0 - P m 0 : ℝ) : ℂ) + ε * ((P i 1 - P m 1 : ℝ) : ℂ)) * t +
        ((k m : ℂ) * (((P i 0 - P m 0 : ℝ) : ℂ) ^ 2 + ((P i 1 - P m 1 : ℝ) : ℂ) ^ 2) - 1) := by
  simp only [eval_gammaDenomPoly2, complexDistSq_def, embedRealPlane_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_sub]
  linear_combination (k m : ℂ) * t ^ 2 * hε

private lemma isotropicLine_slope_ne_zero
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hk : ∀ j : Fin 4, k j ≠ 0)
    {i m : Fin 4} (hmi : m ≠ i) {ε : ℂ} (hε : ε ^ 2 = -1) :
    2 * (k m : ℂ) * (((P i 0 - P m 0 : ℝ) : ℂ) + ε * ((P i 1 - P m 1 : ℝ) : ℂ)) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hk m))) ?_
  intro h0
  have hdiff : ((P i 0 : ℂ) - (P m 0 : ℂ)) = -ε * ((P i 1 : ℂ) - (P m 1 : ℂ)) := by
    push_cast at h0
    linear_combination h0
  have hsq : (((P i 0 - P m 0) ^ 2 + (P i 1 - P m 1) ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [hdiff]
    linear_combination ((P i 1 : ℂ) - (P m 1 : ℂ)) ^ 2 * hε
  have hreal : (P i 0 - P m 0) ^ 2 + (P i 1 - P m 1) ^ 2 = 0 := Complex.ofReal_eq_zero.mp hsq
  rw [← norm_sub_sq_eq_coords] at hreal
  exact norm_sub_sq_ne_zero (hP.injective.ne hmi.symm) hreal

private lemma clearedGammaDetPoly_ne_zero_of_unique_denom_zero
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P)
    {Y : Fin 2 → ℂ} {j₀ : Fin 4}
    (hzero : MvPolynomial.eval Y (gammaDenomPoly2 (P j₀) (k j₀)) = 0)
    (hne : ∀ j : Fin 4, j ≠ j₀ → MvPolynomial.eval Y (gammaDenomPoly2 (P j) (k j)) ≠ 0) :
    MvPolynomial.eval Y (clearedGammaDetPoly P k) ≠ 0 := by
  have hnum : MvPolynomial.eval Y (gammaNumerPoly2 (P j₀) (k j₀)) ≠ 0 := by
    rw [eval_gammaNumerPoly2, ← eval_gammaDenomPoly2, hzero, mul_zero, sub_zero]
    intro hdist
    have h0 := hzero
    rw [eval_gammaDenomPoly2, hdist, mul_zero, zero_sub] at h0
    exact neg_ne_zero.mpr one_ne_zero h0
  rw [clearedGammaDetPoly_def]
  simp only [map_sub, map_add, map_mul, MvPolynomial.eval_C]
  fin_cases j₀
  · have hzero' : MvPolynomial.eval Y (gammaDenomPoly2 (P 0) (k 0)) = 0 := hzero
    have hnum' : MvPolynomial.eval Y (gammaNumerPoly2 (P 0) (k 0)) ≠ 0 := hnum
    have h1 := hne 1 (by decide); have h2 := hne 2 (by decide); have h3 := hne 3 (by decide)
    have hdet : (planarDet (P 1) (P 2) (P 3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hP.planarDet_ne_zero (by decide) (by decide) (by decide))
    rw [hzero']; simp only [mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hdet hnum') h1) h2) h3
  · have hzero' : MvPolynomial.eval Y (gammaDenomPoly2 (P 1) (k 1)) = 0 := hzero
    have hnum' : MvPolynomial.eval Y (gammaNumerPoly2 (P 1) (k 1)) ≠ 0 := hnum
    have h0 := hne 0 (by decide); have h2 := hne 2 (by decide); have h3 := hne 3 (by decide)
    have hdet : (planarDet (P 0) (P 2) (P 3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hP.planarDet_ne_zero (by decide) (by decide) (by decide))
    rw [hzero']; simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hdet h0) hnum') h2) h3
  · have hzero' : MvPolynomial.eval Y (gammaDenomPoly2 (P 2) (k 2)) = 0 := hzero
    have hnum' : MvPolynomial.eval Y (gammaNumerPoly2 (P 2) (k 2)) ≠ 0 := hnum
    have h0 := hne 0 (by decide); have h1 := hne 1 (by decide); have h3 := hne 3 (by decide)
    have hdet : (planarDet (P 0) (P 1) (P 3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hP.planarDet_ne_zero (by decide) (by decide) (by decide))
    rw [hzero']; simp only [mul_zero, zero_mul, sub_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hdet h0) h1) hnum') h3
  · have hzero' : MvPolynomial.eval Y (gammaDenomPoly2 (P 3) (k 3)) = 0 := hzero
    have hnum' : MvPolynomial.eval Y (gammaNumerPoly2 (P 3) (k 3)) ≠ 0 := hnum
    have h0 := hne 0 (by decide); have h1 := hne 1 (by decide); have h2 := hne 2 (by decide)
    have hdet : (planarDet (P 0) (P 1) (P 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hP.planarDet_ne_zero (by decide) (by decide) (by decide))
    rw [hzero']; simp only [mul_zero, add_zero, zero_sub]
    rw [neg_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hdet h0) h1) h2) hnum'

private lemma not_all_isotropicLine_roots_eq
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ j : Fin 4, k j ≠ 0)
    {m₁ m₂ m₃ : Fin 4} (h₁₂ : m₁ ≠ m₂) (h₁₃ : m₁ ≠ m₃) (h₂₃ : m₂ ≠ m₃)
    {Y : Fin 2 → ℂ}
    (hd₁ : MvPolynomial.eval Y (gammaDenomPoly2 (P m₁) (k m₁)) = 0)
    (hd₂ : MvPolynomial.eval Y (gammaDenomPoly2 (P m₂) (k m₂)) = 0)
    (hd₃ : MvPolynomial.eval Y (gammaDenomPoly2 (P m₃) (k m₃)) = 0) : False := by
  have hdist : ∀ r : Fin 4, MvPolynomial.eval Y (gammaDenomPoly2 (P r) (k r)) = 0 →
      complexDistSq Y (embedRealPlane (P r)) = ((1 / k r : ℝ) : ℂ) := by
    intro r hr
    rw [eval_gammaDenomPoly2, sub_eq_zero] at hr
    push_cast
    exact eq_one_div_of_mul_eq_one_right hr
  have h1 := hdist m₁ hd₁
  have h2 := hdist m₂ hd₂
  have h3 := hdist m₃ hd₃
  by_cases hY : Y ∈ Set.range embedRealPlane
  · obtain ⟨Q, rfl⟩ := hY
    have hcirc : ∀ r : Fin 4, complexDistSq (embedRealPlane Q) (embedRealPlane (P r)) =
        ((1 / k r : ℝ) : ℂ) → Q ∈ configCircle (P r) (k r) := by
      intro r hr
      rw [complexDistSq_embedRealPlane] at hr
      have hreal : ‖Q - P r‖ ^ 2 = 1 / k r := Complex.ofReal_injective hr
      rw [mem_configCircle_iff, hreal, mul_one_div_cancel (hk r)]
    exact hC.not_mem_three h₁₂ h₁₃ h₂₃ (hcirc m₁ h1) (hcirc m₂ h2) (hcirc m₃ h3)
  · have him : ∀ r : Fin 4, complexDistSq Y (embedRealPlane (P r)) = ((1 / k r : ℝ) : ℂ) →
        (complexDistSq Y (embedRealPlane (P r))).im = 0 := by
      intro r hr; rw [hr, Complex.ofReal_im]
    exact hP h₁₂ h₁₃ h₂₃
      (collinear_of_notMem_range_embedRealPlane_of_im_complexDistSq_eq_zero
        hY (him m₁ h1) (him m₂ h2) (him m₃ h3))

private lemma fin4_ne_pair_mem {a b c d x : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c ∨ x = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases x <;>
    simp_all

private lemma finite_isotropicLine_inter_clearedGammaDetPoly
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ j : Fin 4, k j ≠ 0) (i : Fin 4) {ε : ℂ} (hε : ε ^ 2 = -1) :
    {Y : Fin 2 → ℂ | (∃ t : ℂ, Y = ![(P i 0 : ℂ) + t, (P i 1 : ℂ) + ε * t]) ∧
      MvPolynomial.eval Y (clearedGammaDetPoly P k) = 0}.Finite := by
  classical
  let Yline : ℂ → Fin 2 → ℂ := fun t ↦ ![(P i 0 : ℂ) + t, (P i 1 : ℂ) + ε * t]
  let lineAlg : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval
      ![Polynomial.C (P i 0 : ℂ) + Polynomial.X,
        Polynomial.C (P i 1 : ℂ) + Polynomial.C ε * Polynomial.X]
  let q : Polynomial ℂ := lineAlg (clearedGammaDetPoly P k)
  have hq_eval : ∀ t : ℂ, q.eval t = MvPolynomial.eval (Yline t) (clearedGammaDetPoly P k) := by
    intro t
    change (Polynomial.evalRingHom t).comp lineAlg.toRingHom (clearedGammaDetPoly P k) =
      MvPolynomial.eval (Yline t) (clearedGammaDetPoly P k)
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_))
      (clearedGammaDetPoly P k)
    · simp [lineAlg]
    · fin_cases j <;> simp [lineAlg, Yline]
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hvan : ∀ t : ℂ, MvPolynomial.eval (Yline t) (clearedGammaDetPoly P k) = 0 := fun t ↦ by
      rw [← hq_eval t, hq0, Polynomial.eval_zero]
    let slope : Fin 4 → ℂ := fun m ↦
      2 * (k m : ℂ) * (((P i 0 - P m 0 : ℝ) : ℂ) + ε * ((P i 1 - P m 1 : ℝ) : ℂ))
    let const : Fin 4 → ℂ := fun m ↦
      (k m : ℂ) * (((P i 0 - P m 0 : ℝ) : ℂ) ^ 2 + ((P i 1 - P m 1 : ℝ) : ℂ) ^ 2) - 1
    let root : Fin 4 → ℂ := fun m ↦ -const m / slope m
    have hden_iff : ∀ {m : Fin 4} (hmi : m ≠ i) (t : ℂ),
        MvPolynomial.eval (Yline t) (gammaDenomPoly2 (P m) (k m)) = 0 ↔ t = root m := by
      intro m hmi t
      have hsl := isotropicLine_slope_ne_zero hP hk hmi hε
      dsimp only [Yline]
      rw [eval_isotropicLine_gammaDenomPoly2 P k i m hε t]
      change slope m * t + const m = 0 ↔ t = -const m / slope m
      rw [eq_div_iff hsl]
      constructor <;> intro h <;> linear_combination h
    have hden_self : ∀ t : ℂ, MvPolynomial.eval (Yline t) (gammaDenomPoly2 (P i) (k i)) ≠ 0 := by
      intro t
      dsimp only [Yline]
      rw [eval_isotropicLine_gammaDenomPoly2 P k i i hε t]
      simp
    have htri : ∀ {m₁ m₂ m₃ : Fin 4}, m₁ ≠ i → m₂ ≠ i → m₃ ≠ i →
        m₁ ≠ m₂ → m₁ ≠ m₃ → m₂ ≠ m₃ → False := by
      intro m₁ m₂ m₃ hm₁ hm₂ hm₃ h₁₂ h₁₃ h₂₃
      have hnot_all : ¬ (root m₁ = root m₂ ∧ root m₁ = root m₃) := by
        rintro ⟨heq₂, heq₃⟩
        exact not_all_isotropicLine_roots_eq hP hC hk h₁₂ h₁₃ h₂₃
          ((hden_iff hm₁ (root m₁)).mpr rfl)
          ((hden_iff hm₂ (root m₁)).mpr heq₂)
          ((hden_iff hm₃ (root m₁)).mpr heq₃)
      have h_unique : ∀ {a b c : Fin 4}, a ≠ i → b ≠ i → c ≠ i →
          a ≠ b → a ≠ c → b ≠ c → root a ≠ root b → root a ≠ root c → False := by
        intro a b c ha hb hc hab hac hbc hne_b hne_c
        refine clearedGammaDetPoly_ne_zero_of_unique_denom_zero hP
          ((hden_iff ha (root a)).mpr rfl) ?_ (hvan (root a))
        intro j hj
        by_cases hji : j = i
        · subst hji; exact hden_self _
        · rcases fin4_ne_pair_mem ha hab hac hb.symm hc.symm hbc hj hji with rfl | rfl
          · exact fun h ↦ hne_b ((hden_iff hb (root a)).mp h)
          · exact fun h ↦ hne_c ((hden_iff hc (root a)).mp h)
      by_cases heq₂ : root m₁ = root m₂
      · have heq₃ : root m₁ ≠ root m₃ := fun h ↦ hnot_all ⟨heq₂, h⟩
        exact h_unique hm₃ hm₁ hm₂ h₁₃.symm h₂₃.symm h₁₂ heq₃.symm (heq₂ ▸ heq₃).symm
      · by_cases heq₃ : root m₁ = root m₃
        · exact h_unique hm₂ hm₁ hm₃ h₁₂.symm h₂₃ h₁₃ (Ne.symm heq₂) (heq₃ ▸ Ne.symm heq₂)
        · exact h_unique hm₁ hm₂ hm₃ h₁₂ h₁₃ h₂₃ heq₂ heq₃
    fin_cases i
    · exact htri (m₁ := 1) (m₂ := 2) (m₃ := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact htri (m₁ := 0) (m₂ := 2) (m₃ := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact htri (m₁ := 0) (m₂ := 1) (m₃ := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact htri (m₁ := 0) (m₂ := 1) (m₃ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine (q.roots.toFinset.image Yline).finite_toSet.subset ?_
  rintro Y ⟨⟨t, rfl⟩, hdet⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr ?_), rfl⟩
  rw [Polynomial.IsRoot, hq_eval, hdet]

private lemma finite_nullDistSq_inter_clearedGammaDetPoly
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ j : Fin 4, k j ≠ 0) (i : Fin 4) :
    {Y : Fin 2 → ℂ | complexDistSq Y (embedRealPlane (P i)) = 0 ∧
      MvPolynomial.eval Y (clearedGammaDetPoly P k) = 0}.Finite := by
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hnI : (-Complex.I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  refine ((finite_isotropicLine_inter_clearedGammaDetPoly hP hC hk i hI).union
    (finite_isotropicLine_inter_clearedGammaDetPoly hP hC hk i hnI)).subset ?_
  rintro Y ⟨hdist, hdet⟩
  rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply] at hdist
  set t : ℂ := Y 0 - (P i 0 : ℂ)
  set u : ℂ := Y 1 - (P i 1 : ℂ)
  have hu2 : u ^ 2 = (Complex.I * t) ^ 2 := by
    linear_combination hdist - t ^ 2 * hI
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with hu | hu
  · left
    refine ⟨⟨t, ?_⟩, hdet⟩
    ext j; fin_cases j <;> simp [t]; linear_combination hu
  · right
    refine ⟨⟨t, ?_⟩, hdet⟩
    ext j; fin_cases j <;> simp [t]; linear_combination hu

/-- Under `NoThreeCollinear P`, `NoThreeCirclesCommonPoint P k`, and `∀ i, k i ≠ 0`, the affine
system variety `systemVariety P k` in `ℂ⁴` is finite. -/
theorem finite_systemVariety
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    (systemVariety P k).Finite := by
  let V_reg := {v ∈ systemVariety P k |
    ∀ i : Fin 4, complexDistSq ![v 2, v 3] (embedRealPlane (P i)) ≠ 0}
  let V_null : Fin 4 → Set (Fin 4 → ℂ) := fun i ↦
    {v ∈ systemVariety P k | complexDistSq ![v 2, v 3] (embedRealPlane (P i)) = 0}
  have hsub : systemVariety P k ⊆ V_reg ∪ ⋃ i : Fin 4, V_null i := by
    intro v hv
    by_cases hreg : ∀ i : Fin 4, complexDistSq ![v 2, v 3] (embedRealPlane (P i)) ≠ 0
    · exact Or.inl ⟨hv, hreg⟩
    · push Not at hreg
      obtain ⟨i, hi⟩ := hreg
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hv, hi⟩)
  have hreg_fin : V_reg.Finite := by
    let φ : (Fin 4 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ) := fun v ↦ (![v 0, v 1], ![v 2, v 3])
    have hφ_inj : Function.Injective φ := by
      intro v₁ v₂ heq
      ext j; fin_cases j
      · exact congrFun (congrArg Prod.fst heq) 0
      · exact congrFun (congrArg Prod.fst heq) 1
      · exact congrFun (congrArg Prod.snd heq) 0
      · exact congrFun (congrArg Prod.snd heq) 1
    have hφ_maps : Set.MapsTo φ V_reg
        {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k XY.1 XY.2} := by
      rintro v ⟨hv, hreg⟩
      rw [Set.mem_ofPred_eq, isComplexSystemSolution_iff_mem_systemVariety]
      have hv_eq : ![v 0, v 1, v 2, v 3] = v := by ext j; fin_cases j <;> rfl
      refine ⟨hv_eq ▸ hv, fun i ↦ ⟨?_, hreg i⟩⟩
      exact mt (complexDistSq_eq_zero_iff_of_mem_systemVariety hv i).mp (hreg i)
    exact ((finite_complexSystemSolutions hP hC hk).subset hφ_maps.image_subset).of_finite_image
      hφ_inj.injOn
  have hnull_fin : ∀ i : Fin 4, (V_null i).Finite := by
    intro i
    let πY : (Fin 4 → ℂ) → (Fin 2 → ℂ) := fun v ↦ ![v 2, v 3]
    have hπ_inj : Set.InjOn πY (V_null i) :=
      (systemVariety_yProjection_injOn hP).mono fun _ hv ↦ hv.1
    have hπ_maps : Set.MapsTo πY (V_null i)
        {Y : Fin 2 → ℂ | complexDistSq Y (embedRealPlane (P i)) = 0 ∧
          MvPolynomial.eval Y (clearedGammaDetPoly P k) = 0} := by
      rintro v ⟨hv, hi⟩
      exact ⟨hi, eval_clearedGammaDetPoly_eq_zero_of_mem_systemVariety hv⟩
    exact ((finite_nullDistSq_inter_clearedGammaDetPoly hP hC hk i).subset
      hπ_maps.image_subset).of_finite_image hπ_inj
  exact (hreg_fin.union (Set.finite_iUnion hnull_fin)).subset hsub

private noncomputable def gammaBarReconstruct (c₁ c₂ kA kB kC : ℝ) (g : Fin 4 → ℂ) :
    Fin 4 → ℂ :=
  let dA : ℂ := (kA : ℂ) * g 0 - 1
  let dB : ℂ := (kB : ℂ) * g 1 - 1
  let dC : ℂ := (kC : ℂ) * g 2 - 1
  let Y₀ : ℂ := (1 / 2 : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) / (dA * dB)
  let Y₁ : ℂ := (1 / (2 * (c₂ : ℂ))) *
    ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) / (dA * dC)) -
    ((c₁ : ℂ) / (c₂ : ℂ)) * Y₀
  let X₀ : ℂ := -(g 1 - 1 - g 0) / 2
  let X₁ : ℂ := ((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
    (2 * (c₂ : ℂ))
  ![X₀, X₁, Y₀, Y₁]

private lemma eval_elimQuadC_eq_ring (c₁ c₂ : ℝ) (g₀ g₁ g₂ : ℂ) :
    MvPolynomial.eval ![g₀, g₁, g₂] (elimQuadC c₁ c₂) =
      (-((c₂ : ℂ) * (g₁ - 1 - g₀))) ^ 2 +
        (((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + g₀ + (c₁ : ℂ) * (g₁ - 1 - g₀) - g₂) ^ 2 -
        4 * (c₂ : ℂ) ^ 2 * g₀ := by
  rw [eval_elimQuadC_eq_gammaQuadRel, gammaQuadRel_def, cramerDetX0_eq, cramerDetX1_eq,
    planarDet_def]
  have hnorm0 : ‖(WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by
    have h0 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i; fin_cases i <;> rfl
    rw [h0, norm_zero, sq, mul_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hnorm0]
  push_cast
  ring

private lemma eval_elimPolyH_eq_ring (c₁ c₂ kA kB kC : ℝ) (g₀ g₁ g₂ : ℂ) :
    let dA : ℂ := (kA : ℂ) * g₀ - 1
    let dB : ℂ := (kB : ℂ) * g₁ - 1
    let dC : ℂ := (kC : ℂ) * g₂ - 1
    MvPolynomial.eval ![g₀, g₁, g₂] (elimPolyH c₁ c₂ kA kB kC) =
      (c₂ : ℂ) ^ 2 * dC ^ 2 * (g₀ * dB - g₁ * dA + dA * dB) ^ 2 +
        ((g₀ * dC - g₂ * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
          (c₁ : ℂ) * (g₀ * dB - g₁ * dA + dA * dB) * dC) ^ 2 -
        4 * (c₂ : ℂ) ^ 2 * g₀ * dA * dB ^ 2 * dC ^ 2 := by
  change MvPolynomial.eval ![g₀, g₁, g₂]
    ((MvPolynomial.C (c₂ : ℂ) ^ 2 * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) ^ 2 *
        (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
          MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
          (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)) ^ 2 +
      ((MvPolynomial.X 0 * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) -
          MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
          MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
            (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) *
        (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
        MvPolynomial.C (c₁ : ℂ) *
          (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
            MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
            (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
              (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)) *
          (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) ^ 2) -
      4 * MvPolynomial.C (c₂ : ℂ) ^ 2 * MvPolynomial.X 0 *
        (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
        (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) ^ 2 *
        (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) ^ 2) = _
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private lemma eval_elimPolyF_eq_ring (c₁ c₂ d₁ d₂ kA kB kC kD : ℝ) (g : Fin 4 → ℂ) :
    let dA : ℂ := (kA : ℂ) * g 0 - 1
    let dB : ℂ := (kB : ℂ) * g 1 - 1
    let dC : ℂ := (kC : ℂ) * g 2 - 1
    let dD : ℂ := (kD : ℂ) * g 3 - 1
    MvPolynomial.eval g (elimPolyF c₁ c₂ d₁ d₂ kA kB kC kD) =
      (c₂ : ℂ) * dC * (dB * (-((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) * dA * dD + g 3 * dA - g 0 * dD) +
          (d₁ : ℂ) * dD * (g 0 * dB - g 1 * dA + dA * dB)) -
        (d₂ : ℂ) * dD * (dB * (-((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC + g 2 * dA - g 0 * dC) +
          (c₁ : ℂ) * dC * (g 0 * dB - g 1 * dA + dA * dB)) := by
  change MvPolynomial.eval g
    (MvPolynomial.C (c₂ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
        ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
          (-MvPolynomial.C ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) *
            (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) +
            MvPolynomial.X 3 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
            MvPolynomial.X 0 * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1)) +
          MvPolynomial.C (d₁ : ℂ) * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) *
            (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
              MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
              (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1))) -
      MvPolynomial.C (d₂ : ℂ) * (MvPolynomial.C (kD : ℂ) * MvPolynomial.X 3 - 1) *
        ((MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) *
          (-MvPolynomial.C ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) *
            (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
            (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) +
            MvPolynomial.X 2 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) -
            MvPolynomial.X 0 * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1)) +
          MvPolynomial.C (c₁ : ℂ) * (MvPolynomial.C (kC : ℂ) * MvPolynomial.X 2 - 1) *
            (MvPolynomial.X 0 * (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1) -
              MvPolynomial.X 1 * (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) +
              (MvPolynomial.C (kA : ℂ) * MvPolynomial.X 0 - 1) *
                (MvPolynomial.C (kB : ℂ) * MvPolynomial.X 1 - 1)))) = _
  simp only [map_sub, map_add, map_mul, map_neg, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma complexDistSq_normConfigPoints_eq (c₁ c₂ d₁ d₂ : ℝ) (X₀ X₁ : ℂ) (i : Fin 4) :
    complexDistSq ![X₀, X₁] (embedRealPlane (normConfigPoints c₁ c₂ d₁ d₂ i)) =
      match i with
      | 0 => X₀ ^ 2 + X₁ ^ 2
      | 1 => (X₀ - 1) ^ 2 + X₁ ^ 2
      | 2 => (X₀ - (c₁ : ℂ)) ^ 2 + (X₁ - (c₂ : ℂ)) ^ 2
      | 3 => (X₀ - (d₁ : ℂ)) ^ 2 + (X₁ - (d₂ : ℂ)) ^ 2 := by
  change complexDistSq ![X₀, X₁] (embedRealPlane
    ((![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![c₁, c₂], WithLp.toLp 2 ![d₁, d₂]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i)) =
    _
  rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
  fin_cases i <;> simp

private lemma gammaBarReconstruct_x_distSq
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {g : Fin 4 → ℂ}
    (hg : g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD) (i : Fin 4) :
    let v := gammaBarReconstruct c₁ c₂ kA kB kC g
    complexDistSq ![v 0, v 1] (embedRealPlane (normConfigPoints c₁ c₂ d₁ d₂ i)) = g i := by
  dsimp only [gammaBarReconstruct]
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  have h2c₂ : 2 * (c₂ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hc₂C
  have hq : MvPolynomial.eval ![g 0, g 1, g 2] (elimQuadC c₁ c₂) = 0 :=
    (eval_elimQuadC_eq_gammaQuadRel c₁ c₂ (g 0) (g 1) (g 2)).trans hg.2.2.2
  rw [eval_elimQuadC_eq_ring] at hq
  have hq_exp :
      (-((c₂ : ℂ) * (g 1 - 1 - g 0))) ^ 2 +
        (((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + g 0 + (c₁ : ℂ) * (g 1 - 1 - g 0) - g 2) ^ 2 =
      4 * (c₂ : ℂ) ^ 2 * g 0 := by
    linear_combination hq
  have hx0sq :
      (-(g 1 - 1 - g 0) / 2) ^ 2 +
        (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
          (2 * (c₂ : ℂ))) ^ 2 = g 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h2c₂)
    have hmul :
        (2 * (c₂ : ℂ)) ^ 2 *
          ((-(g 1 - 1 - g 0) / 2) ^ 2 +
            (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
              (2 * (c₂ : ℂ))) ^ 2) =
        (-((c₂ : ℂ) * (g 1 - 1 - g 0))) ^ 2 +
          (((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + g 0 + (c₁ : ℂ) * (g 1 - 1 - g 0) - g 2) ^ 2 := by
      field_simp [hc₂C]
      ring
    rw [hmul, hq_exp]
    ring
  rw [complexDistSq_normConfigPoints_eq]
  fin_cases i
  · exact hx0sq
  · change (-(g 1 - 1 - g 0) / 2 - 1) ^ 2 +
        (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
          (2 * (c₂ : ℂ))) ^ 2 = g 1
    linear_combination hx0sq
  · change (-(g 1 - 1 - g 0) / 2 - (c₁ : ℂ)) ^ 2 +
        (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
          (2 * (c₂ : ℂ)) - (c₂ : ℂ)) ^ 2 = g 2
    have h2 :
        (-(g 1 - 1 - g 0) / 2 - (c₁ : ℂ)) ^ 2 +
          (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
            (2 * (c₂ : ℂ)) - (c₂ : ℂ)) ^ 2 =
        (-(g 1 - 1 - g 0) / 2) ^ 2 +
          (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
            (2 * (c₂ : ℂ))) ^ 2 + (g 2 - g 0) := by
      field_simp [hc₂C]
      push_cast
      ring
    rw [h2, hx0sq]
    ring
  · have hlin := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g).mp hg.2.2.1
    dsimp only [elimLinearDNumer] at hlin
    simp only [map_add, map_sub, map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hlin
    have hlin' : (c₂ : ℂ) * g 3 =
        ((c₂ - d₂ + c₁ * d₂ - c₂ * d₁ : ℝ) : ℂ) * g 0 -
          ((c₁ * d₂ - c₂ * d₁ : ℝ) : ℂ) * (g 1 - 1) +
          (d₂ : ℂ) * (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) +
          (c₂ : ℂ) * ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) := hlin
    change (-(g 1 - 1 - g 0) / 2 - (d₁ : ℂ)) ^ 2 +
        (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
          (2 * (c₂ : ℂ)) - (d₂ : ℂ)) ^ 2 = g 3
    apply mul_left_cancel₀ hc₂C
    have h3 :
        (c₂ : ℂ) *
          ((-(g 1 - 1 - g 0) / 2 - (d₁ : ℂ)) ^ 2 +
            (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
              (2 * (c₂ : ℂ)) - (d₂ : ℂ)) ^ 2) =
        (c₂ : ℂ) *
          ((-(g 1 - 1 - g 0) / 2) ^ 2 +
            (((c₁ : ℂ) * (g 1 - 1 - g 0) - (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) - g 0)) /
              (2 * (c₂ : ℂ))) ^ 2 - g 0) +
        (((c₂ - d₂ + c₁ * d₂ - c₂ * d₁ : ℝ) : ℂ) * g 0 -
          ((c₁ * d₂ - c₂ * d₁ : ℝ) : ℂ) * (g 1 - 1) +
          (d₂ : ℂ) * (g 2 - ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)) +
          (c₂ : ℂ) * ((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ)) := by
      field_simp [hc₂C]
      push_cast
      ring
    rw [h3, hx0sq, ← hlin']
    ring

private lemma gammaBarReconstruct_y_eq0_aux
    {g₀ g₁ g₂ c₁ c₂ csq dA dB dC Y₀ Y₁ : ℂ}
    (hc₂ : c₂ ≠ 0) (hdA : dA ≠ 0) (hdB : dB ≠ 0) (hdC : dC ≠ 0)
    (hy0 : 2 * dA * dB * Y₀ = g₀ * dB - g₁ * dA + dA * dB)
    (hy1 : 2 * c₂ * dA * dB * dC * Y₁ =
      (g₀ * dC - g₂ * dA + csq * dA * dC) * dB - c₁ * (g₀ * dB - g₁ * dA + dA * dB) * dC)
    (hH : c₂ ^ 2 * dC ^ 2 * (g₀ * dB - g₁ * dA + dA * dB) ^ 2 +
      ((g₀ * dC - g₂ * dA + csq * dA * dC) * dB -
        c₁ * (g₀ * dB - g₁ * dA + dA * dB) * dC) ^ 2 =
      4 * c₂ ^ 2 * g₀ * dA * dB ^ 2 * dC ^ 2) :
    dA * (Y₀ ^ 2 + Y₁ ^ 2) = g₀ := by
  have hscale : (2 * c₂ * dA * dB * dC) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero hc₂) hdA) hdB) hdC)
  apply mul_left_cancel₀ hscale
  have h1 : (2 * c₂ * dA * dB * dC) ^ 2 * (dA * (Y₀ ^ 2 + Y₁ ^ 2)) =
      dA * (c₂ ^ 2 * dC ^ 2 * (2 * dA * dB * Y₀) ^ 2 + (2 * c₂ * dA * dB * dC * Y₁) ^ 2) := by
    ring
  rw [h1, hy0, hy1, hH]
  ring

private lemma gammaBarReconstruct_y_eq0
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {g : Fin 4 → ℂ}
    (hg : g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD)
    (hdA : (kA : ℂ) * g 0 - 1 ≠ 0) (hdB : (kB : ℂ) * g 1 - 1 ≠ 0)
    (hdC : (kC : ℂ) * g 2 - 1 ≠ 0) :
    let dA : ℂ := (kA : ℂ) * g 0 - 1
    let dB : ℂ := (kB : ℂ) * g 1 - 1
    let dC : ℂ := (kC : ℂ) * g 2 - 1
    let Y₀ : ℂ := (1 / 2 : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) / (dA * dB)
    let Y₁ : ℂ := (1 / (2 * (c₂ : ℂ))) *
      ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) / (dA * dC)) -
      ((c₁ : ℂ) / (c₂ : ℂ)) * Y₀
    ((kA : ℂ) * g 0 - 1) * (Y₀ ^ 2 + Y₁ ^ 2) = g 0 := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  set dA : ℂ := (kA : ℂ) * g 0 - 1
  set dB : ℂ := (kB : ℂ) * g 1 - 1
  set dC : ℂ := (kC : ℂ) * g 2 - 1
  set Y₀ : ℂ := (1 / 2 : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) / (dA * dB)
  set Y₁ : ℂ := (1 / (2 * (c₂ : ℂ))) *
    ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) / (dA * dC)) -
    ((c₁ : ℂ) / (c₂ : ℂ)) * Y₀
  have hy0 : 2 * dA * dB * Y₀ = g 0 * dB - g 1 * dA + dA * dB := by
    dsimp only [Y₀]
    field_simp [hdA, hdB]
  have hy1 : 2 * (c₂ : ℂ) * dA * dB * dC * Y₁ =
      (g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
        (c₁ : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) * dC := by
    have hmul : 2 * (c₂ : ℂ) * dA * dB * dC * Y₁ =
        (g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
          (c₁ : ℂ) * dC * (2 * dA * dB * Y₀) := by
      dsimp only [Y₁]
      field_simp [hc₂C, hdA, hdC]
    rw [hmul, hy0, mul_right_comm (c₁ : ℂ) dC]
  have hH :
      (c₂ : ℂ) ^ 2 * dC ^ 2 * (g 0 * dB - g 1 * dA + dA * dB) ^ 2 +
        ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
          (c₁ : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) * dC) ^ 2 =
      4 * (c₂ : ℂ) ^ 2 * g 0 * dA * dB ^ 2 * dC ^ 2 := by
    have hH0 := hg.1
    rw [eval_elimPolyH_eq_ring] at hH0
    exact sub_eq_zero.mp hH0
  exact gammaBarReconstruct_y_eq0_aux hc₂C hdA hdB hdC hy0 hy1 hH

private lemma gammaBarReconstruct_y_eq1_aux
    {g₀ g₁ dA dB Y₀ Y₁ : ℂ} (hdA : dA ≠ 0)
    (heq0 : dA * (Y₀ ^ 2 + Y₁ ^ 2) = g₀)
    (hy0 : 2 * dA * dB * Y₀ = g₀ * dB - g₁ * dA + dA * dB) :
    dB * ((Y₀ - 1) ^ 2 + Y₁ ^ 2) = g₁ := by
  apply mul_left_cancel₀ hdA
  have h1 : dA * (dB * ((Y₀ - 1) ^ 2 + Y₁ ^ 2)) =
      dB * (dA * (Y₀ ^ 2 + Y₁ ^ 2)) - 2 * dA * dB * Y₀ + dA * dB := by ring
  rw [h1, heq0, hy0]
  ring

private lemma gammaBarReconstruct_y_eq2_aux
    {g₀ g₁ g₂ c₁ c₂ dA dB dC Y₀ Y₁ : ℂ} (hdA : dA ≠ 0) (hdB : dB ≠ 0)
    (heq0 : dA * (Y₀ ^ 2 + Y₁ ^ 2) = g₀)
    (hy0 : 2 * dA * dB * Y₀ = g₀ * dB - g₁ * dA + dA * dB)
    (hy1 : 2 * c₂ * dA * dB * dC * Y₁ =
      (g₀ * dC - g₂ * dA + (c₁ ^ 2 + c₂ ^ 2) * dA * dC) * dB -
        c₁ * (g₀ * dB - g₁ * dA + dA * dB) * dC) :
    dC * ((Y₀ - c₁) ^ 2 + (Y₁ - c₂) ^ 2) = g₂ := by
  apply mul_left_cancel₀ (mul_ne_zero hdA hdB)
  have h1 : dA * dB * (dC * ((Y₀ - c₁) ^ 2 + (Y₁ - c₂) ^ 2)) =
      dB * dC * (dA * (Y₀ ^ 2 + Y₁ ^ 2)) - c₁ * dC * (2 * dA * dB * Y₀) -
        2 * c₂ * dA * dB * dC * Y₁ + (c₁ ^ 2 + c₂ ^ 2) * dA * dB * dC := by ring
  rw [h1, heq0, hy0, hy1]
  ring

private lemma gammaBarReconstruct_y_eq3_aux
    {g₀ g₁ g₂ g₃ c₁ c₂ d₁ d₂ dA dB dC dD Y₀ Y₁ : ℂ}
    (hc₂ : c₂ ≠ 0) (hdA : dA ≠ 0) (hdB : dB ≠ 0) (hdC : dC ≠ 0)
    (heq0 : dA * (Y₀ ^ 2 + Y₁ ^ 2) = g₀)
    (hy0 : 2 * dA * dB * Y₀ = g₀ * dB - g₁ * dA + dA * dB)
    (hy1 : 2 * c₂ * dA * dB * dC * Y₁ =
      (g₀ * dC - g₂ * dA + (c₁ ^ 2 + c₂ ^ 2) * dA * dC) * dB -
        c₁ * (g₀ * dB - g₁ * dA + dA * dB) * dC)
    (hF : c₂ * dC * (dB * (-(d₁ ^ 2 + d₂ ^ 2) * dA * dD + g₃ * dA - g₀ * dD) +
        d₁ * dD * (g₀ * dB - g₁ * dA + dA * dB)) -
      d₂ * dD * (dB * (-(c₁ ^ 2 + c₂ ^ 2) * dA * dC + g₂ * dA - g₀ * dC) +
        c₁ * dC * (g₀ * dB - g₁ * dA + dA * dB)) = 0) :
    dD * ((Y₀ - d₁) ^ 2 + (Y₁ - d₂) ^ 2) = g₃ := by
  have hu0 : dB * (-(c₁ ^ 2 + c₂ ^ 2) * dA * dC + g₂ * dA - g₀ * dC) +
      c₁ * dC * (g₀ * dB - g₁ * dA + dA * dB) = -(2 * c₂ * dA * dB * dC * Y₁) := by
    rw [hy1]
    ring
  have hF' : c₂ * dC * (dB * (-(d₁ ^ 2 + d₂ ^ 2) * dA * dD + g₃ * dA - g₀ * dD) +
      d₁ * dD * (2 * dA * dB * Y₀) + 2 * d₂ * dD * dA * dB * Y₁) = 0 := by
    rw [hu0, ← hy0] at hF
    linear_combination hF
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc₂ hdC) (mul_ne_zero hdA hdB))
  have h1 : c₂ * dC * (dA * dB) * (dD * ((Y₀ - d₁) ^ 2 + (Y₁ - d₂) ^ 2)) =
      c₂ * dC * (dB * dD * (dA * (Y₀ ^ 2 + Y₁ ^ 2)) - d₁ * dD * (2 * dA * dB * Y₀) -
        2 * d₂ * dD * dA * dB * Y₁ + (d₁ ^ 2 + d₂ ^ 2) * dA * dB * dD) := by ring
  rw [h1, heq0]
  linear_combination -hF'

private lemma gammaBarReconstruct_y_eq123
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {g : Fin 4 → ℂ}
    (hg : g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD)
    (hdA : (kA : ℂ) * g 0 - 1 ≠ 0) (hdB : (kB : ℂ) * g 1 - 1 ≠ 0)
    (hdC : (kC : ℂ) * g 2 - 1 ≠ 0) :
    let dA : ℂ := (kA : ℂ) * g 0 - 1
    let dB : ℂ := (kB : ℂ) * g 1 - 1
    let dC : ℂ := (kC : ℂ) * g 2 - 1
    let Y₀ : ℂ := (1 / 2 : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) / (dA * dB)
    let Y₁ : ℂ := (1 / (2 * (c₂ : ℂ))) *
      ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) / (dA * dC)) -
      ((c₁ : ℂ) / (c₂ : ℂ)) * Y₀
    ((kB : ℂ) * g 1 - 1) * ((Y₀ - 1) ^ 2 + Y₁ ^ 2) = g 1 ∧
      ((kC : ℂ) * g 2 - 1) * ((Y₀ - (c₁ : ℂ)) ^ 2 + (Y₁ - (c₂ : ℂ)) ^ 2) = g 2 ∧
      ((kD : ℂ) * g 3 - 1) * ((Y₀ - (d₁ : ℂ)) ^ 2 + (Y₁ - (d₂ : ℂ)) ^ 2) = g 3 := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  have heq0 := gammaBarReconstruct_y_eq0 hc₂ hg hdA hdB hdC
  set dA : ℂ := (kA : ℂ) * g 0 - 1
  set dB : ℂ := (kB : ℂ) * g 1 - 1
  set dC : ℂ := (kC : ℂ) * g 2 - 1
  set dD : ℂ := (kD : ℂ) * g 3 - 1
  set Y₀ : ℂ := (1 / 2 : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) / (dA * dB)
  set Y₁ : ℂ := (1 / (2 * (c₂ : ℂ))) *
    ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) / (dA * dC)) -
    ((c₁ : ℂ) / (c₂ : ℂ)) * Y₀
  change dA * (Y₀ ^ 2 + Y₁ ^ 2) = g 0 at heq0
  have hy0 : 2 * dA * dB * Y₀ = g 0 * dB - g 1 * dA + dA * dB := by
    dsimp only [Y₀]
    field_simp [hdA, hdB]
  have hy1 : 2 * (c₂ : ℂ) * dA * dB * dC * Y₁ =
      (g 0 * dC - g 2 * dA + ((c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2) * dA * dC) * dB -
        (c₁ : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) * dC := by
    have hmul : 2 * (c₂ : ℂ) * dA * dB * dC * Y₁ =
        (g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
          (c₁ : ℂ) * dC * (2 * dA * dB * Y₀) := by
      dsimp only [Y₁]
      field_simp [hc₂C, hdA, hdC]
    rw [hmul, hy0, mul_right_comm (c₁ : ℂ) dC]
    push_cast
    rfl
  refine ⟨gammaBarReconstruct_y_eq1_aux hdA heq0 hy0,
    gammaBarReconstruct_y_eq2_aux hdA hdB heq0 hy0 hy1, ?_⟩
  have hF0 := hg.2.1
  rw [eval_elimPolyF_eq_ring] at hF0
  push_cast at hF0
  exact gammaBarReconstruct_y_eq3_aux hc₂C hdA hdB hdC heq0 hy0 hy1 hF0

private lemma systemPoly_zero_of_distSq_eq {kT : ℝ} {xSq ySq g : ℂ}
    (hx : xSq = g) (hy : ((kT : ℂ) * g - 1) * ySq = g) :
    (kT : ℂ) * xSq * ySq - xSq - ySq = 0 := by
  rw [hx]
  linear_combination hy

private lemma gammaBarReconstruct_mem_systemVariety
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {g : Fin 4 → ℂ}
    (hg : g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD)
    (hdA : (kA : ℂ) * g 0 - 1 ≠ 0) (hdB : (kB : ℂ) * g 1 - 1 ≠ 0)
    (hdC : (kC : ℂ) * g 2 - 1 ≠ 0) :
    gammaBarReconstruct c₁ c₂ kA kB kC g ∈
      systemVariety (normConfigPoints c₁ c₂ d₁ d₂) ![kA, kB, kC, kD] := by
  have heq0 := gammaBarReconstruct_y_eq0 hc₂ hg hdA hdB hdC
  obtain ⟨heq1, heq2, heq3⟩ := gammaBarReconstruct_y_eq123 hc₂ hg hdA hdB hdC
  dsimp only at heq0 heq1 heq2 heq3
  set dA : ℂ := (kA : ℂ) * g 0 - 1
  set dB : ℂ := (kB : ℂ) * g 1 - 1
  set dC : ℂ := (kC : ℂ) * g 2 - 1
  set Y₀ : ℂ := (1 / 2 : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) / (dA * dB)
  set Y₁ : ℂ := (1 / (2 * (c₂ : ℂ))) *
    ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) / (dA * dC)) -
    ((c₁ : ℂ) / (c₂ : ℂ)) * Y₀
  have hv2 : gammaBarReconstruct c₁ c₂ kA kB kC g 2 = Y₀ := rfl
  have hv3 : gammaBarReconstruct c₁ c₂ kA kB kC g 3 = Y₁ := rfl
  rw [mem_systemVariety_iff]
  intro i
  rw [eval_systemPoly]
  have hx := gammaBarReconstruct_x_distSq hc₂ hg i
  dsimp only at hx
  rw [hv2, hv3]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      complexDistSq_normConfigPoints_eq] at hx ⊢
  · exact systemPoly_zero_of_distSq_eq hx heq0
  · exact systemPoly_zero_of_distSq_eq hx heq1
  · exact systemPoly_zero_of_distSq_eq hx heq2
  · exact systemPoly_zero_of_distSq_eq hx heq3

private lemma finite_quad_roots_set {a b c : ℂ} (ha : a ≠ 0) :
    {z : ℂ | a * z ^ 2 + b * z + c = 0}.Finite := by
  classical
  let q : Polynomial ℂ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hq : q ≠ 0 := by
    intro h0
    have hc := congr_arg (fun r : Polynomial ℂ ↦ r.coeff 2) h0
    simp [q, ha] at hc
  refine q.roots.toFinset.finite_toSet.subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
  simpa [q] using hz

private lemma finite_gammaBarAlgebraicSet_pair01
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) (_hkA : kA ≠ 0) (_hkB : kB ≠ 0) :
    {g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD |
      (kA : ℂ) * g 0 - 1 = 0 ∧ (kB : ℂ) * g 1 - 1 = 0}.Finite := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  let g₀ : ℂ := (kA : ℂ)⁻¹
  let g₁ : ℂ := (kB : ℂ)⁻¹
  let b : ℂ := MvPolynomial.eval ![g₀, g₁] (elimQuadCLinear c₁ c₂)
  let c : ℂ := MvPolynomial.eval ![g₀, g₁] (elimQuadCConst c₁ c₂)
  let lift : ℂ → Fin 4 → ℂ := fun z ↦
    ![g₀, g₁, z, MvPolynomial.eval ![g₀, g₁, z] (elimLinearDNumer c₁ c₂ d₁ d₂) / (c₂ : ℂ)]
  refine ((finite_quad_roots_set (a := 1) (b := b) (c := c) one_ne_zero).image lift).subset ?_
  rintro g ⟨hg, hd0, hd1⟩
  have hg0 : g 0 = g₀ := by
    dsimp only [g₀]
    rw [eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hd0)]
  have hg1 : g 1 = g₁ := by
    dsimp only [g₁]
    rw [eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hd1)]
  have hg3 : g 3 =
      MvPolynomial.eval ![g₀, g₁, g 2] (elimLinearDNumer c₁ c₂ d₁ d₂) / (c₂ : ℂ) := by
    have hlin := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g).mp hg.2.2.1
    rw [eq_div_iff hc₂C, mul_comm, ← hg0, ← hg1]
    exact hlin
  refine ⟨g 2, ?_, ?_⟩
  · have hq : MvPolynomial.eval ![g 0, g 1, g 2] (elimQuadC c₁ c₂) = 0 :=
      (eval_elimQuadC_eq_gammaQuadRel c₁ c₂ (g 0) (g 1) (g 2)).trans hg.2.2.2
    rw [hg0, hg1] at hq
    dsimp only [elimQuadC] at hq
    simp only [map_add, map_mul, map_pow, eval_rename_castLE, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    simpa [b, c] using hq
  · ext i; fin_cases i <;> simp [lift, hg0, hg1, hg3]

private lemma finite_gammaBarAlgebraicSet_pair02
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) (_hkA : kA ≠ 0) (_hkC : kC ≠ 0) :
    {g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD |
      (kA : ℂ) * g 0 - 1 = 0 ∧ (kC : ℂ) * g 2 - 1 = 0}.Finite := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  let g₀ : ℂ := (kA : ℂ)⁻¹
  let g₂ : ℂ := (kC : ℂ)⁻¹
  let a : ℂ := ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let s₀ : ℂ := ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + g₀ - (c₁ : ℂ) * (1 + g₀)
  let b : ℂ := -2 * (c₂ : ℂ) ^ 2 * (1 + g₀) + 2 * (c₁ : ℂ) * (s₀ - g₂)
  let c : ℂ := (s₀ - g₂) ^ 2 + (c₂ : ℂ) ^ 2 * (1 + g₀) ^ 2 - 4 * (c₂ : ℂ) ^ 2 * g₀
  let lift : ℂ → Fin 4 → ℂ := fun z ↦
    ![g₀, z, g₂, MvPolynomial.eval ![g₀, z, g₂] (elimLinearDNumer c₁ c₂ d₁ d₂) / (c₂ : ℂ)]
  refine ((finite_quad_roots_set (a := a) (b := b) (c := c) ha).image lift).subset ?_
  rintro g ⟨hg, hd0, hd2⟩
  have hg0 : g 0 = g₀ := by
    dsimp only [g₀]
    rw [eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hd0)]
  have hg2 : g 2 = g₂ := by
    dsimp only [g₂]
    rw [eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hd2)]
  have hg3 : g 3 =
      MvPolynomial.eval ![g₀, g 1, g₂] (elimLinearDNumer c₁ c₂ d₁ d₂) / (c₂ : ℂ) := by
    have hlin := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g).mp hg.2.2.1
    rw [eq_div_iff hc₂C, mul_comm, ← hg0, ← hg2]
    exact hlin
  refine ⟨g 1, ?_, ?_⟩
  · have hq : MvPolynomial.eval ![g 0, g 1, g 2] (elimQuadC c₁ c₂) = 0 :=
      (eval_elimQuadC_eq_gammaQuadRel c₁ c₂ (g 0) (g 1) (g 2)).trans hg.2.2.2
    rw [eval_elimQuadC_eq_ring, hg0, hg2] at hq
    push_cast at hq
    change a * g 1 ^ 2 + b * g 1 + c = 0
    dsimp only [a, b, c, s₀]
    push_cast
    linear_combination hq
  · ext i; fin_cases i <;> simp [lift, hg0, hg2, hg3]

private lemma finite_gammaBarAlgebraicSet_pair12
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) (_hkB : kB ≠ 0) (_hkC : kC ≠ 0) :
    {g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD |
      (kB : ℂ) * g 1 - 1 = 0 ∧ (kC : ℂ) * g 2 - 1 = 0}.Finite := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  let g₁ : ℂ := (kB : ℂ)⁻¹
  let g₂ : ℂ := (kC : ℂ)⁻¹
  let a : ℂ := (((1 - c₁) ^ 2 + c₂ ^ 2 : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let s₀ : ℂ := ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) + (c₁ : ℂ) * (g₁ - 1)
  let b : ℂ := 2 * (1 - (c₁ : ℂ)) * (s₀ - g₂) - 2 * (c₂ : ℂ) ^ 2 * (g₁ - 1) -
    4 * (c₂ : ℂ) ^ 2
  let c : ℂ := (s₀ - g₂) ^ 2 + (c₂ : ℂ) ^ 2 * (g₁ - 1) ^ 2
  let lift : ℂ → Fin 4 → ℂ := fun z ↦
    ![z, g₁, g₂, MvPolynomial.eval ![z, g₁, g₂] (elimLinearDNumer c₁ c₂ d₁ d₂) / (c₂ : ℂ)]
  refine ((finite_quad_roots_set (a := a) (b := b) (c := c) ha).image lift).subset ?_
  rintro g ⟨hg, hd1, hd2⟩
  have hg1 : g 1 = g₁ := by
    dsimp only [g₁]
    rw [eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hd1)]
  have hg2 : g 2 = g₂ := by
    dsimp only [g₂]
    rw [eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hd2)]
  have hg3 : g 3 =
      MvPolynomial.eval ![g 0, g₁, g₂] (elimLinearDNumer c₁ c₂ d₁ d₂) / (c₂ : ℂ) := by
    have hlin := (det_gammaMatrix_normConfig_eq_zero_iff c₁ c₂ d₁ d₂ g).mp hg.2.2.1
    rw [eq_div_iff hc₂C, mul_comm, ← hg1, ← hg2]
    exact hlin
  refine ⟨g 0, ?_, ?_⟩
  · have hq : MvPolynomial.eval ![g 0, g 1, g 2] (elimQuadC c₁ c₂) = 0 :=
      (eval_elimQuadC_eq_gammaQuadRel c₁ c₂ (g 0) (g 1) (g 2)).trans hg.2.2.2
    rw [eval_elimQuadC_eq_ring, hg1, hg2] at hq
    push_cast at hq
    change a * g 0 ^ 2 + b * g 0 + c = 0
    dsimp only [a, b, c, s₀]
    push_cast
    linear_combination hq
  · ext i; fin_cases i <;> simp [lift, hg1, hg2, hg3]

private lemma gammaBarAlgebraicSet_sing_two_denoms_zero
    {c₁ c₂ d₁ d₂ kA kB kC kD : ℝ} (hc₂ : c₂ ≠ 0) {g : Fin 4 → ℂ}
    (hg : g ∈ gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD)
    (hsing : (kA : ℂ) * g 0 - 1 = 0 ∨ (kB : ℂ) * g 1 - 1 = 0 ∨
      (kC : ℂ) * g 2 - 1 = 0 ∨ (kD : ℂ) * g 3 - 1 = 0) :
    ((kA : ℂ) * g 0 - 1 = 0 ∧ (kB : ℂ) * g 1 - 1 = 0) ∨
      ((kA : ℂ) * g 0 - 1 = 0 ∧ (kC : ℂ) * g 2 - 1 = 0) ∨
      ((kB : ℂ) * g 1 - 1 = 0 ∧ (kC : ℂ) * g 2 - 1 = 0) := by
  have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
  have hc12 : ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc1m2 : (((1 - c₁) ^ 2 + c₂ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set dA : ℂ := (kA : ℂ) * g 0 - 1
  set dB : ℂ := (kB : ℂ) * g 1 - 1
  set dC : ℂ := (kC : ℂ) * g 2 - 1
  set dD : ℂ := (kD : ℂ) * g 3 - 1
  have hH0 : (c₂ : ℂ) ^ 2 * dC ^ 2 * (g 0 * dB - g 1 * dA + dA * dB) ^ 2 +
      ((g 0 * dC - g 2 * dA + ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC) * dB -
        (c₁ : ℂ) * (g 0 * dB - g 1 * dA + dA * dB) * dC) ^ 2 -
      4 * (c₂ : ℂ) ^ 2 * g 0 * dA * dB ^ 2 * dC ^ 2 = 0 := by
    have hH := hg.1
    rw [eval_elimPolyH_eq_ring] at hH
    exact hH
  have hd0_imp : dA = 0 → dB = 0 ∨ dC = 0 := by
    intro hd0
    have hg0_ne : g 0 ≠ 0 := fun h ↦ by simp [dA, h] at hd0
    have hH' := hH0
    rw [hd0] at hH'
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at hH'
    have hprod : (((1 - c₁) ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * g 0 ^ 2 * dB ^ 2 * dC ^ 2 = 0 := by
      push_cast
      linear_combination hH'
    rcases mul_eq_zero.mp hprod with h1 | hd2sq
    · rcases mul_eq_zero.mp h1 with h2 | hd1sq
      · rcases mul_eq_zero.mp h2 with hsum | hg0sq
        · exact absurd hsum hc1m2
        · exact absurd (sq_eq_zero_iff.mp hg0sq) hg0_ne
      · exact Or.inl (sq_eq_zero_iff.mp hd1sq)
    · exact Or.inr (sq_eq_zero_iff.mp hd2sq)
  have hd1_imp : dB = 0 → dA = 0 ∨ dC = 0 := by
    intro hd1
    have hg1_ne : g 1 ≠ 0 := fun h ↦ by simp [dB, h] at hd1
    have hH' := hH0
    rw [hd1] at hH'
    simp only [mul_zero, add_zero] at hH'
    have hprod : ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * g 1 ^ 2 * dA ^ 2 * dC ^ 2 = 0 := by
      push_cast
      linear_combination hH'
    rcases mul_eq_zero.mp hprod with h1 | hd2sq
    · rcases mul_eq_zero.mp h1 with h2 | hd0sq
      · rcases mul_eq_zero.mp h2 with hsum | hg1sq
        · exact absurd hsum hc12
        · exact absurd (sq_eq_zero_iff.mp hg1sq) hg1_ne
      · exact Or.inl (sq_eq_zero_iff.mp hd0sq)
    · exact Or.inr (sq_eq_zero_iff.mp hd2sq)
  have hd2_imp : dC = 0 → dA = 0 ∨ dB = 0 := by
    intro hd2
    have hg2_ne : g 2 ≠ 0 := fun h ↦ by simp [dC, h] at hd2
    have hH' := hH0
    rw [hd2] at hH'
    simp only [mul_zero, sub_zero, add_zero] at hH'
    have hprod : (-g 2 * dA * dB) ^ 2 = 0 := by
      linear_combination hH'
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hprod) with h1 | h2
    · rcases mul_eq_zero.mp h1 with hneg | hd0
      · exact absurd (neg_eq_zero.mp hneg) hg2_ne
      · exact Or.inl hd0
    · exact Or.inr h2
  rcases hsing with hd0 | hd1 | hd2 | hd3
  · rcases hd0_imp hd0 with hd1 | hd2
    · exact Or.inl ⟨hd0, hd1⟩
    · exact Or.inr (Or.inl ⟨hd0, hd2⟩)
  · rcases hd1_imp hd1 with hd0 | hd2
    · exact Or.inl ⟨hd0, hd1⟩
    · exact Or.inr (Or.inr ⟨hd1, hd2⟩)
  · rcases hd2_imp hd2 with hd0 | hd1
    · exact Or.inr (Or.inl ⟨hd0, hd2⟩)
    · exact Or.inr (Or.inr ⟨hd1, hd2⟩)
  · have hg3_ne : g 3 ≠ 0 := fun h ↦ by simp [dD, h] at hd3
    have hF0 := hg.2.1
    rw [eval_elimPolyF_eq_ring] at hF0
    change (c₂ : ℂ) * dC * (dB * (-((d₁ ^ 2 + d₂ ^ 2 : ℝ) : ℂ) * dA * dD + g 3 * dA - g 0 * dD) +
          (d₁ : ℂ) * dD * (g 0 * dB - g 1 * dA + dA * dB)) -
        (d₂ : ℂ) * dD * (dB * (-((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) * dA * dC + g 2 * dA - g 0 * dC) +
          (c₁ : ℂ) * dC * (g 0 * dB - g 1 * dA + dA * dB)) = 0 at hF0
    rw [hd3] at hF0
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at hF0
    have hprod : (c₂ : ℂ) * dC * dB * g 3 * dA = 0 := by
      linear_combination hF0
    rcases mul_eq_zero.mp hprod with h1 | hd0
    · rcases mul_eq_zero.mp h1 with h2 | hg3
      · rcases mul_eq_zero.mp h2 with h3 | hd1
        · rcases mul_eq_zero.mp h3 with hc | hd2
          · exact absurd hc hc₂C
          · rcases hd2_imp hd2 with hd0 | hd1
            · exact Or.inr (Or.inl ⟨hd0, hd2⟩)
            · exact Or.inr (Or.inr ⟨hd1, hd2⟩)
        · rcases hd1_imp hd1 with hd0 | hd2
          · exact Or.inl ⟨hd0, hd1⟩
          · exact Or.inr (Or.inr ⟨hd1, hd2⟩)
      · exact absurd hg3 hg3_ne
    · rcases hd0_imp hd0 with hd1 | hd2
      · exact Or.inl ⟨hd0, hd1⟩
      · exact Or.inr (Or.inl ⟨hd0, hd2⟩)

/-- Under `NoThreeCollinear P`, `NoThreeCirclesCommonPoint P k`, and `∀ i, k i ≠ 0`, the eliminated
algebraic set `gammaBarAlgebraicSet` in `ℂ⁴` is finite. -/
theorem finite_gammaBarAlgebraicSet
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    let c₁ := (normalizeSimil P (P 2)) 0
    let c₂ := (normalizeSimil P (P 2)) 1
    let d₁ := (normalizeSimil P (P 3)) 0
    let d₂ := (normalizeSimil P (P 3)) 1
    (gammaBarAlgebraicSet c₁ c₂ d₁ d₂
      (normalizeK P k 0) (normalizeK P k 1) (normalizeK P k 2) (normalizeK P k 3)).Finite := by
  dsimp only
  have h01 : P 0 ≠ P 1 := hP.injective.ne (by decide)
  have hc₂ : (normalizeSimil P (P 2)) 1 ≠ 0 := normalizeSimil_apply_two_one_ne_zero hP
  let c₁ := (normalizeSimil P (P 2)) 0
  let c₂ := (normalizeSimil P (P 2)) 1
  let d₁ := (normalizeSimil P (P 3)) 0
  let d₂ := (normalizeSimil P (P 3)) 1
  let kA := normalizeK P k 0
  let kB := normalizeK P k 1
  let kC := normalizeK P k 2
  let kD := normalizeK P k 3
  have hk_norm : ∀ i : Fin 4, normalizeK P k i ≠ 0 := fun i ↦ by
    rw [normalizeK_apply]
    exact mul_ne_zero (norm_sub_sq_ne_zero h01.symm) (hk i)
  have hkA : kA ≠ 0 := hk_norm 0
  have hkB : kB ≠ 0 := hk_norm 1
  have hkC : kC ≠ 0 := hk_norm 2
  let S := gammaBarAlgebraicSet c₁ c₂ d₁ d₂ kA kB kC kD
  let S_reg := {g ∈ S |
    (kA : ℂ) * g 0 - 1 ≠ 0 ∧ (kB : ℂ) * g 1 - 1 ≠ 0 ∧ (kC : ℂ) * g 2 - 1 ≠ 0}
  let S₀₁ := {g ∈ S | (kA : ℂ) * g 0 - 1 = 0 ∧ (kB : ℂ) * g 1 - 1 = 0}
  let S₀₂ := {g ∈ S | (kA : ℂ) * g 0 - 1 = 0 ∧ (kC : ℂ) * g 2 - 1 = 0}
  let S₁₂ := {g ∈ S | (kB : ℂ) * g 1 - 1 = 0 ∧ (kC : ℂ) * g 2 - 1 = 0}
  have hsub : S ⊆ S_reg ∪ (S₀₁ ∪ S₀₂ ∪ S₁₂) := by
    intro g hg
    by_cases hreg : (kA : ℂ) * g 0 - 1 ≠ 0 ∧ (kB : ℂ) * g 1 - 1 ≠ 0 ∧ (kC : ℂ) * g 2 - 1 ≠ 0
    · exact Or.inl ⟨hg, hreg⟩
    · have hsing : (kA : ℂ) * g 0 - 1 = 0 ∨ (kB : ℂ) * g 1 - 1 = 0 ∨
          (kC : ℂ) * g 2 - 1 = 0 ∨ (kD : ℂ) * g 3 - 1 = 0 := by
        by_cases hd0 : (kA : ℂ) * g 0 - 1 = 0
        · exact Or.inl hd0
        · by_cases hd1 : (kB : ℂ) * g 1 - 1 = 0
          · exact Or.inr (Or.inl hd1)
          · exact Or.inr (Or.inr (Or.inl (by tauto)))
      rcases gammaBarAlgebraicSet_sing_two_denoms_zero hc₂ hg hsing with h01' | h02' | h12'
      · exact Or.inr (Or.inl (Or.inl ⟨hg, h01'⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hg, h02'⟩))
      · exact Or.inr (Or.inr ⟨hg, h12'⟩)
  have hreg_fin : S_reg.Finite := by
    let P' := normConfigPoints c₁ c₂ d₁ d₂
    let k' : Fin 4 → ℝ := ![kA, kB, kC, kD]
    have hP'_eq : P' = normalizeSimil P ∘ P := (normConfigPoints_of_normalizeSimil h01).symm
    have hk'_eq : k' = normalizeK P k := by ext i; fin_cases i <;> rfl
    have hP' : NoThreeCollinear P' := hP'_eq ▸ noThreeCollinear_normalizeSimil hP
    have hC' : NoThreeCirclesCommonPoint P' k' :=
      hP'_eq ▸ hk'_eq ▸ noThreeCirclesCommonPoint_normalizeSimil h01 hC
    have hk' : ∀ i : Fin 4, k' i ≠ 0 := fun i ↦ by rw [hk'_eq]; exact hk_norm i
    let φ := gammaBarReconstruct c₁ c₂ kA kB kC
    have hφ_inj : Set.InjOn φ S_reg := by
      intro g₁ hg₁ g₂ hg₂ heq
      ext i
      have h1 := gammaBarReconstruct_x_distSq hc₂ hg₁.1 i
      have h2 := gammaBarReconstruct_x_distSq hc₂ hg₂.1 i
      dsimp only at h1 h2
      rw [← h1, ← h2]
      change complexDistSq ![(φ g₁) 0, (φ g₁) 1] (embedRealPlane (normConfigPoints c₁ c₂ d₁ d₂ i)) =
        complexDistSq ![(φ g₂) 0, (φ g₂) 1] (embedRealPlane (normConfigPoints c₁ c₂ d₁ d₂ i))
      rw [heq]
    have hφ_maps : Set.MapsTo φ S_reg (systemVariety P' k') := by
      rintro g ⟨hg, hdA, hdB, hdC⟩
      exact gammaBarReconstruct_mem_systemVariety hc₂ hg hdA hdB hdC
    exact ((finite_systemVariety hP' hC' hk').subset hφ_maps.image_subset).of_finite_image hφ_inj
  have hsing_fin : (S₀₁ ∪ S₀₂ ∪ S₁₂).Finite :=
    ((finite_gammaBarAlgebraicSet_pair01 hc₂ hkA hkB).union
      (finite_gammaBarAlgebraicSet_pair02 hc₂ hkA hkC)).union
      (finite_gammaBarAlgebraicSet_pair12 hc₂ hkB hkC)
  exact (hreg_fin.union hsing_fin).subset hsub

end Papers.arxiv_2506_14773
