module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_00522.ShellVariational

import PaperLib.Analysis.Matrix.Prestability
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Semi-Discrete Isogeometric Shell Spaces and Consistent Mass Matrix

Formalizes the CFL stability relation (`Article.tex:106-109`) and the consistent mass matrix
theory of Section 3 (`Article.tex:324-370`) of Guarino–Voet–Antolin–Buffa (`arXiv:2509.00522v1`):

1. **Semi-discrete IGA fields & active basis (`Map_B.png`, `Article.tex:326-337`)**:
   displacement `u_h`, contravariant-basis rotation `θ_h` satisfying `a₃ · θ_h = 0`, and active
   basis/element filtering from a fictitious domain `S₀ ⊇ S`.
2. **Semi-discrete ODE & CFL (`\eqref{eq: CFL_condition}`, `\eqref{eq: semi_discrete_pb}`)**:
   `M ü(t) + K u(t) = f(t)` and critical time step `Δt ≤ Δt_c = C / ω_n`.
3. **Consistent mass blocks & SPD (`\eqref{eq: Mu_M_theta}`, `Article.tex:355-369`)**:
   block-diagonal `M = M_u ⊕ M_θ`, symmetry and positive definiteness of `M_u`, `M_θ`, and `M`,
   general coupled SPD inertia `W(ξ)` (`Article.tex:369`), and an explicit negative-entry witness
   for `M_θ^{12}` with nonnegative basis `B ≥ 0` (`Article.tex:369`).

## Source correspondence

* Section 1 (`Article.tex:106-109`, `\eqref{eq: CFL_condition}`)
* Section 3 (`Article.tex:324-370`, `Map_B.png`, `\eqref{eq: semi_discrete_pb}`,
  `\eqref{eq: Mu_M_theta}`)

## Formalization Notes

None in Section 1 or Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open Matrix MeasureTheory ParametricSurface WithLp
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### 1. Semi-discrete IGA fields, active basis over `S₀ ⊇ S`, and CFL relation -/

section SemiDiscreteFields

/-- Semi-discrete displacement expansion `u_h(ξ) = ∑_j B_j(ξ) u_j` (`Article.tex:328`). -/
def discreteDisplacement {m : ℕ} (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uCoeffs : Fin m → EuclideanSpace ℝ (Fin 3)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ j : Fin m, B j ξ • uCoeffs j

/-- Semi-discrete rotation expansion `θ_h(ξ) = Q(ξ) ∑_j B_j(ξ) θ_j` (`Article.tex:328`),
with `Q = [a¹, a²]`. -/
def discreteRotation {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (θCoeffs : Fin m → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ α : Fin 2, (∑ j : Fin m, B j ξ * θCoeffs j α) • contravariantBasis F ξ α

theorem discreteDisplacement_def {m : ℕ} (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uCoeffs : Fin m → EuclideanSpace ℝ (Fin 3)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    discreteDisplacement B uCoeffs ξ = ∑ j : Fin m, B j ξ • uCoeffs j := by rfl

theorem discreteRotation_def {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (θCoeffs : Fin m → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    discreteRotation F B θCoeffs ξ =
      ∑ α : Fin 2, (∑ j : Fin m, B j ξ * θCoeffs j α) • contravariantBasis F ξ α := by rfl

/-- The semi-discrete rotation vector automatically satisfies `a₃ · θ_h = 0`. -/
theorem inner_unitNormal_discreteRotation_eq_zero {m : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (θCoeffs : Fin m → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitNormal F ξ, discreteRotation F B θCoeffs ξ⟫_ℝ = 0 := by
  simp only [discreteRotation_def, inner_sum, real_inner_smul_right]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [real_inner_comm, inner_contravariantBasis_unitNormal, mul_zero]

/-- Active basis indices retained from a fictitious domain `S₀ ⊇ S` (`Map_B.png`,
`Article.tex:330, 436`): indices in `allIdx` whose support intersects `S`. -/
def activeBasisIndices {ι : Type*} (allIdx : Finset ι)
    (B : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun i ↦ (Function.support (B i) ∩ S).Nonempty] : Finset ι :=
  allIdx.filter fun i ↦ (Function.support (B i) ∩ S).Nonempty

theorem mem_activeBasisIndices {ι : Type*} (allIdx : Finset ι)
    (B : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun i ↦ (Function.support (B i) ∩ S).Nonempty] (i : ι) :
    i ∈ activeBasisIndices allIdx B S ↔ i ∈ allIdx ∧ ∃ ξ ∈ S, B i ξ ≠ 0 := by
  rw [activeBasisIndices, Finset.mem_filter]
  simp only [Set.Nonempty, Set.mem_inter_iff, Function.mem_support, ne_eq]
  exact ⟨fun ⟨hi, ξ, hB, hS⟩ ↦ ⟨hi, ξ, hS, hB⟩, fun ⟨hi, ξ, hS, hB⟩ ↦ ⟨hi, ξ, hB, hS⟩⟩

/-- Active mesh elements over `S₀ ⊇ S` (`Article.tex:436`): elements intersecting `S`. -/
def activeElements {ι : Type*} (allElems : Finset ι)
    (elem : ι → Set (EuclideanSpace ℝ (Fin 2))) (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun e ↦ (elem e ∩ S).Nonempty] : Finset ι :=
  allElems.filter fun e ↦ (elem e ∩ S).Nonempty

theorem mem_activeElements {ι : Type*} (allElems : Finset ι)
    (elem : ι → Set (EuclideanSpace ℝ (Fin 2))) (S : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun e ↦ (elem e ∩ S).Nonempty] (e : ι) :
    e ∈ activeElements allElems elem S ↔ e ∈ allElems ∧ (elem e ∩ S).Nonempty := by
  rw [activeElements, Finset.mem_filter]

/-- Semi-discrete second-order ODE system `M ü(t) + K u(t) = f(t)` with initial values
`\eqref{eq: semi_discrete_pb}` (`Article.tex:344-350`), where `udot` and `uddot` are the
componentwise first and second time derivatives of `u` on `[t0, t1]`. -/
def IsSemiDiscreteSolution {n : Type*} [Fintype n] (M K : Matrix n n ℝ)
    (u udot uddot f : ℝ → n → ℝ) (t0 t1 : ℝ) (u0 v0 : n → ℝ) : Prop :=
  (∀ t ∈ Set.Icc t0 t1, ∀ i,
      HasDerivAt (fun s ↦ u s i) (udot t i) t ∧
      HasDerivAt (fun s ↦ udot s i) (uddot t i) t) ∧
    (∀ t ∈ Set.Icc t0 t1, M *ᵥ uddot t + K *ᵥ u t = f t) ∧
    u t0 = u0 ∧ udot t0 = v0

theorem isSemiDiscreteSolution_iff {n : Type*} [Fintype n] (M K : Matrix n n ℝ)
    (u udot uddot f : ℝ → n → ℝ) (t0 t1 : ℝ) (u0 v0 : n → ℝ) :
    IsSemiDiscreteSolution M K u udot uddot f t0 t1 u0 v0 ↔
      (∀ t ∈ Set.Icc t0 t1, ∀ i,
          HasDerivAt (fun s ↦ u s i) (udot t i) t ∧
          HasDerivAt (fun s ↦ udot s i) (uddot t i) t) ∧
        (∀ t ∈ Set.Icc t0 t1, M *ᵥ uddot t + K *ᵥ u t = f t) ∧
        u t0 = u0 ∧ udot t0 = v0 :=
  Iff.rfl

/-- Critical CFL time step `Δt_c = C / ω_n` (`\eqref{eq: CFL_condition}`, `Article.tex:108`). -/
def cflCriticalTimeStep (C omegaMax : ℝ) : ℝ := C / omegaMax

/-- CFL stability constraint `0 < Δt ≤ Δt_c = C / ω_n` (`\eqref{eq: CFL_condition}`). -/
def SatisfiesCFLCondition (dt C omegaMax : ℝ) : Prop :=
  0 < dt ∧ dt ≤ cflCriticalTimeStep C omegaMax

theorem cflCriticalTimeStep_def (C omegaMax : ℝ) :
    cflCriticalTimeStep C omegaMax = C / omegaMax := by rfl

theorem satisfiesCFLCondition_iff (dt C omegaMax : ℝ) :
    SatisfiesCFLCondition dt C omegaMax ↔ 0 < dt ∧ dt ≤ C / omegaMax := Iff.rfl

/-- Smaller maximal discrete frequency `ω'_n ≤ ω_n` weakly relaxes the CFL bound. -/
theorem cflCriticalTimeStep_le_of_freq_le {C omega1 omega2 : ℝ} (hC : 0 ≤ C)
    (h1 : 0 < omega1) (hle : omega1 ≤ omega2) :
    cflCriticalTimeStep C omega2 ≤ cflCriticalTimeStep C omega1 :=
  div_le_div_of_nonneg_left hC h1 hle

end SemiDiscreteFields

/-! ### 2. Consistent mass matrix `M = M_u ⊕ M_θ` and positive definiteness -/

section ConsistentMass

/-- Displacement scalar mass block `(M_u)_{ij} = ∫_S ρ_u B_i B_j √a dS`
(`\eqref{eq: Mu_M_theta}`, `Article.tex:367`). -/
def dispMassBlock {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ in S, rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ

/-- Displacement consistent mass matrix `M_u = ⊕_{k=1}^3 M_u` (`Article.tex:357`). -/
def dispMassMatrix {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin 3 ↦ dispMassBlock F S rhou B)

/-- Rotation consistent mass block `(M_θ^{αβ})_{ij} = ∫_S ρ_θ B_i B_j a^{αβ} √a dS`
(`\eqref{eq: Mu_M_theta}`, `Article.tex:367`). -/
def rotMassBlock {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (α β : Fin 2) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∫ ξ in S, rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ

/-- Full `2 × 2` block rotation consistent mass matrix `M_θ` (`Article.tex:358-363`). -/
def rotMassMatrix {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ :=
  Matrix.of fun p q ↦ rotMassBlock F S rhotheta B p.2 q.2 p.1 q.1

/-- Consistent mass matrix `M = M_u ⊕ M_θ` (`Article.tex:355`). -/
def consistentMassMatrix {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) :
    Matrix ((Fin m × Fin 3) ⊕ (Fin m × Fin 2)) ((Fin m × Fin 3) ⊕ (Fin m × Fin 2)) ℝ :=
  Matrix.fromBlocks (dispMassMatrix F S rhou B) 0 0 (rotMassMatrix F S rhotheta B)

theorem dispMassBlock_apply {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin m) :
    dispMassBlock F S rhou B i j =
      ∫ ξ in S, rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ := by rfl

theorem dispMassMatrix_apply {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhou : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin m) (k l : Fin 3) :
    dispMassMatrix F S rhou B (i, k) (j, l) =
      if k = l then dispMassBlock F S rhou B i j else 0 := by
  simp [dispMassMatrix, Matrix.blockDiagonal_apply]

theorem rotMassBlock_apply {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (α β : Fin 2) (i j : Fin m) :
    rotMassBlock F S rhotheta B α β i j =
      ∫ ξ in S,
        rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ := by
  rfl

theorem rotMassMatrix_apply {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (i j : Fin m) (α β : Fin 2) :
    rotMassMatrix F S rhotheta B (i, α) (j, β) = rotMassBlock F S rhotheta B α β i j := by rfl

theorem consistentMassMatrix_def {m : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) :
    consistentMassMatrix F S rhou rhotheta B =
      Matrix.fromBlocks (dispMassMatrix F S rhou B) 0 0 (rotMassMatrix F S rhotheta B) := by rfl

/-- Continuity of the contravariant surface metric components `a^{αβ}` on an open regular
`C^1` domain `S`. -/
theorem continuousOn_invFirstFundForm
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S) (hF : ContDiffOn ℝ 1 F S)
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0) (α β : Fin 2) :
    ContinuousOn (fun ξ ↦ invFirstFundForm F ξ α β) S := by
  have hderiv : ContinuousOn (fderiv ℝ F) S := hF.continuousOn_fderiv_of_isOpen hS le_rfl
  have htan : ∀ γ : Fin 2, ContinuousOn (fun ξ ↦ paramTangent F ξ γ) S := fun γ ↦ by
    simpa only [paramTangent_def] using hderiv.clm_apply continuousOn_const
  have hI : ∀ γ δ : Fin 2, ContinuousOn (fun ξ ↦ firstFundForm F ξ γ δ) S := fun γ δ ↦ by
    simpa only [firstFundForm_apply] using (htan γ).inner (htan δ)
  have hdet : ContinuousOn (fun ξ ↦ (firstFundForm F ξ).det) S := by
    have hfun :
        (fun ξ ↦ (firstFundForm F ξ).det) = fun ξ ↦
          firstFundForm F ξ 0 0 * firstFundForm F ξ 1 1 -
            firstFundForm F ξ 0 1 * firstFundForm F ξ 1 0 := by
      ext ξ; exact Matrix.det_fin_two (firstFundForm F ξ)
    rw [hfun]
    exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have hdet_ne : ∀ ξ ∈ S, (firstFundForm F ξ).det ≠ 0 := fun ξ hξ ↦
    ((firstFundForm_det_pos_iff F ξ).mpr (hnc ξ hξ)).ne'
  fin_cases α <;> fin_cases β
  · exact ((hI 1 1).div hdet hdet_ne).congr fun ξ hξ ↦
      (invFirstFundForm_eq_div_det (hnc ξ hξ)).1
  · exact ((hI 0 1).neg.div hdet hdet_ne).congr fun ξ hξ ↦
      (invFirstFundForm_eq_div_det (hnc ξ hξ)).2.1
  · exact ((hI 1 0).neg.div hdet hdet_ne).congr fun ξ hξ ↦
      (invFirstFundForm_eq_div_det (hnc ξ hξ)).2.2.1
  · exact ((hI 0 0).div hdet hdet_ne).congr fun ξ hξ ↦
      (invFirstFundForm_eq_div_det (hnc ξ hξ)).2.2.2

/-- Symmetry and positive definiteness of the scalar displacement mass block `M_u`
(`Article.tex:369`). -/
theorem posDef_dispMassBlock {m : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S)
    {rhou : EuclideanSpace ℝ (Fin 2) → ℝ} {B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0) (hρ : ∀ ξ ∈ S, 0 < rhou ξ)
    (hB_cont : ∀ i, ContinuousOn (B i) S)
    (hB_li : ∀ c : Fin m → ℝ, (∀ ξ ∈ S, ∑ i, c i * B i ξ = 0) → c = 0)
    (hint : ∀ i j, IntegrableOn (fun ξ ↦ rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) S) :
    (dispMassBlock F S rhou B).PosDef := by
  have hsym : (dispMassBlock F S rhou B).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, dispMassBlock_apply]
    congr 1; ext ξ; ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun c hc ↦ ?_
  rw [star_trivial]
  have hsum_int :
      IntegrableOn (fun ξ ↦ ∑ i : Fin m, ∑ j : Fin m,
        c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j) S := by
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    simpa only [mul_assoc] using ((hint i j).const_mul (c i)).mul_const (c j)
  have hquad :
      c ⬝ᵥ (dispMassBlock F S rhou B *ᵥ c) =
        ∫ ξ in S, rhou ξ * (∑ i : Fin m, c i * B i ξ) ^ 2 * surfaceAreaElement F ξ := by
    have hdot :
        c ⬝ᵥ (dispMassBlock F S rhou B *ᵥ c) =
          ∑ i : Fin m, ∑ j : Fin m,
            ∫ ξ in S, c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, dispMassBlock_apply,
        ← integral_const_mul, ← integral_mul_const]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext ξ; ring
    have hswap :
        (∑ i : Fin m, ∑ j : Fin m,
            ∫ ξ in S, c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j) =
          ∫ ξ in S, ∑ i : Fin m, ∑ j : Fin m,
            c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j := by
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, ∫ ξ in S, c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j) =
            ∫ ξ in S, ∑ j : Fin m,
              c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j := fun i ↦
        (integral_finsetSum _ fun j _ ↦ ((hint i j).const_mul _).mul_const _).symm
      simp_rw [hinner]
      exact (integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ ((hint i j).const_mul _).mul_const _).symm
    have hexpr :
        (fun ξ ↦ ∑ i : Fin m, ∑ j : Fin m,
            c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j) =
          fun ξ ↦ rhou ξ * (∑ i : Fin m, c i * B i ξ) ^ 2 * surfaceAreaElement F ξ := by
      ext ξ
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, hswap, hexpr]
  rw [hquad]
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ ∑ i : Fin m, c i * B i ξ
  have hw_cont : ContinuousOn w S :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hB_cont i)
  have hne0 : ∃ ξ₀ ∈ S, w ξ₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hc (hB_li c hnone)
  obtain ⟨ξ₀, hξ₀, hw₀⟩ := hne0
  let U : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ w ⁻¹' {0}ᶜ
  have hU_open : IsOpen U :=
    hw_cont.isOpen_inter_preimage hS isClosed_singleton.isOpen_compl
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨ξ₀, hξ₀, hw₀⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ rhou ξ * w ξ ^ 2 * surfaceAreaElement F ξ
  have hf_int : IntegrableOn f S := by
    have hfun :
        (fun ξ ↦ ∑ i : Fin m, ∑ j : Fin m,
            c i * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) * c j) = f := by
      ext ξ
      simp only [f, w, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact hfun ▸ hsum_int
  have hf_nn : 0 ≤ᵐ[volume.restrict S] f := by
    change ∀ᵐ ξ ∂volume.restrict S, 0 ≤ f ξ
    rw [ae_restrict_iff' hS.measurableSet]
    exact Filter.Eventually.of_forall fun ξ hξ ↦
      mul_nonneg (mul_nonneg (hρ ξ hξ).le (sq_nonneg _)) (surfaceAreaElement_nonneg F ξ)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int).mpr ?_
  refine hU_pos.trans_le (measure_mono fun ξ hξ ↦ ?_)
  have harea : 0 < surfaceAreaElement F ξ :=
    (surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr (hnc ξ hξ.1)
  exact ⟨(mul_pos (mul_pos (hρ ξ hξ.1) (sq_pos_of_ne_zero hξ.2)) harea).ne', hξ.1⟩

/-- Symmetry and positive definiteness of `M_u = ⊕_{k=1}^3 M_u` (`Article.tex:369`). -/
theorem posDef_dispMassMatrix {m : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S)
    {rhou : EuclideanSpace ℝ (Fin 2) → ℝ} {B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0) (hρ : ∀ ξ ∈ S, 0 < rhou ξ)
    (hB_cont : ∀ i, ContinuousOn (B i) S)
    (hB_li : ∀ c : Fin m → ℝ, (∀ ξ ∈ S, ∑ i, c i * B i ξ = 0) → c = 0)
    (hint : ∀ i j, IntegrableOn (fun ξ ↦ rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) S) :
    (dispMassMatrix F S rhou B).PosDef := by
  rw [dispMassMatrix, Matrix.blockDiagonal_posDef_iff]
  exact fun _ ↦ posDef_dispMassBlock hS hnc hρ hB_cont hB_li hint

/-- Symmetry and positive definiteness of the rotation consistent mass matrix `M_θ`
(`Article.tex:369`). -/
theorem posDef_rotMassMatrix {m : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S) (hF : ContDiffOn ℝ 1 F S)
    {rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ} {B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0) (hρθ : ∀ ξ ∈ S, 0 < rhotheta ξ)
    (hB_cont : ∀ i, ContinuousOn (B i) S)
    (hB_li : ∀ c : Fin m → ℝ, (∀ ξ ∈ S, ∑ i, c i * B i ξ = 0) → c = 0)
    (hintT : ∀ α β i j, IntegrableOn
      (fun ξ ↦ rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ)
      S) :
    (rotMassMatrix F S rhotheta B).PosDef := by
  have hsym : (rotMassMatrix F S rhotheta B).IsHermitian := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, rotMassMatrix_apply, rotMassBlock_apply]
    congr 1; ext ξ
    rw [invFirstFundForm_symm F ξ β α]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun c hc ↦ ?_
  rw [star_trivial]
  let w : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun ξ α ↦ ∑ i : Fin m, c (i, α) * B i ξ
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    rhotheta ξ * (∑ α : Fin 2, ∑ β : Fin 2, w ξ α * invFirstFundForm F ξ α β * w ξ β) *
      surfaceAreaElement F ξ
  have hquad_fn :
      (fun ξ ↦ ∑ p : Fin m × Fin 2, ∑ q : Fin m × Fin 2,
        c p * (rhotheta ξ * B p.1 ξ * B q.1 ξ * invFirstFundForm F ξ p.2 q.2 *
          surfaceAreaElement F ξ) * c q) = g := by
    ext ξ
    simp only [g, w, Fintype.sum_prod_type_right, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext α
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_int :
      IntegrableOn (fun ξ ↦ ∑ p : Fin m × Fin 2, ∑ q : Fin m × Fin 2,
        c p * (rhotheta ξ * B p.1 ξ * B q.1 ξ * invFirstFundForm F ξ p.2 q.2 *
          surfaceAreaElement F ξ) * c q) S :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ by
      simpa only [mul_assoc] using ((hintT p.2 q.2 p.1 q.1).const_mul (c p)).mul_const (c q)
  have hquad : c ⬝ᵥ (rotMassMatrix F S rhotheta B *ᵥ c) = ∫ ξ in S, g ξ := by
    have hdot :
        c ⬝ᵥ (rotMassMatrix F S rhotheta B *ᵥ c) =
          ∑ p : Fin m × Fin 2, ∑ q : Fin m × Fin 2,
            ∫ ξ in S, c p * (rhotheta ξ * B p.1 ξ * B q.1 ξ * invFirstFundForm F ξ p.2 q.2 *
              surfaceAreaElement F ξ) * c q := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨i, α⟩ _ ↦ Finset.sum_congr rfl fun ⟨j, β⟩ _ ↦ ?_
      rw [rotMassMatrix_apply, rotMassBlock_apply, ← integral_mul_const, ← integral_const_mul]
      congr 1; ext ξ; ring
    have hswap :
        (∑ p : Fin m × Fin 2, ∑ q : Fin m × Fin 2,
            ∫ ξ in S, c p * (rhotheta ξ * B p.1 ξ * B q.1 ξ * invFirstFundForm F ξ p.2 q.2 *
              surfaceAreaElement F ξ) * c q) =
          ∫ ξ in S, ∑ p : Fin m × Fin 2, ∑ q : Fin m × Fin 2,
            c p * (rhotheta ξ * B p.1 ξ * B q.1 ξ * invFirstFundForm F ξ p.2 q.2 *
              surfaceAreaElement F ξ) * c q := by
      have hinner : ∀ p : Fin m × Fin 2,
          (∑ q : Fin m × Fin 2, ∫ ξ in S, c p * (rhotheta ξ * B p.1 ξ * B q.1 ξ *
              invFirstFundForm F ξ p.2 q.2 * surfaceAreaElement F ξ) * c q) =
            ∫ ξ in S, ∑ q : Fin m × Fin 2, c p * (rhotheta ξ * B p.1 ξ * B q.1 ξ *
              invFirstFundForm F ξ p.2 q.2 * surfaceAreaElement F ξ) * c q := fun p ↦
        (integral_finsetSum _ fun q _ ↦ ((hintT p.2 q.2 p.1 q.1).const_mul _).mul_const _).symm
      simp_rw [hinner]
      exact (integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
        ((hintT p.2 q.2 p.1 q.1).const_mul _).mul_const _).symm
    rw [hdot, hswap, hquad_fn]
  rw [hquad]
  let qform : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ ∑ α : Fin 2, ∑ β : Fin 2, w ξ α * invFirstFundForm F ξ α β * w ξ β
  have hq_cont : ContinuousOn qform S :=
    continuousOn_finsetSum _ fun α _ ↦ continuousOn_finsetSum _ fun β _ ↦
      ((continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hB_cont i)).mul
        (continuousOn_invFirstFundForm hS hF hnc α β)).mul
        (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hB_cont i))
  have hne_pair : ∃ ξ₀ ∈ S, w ξ₀ ≠ 0 := by
    obtain ⟨⟨i₀, α₀⟩, hiα⟩ := Function.ne_iff.mp hc
    have hcα : (fun i : Fin m ↦ c (i, α₀)) ≠ 0 := fun h0 ↦ hiα (congrFun h0 i₀)
    have hξ : ∃ ξ₀ ∈ S, w ξ₀ α₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hcα (hB_li _ hnone)
    obtain ⟨ξ₀, hξ₀, hw₀⟩ := hξ
    exact ⟨ξ₀, hξ₀, fun h0 ↦ hw₀ (congrFun h0 α₀)⟩
  obtain ⟨ξ₀, hξ₀, hw₀⟩ := hne_pair
  have hq_pos0 : 0 < qform ξ₀ := by
    have hpos := (invFirstFundForm_posDef (hnc ξ₀ hξ₀)).dotProduct_mulVec_pos hw₀
    rw [star_trivial] at hpos
    simpa only [qform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hpos
  let U : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ qform ⁻¹' Set.Ioi 0
  have hU_pos : 0 < volume U :=
    (hq_cont.isOpen_inter_preimage hS isOpen_Ioi).measure_pos volume ⟨ξ₀, hξ₀, hq_pos0⟩
  have hg_int : IntegrableOn g S := hquad_fn ▸ hsum_int
  have hg_nn : 0 ≤ᵐ[volume.restrict S] g := by
    change ∀ᵐ ξ ∂volume.restrict S, 0 ≤ g ξ
    rw [ae_restrict_iff' hS.measurableSet]
    refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
    have hq_nn : 0 ≤ qform ξ := by
      have hnn := (invFirstFundForm_posDef (hnc ξ hξ)).posSemidef.dotProduct_mulVec_nonneg (w ξ)
      rw [star_trivial] at hnn
      simpa only [qform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hnn
    exact mul_nonneg (mul_nonneg (hρθ ξ hξ).le hq_nn) (surfaceAreaElement_nonneg F ξ)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int).mpr ?_
  refine hU_pos.trans_le (measure_mono fun ξ hξ ↦ ?_)
  have harea : 0 < surfaceAreaElement F ξ :=
    (surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr (hnc ξ hξ.1)
  exact ⟨(mul_pos (mul_pos (hρθ ξ hξ.1) hξ.2) harea).ne', hξ.1⟩

/-- Symmetry and positive definiteness of the full consistent mass matrix `M = M_u ⊕ M_θ`
(`Article.tex:369`). -/
theorem posDef_consistentMassMatrix {m : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S) (hF : ContDiffOn ℝ 1 F S)
    {rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ} {B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0)
    (hρu : ∀ ξ ∈ S, 0 < rhou ξ) (hρθ : ∀ ξ ∈ S, 0 < rhotheta ξ)
    (hB_cont : ∀ i, ContinuousOn (B i) S)
    (hB_li : ∀ c : Fin m → ℝ, (∀ ξ ∈ S, ∑ i, c i * B i ξ = 0) → c = 0)
    (hintU : ∀ i j, IntegrableOn (fun ξ ↦ rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) S)
    (hintT : ∀ α β i j, IntegrableOn
      (fun ξ ↦ rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ)
      S) :
    (consistentMassMatrix F S rhou rhotheta B).PosDef := by
  rw [consistentMassMatrix_def, Matrix.PosDef.fromBlocks_diagonal_iff]
  exact ⟨posDef_dispMassMatrix hS hnc hρu hB_cont hB_li hintU,
    posDef_rotMassMatrix hS hF hnc hρθ hB_cont hB_li hintT⟩

/-- General coupled consistent mass matrix induced by a possibly non-diagonal symmetric
`5 × 5` inertia kernel `W(ξ)` (`Article.tex:369`, `Remark Article.tex:1141-1143`). -/
def coupledMassMatrix {m : ℕ} {d : Type*}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (W : EuclideanSpace ℝ (Fin 2) → Matrix d d ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix (Fin m × d) (Fin m × d) ℝ :=
  Matrix.of fun p q ↦ ∫ ξ in S, B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ

theorem coupledMassMatrix_apply {m : ℕ} {d : Type*}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (W : EuclideanSpace ℝ (Fin 2) → Matrix d d ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (p q : Fin m × d) :
    coupledMassMatrix F S W B p q =
      ∫ ξ in S, B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ := by rfl

/-- When the generalized inertia matrix `W(ξ)` is positive definite and continuous on `S`
(even if non-diagonal, `Article.tex:369`), the coupled consistent mass matrix remains SPD. -/
theorem posDef_coupledMassMatrix_of_posDef {m : ℕ} {d : Type*} [Finite d]
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S)
    {W : EuclideanSpace ℝ (Fin 2) → Matrix d d ℝ} {B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0) (hW_pd : ∀ ξ ∈ S, (W ξ).PosDef)
    (hW_cont : ∀ r s, ContinuousOn (fun ξ ↦ W ξ r s) S)
    (hB_cont : ∀ i, ContinuousOn (B i) S)
    (hB_li : ∀ c : Fin m → ℝ, (∀ ξ ∈ S, ∑ i, c i * B i ξ = 0) → c = 0)
    (hint : ∀ r s i j,
      IntegrableOn (fun ξ ↦ B i ξ * B j ξ * W ξ r s * surfaceAreaElement F ξ) S) :
    (coupledMassMatrix F S W B).PosDef := by
  cases nonempty_fintype d
  have hsym : (coupledMassMatrix F S W B).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, coupledMassMatrix_apply]
    refine setIntegral_congr_fun hS.measurableSet fun ξ hξ ↦ ?_
    have hWsym : W ξ q.2 p.2 = W ξ p.2 q.2 := by
      have h := congrFun (congrFun (hW_pd ξ hξ).isHermitian p.2) q.2
      simpa [Matrix.conjTranspose_apply] using h
    rw [hWsym]; ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun c hc ↦ ?_
  rw [star_trivial]
  let w : EuclideanSpace ℝ (Fin 2) → d → ℝ := fun ξ r ↦ ∑ i : Fin m, c (i, r) * B i ξ
  let qform : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ ∑ r : d, ∑ s : d, w ξ r * W ξ r s * w ξ s
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ qform ξ * surfaceAreaElement F ξ
  have hquad_fn :
      (fun ξ ↦ ∑ p : Fin m × d, ∑ q : Fin m × d,
        c p * (B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ) * c q) = g := by
    ext ξ
    simp only [g, qform, w, Fintype.sum_prod_type_right, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext r
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_int :
      IntegrableOn (fun ξ ↦ ∑ p : Fin m × d, ∑ q : Fin m × d,
        c p * (B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ) * c q) S :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ by
      simpa only [mul_assoc] using ((hint p.2 q.2 p.1 q.1).const_mul (c p)).mul_const (c q)
  have hquad : c ⬝ᵥ (coupledMassMatrix F S W B *ᵥ c) = ∫ ξ in S, g ξ := by
    have hdot :
        c ⬝ᵥ (coupledMassMatrix F S W B *ᵥ c) =
          ∑ p : Fin m × d, ∑ q : Fin m × d,
            ∫ ξ in S, c p * (B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ) * c q := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun (p : Fin m × d) _ ↦
        Finset.sum_congr rfl fun (q : Fin m × d) _ ↦ ?_
      rw [coupledMassMatrix_apply, ← integral_mul_const, ← integral_const_mul]
      congr 1; ext ξ; ring
    have hswap :
        (∑ p : Fin m × d, ∑ q : Fin m × d,
            ∫ ξ in S, c p * (B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ) * c q) =
          ∫ ξ in S, ∑ p : Fin m × d, ∑ q : Fin m × d,
            c p * (B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ) * c q := by
      have hinner : ∀ p : Fin m × d,
          (∑ q : Fin m × d, ∫ ξ in S,
              c p * (B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ) * c q) =
            ∫ ξ in S, ∑ q : Fin m × d,
              c p * (B p.1 ξ * B q.1 ξ * W ξ p.2 q.2 * surfaceAreaElement F ξ) * c q := fun p ↦
        (integral_finsetSum _ fun q _ ↦ ((hint p.2 q.2 p.1 q.1).const_mul _).mul_const _).symm
      simp_rw [hinner]
      exact (integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
        ((hint p.2 q.2 p.1 q.1).const_mul _).mul_const _).symm
    rw [hdot, hswap, hquad_fn]
  rw [hquad]
  have hq_cont : ContinuousOn qform S :=
    continuousOn_finsetSum _ fun r _ ↦ continuousOn_finsetSum _ fun s _ ↦
      ((continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hB_cont i)).mul
        (hW_cont r s)).mul
        (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hB_cont i))
  have hne_pair : ∃ ξ₀ ∈ S, w ξ₀ ≠ 0 := by
    obtain ⟨⟨i₀, r₀⟩, hir⟩ := Function.ne_iff.mp hc
    have hcr : (fun i : Fin m ↦ c (i, r₀)) ≠ 0 := fun h0 ↦ hir (congrFun h0 i₀)
    obtain ⟨ξ₀, hξ₀, hw₀⟩ : ∃ ξ₀ ∈ S, w ξ₀ r₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hcr (hB_li _ hnone)
    exact ⟨ξ₀, hξ₀, fun h0 ↦ hw₀ (congrFun h0 r₀)⟩
  obtain ⟨ξ₀, hξ₀, hw₀⟩ := hne_pair
  have hq_pos0 : 0 < qform ξ₀ := by
    have hpos := (hW_pd ξ₀ hξ₀).dotProduct_mulVec_pos hw₀
    rw [star_trivial] at hpos
    simpa only [qform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hpos
  have hU_pos : 0 < volume (S ∩ qform ⁻¹' Set.Ioi 0) :=
    (hq_cont.isOpen_inter_preimage hS isOpen_Ioi).measure_pos volume ⟨ξ₀, hξ₀, hq_pos0⟩
  have hg_int : IntegrableOn g S := hquad_fn ▸ hsum_int
  have hg_nn : 0 ≤ᵐ[volume.restrict S] g := by
    change ∀ᵐ ξ ∂volume.restrict S, 0 ≤ g ξ
    rw [ae_restrict_iff' hS.measurableSet]
    refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
    have hq_nn : 0 ≤ qform ξ := by
      have hnn := (hW_pd ξ hξ).posSemidef.dotProduct_mulVec_nonneg (w ξ)
      rw [star_trivial] at hnn
      simpa only [qform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hnn
    exact mul_nonneg hq_nn (surfaceAreaElement_nonneg F ξ)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int).mpr ?_
  refine hU_pos.trans_le (measure_mono fun ξ hξ ↦ ?_)
  have harea : 0 < surfaceAreaElement F ξ :=
    (surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr (hnc ξ hξ.1)
  exact ⟨(mul_pos hξ.2 harea).ne', hξ.1⟩

/-- **Negative off-diagonal mass block entry despite `B ≥ 0` (`Article.tex:369`):**
for `F(ξ₁, ξ₂) = (ξ₁ + ξ₂, ξ₂, 0)` on `S = (0, 1)²` and nonnegative constant basis `B₀ = 1`,
`a^{01} = -1 < 0` makes the consistent rotation mass block entry `(M_θ^{01})_{00} < 0`. -/
theorem exists_neg_rotMassBlock_entry_of_nonneg_basis :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun ξ ↦ toLp 2 ![ξ 0 + ξ 1, ξ 1, 0]
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ | ξ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ ξ 1 ∈ Set.Ioo (0 : ℝ) 1}
    let B : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    (∀ i ξ, 0 ≤ B i ξ) ∧ rotMassBlock F S (fun _ ↦ 1) B 0 1 0 0 < 0 := by
  intro F S B
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hF_fun : F = fun ξ ↦ (P0 ξ + P1 ξ) • e0 + P1 ξ • e1 := by
    ext ξ k; fin_cases k <;> simp [F, P0, P1, e0, e1]
  have hfderiv : ∀ ξ, fderiv ℝ F ξ = (P0 + P1).smulRight e0 + P1.smulRight e1 := fun ξ ↦ by
    have hd0 := ((P0.hasFDerivAt (x := ξ)).fun_add (P1.hasFDerivAt (x := ξ))).smul_const e0
    have hd1 := (P1.hasFDerivAt (x := ξ)).smul_const e1
    rw [hF_fun, (hd0.fun_add hd1).fderiv]
  have htan0 : ∀ ξ, paramTangent F ξ 0 = toLp 2 ![1, 0, 0] := fun ξ ↦ by
    rw [paramTangent_def, hfderiv]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have htan1 : ∀ ξ, paramTangent F ξ 1 = toLp 2 ![1, 1, 0] := fun ξ ↦ by
    rw [paramTangent_def, hfderiv]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have hnc_eq : ∀ ξ, normalCross F ξ = toLp 2 ![0, 0, 1] := fun ξ ↦ by
    rw [normalCross_def, htan0, htan1]; ext k; fin_cases k <;> simp [cross_apply]
  have hnc : ∀ ξ, normalCross F ξ ≠ 0 := fun ξ h0 ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    rw [hnc_eq] at h2; simp at h2
  have hI00 : ∀ ξ, firstFundForm F ξ 0 0 = 1 := fun ξ ↦ by
    rw [firstFundForm_apply, htan0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    norm_num
  have hI01 : ∀ ξ, firstFundForm F ξ 0 1 = 1 := fun ξ ↦ by
    simp [firstFundForm_apply, htan0, htan1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
  have hI10 : ∀ ξ, firstFundForm F ξ 1 0 = 1 := fun ξ ↦ by
    simp [firstFundForm_apply, htan0, htan1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
  have hI11 : ∀ ξ, firstFundForm F ξ 1 1 = 2 := fun ξ ↦ by
    rw [firstFundForm_apply, htan1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    norm_num
  have hconst : ∀ ξ, (1 : ℝ) * B 0 ξ * B 0 ξ * invFirstFundForm F ξ 0 1 *
      surfaceAreaElement F ξ = -1 := fun ξ ↦ by
    have hs : surfaceAreaElement F ξ = 1 := by
      rw [surfaceAreaElement_def, hnc_eq, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
    have hdet : (firstFundForm F ξ).det = 1 := by
      rw [Matrix.det_fin_two, hI00, hI01, hI10, hI11]; norm_num
    obtain ⟨_, ha01, _, _⟩ := invFirstFundForm_eq_div_det (hnc ξ)
    rw [ha01, hI01, hdet]
    simp [B, hs]
  refine ⟨fun _ _ ↦ by norm_num [B], ?_⟩
  rw [rotMassBlock_apply]
  simp_rw [hconst, setIntegral_const, smul_eq_mul]
  have hS_open : IsOpen S :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)))
  have hS_pos : 0 < volume.real S := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨hS_open.measure_pos volume ⟨toLp 2 ![1 / 2, 1 / 2],
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    have hle : volume S ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
      refine measure_mono fun ξ hξ ↦ ?_
      simp only [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [hξ.1.1, hξ.1.2, hξ.2.1, hξ.2.2]
    exact hle.trans_lt measure_ball_lt_top
  linarith

end ConsistentMass

end Papers.arxiv_2509_00522
