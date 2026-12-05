module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Welters, "Effective Operators in the
   Theory of Composites: Hilbert Space Framework", arXiv:2512.09860 (v1),
   https://arxiv.org/abs/2512.09860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09860.PeriodicHodge
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

/-!
# Periodic Multiplication Operators and Effective Conductivity Tensor

Formalizes Section 3 (`L644–671`) of Aaron Welters, *Effective Operators in the Theory of
Composites: Hilbert Space Framework* (`arXiv:2512.09860v1`): multiplication operators from
`L^∞_#(Ω)` and `[L^∞_#(Ω)]^{d×d}`, the identification `L(U) ≃ 𝕜^{d×d}`, the effective conductivity
tensor `σ_*`, and the average-field relation `J₀ = ⟨L(E₀ + E)⟩ = L_* E₀`.

## Source correspondence

Cites `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex`
(`arXiv:2512.09860v1`):
* `L644–655`: `periodicEffectiveTensor_eq_avg`.
* `L657–671`: `scalarMulOp`, `matrixMulOp`, `constVecEquiv`, `matToUEquiv`, `effectiveTensor`,
  `effectiveTensor_unique`.

## Formalization notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_09860

open MeasureTheory ContinuousLinearMap Submodule UnitAddTorus
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace ComplexConjugate ENNReal

/-! ### Multiplication Operators, Matrix Equivalence, and Effective Tensor -/

section MultiplicationAndEffectiveTensor

variable {𝕜 : Type*} {d : ℕ} [RCLike 𝕜]

/-- Pointwise left multiplication on `PeriodicVecL2 𝕜 d` by `a ∈ L^∞(𝕋^d; 𝕜)`. -/
def scalarMulOp (a : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜 :
    𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)).holderL volume ∞ 2 2 a

/-- Definitional unfolding of `scalarMulOp`. -/
theorem scalarMulOp_def (a : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    scalarMulOp (d := d) a = (ContinuousLinearMap.lsmul 𝕜 𝕜 :
      𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)).holderL volume ∞ 2 2 a :=
  by rfl

/-- Pointwise a.e. formula for `scalarMulOp a F`. -/
theorem scalarMulOp_ae (a : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d))))
    (F : PeriodicVecL2 𝕜 d) :
    (scalarMulOp a F : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d)) =ᵐ[volume]
      fun x ↦ a x • F x := by
  simpa only [scalarMulOp_def, holderL_apply_apply, lsmul_apply] using
    (lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)).coeFn_holder
      (r := 2) a F

/-- Operator-norm bound `‖scalarMulOp a‖ ≤ ‖a‖` on `PeriodicVecL2 𝕜 d`. -/
theorem norm_scalarMulOp_le (a : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖scalarMulOp (d := d) a‖ ≤ ‖a‖ := by
  let B : 𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) := lsmul 𝕜 𝕜
  have hB : ‖B‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun c ↦
    opNorm_le_bound _ (by positivity) fun v ↦ by simp [B, norm_smul]
  refine opNorm_le_bound _ (norm_nonneg a) fun F ↦ ?_
  calc ‖scalarMulOp a F‖ = ‖B.holder 2 a F‖ := by rfl
    _ ≤ ‖B‖ * ‖a‖ * ‖F‖ := norm_holder_apply_apply_le B a F
    _ ≤ 1 * ‖a‖ * ‖F‖ := by gcongr
    _ = ‖a‖ * ‖F‖ := by rw [one_mul]

/-- `scalarMulOp 0 = 0`. -/
@[simp, grind =] theorem scalarMulOp_zero :
    scalarMulOp (𝕜 := 𝕜) (d := d) (0 : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) = 0 :=
  by simp [scalarMulOp_def]

/-- `scalarMulOp 1 = 1`. -/
@[simp, grind =] theorem scalarMulOp_one :
    scalarMulOp (𝕜 := 𝕜) (d := d) (1 : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) = 1 :=
  by ext F; filter_upwards [scalarMulOp_ae 1 F, Lp.coeFn_one (E := 𝕜) (μ := volume)]
       with x h1 h2; simp [h1, h2]

/-- Additivity of `scalarMulOp` in its symbol. -/
@[simp, grind =] theorem scalarMulOp_add
    (a b : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    scalarMulOp (d := d) (a + b) = scalarMulOp a + scalarMulOp b := by simp [scalarMulOp_def]

/-- `𝕜`-linearity of `scalarMulOp` in its symbol. -/
@[simp, grind =] theorem scalarMulOp_smul
    (c : 𝕜) (a : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    scalarMulOp (d := d) (c • a) = c • scalarMulOp a := by simp [scalarMulOp_def]

/-- Composition of scalar multiplication operators multiplies their symbols. -/
theorem scalarMulOp_comp (a b : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    scalarMulOp (d := d) a ∘L scalarMulOp b = scalarMulOp (a * b) := by
  ext F; filter_upwards [scalarMulOp_ae a (scalarMulOp b F), scalarMulOp_ae b F,
    scalarMulOp_ae (a * b) F, Lp.coeFn_mul a b] with x ha hb hab hmul
  simp only [comp_apply, ha, hb, hab, hmul, Pi.mul_apply, smul_smul]

/-- Adjoint of `scalarMulOp a` is `scalarMulOp (star a)`. -/
@[simp, grind =] theorem scalarMulOp_adjoint
    (a : Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    (scalarMulOp (d := d) a).adjoint = scalarMulOp (star a) := by
  refine ((eq_adjoint_iff _ _).2 fun F G ↦ ?_).symm; rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [scalarMulOp_ae (star a) F, scalarMulOp_ae a G,
    Lp.coeFn_star a] with x h1 h2 h3; simp [h1, h2, h3, inner_smul_left, inner_smul_right]

/-- Constant scalar symbol acts by scalar multiplication `c • 1` on `PeriodicVecL2 𝕜 d`. -/
@[simp, grind =] theorem scalarMulOp_const (c : 𝕜) :
    scalarMulOp (d := d) (Lp.const ∞ (volume : Measure (UnitAddTorus (Fin d))) c) = c • 1 := by
  ext F; filter_upwards [scalarMulOp_ae (Lp.const ∞ volume c) F, Lp.coeFn_smul c F]
    with x h1 h3; simp [h1, h3]

/-- Matrix-valued pointwise left multiplication operator `L_σ` on `PeriodicVecL2 𝕜 d`. -/
def matrixMulOp (σ : Fin d → Fin d → Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d :=
  ∑ i : Fin d, ∑ j : Fin d,
    ((toSpanSingleton 𝕜 (EuclideanSpace.single i (1 : 𝕜))).compLpL 2 volume) ∘L
      ((ContinuousLinearMap.mul 𝕜 𝕜).holderL volume ∞ 2 2 (σ i j)) ∘L
      ((EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).compLpL 2 volume)

/-- Definitional unfolding of `matrixMulOp`. -/
theorem matrixMulOp_def (σ : Fin d → Fin d → Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d)))) :
    matrixMulOp σ = ∑ i : Fin d, ∑ j : Fin d,
      ((toSpanSingleton 𝕜 (EuclideanSpace.single i (1 : 𝕜))).compLpL 2 volume) ∘L
        ((ContinuousLinearMap.mul 𝕜 𝕜).holderL volume ∞ 2 2 (σ i j)) ∘L
        ((EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).compLpL 2 volume) := by rfl

private theorem coeFn_finset_sum_vec {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (g : ι → Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ((∑ i ∈ s, g i : Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))) :
        UnitAddTorus (Fin d) → E) =ᵐ[volume] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 (volume : Measure (UnitAddTorus (Fin d)))] with _ hx
    rw [Finset.sum_empty, Finset.sum_empty]; exact hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with _ hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hadd.trans (by rw [Pi.add_apply, hih])

/-- Pointwise a.e. formula for `matrixMulOp σ F`. -/
theorem matrixMulOp_ae (σ : Fin d → Fin d → Lp 𝕜 ∞ (volume : Measure (UnitAddTorus (Fin d))))
    (F : PeriodicVecL2 𝕜 d) :
    (matrixMulOp σ F : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d)) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, σ i j x * F x j := by
  let f (j : Fin d) :=
    ((EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).compLpL 2 volume) F
  let g (i j : Fin d) := ((ContinuousLinearMap.mul 𝕜 𝕜).holderL volume ∞ 2 2 (σ i j)) (f j)
  let term (i j : Fin d) :=
    ((toSpanSingleton 𝕜 (EuclideanSpace.single i (1 : 𝕜))).compLpL 2 volume) (g i j)
  have hterm (i j : Fin d) : (term i j : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d))
      =ᵐ[volume] fun x ↦ (σ i j x * F x j) • EuclideanSpace.single i (1 : 𝕜) := by
    filter_upwards [(toSpanSingleton 𝕜 (EuclideanSpace.single i (1 : 𝕜))).coeFn_compLpL (g i j),
      (ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder (r := 2) (σ i j) (f j),
      (EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin d) →L[𝕜] 𝕜).coeFn_compLpL F]
      with x h1 h2 h3
    dsimp only [term, g, f] at h1 h2 ⊢
    rw [h1, toSpanSingleton_apply, holderL_apply_apply, h2, mul_apply', h3,
      EuclideanSpace.coe_proj]
  have hsum_i : (matrixMulOp σ F : UnitAddTorus (Fin d) → EuclideanSpace 𝕜 (Fin d)) =ᵐ[volume]
      fun x ↦ ∑ i : Fin d, (∑ j : Fin d, term i j) x := by
    simpa only [matrixMulOp_def, FunLike.coe_sum, Finset.sum_apply, comp_apply] using
      coeFn_finset_sum_vec Finset.univ (fun i : Fin d ↦ ∑ j : Fin d, term i j)
  have hsum_j (i : Fin d) : ∀ᵐ x : UnitAddTorus (Fin d),
      ((∑ j : Fin d, term i j : PeriodicVecL2 𝕜 d) x) =
        ∑ j : Fin d, (σ i j x * F x j) • EuclideanSpace.single i (1 : 𝕜) := by
    filter_upwards [coeFn_finset_sum_vec Finset.univ (fun j : Fin d ↦ term i j),
      ae_all_iff.mpr (hterm i)] with x hx1 hx2
    rw [hx1]; exact Finset.sum_congr rfl fun j _ ↦ hx2 j
  filter_upwards [hsum_i, ae_all_iff.mpr hsum_j] with x hx1 hx2
  rw [hx1]; ext i
  rw [show (∑ k : Fin d, ((∑ j : Fin d, term k j : PeriodicVecL2 𝕜 d) x)) i = ∑ k : Fin d,
    ∑ j : Fin d, ((σ k j x * F x j) • EuclideanSpace.single k (1 : 𝕜)) i by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, hx2], Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro k _ hki; simp [EuclideanSpace.single, hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Constant matrix `A : Matrix (Fin d) (Fin d) 𝕜` acts via `(Matrix.toEuclideanCLM A).compLpL`.
-/
theorem matrixMulOp_const (A : Matrix (Fin d) (Fin d) 𝕜) :
    matrixMulOp (fun i j ↦ Lp.const ∞ (volume : Measure (UnitAddTorus (Fin d))) (A i j)) =
      (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A).compLpL 2 volume := by
  ext F
  filter_upwards [matrixMulOp_ae (fun i j ↦ Lp.const ∞ volume (A i j)) F,
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A).coeFn_compLpL F,
    ae_all_iff.mpr fun p : Fin d × Fin d ↦ Lp.coeFn_const ∞ volume (A p.1 p.2)] with x h1 h2 h3
  rw [h1, h2]; ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

section
variable (𝕜 d)

/-- Unitary equivalence `EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] ↥(periodicHodgeTriple 𝕜 d).U`. -/
def constVecEquiv :
    EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] ↥(periodicHodgeTriple 𝕜 d).U where
  toFun v := ⟨Lp.const 2 volume v,
    (periodicHodgeTriple_U 𝕜 d).symm ▸ (mem_uniformSubspace_iff_exists_const _).mpr ⟨v, rfl⟩⟩
  invFun u := vecAvg (u : PeriodicVecL2 𝕜 d)
  map_add' u v :=
    Subtype.ext (map_add (Lp.constL 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜) u v)
  map_smul' c u :=
    Subtype.ext (map_smul (Lp.constL 2 (volume : Measure (UnitAddTorus (Fin d))) 𝕜) c u)
  left_inv v := vecAvg_const v
  right_inv u := Subtype.ext
    ((mem_uniformSubspace_iff (u : PeriodicVecL2 𝕜 d)).mp ((periodicHodgeTriple_U 𝕜 d) ▸ u.2)).symm
  norm_map' v := by
    change ‖Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) v‖ = ‖v‖
    simpa [probReal_univ] using Lp.norm_const' (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (p := 2) (c := v) (by norm_num) (by norm_num)

end

/-- Forward evaluation of `constVecEquiv`. -/
@[simp, grind =] theorem constVecEquiv_apply (v : EuclideanSpace 𝕜 (Fin d)) :
    ((constVecEquiv 𝕜 d v : ↥(periodicHodgeTriple 𝕜 d).U) : PeriodicVecL2 𝕜 d) =
      Lp.const 2 volume v := by rfl

/-- Inverse evaluation of `constVecEquiv`. -/
@[simp, grind =] theorem constVecEquiv_symm_apply (u : ↥(periodicHodgeTriple 𝕜 d).U) :
    (constVecEquiv 𝕜 d).symm u = vecAvg (u : PeriodicVecL2 𝕜 d) := by rfl

section
variable (𝕜 d)

/-- `𝕜`-linear equivalence identifying `Matrix (Fin d) (Fin d) 𝕜` with operators on `U`. -/
def matToUEquiv :
    Matrix (Fin d) (Fin d) 𝕜 ≃ₗ[𝕜]
      (↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) where
  toFun A := (constVecEquiv 𝕜 d : EuclideanSpace 𝕜 (Fin d) →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) ∘L
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A) ∘L
    ((constVecEquiv 𝕜 d).symm : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] EuclideanSpace 𝕜 (Fin d))
  invFun T := (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d)).symm
    (((constVecEquiv 𝕜 d).symm : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ∘L
      T ∘L (constVecEquiv 𝕜 d : EuclideanSpace 𝕜 (Fin d) →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U))
  map_add' _ _ := by ext u : 1; simp only [comp_apply, map_add, add_apply]
  map_smul' _ _ := by ext u : 1; simp only [comp_apply, map_smul, smul_apply, RingHom.id_apply]
  left_inv A := by
    dsimp only; rw [show (((constVecEquiv 𝕜 d).symm : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] _) ∘L
      ((constVecEquiv 𝕜 d : _ →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) ∘L
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A) ∘L
        ((constVecEquiv 𝕜 d).symm : ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] _)) ∘L
      (constVecEquiv 𝕜 d : _ →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U)) =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A from by ext v : 1; simp]
    exact (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d)).symm_apply_apply A
  right_inv T := by
    dsimp only; rw [StarAlgEquiv.apply_symm_apply]; ext u : 1
    change constVecEquiv 𝕜 d ((constVecEquiv 𝕜 d).symm
      (T (constVecEquiv 𝕜 d ((constVecEquiv 𝕜 d).symm u)))) = T u
    rw [(constVecEquiv 𝕜 d).apply_symm_apply, (constVecEquiv 𝕜 d).apply_symm_apply]

end

/-- Definitional unfolding of `matToUEquiv`. -/
theorem matToUEquiv_def (A : Matrix (Fin d) (Fin d) 𝕜) :
    matToUEquiv 𝕜 d A =
      (constVecEquiv 𝕜 d : EuclideanSpace 𝕜 (Fin d) →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) ∘L
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A) ∘L
        ((constVecEquiv 𝕜 d).symm :
          ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] EuclideanSpace 𝕜 (Fin d)) := by rfl

/-- Pointwise evaluation of `matToUEquiv`. -/
@[simp, grind =] theorem matToUEquiv_apply
    (A : Matrix (Fin d) (Fin d) 𝕜) (u : ↥(periodicHodgeTriple 𝕜 d).U) :
    matToUEquiv 𝕜 d A u = constVecEquiv 𝕜 d
      (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A ((constVecEquiv 𝕜 d).symm u)) := by rfl

/-- `matToUEquiv` sends the identity matrix `1` to `1 : L(U)`. -/
@[simp, grind =] theorem matToUEquiv_one :
    matToUEquiv 𝕜 d (1 : Matrix (Fin d) (Fin d) 𝕜) = 1 := by
  ext u : 1; simp only [matToUEquiv_apply, map_one, one_apply_eq_self]
  exact (constVecEquiv 𝕜 d).apply_symm_apply u

/-- `matToUEquiv` preserves multiplication. -/
theorem matToUEquiv_mul (A B : Matrix (Fin d) (Fin d) 𝕜) :
    matToUEquiv 𝕜 d (A * B) = matToUEquiv 𝕜 d A * matToUEquiv 𝕜 d B := by
  ext u : 1; simp [map_mul]

section
variable (𝕜 d)

private def matToURingEquiv :
    Matrix (Fin d) (Fin d) 𝕜 ≃+*
      (↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) where
  toEquiv := (matToUEquiv 𝕜 d).toEquiv; map_mul' := matToUEquiv_mul
  map_add' := map_add (matToUEquiv 𝕜 d)

end

/-- `matToUEquiv` sends conjugate transpose `Aᴴ` to the Hilbert-space adjoint. -/
@[simp, grind =] theorem matToUEquiv_conjTranspose (A : Matrix (Fin d) (Fin d) 𝕜) :
    matToUEquiv 𝕜 d Aᴴ = (matToUEquiv 𝕜 d A).adjoint := by
  refine (eq_adjoint_iff (matToUEquiv 𝕜 d Aᴴ) (matToUEquiv 𝕜 d A)).mpr fun u v ↦ ?_
  have hmat (x y : EuclideanSpace 𝕜 (Fin d)) :
      ⟪Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) Aᴴ x, y⟫_𝕜 =
        ⟪x, Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) A y⟫_𝕜 := by
    simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, RCLike.inner_apply, map_sum, map_mul, starRingEnd_apply,
      star_star, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [matToUEquiv_apply, matToUEquiv_apply, (constVecEquiv 𝕜 d).inner_map_eq_flip _ v, hmat,
    ← (constVecEquiv 𝕜 d).inner_map_map ((constVecEquiv 𝕜 d).symm u),
    (constVecEquiv 𝕜 d).apply_symm_apply u]

/-- `matToUEquiv` is an order isomorphism with respect to the Loewner order. -/
theorem matToUEquiv_le_iff (A B : Matrix (Fin d) (Fin d) 𝕜) :
    A ≤ B ↔ matToUEquiv 𝕜 d A ≤ matToUEquiv 𝕜 d B := by
  rw [Matrix.le_iff, ← Matrix.isPositive_toEuclideanLin_iff, ContinuousLinearMap.le_def,
    ← map_sub (matToUEquiv 𝕜 d), ← ContinuousLinearMap.isPositive_toLinearMap_iff]
  have hconj : ((matToUEquiv 𝕜 d (B - A) :
      ↥(periodicHodgeTriple 𝕜 d).U →L[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) :
      ↥(periodicHodgeTriple 𝕜 d).U →ₗ[𝕜] ↥(periodicHodgeTriple 𝕜 d).U) =
      (constVecEquiv 𝕜 d).toLinearMap ∘ₗ (Matrix.toEuclideanLin (B - A)) ∘ₗ
        (constVecEquiv 𝕜 d).symm.toLinearMap := by
    ext u : 1; change matToUEquiv 𝕜 d (B - A) u =
      constVecEquiv 𝕜 d (Matrix.toEuclideanLin (B - A) ((constVecEquiv 𝕜 d).symm u))
    rw [matToUEquiv_apply, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (B - A)]; rfl
  rw [hconj, LinearMap.isPositive_linearIsometryEquiv_conj_iff]

/-- `matToUEquiv` preserves invertibility (`IsUnit`). -/
theorem matToUEquiv_isUnit_iff (A : Matrix (Fin d) (Fin d) 𝕜) :
    IsUnit A ↔ IsUnit (matToUEquiv 𝕜 d A) := (isUnit_map_iff (matToURingEquiv 𝕜 d) A).symm

/-- `matToUEquiv` intertwines matrix inversion with `Ring.inverse`. -/
theorem matToUEquiv_inv (A : Matrix (Fin d) (Fin d) 𝕜) :
    matToUEquiv 𝕜 d A⁻¹ = Ring.inverse (matToUEquiv 𝕜 d A) := by
  by_cases hA : IsUnit A
  · rw [Matrix.nonsing_inv_eq_ringInverse]; exact map_ringInverse (matToURingEquiv 𝕜 d) A
  · rw [Matrix.nonsing_inv_apply_not_isUnit A (mt (Matrix.isUnit_iff_isUnit_det A).mpr hA),
      map_zero, Ring.inverse_non_unit _ (mt (matToUEquiv_isUnit_iff A).mpr hA)]

/-- `matToUEquiv` identifies positive definite matrices with strictly positive operators. -/
theorem matToUEquiv_posDef_iff (A : Matrix (Fin d) (Fin d) 𝕜) :
    A.PosDef ↔ IsStrictlyPositive (matToUEquiv 𝕜 d A) := by
  rw [← Matrix.isStrictlyPositive_iff_posDef, IsStrictlyPositive.iff_of_unital,
    IsStrictlyPositive.iff_of_unital, ← matToUEquiv_isUnit_iff, and_congr_left_iff]
  intro _; simpa only [map_zero] using matToUEquiv_le_iff (0 : Matrix (Fin d) (Fin d) 𝕜) A

/-- Effective conductivity tensor `σ_* ∈ 𝕜^{d×d}` associated with `L`. -/
def effectiveTensor (L : PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d) : Matrix (Fin d) (Fin d) 𝕜 :=
  (matToUEquiv 𝕜 d).symm (effectiveOp (periodicHodgeTriple 𝕜 d) L)

/-- Definitional unfolding of `effectiveTensor`. -/
theorem effectiveTensor_def (L : PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d) :
    effectiveTensor L = (matToUEquiv 𝕜 d).symm (effectiveOp (periodicHodgeTriple 𝕜 d) L) := by rfl

/-- `L_{σ_*} = L_*`: applying `matToUEquiv` to `effectiveTensor L` recovers `effectiveOp`. -/
@[simp, grind =] theorem matToUEquiv_effectiveTensor
    (L : PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d) :
    matToUEquiv 𝕜 d (effectiveTensor L) = effectiveOp (periodicHodgeTriple 𝕜 d) L :=
  (matToUEquiv 𝕜 d).apply_symm_apply _

/-- Uniqueness of the effective conductivity tensor under `(H0)`. -/
theorem effectiveTensor_unique {L : PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d}
    (h0 : HypH0 (periodicHodgeTriple 𝕜 d) L) (σ : Matrix (Fin d) (Fin d) 𝕜)
    (hσ : IsEffectiveOperator (periodicHodgeTriple 𝕜 d) L (matToUEquiv 𝕜 d σ)) :
    σ = effectiveTensor L := by
  apply (matToUEquiv 𝕜 d).injective; rw [matToUEquiv_effectiveTensor]
  exact (thm_mainClassicalZProbEffOp (periodicHodgeTriple 𝕜 d) h0).2.2 _ hσ

/-- Average-field relation for periodic Z-solutions: `J₀ = Lp.const 2 volume ⟨J₀ + J⟩`. -/
theorem periodicEffectiveTensor_eq_avg {L : PeriodicVecL2 𝕜 d →L[𝕜] PeriodicVecL2 𝕜 d}
    (E₀ J₀ : ↥(periodicHodgeTriple 𝕜 d).U) (E : ↥(periodicHodgeTriple 𝕜 d).E)
    (J : ↥(periodicHodgeTriple 𝕜 d).J)
    (hsol : IsZSolution (periodicHodgeTriple 𝕜 d) L E₀ J₀ E J) :
    (J₀ : PeriodicVecL2 𝕜 d) =
      Lp.const 2 volume (vecAvg ((J₀ : PeriodicVecL2 𝕜 d) + (J : PeriodicVecL2 𝕜 d))) ∧
    (J₀ : PeriodicVecL2 𝕜 d) =
      Lp.const 2 volume (vecAvg (L ((E₀ : PeriodicVecL2 𝕜 d) + (E : PeriodicVecL2 𝕜 d)))) ∧
    (HypH0 (periodicHodgeTriple 𝕜 d) L →
      vecAvg (L ((E₀ : PeriodicVecL2 𝕜 d) + (E : PeriodicVecL2 𝕜 d))) =
        Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin d) (effectiveTensor L)
          (vecAvg (E₀ : PeriodicVecL2 𝕜 d))) := by
  have hJ₀_const :=
    (mem_uniformSubspace_iff (J₀ : PeriodicVecL2 𝕜 d)).mp ((periodicHodgeTriple_U 𝕜 d) ▸ J₀.2)
  have havg_sum : vecAvg ((J₀ : PeriodicVecL2 𝕜 d) + (J : PeriodicVecL2 𝕜 d)) =
      vecAvg (J₀ : PeriodicVecL2 𝕜 d) := by
    rw [← vecAvgCLM_apply, map_add, vecAvgCLM_apply, vecAvgCLM_apply,
      ((mem_divFreeSubspace_iff (J : PeriodicVecL2 𝕜 d)).mp
        ((periodicHodgeTriple_J 𝕜 d) ▸ J.2)).1, add_zero]
  have hsol_eq := (isZSolution_def (periodicHodgeTriple 𝕜 d) L E₀ J₀ E J).mp hsol
  refine ⟨by rw [havg_sum]; exact hJ₀_const, by rw [← hsol_eq, havg_sum]; exact hJ₀_const,
    fun h0 ↦ ?_⟩
  rw [← hsol_eq, havg_sum,
    ((isZSolution_iff_eq_effectiveOp_of_hypH0 (periodicHodgeTriple 𝕜 d) h0 E₀ J₀ E J).mp hsol).1,
    ← matToUEquiv_effectiveTensor]
  simp only [matToUEquiv_apply, constVecEquiv_apply, constVecEquiv_symm_apply, vecAvg_const]

/-- Non-vacuity witness on `PeriodicVecL2 ℝ 2`: scalar conductivity `L = 2 • 1`. -/
theorem exists_periodicHodge_scalarConductivity_witness :
    let L : PeriodicVecL2 ℝ 2 →L[ℝ] PeriodicVecL2 ℝ 2 :=
      scalarMulOp (Lp.const ∞ (volume : Measure (UnitAddTorus (Fin 2))) (2 : ℝ))
    HypH2 L ∧ effectiveTensor L = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let L : PeriodicVecL2 ℝ 2 →L[ℝ] PeriodicVecL2 ℝ 2 :=
    scalarMulOp (Lp.const ∞ (volume : Measure (UnitAddTorus (Fin 2))) (2 : ℝ))
  have hL : L = (2 : ℝ) • (1 : PeriodicVecL2 ℝ 2 →L[ℝ] PeriodicVecL2 ℝ 2) := scalarMulOp_const 2
  have hH2 : HypH2 L := by
    rw [hL, hypH2_iff_isStrictlyPositive, isStrictlyPositive_iff_exists_coercive]
    refine ⟨?_, 2, by norm_num, fun F ↦ ?_⟩
    · rw [isSelfAdjoint_iff', map_smulₛₗ, starRingEnd_apply, star_trivial, adjoint_one]
    · simp only [smul_apply, one_apply_eq_self, inner_smul_right, RCLike.re_to_real,
        real_inner_self_eq_norm_sq, le_refl]
  have hσ : IsEffectiveOperator (periodicHodgeTriple ℝ 2) L
      (matToUEquiv ℝ 2 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    rw [isEffectiveOperator_def]; intro E₀ J₀ E J hsol
    have hproj := congrArg (periodicHodgeTriple ℝ 2).projU (by
      simpa [hL, isZSolution_def] using hsol : (J₀ : PeriodicVecL2 ℝ 2) +
        (J : PeriodicVecL2 ℝ 2) = (2 : ℝ) • ((E₀ : PeriodicVecL2 ℝ 2) + (E : PeriodicVecL2 ℝ 2)))
    have hU (u : ↥(periodicHodgeTriple ℝ 2).U) : (periodicHodgeTriple ℝ 2).projU u = u := by
      rw [OrthogonalTriple.projU_def]; exact starProjection_eq_self_iff.mpr u.2
    have hJz : (periodicHodgeTriple ℝ 2).projU (J : PeriodicVecL2 ℝ 2) = 0 := by
      rw [projU_eq_const_vecAvg, ((mem_divFreeSubspace_iff (J : PeriodicVecL2 ℝ 2)).mp
        ((periodicHodgeTriple_J ℝ 2) ▸ J.2)).1]
      exact map_zero _
    have hEz : (periodicHodgeTriple ℝ 2).projU (E : PeriodicVecL2 ℝ 2) = 0 := by
      rw [projU_eq_const_vecAvg, ((mem_curlFreeSubspace_iff (E : PeriodicVecL2 ℝ 2)).mp
        ((periodicHodgeTriple_E ℝ 2) ▸ E.2)).1]
      exact map_zero _
    simp only [map_add, map_smul, hU J₀, hU E₀, hJz, hEz, add_zero] at hproj
    apply Subtype.ext; simpa [matToUEquiv_apply, matToUEquiv_one, smul_apply] using hproj
  exact ⟨hH2, (effectiveTensor_unique (hypH0_of_hypH1 _ (hypH1_of_hypH2 _ hH2)) _ hσ).symm⟩

end MultiplicationAndEffectiveTensor

end Papers.arxiv_2512_09860

end
