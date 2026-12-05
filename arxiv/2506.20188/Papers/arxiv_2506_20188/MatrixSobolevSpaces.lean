module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.SobolevSpaces
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Section 2.1 Matrix Sobolev Spaces and Differential Operators

This module formalizes the matrix differential operators (`classicalMatrixDiv`,
`classicalMatrixCurl2D`, `classicalMatrixCurl3D`) and matrix Sobolev spaces (`H(div div, Ω)`,
`H(curl curl, Ω)`, `H(curl div, Ω)`) of Section 2.1 of `arXiv:2506.20188` under standard Lean
axioms, together with `C²` consistency theorems and smooth constructors.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  *  (lines 717–753): matrix divergence and curl operators,
    vector/matrix test target spaces `H̃_vec` and `H̃_mat`, and `H(div div, Ω)`,
    `H(curl curl, Ω)`, and `H(curl div, Ω)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open MeasureTheory TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 3. Matrix Operators and Spaces (`H(div div)`, `H(curl curl)`, `H(curl div)`) -/

section MatrixOperatorsAndSpaces

variable {d : ℕ}

/-- Classical row-wise divergence of a matrix field `F`: `(div F)ᵢ = div (row i of F)`
(`main.tex:718`). -/
noncomputable def classicalMatrixDiv (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ classicalDiv (fun y ↦ WithLp.toLp 2 (F y i)) x
theorem classicalMatrixDiv_def : classicalMatrixDiv (d := d) = fun F x ↦
    WithLp.toLp 2 fun i : Fin d ↦ classicalDiv (fun y ↦ WithLp.toLp 2 (F y i)) x := by rfl
@[simp, grind =] theorem classicalMatrixDiv_apply
    (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    classicalMatrixDiv F x i = ∑ j : Fin d, partialDeriv j (fun y ↦ F y i j) x := by
  dsimp only [classicalMatrixDiv]; exact classicalDiv_apply _ x

/-- Classical 2D row-wise curl of a `2 × 2` matrix field `F` (`main.tex:719`). -/
noncomputable def classicalMatrixCurl2D (F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ classicalCurl2D (fun y ↦ WithLp.toLp 2 (F y i)) x
theorem classicalMatrixCurl2D_def : classicalMatrixCurl2D = fun F x ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ classicalCurl2D (fun y ↦ WithLp.toLp 2 (F y i)) x := by rfl
@[simp, grind =] theorem classicalMatrixCurl2D_apply
    (F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : classicalMatrixCurl2D F x i =
      partialDeriv 0 (fun y ↦ F y i 1) x - partialDeriv 1 (fun y ↦ F y i 0) x := by
  dsimp only [classicalMatrixCurl2D]; exact classicalCurl2D_apply _ x

/-- Classical 3D matrix curl of a `3 × 3` matrix field `F`: the `i`-th **column** equals `curl`
applied to the `i`-th **row** of `F` (`main.tex:720`). -/
noncomputable def classicalMatrixCurl3D (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i ↦ classicalCurl3D (fun y ↦ WithLp.toLp 2 (F y i)) x j
theorem classicalMatrixCurl3D_def : classicalMatrixCurl3D = fun F x ↦
    Matrix.of fun j i ↦ classicalCurl3D (fun y ↦ WithLp.toLp 2 (F y i)) x j := by rfl
@[simp, grind =] theorem classicalMatrixCurl3D_apply
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (j i : Fin 3) : classicalMatrixCurl3D F x j i =
      classicalCurl3D (fun y ↦ WithLp.toLp 2 (F y i)) x j := by rfl

/-- Vector test target space `H̃_vec` (`(H¹₀(Ω))³` for `d = 3`, `H¹₀(Ω)` for `d = 2`,
`main.tex:750`). -/
abbrev HTildeVec (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  match d with | 3 => Fin 3 → H1ZeroSpace Ω | _ => H1ZeroSpace Ω

/-- Matrix test target space `H̃_mat` (`(H¹₀(Ω))^{3×3}` for `d = 3`, `H¹₀(Ω)` for `d = 2`,
`main.tex:751`). -/
abbrev HTildeMat (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  match d with | 3 => Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω) | _ => H1ZeroSpace Ω

theorem HTildeVec_two (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    HTildeVec 2 Ω = H1ZeroSpace Ω := by rfl
theorem HTildeVec_three (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    HTildeVec 3 Ω = (Fin 3 → H1ZeroSpace Ω) := by rfl
theorem HTildeMat_two (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    HTildeMat 2 Ω = H1ZeroSpace Ω := by rfl
theorem HTildeMat_three (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    HTildeMat 3 Ω = Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω) := by rfl

/-- Continuous linear functional on `H¹₀(Ω)` induced by `g ∈ L²(Ω)` via `u ↦ ⟨g, u⟩_{L²}`. -/
noncomputable def l2PairingDual {Ω : Opens (EuclideanSpace ℝ (Fin d))} (g : L2Space Ω) :
    StrongDual ℝ (H1ZeroSpace Ω) :=
  (innerSL ℝ g).comp (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
theorem l2PairingDual_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (g : L2Space Ω) :
    l2PairingDual g =
      (innerSL ℝ g).comp (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) := by rfl
@[simp] theorem l2PairingDual_testToH1Zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : L2Space Ω) (φ : 𝓓(Ω, ℝ)) :
    l2PairingDual g (testToH1Zero Ω φ) = ∫ x, g x * (φ : _ → ℝ) x ∂volume := by
  simp only [l2PairingDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p0.valueL_apply, testToH1Zero_apply, TauCeti.W1p.value_ofTestFunctionₗ]
  rw [l2_inner_testFun]; congr 1; ext x; ring

private noncomputable def matEntryCLM (l k : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M l k, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun c M ↦ Matrix.smul_apply c M l k }
    1 (fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M l k)
private lemma matEntryCLM_apply (l k : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) :
    matEntryCLM l k M = M l k := by rfl

private noncomputable def matEntryH1CLM (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (l k : Fin 3) :
    Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω) →L[ℝ] H1ZeroSpace Ω :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M l k, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun c M ↦ Matrix.smul_apply c M l k }
    1 (fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M l k)
private lemma matEntryH1CLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (l k : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω)) : matEntryH1CLM Ω l k M = M l k := by rfl

private lemma contDiffOn_matEntry {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ∞ω}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ContDiffOn ℝ n F (Ω : Set _)) (i j : Fin d) :
    ContDiffOn ℝ n (fun y ↦ F y i j) (Ω : Set _) :=
  (matEntryCLM i j).contDiff.comp_contDiffOn hF
private lemma memLp_matEntry {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : MemLp G 2 (volume.restrict (Ω : Set _))) (l k : Fin d) :
    MemLp (fun x ↦ G x l k) 2 (volume.restrict (Ω : Set _)) := (matEntryCLM l k).comp_memLp' hG
private lemma locIntOn_matEntry {Ω : Opens (EuclideanSpace ℝ (Fin d))} {n : ℕ∞ω}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ContDiffOn ℝ n F (Ω : Set _)) (i j : Fin d) :
    LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume :=
  (contDiffOn_matEntry hF i j).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet

/-- Componentwise `L²` projections of an `L²(Ω; ℝ³)` vector field. -/
noncomputable def vec3L2Components {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) : Fin 3 → L2Space Ω :=
  fun k ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).comp_memLp' hg).toLp (fun x ↦ g x k)

/-- Entrywise `L²` projections of an `L²(Ω; ℝ^{3×3})` matrix field. -/
noncomputable def mat3L2Components {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hG : MemLp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
    Matrix (Fin 3) (Fin 3) (L2Space Ω) :=
  Matrix.of fun l k ↦ (memLp_matEntry hG l k).toLp (fun x ↦ G x l k)

/-- Vector-valued `L²` dual pairing functional on `(H¹₀(Ω))³`. -/
noncomputable def l2PairingDualVec3 {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (g : Fin 3 → L2Space Ω) : StrongDual ℝ (Fin 3 → H1ZeroSpace Ω) :=
  ∑ k : Fin 3, (l2PairingDual (g k)).comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ H1ZeroSpace Ω) k)

/-- Matrix-valued `L²` dual pairing functional on `(H¹₀(Ω))^{3×3}`. -/
noncomputable def l2PairingDualMat3 {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (G : Matrix (Fin 3) (Fin 3) (L2Space Ω)) :
    StrongDual ℝ (Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω)) :=
  ∑ l : Fin 3, ∑ k : Fin 3, (l2PairingDual (G l k)).comp (matEntryH1CLM Ω l k)

@[simp] theorem l2PairingDualVec3_testToH1Zero {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (g : Fin 3 → L2Space Ω) (Φ : Fin 3 → 𝓓(Ω, ℝ)) :
    l2PairingDualVec3 g (fun k ↦ testToH1Zero Ω (Φ k)) =
      ∑ k : Fin 3, ∫ x, g k x * (Φ k : _ → ℝ) x ∂volume := by
  simp only [l2PairingDualVec3, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, l2PairingDual_testToH1Zero]

@[simp] theorem l2PairingDualMat3_testToH1Zero {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (G : Matrix (Fin 3) (Fin 3) (L2Space Ω)) (Φ : Fin 3 → Fin 3 → 𝓓(Ω, ℝ)) :
    l2PairingDualMat3 G (Matrix.of fun l k ↦ testToH1Zero Ω (Φ l k)) =
      ∑ l : Fin 3, ∑ k : Fin 3, ∫ x, G l k x * (Φ l k : _ → ℝ) x ∂volume := by
  simp only [l2PairingDualMat3, sum_apply, ContinuousLinearMap.comp_apply,
    matEntryH1CLM_apply, Matrix.of_apply, l2PairingDual_testToH1Zero]

private lemma l2PairingDual_eq_integral {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 (volume.restrict (Ω : Set _)))
    (φ : 𝓓(Ω, ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ x ∈ (Ω : Set _), f x = g x) :
    ∫ x, f x * (φ : _ → ℝ) x ∂volume = l2PairingDual (hg.toLp g) (testToH1Zero Ω φ) := by
  rw [l2PairingDual_testToH1Zero]
  refine integral_congr_ae_restrict_eq_zero (by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hg.coeFn_toLp] with x hm hl
    simp [hf x hm, hl])
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)])
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)])

private lemma lp_matrix_entry_locallyIntegrableOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (F : Lp (Matrix (Fin d) (Fin d) ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (i j : Fin d) :
    LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (s := (Ω : Set (EuclideanSpace ℝ (Fin d))))
    ((memLp_matEntry (Lp.memLp F) i j).locallyIntegrable one_le_two)

private lemma ae_sym_toLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hFL2 : MemLp F 2 (volume.restrict (Ω : Set _)))
    (hsym : ∀ᵐ x ∂volume.restrict (Ω : Set _), (F x)ᵀ = F x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _), ((hFL2.toLp F) x)ᵀ = (hFL2.toLp F) x :=
  hFL2.coeFn_toLp.mp (hsym.mono fun _ h1 h2 ↦ by rw [h2, h1])

/-- Distributional predicate for `H(div div, Ω)`: `Fᵀ = F` a.e. and `div(div F) = Λ ∈ (H¹₀(Ω))^*`
(`main.tex:727–733`). -/
def HasWeakDivDivOn (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Λ : StrongDual ℝ (H1ZeroSpace Ω)) : Prop :=
  (∀ i j : Fin d, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set _), (F x)ᵀ = F x) ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, ∑ i : Fin d, ∑ j : Fin d,
      F x i j * partialDeriv j (partialDeriv i (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x ∂volume =
        Λ (testToH1Zero Ω φ)
@[simp, grind =] theorem hasWeakDivDivOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {Λ : StrongDual ℝ (H1ZeroSpace Ω)} :
    HasWeakDivDivOn Ω F Λ ↔
      (∀ i j : Fin d, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), (F x)ᵀ = F x) ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, ∑ i : Fin d, ∑ j : Fin d, F x i j *
          partialDeriv j (partialDeriv i (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x ∂volume =
            Λ (testToH1Zero Ω φ) := by rfl

/-- The Sobolev space `H(div div, Ω)` (`main.tex:727–733`). -/
@[ext] structure HDivDivSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- The `L²` matrix field component. -/
  value : Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  /-- The distributional `div(div F) ∈ (H¹₀(Ω))^*` functional. -/
  divDiv : StrongDual ℝ (H1ZeroSpace Ω)
  /-- Symmetry a.e. and distributional `div(div F) = divDiv`. -/
  hasWeakDivDivOn : HasWeakDivDivOn Ω value divDiv

/-- `C²` consistency for `H(div div, Ω)`. -/
theorem hasWeakDivDivOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hsym : ∀ x ∈ (Ω : Set _), (F x)ᵀ = F x)
    (hgL2 : MemLp (classicalDiv (classicalMatrixDiv F)) 2 (volume.restrict (Ω : Set _))) :
    HasWeakDivDivOn Ω F (l2PairingDual (hgL2.toLp (classicalDiv (classicalMatrixDiv F)))) := by
  have hF_ij := contDiffOn_matEntry hF
  have hF_d1 (i j : Fin d) := contDiffOn_partialDeriv j (hF_ij i j) (by rw [one_add_one_eq_two])
  refine ⟨locIntOn_matEntry hF, (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (Filter.Eventually.of_forall hsym), fun φ ↦ ?_⟩
  have hint_L (i j : Fin d) :=
    integrable_mul_partialDeriv2_test j i ((hF_ij i j).of_le one_le_two).continuousOn φ
  have hint_R (i j : Fin d) := integrable_mul_test (continuousOn_partialDeriv i (hF_d1 i j))
    φ.continuous φ.hasCompactSupport φ.tsupport_subset
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦ hint_L i j]
  simp_rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hint_L _ j,
    integral_mul_partialDeriv2_eq _ _ (hF_ij _ _) φ,
    ← integral_finset_sum_fun Finset.univ fun j _ ↦ hint_R _ j]
  rw [← integral_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦ hint_R i j]
  simp_rw [← Finset.sum_mul]
  refine l2PairingDual_eq_integral hgL2 φ _ fun x hx ↦ ?_
  rw [classicalDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (fun y ↦ (classicalMatrixDiv F y).ofLp i) =
      fun y ↦ ∑ j : Fin d, partialDeriv j (fun z ↦ F z i j) y :=
    funext fun y ↦ classicalMatrixDiv_apply F y i
  rw [hrow, partialDeriv_sum_eq Finset.univ i (fun j _ ↦ hF_d1 i j) hx]

/-- Construct an `H(div div, Ω)` element from a symmetric `C²(Ω)` matrix field. -/
noncomputable def HDivDivSpace.ofContDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hsym : ∀ x ∈ (Ω : Set _), (F x)ᵀ = F x) (hFL2 : MemLp F 2 (volume.restrict (Ω : Set _)))
    (hgL2 : MemLp (classicalDiv (classicalMatrixDiv F)) 2 (volume.restrict (Ω : Set _))) :
    HDivDivSpace Ω where
  value := hFL2.toLp F
  divDiv := l2PairingDual (hgL2.toLp (classicalDiv (classicalMatrixDiv F)))
  hasWeakDivDivOn :=
    have hw := hasWeakDivDivOn_of_contDiffOn hF hsym hgL2
    ⟨lp_matrix_entry_locallyIntegrableOn _, ae_sym_toLp hFL2 hw.2.1, fun φ ↦
      (integral_congr_ae_of_testZero hFL2 (fun M x ↦ ∑ i : Fin d, ∑ j : Fin d,
          M i j * partialDeriv j (partialDeriv i (φ : _ → ℝ)) x) fun _ _ hx ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp only [partialDeriv2_eq_zero_of_notMem j i φ hx, mul_zero]).trans (hw.2.2 φ)⟩

/-- Distributional 2D predicate for `H(curl curl, Ω)` (`main.tex:734–740`). -/
def HasWeakCurlCurl2DOn (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Λ : StrongDual ℝ (H1ZeroSpace Ω)) : Prop :=
  (∀ i j : Fin 2, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set _), (F x)ᵀ = F x) ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x,
      (F x 0 0 * partialDeriv 1 (partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x -
       F x 0 1 * partialDeriv 0 (partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x -
       F x 1 0 * partialDeriv 1 (partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x +
       F x 1 1 * partialDeriv 0 (partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x)
        ∂volume = Λ (testToH1Zero Ω φ)
@[simp, grind =] theorem hasWeakCurlCurl2DOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {Λ : StrongDual ℝ (H1ZeroSpace Ω)} :
    HasWeakCurlCurl2DOn Ω F Λ ↔
      (∀ i j : Fin 2, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), (F x)ᵀ = F x) ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x,
          (F x 0 0 * partialDeriv 1 (partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x -
           F x 0 1 * partialDeriv 0 (partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x -
           F x 1 0 * partialDeriv 1 (partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x +
           F x 1 1 * partialDeriv 0 (partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x)
            ∂volume = Λ (testToH1Zero Ω φ) := by rfl

/-- Distributional 3D predicate for `H(curl curl, Ω)` (`main.tex:734–740`). -/
def HasWeakCurlCurl3DOn (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : StrongDual ℝ (Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω))) : Prop :=
  (∀ i j : Fin 3, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set _), (F x)ᵀ = F x) ∧
    ∀ Φ : Fin 3 → Fin 3 → 𝓓(Ω, ℝ),
      ∫ x, (F x * classicalMatrixCurl3D (fun y ↦ classicalMatrixCurl3D
          (fun z ↦ (Matrix.of fun l k ↦ (Φ l k : EuclideanSpace ℝ (Fin 3) → ℝ) z)ᵀ) y) x).trace
          ∂volume = Λ (Matrix.of fun l k ↦ testToH1Zero Ω (Φ l k))
@[simp, grind =] theorem hasWeakCurlCurl3DOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {Λ : StrongDual ℝ (Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω))} :
    HasWeakCurlCurl3DOn Ω F Λ ↔
      (∀ i j : Fin 3, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), (F x)ᵀ = F x) ∧
        ∀ Φ : Fin 3 → Fin 3 → 𝓓(Ω, ℝ),
          ∫ x, (F x * classicalMatrixCurl3D (fun y ↦ classicalMatrixCurl3D (fun z ↦
            (Matrix.of fun l k ↦ (Φ l k : EuclideanSpace ℝ (Fin 3) → ℝ) z)ᵀ) y) x).trace
              ∂volume = Λ (Matrix.of fun l k ↦ testToH1Zero Ω (Φ l k)) := by rfl

/-- Dual codomain for `curl(curl F) ∈ (H̃_mat)^*` in dimension `d ∈ {2, 3}`. -/
abbrev HCurlCurlDualTarget : (d : ℕ) → Opens (EuclideanSpace ℝ (Fin d)) → Type
  | 3, Ω => StrongDual ℝ (Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω))
  | 2, Ω => StrongDual ℝ (H1ZeroSpace Ω) | _, _ => PUnit

/-- Unified distributional predicate for `H(curl curl, Ω)` (`d ∈ {2, 3}`, `main.tex:734–740`). -/
def HasWeakCurlCurlOn : {d : ℕ} → (Ω : Opens (EuclideanSpace ℝ (Fin d))) →
    (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) → HCurlCurlDualTarget d Ω → Prop
  | 2, Ω, F, Λ => HasWeakCurlCurl2DOn Ω F Λ
  | 3, Ω, F, Λ => HasWeakCurlCurl3DOn Ω F Λ | _, _, _, _ => False
@[simp, grind =] theorem hasWeakCurlCurlOn_two (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (Λ : StrongDual ℝ (H1ZeroSpace Ω)) :
    HasWeakCurlCurlOn Ω F Λ = HasWeakCurlCurl2DOn Ω F Λ := by rfl
@[simp, grind =] theorem hasWeakCurlCurlOn_three (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : StrongDual ℝ (Matrix (Fin 3) (Fin 3) (H1ZeroSpace Ω))) :
    HasWeakCurlCurlOn Ω F Λ = HasWeakCurlCurl3DOn Ω F Λ := by rfl

/-- The Sobolev space `H(curl curl, Ω)` (`main.tex:734–740`). -/
@[ext] structure HCurlCurlSpace (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- The `L²` matrix field component. -/
  value : Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  /-- The distributional `curl(curl F) ∈ (H̃_mat)^*` functional. -/
  curlCurl : HCurlCurlDualTarget d Ω
  /-- Symmetry a.e. and distributional `curl(curl F) = curlCurl`. -/
  hasWeakCurlCurlOn : HasWeakCurlCurlOn Ω value curlCurl

/-- `C²` consistency for 2D `H(curl curl, Ω)`. -/
theorem hasWeakCurlCurl2DOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hsym : ∀ x ∈ (Ω : Set _), (F x)ᵀ = F x)
    (hgL2 : MemLp (classicalCurl2D (classicalMatrixCurl2D F)) 2 (volume.restrict (Ω : Set _))) :
    HasWeakCurlCurl2DOn Ω F
      (l2PairingDual (hgL2.toLp (classicalCurl2D (classicalMatrixCurl2D F)))) := by
  have hF_ij := contDiffOn_matEntry hF
  have hD (i j k : Fin 2) := contDiffOn_partialDeriv k (hF_ij i j) (by rw [one_add_one_eq_two])
  refine ⟨locIntOn_matEntry hF, (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (Filter.Eventually.of_forall hsym), fun φ ↦ ?_⟩
  have hint_L (i j k l : Fin 2) :=
    integrable_mul_partialDeriv2_test k l ((hF_ij i j).of_le one_le_two).continuousOn φ
  have hint_R (i j k l : Fin 2) := integrable_mul_test (continuousOn_partialDeriv k (hD i j l))
    φ.continuous φ.hasCompactSupport φ.tsupport_subset
  rw [integral_sub_sub_add (hint_L 0 0 1 1) (hint_L 0 1 0 1) (hint_L 1 0 1 0) (hint_L 1 1 0 0),
    integral_mul_partialDeriv2_eq 1 1 (hF_ij 0 0) φ,
    integral_mul_partialDeriv2_eq 1 0 (hF_ij 0 1) φ,
    integral_mul_partialDeriv2_eq 0 1 (hF_ij 1 0) φ,
    integral_mul_partialDeriv2_eq 0 0 (hF_ij 1 1) φ,
    ← integral_sub_sub_add (hint_R 0 0 1 1) (hint_R 0 1 1 0) (hint_R 1 0 0 1) (hint_R 1 1 0 0)]
  simp_rw [← sub_mul, ← add_mul]; refine l2PairingDual_eq_integral hgL2 φ _ fun x hx ↦ ?_
  have hr1 : (fun y ↦ (classicalMatrixCurl2D F y).ofLp 1) =
      fun y ↦ partialDeriv 0 (fun z ↦ F z 1 1) y - partialDeriv 1 (fun z ↦ F z 1 0) y :=
    funext fun y ↦ classicalMatrixCurl2D_apply F y 1
  have hr0 : (fun y ↦ (classicalMatrixCurl2D F y).ofLp 0) =
      fun y ↦ partialDeriv 0 (fun z ↦ F z 0 1) y - partialDeriv 1 (fun z ↦ F z 0 0) y :=
    funext fun y ↦ classicalMatrixCurl2D_apply F y 0
  rw [classicalCurl2D_apply, hr1, hr0, partialDeriv_sub_eq 1 (hD 0 1 0) (hD 0 0 1) hx,
    partialDeriv_sub_eq 0 (hD 1 1 0) (hD 1 0 1) hx]; ring

private lemma contDiffOn_matrix3_of_entries {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {m : ℕ∞ω}
    {M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ j i : Fin 3, ContDiffOn ℝ m (fun y ↦ M y j i) (Ω : Set _)) :
    ContDiffOn ℝ m M (Ω : Set _) := by
  have heq : M = fun y ↦ ∑ j : Fin 3, ∑ i : Fin 3, M y j i • Matrix.single j i (1 : ℝ) := by
    ext y a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  rw [heq]; exact ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun i _ ↦ (hM j i).smul contDiffOn_const

private lemma contDiffOn_classicalMatrixCurl3D {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {m n : ℕ∞ω}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ContDiffOn ℝ n F (Ω : Set _)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (classicalMatrixCurl3D F) (Ω : Set _) := by
  have hrow (i : Fin 3) : ContDiffOn ℝ n (fun y ↦ WithLp.toLp 2 (F y i)) (Ω : Set _) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k ↦ contDiffOn_matEntry hF i k)
  exact contDiffOn_matrix3_of_entries fun j i ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    |>.comp_contDiffOn (contDiffOn_classicalCurl3D (hrow i) hmn)

private lemma contDiff_classicalMatrixCurl3D
    {H : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (classicalMatrixCurl3D H) :=
  contDiffOn_univ.mp (contDiffOn_classicalMatrixCurl3D (Ω := ⊤) (m := ∞)
    (contDiffOn_univ.mpr hH) le_rfl)

private lemma tsupport_classicalMatrixCurl3D_subset
    (H : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    tsupport (classicalMatrixCurl3D H) ⊆ tsupport H := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport H); by_contra hnot; apply hx; ext j i
  have hrow : tsupport (fun y ↦ WithLp.toLp 2 (H y i)) ⊆ tsupport H :=
    closure_mono fun _ hy h ↦ hy (by ext j; simp [h])
  simp [classicalMatrixCurl3D_apply, image_eq_zero_of_notMem_tsupport
    fun h ↦ hnot (hrow (tsupport_classicalCurl3D_subset _ h))]

private lemma hasCompactSupport_classicalMatrixCurl3D
    {H : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} (hH : HasCompactSupport H) :
    HasCompactSupport (classicalMatrixCurl3D H) :=
  HasCompactSupport.of_support_subset_isCompact hH.isCompact
    ((subset_tsupport _).trans (tsupport_classicalMatrixCurl3D_subset H))

private lemma test_mat3_props {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (Φ : Fin 3 → Fin 3 → 𝓓(Ω, ℝ)) :
    let B : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun z ↦ (Matrix.of fun l k ↦ (Φ l k : EuclideanSpace ℝ (Fin 3) → ℝ) z)ᵀ
    ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ (Ω : Set _) := by
  intro B
  refine ⟨contDiffOn_univ.mp (contDiffOn_matrix3_of_entries (Ω := ⊤) fun k l ↦
      (Φ l k).contDiff.contDiffOn), HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun l ↦ isCompact_iUnion fun k ↦ (Φ l k).hasCompactSupport.isCompact)
      fun x hx ↦ ?_, (closure_minimal (fun x hx ↦ ?_) (isClosed_iUnion_of_finite fun _ ↦
      isClosed_iUnion_of_finite fun _ ↦ isClosed_tsupport _)).trans
      (Set.iUnion₂_subset fun l k ↦ (Φ l k).tsupport_subset)⟩ <;>
    · by_contra hnot; apply hx; ext k l
      exact image_eq_zero_of_notMem_tsupport (f := (Φ l k : _ → ℝ))
        fun h ↦ hnot (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨k, h⟩⟩)

private lemma integral_trace_mul_classicalMatrixCurl3D_ibp
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {G H : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hG : ContDiffOn ℝ 1 G (Ω : Set _)) (hH_cd : ContDiff ℝ ∞ H)
    (hH_cs : HasCompactSupport H) (hH_sub : tsupport H ⊆ (Ω : Set _)) :
    ∫ x, (G x * classicalMatrixCurl3D H x).trace ∂volume =
      ∫ x, (classicalMatrixCurl3D G x * H x).trace ∂volume := by
  have hG_row (i : Fin 3) : ContDiffOn ℝ 1 (fun y ↦ WithLp.toLp 2 (G y i)) (Ω : Set _) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun j ↦ contDiffOn_matEntry hG i j)
  have hH_row_cd (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ WithLp.toLp 2 (H y i)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ (matEntryCLM i j).contDiff.comp hH_cd)
  have hH_row_cs (i : Fin 3) : HasCompactSupport (fun y ↦ WithLp.toLp 2 (H y i)) :=
    hH_cs.comp_left (g := fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ WithLp.toLp 2 (M i)) (by ext j; simp)
  have hH_row_sub' (i : Fin 3) :
      Function.support (fun y ↦ WithLp.toLp 2 (H y i)) ⊆ Function.support H :=
    fun _ hy h0 ↦ hy (by ext j; simp [h0])
  have hH_row_sub (i : Fin 3) := (closure_mono (hH_row_sub' i)).trans hH_sub
  have hG_il (i l : Fin 3) : ContinuousOn (fun y ↦ G y i l) (Ω : Set _) :=
    (contDiffOn_matEntry hG i l).continuousOn
  have hH_cs_il (i l : Fin 3) : HasCompactSupport (fun y ↦ H y i l) :=
    hH_cs.comp_left (g := fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i l) (by simp)
  have hH_sub_il (i l : Fin 3) : Function.support (fun y ↦ H y i l) ⊆ Function.support H :=
    fun _ hy h0 ↦ hy (by simp [h0])
  have hint_L (i : Fin 3) : Integrable (fun x ↦ ⟪WithLp.toLp 2 (G x i),
      classicalCurl3D (fun y ↦ WithLp.toLp 2 (H y i)) x⟫_ℝ) volume := by
    simpa [PiLp.inner_apply, mul_comm] using integrable_finset_sum_fun Finset.univ fun l _ ↦
      integrable_mul_test (hG_il i l) ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
          (contDiff_classicalCurl3D (hH_row_cd i)).continuous)
        ((hasCompactSupport_classicalCurl3D (hH_row_cs i)).comp_left (g := fun v ↦ v l) (by simp))
        ((tsupport_comp_proj_subset l _).trans ((tsupport_classicalCurl3D_subset _).trans
          (hH_row_sub i)))
  have hint_R (i : Fin 3) : Integrable (fun x ↦ ⟪classicalCurl3D (fun y ↦
      WithLp.toLp 2 (G y i)) x, WithLp.toLp 2 (H x i)⟫_ℝ) volume := by
    simpa [PiLp.inner_apply, matEntryCLM_apply, mul_comm] using integrable_finset_sum_fun
      Finset.univ fun l _ ↦ integrable_mul_test ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous
        |>.comp_continuousOn (continuousOn_classicalCurl3D (hG_row i)))
      ((matEntryCLM i l).continuous.comp hH_cd.continuous)
      (hH_cs_il i l) ((closure_mono (hH_sub_il i l)).trans hH_sub)
  have hL_eq : (fun x ↦ (G x * classicalMatrixCurl3D H x).trace) = fun x ↦ ∑ i : Fin 3,
      ⟪WithLp.toLp 2 (G x i), classicalCurl3D (fun y ↦ WithLp.toLp 2 (H y i)) x⟫_ℝ := by
    ext x; simp [Matrix.trace, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  have hR_eq : (fun x ↦ (classicalMatrixCurl3D G x * H x).trace) = fun x ↦ ∑ i : Fin 3,
      ⟪classicalCurl3D (fun y ↦ WithLp.toLp 2 (G y i)) x, WithLp.toLp 2 (H x i)⟫_ℝ := by
    ext x; simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, PiLp.inner_apply,
      real_inner_eq_re_inner, RCLike.re_to_real, classicalMatrixCurl3D_apply, mul_comm]
    exact Finset.sum_comm
  rw [hL_eq, hR_eq, integral_finset_sum_fun Finset.univ fun i _ ↦ hint_L i,
    integral_finset_sum_fun Finset.univ fun i _ ↦ hint_R i]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_curl3D_ibp (hG_row i) (hH_row_cd i) (hH_row_cs i) (hH_row_sub i)

/-- `C²` consistency for 3D `H(curl curl, Ω)`. -/
theorem hasWeakCurlCurl3DOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hsym : ∀ x ∈ (Ω : Set _), (F x)ᵀ = F x)
    (hgL2 : MemLp (classicalMatrixCurl3D (classicalMatrixCurl3D F)) 2
      (volume.restrict (Ω : Set _))) :
    HasWeakCurlCurl3DOn Ω F (l2PairingDualMat3 (mat3L2Components hgL2)) := by
  refine ⟨locIntOn_matEntry hF, (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (Filter.Eventually.of_forall hsym), fun Φ ↦ ?_⟩
  let B : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun z ↦ (Matrix.of fun l k ↦ (Φ l k : EuclideanSpace ℝ (Fin 3) → ℝ) z)ᵀ
  obtain ⟨hB_cd, hB_cs, hB_sub⟩ := test_mat3_props Φ
  have hcurlF := contDiffOn_classicalMatrixCurl3D hF (by rw [one_add_one_eq_two])
  have hG_cd := contDiffOn_classicalMatrixCurl3D (m := 0) hcurlF (by norm_num)
  rw [integral_trace_mul_classicalMatrixCurl3D_ibp (hF.of_le one_le_two)
      (contDiff_classicalMatrixCurl3D hB_cd) (hasCompactSupport_classicalMatrixCurl3D hB_cs)
      ((tsupport_classicalMatrixCurl3D_subset B).trans hB_sub),
    integral_trace_mul_classicalMatrixCurl3D_ibp hcurlF hB_cd hB_cs hB_sub]
  have hint (l k : Fin 3) : Integrable (fun x ↦
      classicalMatrixCurl3D (classicalMatrixCurl3D F) x l k * (Φ l k : _ → ℝ) x) volume :=
    integrable_mul_test (contDiffOn_matEntry hG_cd l k).continuousOn
      (Φ l k).continuous (Φ l k).hasCompactSupport (Φ l k).tsupport_subset
  have htr : (fun x ↦ (classicalMatrixCurl3D (classicalMatrixCurl3D F) x * B x).trace) =
      fun x ↦ ∑ l : Fin 3, ∑ k : Fin 3,
        classicalMatrixCurl3D (classicalMatrixCurl3D F) x l k * (Φ l k : _ → ℝ) x := by
    ext x; simp [B, Matrix.trace, Matrix.mul_apply]
  rw [htr, integral_finset_sum_fun Finset.univ fun l _ ↦
    integrable_finset_sum_fun Finset.univ fun k _ ↦ hint l k]
  simp_rw [integral_finset_sum_fun Finset.univ fun k _ ↦ hint _ k, l2PairingDualMat3_testToH1Zero]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [mat3L2Components, Matrix.of_apply]; rw [← l2PairingDual_testToH1Zero]
  exact l2PairingDual_eq_integral (memLp_matEntry hgL2 l k) (Φ l k) _ fun _ _ ↦ rfl

/-- Construct a 2D `H(curl curl, Ω)` element from a symmetric `C²(Ω)` matrix field. -/
noncomputable def HCurlCurlSpace.ofContDiffOn2D {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hsym : ∀ x ∈ (Ω : Set _), (F x)ᵀ = F x) (hFL2 : MemLp F 2 (volume.restrict (Ω : Set _)))
    (hgL2 : MemLp (classicalCurl2D (classicalMatrixCurl2D F)) 2 (volume.restrict (Ω : Set _))) :
    HCurlCurlSpace 2 Ω where
  value := hFL2.toLp F
  curlCurl := l2PairingDual (hgL2.toLp (classicalCurl2D (classicalMatrixCurl2D F)))
  hasWeakCurlCurlOn :=
    have hw := hasWeakCurlCurl2DOn_of_contDiffOn hF hsym hgL2
    ⟨lp_matrix_entry_locallyIntegrableOn _, ae_sym_toLp hFL2 hw.2.1, fun φ ↦
      (integral_congr_ae_of_testZero hFL2 (fun M x ↦
          M 0 0 * partialDeriv 1 (partialDeriv 1 (φ : _ → ℝ)) x -
          M 0 1 * partialDeriv 0 (partialDeriv 1 (φ : _ → ℝ)) x -
          M 1 0 * partialDeriv 1 (partialDeriv 0 (φ : _ → ℝ)) x +
          M 1 1 * partialDeriv 0 (partialDeriv 0 (φ : _ → ℝ)) x) fun _ _ hx ↦ by
        simp only [partialDeriv2_eq_zero_of_notMem _ _ φ hx, mul_zero, sub_zero, add_zero]).trans
        (hw.2.2 φ)⟩

/-- Construct a 3D `H(curl curl, Ω)` element from a symmetric `C²(Ω)` matrix field. -/
noncomputable def HCurlCurlSpace.ofContDiffOn3D {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hsym : ∀ x ∈ (Ω : Set _), (F x)ᵀ = F x) (hFL2 : MemLp F 2 (volume.restrict (Ω : Set _)))
    (hgL2 : MemLp (classicalMatrixCurl3D (classicalMatrixCurl3D F)) 2
      (volume.restrict (Ω : Set _))) : HCurlCurlSpace 3 Ω where
  value := hFL2.toLp F
  curlCurl := l2PairingDualMat3 (mat3L2Components hgL2)
  hasWeakCurlCurlOn :=
    have hw := hasWeakCurlCurl3DOn_of_contDiffOn hF hsym hgL2
    ⟨lp_matrix_entry_locallyIntegrableOn _, ae_sym_toLp hFL2 hw.2.1, fun Φ ↦
      (integral_congr_ae_of_testZero hFL2 (fun M x ↦ (M * classicalMatrixCurl3D
          (fun y ↦ classicalMatrixCurl3D (fun z ↦ (Matrix.of fun l k ↦
            (Φ l k : _ → ℝ) z)ᵀ) y) x).trace) fun _ x hx ↦ by
        have hsub : tsupport (classicalMatrixCurl3D (fun y ↦ classicalMatrixCurl3D (fun z ↦
            (Matrix.of fun l k ↦ (Φ l k : _ → ℝ) z)ᵀ) y)) ⊆ (Ω : Set _) :=
          (tsupport_classicalMatrixCurl3D_subset _).trans ((tsupport_classicalMatrixCurl3D_subset
            _).trans (test_mat3_props Φ).2.2)
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h)]
        simp).trans (hw.2.2 Φ)⟩

/-- Distributional 2D predicate for `H(curl div, Ω)` (`main.tex:741–745`). -/
def HasWeakCurlDiv2DOn (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Λ : StrongDual ℝ (H1ZeroSpace Ω)) : Prop :=
  (∀ i j : Fin 2, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, (∑ j : Fin 2,
      (F x 1 j * partialDeriv j (partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x -
       F x 0 j * partialDeriv j (partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x)) ∂volume =
      Λ (testToH1Zero Ω φ)
@[simp, grind =] theorem hasWeakCurlDiv2DOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} {Λ : StrongDual ℝ (H1ZeroSpace Ω)} :
    HasWeakCurlDiv2DOn Ω F Λ ↔
      (∀ i j : Fin 2, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, (∑ j : Fin 2,
          (F x 1 j * partialDeriv j (partialDeriv 0 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x -
           F x 0 j * partialDeriv j (partialDeriv 1 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) x))
            ∂volume = Λ (testToH1Zero Ω φ) := by rfl

/-- Distributional 3D predicate for `H(curl div, Ω)` (`main.tex:741–745`). -/
def HasWeakCurlDiv3DOn (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : StrongDual ℝ (Fin 3 → H1ZeroSpace Ω)) : Prop :=
  (∀ i j : Fin 3, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
    ∀ Φ : Fin 3 → 𝓓(Ω, ℝ),
      -∫ x, (∑ i : Fin 3, ∑ j : Fin 3, F x i j * partialDeriv j (fun y ↦ classicalCurl3D
          (fun z ↦ WithLp.toLp 2 fun k ↦ (Φ k : EuclideanSpace ℝ (Fin 3) → ℝ) z) y i) x)
          ∂volume = Λ (fun k ↦ testToH1Zero Ω (Φ k))
@[simp, grind =] theorem hasWeakCurlDiv3DOn_iff {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {Λ : StrongDual ℝ (Fin 3 → H1ZeroSpace Ω)} :
    HasWeakCurlDiv3DOn Ω F Λ ↔
      (∀ i j : Fin 3, LocallyIntegrableOn (fun x ↦ F x i j) (Ω : Set _) volume) ∧
        ∀ Φ : Fin 3 → 𝓓(Ω, ℝ), -∫ x, (∑ i : Fin 3, ∑ j : Fin 3, F x i j * partialDeriv j
          (fun y ↦ classicalCurl3D (fun z ↦ WithLp.toLp 2 fun k ↦
            (Φ k : EuclideanSpace ℝ (Fin 3) → ℝ) z) y i) x) ∂volume =
          Λ (fun k ↦ testToH1Zero Ω (Φ k)) := by rfl

/-- Dual codomain for `curl(div F) ∈ (H̃_vec)^*` in dimension `d ∈ {2, 3}`. -/
abbrev HCurlDivDualTarget : (d : ℕ) → Opens (EuclideanSpace ℝ (Fin d)) → Type
  | 3, Ω => StrongDual ℝ (Fin 3 → H1ZeroSpace Ω) | 2, Ω => StrongDual ℝ (H1ZeroSpace Ω)
  | _, _ => PUnit

/-- Unified distributional predicate for `H(curl div, Ω)` (`d ∈ {2, 3}`, `main.tex:741–745`). -/
def HasWeakCurlDivOn : {d : ℕ} → (Ω : Opens (EuclideanSpace ℝ (Fin d))) →
    (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) → HCurlDivDualTarget d Ω → Prop
  | 2, Ω, F, Λ => HasWeakCurlDiv2DOn Ω F Λ
  | 3, Ω, F, Λ => HasWeakCurlDiv3DOn Ω F Λ | _, _, _, _ => False
@[simp, grind =] theorem hasWeakCurlDivOn_two (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (Λ : StrongDual ℝ (H1ZeroSpace Ω)) :
    HasWeakCurlDivOn Ω F Λ = HasWeakCurlDiv2DOn Ω F Λ := by rfl
@[simp, grind =] theorem hasWeakCurlDivOn_three (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (Λ : StrongDual ℝ (Fin 3 → H1ZeroSpace Ω)) :
    HasWeakCurlDivOn Ω F Λ = HasWeakCurlDiv3DOn Ω F Λ := by rfl

/-- The Sobolev space `H(curl div, Ω)` (`main.tex:741–745`). -/
@[ext] structure HCurlDivSpace (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- The `L²` matrix field component. -/
  value : Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  /-- The distributional `curl(div F) ∈ (H̃_vec)^*` functional. -/
  curlDiv : HCurlDivDualTarget d Ω
  /-- Distributional `curl(div F) = curlDiv`. -/
  hasWeakCurlDivOn : HasWeakCurlDivOn Ω value curlDiv

/-- `C²` consistency for 2D `H(curl div, Ω)`. -/
theorem hasWeakCurlDiv2DOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hgL2 : MemLp (classicalCurl2D (classicalMatrixDiv F)) 2 (volume.restrict (Ω : Set _))) :
    HasWeakCurlDiv2DOn Ω F
      (l2PairingDual (hgL2.toLp (classicalCurl2D (classicalMatrixDiv F)))) := by
  have hF_ij := contDiffOn_matEntry hF
  have hD (i j : Fin 2) := contDiffOn_partialDeriv j (hF_ij i j) (by rw [one_add_one_eq_two])
  refine ⟨locIntOn_matEntry hF, fun φ ↦ ?_⟩
  have hint_L (i k j : Fin 2) :=
    integrable_mul_partialDeriv2_test j k ((hF_ij i j).of_le one_le_two).continuousOn φ
  have hint_R (i k j : Fin 2) := integrable_mul_test (continuousOn_partialDeriv k (hD i j))
    φ.continuous φ.hasCompactSupport φ.tsupport_subset
  have hsub_L (j : Fin 2) : Integrable (fun x ↦
      F x 1 j * partialDeriv j (partialDeriv 0 (φ : _ → ℝ)) x -
      F x 0 j * partialDeriv j (partialDeriv 1 (φ : _ → ℝ)) x) volume :=
    (hint_L 1 0 j).sub (hint_L 0 1 j)
  have hsub_R (j : Fin 2) : Integrable (fun x ↦
      partialDeriv 0 (partialDeriv j (fun y ↦ F y 1 j)) x * (φ : _ → ℝ) x -
      partialDeriv 1 (partialDeriv j (fun y ↦ F y 0 j)) x * (φ : _ → ℝ) x) volume :=
    (hint_R 1 0 j).sub (hint_R 0 1 j)
  rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hsub_L j]
  simp_rw [integral_sub (hint_L 1 0 _) (hint_L 0 1 _),
    integral_mul_partialDeriv2_eq _ _ (hF_ij _ _) φ, ← integral_sub (hint_R 1 0 _) (hint_R 0 1 _)]
  rw [← integral_finset_sum_fun Finset.univ fun j _ ↦ hsub_R j]
  simp_rw [← sub_mul, ← Finset.sum_mul]
  refine l2PairingDual_eq_integral hgL2 φ _ fun x hx ↦ ?_
  have hr1 : (fun y ↦ (classicalMatrixDiv F y).ofLp 1) =
      fun y ↦ ∑ j : Fin 2, partialDeriv j (fun z ↦ F z 1 j) y :=
    funext fun y ↦ classicalMatrixDiv_apply F y 1
  have hr0 : (fun y ↦ (classicalMatrixDiv F y).ofLp 0) =
      fun y ↦ ∑ j : Fin 2, partialDeriv j (fun z ↦ F z 0 j) y :=
    funext fun y ↦ classicalMatrixDiv_apply F y 0
  rw [classicalCurl2D_apply, hr1, hr0, Finset.sum_sub_distrib,
    ← partialDeriv_sum_eq Finset.univ 0 (fun j _ ↦ hD 1 j) hx,
    ← partialDeriv_sum_eq Finset.univ 1 (fun j _ ↦ hD 0 j) hx]

private lemma test_vec3_props {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (Φ : Fin 3 → 𝓓(Ω, ℝ)) :
    let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun z ↦ WithLp.toLp 2 fun k ↦ (Φ k : EuclideanSpace ℝ (Fin 3) → ℝ) z
    ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ (Ω : Set _) := by
  intro Ψ
  refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun k ↦ (Φ k).contDiff), HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun k ↦ (Φ k).hasCompactSupport.isCompact) fun x hx ↦ ?_,
    (closure_minimal (fun x hx ↦ ?_)
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_tsupport _)).trans
      (Set.iUnion_subset fun k ↦ (Φ k).tsupport_subset)⟩ <;>
    · by_contra hnot; apply hx; ext k
      exact image_eq_zero_of_notMem_tsupport (f := (Φ k : _ → ℝ))
        fun h ↦ hnot (Set.mem_iUnion.mpr ⟨k, h⟩)

private lemma integral_curlDiv3D_ibp {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ContDiffOn ℝ 2 F (Ω : Set _)) (Φ : Fin 3 → 𝓓(Ω, ℝ)) :
    -∫ x, (∑ i : Fin 3, ∑ j : Fin 3, F x i j * partialDeriv j (fun y ↦ classicalCurl3D
        (fun z ↦ WithLp.toLp 2 fun k ↦ (Φ k : EuclideanSpace ℝ (Fin 3) → ℝ) z) y i) x) ∂volume =
      ∑ k : Fin 3, ∫ x, classicalCurl3D (classicalMatrixDiv F) x k * (Φ k : _ → ℝ) x ∂volume := by
  have hF_ij := contDiffOn_matEntry hF
  let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ WithLp.toLp 2 fun k ↦ (Φ k : EuclideanSpace ℝ (Fin 3) → ℝ) z
  change -∫ x, ∑ i : Fin 3, ∑ j : Fin 3,
    F x i j * partialDeriv j (fun y ↦ classicalCurl3D Ψ y i) x ∂volume = _
  obtain ⟨hΨ_cd, hΨ_cs, hΨ_sub⟩ := test_vec3_props Φ
  have hC_i (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ classicalCurl3D Ψ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp (contDiff_classicalCurl3D hΨ_cd)
  have hC_ics (i : Fin 3) := (hasCompactSupport_classicalCurl3D hΨ_cs).comp_left
    (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (by simp)
  have hC_isub (i : Fin 3) :=
    (tsupport_comp_proj_subset i _).trans ((tsupport_classicalCurl3D_subset Ψ).trans hΨ_sub)
  have hint_L (i j : Fin 3) := integrable_mul_partialDeriv_test j
    ((hF_ij i j).of_le one_le_two).continuousOn (hC_i i) (hC_ics i) (hC_isub i)
  have hint_R (i j : Fin 3) := integrable_mul_test
    (continuousOn_partialDeriv j ((hF_ij i j).of_le one_le_two))
    (hC_i i).continuous (hC_ics i) (hC_isub i)
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦ hint_L i j]
  simp_rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hint_L _ j,
    fun i j ↦ integral_mul_partialDeriv_eq_neg j ((hF_ij i j).of_le one_le_two)
      (hC_i i) (hC_ics i) (hC_isub i),
    Finset.sum_neg_distrib, neg_neg, ← integral_finset_sum_fun Finset.univ fun j _ ↦ hint_R _ j]
  rw [← integral_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦ hint_R i j]
  have hdiv_cd : ContDiffOn ℝ 1 (classicalMatrixDiv F) (Ω : Set _) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ by
      simp_rw [classicalDiv_apply]
      exact ContDiffOn.sum fun j _ ↦
        contDiffOn_partialDeriv j (hF_ij i j) (by rw [one_add_one_eq_two]))
  have hM_eq : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      partialDeriv j (fun y ↦ F y i j) x * classicalCurl3D Ψ x i) =
      fun x ↦ ⟪classicalMatrixDiv F x, classicalCurl3D Ψ x⟫_ℝ := by
    ext x; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [classicalMatrixDiv_apply, Finset.mul_sum, mul_comm]
  rw [hM_eq, integral_curl3D_ibp hdiv_cd hΨ_cd hΨ_cs hΨ_sub]
  have hint_V (k : Fin 3) : Integrable
      (fun x ↦ classicalCurl3D (classicalMatrixDiv F) x k * (Φ k : _ → ℝ) x) volume :=
    integrable_mul_test ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
      (continuousOn_classicalCurl3D hdiv_cd)) (Φ k).continuous (Φ k).hasCompactSupport
      (Φ k).tsupport_subset
  have hV_eq : (fun x ↦ ⟪classicalCurl3D (classicalMatrixDiv F) x, Ψ x⟫_ℝ) =
      fun x ↦ ∑ k : Fin 3, classicalCurl3D (classicalMatrixDiv F) x k * (Φ k : _ → ℝ) x := by
    ext x; simp [Ψ, PiLp.inner_apply, mul_comm]
  rw [hV_eq, integral_finset_sum_fun Finset.univ fun k _ ↦ hint_V k]

/-- `C²` consistency for 3D `H(curl div, Ω)`. -/
theorem hasWeakCurlDiv3DOn_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hgL2 : MemLp (classicalCurl3D (classicalMatrixDiv F)) 2 (volume.restrict (Ω : Set _))) :
    HasWeakCurlDiv3DOn Ω F (l2PairingDualVec3 (vec3L2Components hgL2)) := by
  refine ⟨locIntOn_matEntry hF, fun Φ ↦ ?_⟩
  rw [integral_curlDiv3D_ibp hF Φ, l2PairingDualVec3_testToH1Zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [vec3L2Components]; rw [← l2PairingDual_testToH1Zero]
  exact l2PairingDual_eq_integral ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).comp_memLp' hgL2)
    (Φ k) _ fun _ _ ↦ rfl

/-- Construct a 2D `H(curl div, Ω)` element from a `C²(Ω)` matrix field. -/
noncomputable def HCurlDivSpace.ofContDiffOn2D {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hFL2 : MemLp F 2 (volume.restrict (Ω : Set _)))
    (hgL2 : MemLp (classicalCurl2D (classicalMatrixDiv F)) 2 (volume.restrict (Ω : Set _))) :
    HCurlDivSpace 2 Ω where
  value := hFL2.toLp F
  curlDiv := l2PairingDual (hgL2.toLp (classicalCurl2D (classicalMatrixDiv F)))
  hasWeakCurlDivOn :=
    have hw := hasWeakCurlDiv2DOn_of_contDiffOn hF hgL2
    ⟨lp_matrix_entry_locallyIntegrableOn _, fun φ ↦
      (integral_congr_ae_of_testZero hFL2 (fun M x ↦ ∑ j : Fin 2,
          (M 1 j * partialDeriv j (partialDeriv 0 (φ : _ → ℝ)) x -
           M 0 j * partialDeriv j (partialDeriv 1 (φ : _ → ℝ)) x)) fun _ _ hx ↦
        Finset.sum_eq_zero fun j _ ↦ by
          simp only [partialDeriv2_eq_zero_of_notMem j _ φ hx, mul_zero,
            sub_self]).trans (hw.2 φ)⟩

/-- Construct a 3D `H(curl div, Ω)` element from a `C²(Ω)` matrix field. -/
noncomputable def HCurlDivSpace.ofContDiffOn3D {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContDiffOn ℝ 2 F (Ω : Set _))
    (hFL2 : MemLp F 2 (volume.restrict (Ω : Set _)))
    (hgL2 : MemLp (classicalCurl3D (classicalMatrixDiv F)) 2 (volume.restrict (Ω : Set _))) :
    HCurlDivSpace 3 Ω where
  value := hFL2.toLp F
  curlDiv := l2PairingDualVec3 (vec3L2Components hgL2)
  hasWeakCurlDivOn :=
    have hw := hasWeakCurlDiv3DOn_of_contDiffOn hF hgL2
    ⟨lp_matrix_entry_locallyIntegrableOn _, fun Φ ↦ by
      rw [integral_congr_ae_of_testZero hFL2 (fun M x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          M i j * partialDeriv j (fun y ↦ classicalCurl3D (fun z ↦
            WithLp.toLp 2 fun k ↦ (Φ k : _ → ℝ) z) y i) x) fun _ _ hx ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hsub := (tsupport_comp_proj_subset i _).trans
            ((tsupport_classicalCurl3D_subset _).trans (test_vec3_props Φ).2.2)
          simp only [partialDeriv_eq_zero_of_notMem j hsub hx, mul_zero]]; exact hw.2 Φ⟩

end MatrixOperatorsAndSpaces

end Papers.arxiv_2506_20188
