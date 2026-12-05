module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20440.HamiltonianConstraint
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Bianchi GUP Cosmology in Misner Variables

Formalization of Subsection 3.1 (`main.tex`, lines 381–440, eqs. `(3.8)`–`(3.16)`) of Matteo
Bruno and Sebastiano Segreto, *"Generalized Uncertainty Principle theory with a single
constraint"* (`arXiv:2511.20440`), under standard Lean axioms: `bianchiClosureL`,
`bianchiHamiltonian`, Erratum 1 (`bianchiPrintedTwoForm_not_isClosed_of_deriv_ne_zero`,
`bianchiLiouvilleOneForm`, `bianchiRepairedTwoForm_isSymplectic`,
`bianchiAdaptedTwoForm_isBlockCommutative`, `bianchiRepairedTwoForm_poissonBrackets`),
`bianchiSolvedP0`, `bianchiHamiltonianVec`, `bianchiReducedForm`, `bianchiProjectedVec`,
`bianchiReducedHamiltonian`, `bianchiReducedForm_isHamiltonianVectorField`, Erratum 2
(`bianchiEq316_printed_counterexample`), and `bianchiGaussian_witness`.
-/

public section

open Set
open scoped ContDiff Manifold

namespace Papers.arxiv_2511_20440

private abbrev R2 := Fin 2 → ℝ
private abbrev R3 := Fin 3 → ℝ
private def projFin2 (k : Fin 2) : R2 →L[ℝ] ℝ := .proj (R := ℝ) (φ := fun _ ↦ ℝ) k
private def projFin3 (k : Fin 3) : R3 →L[ℝ] ℝ := .proj (R := ℝ) (φ := fun _ ↦ ℝ) k
private def q3L (k : Fin 3) : (R3 × R3) →L[ℝ] ℝ := (projFin3 k).comp (.fst ℝ R3 R3)
private def p3L (k : Fin 3) : (R3 × R3) →L[ℝ] ℝ := (projFin3 k).comp (.snd ℝ R3 R3)
private def q2L (k : Fin 2) : (R2 × R2) →L[ℝ] ℝ := (projFin2 k).comp (.fst ℝ R2 R2)
private def p2L (k : Fin 2) : (R2 × R2) →L[ℝ] ℝ := (projFin2 k).comp (.snd ℝ R2 R2)

/-! ### Misner phase space, closure noncommutativity, and Hamiltonian constraint -/

/-- Projection from $T^*\mathbb{R}^3$ to $((q_1, q_2), (p_1, p_2)) \in \mathbb{R}^4$. -/
def bianchiSpatialProj : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  (ContinuousLinearMap.pi fun i : Fin 2 ↦ q3L i.succ).prod
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ p3L i.succ)

/-- Component evaluation of `bianchiSpatialProj`. -/
@[simp] lemma bianchiSpatialProj_apply (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    bianchiSpatialProj x = (fun i : Fin 2 ↦ x.1 i.succ, fun i : Fin 2 ↦ x.2 i.succ) := by rfl

/-- Closure function $l(q, p) = \partial_{p_1} f\, q_2 - \partial_{p_2} f\, q_1$ (`main.tex`
line 406). -/
noncomputable def bianchiClosureL (f : (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  fderiv ℝ f z.2 (Pi.single 0 1) * z.1 1 - fderiv ℝ f z.2 (Pi.single 1 1) * z.1 0

/-- Explicit unfolding of `bianchiClosureL`. -/
@[simp] lemma bianchiClosureL_apply (f : (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    bianchiClosureL f z = fderiv ℝ f z.2 (Pi.single 0 1) * z.1 1 -
      fderiv ℝ f z.2 (Pi.single 1 1) * z.1 0 := by rfl

private lemma contDiff_bianchiClosureL {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (bianchiClosureL f) :=
  have hd (v : R2) : ContDiff ℝ ∞ (fun z : R2 × R2 ↦ fderiv ℝ f z.2 v) :=
    ((hf.fderiv_right le_rfl).comp contDiff_snd).clm_apply contDiff_const
  ((hd (Pi.single 0 1)).mul (q2L 1).contDiff).sub ((hd (Pi.single 1 1)).mul (q2L 0).contDiff)

/-- $3 \times 3$ noncommutativity matrix embedding `bianchiSpatialMatrix l` into $(1, 2)$. -/
def bianchiAmbientLMatrix (l : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 2 then l else if i = 2 ∧ j = 1 then -l else 0

/-- `bianchiAmbientLMatrix` is skew-symmetric. -/
theorem bianchiAmbientLMatrix_transpose (l : ℝ) :
    (bianchiAmbientLMatrix l).transpose = -bianchiAmbientLMatrix l := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bianchiAmbientLMatrix]

/-- Bianchi Hamiltonian $H(q, p) = -p_0^2 + p_1^2 + p_2^2 + e^{4 q_0} V(q_1, q_2)$. -/
noncomputable def bianchiHamiltonian (V : (Fin 2 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  -(x.2 0) ^ 2 + (x.2 1) ^ 2 + (x.2 2) ^ 2 + Real.exp (4 * x.1 0) * V (bianchiSpatialProj x).1

/-- Explicit evaluation of `bianchiHamiltonian`. -/
@[simp] lemma bianchiHamiltonian_apply (V : (Fin 2 → ℝ) → ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    bianchiHamiltonian V x = -(x.2 0) ^ 2 + (x.2 1) ^ 2 + (x.2 2) ^ 2 +
      Real.exp (4 * x.1 0) * V (fun i : Fin 2 ↦ x.1 i.succ) := by rfl

private lemma hasFDerivAt_bianchiHamiltonian {V : R2 → ℝ} (hV : ContDiff ℝ ∞ V) (x : R3 × R3) :
    HasFDerivAt (bianchiHamiltonian V)
      (((-2 * x.2 0) • p3L 0) + ((2 * x.2 1) • p3L 1) + ((2 * x.2 2) • p3L 2) +
        ((4 * Real.exp (4 * x.1 0) * V (bianchiSpatialProj x).1) • q3L 0) +
        (Real.exp (4 * x.1 0)) • ((fderiv ℝ V (bianchiSpatialProj x).1).comp
          ((ContinuousLinearMap.fst ℝ R2 R2).comp bianchiSpatialProj))) x := by
  let qMap := (ContinuousLinearMap.fst ℝ R2 R2).comp bianchiSpatialProj
  have hp (k : Fin 3) := ((p3L k).hasFDerivAt (x := x)).pow 2
  have hexp := ((hasFDerivAt_const (4 : ℝ) x).fun_mul (q3L 0).hasFDerivAt).exp
  refine ((((hp 0).fun_neg.fun_add (hp 1)).fun_add (hp 2)).fun_add (hexp.fun_mul
    ((hV.differentiable (by simp) (qMap x)).hasFDerivAt.comp x qMap.hasFDerivAt))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by
      simp [q3L, p3L, qMap, projFin3, bianchiSpatialProj_apply]; ring)

/-! ### Erratum 1: non-closedness of printed eq. `(3.10)` and repaired exact symplectic form -/

private lemma contDiff_bianchiAmbientL {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x : R3 × R3 ↦
      bianchiAmbientLMatrix (bianchiClosureL f (bianchiSpatialProj x)) i j) := by
  have hl := (contDiff_bianchiClosureL hf).comp bianchiSpatialProj.contDiff
  fin_cases i <;> fin_cases j <;> dsimp [bianchiAmbientLMatrix] <;>
    first | exact contDiff_const | exact hl | exact hl.neg

/-- Printed two-form of eq. `(3.10)`, scaling $(q_0, p_0)$ by $f(p_1, p_2)^{-1}$. -/
noncomputable def bianchiPrintedTwoForm (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  gupSmoothTwoForm 3 (fun x ↦ f (bianchiSpatialProj x).2)
    (fun x ↦ bianchiAmbientLMatrix (bianchiClosureL f (bianchiSpatialProj x)))
    (hf.comp (contDiff_snd.comp bianchiSpatialProj.contDiff)) (fun _ ↦ hf0 _)
    (contDiff_bianchiAmbientL hf)

private lemma bianchiPrintedTwoForm_eval₂ (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (y u w : R3 × R3) :
    (bianchiPrintedTwoForm f hf hf0).1 y ![u, w] = gupBilinForm 3 (f (bianchiSpatialProj y).2)
      (bianchiAmbientLMatrix (bianchiClosureL f (bianchiSpatialProj y))) u w := by
  have hev := gupSmoothTwoForm_eval₂ 3 (fun x ↦ f (bianchiSpatialProj x).2)
    (fun x ↦ bianchiAmbientLMatrix (bianchiClosureL f (bianchiSpatialProj x)))
    (hf.comp (contDiff_snd.comp bianchiSpatialProj.contDiff)) (fun _ ↦ hf0 _)
    (contDiff_bianchiAmbientL hf) (fun _ ↦ bianchiAmbientLMatrix_transpose _) y
    ((NormedSpace.fromTangentSpace y).symm u) ((NormedSpace.fromTangentSpace y).symm w)
  rwa [TauCeti.SmoothBundleForm.eval₂_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_symm_apply,
    NormedSpace.fromTangentSpace_symm_apply] at hev

/-- Non-closedness of printed eq. `(3.10)` whenever $\nabla_{(p_1, p_2)} f \neq 0$. -/
theorem bianchiPrintedTwoForm_not_isClosed_of_deriv_ne_zero (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hderiv : ∃ p : Fin 2 → ℝ,
      fderiv ℝ f p (Pi.single 0 1) ≠ 0 ∨ fderiv ℝ f p (Pi.single 1 1) ≠ 0) :
    ¬ (bianchiPrintedTwoForm f hf hf0).IsClosed := by
  obtain ⟨p, hp⟩ := hderiv
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, fderiv ℝ f p (Pi.single i 1) ≠ 0 :=
    hp.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  intro hcls; set σ := bianchiPrintedTwoForm f hf hf0
  let σraw : (R3 × R3) → (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ := σ.1
  let x₀ : R3 × R3 := (0, ![0, p 0, p 1]); let eq₀ : R3 × R3 := (Pi.single 0 1, 0)
  let ep₀ : R3 × R3 := (0, Pi.single 0 1); let ep : R3 × R3 := (0, Pi.single i.succ 1)
  have hd0 : extDeriv σraw x₀ ![ep, eq₀, ep₀] = 0 := by
    change extDeriv σ.1 x₀ ![ep, eq₀, ep₀] = 0
    rw [← TauCeti.mextDeriv_eq_extDeriv, (TauCeti.SmoothForm.isClosed_def σ).mp hcls]; rfl
  rw [extDeriv_apply ((TauCeti.isSmoothForm_modelSpace_iff.mp σ.isSmoothForm).differentiable
    (by simp) x₀) ![ep, eq₀, ep₀], Fin.sum_univ_three] at hd0
  have h10 : (fun y ↦ σraw y ![eq₀, ep₀]) = fun y ↦ -(f (bianchiSpatialProj y).2)⁻¹ :=
    funext fun y ↦ by
      change (bianchiPrintedTwoForm f hf hf0).1 y ![eq₀, ep₀] = _
      rw [bianchiPrintedTwoForm_eval₂]; simp [gupBilinForm_apply, eq₀, ep₀, Fin.sum_univ_three]
  have h20 : (fun y ↦ σraw y ![ep, ep₀]) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
    change (bianchiPrintedTwoForm f hf hf0).1 y ![ep, ep₀] = _; rw [bianchiPrintedTwoForm_eval₂]
    fin_cases i <;> simp [gupBilinForm_apply, ep, ep₀, Fin.sum_univ_three, bianchiAmbientLMatrix]
  have h30 : (fun y ↦ σraw y ![ep, eq₀]) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
    change (bianchiPrintedTwoForm f hf hf0).1 y ![ep, eq₀] = _; rw [bianchiPrintedTwoForm_eval₂]
    fin_cases i <;> simp [gupBilinForm_apply, ep, eq₀, Fin.sum_univ_three]
  rw [show (0 : Fin 3).removeNth ![ep, eq₀, ep₀] = ![eq₀, ep₀] by funext k; fin_cases k <;> rfl,
    show (1 : Fin 3).removeNth ![ep, eq₀, ep₀] = ![ep, ep₀] by funext k; fin_cases k <;> rfl,
    show (2 : Fin 3).removeNth ![ep, eq₀, ep₀] = ![ep, eq₀] by funext k; fin_cases k <;> rfl,
    h10, h20, h30] at hd0
  simp only [fderiv_const_apply, zero_apply, smul_zero, add_zero, Matrix.cons_val_zero,
    Fin.val_zero, pow_zero, one_smul] at hd0
  let pMap := (ContinuousLinearMap.snd ℝ R2 R2).comp bianchiSpatialProj
  have hf_at : HasFDerivAt (fun y ↦ -(f (pMap y))⁻¹) _ x₀ :=
    ((hasFDerivAt_inv (hf0 (pMap x₀))).comp x₀
      ((hf.differentiable (by simp) (pMap x₀)).hasFDerivAt.comp x₀ pMap.hasFDerivAt)).fun_neg
  have hp_x₀ : pMap x₀ = p := by ext k; fin_cases k <;> rfl
  have hp_ep : pMap ep = Pi.single i 1 := by
    ext k; fin_cases i <;> fin_cases k <;> simp [pMap, ep]
  change fderiv ℝ (fun y ↦ -(f (pMap y))⁻¹) x₀ ep = 0 at hd0; rw [hf_at.fderiv] at hd0
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, hp_ep, hp_x₀] at hd0
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (hf0 p))) hi (by linarith)

/-- Spatial two-form $\omega_{\mathrm{sp}}$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
noncomputable def bianchiSpatialTwoForm (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  gupSmoothTwoForm 2 (fun z ↦ f z.2) (fun z ↦ bianchiSpatialMatrix (bianchiClosureL f z))
    (hf.comp contDiff_snd) (fun z ↦ hf0 z.2) fun i j ↦ by
      have hl := contDiff_bianchiClosureL hf
      fin_cases i <;> fin_cases j <;> simp only [bianchiSpatialMatrix_apply] <;> split_ifs <;>
        first | exact contDiff_const | exact hl | exact hl.neg

private noncomputable def clockBilin : LinearMap.BilinForm ℝ (R3 × R3) :=
  LinearMap.mk₂ ℝ (fun u w ↦ -u.1 0 * w.2 0 + u.2 0 * w.1 0) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

private lemma clockBilin_isAlt : clockBilin.IsAlt := fun u ↦ by simp [clockBilin]; ring

/-- Repaired ambient symplectic form on $T^*\mathbb{R}^3$ (`Erratum` #1): undeformed
$dp_0 \wedge dq_0$ plus `bianchiSpatialTwoForm`. -/
noncomputable def bianchiRepairedTwoForm (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  TauCeti.SmoothTwoForm.const clockBilin.toContinuousBilinearMap +
    TauCeti.SmoothForm.mpullback bianchiSpatialProj bianchiSpatialProj.contDiff.contMDiff
      (bianchiSpatialTwoForm f hf hf0)

/-- Pointwise ordered-pair evaluation of `bianchiRepairedTwoForm`. -/
theorem bianchiRepairedTwoForm_eval₂ (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (u w : TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x) :
    TauCeti.SmoothBundleForm.eval₂ (bianchiRepairedTwoForm f hf hf0) x u w =
      (-(NormedSpace.fromTangentSpace x u).1 0 * (NormedSpace.fromTangentSpace x w).2 0 +
          (NormedSpace.fromTangentSpace x u).2 0 * (NormedSpace.fromTangentSpace x w).1 0) +
        gupBilinForm 2 (f (bianchiSpatialProj x).2)
          (bianchiSpatialMatrix (bianchiClosureL f (bianchiSpatialProj x)))
          (bianchiSpatialProj (NormedSpace.fromTangentSpace x u))
          (bianchiSpatialProj (NormedSpace.fromTangentSpace x w)) := by
  rw [bianchiRepairedTwoForm, TauCeti.SmoothBundleForm.eval₂_add,
    TauCeti.SmoothTwoForm.const_apply clockBilin.toContinuousBilinearMap clockBilin_isAlt,
    TauCeti.SmoothForm.eval₂_mpullback, bianchiSpatialTwoForm,
    gupSmoothTwoForm_eval₂ _ _ _ _ _ _ (fun _ ↦ bianchiSpatialMatrix_transpose _),
    mfderiv_eq_fderiv, bianchiSpatialProj.fderiv]
  simp only [LinearMap.toContinuousBilinearMap_apply, clockBilin, LinearMap.mk₂_apply,
    ContinuousLinearMap.comp_apply]; rfl

private noncomputable def smoothFn (g : R3 × R3 → ℝ) (hg : ContDiff ℝ ∞ g) :
    C^∞⟮𝓘(ℝ, R3 × R3), R3 × R3; ℝ⟯ := ⟨g, hg.contMDiff⟩

/-- Global Liouville primitive $\theta_{\mathrm{Bianchi}} = -q_0\, dp_0 - f(p_1, p_2)^{-1}
(q_1\, dp_1 + q_2\, dp_2)$. -/
noncomputable def bianchiLiouvilleOneForm (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothForm 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ℝ 1 :=
  let mkDP (k : Fin 3) : TauCeti.SmoothForm 𝓘(ℝ, R3 × R3) (R3 × R3) ℝ 1 :=
    TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (p3L k))
  let hf_inv : ContDiff ℝ ∞ (fun x : R3 × R3 ↦ -(f (bianchiSpatialProj x).2)⁻¹) :=
    ((hf.comp (contDiff_snd.comp bianchiSpatialProj.contDiff)).inv (fun _ ↦ hf0 _)).neg
  TauCeti.SmoothForm.funSMulₗ (smoothFn _ (q3L 0).contDiff.neg) (mkDP 0) +
    TauCeti.SmoothForm.funSMulₗ (smoothFn _ (hf_inv.mul (q3L 1).contDiff)) (mkDP 1) +
    TauCeti.SmoothForm.funSMulₗ (smoothFn _ (hf_inv.mul (q3L 2).contDiff)) (mkDP 2)

private lemma funSMul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (φ : TauCeti.SmoothForm 𝓘(ℝ, E) E ℝ k) (y : E)
    (v : Fin k → TangentSpace 𝓘(ℝ, E) y) : (TauCeti.SmoothForm.funSMulₗ g φ).1 y v =
      g y • φ.1 y v := by
  rw [TauCeti.SmoothForm.coe_funSMulₗ]; rfl

/-- Exactness $\omega_{\mathrm{repaired}} = d\theta_{\mathrm{Bianchi}}$ of
`bianchiRepairedTwoForm`. -/
theorem bianchiLiouvilleOneForm_mextDeriv (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.mextDeriv (bianchiLiouvilleOneForm f hf hf0).1 =
      (bianchiRepairedTwoForm f hf hf0).1 := by
  set θ := bianchiLiouvilleOneForm f hf hf0
  let θraw : (R3 × R3) → (R3 × R3) [⋀^Fin 1]→L[ℝ] ℝ := θ.1
  funext x; ext v; rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
  change TauCeti.mextDeriv θ.1 x ![v 0, v 1] = _; rw [TauCeti.mextDeriv_eq_extDeriv]
  change extDeriv θraw x ![v 0, v 1] = _
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt
    ((TauCeti.isSmoothForm_modelSpace_iff.mp θ.isSmoothForm).differentiable (by simp) x)
    (v 0) (v 1)]
  let u := NormedSpace.fromTangentSpace x (v 0); let w := NormedSpace.fromTangentSpace x (v 1)
  let pMap := (ContinuousLinearMap.snd ℝ R2 R2).comp bianchiSpatialProj
  have hθ_eval (y z : R3 × R3) : θraw y (fun _ ↦ z) =
      -(y.1 0 * z.2 0) - (f (pMap y))⁻¹ * (y.1 1 * z.2 1 + y.1 2 * z.2 2) := by
    change (θ.1 y) (fun _ ↦ (NormedSpace.fromTangentSpace y).symm z) = _
    rw [show θ = bianchiLiouvilleOneForm f hf hf0 from rfl]; dsimp only [bianchiLiouvilleOneForm]
    rw [TauCeti.SmoothForm.add_toRoughForm, TauCeti.SmoothForm.add_toRoughForm]
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
    rw [funSMul_apply, funSMul_apply, funSMul_apply]
    simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      TauCeti.SmoothForm.const_apply, ContinuousLinearEquiv.apply_symm_apply, smoothFn,
      ContMDiffMap.coeFn_mk, q3L, p3L, projFin3, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, pMap, bianchiSpatialProj_apply]; ring
  have hderiv_pair (z dir : R3 × R3) : fderiv ℝ (fun y ↦ θraw y (fun _ ↦ z)) x dir =
      -dir.1 0 * z.2 0 - (f (pMap x))⁻¹ * (dir.1 1 * z.2 1 + dir.1 2 * z.2 2) +
        (x.1 1 * z.2 1 + x.1 2 * z.2 2) * (f (pMap x) ^ 2)⁻¹ *
          (fderiv ℝ f (pMap x) (pMap dir)) := by
    rw [show (fun y ↦ θraw y (fun _ ↦ z)) = fun y ↦ -(y.1 0 * z.2 0) -
        (f (pMap y))⁻¹ * (y.1 1 * z.2 1 + y.1 2 * z.2 2) from funext fun y ↦ hθ_eval y z]
    have hq (k : Fin 3) (c : ℝ) : HasFDerivAt (fun y : R3 × R3 ↦ y.1 k * c) _ x :=
      (q3L k).hasFDerivAt.fun_mul (hasFDerivAt_const c x)
    have hg : HasFDerivAt (fun y ↦ (f (pMap y))⁻¹) _ x :=
      (hasFDerivAt_inv (hf0 (pMap x))).comp x
        ((hf.differentiable (by simp) (pMap x)).hasFDerivAt.comp x pMap.hasFDerivAt)
    rw [((hq 0 (z.2 0)).fun_neg.fun_sub
      (hg.fun_mul ((hq 1 (z.2 1)).fun_add (hq 2 (z.2 2))))).fderiv]
    simp [q3L, projFin3, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
  have hp_decomp (dir : R3 × R3) : fderiv ℝ f (pMap x) (pMap dir) =
      dir.2 1 * fderiv ℝ f (pMap x) (Pi.single 0 1) +
        dir.2 2 * fderiv ℝ f (pMap x) (Pi.single 1 1) := by
    rw [show pMap dir = dir.2 1 • Pi.single 0 1 + dir.2 2 • Pi.single 1 1 from by
      ext k; fin_cases k <;> simp [pMap], map_add, map_smul, map_smul]; simp only [smul_eq_mul]
  rw [show (bianchiRepairedTwoForm f hf hf0).1 x ![v 0, v 1] =
      TauCeti.SmoothBundleForm.eval₂ (bianchiRepairedTwoForm f hf hf0) x (v 0) (v 1) from
    (TauCeti.SmoothBundleForm.eval₂_apply _ _ _ _).symm, bianchiRepairedTwoForm_eval₂,
    gupBilinForm_apply, Fin.sum_univ_two]
  change fderiv ℝ (fun y ↦ θraw y (fun _ ↦ v 1)) x (v 0) -
    fderiv ℝ (fun y ↦ θraw y (fun _ ↦ v 0)) x (v 1) = _
  rw [hderiv_pair (v 1) (v 0), hderiv_pair (v 0) (v 1), hp_decomp (v 0), hp_decomp (v 1)]
  simp only [bianchiSpatialProj_apply, bianchiClosureL_apply, bianchiSpatialMatrix_apply,
    Fin.sum_univ_two]; dsimp; change _ = (-u.1 0 * w.2 0 + u.2 0 * w.1 0) + _
  simp only [u, w, NormedSpace.fromTangentSpace_apply, pMap, bianchiSpatialProj_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']; ring

/-- `bianchiRepairedTwoForm` is globally symplectic on $T^*\mathbb{R}^3$. -/
theorem bianchiRepairedTwoForm_isSymplectic (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : (bianchiRepairedTwoForm f hf hf0).IsSymplectic := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.SmoothForm.isClosed_def, ← bianchiLiouvilleOneForm_mextDeriv f hf hf0,
      TauCeti.SmoothForm.mextDeriv_mextDeriv]
  · rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x u hu; set u₀ := NormedSpace.fromTangentSpace x u
    have hv (w : R3 × R3) := hu ((NormedSpace.fromTangentSpace x).symm w)
    have h0q : u₀.1 0 = 0 := by
      have h := hv (0, Pi.single 0 1); rw [bianchiRepairedTwoForm_eval₂] at h
      simpa [u₀, bianchiSpatialProj_apply, gupBilinForm_apply, Fin.sum_univ_two] using h
    have h0p : u₀.2 0 = 0 := by
      have h := hv (Pi.single 0 1, 0); rw [bianchiRepairedTwoForm_eval₂] at h
      simpa [u₀, bianchiSpatialProj_apply, gupBilinForm_apply, Fin.sum_univ_two] using h
    have hsp : bianchiSpatialProj u₀ = 0 :=
      (gupBilinForm_nondegenerate 2 (f (bianchiSpatialProj x).2)
        (bianchiSpatialMatrix (bianchiClosureL f (bianchiSpatialProj x))) (hf0 _)).1
        (bianchiSpatialProj u₀) fun w_sp ↦ by
        have h := hv (![0, w_sp.1 0, w_sp.1 1], ![0, w_sp.2 0, w_sp.2 1])
        rw [bianchiRepairedTwoForm_eval₂] at h
        simpa [show bianchiSpatialProj (![0, w_sp.1 0, w_sp.1 1], ![0, w_sp.2 0, w_sp.2 1]) =
          w_sp from by ext k <;> fin_cases k <;> rfl] using h
    apply (NormedSpace.fromTangentSpace x).injective; rw [map_zero]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
    exacts [h0q, congr_fun (congr_arg Prod.fst hsp) 0, congr_fun (congr_arg Prod.fst hsp) 1,
      h0p, congr_fun (congr_arg Prod.snd hsp) 0, congr_fun (congr_arg Prod.snd hsp) 1]

/-- Linear equivalence identifying adapted coordinates $(q_0, ((q_1, q_2), (p_1, p_2)), p_0)$
with Misner coordinates $(q, p) \in \mathbb{R}^3 \times \mathbb{R}^3$. -/
def bianchiAdaptedEquiv :
    (ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) ≃L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun z := (![z.1, z.2.1.1 0, z.2.1.1 1], ![z.2.2, z.2.1.2 0, z.2.1.2 1])
  invFun x := (x.1 0, (fun i : Fin 2 ↦ x.1 i.succ, fun i : Fin 2 ↦ x.2 i.succ), x.2 0)
  left_inv _ := by refine Prod.ext rfl (Prod.ext (by ext i <;> fin_cases i <;> rfl) rfl)
  right_inv _ := by ext k <;> fin_cases k <;> rfl
  map_add' _ _ := by ext k <;> fin_cases k <;> rfl
  map_smul' _ _ := by ext k <;> fin_cases k <;> rfl
  continuous_toFun := (continuous_pi fun i ↦ by fin_cases i <;> fun_prop).prodMk
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  continuous_invFun := by fun_prop

/-- Pullback of `bianchiRepairedTwoForm` to adapted coordinates. -/
noncomputable def bianchiAdaptedTwoForm (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ)
      (ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) :=
  TauCeti.SmoothForm.mpullback bianchiAdaptedEquiv bianchiAdaptedEquiv.contDiff.contMDiff
    (bianchiRepairedTwoForm f hf hf0)

/-- `bianchiAdaptedTwoForm` is globally symplectic and satisfies `IsBlockCommutativeTwoForm`. -/
theorem bianchiAdaptedTwoForm_isBlockCommutative (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) :
    (bianchiAdaptedTwoForm f hf hf0).IsSymplectic ∧
    IsBlockCommutativeTwoForm (bianchiAdaptedTwoForm f hf hf0) := by
  have hsymp := bianchiRepairedTwoForm_isSymplectic f hf hf0
  have hmap (z : ℝ × (R2 × R2) × ℝ) (u : TangentSpace 𝓘(ℝ, ℝ × (R2 × R2) × ℝ) z) :
      mfderiv 𝓘(ℝ, ℝ × (R2 × R2) × ℝ) 𝓘(ℝ, R3 × R3) bianchiAdaptedEquiv z u =
        (NormedSpace.fromTangentSpace (bianchiAdaptedEquiv z)).symm
          (bianchiAdaptedEquiv (NormedSpace.fromTangentSpace z u)) := by
    rw [mfderiv_eq_fderiv (𝕜 := ℝ), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change (NormedSpace.fromTangentSpace _).symm
      (fderiv ℝ (⇑bianchiAdaptedEquiv.toContinuousLinearMap) z _) = _
    rw [bianchiAdaptedEquiv.toContinuousLinearMap.fderiv]; rfl
  refine ⟨⟨hsymp.isClosed.mpullback _ _, ?_⟩, ⟨fun z u ↦ ?_, fun z u ↦ ?_⟩⟩
  · rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro z v hv
    refine (NormedSpace.fromTangentSpace z).injective (bianchiAdaptedEquiv.injective ?_)
    rw [map_zero, map_zero]
    have hnd := (TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp
      hsymp.isNondegenerate) (bianchiAdaptedEquiv z)
      ((NormedSpace.fromTangentSpace (bianchiAdaptedEquiv z)).symm
        (bianchiAdaptedEquiv (NormedSpace.fromTangentSpace z v))) fun w ↦ by
      have hw := hv ((NormedSpace.fromTangentSpace z).symm
        (bianchiAdaptedEquiv.symm (NormedSpace.fromTangentSpace (bianchiAdaptedEquiv z) w)))
      rwa [bianchiAdaptedTwoForm, TauCeti.SmoothForm.eval₂_mpullback, hmap, hmap,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.symm_apply_apply] at hw
    simpa [map_zero] using congr_arg (NormedSpace.fromTangentSpace (bianchiAdaptedEquiv z)) hnd
  all_goals
    rw [bianchiAdaptedTwoForm, TauCeti.SmoothForm.eval₂_mpullback, hmap, hmap,
      bianchiRepairedTwoForm_eval₂]
    iterate 4 rw [ContinuousLinearEquiv.apply_symm_apply]
    simp [bianchiAdaptedEquiv, bianchiSpatialProj_apply, gupBilinForm_apply]

private noncomputable def repairedHamVec (f : R2 → ℝ) (F : R3 × R3 → ℝ) (x : R3 × R3) :
    TangentSpace 𝓘(ℝ, R3 × R3) x :=
  let p := (bianchiSpatialProj x).2; let l := bianchiClosureL f (bianchiSpatialProj x)
  let dFq (k : Fin 3) := fderiv ℝ F x (Pi.single k 1, 0)
  let dFp (k : Fin 3) := fderiv ℝ F x (0, Pi.single k 1)
  (NormedSpace.fromTangentSpace x).symm
    (![-dFp 0, -f p * dFp 1 - l * dFq 2, -f p * dFp 2 + l * dFq 1],
     ![dFq 0, f p * dFq 1, f p * dFq 2])

private lemma repairedHamVec_isHamiltonianVectorField (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (F : R3 × R3 → ℝ) :
    (bianchiRepairedTwoForm f hf hf0).IsHamiltonianVectorField F (repairedHamVec f F) := by
  rw [TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]; intro x v
  rw [bianchiRepairedTwoForm_eval₂, TauCeti.mvfderiv_eq_fderiv_apply]
  set v₀ := NormedSpace.fromTangentSpace x v
  have hv_decomp : v₀ = v₀.1 0 • (Pi.single 0 1, 0) + v₀.1 1 • (Pi.single 1 1, 0) +
      v₀.1 2 • (Pi.single 2 1, 0) + v₀.2 0 • (0, Pi.single 0 1) +
      v₀.2 1 • (0, Pi.single 1 1) + v₀.2 2 • (0, Pi.single 2 1) := by
    ext i <;> fin_cases i <;> simp
  conv_rhs => rw [← NormedSpace.fromTangentSpace_apply x v, show NormedSpace.fromTangentSpace x v
    = v₀ from rfl, hv_decomp]
  simp only [map_add, map_smul, smul_eq_mul, repairedHamVec,
    ContinuousLinearEquiv.apply_symm_apply, gupBilinForm_apply, Fin.sum_univ_two,
    bianchiSpatialProj_apply, Matrix.cons_val_zero, bianchiSpatialMatrix_apply]
  dsimp; field_simp [hf0 (fun i ↦ x.2 i.succ)]; ring

/-- Fundamental Poisson brackets of `bianchiRepairedTwoForm` (`main.tex`
eq. `(3.8)`). -/
theorem bianchiRepairedTwoForm_poissonBrackets (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    let σ := bianchiRepairedTwoForm f hf hf0
    (σ.poissonBracket (fun y ↦ y.2 0) (fun y ↦ y.1 0) x = 1) ∧
    (∀ i j : Fin 2, σ.poissonBracket (fun y ↦ y.2 i.succ) (fun y ↦ y.1 j.succ) x =
      if j = i then f (bianchiSpatialProj x).2 else 0) ∧
    (σ.poissonBracket (fun y ↦ y.1 2) (fun y ↦ y.1 1) x =
      bianchiClosureL f (bianchiSpatialProj x)) ∧
    (∀ i j : Fin 3, σ.poissonBracket (fun y ↦ y.2 i) (fun y ↦ y.2 j) x = 0) ∧
    (∀ i : Fin 2, σ.poissonBracket (fun y ↦ y.1 i.succ) (fun y ↦ y.1 0) x = 0 ∧
      σ.poissonBracket (fun y ↦ y.2 i.succ) (fun y ↦ y.1 0) x = 0 ∧
      σ.poissonBracket (fun y ↦ y.1 i.succ) (fun y ↦ y.2 0) x = 0 ∧
      σ.poissonBracket (fun y ↦ y.2 i.succ) (fun y ↦ y.2 0) x = 0) := by
  intro σ; have hnd := (bianchiRepairedTwoForm_isSymplectic f hf hf0).isNondegenerate
  have hbr (F G : R3 × R3 → ℝ) :
      σ.poissonBracket G F x = fderiv ℝ G x (repairedHamVec f F x) := by
    rw [hnd.poissonBracket_eq_mvfderiv, (hnd.isHamiltonianVectorField_iff_eq.mp
      (repairedHamVec_isHamiltonianVectorField f hf hf0 F)).symm,
      TauCeti.mvfderiv_eq_fderiv_apply]
  have hf_q (k : Fin 3) (v : R3 × R3) : fderiv ℝ (fun y : R3 × R3 ↦ y.1 k) x v = v.1 k := by
    change fderiv ℝ (q3L k) x v = q3L k v; rw [(q3L k).fderiv]
  have hf_p (k : Fin 3) (v : R3 × R3) : fderiv ℝ (fun y : R3 × R3 ↦ y.2 k) x v = v.2 k := by
    change fderiv ℝ (p3L k) x v = p3L k v; rw [(p3L k).fderiv]
  have ft (w : R3 × R3) : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w = w := rfl
  refine ⟨by rw [hbr]; simp [repairedHamVec, ft, hf_q, hf_p],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hbr, repairedHamVec, ft, hf_q, hf_p],
    by rw [hbr]; simp [repairedHamVec, ft, hf_q],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hbr, repairedHamVec, ft, hf_p],
    fun i ↦ ⟨?_, ?_, ?_, ?_⟩⟩ <;> · fin_cases i <;> simp [hbr, repairedHamVec, ft, hf_q, hf_p]

/-! ### Hyperboloid constraint $S_+$, reduced slice $N$, $X_H$, $X_t$, and $H_t$ -/

/-- Positive hyperboloid branch $p_0 = \sqrt{p_1^2 + p_2^2 + e^{4 q_0} V(q_1, q_2)}$ solving
$H = 0$ globally (`main.tex` line 414). -/
noncomputable def bianchiSolvedP0 (V : (Fin 2 → ℝ) → ℝ)
    (y : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) : ℝ :=
  Real.sqrt ((y.2.2 0) ^ 2 + (y.2.2 1) ^ 2 + Real.exp (4 * y.1) * V y.2.1)

private lemma bianchiRad_pos {V : R2 → ℝ} (hV_pos : ∀ q, 0 < V q) (y : ℝ × R2 × R2) :
    0 < (y.2.2 0) ^ 2 + (y.2.2 1) ^ 2 + Real.exp (4 * y.1) * V y.2.1 := by
  have := sq_nonneg (y.2.2 0); have := sq_nonneg (y.2.2 1)
  have := mul_pos (Real.exp_pos (4 * y.1)) (hV_pos y.2.1); linarith

/-- Positivity $p_0 > 0$ along `bianchiSolvedP0` whenever $V > 0$. -/
theorem bianchiSolvedP0_pos {V : (Fin 2 → ℝ) → ℝ} (hV_pos : ∀ q, 0 < V q)
    (y : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) : 0 < bianchiSolvedP0 V y :=
  Real.sqrt_pos.mpr (bianchiRad_pos hV_pos y)

/-- Smoothness of `bianchiSolvedP0 V` on $\mathbb{R}^5$ whenever $V$ is smooth and positive. -/
theorem contDiff_bianchiSolvedP0 {V : (Fin 2 → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V)
    (hV_pos : ∀ q, 0 < V q) : ContDiff ℝ ∞ (bianchiSolvedP0 V) :=
  let snd₂ := ContinuousLinearMap.snd ℝ ℝ (R2 × R2)
  let qMap := (ContinuousLinearMap.fst ℝ R2 R2).comp snd₂
  ((((p2L 0).comp snd₂).contDiff.pow 2).add (((p2L 1).comp snd₂).contDiff.pow 2) |>.add
    (((contDiff_const.mul contDiff_fst).exp).mul (hV.comp qMap.contDiff))).sqrt fun y ↦
    (bianchiRad_pos hV_pos y).ne'

/-- `bianchiSolvedP0 V` solves `bianchiHamiltonian V = 0` identically on $S_+$. -/
theorem bianchiHamiltonian_comp_constraintGraphEmbed {V : (Fin 2 → ℝ) → ℝ}
    (hV_pos : ∀ q, 0 < V q) (y : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :
    bianchiHamiltonian V
      (bianchiAdaptedEquiv (constraintGraphEmbed (bianchiSolvedP0 V) y)) = 0 := by
  have hq : (fun i : Fin 2 ↦ (![y.1, y.2.1 0, y.2.1 1] : R3) i.succ) = y.2.1 := by
    ext i; fin_cases i <;> rfl
  simp only [bianchiHamiltonian_apply, constraintGraphEmbed_apply, bianchiAdaptedEquiv,
    bianchiSolvedP0]; dsimp; rw [hq, Real.sq_sqrt (bianchiRad_pos hV_pos y).le]; ring

/-- Explicit Hamiltonian vector field $X_H$ (`main.tex` eq. `(3.11)` with undeformed clock). -/
noncomputable def bianchiHamiltonianVec (f V : (Fin 2 → ℝ) → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x :=
  let q := (bianchiSpatialProj x).1; let p := (bianchiSpatialProj x).2
  let l := bianchiClosureL f (bianchiSpatialProj x); let e := Real.exp (4 * x.1 0)
  (NormedSpace.fromTangentSpace x).symm
    (![2 * x.2 0, -(2 * x.2 1 * f p + e * l * fderiv ℝ V q (Pi.single 1 1)),
        -(2 * x.2 2 * f p - e * l * fderiv ℝ V q (Pi.single 0 1))],
     ![4 * e * V q, e * f p * fderiv ℝ V q (Pi.single 0 1),
        e * f p * fderiv ℝ V q (Pi.single 1 1)])

/-- `bianchiHamiltonianVec f V` is the Hamiltonian vector field of `bianchiHamiltonian V`. -/
theorem bianchiRepairedTwoForm_isHamiltonianVectorField (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    {V : (Fin 2 → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) :
    (bianchiRepairedTwoForm f hf hf0).IsHamiltonianVectorField
      (bianchiHamiltonian V) (bianchiHamiltonianVec f V) := by
  rw [show bianchiHamiltonianVec f V = repairedHamVec f (bianchiHamiltonian V) from
      funext fun x ↦ by
        have hs (j : Fin 3) : (fun i : Fin 2 ↦ (Pi.single j (1 : ℝ) : R3) i.succ) =
            if j = 0 then 0 else if j = 1 then Pi.single 0 1 else Pi.single 1 1 := by
          ext k; fin_cases j <;> fin_cases k <;> simp
        simp only [bianchiHamiltonianVec, repairedHamVec,
          (hasFDerivAt_bianchiHamiltonian hV x).fderiv, add_apply, smul_apply, q3L, p3L, projFin3,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', bianchiSpatialProj_apply,
          Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, zero_add]
        rw [show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl, hs 0, hs 1, hs 2]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero]
        congr 1; ext i <;> fin_cases i <;> simp <;> ring]
  exact repairedHamVec_isHamiltonianVectorField f hf hf0 (bianchiHamiltonian V)

/-- Restriction $X_H|_{S_+}$ (`main.tex` eq. `(3.12)`), showing $dH(X_H|_{S_+}) = 0$. -/
theorem bianchiHamiltonianVec_on_S (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) {V : (Fin 2 → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V)
    (y : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :
    let x := bianchiAdaptedEquiv (constraintGraphEmbed (bianchiSolvedP0 V) y)
    NormedSpace.fromTangentSpace x (bianchiHamiltonianVec f V x) =
      (![2 * bianchiSolvedP0 V y,
         -(2 * y.2.2 0 * f y.2.2 + Real.exp (4 * y.1) *
           bianchiClosureL f y.2 * fderiv ℝ V y.2.1 (Pi.single 1 1)),
         -(2 * y.2.2 1 * f y.2.2 - Real.exp (4 * y.1) *
           bianchiClosureL f y.2 * fderiv ℝ V y.2.1 (Pi.single 0 1))],
       ![4 * Real.exp (4 * y.1) * V y.2.1,
         Real.exp (4 * y.1) * f y.2.2 * fderiv ℝ V y.2.1 (Pi.single 0 1),
         Real.exp (4 * y.1) * f y.2.2 * fderiv ℝ V y.2.1 (Pi.single 1 1)]) ∧
    mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) (bianchiHamiltonian V) x
      (bianchiHamiltonianVec f V x) = 0 := by
  intro x
  refine ⟨?_, hamiltonianVectorField_tangent_zeroLocus
    (bianchiRepairedTwoForm_isHamiltonianVectorField f hf hf0 hV) x⟩
  have hsp : bianchiSpatialProj x = y.2 := by
    simp only [x, constraintGraphEmbed_apply, bianchiSpatialProj_apply, bianchiAdaptedEquiv]
    ext k <;> fin_cases k <;> rfl
  simp only [bianchiHamiltonianVec, ContinuousLinearEquiv.apply_symm_apply, hsp]
  simp [x, bianchiAdaptedEquiv]

/-- Embedding $\iota_N$ of $N = S_+ \cap \{q_0 = 0\} \cong \mathbb{R}^4$ into
$T^*\mathbb{R}^3$. -/
noncomputable def bianchiReducedEmbed (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  bianchiAdaptedEquiv (reducedSliceEmbed (bianchiSolvedP0 V) z)

private lemma contDiff_bianchiReducedEmbed {V : R2 → ℝ} (hV : ContDiff ℝ ∞ V)
    (hV_pos : ∀ q, 0 < V q) : ContDiff ℝ ∞ (bianchiReducedEmbed V) := by
  rw [show bianchiReducedEmbed V = fun z ↦ bianchiAdaptedEquiv (0, z, bianchiSolvedP0 V (0, z))
    from funext fun z ↦ by simp [bianchiReducedEmbed]]
  exact bianchiAdaptedEquiv.contDiff.comp (contDiff_const.prodMk (contDiff_id.prodMk
    ((contDiff_bianchiSolvedP0 hV hV_pos).comp (contDiff_const.prodMk contDiff_id))))

/-- Induced symplectic form $\omega|_N = \iota_N^* \omega_{\mathrm{repaired}}$ on $N$. -/
noncomputable def bianchiReducedForm (f V : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (hV : ContDiff ℝ ∞ V) (hV_pos : ∀ q, 0 < V q) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  TauCeti.SmoothForm.mpullback (bianchiReducedEmbed V)
    (contDiff_bianchiReducedEmbed hV hV_pos).contMDiff (bianchiRepairedTwoForm f hf hf0)

/-- Pullback identification (`main.tex` eq. `(3.13)`): $\omega|_N$ equals `bianchiSpatialTwoForm`
and `reducedSliceForm` of `bianchiAdaptedTwoForm`, and is globally symplectic on $N$. -/
theorem bianchiReducedForm_eq_gupSmoothTwoForm (f V : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (hV : ContDiff ℝ ∞ V) (hV_pos : ∀ q, 0 < V q) :
    bianchiReducedForm f V hf hf0 hV hV_pos = bianchiSpatialTwoForm f hf hf0 ∧
    bianchiReducedForm f V hf hf0 hV hV_pos =
      reducedSliceForm (bianchiSolvedP0 V) (contDiff_bianchiSolvedP0 hV hV_pos)
        (bianchiAdaptedTwoForm f hf hf0) ∧
    (bianchiReducedForm f V hf hf0 hV hV_pos).IsSymplectic := by
  have hsp_cd : ContDiff ℝ ∞ (fun x : R2 × R2 ↦ bianchiSolvedP0 V (0, x)) :=
    (contDiff_bianchiSolvedP0 hV hV_pos).comp (contDiff_const.prodMk contDiff_id)
  have heq_sp : bianchiReducedForm f V hf hf0 hV hV_pos = bianchiSpatialTwoForm f hf hf0 := by
    apply TauCeti.SmoothBundleForm.ext_eval₂; intro z u w
    rw [bianchiReducedForm, TauCeti.SmoothForm.eval₂_mpullback, bianchiRepairedTwoForm_eval₂,
      bianchiSpatialTwoForm, gupSmoothTwoForm_eval₂ _ _ _ _ _ _ fun _ ↦
        bianchiSpatialMatrix_transpose _]
    let φ₀ : R2 × R2 → ℝ := fun x ↦ bianchiSolvedP0 V (0, x)
    have hemb : HasFDerivAt (fun x ↦ bianchiAdaptedEquiv (0, x, φ₀ x))
        (bianchiAdaptedEquiv.toContinuousLinearMap.comp ((0 : R2 × R2 →L[ℝ] ℝ).prod
          ((ContinuousLinearMap.id ℝ (R2 × R2)).prod (fderiv ℝ φ₀ z)))) z :=
      bianchiAdaptedEquiv.toContinuousLinearMap.hasFDerivAt.comp z ((hasFDerivAt_const 0 z).prodMk
        ((hasFDerivAt_id z).prodMk (hsp_cd.differentiable (by simp) z).hasFDerivAt))
    have hdf (v : TangentSpace 𝓘(ℝ, R2 × R2) z) :
        let dv := NormedSpace.fromTangentSpace (bianchiReducedEmbed V z)
          (mfderiv 𝓘(ℝ, R2 × R2) 𝓘(ℝ, R3 × R3) (bianchiReducedEmbed V) z v)
        dv.1 0 = 0 ∧ bianchiSpatialProj dv = NormedSpace.fromTangentSpace z v := by
      rw [mfderiv_eq_fderiv (𝕜 := ℝ), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, show bianchiReducedEmbed V = fun x ↦ bianchiAdaptedEquiv
          (0, x, φ₀ x) from funext fun x ↦ by simp [bianchiReducedEmbed, φ₀], hemb.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply,
        bianchiAdaptedEquiv, bianchiSpatialProj_apply]
      exact ⟨rfl, by ext k <;> fin_cases k <;> rfl⟩
    rw [(hdf u).1, (hdf w).1, (hdf u).2, (hdf w).2, show bianchiSpatialProj
      (bianchiReducedEmbed V z) = z from by
      ext k <;> fin_cases k <;> simp [bianchiReducedEmbed, bianchiAdaptedEquiv]]; ring
  have heq_sl : bianchiReducedForm f V hf hf0 hV hV_pos =
      reducedSliceForm (bianchiSolvedP0 V) (contDiff_bianchiSolvedP0 hV hV_pos)
        (bianchiAdaptedTwoForm f hf hf0) := by
    rw [bianchiReducedForm, reducedSliceForm_mpullback _ _ ((contDiff_const.prodMk
        (contDiff_id.prodMk hsp_cd)).contMDiff.congr (reducedSliceEmbed_apply _)),
      bianchiAdaptedTwoForm, TauCeti.SmoothForm.mpullback_mpullback]; rfl
  exact ⟨heq_sp, heq_sl, heq_sp ▸ ⟨by rw [← heq_sp, bianchiReducedForm]; exact
      (bianchiRepairedTwoForm_isSymplectic f hf hf0).isClosed.mpullback _ _,
    gupSmoothTwoForm_isNondegenerate 2 (fun z ↦ f z.2) _ (hf.comp contDiff_snd)
      (fun z ↦ hf0 z.2) _ fun _ ↦ bianchiSpatialMatrix_transpose _⟩⟩

/-- Projected vector field $X_t = dF_t(X_H|_{S_+})$ on $N \cong \mathbb{R}^4$ (`main.tex`
eq. `(3.14)`). -/
noncomputable def bianchiProjectedVec (f V : (Fin 2 → ℝ) → ℝ) (t : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) z :=
  let l := bianchiClosureL f z; let e := Real.exp (4 * t)
  let dV₁ := fderiv ℝ V z.1 (Pi.single 0 1); let dV₂ := fderiv ℝ V z.1 (Pi.single 1 1)
  (NormedSpace.fromTangentSpace z).symm
    (![-(2 * z.2 0 * f z.2 + e * l * dV₂), -(2 * z.2 1 * f z.2 - e * l * dV₁)],
     ![e * f z.2 * dV₁, e * f z.2 * dV₂])

/-- `bianchiProjectedVec` coincides with `projectedConstraintVec` of `bianchiHamiltonianVec`. -/
theorem bianchiProjectedVec_eq_projectedConstraintVec (f V : (Fin 2 → ℝ) → ℝ) (t : ℝ) :
    bianchiProjectedVec f V t =
      projectedConstraintVec (bianchiSolvedP0 V)
        (fun y ↦ (NormedSpace.fromTangentSpace y).symm
          (bianchiAdaptedEquiv.symm (NormedSpace.fromTangentSpace (bianchiAdaptedEquiv y)
            (bianchiHamiltonianVec f V (bianchiAdaptedEquiv y))))) t := by
  funext z
  have hsp : bianchiSpatialProj (bianchiAdaptedEquiv (t, z, bianchiSolvedP0 V (t, z))) = z := by
    ext k <;> fin_cases k <;> rfl
  simp only [bianchiProjectedVec, projectedConstraintVec_apply, constraintGraphEmbed_apply,
    bianchiHamiltonianVec, ContinuousLinearEquiv.apply_symm_apply, hsp]; congr 1

/-- Repaired reduced Hamiltonian $H_t(q_1, q_2, p_1, p_2) = p_1^2 + p_2^2 + e^{4t} V(q_1, q_2)$
(`Erratum` #2, correcting $V(p_1, p_2)$ in `main.tex` eq. `(3.16)`). -/
noncomputable def bianchiReducedHamiltonian (V : (Fin 2 → ℝ) → ℝ) (t : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (z.2 0) ^ 2 + (z.2 1) ^ 2 + Real.exp (4 * t) * V z.1

private lemma hasFDerivAt_p2SqSum (z : R2 × R2) :
    HasFDerivAt (fun w : R2 × R2 ↦ (w.2 0) ^ 2 + (w.2 1) ^ 2)
      (((2 * z.2 0) • p2L 0) + ((2 * z.2 1) • p2L 1)) z :=
  ((p2L 0).hasFDerivAt.pow 2 |>.fun_add ((p2L 1).hasFDerivAt.pow 2)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [p2L, projFin2])

private lemma hasFDerivAt_bianchiReducedHamiltonian {V : R2 → ℝ} (hV : ContDiff ℝ ∞ V)
    (t : ℝ) (z : R2 × R2) : HasFDerivAt (bianchiReducedHamiltonian V t)
      (((2 * z.2 0) • p2L 0) + ((2 * z.2 1) • p2L 1) + (Real.exp (4 * t)) •
        ((fderiv ℝ V z.1).comp (ContinuousLinearMap.fst ℝ R2 R2))) z :=
  (hasFDerivAt_p2SqSum z).fun_add (((hasFDerivAt_const (Real.exp (4 * t)) z).fun_mul
    ((hV.differentiable (by simp) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ R2 R2).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp))

private lemma mvfderiv_bianchiReducedHamiltonian {V : R2 → ℝ} (hV : ContDiff ℝ ∞ V)
    (t : ℝ) (z : R2 × R2) (v : TangentSpace 𝓘(ℝ, R2 × R2) z) :
    mvfderiv 𝓘(ℝ, R2 × R2) (bianchiReducedHamiltonian V t) z v =
      Real.exp (4 * t) * fderiv ℝ V z.1 (Pi.single 0 1) * (NormedSpace.fromTangentSpace z v).1 0 +
      Real.exp (4 * t) * fderiv ℝ V z.1 (Pi.single 1 1) * (NormedSpace.fromTangentSpace z v).1 1 +
      2 * z.2 0 * (NormedSpace.fromTangentSpace z v).2 0 +
      2 * z.2 1 * (NormedSpace.fromTangentSpace z v).2 1 := by
  rw [TauCeti.mvfderiv_eq_fderiv_apply]; conv_lhs => rw [← NormedSpace.fromTangentSpace_apply z v]
  rw [(hasFDerivAt_bianchiReducedHamiltonian hV t z).fderiv]
  set v₀ := NormedSpace.fromTangentSpace z v
  simp only [add_apply, smul_apply, p2L, projFin2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  conv_lhs => rw [show v₀.1 = v₀.1 0 • Pi.single 0 1 + v₀.1 1 • Pi.single 1 1 from by
    ext k; fin_cases k <;> simp, map_add, map_smul, map_smul]; simp only [smul_eq_mul]
  ring

/-- `bianchiProjectedVec f V t` is the Hamiltonian vector field of `bianchiReducedHamiltonian V t`
for `bianchiReducedForm`, its contraction satisfies eq. `(3.15)`, and
$\mathcal{L}_{X_t}(\omega|_N) = 0$ for all $t \in \mathbb{R}$. -/
theorem bianchiReducedForm_isHamiltonianVectorField (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    {V : (Fin 2 → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V) (hV_pos : ∀ q, 0 < V q) (t : ℝ) :
    let ωN := bianchiReducedForm f V hf hf0 hV hV_pos
    ωN.IsHamiltonianVectorField (bianchiReducedHamiltonian V t) (bianchiProjectedVec f V t) ∧
    (∀ z (v : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) z),
      TauCeti.RoughForm.interior (bianchiProjectedVec f V t) ωN.1 z ![v] =
        Real.exp (4 * t) * fderiv ℝ V z.1 (Pi.single 0 1) *
          (NormedSpace.fromTangentSpace z v).1 0 +
        Real.exp (4 * t) * fderiv ℝ V z.1 (Pi.single 1 1) *
          (NormedSpace.fromTangentSpace z v).1 1 +
        2 * z.2 0 * (NormedSpace.fromTangentSpace z v).2 0 +
        2 * z.2 1 * (NormedSpace.fromTangentSpace z v).2 1) ∧
    TauCeti.mlieDerivForm (bianchiProjectedVec f V t) ωN.1 = 0 := by
  intro ωN; have hωN := bianchiReducedForm_eq_gupSmoothTwoForm f V hf hf0 hV hV_pos
  have hHam : ωN.IsHamiltonianVectorField (bianchiReducedHamiltonian V t)
      (bianchiProjectedVec f V t) := by
    rw [show ωN = bianchiSpatialTwoForm f hf hf0 from hωN.1,
      TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff]; intro z v
    rw [bianchiSpatialTwoForm, gupSmoothTwoForm_eval₂ _ _ _ _ _ _ fun _ ↦
      bianchiSpatialMatrix_transpose _, mvfderiv_bianchiReducedHamiltonian hV t z v]
    simp only [bianchiProjectedVec, ContinuousLinearEquiv.apply_symm_apply, gupBilinForm_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bianchiSpatialMatrix_apply,
      Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte, zero_mul, mul_zero, add_zero,
      zero_add]; field_simp [hf0 z.2]; ring
  have hXt_diff : Differentiable ℝ (fun z : R2 × R2 ↦
      (![-(2 * z.2 0 * f z.2 + Real.exp (4 * t) * bianchiClosureL f z *
            fderiv ℝ V z.1 (Pi.single 1 1)),
          -(2 * z.2 1 * f z.2 - Real.exp (4 * t) * bianchiClosureL f z *
            fderiv ℝ V z.1 (Pi.single 0 1))],
       ![Real.exp (4 * t) * f z.2 * fderiv ℝ V z.1 (Pi.single 0 1),
         Real.exp (4 * t) * f z.2 * fderiv ℝ V z.1 (Pi.single 1 1)])) := by
    have hf' := (hf.differentiable (by simp)).comp
      (ContinuousLinearMap.snd ℝ R2 R2).differentiable
    have hl' := (contDiff_bianchiClosureL hf).differentiable (by simp)
    have hdV (v : R2) : Differentiable ℝ (fun w : R2 × R2 ↦ fderiv ℝ V w.1 v) :=
      (((hV.fderiv_right (m := ∞) le_rfl).comp contDiff_fst).clm_apply
        contDiff_const).differentiable (by simp)
    have hq (i : Fin 2) :=
      ((differentiable_const (Real.exp (4 * t))).mul hl').mul (hdV (Pi.single i 1))
    have hp (i : Fin 2) := ((differentiable_const (2 : ℝ)).mul (p2L i).differentiable).mul hf'
    have hr (i : Fin 2) :=
      ((differentiable_const (Real.exp (4 * t))).mul hf').mul (hdV (Pi.single i 1))
    refine (differentiable_pi.mpr fun i ↦ ?_).prodMk (differentiable_pi.mpr fun i ↦ ?_) <;>
      fin_cases i
    · exact ((hp 0).add (hq 1)).neg
    · exact ((hp 1).sub (hq 0)).neg
    exacts [hr 0, hr 1]
  have hXt_mdiff : MDifferentiable 𝓘(ℝ, R2 × R2) 𝓘(ℝ, R2 × R2).tangent
      (fun z ↦ (bianchiProjectedVec f V t z : TangentBundle 𝓘(ℝ, R2 × R2) (R2 × R2))) :=
    fun z ↦ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (hXt_diff z)
  refine ⟨hHam, fun z v ↦ ?_, ?_⟩
  · rw [show TauCeti.RoughForm.interior (bianchiProjectedVec f V t) ωN.1 z ![v] =
        TauCeti.SmoothBundleForm.eval₂ ωN z (bianchiProjectedVec f V t z) v by
        rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.RoughForm.interior_apply],
      TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp hHam z v,
      mvfderiv_bianchiReducedHamiltonian hV t z v]
  · rw [TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXt_mdiff hωN.2.2.isClosed,
      TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mp hHam]
    exact TauCeti.mextDeriv_mextDeriv_ofFunction (((((p2L 0).contDiff.pow 2).add
      ((p2L 1).contDiff.pow 2)).add (contDiff_const.mul (hV.comp contDiff_fst))).contMDiff.of_le
      (by simp))

/-! ### Erratum 2 (eq. `(3.16)` typo) and concrete Gaussian non-Darboux Bianchi witness -/

/-- Printed reduced Hamiltonian $H_t^{\mathrm{printed}}(q, p) = p_1^2 + p_2^2 +
e^{4t} V(p_1, p_2)$ of eq. `(3.16)` (`main.tex` line 438). -/
noncomputable def bianchiPrintedReducedHamiltonian (V : (Fin 2 → ℝ) → ℝ) (t : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (z.2 0) ^ 2 + (z.2 1) ^ 2 + Real.exp (4 * t) * V z.2

/-- Erratum 2 (`main.tex` eq. `(3.16)`): whenever $\nabla V \neq 0$,
$H_t^{\mathrm{printed}}(q, p) = p_1^2 + p_2^2 + e^{4t} V(p_1, p_2)$ is NOT a Hamiltonian for
`bianchiProjectedVec` under $\omega|_N$. -/
theorem bianchiEq316_printed_counterexample (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) {V : (Fin 2 → ℝ) → ℝ} (hV : ContDiff ℝ ∞ V)
    (hV_pos : ∀ q, 0 < V q) (t : ℝ)
    (hV_nonconst : ∃ q : Fin 2 → ℝ,
      fderiv ℝ V q (Pi.single 0 1) ≠ 0 ∨ fderiv ℝ V q (Pi.single 1 1) ≠ 0) :
    ¬ (bianchiReducedForm f V hf hf0 hV hV_pos).IsHamiltonianVectorField
      (bianchiPrintedReducedHamiltonian V t) (bianchiProjectedVec f V t) := by
  obtain ⟨q, hq⟩ := hV_nonconst
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, fderiv ℝ V q (Pi.single i 1) ≠ 0 :=
    hq.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  intro hHam_bad; let z : R2 × R2 := (q, 0); let eqi : R2 × R2 := (Pi.single i 1, 0)
  have heq : mvfderiv 𝓘(ℝ, R2 × R2) (bianchiReducedHamiltonian V t) z
      ((NormedSpace.fromTangentSpace z).symm eqi) = mvfderiv 𝓘(ℝ, R2 × R2)
      (bianchiPrintedReducedHamiltonian V t) z ((NormedSpace.fromTangentSpace z).symm eqi) :=
    (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp
      (bianchiReducedForm_isHamiltonianVectorField f hf hf0 hV hV_pos t).1 z _).symm.trans
      (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp hHam_bad z _)
  have hbad_d : HasFDerivAt (bianchiPrintedReducedHamiltonian V t)
      (((2 * z.2 0) • p2L 0) + ((2 * z.2 1) • p2L 1) +
        ((Real.exp (4 * t)) • ((fderiv ℝ V z.2).comp (ContinuousLinearMap.snd ℝ R2 R2)) +
          V z.2 • 0)) z :=
    (hasFDerivAt_p2SqSum z).fun_add ((hasFDerivAt_const (Real.exp (4 * t)) z).fun_mul
      ((hV.differentiable (by simp) z.2).hasFDerivAt.comp z
        (ContinuousLinearMap.snd ℝ R2 R2).hasFDerivAt))
  rw [TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply,
    (hasFDerivAt_bianchiReducedHamiltonian hV t z).fderiv, hbad_d.fderiv] at heq
  simp only [add_apply, smul_apply, p2L, projFin2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, z, eqi, mul_zero,
    zero_add, add_zero, map_zero, smul_eq_mul] at heq
  exact mul_ne_zero (Real.exp_ne_zero _) hi heq

/-- Concrete smooth non-Darboux GUP deformation $f(p) = \exp(-\frac{\beta}{2}(p_1^2 + p_2^2))$. -/
noncomputable def bianchiGaussianF (β : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  Real.exp (-(β / 2) * ((p 0) ^ 2 + (p 1) ^ 2))

/-- Smoothness of `bianchiGaussianF β`. -/
theorem contDiff_bianchiGaussianF (β : ℝ) : ContDiff ℝ ∞ (bianchiGaussianF β) :=
  (contDiff_const.mul (((projFin2 0).contDiff.pow 2).add ((projFin2 1).contDiff.pow 2))).exp

/-- Nonvanishing of `bianchiGaussianF β`. -/
theorem bianchiGaussianF_ne_zero (β : ℝ) (p : Fin 2 → ℝ) : bianchiGaussianF β p ≠ 0 :=
  Real.exp_ne_zero _

/-- Concrete smooth positive potential $V(q_1, q_2) = 4 + \sin q_1 + \cos q_2 > 0$. -/
noncomputable def bianchiTrigV (q : Fin 2 → ℝ) : ℝ := 4 + Real.sin (q 0) + Real.cos (q 1)

/-- Smoothness of `bianchiTrigV`. -/
theorem contDiff_bianchiTrigV : ContDiff ℝ ∞ bianchiTrigV :=
  (contDiff_const.add (projFin2 0).contDiff.sin).add (projFin2 1).contDiff.cos

/-- Strict positivity of `bianchiTrigV`. -/
theorem bianchiTrigV_pos (q : Fin 2 → ℝ) : 0 < bianchiTrigV q := by
  dsimp [bianchiTrigV]; linarith [Real.neg_one_le_sin (q 0), Real.neg_one_le_cos (q 1)]

/-- Concrete non-Darboux Gaussian Bianchi witness ($\beta > 0$): exhibits simultaneously
non-closedness of eq. `(3.10)`, symplecticity of `bianchiRepairedTwoForm`, $l \neq 0$,
symplecticity of $\omega|_N$, $\mathcal{L}_{X_t}(\omega|_N) = 0$ with $H_t$, and failure of
eq. `(3.16)`. -/
theorem bianchiGaussian_witness {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    let f := bianchiGaussianF β; let V := bianchiTrigV
    let ωN := bianchiReducedForm f V (contDiff_bianchiGaussianF β) (bianchiGaussianF_ne_zero β)
      contDiff_bianchiTrigV bianchiTrigV_pos
    ¬ (bianchiPrintedTwoForm f (contDiff_bianchiGaussianF β)
        (bianchiGaussianF_ne_zero β)).IsClosed ∧
    (bianchiRepairedTwoForm f (contDiff_bianchiGaussianF β)
        (bianchiGaussianF_ne_zero β)).IsSymplectic ∧
    bianchiClosureL f (![0, 1], ![1, 0]) ≠ 0 ∧ ωN.IsSymplectic ∧
    ωN.IsHamiltonianVectorField (bianchiReducedHamiltonian V t) (bianchiProjectedVec f V t) ∧
    TauCeti.mlieDerivForm (bianchiProjectedVec f V t) ωN.1 = 0 ∧
    ¬ ωN.IsHamiltonianVectorField (bianchiPrintedReducedHamiltonian V t)
      (bianchiProjectedVec f V t) := by
  have hdf (p : R2) : fderiv ℝ (bianchiGaussianF β) p (Pi.single 0 1) =
      -(β * p 0) * bianchiGaussianF β p ∧
      fderiv ℝ (bianchiGaussianF β) p (Pi.single 1 1) = -(β * p 1) * bianchiGaussianF β p := by
    have h : HasFDerivAt (bianchiGaussianF β) _ p := ((hasFDerivAt_const (-(β / 2)) p).fun_mul
      (((projFin2 0).hasFDerivAt.pow 2).fun_add ((projFin2 1).hasFDerivAt.pow 2))).exp
    rw [h.fderiv]; refine ⟨?_, ?_⟩ <;> simp [projFin2, bianchiGaussianF] <;> ring
  have hdV0 : fderiv ℝ bianchiTrigV 0 (Pi.single 0 1) ≠ 0 := by
    have hd : HasFDerivAt bianchiTrigV _ 0 := ((hasFDerivAt_const (4 : ℝ) 0).fun_add
      (projFin2 0).hasFDerivAt.sin).fun_add (projFin2 1).hasFDerivAt.cos
    rw [hd.fderiv]; simp [projFin2]
  refine ⟨bianchiPrintedTwoForm_not_isClosed_of_deriv_ne_zero _ _ _ ⟨![1, 0], Or.inl ?_⟩,
    bianchiRepairedTwoForm_isSymplectic _ _ _, ?_,
    (bianchiReducedForm_eq_gupSmoothTwoForm _ _ _ _ _ _).2.2,
    (bianchiReducedForm_isHamiltonianVectorField _ _ _ _ _ t).1,
    (bianchiReducedForm_isHamiltonianVectorField _ _ _ _ _ t).2.2,
    bianchiEq316_printed_counterexample _ _ _ _ _ t ⟨0, Or.inl hdV0⟩⟩ <;>
    simpa [bianchiClosureL_apply, (hdf ![1, 0]).1, (hdf ![1, 0]).2] using
      mul_ne_zero (neg_ne_zero.mpr (by simpa using hβ.ne')) (bianchiGaussianF_ne_zero β ![1, 0])

end Papers.arxiv_2511_20440

end
