module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Papers.arxiv_2512_19322.CochainEmbedding

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Second Tri-dendriform Cohomology Vanishing for the One-Dimensional Example

Over any commutative ring `R`, this module formalizes Section III, Example 8
(`main__2_.tex` lines 1065–1278) of H. Alhussein, *A New Approach to Defining Cochain Complexes for
Tri-dendriform algebra* (`arXiv:2512.19322v1`), proving that $H^2_{\mathrm{tri}}(B, B) = 0$ for
the 1-dimensional tri-dendriform algebra $B = \mathrm{oneDimExample}\;R$ with coefficients in its
regular bimodule while $Z^2_{\mathrm{tri}}(B, B) = B^2_{\mathrm{tri}}(B, B) \simeq_R R$ has rank
$1$, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.19322».oneDimCochainOneCoord`,
  `Papers.«arxiv-2512.19322».mkOneDimCochainOne`,
  `Papers.«arxiv-2512.19322».oneDimCochainOneEquiv`: scalar parameterization of 1-cochains.
- `Papers.«arxiv-2512.19322».oneDimAlpha`, `Papers.«arxiv-2512.19322».oneDimBeta`,
  `Papers.«arxiv-2512.19322».oneDimGamma`, `Papers.«arxiv-2512.19322».mkOneDimCochainTwo`,
  `Papers.«arxiv-2512.19322».oneDimCochainTwoEquiv`: scalar parameterization of 2-cochains.
- `Papers.«arxiv-2512.19322».oneDimExample_tmul_mul_tmul`,
  `Papers.«arxiv-2512.19322».cochainEmbed_two_oneDimExample_basis`,
  `Papers.«arxiv-2512.19322».hochschildCoboundary_two_cochainEmbed_oneDimExample_basis`,
  `Papers.«arxiv-2512.19322».mem_triCocycles_two_oneDimExample_iff`: Hochschild 2-coboundary
  formula and 2-cocycle condition $\alpha = \beta = -\gamma$ (via
  `hochschildCoboundary_two_cochainEmbed_free_three_generators_eq_zero_iff`).
- `Papers.«arxiv-2512.19322».hochschildCoboundary_one_cochainEmbed_oneDimExample_basis`,
  `Papers.«arxiv-2512.19322».coboundary_one_mkOneDimCochainOne`,
  `Papers.«arxiv-2512.19322».eq_coboundary_mkOneDimCochainOne_of_mem_triCocycles`,
  `Papers.«arxiv-2512.19322».triCoboundaries_two_oneDimExample_eq_triCocycles`,
  `Papers.«arxiv-2512.19322».isZero_triCohomology_two_oneDimExample`: degree-1 comparison,
  $Z^2 = B^2$, and $H^2_{\mathrm{tri}}(B, B) = 0$.
- `Papers.«arxiv-2512.19322».triCocyclesTwoOneDimExampleEquiv`,
  `Papers.«arxiv-2512.19322».nontrivial_triCocycles_two_oneDimExample`,
  `Papers.«arxiv-2512.19322».mkOneDimCochainTwo_one_zero_zero_notMem_triCocycles`: non-vacuity and
  sharpness witnesses.

## Source correspondence

- `main__2_.tex` (`arXiv:2512.19322v1`), Section III, Example 8 (lines 1065–1278): scalar
  coordinates and $\Psi^2 g$ (1072–1078), 4-term $\delta_{\mathrm{HH}}^2(\Psi^2 g)$ (1080–1208),
  cocycle condition $\alpha = \beta = -\gamma$ (1212–1224), and
  $\delta_{\mathrm{HH}}^1(\Psi^1 f)$ comparison giving $H^2(B, B) = 0$ (1226–1278).
-/

public section

namespace Papers.arxiv_2512_19322

open CategoryTheory
open scoped TensorProduct
open RotaBaxter TridendriformAlgebra

/-! ### 1. Scalar coordinate equivalences on `oneDimExample R` -/

section ScalarCoords

variable (R : Type*) [CommRing R]

/-- Scalar coordinate functional extracting the basis coefficient of a degree-1 cochain on
`oneDimExample R` at `oneDimBasisVec R`. -/
def oneDimCochainOneCoord : Cochain R (Fin 1 → R) (Fin 1 → R) 1 →ₗ[R] R where
  toFun f := f default (fun _ ↦ oneDimBasisVec R) 0
  map_add' f₁ f₂ := by simp
  map_smul' c f := by simp

theorem oneDimCochainOneCoord_apply (f : Cochain R (Fin 1 → R) (Fin 1 → R) 1) :
    oneDimCochainOneCoord R f = f default (fun _ ↦ oneDimBasisVec R) 0 := by rfl

/-- Constructor building the degree-1 cochain on `oneDimExample R` corresponding to scalar `c : R`
via `(cochainOneEquiv R _ _).symm (c • LinearMap.id)`. -/
def mkOneDimCochainOne : R →ₗ[R] Cochain R (Fin 1 → R) (Fin 1 → R) 1 :=
  (cochainOneEquiv R (Fin 1 → R) (Fin 1 → R)).symm.toLinearMap ∘ₗ
    LinearMap.toSpanSingleton R ((Fin 1 → R) →ₗ[R] (Fin 1 → R)) LinearMap.id

theorem mkOneDimCochainOne_def :
    mkOneDimCochainOne R =
      (cochainOneEquiv R (Fin 1 → R) (Fin 1 → R)).symm.toLinearMap ∘ₗ
        LinearMap.toSpanSingleton R ((Fin 1 → R) →ₗ[R] (Fin 1 → R)) LinearMap.id := by rfl

@[simp, grind =]
theorem mkOneDimCochainOne_apply (c : R) (I : NonemptyFinset 1) (b : Fin 1 → Fin 1 → R) :
    mkOneDimCochainOne R c I b = c • b 0 := by
  simp [mkOneDimCochainOne_def]

theorem mkOneDimCochainOne_apply_basis (c : R) :
    mkOneDimCochainOne R c default (fun _ ↦ oneDimBasisVec R) = c • oneDimBasisVec R := by
  simp

@[simp, grind =]
theorem oneDimCochainOneCoord_mkOneDimCochainOne (c : R) :
    oneDimCochainOneCoord R (mkOneDimCochainOne R c) = c := by
  rw [oneDimCochainOneCoord_apply, mkOneDimCochainOne_apply_basis,
    smul_oneDimBasisVec_apply_zero]

theorem eq_mkOneDimCochainOne (f : Cochain R (Fin 1 → R) (Fin 1 → R) 1) :
    f = mkOneDimCochainOne R (oneDimCochainOneCoord R f) := by
  funext I; ext b
  obtain rfl : I = default := Subsingleton.elim I default
  have hb : b = fun _ ↦ b 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [hb, mkOneDimCochainOne_apply]
  have hlin : (cochainOneEquiv R (Fin 1 → R) (Fin 1 → R) f) (b 0) =
      b 0 0 • (cochainOneEquiv R (Fin 1 → R) (Fin 1 → R) f) (oneDimBasisVec R) := by
    conv_lhs => rw [eq_smul_oneDimBasisVec R (b 0)]
    rw [map_smul]
  rw [← cochainOneEquiv_apply, hlin, cochainOneEquiv_apply]
  conv_lhs => rw [eq_smul_oneDimBasisVec R (f default (fun _ ↦ oneDimBasisVec R))]
  rw [smul_comm, ← eq_smul_oneDimBasisVec R (b 0)]; rfl

@[simp]
theorem mkOneDimCochainOne_oneDimCochainOneCoord (f : Cochain R (Fin 1 → R) (Fin 1 → R) 1) :
    mkOneDimCochainOne R (oneDimCochainOneCoord R f) = f :=
  (eq_mkOneDimCochainOne R f).symm

/-- Linear equivalence $C^1_{\mathrm{tri}}(B, B) \simeq_R R$ for
$B = \mathrm{oneDimExample}\;R$. -/
def oneDimCochainOneEquiv : Cochain R (Fin 1 → R) (Fin 1 → R) 1 ≃ₗ[R] R where
  __ := oneDimCochainOneCoord R
  invFun := mkOneDimCochainOne R
  left_inv f := mkOneDimCochainOne_oneDimCochainOneCoord R f
  right_inv c := oneDimCochainOneCoord_mkOneDimCochainOne R c

@[simp] theorem oneDimCochainOneEquiv_apply (f : Cochain R (Fin 1 → R) (Fin 1 → R) 1) :
    oneDimCochainOneEquiv R f = oneDimCochainOneCoord R f := by rfl

@[simp] theorem oneDimCochainOneEquiv_symm_apply (c : R) :
    (oneDimCochainOneEquiv R).symm c = mkOneDimCochainOne R c := by rfl

private def oneDimCochainTwoCoord (K : NonemptyFinset 2) :
    Cochain R (Fin 1 → R) (Fin 1 → R) 2 →ₗ[R] R where
  toFun g := g K ![oneDimBasisVec R, oneDimBasisVec R] 0
  map_add' g₁ g₂ := by simp
  map_smul' c g := by simp

/-- Scalar extractor $\alpha(g) = g(\{0\}; e, e)_0$ of a degree-2 cochain on `oneDimExample R`. -/
def oneDimAlpha : Cochain R (Fin 1 → R) (Fin 1 → R) 2 →ₗ[R] R :=
  oneDimCochainTwoCoord R idxPrec

/-- Scalar extractor $\beta(g) = g(\{1\}; e, e)_0$ of a degree-2 cochain on `oneDimExample R`. -/
def oneDimBeta : Cochain R (Fin 1 → R) (Fin 1 → R) 2 →ₗ[R] R :=
  oneDimCochainTwoCoord R idxSucc

/-- Scalar extractor $\gamma(g) = g(\{0, 1\}; e, e)_0$ of a degree-2 cochain on
`oneDimExample R`. -/
def oneDimGamma : Cochain R (Fin 1 → R) (Fin 1 → R) 2 →ₗ[R] R :=
  oneDimCochainTwoCoord R idxDot

theorem oneDimAlpha_apply (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    oneDimAlpha R g = g idxPrec ![oneDimBasisVec R, oneDimBasisVec R] 0 := by rfl

theorem oneDimBeta_apply (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    oneDimBeta R g = g idxSucc ![oneDimBasisVec R, oneDimBasisVec R] 0 := by rfl

theorem oneDimGamma_apply (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    oneDimGamma R g = g idxDot ![oneDimBasisVec R, oneDimBasisVec R] 0 := by rfl

/-- Constructor building the degree-2 cochain on `oneDimExample R` with scalar components
$(\alpha, \beta, \gamma)$ at `idxPrec`, `idxSucc`, and `idxDot`. -/
def mkOneDimCochainTwo (α β γ : R) : Cochain R (Fin 1 → R) (Fin 1 → R) 2 :=
  fun K ↦
    if K = idxPrec then α • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R)
    else if K = idxSucc then β • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R)
    else γ • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R)

theorem mkOneDimCochainTwo_def (α β γ : R) :
    mkOneDimCochainTwo R α β γ =
      fun K ↦
        if K = idxPrec then α • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R)
        else if K = idxSucc then β • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R)
        else γ • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R) := by rfl

@[simp, grind =] theorem mkOneDimCochainTwo_idxPrec (α β γ : R) :
    mkOneDimCochainTwo R α β γ idxPrec =
      α • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R) := by
  simp [mkOneDimCochainTwo_def]

@[simp, grind =] theorem mkOneDimCochainTwo_idxSucc (α β γ : R) :
    mkOneDimCochainTwo R α β γ idxSucc =
      β • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R) := by
  simp [mkOneDimCochainTwo_def, (by decide : idxSucc ≠ idxPrec)]

@[simp, grind =] theorem mkOneDimCochainTwo_idxDot (α β γ : R) :
    mkOneDimCochainTwo R α β γ idxDot =
      γ • MultilinearMap.mkPiAlgebra R (Fin 2) (Fin 1 → R) := by
  simp [mkOneDimCochainTwo_def, (by decide : idxDot ≠ idxPrec), (by decide : idxDot ≠ idxSucc)]

@[simp, grind =] theorem oneDimAlpha_mkOneDimCochainTwo (α β γ : R) :
    oneDimAlpha R (mkOneDimCochainTwo R α β γ) = α := by
  simp [oneDimAlpha_apply, Fin.prod_univ_two]

@[simp, grind =] theorem oneDimBeta_mkOneDimCochainTwo (α β γ : R) :
    oneDimBeta R (mkOneDimCochainTwo R α β γ) = β := by
  simp [oneDimBeta_apply, Fin.prod_univ_two]

@[simp, grind =] theorem oneDimGamma_mkOneDimCochainTwo (α β γ : R) :
    oneDimGamma R (mkOneDimCochainTwo R α β γ) = γ := by
  simp [oneDimGamma_apply, Fin.prod_univ_two]

theorem cochainTwo_idxPrec_basis (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    g idxPrec ![oneDimBasisVec R, oneDimBasisVec R] = oneDimAlpha R g • oneDimBasisVec R := by
  rw [eq_smul_oneDimBasisVec R (g idxPrec ![oneDimBasisVec R, oneDimBasisVec R]),
    oneDimAlpha_apply]

theorem cochainTwo_idxSucc_basis (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    g idxSucc ![oneDimBasisVec R, oneDimBasisVec R] = oneDimBeta R g • oneDimBasisVec R := by
  rw [eq_smul_oneDimBasisVec R (g idxSucc ![oneDimBasisVec R, oneDimBasisVec R]),
    oneDimBeta_apply]

theorem cochainTwo_idxDot_basis (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    g idxDot ![oneDimBasisVec R, oneDimBasisVec R] = oneDimGamma R g • oneDimBasisVec R := by
  rw [eq_smul_oneDimBasisVec R (g idxDot ![oneDimBasisVec R, oneDimBasisVec R]),
    oneDimGamma_apply]

private lemma nonemptyFinset_two_cases (K : NonemptyFinset 2) :
    K = idxPrec ∨ K = idxSucc ∨ K = idxDot := by
  by_cases h0 : (0 : Fin 2) ∈ K.1 <;> by_cases h1 : (1 : Fin 2) ∈ K.1
  · right; right; apply Subtype.ext; ext x; fin_cases x <;> simp [h0, h1]
  · left; apply Subtype.ext; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; apply Subtype.ext; ext x; fin_cases x <;> simp [h0, h1]
  · exfalso
    obtain ⟨x, hx⟩ := K.2
    fin_cases x
    · exact h0 hx
    · exact h1 hx

private lemma cochainTwo_apply_eq_prod_smul (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2)
    (K : NonemptyFinset 2) (b : Fin 2 → Fin 1 → R) :
    g K b = (b 0 0 * b 1 0) • g K ![oneDimBasisVec R, oneDimBasisVec R] := by
  have hb : b = fun i : Fin 2 ↦ b i 0 • oneDimBasisVec R := funext fun i ↦
    eq_smul_oneDimBasisVec R (b i)
  have he : (fun _ : Fin 2 ↦ oneDimBasisVec R) = ![oneDimBasisVec R, oneDimBasisVec R] := by
    ext i; fin_cases i <;> rfl
  conv_lhs => rw [hb, (g K).map_smul_univ, he, Fin.prod_univ_two]
  simp only [RingHom.id_apply]

theorem eq_mkOneDimCochainTwo (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    g = mkOneDimCochainTwo R (oneDimAlpha R g) (oneDimBeta R g) (oneDimGamma R g) := by
  funext K; ext b i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [cochainTwo_apply_eq_prod_smul R g K b]
  rcases nonemptyFinset_two_cases K with rfl | rfl | rfl <;>
    · simp only [mkOneDimCochainTwo_idxPrec, mkOneDimCochainTwo_idxSucc,
        mkOneDimCochainTwo_idxDot, cochainTwo_idxPrec_basis, cochainTwo_idxSucc_basis,
        cochainTwo_idxDot_basis, smul_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two,
        Pi.smul_apply, smul_eq_mul, oneDimBasisVec_apply_zero, mul_one, Pi.mul_apply]
      ring

@[simp]
theorem mkOneDimCochainTwo_oneDimCoords (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    mkOneDimCochainTwo R (oneDimAlpha R g) (oneDimBeta R g) (oneDimGamma R g) = g :=
  (eq_mkOneDimCochainTwo R g).symm

/-- Linear equivalence $C^2_{\mathrm{tri}}(B, B) \simeq_R R \times R \times R$ for
$B = \mathrm{oneDimExample}\;R$. -/
def oneDimCochainTwoEquiv : Cochain R (Fin 1 → R) (Fin 1 → R) 2 ≃ₗ[R] R × R × R where
  toFun g := (oneDimAlpha R g, oneDimBeta R g, oneDimGamma R g)
  invFun p := mkOneDimCochainTwo R p.1 p.2.1 p.2.2
  map_add' g₁ g₂ := by simp
  map_smul' c g := by simp
  left_inv g := mkOneDimCochainTwo_oneDimCoords R g
  right_inv p := by rcases p with ⟨α, β, γ⟩; simp

@[simp] theorem oneDimCochainTwoEquiv_apply (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    oneDimCochainTwoEquiv R g = (oneDimAlpha R g, oneDimBeta R g, oneDimGamma R g) := by rfl

@[simp] theorem oneDimCochainTwoEquiv_symm_apply (p : R × R × R) :
    (oneDimCochainTwoEquiv R).symm p = mkOneDimCochainTwo R p.1 p.2.1 p.2.2 := by rfl

end ScalarCoords

/-! ### 2. Hochschild 2-coboundary calculation and cocycle characterization -/

section GeneralAlgebra

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Pure-tensor multiplication in `TensorEnvelope C (oneDimExample R)`:
$(a_1 \otimes e) \cdot (a_2 \otimes e) =
(a_1 \ast a_2 + a_2 \ast a_1 - a_1 \bullet a_2) \otimes e$. -/
theorem oneDimExample_tmul_mul_tmul (C : ComTriAlgebra R A) (a₁ a₂ : A) :
    TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R) *
        TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R) =
      TensorEnvelope.tmul C (oneDimExample R)
        (C.star a₁ a₂ + C.star a₂ a₁ - C.bullet a₁ a₂) (oneDimBasisVec R) := by
  rw [TensorEnvelope.tmul_mul_tmul, oneDimExample_prec_basis, oneDimExample_succ_basis,
    oneDimExample_dot_basis]
  simp [sub_eq_add_neg]

/-- Evaluation of $\Psi^2 g$ on pure tensors $(a_1 \otimes e, a_2 \otimes e)$:
$(\Psi^2 g)(a_1 \otimes e, a_2 \otimes e) =
(\alpha(g)\, a_1 \ast a_2 + \beta(g)\, a_2 \ast a_1 + \gamma(g)\, a_1 \bullet a_2) \otimes e$. -/
theorem cochainEmbed_two_oneDimExample_basis (C : ComTriAlgebra R A)
    (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) (a₁ a₂ : A) :
    cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g
        ![TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R),
          TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R)] =
      (oneDimAlpha R g • C.star a₁ a₂ + oneDimBeta R g • C.star a₂ a₁ +
        oneDimGamma R g • C.bullet a₁ a₂) ⊗ₜ[R] oneDimBasisVec R := by
  rw [cochainEmbed_two_tmul, cochainTwo_idxPrec_basis, cochainTwo_idxSucc_basis,
    cochainTwo_idxDot_basis]
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.add_tmul]

private lemma oneDimExample_tensorBimodule_lsmul (C : ComTriAlgebra R A) (a x : A) :
    (tensorBimodule C (Bimodule.regular (oneDimExample R))).lsmul
        (TensorEnvelope.tmul C (oneDimExample R) a (oneDimBasisVec R))
        (x ⊗ₜ[R] oneDimBasisVec R) =
      (C.star a x + C.star x a - C.bullet a x) ⊗ₜ[R] oneDimBasisVec R := by
  rw [tensorBimodule_lsmul_tmul]
  simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul, TensorProduct.add_tmul, sub_eq_add_neg]

private lemma oneDimExample_tensorBimodule_rsmul (C : ComTriAlgebra R A) (x a : A) :
    (tensorBimodule C (Bimodule.regular (oneDimExample R))).rsmul
        (x ⊗ₜ[R] oneDimBasisVec R)
        (TensorEnvelope.tmul C (oneDimExample R) a (oneDimBasisVec R)) =
      (C.star x a + C.star a x - C.bullet x a) ⊗ₜ[R] oneDimBasisVec R := by
  rw [tensorBimodule_rsmul_tmul]
  simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul, TensorProduct.add_tmul, sub_eq_add_neg]

/-- Explicit 3-term formula for $(\delta_{\mathrm{HH}}^2 (\Psi^2 g))(a_1 \otimes e, a_2 \otimes e,
a_3 \otimes e)$ computed term-by-term from the four Hochschild cofaces $T_0 - T_1 + T_2 - T_3$:
$(\beta + \gamma) (a_1 \ast a_2) \ast a_3 \otimes e - (\alpha + \gamma) (a_3 \ast a_2) \ast a_1
\otimes e + (\alpha - \beta) (a_1 \bullet a_3) \ast a_2 \otimes e$. -/
theorem hochschildCoboundary_two_cochainEmbed_oneDimExample_basis (C : ComTriAlgebra R A)
    (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) (a₁ a₂ a₃ : A) :
    ((tensorBimodule C (Bimodule.regular (oneDimExample R))).hochschildCoboundary 2
        (cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g))
        ![TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R),
          TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R),
          TensorEnvelope.tmul C (oneDimExample R) a₃ (oneDimBasisVec R)] =
      ((oneDimBeta R g + oneDimGamma R g) • C.star (C.star a₁ a₂) a₃ -
        (oneDimAlpha R g + oneDimGamma R g) • C.star (C.star a₃ a₂) a₁ +
        (oneDimAlpha R g - oneDimBeta R g) • C.star (C.bullet a₁ a₃) a₂) ⊗ₜ[R]
          oneDimBasisVec R := by
  let M₁ := C.star (C.star a₁ a₂) a₃
  let M₂ := C.star (C.star a₂ a₁) a₃
  let M₃ := C.star (C.star a₃ a₂) a₁
  let M₁₂ := C.star (C.bullet a₁ a₂) a₃
  let M₁₃ := C.star (C.bullet a₁ a₃) a₂
  let M₂₃ := C.star (C.bullet a₂ a₃) a₁
  let M₁₂₃ := C.bullet a₁ (C.bullet a₂ a₃)
  let α := oneDimAlpha R g
  let β := oneDimBeta R g
  let γ := oneDimGamma R g
  have hT₀ :
      (tensorBimodule C (Bimodule.regular (oneDimExample R))).lsmul
          (TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R))
          (cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g
            ![TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R),
              TensorEnvelope.tmul C (oneDimExample R) a₃ (oneDimBasisVec R)]) =
        (α • (M₁ + M₂ - M₁₂) + β • (M₁ + M₃ - M₁₃) + γ • (M₁ + M₂₃ - M₁₂₃)) ⊗ₜ[R]
          oneDimBasisVec R := by
    rw [cochainEmbed_two_oneDimExample_basis]
    simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul,
      oneDimExample_tensorBimodule_lsmul]
    rw [← C.star_star a₁ a₂ a₃, C.star_star_right_comm a₂ a₃ a₁, ← C.bullet_star a₁ a₂ a₃,
      C.star_right_comm a₁ a₃ a₂, ← C.star_star a₁ a₂ a₃, ← C.bullet_star a₁ a₃ a₂,
      C.star_bullet a₁ a₂ a₃, ← C.star_star a₁ a₂ a₃]
  have hT₁ :
      cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g
          ![TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R) *
              TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R),
            TensorEnvelope.tmul C (oneDimExample R) a₃ (oneDimBasisVec R)] =
        (α • (M₁ + M₂ - M₁₂) + β • M₃ + γ • (M₁₃ + M₂₃ - M₁₂₃)) ⊗ₜ[R] oneDimBasisVec R := by
    rw [oneDimExample_tmul_mul_tmul, cochainEmbed_two_oneDimExample_basis]
    have h2 : C.star a₃ (C.star a₁ a₂ + C.star a₂ a₁ - C.bullet a₁ a₂) = M₃ := by
      simp only [map_sub, map_add, C.star_bullet a₃ a₁ a₂, C.star_right_comm a₃ a₁ a₂,
        ← C.star_star a₃ a₂ a₁, M₃]; abel
    rw [h2]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      C.bullet_star_left a₁ a₂ a₃, C.bullet_star_left a₂ a₁ a₃, C.bullet_assoc a₁ a₂ a₃]; rfl
  have hT₂ :
      cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g
          ![TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R),
            TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R) *
              TensorEnvelope.tmul C (oneDimExample R) a₃ (oneDimBasisVec R)] =
        (α • M₁ + β • (M₂ + M₃ - M₂₃) + γ • (M₁₂ + M₁₃ - M₁₂₃)) ⊗ₜ[R] oneDimBasisVec R := by
    rw [oneDimExample_tmul_mul_tmul, cochainEmbed_two_oneDimExample_basis]
    have h1 : C.star a₁ (C.star a₂ a₃ + C.star a₃ a₂ - C.bullet a₂ a₃) = M₁ := by
      simp only [map_sub, map_add, C.star_bullet a₁ a₂ a₃, C.star_right_comm a₁ a₃ a₂,
        ← C.star_star a₁ a₂ a₃, M₁]; abel
    rw [h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      C.star_star_right_comm a₂ a₃ a₁, ← C.bullet_star a₁ a₂ a₃, ← C.bullet_star a₁ a₃ a₂]; rfl
  have hT₃ :
      (tensorBimodule C (Bimodule.regular (oneDimExample R))).rsmul
          (cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g
            ![TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R),
              TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R)])
          (TensorEnvelope.tmul C (oneDimExample R) a₃ (oneDimBasisVec R)) =
        (α • (M₁ + M₃ - M₁₃) + β • (M₂ + M₃ - M₂₃) + γ • (M₁₂ + M₃ - M₁₂₃)) ⊗ₜ[R]
          oneDimBasisVec R := by
    rw [cochainEmbed_two_oneDimExample_basis]
    simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, oneDimExample_tensorBimodule_rsmul]
    rw [C.star_right_comm a₃ a₁ a₂, ← C.star_star a₃ a₂ a₁, C.bullet_star_left a₁ a₂ a₃,
      C.bullet_star_left a₂ a₁ a₃, C.star_bullet a₃ a₁ a₂, C.star_right_comm a₃ a₁ a₂,
      ← C.star_star a₃ a₂ a₁, C.bullet_assoc a₁ a₂ a₃]
  rw [(tensorBimodule C (Bimodule.regular (oneDimExample R))).hochschildCoboundary_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [hT₀, hT₁, hT₂, hT₃]
  simp only [← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]
  congr 1; module

private lemma hochschildCoboundary_two_cochainEmbed_eq_zero_of_rel (C : ComTriAlgebra R A)
    {g : Cochain R (Fin 1 → R) (Fin 1 → R) 2}
    (hrel : oneDimAlpha R g = oneDimBeta R g ∧ oneDimGamma R g = -oneDimAlpha R g) :
    (tensorBimodule C (Bimodule.regular (oneDimExample R))).hochschildCoboundary 2
        (cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g) = 0 := by
  apply multilinearMap_tensorEnvelope_ext
  intro a b
  have hb : (fun i : Fin 3 ↦ TensorEnvelope.tmul C (oneDimExample R) (a i) (b i)) =
      ![TensorEnvelope.tmul C (oneDimExample R) (b 0 0 • a 0) (oneDimBasisVec R),
        TensorEnvelope.tmul C (oneDimExample R) (b 1 0 • a 1) (oneDimBasisVec R),
        TensorEnvelope.tmul C (oneDimExample R) (b 2 0 • a 2) (oneDimBasisVec R)] := by
    ext i
    have hi : TensorEnvelope.tmul C (oneDimExample R) (a i) (b i) =
        TensorEnvelope.tmul C (oneDimExample R) (b i 0 • a i) (oneDimBasisVec R) := by
      conv_lhs => rw [eq_smul_oneDimBasisVec R (b i), map_smul]
      rw [map_smul, LinearMap.smul_apply]
    fin_cases i <;> exact hi
  rw [hb, hochschildCoboundary_two_cochainEmbed_oneDimExample_basis]
  simp [← hrel.1, hrel.2]

end GeneralAlgebra

section FreeThree

private def monomialZeroOneTwo : ComTriMonomial (Fin 3) :=
  ((ComTriMonomial.ofGen 0).star (ComTriMonomial.ofGen 1)).star (ComTriMonomial.ofGen 2)

private def monomialTwoOneZero : ComTriMonomial (Fin 3) :=
  ((ComTriMonomial.ofGen 2).star (ComTriMonomial.ofGen 1)).star (ComTriMonomial.ofGen 0)

private def monomialZeroTwoOne : ComTriMonomial (Fin 3) :=
  ((ComTriMonomial.ofGen 0).bullet (ComTriMonomial.ofGen 2)).star (ComTriMonomial.ofGen 1)

private lemma monomialZeroOneTwo_ne_twoOneZero :
    monomialZeroOneTwo ≠ monomialTwoOneZero := fun h ↦ by
  have hh := congrArg (fun m : ComTriMonomial (Fin 3) ↦ (0 : Fin 3) ∈ m.head) h
  simp [monomialZeroOneTwo, monomialTwoOneZero] at hh

private lemma monomialZeroOneTwo_ne_zeroTwoOne :
    monomialZeroOneTwo ≠ monomialZeroTwoOne := fun h ↦ by
  have hh := congrArg (fun m : ComTriMonomial (Fin 3) ↦ Multiset.card m.head) h
  simp [monomialZeroOneTwo, monomialZeroTwoOne] at hh

private lemma monomialTwoOneZero_ne_zeroTwoOne :
    monomialTwoOneZero ≠ monomialZeroTwoOne := fun h ↦ by
  have hh := congrArg (fun m : ComTriMonomial (Fin 3) ↦ Multiset.card m.head) h
  simp [monomialTwoOneZero, monomialZeroTwoOne] at hh

private noncomputable def extractFreeThreeCoeff (R : Type*) [CommRing R]
    (m : ComTriMonomial (Fin 3)) : (FreeComTriAlgebra R (Fin 3) ⊗[R] (Fin 1 → R)) →ₗ[R] R :=
  LinearMap.proj (0 : Fin 1) ∘ₗ (TensorProduct.lid R (Fin 1 → R)).toLinearMap ∘ₗ
    TensorProduct.map (FreeComTriAlgebra.coord m) LinearMap.id

@[simp] private lemma extractFreeThreeCoeff_tmul (R : Type*) [CommRing R]
    (m : ComTriMonomial (Fin 3)) (u : FreeComTriAlgebra R (Fin 3)) :
    extractFreeThreeCoeff R m (u ⊗ₜ[R] oneDimBasisVec R) = FreeComTriAlgebra.coord m u := by
  simp [extractFreeThreeCoeff]

/-- On `FreeComTriAlgebra R (Fin 3)`, vanishing of $\delta_{\mathrm{HH}}^2(\Psi^2 g)$ on
$(x_1 \otimes e, x_2 \otimes e, x_3 \otimes e)$ is equivalent to $\alpha(g) = \beta(g)$ and
$\gamma(g) = -\alpha(g)$. -/
theorem hochschildCoboundary_two_cochainEmbed_free_three_generators_eq_zero_iff
    {R : Type*} [CommRing R] (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    ((tensorBimodule (FreeComTriAlgebra.comTriAlgebra R (Fin 3))
          (Bimodule.regular (oneDimExample R))).hochschildCoboundary 2
        (cochainEmbed (FreeComTriAlgebra.comTriAlgebra R (Fin 3)) (T := oneDimExample R)
          (Fin 1 → R) 2 g))
        ![TensorEnvelope.tmul (FreeComTriAlgebra.comTriAlgebra R (Fin 3)) (oneDimExample R)
            (FreeComTriAlgebra.ι R 0) (oneDimBasisVec R),
          TensorEnvelope.tmul (FreeComTriAlgebra.comTriAlgebra R (Fin 3)) (oneDimExample R)
            (FreeComTriAlgebra.ι R 1) (oneDimBasisVec R),
          TensorEnvelope.tmul (FreeComTriAlgebra.comTriAlgebra R (Fin 3)) (oneDimExample R)
            (FreeComTriAlgebra.ι R 2) (oneDimBasisVec R)] = 0 ↔
      oneDimAlpha R g = oneDimBeta R g ∧ oneDimGamma R g = -oneDimAlpha R g := by
  rw [hochschildCoboundary_two_cochainEmbed_oneDimExample_basis]
  have hm₁ : (FreeComTriAlgebra.comTriAlgebra R (Fin 3)).star
      ((FreeComTriAlgebra.comTriAlgebra R (Fin 3)).star (FreeComTriAlgebra.ι R 0)
        (FreeComTriAlgebra.ι R 1)) (FreeComTriAlgebra.ι R 2) =
      FreeComTriAlgebra.single monomialZeroOneTwo 1 := by
    simp only [FreeComTriAlgebra.ι_def, FreeComTriAlgebra.star_single_single, mul_one,
      monomialZeroOneTwo]
  have hm₂ : (FreeComTriAlgebra.comTriAlgebra R (Fin 3)).star
      ((FreeComTriAlgebra.comTriAlgebra R (Fin 3)).star (FreeComTriAlgebra.ι R 2)
        (FreeComTriAlgebra.ι R 1)) (FreeComTriAlgebra.ι R 0) =
      FreeComTriAlgebra.single monomialTwoOneZero 1 := by
    simp only [FreeComTriAlgebra.ι_def, FreeComTriAlgebra.star_single_single, mul_one,
      monomialTwoOneZero]
  have hm₃ : (FreeComTriAlgebra.comTriAlgebra R (Fin 3)).star
      ((FreeComTriAlgebra.comTriAlgebra R (Fin 3)).bullet (FreeComTriAlgebra.ι R 0)
        (FreeComTriAlgebra.ι R 2)) (FreeComTriAlgebra.ι R 1) =
      FreeComTriAlgebra.single monomialZeroTwoOne 1 := by
    simp only [FreeComTriAlgebra.ι_def, FreeComTriAlgebra.bullet_single_single,
      FreeComTriAlgebra.star_single_single, mul_one, monomialZeroTwoOne]
  rw [hm₁, hm₂, hm₃]
  constructor
  · intro h
    have h2 := congrArg (extractFreeThreeCoeff R monomialTwoOneZero) h
    have h3 := congrArg (extractFreeThreeCoeff R monomialZeroTwoOne) h
    simp only [extractFreeThreeCoeff_tmul, map_zero, map_add, map_sub, map_smul, smul_eq_mul,
      FreeComTriAlgebra.coord_single_same,
      FreeComTriAlgebra.coord_single_of_ne monomialZeroOneTwo_ne_twoOneZero.symm,
      FreeComTriAlgebra.coord_single_of_ne monomialTwoOneZero_ne_zeroTwoOne,
      FreeComTriAlgebra.coord_single_of_ne monomialZeroOneTwo_ne_zeroTwoOne.symm,
      FreeComTriAlgebra.coord_single_of_ne monomialTwoOneZero_ne_zeroTwoOne.symm,
      mul_zero, mul_one, zero_sub, add_zero, neg_zero, zero_add, neg_eq_zero,
      sub_eq_zero] at h2 h3
    exact ⟨h3, eq_neg_of_add_eq_zero_right h2⟩
  · rintro ⟨hαβ, hγα⟩; simp [← hαβ, hγα]

/-- Over `FreeComTriAlgebra R (Fin 3)`, `cochainEmbed` maps `g` into Hochschild 2-cocycles if and
only if $\alpha(g) = \beta(g)$ and $\gamma(g) = -\alpha(g)$. -/
theorem cochainEmbed_free_three_mem_hochschildCocycles_two_iff
    {R : Type*} [CommRing R] (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    cochainEmbed (FreeComTriAlgebra.comTriAlgebra R (Fin 3)) (T := oneDimExample R)
          (Fin 1 → R) 2 g ∈
        (tensorBimodule (FreeComTriAlgebra.comTriAlgebra R (Fin 3))
          (Bimodule.regular (oneDimExample R))).hochschildCocycles 2 ↔
      oneDimAlpha R g = oneDimBeta R g ∧ oneDimGamma R g = -oneDimAlpha R g := by
  rw [(tensorBimodule (FreeComTriAlgebra.comTriAlgebra R (Fin 3))
    (Bimodule.regular (oneDimExample R))).mem_hochschildCocycles_iff]
  constructor
  · intro h
    rw [← hochschildCoboundary_two_cochainEmbed_free_three_generators_eq_zero_iff (R := R) g, h]
    rfl
  · intro hrel
    exact hochschildCoboundary_two_cochainEmbed_eq_zero_of_rel
      (FreeComTriAlgebra.comTriAlgebra R (Fin 3)) hrel

/-- Characterization of degree-2 tri-dendriform cocycles on `oneDimExample R`:
$g \in Z^2_{\mathrm{tri}}(B, B) \iff \alpha(g) = \beta(g) \land \gamma(g) = -\alpha(g)$. -/
theorem mem_triCocycles_two_oneDimExample_iff (R : Type*) [CommRing R]
    (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) :
    g ∈ triCocycles (Bimodule.regular (oneDimExample R)) 2 ↔
      oneDimAlpha R g = oneDimBeta R g ∧ oneDimGamma R g = -oneDimAlpha R g := by
  constructor
  · intro hg
    exact (cochainEmbed_free_three_mem_hochschildCocycles_two_iff g).mp
      (cochainEmbed_mem_hochschildCocycles (FreeComTriAlgebra.comTriAlgebra R (Fin 3))
        (Bimodule.regular (oneDimExample R)) hg)
  · intro hrel
    rw [mem_triCocycles_iff]
    let C₃ := FreeComTriAlgebra.comTriAlgebra R (Fin 3)
    apply cochainEmbed_free_injective (R := R) (X := Fin 3)
      (T := oneDimExample R) (N := Fin 1 → R) 3
    rw [← hochschildCoboundary_cochainEmbed C₃ (Bimodule.regular (oneDimExample R)) 2 g,
      hochschildCoboundary_two_cochainEmbed_eq_zero_of_rel C₃ hrel, map_zero]

/-- On every 2-cocycle $g \in Z^2_{\mathrm{tri}}(B, B)$, the Hochschild image simplifies to
$(\Psi^2 g)(a_1 \otimes e, a_2 \otimes e) =
\alpha(g)(a_1 \ast a_2 + a_2 \ast a_1 - a_1 \bullet a_2) \otimes e$. -/
theorem cochainEmbed_two_oneDimExample_basis_of_mem_triCocycles
    {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (C : ComTriAlgebra R A)
    {g : Cochain R (Fin 1 → R) (Fin 1 → R) 2}
    (hg : g ∈ triCocycles (Bimodule.regular (oneDimExample R)) 2) (a₁ a₂ : A) :
    cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 2 g
        ![TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R),
          TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R)] =
      (oneDimAlpha R g • (C.star a₁ a₂ + C.star a₂ a₁ - C.bullet a₁ a₂)) ⊗ₜ[R]
        oneDimBasisVec R := by
  obtain ⟨hαβ, hγα⟩ := (mem_triCocycles_two_oneDimExample_iff R g).mp hg
  rw [cochainEmbed_two_oneDimExample_basis, ← hαβ, hγα]
  congr 1; module

end FreeThree

/-! ### 3. Degree-1 coboundary comparison, `H²(B, B) = 0`, and non-vacuity -/

section SecondCohomologyVanishing

/-- Degree-1 Hochschild coboundary of $\Psi^1(f_c)$ on pure tensors
$(a_1 \otimes e, a_2 \otimes e)$:
$(\delta_{\mathrm{HH}}^1 (\Psi^1 f_c))(a_1 \otimes e, a_2 \otimes e) =
c (a_1 \ast a_2 + a_2 \ast a_1 - a_1 \bullet a_2) \otimes e$. -/
theorem hochschildCoboundary_one_cochainEmbed_oneDimExample_basis
    {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (C : ComTriAlgebra R A) (c : R) (a₁ a₂ : A) :
    ((tensorBimodule C (Bimodule.regular (oneDimExample R))).hochschildCoboundary 1
        (cochainEmbed C (T := oneDimExample R) (Fin 1 → R) 1 (mkOneDimCochainOne R c)))
        ![TensorEnvelope.tmul C (oneDimExample R) a₁ (oneDimBasisVec R),
          TensorEnvelope.tmul C (oneDimExample R) a₂ (oneDimBasisVec R)] =
      (c • (C.star a₁ a₂ + C.star a₂ a₁ - C.bullet a₁ a₂)) ⊗ₜ[R] oneDimBasisVec R := by
  rw [(tensorBimodule C (Bimodule.regular (oneDimExample R))).hochschildCoboundary_one_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cochainEmbed_one_tmul,
    mkOneDimCochainOne_apply_basis]
  rw [oneDimExample_tmul_mul_tmul, cochainEmbed_one_tmul, mkOneDimCochainOne_apply_basis]
  simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply,
    oneDimExample_tensorBimodule_lsmul, oneDimExample_tensorBimodule_rsmul,
    TensorProduct.smul_tmul']
  simp only [smul_add, smul_sub, sub_add_cancel]

/-- Explicit degree-1 tri-dendriform coboundary on `oneDimExample R`:
$\delta_{\mathrm{tri}}^1(f_c) = \mathrm{mkOneDimCochainTwo}\;R\;c\;c\;(-c)$. -/
theorem coboundary_one_mkOneDimCochainOne (R : Type*) [CommRing R] (c : R) :
    coboundary (Bimodule.regular (oneDimExample R)) 1 (mkOneDimCochainOne R c) =
      mkOneDimCochainTwo R c c (-c) := by
  let d := coboundary (Bimodule.regular (oneDimExample R)) 1 (mkOneDimCochainOne R c)
  have hα : oneDimAlpha R d = c := by
    rw [oneDimAlpha_apply]; dsimp only [d]; rw [coboundary_one_idxPrec]; simp
  have hβ : oneDimBeta R d = c := by
    rw [oneDimBeta_apply]; dsimp only [d]; rw [coboundary_one_idxSucc]; simp
  have hγ : oneDimGamma R d = -c := by
    rw [oneDimGamma_apply]; dsimp only [d]; rw [coboundary_one_idxDot]
    simp [Bimodule.regular_ldot, Bimodule.regular_rdot, mkOneDimCochainOne_apply]
  change d = mkOneDimCochainTwo R c c (-c)
  rw [eq_mkOneDimCochainTwo R d, hα, hβ, hγ]

/-- Every degree-2 tri-dendriform cocycle $g \in Z^2_{\mathrm{tri}}(B, B)$ is the coboundary of
$f_{\alpha(g)}$, proved by comparing $\Psi^2(\delta_{\mathrm{tri}}^1 f_{\alpha(g)}) =
\delta_{\mathrm{HH}}^1(\Psi^1 f_{\alpha(g)})$ with $\Psi^2 g$ on `FreeComTriAlgebra R (Fin 3)`
and applying `cochainEmbed_free_injective_of_embedding`. -/
theorem eq_coboundary_mkOneDimCochainOne_of_mem_triCocycles {R : Type*} [CommRing R]
    {g : Cochain R (Fin 1 → R) (Fin 1 → R) 2}
    (hg : g ∈ triCocycles (Bimodule.regular (oneDimExample R)) 2) :
    coboundary (Bimodule.regular (oneDimExample R)) 1
        (mkOneDimCochainOne R (oneDimAlpha R g)) = g := by
  let C₃ := FreeComTriAlgebra.comTriAlgebra R (Fin 3)
  apply cochainEmbed_free_injective_of_embedding (R := R) (X := Fin 3)
    (T := oneDimExample R) (N := Fin 1 → R) ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  rw [← hochschildCoboundary_cochainEmbed C₃ (Bimodule.regular (oneDimExample R)) 1]
  apply multilinearMap_tensorEnvelope_ext
  intro a b
  have hb : (fun i : Fin 2 ↦ TensorEnvelope.tmul C₃ (oneDimExample R) (a i) (b i)) =
      ![TensorEnvelope.tmul C₃ (oneDimExample R) (b 0 0 • a 0) (oneDimBasisVec R),
        TensorEnvelope.tmul C₃ (oneDimExample R) (b 1 0 • a 1) (oneDimBasisVec R)] := by
    ext i
    have hi : TensorEnvelope.tmul C₃ (oneDimExample R) (a i) (b i) =
        TensorEnvelope.tmul C₃ (oneDimExample R) (b i 0 • a i) (oneDimBasisVec R) := by
      conv_lhs => rw [eq_smul_oneDimBasisVec R (b i), map_smul]
      rw [map_smul, LinearMap.smul_apply]
    fin_cases i <;> exact hi
  rw [hb, hochschildCoboundary_one_cochainEmbed_oneDimExample_basis,
    cochainEmbed_two_oneDimExample_basis_of_mem_triCocycles C₃ hg]

/-- Equality of degree-2 coboundaries and cocycles on `oneDimExample R`:
$B^2_{\mathrm{tri}}(B, B) = Z^2_{\mathrm{tri}}(B, B)$. -/
theorem triCoboundaries_two_oneDimExample_eq_triCocycles (R : Type*) [CommRing R] :
    triCoboundaries (Bimodule.regular (oneDimExample R)) 2 =
      triCocycles (Bimodule.regular (oneDimExample R)) 2 :=
  le_antisymm (triCoboundaries_le_triCocycles _ 2) fun _ hg ↦
    (mem_triCoboundaries_succ_iff _).mpr
      ⟨_, eq_coboundary_mkOneDimCochainOne_of_mem_triCocycles hg⟩

/-- Every degree-2 tri-dendriform cocycle on `oneDimExample R` represents the zero cohomology
class in $H^2_{\mathrm{tri}}(B, B)$. -/
@[simp]
theorem triCohomologyMk_two_oneDimExample_eq_zero (R : Type*) [CommRing R]
    (g : triCocycles (Bimodule.regular (oneDimExample R)) 2) :
    triCohomologyMk (Bimodule.regular (oneDimExample R)) 2 g = 0 := by
  rw [triCohomologyMk_eq_zero_iff, triCoboundaries_two_oneDimExample_eq_triCocycles]
  exact g.2

/-- The second tri-dendriform cohomology module $H^2_{\mathrm{tri}}(B, B)$ of `oneDimExample R`
is a subsingleton. -/
scoped instance instSubsingletonTriCohomologyTwoOneDimExample (R : Type*) [CommRing R] :
    Subsingleton (triCohomology (Bimodule.regular (oneDimExample R)) 2) where
  allEq x y := by
    obtain ⟨gx, rfl⟩ := triCohomologyMk_surjective (Bimodule.regular (oneDimExample R)) 2 x
    obtain ⟨gy, rfl⟩ := triCohomologyMk_surjective (Bimodule.regular (oneDimExample R)) 2 y
    simp

/-- Vanishing of the second tri-dendriform cohomology of `oneDimExample R` (Example 8):
$H^2_{\mathrm{tri}}(B, B) = 0$. -/
theorem isZero_triCohomology_two_oneDimExample (R : Type*) [CommRing R] :
    Limits.IsZero (triCohomology (Bimodule.regular (oneDimExample R)) 2) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext x
  exact (instSubsingletonTriCohomologyTwoOneDimExample R).allEq _ _

/-- Linear equivalence $Z^2_{\mathrm{tri}}(B, B) \simeq_R R$, showing that the cocycle submodule
is genuinely rank $1$ even though $H^2_{\mathrm{tri}}(B, B) = 0$. -/
def triCocyclesTwoOneDimExampleEquiv (R : Type*) [CommRing R] :
    triCocycles (Bimodule.regular (oneDimExample R)) 2 ≃ₗ[R] R where
  toFun g := oneDimAlpha R (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2)
  invFun c := ⟨mkOneDimCochainTwo R c c (-c),
    (mem_triCocycles_two_oneDimExample_iff R _).mpr ⟨by simp, by simp⟩⟩
  map_add' g₁ g₂ := by simp
  map_smul' c g := by simp
  left_inv g := by
    ext1
    obtain ⟨hαβ, hγα⟩ := (mem_triCocycles_two_oneDimExample_iff R (g : Cochain R _ _ 2)).mp g.2
    calc
      mkOneDimCochainTwo R (oneDimAlpha R (g : Cochain R _ _ 2))
          (oneDimAlpha R (g : Cochain R _ _ 2)) (-oneDimAlpha R (g : Cochain R _ _ 2))
        = mkOneDimCochainTwo R (oneDimAlpha R g) (oneDimBeta R g) (oneDimGamma R g) := by
            rw [← hαβ, hγα]
      _ = (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) := mkOneDimCochainTwo_oneDimCoords R g
  right_inv c := by simp

@[simp] theorem triCocyclesTwoOneDimExampleEquiv_apply (R : Type*) [CommRing R]
    (g : triCocycles (Bimodule.regular (oneDimExample R)) 2) :
    triCocyclesTwoOneDimExampleEquiv R g =
      oneDimAlpha R (g : Cochain R (Fin 1 → R) (Fin 1 → R) 2) := by rfl

@[simp] theorem triCocyclesTwoOneDimExampleEquiv_symm_apply_coe (R : Type*) [CommRing R] (c : R) :
    ((triCocyclesTwoOneDimExampleEquiv R).symm c : Cochain R (Fin 1 → R) (Fin 1 → R) 2) =
      mkOneDimCochainTwo R c c (-c) := by rfl

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, $Z^2_{\mathrm{tri}}(B, B)$ is
nontrivial (isomorphic to $R$). -/
theorem nontrivial_triCocycles_two_oneDimExample (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (triCocycles (Bimodule.regular (oneDimExample R)) 2) :=
  (triCocyclesTwoOneDimExampleEquiv R).toEquiv.nontrivial

/-- Sharpness witness: over any nontrivial commutative ring `R`, the degree-2 cochain with
coordinates $(1, 0, 0)$ is not a tri-dendriform 2-cocycle ($\delta_{\mathrm{tri}}^2 \ne 0$). -/
theorem mkOneDimCochainTwo_one_zero_zero_notMem_triCocycles (R : Type*) [CommRing R]
    [Nontrivial R] :
    mkOneDimCochainTwo R 1 0 0 ∉ triCocycles (Bimodule.regular (oneDimExample R)) 2 := by
  intro h
  have hrel := (mem_triCocycles_two_oneDimExample_iff R _).mp h
  simp only [oneDimAlpha_mkOneDimCochainTwo, oneDimBeta_mkOneDimCochainTwo] at hrel
  exact one_ne_zero hrel.1

end SecondCohomologyVanishing

end Papers.arxiv_2512_19322
