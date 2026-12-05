module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.ArtinEulerSigma

/-!
# Artin Ihara $L$-Functions, Three-Term Determinant Formula, and Character Expansions

Formalizes §5.3 of Gambheera and Vallières (`arXiv:2508.07373v1`) under
standard Lean axioms over arbitrary characteristic-zero fields $K$ (with algebraic closure assumed
only for character idempotent expansions over $\widehat{G}$):

1. **Definition 5.7**: the Artin Ihara $L$-function $L_V(u) = \sigma_V(\theta_Y(u)) \in
   (K\llbracket u \rrbracket)^\times$ together with $c_V(u) = \sigma_V(\gamma_Y(u))$,
   $h_V(u) = \sigma_V(\eta_Y(u)) \in K[u]$, the factorization $L_V(u)^{-1} = c_V(u) \cdot h_V(u)$,
   and character specializations $L(u, \psi)$, $c(u, \psi)$, and $h(u, \psi)$.
2. **Theorem 5.8**: invariance of $c_V(u)$, $h_V(u)$, and $L_V(u)$ under
   $K[G]$-linear isomorphism of Artin representations.
3. **Theorem 5.9**: explicit Euler-characteristic formula
   $c_V(u) = (1 - u^2)^{-\chi_V(Y)} \in K\llbracket u \rrbracket$ proved unconditionally over any
   characteristic-zero field via the Jacobi matrix exponential identity and Theorem 5.2.
4. **Proposition 5.10 & Corollary 5.11**:
   commutativity of $\sigma_V \circ \det_{K[G][u]} \circ \omega_M$ with
   $\det_{K[u]} \circ \omega_{T_V(M)} \circ T_V$ via Silvester's block determinant theorem, and the
   three-term operator determinant formula $h_V(u) = \det_{K[u]}(\Delta_V(u))$.
5. **Character idempotent expansions (`(5.26)`–`(5.29)`)**: decompositions of $K[G]\llbracket u
   \rrbracket$ and $K[G][u]$ along $\{e_\psi\}_{\psi \in \widehat{G}}$, character expansions of
   $\gamma_Y(u)$, $\eta_Y(u)$, and $\theta_Y(u)$, and polynomiality $\gamma_Y(u) \in K[G][u]$ when
   $G$ acts freely on directed edges and $\chi(Y_G) \le 0$.

Example 5.12 is formalized alongside §5.4 in
`Papers.arxiv_2508_07373.ArtinFormalism`.

## Main declarations

- `artinCFactor`, `artinHPoly`, `artinHSeries`, `iharaLFunction`, `iharaLFunctionUnit`,
  `iharaLFunction_mul_c_mul_h`, `iharaLFunctionUnit_inv_eq`: Artin factors $c_V(u)$, $h_V(u)$, and
  Ihara $L$-function $L_V(u)$ with unit inverse factorization.
- `artinCChar`, `artinHChar`, `iharaLChar`, `iharaLCharUnit`: character specializations for
  $\psi \in \widehat{G}$ and coefficientwise evaluation `@[simp]` lemmas.
- `artinCFactor_congr`, `artinHPoly_congr`, `iharaLFunction_congr`, `dep`: isomorphism invariance
  (Theorem 5.8).
- `oneSubXSqSeriesUnit`, `art_c`, `art_c_powerSeriesPow`, `art_c_char`, `art_c_char_free`: explicit
  formula $c_V(u) = (1 - u^2)^{-\chi_V(Y)}$ (Theorem 5.9).
- `artinTensorEndRingHom`, `artinTensorPolyMap`, `sigmaPolyMap_projectiveDet_omegaPoly`,
  `useful_c_d`, `artinDeltaPoly`, `three_term`: base-change determinant commutativity
  (Proposition 5.10) and three-term determinant formula (Corollary 5.11).
- `powerSeries_eq_sum_charIdem`, `poly_eq_sum_charIdem`, `equivGamma_eq_sum_charIdem`,
  `equivEta_eq_sum_charIdem`, `equivIharaZeta_eq_sum_charIdem`, `equivGammaPoly`,
  `coe_equivGammaPoly`, `exists_poly_coe_eq_equivGamma`: character idempotent expansions and
  polynomiality of $\gamma_Y(u)$.

## Source correspondence

- §5.3, Definition 5.7: `iharaLFunction`, `iharaLFunctionUnit`,
  `artinCFactor`, `artinHPoly`, `artinHSeries`, `coe_artinHPoly`, `iharaLFunction_mul_c_mul_h`,
  `iharaLFunctionUnit_inv_eq`, `iharaLFunction_inv_eq`, `iharaLChar`, `artinCChar`, `artinHChar`.
- Theorem 5.8: `artinCFactor_congr`, `artinHPoly_congr`, `iharaLFunction_congr`,
  `dep`.
- Theorem 5.9: `art_c`, `art_c_powerSeriesPow`, `art_c_char`, `art_c_char_free`.
- Proposition 5.10: `artinTensorPolyMap`,
  `sigmaPolyMap_projectiveDet_omegaPoly`, `useful_c_d`.
- Corollary 5.11: `artinDeltaPoly`, `artinDeltaPoly_eq_artinTensorPolyMap`,
  `three_term`.
- Equations `(5.26)`–`(5.29)` (lines 1521–1530): `powerSeries_eq_sum_charIdem`,
  `poly_eq_sum_charIdem`, `equivGamma_eq_sum_charIdem`, `equivEta_eq_sum_charIdem`,
  `equivIharaZeta_eq_sum_charIdem`, `equivGammaPoly`, `coe_equivGammaPoly`,
  `exists_poly_coe_eq_equivGamma`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Polynomial TensorProduct
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ModulePowerSeries
noncomputable section
open Finset PowerSeries TensorProduct TauCeti TauCeti.SerreGraph

/-! ### §5.3 Definition 5.7: Artin Ihara $L$-Functions and Character Specializations -/

section IharaLFunctionDefs

/-- Artin Euler-characteristic factor `c_V(u) = σ_V(γ_Y(u)) ∈ K⟦u⟧` associated to an Artin
representation `V` of `G`. -/
def artinCFactor (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] : K⟦X⟧ :=
  sigmaMap K G V (equivGamma K G Y)

/-- Unfolding equation for `artinCFactor`. -/
theorem artinCFactor_def (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinCFactor K G Y V = sigmaMap K G V (equivGamma K G Y) := by
  unfold artinCFactor; rfl

@[simp] theorem constantCoeff_artinCFactor (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [Finite Y.V] [Finite Y.E] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    PowerSeries.constantCoeff (artinCFactor K G Y V) = 1 :=
  constantCoeff_sigmaMap_of_eq_one (constantCoeff_equivGamma K G Y)

/-- Complex specialization `c_V(u) ∈ ℂ⟦u⟧` of `artinCFactor`. -/
abbrev artinCFactorC (G : Type*) [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (MonoidAlgebra ℂ G) V] [IsScalarTower ℂ (MonoidAlgebra ℂ G) V] : ℂ⟦X⟧ :=
  artinCFactor ℂ G Y V

/-- Three-term Artin polynomial `h_V(u) = σ_V(η_Y(u)) ∈ K[u]` associated to an Artin
representation `V` of `G`. -/
def artinHPoly (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] : K[X] :=
  sigmaPolyMap K G V (equivEta K G Y)

/-- Unfolding equation for `artinHPoly`. -/
theorem artinHPoly_def (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinHPoly K G Y V = sigmaPolyMap K G V (equivEta K G Y) := by
  unfold artinHPoly; rfl

@[simp] theorem coeff_zero_artinHPoly (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    (artinHPoly K G Y V).coeff 0 = 1 := by
  rw [artinHPoly_def, coeff_zero_sigmaPolyMap, coeff_zero_equivEta, map_one, map_one]

/-- Complex specialization `h_V(u) ∈ ℂ[u]` of `artinHPoly`. -/
abbrev artinHPolyC (G : Type*) [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (MonoidAlgebra ℂ G) V] [IsScalarTower ℂ (MonoidAlgebra ℂ G) V] : ℂ[X] :=
  artinHPoly ℂ G Y V

/-- Power-series image `h_V(u) = σ_V(η_Y(u)) ∈ K⟦u⟧` of `equivEta` under `sigmaMap`. -/
def artinHSeries (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] : K⟦X⟧ :=
  sigmaMap K G V (equivEta K G Y : PowerSeries (MonoidAlgebra K G))

/-- Unfolding equation for `artinHSeries`. -/
theorem artinHSeries_def (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinHSeries K G Y V = sigmaMap K G V (equivEta K G Y : PowerSeries (MonoidAlgebra K G)) := by
  unfold artinHSeries; rfl

/-- Coercing the polynomial `artinHPoly K G Y V` to `K⟦X⟧` recovers `artinHSeries K G Y V`. -/
@[simp] theorem coe_artinHPoly (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    ((artinHPoly K G Y V : K[X]) : K⟦X⟧) = artinHSeries K G Y V := by
  rw [artinHPoly_def, artinHSeries_def, sigmaMap_coe_poly]

@[simp] theorem constantCoeff_artinHSeries (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    PowerSeries.constantCoeff (artinHSeries K G Y V) = 1 := by
  rw [← coe_artinHPoly, Polynomial.constantCoeff_coe, coeff_zero_artinHPoly]

/-- Definition 5.7: the Ihara `L`-function `L_V(u) = σ_V(θ_Y(u)) ∈ K⟦u⟧`
associated to an Artin representation `V` of `G`. -/
def iharaLFunction (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] : K⟦X⟧ :=
  sigmaMap K G V (equivIharaZeta K G Y)

/-- Unfolding equation for `iharaLFunction`. -/
theorem iharaLFunction_def (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    iharaLFunction K G Y V = sigmaMap K G V (equivIharaZeta K G Y) := by
  unfold iharaLFunction; rfl

@[simp] theorem constantCoeff_iharaLFunction (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    PowerSeries.constantCoeff (iharaLFunction K G Y V) = 1 :=
  constantCoeff_sigmaMap_of_eq_one (constantCoeff_equivIharaZeta K G Y)

/-- Complex specialization `L_V(u) ∈ ℂ⟦u⟧` of `iharaLFunction`. -/
abbrev iharaLFunctionC (G : Type*) [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (MonoidAlgebra ℂ G) V] [IsScalarTower ℂ (MonoidAlgebra ℂ G) V] : ℂ⟦X⟧ :=
  iharaLFunction ℂ G Y V

/-- Unit lift `L_V(u) ∈ (K⟦u⟧)ˣ` obtained by applying `Units.map (sigmaMap K G V)` to
`equivIharaZetaUnit K G Y`. -/
def iharaLFunctionUnit (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] : (K⟦X⟧)ˣ :=
  Units.map (sigmaMap K G V) (equivIharaZetaUnit K G Y)

@[simp] theorem val_iharaLFunctionUnit (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    ((iharaLFunctionUnit K G Y V : (K⟦X⟧)ˣ) : K⟦X⟧) = iharaLFunction K G Y V := by
  unfold iharaLFunctionUnit
  rw [Units.coe_map, val_equivIharaZetaUnit, iharaLFunction_def]

/-- Unit inverse identity `L_V(u)⁻¹ = c_V(u) · h_V(u)` in `K⟦u⟧`. -/
theorem iharaLFunctionUnit_inv_eq (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    ((iharaLFunctionUnit K G Y V)⁻¹ : (K⟦X⟧)ˣ).val =
      artinCFactor K G Y V * (artinHPoly K G Y V : K⟦X⟧) := by
  unfold iharaLFunctionUnit
  rw [← map_inv, Units.coe_map, (equivIharaZeta_inv_eq K G Y).1, map_mul,
    ← artinCFactor_def, ← artinHSeries_def, coe_artinHPoly]

/-- Multiplicative factorization `L_V(u) · (c_V(u) · h_V(u)) = 1` in `K⟦u⟧`. -/
theorem iharaLFunction_mul_c_mul_h (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    iharaLFunction K G Y V * (artinCFactor K G Y V * (artinHPoly K G Y V : K⟦X⟧)) = 1 := by
  rw [← val_iharaLFunctionUnit, ← iharaLFunctionUnit_inv_eq]
  exact Units.mul_inv (iharaLFunctionUnit K G Y V)

/-- Bundled unit-inverse and multiplicative factorization identities for `iharaLFunction`. -/
theorem iharaLFunction_inv_eq (K G : Type*) [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    ((iharaLFunctionUnit K G Y V)⁻¹ : (K⟦X⟧)ˣ).val =
      artinCFactor K G Y V * (artinHPoly K G Y V : K⟦X⟧) ∧
    iharaLFunction K G Y V * (artinCFactor K G Y V * (artinHPoly K G Y V : K⟦X⟧)) = 1 :=
  ⟨iharaLFunctionUnit_inv_eq K G Y V, iharaLFunction_mul_c_mul_h K G Y V⟩

/-- Character specialization `c(u, ψ) = c_{K_ψ}(u) ∈ K⟦u⟧` for `ψ : DualChars K G`. -/
def artinCChar (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (ψ : DualChars K G) : K⟦X⟧ :=
  artinCFactor K G Y (CharRep K ψ)

/-- Unfolding equation for `artinCChar`. -/
theorem artinCChar_def (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (ψ : DualChars K G) :
    artinCChar K G Y ψ = artinCFactor K G Y (CharRep K ψ) := by
  unfold artinCChar; rfl

@[simp] theorem artinCChar_eq_map (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (ψ : DualChars K G) :
    artinCChar K G Y ψ = PowerSeries.map (charAlgHom ψ).toRingHom (equivGamma K G Y) := by
  rw [artinCChar_def, artinCFactor_def, sigma_irr_charRep]

/-- Character specialization `h(u, ψ) = h_{K_ψ}(u) ∈ K[u]` for `ψ : DualChars K G`. -/
def artinHChar (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) : K[X] :=
  artinHPoly K G Y (CharRep K ψ)

/-- Unfolding equation for `artinHChar`. -/
theorem artinHChar_def (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) :
    artinHChar K G Y ψ = artinHPoly K G Y (CharRep K ψ) := by
  unfold artinHChar; rfl

@[simp] theorem artinHChar_eq_map (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) :
    artinHChar K G Y ψ = Polynomial.map (charAlgHom ψ).toRingHom (equivEta K G Y) := by
  rw [artinHChar_def, artinHPoly_def, sigmaPolyMap_charRep]

/-- Character specialization `L(u, ψ) = L_{K_ψ}(u) ∈ K⟦u⟧` for `ψ : DualChars K G`. -/
def iharaLChar (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) : K⟦X⟧ :=
  iharaLFunction K G Y (CharRep K ψ)

/-- Unfolding equation for `iharaLChar`. -/
theorem iharaLChar_def (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) :
    iharaLChar K G Y ψ = iharaLFunction K G Y (CharRep K ψ) := by
  unfold iharaLChar; rfl

@[simp] theorem iharaLChar_eq_map (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) :
    iharaLChar K G Y ψ = PowerSeries.map (charAlgHom ψ).toRingHom (equivIharaZeta K G Y) := by
  rw [iharaLChar_def, iharaLFunction_def, sigma_irr_charRep]

/-- Unit lift `L(u, ψ) ∈ (K⟦u⟧)ˣ` for `ψ : DualChars K G`. -/
def iharaLCharUnit (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) : (K⟦X⟧)ˣ :=
  iharaLFunctionUnit K G Y (CharRep K ψ)

@[simp] theorem val_iharaLCharUnit (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) :
    ((iharaLCharUnit K G Y ψ : (K⟦X⟧)ˣ) : K⟦X⟧) = iharaLChar K G Y ψ := by
  unfold iharaLCharUnit
  rw [val_iharaLFunctionUnit, iharaLChar_def]

/-- Character specialization of `L(u, ψ)⁻¹ = c(u, ψ) · h(u, ψ)`. -/
theorem iharaLCharUnit_inv_eq (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E] (ψ : DualChars K G) :
    ((iharaLCharUnit K G Y ψ)⁻¹ : (K⟦X⟧)ˣ).val =
      artinCChar K G Y ψ * (artinHChar K G Y ψ : K⟦X⟧) := by
  unfold iharaLCharUnit
  rw [iharaLFunctionUnit_inv_eq, artinCChar_def, artinHChar_def]

end IharaLFunctionDefs

/-! ### Theorem 5.8: Isomorphism Invariance of $c_V(u)$, $h_V(u)$, and $L_V(u)$ -/

section IsomorphismInvariance

/-- Isomorphism invariance of `artinCFactor` under `K[G]`-linear equivalence. -/
theorem artinCFactor_congr {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    artinCFactor K G Y V₁ = artinCFactor K G Y V₂ := by
  rw [artinCFactor_def, artinCFactor_def, DFunLike.congr_fun (det_up_to_iso e) _]

/-- Isomorphism invariance of `artinHPoly` under `K[G]`-linear equivalence. -/
theorem artinHPoly_congr {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    artinHPoly K G Y V₁ = artinHPoly K G Y V₂ := by
  rw [artinHPoly_def, artinHPoly_def, DFunLike.congr_fun (sigmaPolyMap_congr e) _]

/-- Isomorphism invariance of `artinHSeries` under `K[G]`-linear equivalence. -/
theorem artinHSeries_congr {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    artinHSeries K G Y V₁ = artinHSeries K G Y V₂ := by
  rw [← coe_artinHPoly, ← coe_artinHPoly, artinHPoly_congr Y e]

/-- Isomorphism invariance of `iharaLFunction` under `K[G]`-linear equivalence. -/
theorem iharaLFunction_congr {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    iharaLFunction K G Y V₁ = iharaLFunction K G Y V₂ := by
  rw [iharaLFunction_def, iharaLFunction_def, DFunLike.congr_fun (det_up_to_iso e) _]

/-- Isomorphism invariance of `iharaLFunctionUnit` under `K[G]`-linear equivalence. -/
theorem iharaLFunctionUnit_congr {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    iharaLFunctionUnit K G Y V₁ = iharaLFunctionUnit K G Y V₂ :=
  Units.ext (by simp [iharaLFunction_congr Y e])

/-- Theorem 5.8: isomorphic Artin representations `V₁ ≃ₗ[K[G]] V₂` have identical
`c_V(u)`, `h_V(u)`, and `L_V(u)`. -/
theorem dep {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    artinCFactor K G Y V₁ = artinCFactor K G Y V₂ ∧
      artinHPoly K G Y V₁ = artinHPoly K G Y V₂ ∧
      iharaLFunction K G Y V₁ = iharaLFunction K G Y V₂ :=
  ⟨artinCFactor_congr Y e, artinHPoly_congr Y e, iharaLFunction_congr Y e⟩

/-- Over an algebraically closed field of characteristic zero, any simple `K[G]`-module `V` with
character `ψ` has `c_V(u) = c(u, ψ)`, `h_V(u) = h(u, ψ)`, and `L_V(u) = L(u, ψ)`. -/
theorem dep_simple_eq_char {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [IsSimpleModule (MonoidAlgebra K G) V]
    {ψ : DualChars K G} (hψ : artinCharLin K G V = (charAlgHom ψ).toLinearMap) :
    artinCFactor K G Y V = artinCChar K G Y ψ ∧
      artinHPoly K G Y V = artinHChar K G Y ψ ∧
      iharaLFunction K G Y V = iharaLChar K G Y ψ := by
  obtain ⟨ψ₀, ⟨e₀⟩, _⟩ := existsUnique_charRep_equiv_of_isSimpleModule (K := K) (G := G) V
  have hchar : (charAlgHom ψ).toLinearMap = (charAlgHom ψ₀).toLinearMap := by
    rw [← hψ, artinCharLin_congr K G e₀, artinCharLin_charRep]
  have hψ_eq : ψ = ψ₀ := by
    ext g; simpa using DFunLike.congr_fun hchar (MonoidAlgebra.single g 1)
  subst hψ_eq
  rw [artinCChar_def, artinHChar_def, iharaLChar_def]
  exact dep Y e₀

end IsomorphismInvariance

/-! ### Theorem 5.9: Explicit Formula $c_V(u) = (1 - u^2)^{-\chi_V(Y)}$ -/

section ExplicitCFactor

/-- The unit `1 - X²` in `(R⟦X⟧)ˣ` over any commutative ring `R`. -/
def oneSubXSqSeriesUnit (R : Type*) [CommRing R] : (R⟦X⟧)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp : IsUnit (PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ 2)))).unit

@[simp] theorem val_oneSubXSqSeriesUnit (R : Type*) [CommRing R] :
    ((oneSubXSqSeriesUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 - (PowerSeries.X : R⟦X⟧) ^ 2 :=
  IsUnit.unit_spec _

/-- Over any characteristic-zero field `K`, integer powers of `oneSubXSqSeriesUnit K` agree with
`powerSeriesPow (1 - X²) (z : K)`. -/
theorem powerSeriesPow_one_sub_X_sq_intCast (K : Type*) [Field K] [CharZero K] (z : ℤ) :
    powerSeriesPow (1 - (PowerSeries.X : K⟦X⟧) ^ 2) (z : K) =
      (((oneSubXSqSeriesUnit K) ^ z : (K⟦X⟧)ˣ) : K⟦X⟧) := by
  have h1 : PowerSeries.constantCoeff (1 - (PowerSeries.X : K⟦X⟧) ^ 2) = 1 := by simp
  have hu : powerSeriesPowUnit h1 (1 : K) = oneSubXSqSeriesUnit K :=
    Units.ext (by rw [val_powerSeriesPowUnit, powerSeriesPow_one h1, val_oneSubXSqSeriesUnit])
  rw [← val_powerSeriesPowUnit h1 (z : K), powerSeriesPowUnit_intCast h1 z, hu]

private lemma coeff_repr_psBasis {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι]
    (b : Module.Basis ι R M) (x : ModulePowerSeries R M) (i : ι) (k : ℕ) :
    PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x i) = b.repr (x.coeff k) i := by
  classical
  have hz := congrArg (fun w : ModulePowerSeries R M ↦ (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
    (b.repr (w.coeff k))) ((ModulePowerSeries.basis b).sum_repr x).symm
  have hsum : (∑ j : ι, (ModulePowerSeries.basis b).repr x j • ModulePowerSeries.basis b j).coeff k
      = ∑ j : ι, PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x j) • b j := by
    rw [ModulePowerSeries.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ModulePowerSeries.basis_apply, ModulePowerSeries.coeff_smul,
      Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
    · simp
    · have h2 : pq.2 ≠ 0 :=
        fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
      simp [h2]
  rw [hsum, map_sum, map_sum] at hz
  have hrhs : (∑ j : ι, (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
      (b.repr (PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x j) • b j))) =
      PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x i) := by
    simp_rw [Finsupp.lapply_apply, LinearEquiv.map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  simpa [Finsupp.lapply_apply] using hrhs.symm.trans hz.symm

private lemma toMatrix_omegaPowerSeries_eq {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (F : PowerSeries (Module.End R M)) :
    LinearMap.toMatrix (ModulePowerSeries.basis b) (ModulePowerSeries.basis b)
      (omegaPowerSeries R M F) =
      (matrixPowerSeriesEquiv ι R).symm
        (PowerSeries.map (LinearMap.toMatrixAlgEquiv b).toRingHom F) := by
  ext i j k
  rw [LinearMap.toMatrix_apply, coeff_repr_psBasis, ModulePowerSeries.basis_apply,
    coeff_omegaPowerSeries_apply, Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
  · simp [LinearMap.toMatrixAlgEquiv, LinearMap.toMatrix_apply]
  · have h2 : pq.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
    simp [h2]

/-- Power-series exponentiation form of Theorem 5.9:
`c_V(u) = powerSeriesPow (1 - u²) (-χ_V(Y))` over any characteristic-zero field `K`. -/
theorem art_c_powerSeriesPow (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinCFactor K G Y V =
      powerSeriesPow (1 - (PowerSeries.X : K⟦X⟧) ^ 2) (-(artinEulerChar K G Y V : K)) := by
  classical
  let R := MonoidAlgebra K G
  let d := Module.finrank K V
  let b := Module.finBasis K V
  let φK : R →ₐ[K] Matrix (Fin d) (Fin d) K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (artinRepAlgHom K G V)
  let φQ : R →ₐ[ℚ] Matrix (Fin d) (Fin d) K := φK.restrictScalars ℚ
  let ιQ : K →ₐ[ℚ] Matrix (Fin d) (Fin d) K :=
    (Algebra.ofId K (Matrix (Fin d) (Fin d) K)).restrictScalars ℚ
  let PK : K⟦X⟧ := 1 - (PowerSeries.X : K⟦X⟧) ^ 2
  let PR : R⟦X⟧ := 1 - (PowerSeries.X : R⟦X⟧) ^ 2
  let PM : PowerSeries (Matrix (Fin d) (Fin d) K) :=
    1 - (PowerSeries.X : PowerSeries (Matrix (Fin d) (Fin d) K)) ^ 2
  have hPR1 : PowerSeries.constantCoeff PR = 1 := by simp [PR]
  have hPK1 : PowerSeries.constantCoeff PK = 1 := by simp [PK]
  have hmap_PR : PowerSeries.map φQ.toRingHom PR = PM := by
    simp [PR, PM]
  have hmap_PK : PowerSeries.map ιQ.toRingHom PK = PM := by
    simp [PK, PM]
  have hlog_PM : logPowerSeries (Matrix (Fin d) (Fin d) K) PM =
      PowerSeries.map ιQ.toRingHom (logPowerSeries K PK) := by
    rw [← hmap_PK, ← powerSeriesMapAlgHom_apply ιQ,
      ← algHom_logPowerSeries (powerSeriesMapAlgHom ιQ) hPK1, powerSeriesMapAlgHom_apply]
  let A : Matrix (Fin d) (Fin d) K := φQ (-equivEulerChar K G Y)
  let N : Matrix (Fin d) (Fin d) K⟦X⟧ :=
    Matrix.of fun i j ↦ PowerSeries.C (A i j) * logPowerSeries K PK
  have hN_equiv : matrixPowerSeriesEquiv (Fin d) K N =
      PowerSeries.C A * logPowerSeries (Matrix (Fin d) (Fin d) K) PM := by
    rw [hlog_PM]
    ext k i j
    simp only [coeff_matrixPowerSeriesEquiv_apply, Matrix.of_apply,
      coeff_C_mul, AlgHom.toRingHom_eq_coe, AlgHom.coe_restrictScalars,
      Algebra.toRingHom_ofId, coeff_map, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
      mul_one, Matrix.smul_apply, smul_eq_mul, N, ιQ]
    exact mul_comm _ _
  have hmat : LinearMap.toMatrix (ModulePowerSeries.basis b) (ModulePowerSeries.basis b)
      (omegaPowerSeries K V
        (powerSeriesMapAlgHom (artinRepAlgHom K G V) (equivGamma K G Y))) =
      expMatrixPowerSeries N := by
    rw [toMatrix_omegaPowerSeries_eq, powerSeriesMapAlgHom_apply,
      ← RingHom.comp_apply (PowerSeries.map (LinearMap.toMatrixAlgEquiv b).toRingHom),
      ← PowerSeries.map_comp]
    have hcomp : (LinearMap.toMatrixAlgEquiv b).toRingHom.comp (artinRepAlgHom K G V).toRingHom =
        φQ.toRingHom := rfl
    rw [hcomp, equivGamma_def, map_powerSeriesPow φQ hPR1, hmap_PR]
    change (matrixPowerSeriesEquiv (Fin d) K).symm
      (expPowerSeries (Matrix (Fin d) (Fin d) K)
        (PowerSeries.C A * logPowerSeries (Matrix (Fin d) (Fin d) K) PM)) = _
    rw [← hN_equiv]; rfl
  have hN0 : ∀ i j : Fin d, PowerSeries.constantCoeff (N i j) = 0 := fun i j ↦ by
    simp [N]
  have htrN : Matrix.trace N =
      PowerSeries.C (-(artinEulerChar K G Y V : K)) * logPowerSeries K PK := by
    have htrA : Matrix.trace A = -(artinEulerChar K G Y V : K) := by
      change Matrix.trace (LinearMap.toMatrix b b (artinRepAlgHom K G V (-equivEulerChar K G Y)))
        = _
      rw [← LinearMap.trace_eq_matrix_trace K b, ← artinCharLin_def, map_neg, ← art_eul_char]
    change (∑ i : Fin d, PowerSeries.C (A i i) * logPowerSeries K PK) = _
    rw [← Finset.sum_mul, ← map_sum]
    exact congrArg (fun c ↦ PowerSeries.C c * logPowerSeries K PK) htrA
  rw [artinCFactor_def, sigmaMap_apply, ← LinearMap.det_toMatrix (ModulePowerSeries.basis b),
    hmat, det_expMatrixPowerSeries hN0, htrN, ← powerSeriesPow_def]

/-- Theorem 5.9: `c_V(u) = (1 - u²)^{-χ_V(Y)} ∈ K⟦u⟧` for any Artin
representation `V` of `G` over a characteristic-zero field `K`. -/
theorem art_c (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinCFactor K G Y V =
      (((oneSubXSqSeriesUnit K) ^ (-artinEulerChar K G Y V) : (K⟦X⟧)ˣ) : K⟦X⟧) := by
  rw [art_c_powerSeriesPow, ← Int.cast_neg, powerSeriesPow_one_sub_X_sq_intCast]

/-- Character specialization of Theorem 5.9:
`c(u, ψ) = (1 - u²)^{-χ_ψ(Y)} ∈ K⟦u⟧`. -/
theorem art_c_char (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (ψ : DualChars K G) :
    artinCChar K G Y ψ =
      (((oneSubXSqSeriesUnit K) ^ (-artinEulerChar K G Y (CharRep K ψ)) : (K⟦X⟧)ˣ) : K⟦X⟧) := by
  rw [artinCChar_def, art_c]

/-- Free-dart specialization of `art_c_char`: when `G` acts freely on directed edges of `Y`,
`c(u, ψ) = (1 - u²)^{r₀(ψ) - χ(Y_G)}`. -/
theorem art_c_char_free (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Finite Y.E] (ψ : DualChars K G) :
    artinCChar K G Y ψ =
      (((oneSubXSqSeriesUnit K) ^
        ((ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ : ℤ) -
          eulerChar (quotientGraph G Y)) : (K⟦X⟧)ˣ) : K⟦X⟧) := by
  rw [art_c_char, art_eul_char_charRep_free K G Y ψ, neg_sub]

end ExplicitCFactor

/-! ### Proposition 5.10 and Corollary 5.11: Three-Term Determinant Formula for $h_V(u)$ -/

section ThreeTermFormula

/-- The ring morphism `T_V : End_{K[G]}(M) →+* End_K(T_V(M))` sending `f ↦ id_V ⊗ f`. -/
def artinTensorEndRingHom (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    Module.End (MonoidAlgebra K G) M →+* Module.End K (ArtinTensor K G V M) where
  toFun := artinTensorMap K G V
  map_one' := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => simp [map_add, hx, hy]
  map_mul' f g := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => simp [map_add, hx, hy]
  map_zero' := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp
    | add _ _ hx hy => simp [map_add, hx, hy]
  map_add' f g := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [TensorProduct.tmul_add]
    | add _ _ hx hy => simp [map_add, hx, hy]

@[simp] theorem artinTensorEndRingHom_apply (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    (f : Module.End (MonoidAlgebra K G) M) :
    artinTensorEndRingHom K G V M f = artinTensorMap K G V f := by
  unfold artinTensorEndRingHom; rfl

/-- Coefficientwise operator polynomial ring morphism
`T_V : End_{K[G]}(M)[u] →+* End_K(T_V(M))[u]` sending `∑ f_i u^i ↦ ∑ (id_V ⊗ f_i) u^i`. -/
def artinTensorPolyMap (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    Polynomial (Module.End (MonoidAlgebra K G) M) →+*
      Polynomial (Module.End K (ArtinTensor K G V M)) :=
  Polynomial.mapRingHom (artinTensorEndRingHom K G V M)

/-- Unfolding equation for `artinTensorPolyMap`. -/
theorem artinTensorPolyMap_def (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    (P : Polynomial (Module.End (MonoidAlgebra K G) M)) :
    artinTensorPolyMap K G V M P =
      Polynomial.map (artinTensorEndRingHom K G V M) P := by
  unfold artinTensorPolyMap; rfl

@[simp] theorem coeff_artinTensorPolyMap (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    (P : Polynomial (Module.End (MonoidAlgebra K G) M)) (k : ℕ) :
    (artinTensorPolyMap K G V M P).coeff k = artinTensorMap K G V (P.coeff k) := by
  rw [artinTensorPolyMap_def, Polynomial.coeff_map, artinTensorEndRingHom_apply]

@[simp] theorem artinTensorPolyMap_C (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    (f : Module.End (MonoidAlgebra K G) M) :
    artinTensorPolyMap K G V M (Polynomial.C f) = Polynomial.C (artinTensorMap K G V f) := by
  rw [artinTensorPolyMap_def, Polynomial.map_C, artinTensorEndRingHom_apply]

@[simp] theorem artinTensorPolyMap_X (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    artinTensorPolyMap K G V M
      (Polynomial.X : Polynomial (Module.End (MonoidAlgebra K G) M)) = Polynomial.X := by
  rw [artinTensorPolyMap_def, Polynomial.map_X]

private def modulePolyCongr {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    ModulePoly R M ≃ₗ[R[X]] ModulePoly R N :=
  LinearEquiv.ofLinearMap (ModulePoly.map e.toLinearMap) (ModulePoly.map e.symm.toLinearMap)
    (LinearMap.ext fun z ↦ by ext k; simp)
    (LinearMap.ext fun z ↦ by ext k; simp)

@[simp] private lemma coeff_modulePolyCongr {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (z : ModulePoly R M) (k : ℕ) :
    (modulePolyCongr e z).coeff k = e (z.coeff k) := rfl

@[simp] private lemma coeff_modulePolyCongr_symm {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (z : ModulePoly R N) (k : ℕ) :
    ((modulePolyCongr e).symm z).coeff k = e.symm (z.coeff k) := rfl

private lemma coeff_repr_polyBasis {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Finite ι]
    (b : Module.Basis ι R M) (x : ModulePoly R M) (i : ι) (k : ℕ) :
    ((ModulePoly.basis b).repr x i).coeff k = b.repr (x.coeff k) i := by
  classical
  cases nonempty_fintype ι
  have hz := congrArg (fun w : ModulePoly R M ↦ (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
    (b.repr (w.coeff k))) ((ModulePoly.basis b).sum_repr x).symm
  have hsum : (∑ j : ι, (ModulePoly.basis b).repr x j • ModulePoly.basis b j).coeff k =
      ∑ j : ι, ((ModulePoly.basis b).repr x j).coeff k • b j := by
    have hps := congrArg (fun w : ModulePowerSeries R M ↦ w.coeff k)
      (map_sum (ModulePoly.toPowerSeries (R := R) (M := M))
        (fun j : ι ↦ (ModulePoly.basis b).repr x j • ModulePoly.basis b j) Finset.univ)
    simp only [ModulePoly.coeff_toPowerSeries, ModulePowerSeries.coeff_sum] at hps
    rw [hps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ModulePoly.basis_apply, ← ModulePoly.coeff_toPowerSeries, map_smul]
    change (((ModulePoly.basis b).repr x j : R⟦X⟧) •
      ModulePoly.toPowerSeries (ModulePoly.ofModule R M (b j))).coeff k = _
    rw [ModulePowerSeries.coeff_smul, Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
    · simp [PolynomialModule.lsingle_apply]
    · have h2 : pq.2 ≠ 0 :=
        fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
      simp [PolynomialModule.lsingle_apply, h2.symm]
  rw [hsum, map_sum, map_sum] at hz
  have hrhs : (∑ j : ι, (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
      (b.repr (((ModulePoly.basis b).repr x j).coeff k • b j))) =
      ((ModulePoly.basis b).repr x i).coeff k := by
    simp_rw [Finsupp.lapply_apply, LinearEquiv.map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  simpa [Finsupp.lapply_apply] using hrhs.symm.trans hz.symm

private lemma coeff_toMatrix_omegaPl {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (P : Polynomial (Module.End R M)) (i j : ι) (k : ℕ) :
    (LinearMap.toMatrix (ModulePoly.basis b) (ModulePoly.basis b)
      (omegaPoly R M P) i j).coeff k =
      LinearMap.toMatrix b b (P.coeff k) i j := by
  rw [LinearMap.toMatrix_apply, coeff_repr_polyBasis, ModulePoly.basis_apply,
    coeff_omegaPoly_apply, Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
  · simp [PolynomialModule.lsingle_apply, LinearMap.toMatrix_apply]
  · have h2 : pq.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
    simp [PolynomialModule.lsingle_apply, h2.symm]

private def freeArtinTensorBasis {K G V : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] (m d : ℕ) (bV : Module.Basis (Fin d) K V) :
    Module.Basis (Fin (m * d)) K (ArtinTensor K G V (Fin m → MonoidAlgebra K G)) :=
  let bPi : Module.Basis (Fin (m * d)) K (Fin m → V) :=
    Module.Basis.ofRepr
      { toFun := fun g ↦ Finsupp.equivFunOnFinite.symm fun k ↦
          bV.repr (g (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
        invFun := fun c i ↦ ∑ j : Fin d, c (finProdFinEquiv (i, j)) • bV j
        left_inv := fun g ↦ funext fun i ↦ by
          change (∑ j : Fin d,
            (Finsupp.equivFunOnFinite.symm fun k ↦
              bV.repr (g (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)
              (finProdFinEquiv (i, j)) • bV j) = g i
          simp_rw [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply]
          exact bV.sum_repr (g i)
        right_inv := fun c ↦ by
          ext k
          obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply]
          simp [map_sum, Finsupp.single_apply]
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
  bPi.map (artinTensorPiEquiv K G V (Fin m)).symm

private lemma freeArtinTensorBasis_apply {K G V : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] (m d : ℕ) (bV : Module.Basis (Fin d) K V)
    (i : Fin m) (j : Fin d) :
    freeArtinTensorBasis m d bV (finProdFinEquiv (i, j)) =
      bV j ⊗ₜ[MonoidAlgebra K G] (Pi.single i 1 : Fin m → MonoidAlgebra K G) := by
  have hbPi : (artinTensorPiEquiv K G V (Fin m))
      (freeArtinTensorBasis m d bV (finProdFinEquiv (i, j))) = Pi.single i (bV j) := by
    unfold freeArtinTensorBasis
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    ext i'
    change ∑ j' : Fin d,
      (Finsupp.single (finProdFinEquiv (i, j)) (1 : K)) (finProdFinEquiv (i', j')) • bV j' =
      (Pi.single i (bV j) : Fin m → V) i'
    by_cases hi : i' = i
    · subst hi
      rw [Pi.single_eq_same, Finset.sum_eq_single j
        (fun j' _ hj' ↦ by simp [finProdFinEquiv.injective.eq_iff, hj'.symm]) (by simp)]
      simp
    · rw [Pi.single_eq_of_ne hi]
      exact Finset.sum_eq_zero fun j' _ ↦ by simp [finProdFinEquiv.injective.eq_iff, Ne.symm hi]
  rw [← (artinTensorPiEquiv K G V (Fin m)).symm_apply_apply (freeArtinTensorBasis m d bV _),
    hbPi, artinTensorPiEquiv_symm_single]

private lemma freeArtinTensorBasis_repr {K G V : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] (m d : ℕ) (bV : Module.Basis (Fin d) K V)
    (z : ArtinTensor K G V (Fin m → MonoidAlgebra K G)) (i : Fin m) (j : Fin d) :
    (freeArtinTensorBasis m d bV).repr z (finProdFinEquiv (i, j)) =
      bV.repr (artinTensorPiEquiv K G V (Fin m) z i) j := by
  unfold freeArtinTensorBasis
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply]

private lemma sigmaPolyMap_det_omegaPoly_free (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (m : ℕ) (Q : Polynomial (Module.End (MonoidAlgebra K G) (Fin m → MonoidAlgebra K G))) :
    sigmaPolyMap K G V (LinearMap.det (omegaPoly (MonoidAlgebra K G)
      (Fin m → MonoidAlgebra K G) Q)) =
      LinearMap.det (omegaPoly K (ArtinTensor K G V (Fin m → MonoidAlgebra K G))
        (artinTensorPolyMap K G V (Fin m → MonoidAlgebra K G) Q)) := by
  let R := MonoidAlgebra K G
  let d := Module.finrank K V
  let bV : Module.Basis (Fin d) K V := Module.finBasis K V
  let bR : Module.Basis (Fin m) R (Fin m → R) := Pi.basisFun R (Fin m)
  let bTV := freeArtinTensorBasis (K := K) (G := G) m d bV
  let ρ : R[X] →+* Matrix (Fin d) (Fin d) K[X] :=
    (LinearMap.toMatrixAlgEquiv (ModulePoly.basis bV)).toAlgHom.toRingHom.comp
      ((omegaPoly K V).toAlgHom.toRingHom.comp (polyMapAlgHom (artinRepAlgHom K G V)).toRingHom)
  have hσ_det : ∀ p : R[X], sigmaPolyMap K G V p = (ρ p).det := fun p ↦ by
    rw [sigmaPolyMap_apply, ← LinearMap.det_toMatrix (ModulePoly.basis bV)]; rfl
  let A : Matrix (Fin m) (Fin m) R[X] :=
    LinearMap.toMatrix (ModulePoly.basis bR) (ModulePoly.basis bR) (omegaPoly R (Fin m → R) Q)
  rw [← LinearMap.det_toMatrix (ModulePoly.basis bR), hσ_det A.det,
    ← silvester_fin_block_det ρ A, ← LinearMap.det_toMatrix (ModulePoly.basis bTV)]
  congr 1
  ext k₁ k₂ n
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective k₁
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k₂
  simp only [blockFlattenFinAlgEquiv_apply_finProdFinEquiv, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [coeff_toMatrix_omegaPl bTV]
  change (LinearMap.toMatrix (ModulePoly.basis bV) (ModulePoly.basis bV)
      (omegaPoly K V (polyMapAlgHom (artinRepAlgHom K G V) (A i₁ i₂))) j₁ j₂).coeff n = _
  rw [coeff_toMatrix_omegaPl bV]
  have hA : (A i₁ i₂).coeff n = Q.coeff n (Pi.single i₂ 1) i₁ := by
    have h := coeff_toMatrix_omegaPl bR Q i₁ i₂ n
    simpa [A, bR, LinearMap.toMatrix_apply] using h
  simp only [bTV, polyMapAlgHom_apply, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hA, LinearMap.toMatrix_apply, artinRepAlgHom_apply,
    coeff_artinTensorPolyMap, freeArtinTensorBasis_apply, artinTensorMap_tmul,
    freeArtinTensorBasis_repr, artinTensorPiEquiv_tmul]

/-- Base-change determinant commutativity for any finitely generated `K[G]`-module `M` over a
characteristic-zero field `K`:
`σ_V(det_{K[G][u]}(ω_M(P))) = det_{K[u]}(ω_{T_V(M)}(T_V(P)))`. -/
theorem sigmaPolyMap_projectiveDet_omegaPoly (K G V M : Type*) [Field K] [CharZero K]
    [CommGroup G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M] [Module.Finite (MonoidAlgebra K G) M]
    (P : Polynomial (Module.End (MonoidAlgebra K G) M)) :
    sigmaPolyMap K G V (LinearMap.projectiveDet (omegaPoly (MonoidAlgebra K G) M P)) =
      LinearMap.det (omegaPoly K (ArtinTensor K G V M) (artinTensorPolyMap K G V M P)) := by
  let R := MonoidAlgebra K G
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have _ : Module.Finite R (LinearMap.ker p) := LinearMap.finite_ker_of_comp_eq_id hs
  let N := LinearMap.ker p
  let e : (M × N) ≃ₗ[R] (Fin m → R) := LinearMap.splitProdKerEquiv p s hs
  let ePolyR : (ModulePoly R M × ModulePoly R N) ≃ₗ[R[X]] ModulePoly R (Fin m → R) :=
    (modulePolyProdEquiv R M N).trans (modulePolyCongr e)
  let F_free : Module.End R[X] (ModulePoly R (Fin m → R)) :=
    ePolyR.conj ((omegaPoly R M P).prodMap (LinearMap.id : Module.End R[X] (ModulePoly R N)))
  let Q : Polynomial (Module.End R (Fin m → R)) := (omegaPoly R (Fin m → R)).symm F_free
  have hQ_omega : omegaPoly R (Fin m → R) Q = F_free :=
    (omegaPoly R (Fin m → R)).apply_symm_apply F_free
  have _ : Module.Free R[X] (ModulePoly R (Fin m → R)) :=
    Module.Free.of_basis (ModulePoly.basis (Pi.basisFun R (Fin m)))
  have hlhs : LinearMap.projectiveDet (omegaPoly R M P) =
      LinearMap.det (omegaPoly R (Fin m → R) Q) := by
    rw [hQ_omega, projectiveDet_eq_det_of_equiv_prod ePolyR (omegaPoly R M P)]
  have hQ_coeff : ∀ (k : ℕ) (x : Fin m → R),
      Q.coeff k x = e (P.coeff k (e.symm x).1, if k = 0 then (e.symm x).2 else 0) := by
    intro k x
    have hev : (omegaPoly R (Fin m → R) Q (ModulePoly.ofModule R (Fin m → R) x)).coeff k =
        Q.coeff k x := by
      rw [coeff_omegaPoly_apply, Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
      · simp [PolynomialModule.lsingle_apply]
      · have h2 : pq.2 ≠ 0 :=
          fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
        simp [PolynomialModule.lsingle_apply, h2.symm]
    rw [← hev, hQ_omega]
    simp only [F_free, ePolyR, LinearEquiv.conj_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coeff_modulePolyCongr, coeff_modulePolyProdEquiv, LinearMap.prodMap_apply,
      LinearMap.id_apply, coeff_omegaPoly_apply, coeff_fst_modulePolyProdEquiv_symm,
      coeff_snd_modulePolyProdEquiv_symm, coeff_modulePolyCongr_symm]
    congr 1; apply Prod.ext
    · rw [Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
      · simp [PolynomialModule.lsingle_apply]
      · have h2 : pq.2 ≠ 0 :=
          fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
        simp [PolynomialModule.lsingle_apply, h2.symm]
    · by_cases hk : k = 0
      · subst hk; simp [PolynomialModule.lsingle_apply]
      · simp [PolynomialModule.lsingle_apply, hk, Ne.symm hk]
  let eTV : (ArtinTensor K G V M × ArtinTensor K G V N) ≃ₗ[K] ArtinTensor K G V (Fin m → R) :=
    (artinTensorProdRight K G V M N).symm.trans (artinTensorCongrRight K G V e)
  let ePolyK : (ModulePoly K (ArtinTensor K G V M) × ModulePoly K (ArtinTensor K G V N)) ≃ₗ[K[X]]
      ModulePoly K (ArtinTensor K G V (Fin m → R)) :=
    (modulePolyProdEquiv K (ArtinTensor K G V M) (ArtinTensor K G V N)).trans (modulePolyCongr eTV)
  have hQ_tensor : ∀ (k : ℕ) (w : ArtinTensor K G V M × ArtinTensor K G V N),
      eTV.symm (artinTensorMap K G V (Q.coeff k) (eTV w)) =
        (artinTensorMap K G V (P.coeff k) w.1, if k = 0 then w.2 else 0) := by
    rintro k ⟨z₁, z₂⟩
    have h1 : ∀ u₁ : ArtinTensor K G V M,
        eTV.symm (artinTensorMap K G V (Q.coeff k) (eTV (u₁, 0))) =
          (artinTensorMap K G V (P.coeff k) u₁, 0) := fun u₁ ↦ by
      induction u₁ using TensorProduct.inductionOn with
      | tmul v m₀ =>
        simp only [eTV, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
          LinearEquiv.symm_symm, artinTensorProdRight_symm_apply, map_zero, add_zero,
          LinearMap.inl_apply, artinTensorMap_tmul, artinTensorCongrRight_tmul, hQ_coeff,
          LinearEquiv.symm_apply_apply, ite_self, artinTensorCongrRight_symm_tmul,
          artinTensorProdRight_tmul, TensorProduct.tmul_zero]
      | add a b ha hb =>
        rw [show (a + b, (0 : ArtinTensor K G V N)) = (a, 0) + (b, 0) by simp,
          map_add, map_add, map_add, ha, hb, map_add]; simp
    have h2 : ∀ u₂ : ArtinTensor K G V N,
        eTV.symm (artinTensorMap K G V (Q.coeff k) (eTV (0, u₂))) =
          (0, if k = 0 then u₂ else 0) := fun u₂ ↦ by
      induction u₂ using TensorProduct.inductionOn with
      | tmul v n₀ =>
        by_cases hk : k = 0 <;>
          simp [eTV, hk, hQ_coeff]
      | add a b ha hb =>
        rw [show ((0 : ArtinTensor K G V M), a + b) = (0, a) + (0, b) by simp,
          map_add, map_add, map_add, ha, hb]
        by_cases hk : k = 0 <;> simp [hk]
    rw [show (z₁, z₂) = (z₁, 0) + (0, z₂) by simp, map_add, map_add, map_add, h1 z₁, h2 z₂]
    simp
  have homegaK : omegaPoly K (ArtinTensor K G V (Fin m → R)) (artinTensorPolyMap K G V _ Q) =
      ePolyK.conj ((omegaPoly K (ArtinTensor K G V M) (artinTensorPolyMap K G V M P)).prodMap
        LinearMap.id) := by
    apply LinearMap.ext; intro z; ext k
    simp only [ePolyK, LinearEquiv.conj_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coeff_modulePolyCongr, coeff_modulePolyProdEquiv, LinearMap.prodMap_apply,
      LinearMap.id_apply, coeff_omegaPoly_apply,
      coeff_fst_modulePolyProdEquiv_symm, coeff_snd_modulePolyProdEquiv_symm,
      coeff_modulePolyCongr_symm]
    apply eTV.symm.injective
    rw [LinearEquiv.symm_apply_apply, map_sum]
    have hsum_eq : (∑ ij ∈ antidiagonal k,
        eTV.symm ((artinTensorPolyMap K G V _ Q).coeff ij.1 (z.coeff ij.2))) =
        ∑ ij ∈ antidiagonal k,
          (artinTensorMap K G V (P.coeff ij.1) (eTV.symm (z.coeff ij.2)).1,
            if ij.1 = 0 then (eTV.symm (z.coeff ij.2)).2 else 0) :=
      Finset.sum_congr rfl fun ij _ ↦ by
        rw [coeff_artinTensorPolyMap]
        simpa using hQ_tensor ij.1 (eTV.symm (z.coeff ij.2))
    rw [hsum_eq]
    refine Prod.ext (by simp [Prod.fst_sum, coeff_artinTensorPolyMap]) ?_
    rw [Prod.snd_sum, Finset.sum_eq_single (0, k) (fun ij hij hne ↦ ?_) (by simp)]
    · simp
    · have h1 : ij.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by have := mem_antidiagonal.mp hij; omega))
      simp [h1]
  rw [hlhs, sigmaPolyMap_det_omegaPoly_free, homegaK,
    ← projectiveDet_eq_det_of_equiv_prod ePolyK, LinearMap.projectiveDet_eq_det]

/-- Proposition 5.10: for `M = C₀(Y)`, the diagram
commuting `σ_V ∘ det_{K[G][u]} ∘ ω_M` with `det_{K[u]} ∘ ω_{T_V(M)} ∘ T_V` holds. -/
theorem useful_c_d (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Finite G]
    (Y : SerreGraph) [MulAction G Y.V] [Finite Y.V]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (P : Polynomial (Module.End (MonoidAlgebra K G) (EquivChain0 K G Y))) :
    sigmaPolyMap K G V
      (LinearMap.projectiveDet (omegaPoly (MonoidAlgebra K G) (EquivChain0 K G Y) P)) =
      LinearMap.det
        (omegaPoly K (artinChain0 K G Y V) (artinTensorPolyMap K G V (EquivChain0 K G Y) P)) :=
  sigmaPolyMap_projectiveDet_omegaPoly K G V (EquivChain0 K G Y) P

/-- Twisted three-term operator polynomial
`Δ_V(u) = 𝓘_V - 𝓐_V u + 𝓠_V u² ∈ End_K(T_V(C₀(Y)))[u]`. -/
def artinDeltaPoly (K G : Type*) [CommRing K] [CommGroup G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    Polynomial (Module.End K (artinChain0 K G Y V)) :=
  1 - Polynomial.C (artinTensorMap K G V (equivAdjOp K G Y)) * Polynomial.X +
    Polynomial.C (artinTensorMap K G V (equivQOp K G Y)) * Polynomial.X ^ 2

/-- Unfolding equation for `artinDeltaPoly`. -/
theorem artinDeltaPoly_def (K G : Type*) [CommRing K] [CommGroup G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinDeltaPoly K G Y V =
      1 - Polynomial.C (artinTensorMap K G V (equivAdjOp K G Y)) * Polynomial.X +
        Polynomial.C (artinTensorMap K G V (equivQOp K G Y)) * Polynomial.X ^ 2 := by
  unfold artinDeltaPoly; rfl

/-- Applying `artinTensorPolyMap` to `equivDeltaPoly K G Y` yields `artinDeltaPoly K G Y V`. -/
theorem artinDeltaPoly_eq_artinTensorPolyMap (K G : Type*) [CommRing K] [CommGroup G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinDeltaPoly K G Y V =
      artinTensorPolyMap K G V (EquivChain0 K G Y) (equivDeltaPoly K G Y) := by
  rw [equivDeltaPoly_def, artinDeltaPoly_def]
  simp

/-- Corollary 5.11: three-term determinant formula
`h_V(u) = det_{K[u]}(Δ_V(u)) ∈ K[u]`. -/
theorem three_term (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.V] [Fintype Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinHPoly K G Y V =
      LinearMap.det (omegaPoly K (artinChain0 K G Y V) (artinDeltaPoly K G Y V)) := by
  rw [artinHPoly_def, equivEta_def, artinDeltaPoly_eq_artinTensorPolyMap, ← useful_c_d]

end ThreeTermFormula

/-! ### Character Idempotent Expansions `(5.26)`–`(5.29)` -/

section CharIdemExpansions

/-- Over an algebraically closed field of characteristic zero, every element `r ∈ K[G]` expands
along primitive character idempotents as `r = ∑_{ψ ∈ Ĝ} ψ(r) • e_ψ`. -/
theorem eq_sum_charIdem {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (r : MonoidAlgebra K G) :
    r = ∑ ψ : DualChars K G, charAlgHom ψ r • charIdem K ψ := by
  conv_lhs => rw [← mul_one r, ← sum_charIdem K G, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ψ _ ↦ mul_charIdem_eq_charAlgHom_smul ψ r

/-- Equation `(5.26)`: over an algebraically closed field of characteristic zero, every formal
power series `P ∈ K[G]⟦u⟧` expands as `P(u) = ∑_{ψ ∈ Ĝ} P(u, ψ) • e_ψ`. -/
theorem powerSeries_eq_sum_charIdem {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (P : PowerSeries (MonoidAlgebra K G)) :
    P = ∑ ψ : DualChars K G,
      powerSeriesMapAlgHom (charAlgHom ψ) P • PowerSeries.C (charIdem K ψ) := by
  apply PowerSeries.ext; intro k
  rw [map_sum (PowerSeries.coeff k)]
  conv_lhs => rw [eq_sum_charIdem (PowerSeries.coeff k P)]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  change _ = PowerSeries.coeff k
    (PowerSeries.map (algebraMap K (MonoidAlgebra K G))
      (PowerSeries.map (charAlgHom ψ).toRingHom P) * PowerSeries.C (charIdem K ψ))
  rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_map,
    mul_comm, Algebra.smul_def]; rfl

/-- Multiplicative form of `powerSeries_eq_sum_charIdem` using explicit scalar embedding
`K⟦u⟧ →+* K[G]⟦u⟧`. -/
theorem powerSeries_eq_sum_map_mul_charIdem {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (P : PowerSeries (MonoidAlgebra K G)) :
    P = ∑ ψ : DualChars K G,
      PowerSeries.map (algebraMap K (MonoidAlgebra K G))
        (powerSeriesMapAlgHom (charAlgHom ψ) P) * PowerSeries.C (charIdem K ψ) :=
  powerSeries_eq_sum_charIdem P

/-- Polynomial analog of `(5.26)`: every `P ∈ K[G][u]` expands as
`P(u) = ∑_{ψ ∈ Ĝ} P(u, ψ) • e_ψ`. -/
theorem poly_eq_sum_charIdem {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (P : Polynomial (MonoidAlgebra K G)) :
    P = ∑ ψ : DualChars K G,
      polyMapAlgHom (charAlgHom ψ) P • Polynomial.C (charIdem K ψ) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.finsetSum_coeff]
  conv_lhs => rw [eq_sum_charIdem (P.coeff k)]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  change _ = (Polynomial.map (algebraMap K (MonoidAlgebra K G))
    (Polynomial.map (charAlgHom ψ).toRingHom P) * Polynomial.C (charIdem K ψ)).coeff k
  rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    mul_comm, Algebra.smul_def]; rfl

/-- Equation `(5.28)` (first identity): `γ_Y(u) = ∑_{ψ ∈ Ĝ} c(u, ψ) • e_ψ`. -/
theorem equivGamma_eq_sum_charIdem (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [Finite Y.V] [Finite Y.E] :
    equivGamma K G Y =
      ∑ ψ : DualChars K G, artinCChar K G Y ψ • PowerSeries.C (charIdem K ψ) := by
  conv_lhs => rw [powerSeries_eq_sum_charIdem (equivGamma K G Y)]
  exact Finset.sum_congr rfl fun ψ _ ↦ by rw [artinCChar_eq_map, powerSeriesMapAlgHom_apply]

/-- Equation `(5.28)` (second identity): `η_Y(u) = ∑_{ψ ∈ Ĝ} h(u, ψ) • e_ψ` in `K[G][u]`. -/
theorem equivEta_eq_sum_charIdem (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E] :
    equivEta K G Y =
      ∑ ψ : DualChars K G, artinHChar K G Y ψ • Polynomial.C (charIdem K ψ) := by
  conv_lhs => rw [poly_eq_sum_charIdem (equivEta K G Y)]
  exact Finset.sum_congr rfl fun ψ _ ↦ by rw [artinHChar_eq_map, polyMapAlgHom_apply]

/-- Character idempotent expansion of the equivariant Ihara zeta function:
`θ_Y(u) = ∑_{ψ ∈ Ĝ} L(u, ψ) • e_ψ` in `K[G]⟦u⟧`. -/
theorem equivIharaZeta_eq_sum_charIdem (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E] :
    equivIharaZeta K G Y =
      ∑ ψ : DualChars K G, iharaLChar K G Y ψ • PowerSeries.C (charIdem K ψ) := by
  conv_lhs => rw [powerSeries_eq_sum_charIdem (equivIharaZeta K G Y)]
  exact Finset.sum_congr rfl fun ψ _ ↦ by rw [iharaLChar_eq_map, powerSeriesMapAlgHom_apply]

/-- Explicit polynomial lift `∑_{ψ ∈ Ĝ} (1 - u²)^{(-χ_ψ(Y)).toNat} • e_ψ ∈ K[G][u]` of `γ_Y(u)`
when `G` acts freely on directed edges and `χ(Y_G) ≤ 0`. -/
def equivGammaPoly (K G : Type*) [Field K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] :
    Polynomial (MonoidAlgebra K G) :=
  ∑ ψ : DualChars K G,
    ((1 - (Polynomial.X : K[X]) ^ 2) ^ (-artinEulerChar K G Y (CharRep K ψ)).toNat) •
      Polynomial.C (charIdem K ψ)

/-- Unfolding equation for `equivGammaPoly`. -/
theorem equivGammaPoly_def (K G : Type*) [Field K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] :
    equivGammaPoly K G Y =
      ∑ ψ : DualChars K G,
        ((1 - (Polynomial.X : K[X]) ^ 2) ^ (-artinEulerChar K G Y (CharRep K ψ)).toNat) •
          Polynomial.C (charIdem K ψ) := by
  unfold equivGammaPoly; rfl

/-- When `G` acts freely on directed edges of `Y` and `χ(Y_G) ≤ 0`, coercing
`equivGammaPoly K G Y ∈ K[G][u]` into `K[G]⟦u⟧` equals `equivGamma K G Y`. -/
theorem coe_equivGammaPoly (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Finite Y.E] (hχ : eulerChar (quotientGraph G Y) ≤ 0) :
    ((equivGammaPoly K G Y : Polynomial (MonoidAlgebra K G)) :
      PowerSeries (MonoidAlgebra K G)) = equivGamma K G Y := by
  apply PowerSeries.ext; intro k
  rw [Polynomial.coeff_coe, equivGammaPoly_def, equivGamma_eq_sum_charIdem K G Y,
    Polynomial.finsetSum_coeff, map_sum (PowerSeries.coeff k)]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have hnonneg : 0 ≤ -artinEulerChar K G Y (CharRep K ψ) := by
    rw [art_eul_char_charRep_free K G Y ψ]
    have hr : (0 : ℤ) ≤ (ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ : ℤ) :=
      Nat.cast_nonneg _
    omega
  set m : ℕ := (-artinEulerChar K G Y (CharRep K ψ)).toNat
  have hm : -artinEulerChar K G Y (CharRep K ψ) = (m : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
  have hc : artinCChar K G Y ψ = (((1 - (Polynomial.X : K[X]) ^ 2) ^ m : K[X]) : K⟦X⟧) := by
    rw [art_c_char, hm, zpow_natCast, Units.val_pow_eq_pow_val, val_oneSubXSqSeriesUnit,
      Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
  rw [hc]
  change ((Polynomial.map (algebraMap K (MonoidAlgebra K G))
      ((1 - (Polynomial.X : K[X]) ^ 2) ^ m) * Polynomial.C (charIdem K ψ))).coeff k =
    PowerSeries.coeff k (PowerSeries.map (algebraMap K (MonoidAlgebra K G))
      (((1 - (Polynomial.X : K[X]) ^ 2) ^ m : K[X]) : K⟦X⟧) * PowerSeries.C (charIdem K ψ))
  rw [mul_comm, Polynomial.coeff_C_mul, mul_comm (PowerSeries.map _ _), PowerSeries.coeff_C_mul,
    Polynomial.coeff_map, PowerSeries.coeff_map, Polynomial.coeff_coe]

/-- Line 1529 (`(5.29)`): if `G` acts freely on directed edges of `Y` and `χ(Y_G) ≤ 0`, then
`γ_Y(u)` belongs to the polynomial subring `K[G][u] ⊆ K[G]⟦u⟧`. -/
theorem exists_poly_coe_eq_equivGamma (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Finite Y.E] (hχ : eulerChar (quotientGraph G Y) ≤ 0) :
    ∃ P : Polynomial (MonoidAlgebra K G),
      (P : PowerSeries (MonoidAlgebra K G)) = equivGamma K G Y :=
  ⟨equivGammaPoly K G Y, coe_equivGammaPoly K G Y hχ⟩

end CharIdemExpansions

end
end Papers.arxiv_2508_07373
