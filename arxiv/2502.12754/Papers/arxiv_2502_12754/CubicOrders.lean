module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.OrderRegulator
public import Papers.arxiv_2502_12754.Defs

import Mathlib.RingTheory.Adjoin.PowerBasis
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Units.Log.Covolume

/-!
# Cubic Orders, Logarithmic Unit Lattices, Shapes, and Regulators

Under standard Lean axioms, this module formalizes Section 2.1 of
Nguyen-Thi Dang, Nihar Gargava, and Jialun Li, *Density of shapes of periodic tori in the cubic
case* (`arXiv:2502.12754`):

1. **Diagonal and logarithmic embeddings**:
   `cubicDiagEmbed` ($\Psi_\sigma : K \to \mathrm{Mat}_{3 \times 3}(\mathbb{R})$) and
   `cubicLogEmbed` ($\psi_\sigma : \mathcal{O}^\times \to \mathfrak{a}$, Equation
   `eq:defi_of_psi`).
2. **Unit lattices, covolume, and shapes (Definition 2.3)**:
   `cubicOrderCartanLattice` ($\psi_\sigma(\mathcal{O}^\times)$),
   `covolume_cubicOrderCartanLattice` ($\mathrm{covol}(\psi_\sigma(\mathcal{O}^\times)) =
   \sqrt{3}\, R(\mathcal{O})$), `cubicOrderUnitShape` ($[\Lambda(\mathcal{O})]$), and the totally
   positive unit counterparts `totallyPosOrderUnits`, `cubicOrderPosCartanLattice`, and
   `cubicOrderPosUnitShape`.
3. **Dirichlet's unit theorem and Cusick's bound for cubic orders**:
   Theorem 2.2 (`dirichlet_unit_theorem_cubic_order`) and Theorem 2.4
   (`cusick_cubic_order_regulator_bound`).
4. **Monogenic cubic orders and Vandermonde discriminant (Example 2.1)**:
   `monogenicOrder`, `monogenicOrder_discr_eq_poly_discr`, and
   `monogenicCubicOrder_discr_eq_prod_sub_sq`.

## Main declarations

- `Papers.arxiv_2502_12754.cubicDiagEmbed`, `Papers.arxiv_2502_12754.cubicLogEmbed`
- `Papers.arxiv_2502_12754.cubicOrderCartanLattice`,
  `Papers.arxiv_2502_12754.covolume_cubicOrderCartanLattice`,
  `Papers.arxiv_2502_12754.cubicOrderUnitShape`
- `Papers.arxiv_2502_12754.totallyPosOrderUnits`,
  `Papers.arxiv_2502_12754.cubicOrderPosCartanLattice`,
  `Papers.arxiv_2502_12754.cubicOrderPosUnitShape`
- `Papers.arxiv_2502_12754.dirichlet_unit_theorem_cubic_order`,
  `Papers.arxiv_2502_12754.cusick_cubic_order_regulator_bound`
- `Papers.arxiv_2502_12754.monogenicOrder`,
  `Papers.arxiv_2502_12754.monogenicOrder_discr_eq_poly_discr`,
  `Papers.arxiv_2502_12754.monogenicCubicOrder_discr_eq_prod_sub_sq`

## Source correspondence

- `shape-density-periodic-tori.tex` (`arXiv:2502.12754`):
  - Example 2.1 (`\label{re:example_of_order}`, lines 310–319):
    `monogenicOrder`, `monogenicOrder_discr_eq_poly_discr`,
    `monogenicCubicOrder_discr_eq_prod_sub_sq`.
  - Theorem 2.2 (`\label{th:dut}`, lines 323–331): `dirichlet_unit_theorem_cubic_order`.
  - Equation (`\label{eq:defi_of_psi}`, lines 333–343) and Definition 2.3 (`\label{de:shape}`,
    lines 345–351): `cubicLogEmbed`, `cubicOrderCartanLattice`,
    `covolume_cubicOrderCartanLattice`, `cubicOrderUnitShape`, `cubicOrderPosUnitShape`.
  - Theorem 2.4 (`\label{th:cusick}`, lines 354–362): `cusick_cubic_order_regulator_bound`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Function Matrix MeasureTheory Module NumberField
open NumberField.InfinitePlace NumberField.Units Polynomial Set Topology
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped MatrixGroups NumberField

/-! ### 1. Diagonal matrix embedding $\Psi_\sigma$ -/

section DiagEmbed
variable {K : Type*} [Field K]

/-- Diagonal matrix embedding $\Psi_\sigma(x) = \mathrm{diag}(\sigma_0(x), \sigma_1(x),
\sigma_2(x))$ of a field element under three real embeddings $\sigma$. -/
def cubicDiagEmbed (σ : Fin 3 ≃ (K →+* ℝ)) (x : K) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i ↦ σ i x)

@[simp, grind =] theorem cubicDiagEmbed_apply (σ : Fin 3 ≃ (K →+* ℝ)) (x : K) (i j : Fin 3) :
    cubicDiagEmbed σ x i j = Matrix.diagonal (fun k ↦ σ k x) i j := by
  rw [cubicDiagEmbed]

@[simp, grind =] theorem cubicDiagEmbed_one (σ : Fin 3 ≃ (K →+* ℝ)) :
    cubicDiagEmbed σ 1 = 1 := by
  ext i j; rw [cubicDiagEmbed_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp, grind =] theorem cubicDiagEmbed_mul (σ : Fin 3 ≃ (K →+* ℝ)) (x y : K) :
    cubicDiagEmbed σ (x * y) = cubicDiagEmbed σ x * cubicDiagEmbed σ y := by
  ext i j
  have hx : cubicDiagEmbed σ x = Matrix.diagonal (fun k ↦ σ k x) := by
    ext r s; exact cubicDiagEmbed_apply σ x r s
  have hy : cubicDiagEmbed σ y = Matrix.diagonal (fun k ↦ σ k y) := by
    ext r s; exact cubicDiagEmbed_apply σ y r s
  rw [cubicDiagEmbed_apply, hx, hy, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end DiagEmbed

/-! ### 2. Logarithmic unit embedding, unit lattices, covolume, and shapes -/

section CubicOrders
variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- Equivalence between real ring embeddings `K →+* ℝ` and `InfinitePlace K` for a totally real
number field. -/
def realEmbeddingEquivInfinitePlace : (K →+* ℝ) ≃ InfinitePlace K where
  toFun τ := InfinitePlace.mk (Complex.ofRealHom.comp τ)
  invFun w := embedding_of_isReal (IsTotallyReal.isReal w)
  left_inv τ := by
    let φ : K →+* ℂ := Complex.ofRealHom.comp τ
    have hconj : ComplexEmbedding.conjugate φ = φ := by
      ext x; simp [φ, ComplexEmbedding.conjugate_coe_eq]
    have hemb : embedding (InfinitePlace.mk φ) = φ := by
      rcases mk_eq_iff.mp (mk_embedding (InfinitePlace.mk φ)) with h | h
      · exact h
      · have hc := congrArg ComplexEmbedding.conjugate h
        rwa [ComplexEmbedding.involutive_conjugate K _, hconj] at hc
    ext x; apply Complex.ofReal_injective; dsimp only; rw [embedding_of_isReal_apply, hemb]; rfl
  right_inv w := by
    dsimp only
    have heq : Complex.ofRealHom.comp (embedding_of_isReal (IsTotallyReal.isReal w)) =
        embedding w := RingHom.ext fun x ↦ embedding_of_isReal_apply (IsTotallyReal.isReal w) x
    rw [heq, mk_embedding]

omit [NumberField K] in
@[simp, grind =] theorem realEmbeddingEquivInfinitePlace_apply (τ : K →+* ℝ) (x : K) :
    realEmbeddingEquivInfinitePlace τ x = |τ x| := by
  change InfinitePlace.mk (Complex.ofRealHom.comp τ) x = |τ x|
  rw [InfinitePlace.apply]; simp [Complex.norm_real]

private lemma euclideanLogSpace_sum_three (σ : Fin 3 ≃ (K →+* ℝ))
    (x : TauCeti.euclideanLogSpace K) :
    let e : Fin 3 ≃ InfinitePlace K := σ.trans realEmbeddingEquivInfinitePlace
    x.1 (e 0) + x.1 (e 1) + x.1 (e 2) = 0 := by
  classical
  intro e
  have hsum : ∑ w : InfinitePlace K, x.1 w = 0 := by
    have hx := x.2
    rw [Submodule.mem_comap, TauCeti.mem_singleParityCheckCode] at hx
    exact hx
  rw [← e.sum_comp, Fin.sum_univ_three] at hsum
  exact hsum

private lemma cartan_to_euclideanLogSpace_mem (σ : Fin 3 ≃ (K →+* ℝ)) (v : CartanSubspace) :
    let e : Fin 3 ≃ InfinitePlace K := σ.trans realEmbeddingEquivInfinitePlace
    WithLp.toLp 2 (fun w ↦ (v : EuclideanSpace ℝ (Fin 3)) (e.symm w)) ∈
      TauCeti.euclideanLogSpace K := by
  classical
  intro e
  have hv := mem_cartanSubspace_iff.mp v.2
  rw [Submodule.mem_comap, TauCeti.mem_singleParityCheckCode]
  change ∑ w : InfinitePlace K, (v : EuclideanSpace ℝ (Fin 3)) (e.symm w) = 0
  rw [e.symm.sum_comp (fun i : Fin 3 ↦ (v : EuclideanSpace ℝ (Fin 3)) i), Fin.sum_univ_three]
  exact hv

/-- Linear isometry identifying `TauCeti.euclideanLogSpace K` with `CartanSubspace` along an
ordering `σ : Fin 3 ≃ (K →+* ℝ)`. -/
def euclideanLogSpaceToCartan (σ : Fin 3 ≃ (K →+* ℝ)) :
    TauCeti.euclideanLogSpace K ≃ₗᵢ[ℝ] CartanSubspace :=
  let e : Fin 3 ≃ InfinitePlace K := σ.trans realEmbeddingEquivInfinitePlace
  { toFun := fun x ↦ mkCartan (x.1 (e 0)) (x.1 (e 1)) (x.1 (e 2))
      (euclideanLogSpace_sum_three σ x)
    map_add' := fun x y ↦ by apply Subtype.ext; ext i; fin_cases i <;> simp
    map_smul' := fun c x ↦ by apply Subtype.ext; ext i; fin_cases i <;> simp
    invFun := fun v ↦
      ⟨WithLp.toLp 2 (fun w ↦ (v : EuclideanSpace ℝ (Fin 3)) (e.symm w)),
        cartan_to_euclideanLogSpace_mem σ v⟩
    left_inv := fun x ↦ by
      apply Subtype.ext; ext w
      change (mkCartan (x.1 (e 0)) (x.1 (e 1)) (x.1 (e 2)) _ :
        EuclideanSpace ℝ (Fin 3)) (e.symm w) = x.1 w
      generalize hk : e.symm w = k
      have hw : w = e k := by rw [← hk, Equiv.apply_symm_apply]
      subst hw; fin_cases k <;> simp
    right_inv := fun v ↦ by
      apply Subtype.ext; ext i
      fin_cases i <;> simp
    norm_map' := fun x ↦ by
      classical
      change ‖mkCartan (x.1 (e 0)) (x.1 (e 1)) (x.1 (e 2)) _‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe, ← Submodule.norm_coe,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← e.sum_comp,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs] }

@[simp, grind =] theorem euclideanLogSpaceToCartan_apply (σ : Fin 3 ≃ (K →+* ℝ))
    (x : TauCeti.euclideanLogSpace K) (i : Fin 3) :
    (euclideanLogSpaceToCartan σ x : EuclideanSpace ℝ (Fin 3)) i =
      x.1 (realEmbeddingEquivInfinitePlace (σ i)) := by
  fin_cases i <;> simp [euclideanLogSpaceToCartan]

/-- Logarithmic unit embedding $\psi_\sigma : \mathcal{O}^\times \to \mathfrak{a}$ sending
$u \in \mathcal{O}^\times$ to $(\log|\sigma_0(u)|, \log|\sigma_1(u)|, \log|\sigma_2(u)|)$
(Equation `eq:defi_of_psi`). -/
def cubicLogEmbed (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K} (u : O.toSubalgebraˣ) :
    CartanSubspace :=
  euclideanLogSpaceToCartan σ
    ((TauCeti.euclideanLogSpaceEquiv K).symm
      (TauCeti.unitLogEmbedding K (Additive.ofMul (O.unitsMulEquivUnitSubgroup u : (𝓞 K)ˣ))))

@[simp, grind =] theorem cubicLogEmbed_apply (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (u : O.toSubalgebraˣ) (i : Fin 3) :
    (cubicLogEmbed σ u : EuclideanSpace ℝ (Fin 3)) i = Real.log |σ i (u : K)| := by
  rw [cubicLogEmbed, euclideanLogSpaceToCartan_apply, TauCeti.euclideanLogSpaceEquiv_symm_apply,
    TauCeti.unitLogEmbedding_apply, IsTotallyReal.mult_eq, Nat.cast_one, one_mul]
  change Real.log (realEmbeddingEquivInfinitePlace (σ i)
    (((O.unitsMulEquivUnitSubgroup u : (𝓞 K)ˣ) : 𝓞 K) : K)) = Real.log |σ i (u : K)|
  rw [realEmbeddingEquivInfinitePlace_apply, O.unitsMulEquivUnitSubgroup_apply]

@[simp, grind =] theorem cubicLogEmbed_one (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K} :
    cubicLogEmbed σ (1 : O.toSubalgebraˣ) = 0 := by
  apply Subtype.ext; ext i; simp [cubicLogEmbed_apply]

@[simp, grind =] theorem cubicLogEmbed_neg_one (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K} :
    cubicLogEmbed σ (-1 : O.toSubalgebraˣ) = 0 := by
  apply Subtype.ext; ext i; simp [cubicLogEmbed_apply]

@[simp, grind =] theorem cubicLogEmbed_mul (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (u v : O.toSubalgebraˣ) :
    cubicLogEmbed σ (u * v) = cubicLogEmbed σ u + cubicLogEmbed σ v := by
  have hu (i : Fin 3) : σ i (u : K) ≠ 0 := by
    have : IsUnit ((u : O.toSubalgebra) : K) := (Units.map O.toSubalgebra.val.toMonoidHom u).isUnit
    exact (this.map (σ i)).ne_zero
  have hv (i : Fin 3) : σ i (v : K) ≠ 0 := by
    have : IsUnit ((v : O.toSubalgebra) : K) := (Units.map O.toSubalgebra.val.toMonoidHom v).isUnit
    exact (this.map (σ i)).ne_zero
  apply Subtype.ext; ext i
  simp only [PiLp.add_apply, Submodule.coe_add, cubicLogEmbed_apply, Units.val_mul,
    Subalgebra.coe_mul, map_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr (hu i))
      (abs_ne_zero.mpr (hv i))]

@[simp, grind =] theorem cubicLogEmbed_inv (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (u : O.toSubalgebraˣ) :
    cubicLogEmbed σ u⁻¹ = -cubicLogEmbed σ u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cubicLogEmbed_mul, inv_mul_cancel, cubicLogEmbed_one]

@[simp, grind =] theorem cubicLogEmbed_zpow (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (u : O.toSubalgebraˣ) (n : ℤ) :
    cubicLogEmbed σ (u ^ n) = n • cubicLogEmbed σ u := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [_root_.zpow_add_one, cubicLogEmbed_mul, ih, add_zsmul, one_zsmul]
  | pred k ih =>
      rw [_root_.zpow_sub_one, cubicLogEmbed_mul, cubicLogEmbed_inv, ih, sub_zsmul, one_zsmul]

/-- The logarithmic unit lattice $\psi_\sigma(\mathcal{O}^\times) \le \mathfrak{a}$ of a totally
real cubic order $\mathcal{O}$. -/
def cubicOrderCartanLattice (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    Submodule ℤ CartanSubspace :=
  O.euclideanLogUnitLattice.map
    ((euclideanLogSpaceToCartan σ).toLinearEquiv.restrictScalars ℤ).toLinearMap

theorem cubicOrderCartanLattice_def (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    cubicOrderCartanLattice σ O =
      O.euclideanLogUnitLattice.map
        ((euclideanLogSpaceToCartan σ).toLinearEquiv.restrictScalars ℤ).toLinearMap := by
  rw [cubicOrderCartanLattice]

@[simp, grind =] theorem mem_cubicOrderCartanLattice_iff (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) {v : CartanSubspace} :
    v ∈ cubicOrderCartanLattice σ O ↔ ∃ u : O.toSubalgebraˣ, cubicLogEmbed σ u = v := by
  rw [cubicOrderCartanLattice_def, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [O.mem_euclideanLogUnitLattice_iff, O.mem_logUnitLattice_iff] at hx
    rcases hx with ⟨u', hu'O, hu'eq⟩
    refine ⟨O.unitsMulEquivUnitSubgroup.symm ⟨u', hu'O⟩, ?_⟩
    rw [cubicLogEmbed]
    change euclideanLogSpaceToCartan σ _ = euclideanLogSpaceToCartan σ x
    congr 1
    apply (TauCeti.euclideanLogCoordinates K).injective
    rw [TauCeti.euclideanLogCoordinates_eq_unitLogCoordinates,
      LinearEquiv.apply_symm_apply, TauCeti.unitLogCoordinates_embedding]
    have hu'val :
        (O.unitsMulEquivUnitSubgroup (O.unitsMulEquivUnitSubgroup.symm ⟨u', hu'O⟩) : (𝓞 K)ˣ) =
          u' :=
      congrArg Subtype.val (O.unitsMulEquivUnitSubgroup.apply_symm_apply ⟨u', hu'O⟩)
    rwa [hu'val]
  · rintro ⟨u, rfl⟩
    refine ⟨(TauCeti.euclideanLogSpaceEquiv K).symm
      (TauCeti.unitLogEmbedding K (Additive.ofMul (O.unitsMulEquivUnitSubgroup u : (𝓞 K)ˣ))),
      ?_, rfl⟩
    rw [O.mem_euclideanLogUnitLattice_iff, TauCeti.euclideanLogCoordinates_eq_unitLogCoordinates,
      LinearEquiv.apply_symm_apply, TauCeti.unitLogCoordinates_embedding, O.mem_logUnitLattice_iff]
    exact ⟨(O.unitsMulEquivUnitSubgroup u : (𝓞 K)ˣ), (O.unitsMulEquivUnitSubgroup u).2, rfl⟩

private lemma symm_mem_euclideanLogUnitLattice_of_mem_cubicOrderCartanLattice
    (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) {v : CartanSubspace}
    (hv : v ∈ cubicOrderCartanLattice σ O) :
    (euclideanLogSpaceToCartan σ).symm v ∈ O.euclideanLogUnitLattice := by
  rw [cubicOrderCartanLattice_def, Submodule.mem_map] at hv
  rcases hv with ⟨x, hx, heq⟩
  change euclideanLogSpaceToCartan σ x = v at heq
  rw [← heq, LinearIsometryEquiv.symm_apply_apply]
  exact hx

instance instDiscreteTopologyCubicOrderCartanLattice (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) : DiscreteTopology (cubicOrderCartanLattice σ O) := by
  have hmem : ∀ y : cubicOrderCartanLattice σ O,
      (euclideanLogSpaceToCartan σ).symm y.1 ∈ O.euclideanLogUnitLattice :=
    fun y ↦ symm_mem_euclideanLogUnitLattice_of_mem_cubicOrderCartanLattice σ O y.2
  exact DiscreteTopology.of_continuous_injective
    (f := fun y : cubicOrderCartanLattice σ O ↦
      (⟨(euclideanLogSpaceToCartan σ).symm y.1, hmem y⟩ : O.euclideanLogUnitLattice))
    (((euclideanLogSpaceToCartan σ).symm.continuous.comp continuous_subtype_val).subtype_mk hmem)
    (fun _ _ hab ↦ Subtype.ext
      ((euclideanLogSpaceToCartan σ).symm.injective (congrArg Subtype.val hab)))

instance instIsZLatticeCubicOrderCartanLattice (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) : IsZLattice ℝ (cubicOrderCartanLattice σ O) where
  span_top := by
    rw [eq_top_iff]
    intro v _
    have hx : (euclideanLogSpaceToCartan σ).symm v ∈
        Submodule.span ℝ (O.euclideanLogUnitLattice : Set (TauCeti.euclideanLogSpace K)) := by
      rw [IsZLattice.span_top (K := ℝ) (L := O.euclideanLogUnitLattice)]; trivial
    have hmap := Submodule.mem_map_of_mem (f := (euclideanLogSpaceToCartan σ).toLinearMap) hx
    rw [Submodule.map_span] at hmap
    have himg : (euclideanLogSpaceToCartan σ).toLinearMap ''
        (O.euclideanLogUnitLattice : Set (TauCeti.euclideanLogSpace K)) =
        (cubicOrderCartanLattice σ O : Set CartanSubspace) := by
      ext w; simp [cubicOrderCartanLattice_def]
    rw [himg] at hmap
    simpa using hmap

/-- The Euclidean covolume of $\psi_\sigma(\mathcal{O}^\times)$ in $\mathfrak{a}$ equals
$\sqrt{3}\, R(\mathcal{O})$ (Section 2.1, line 343). -/
theorem covolume_cubicOrderCartanLattice (hK : Module.finrank ℚ K = 3)
    (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    ZLattice.covolume (cubicOrderCartanLattice σ O) = Real.sqrt 3 * O.regulator := by
  let b₁ := Module.Free.chooseBasis ℤ O.euclideanLogUnitLattice
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ O.euclideanLogUnitLattice) := inferInstance
  let _ : DecidableEq (Module.Free.ChooseBasisIndex ℤ O.euclideanLogUnitLattice) :=
    Classical.decEq _
  let eℤ : O.euclideanLogUnitLattice ≃ₗ[ℤ] cubicOrderCartanLattice σ O :=
    { toFun := fun x ↦ ⟨euclideanLogSpaceToCartan σ x.1, by
        rw [cubicOrderCartanLattice_def]
        exact Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp
      invFun := fun y ↦ ⟨(euclideanLogSpaceToCartan σ).symm y.1,
        symm_mem_euclideanLogUnitLattice_of_mem_cubicOrderCartanLattice σ O y.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  let b₂ := b₁.map eℤ
  have hgram : Matrix.gram ℝ (fun i ↦ (b₂ i : CartanSubspace)) =
      Matrix.gram ℝ (fun i ↦ (b₁ i : TauCeti.euclideanLogSpace K)) := by
    ext i j
    simp only [Matrix.gram_apply, b₂, Basis.map_apply]
    exact (euclideanLogSpaceToCartan σ).inner_map_map (b₁ i).1 (b₁ j).1
  have hsq : ZLattice.covolume (cubicOrderCartanLattice σ O) ^ 2 =
      ZLattice.covolume O.euclideanLogUnitLattice ^ 2 := by
    rw [ZLattice.covolume_sq_eq_det_gram (cubicOrderCartanLattice σ O) b₂,
      ZLattice.covolume_sq_eq_det_gram O.euclideanLogUnitLattice b₁, hgram]
  have hcov : ZLattice.covolume (cubicOrderCartanLattice σ O) =
      ZLattice.covolume O.euclideanLogUnitLattice := by
    nlinarith [hsq, ZLattice.covolume_pos O.euclideanLogUnitLattice volume,
      ZLattice.covolume_pos (cubicOrderCartanLattice σ O) volume]
  rw [hcov, O.covolume_euclideanLogUnitLattice_of_cubic hK]

/-- **Definition 2.3** (`de:shape`): the shape $[\Lambda(\mathcal{O})] \in
\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ of the unit lattice
$\psi_\sigma(\mathcal{O}^\times)$ of a totally real cubic order. -/
def cubicOrderUnitShape (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2 :=
  cartanLatticeShape (cubicOrderCartanLattice σ O)

theorem cubicOrderUnitShape_def (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    cubicOrderUnitShape σ O = cartanLatticeShape (cubicOrderCartanLattice σ O) := by
  rw [cubicOrderUnitShape]

/-- The subgroup $\mathcal{O}^{\times, +} = \{u \in \mathcal{O}^\times \mid \forall i,\,
\sigma_i(u) > 0\}$ of totally positive units of $\mathcal{O}$ (Remark 2.7(4) & Section 5.4). -/
def totallyPosOrderUnits (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    Subgroup O.toSubalgebraˣ where
  carrier := {u : O.toSubalgebraˣ | ∀ i : Fin 3, 0 < σ i (u : K)}
  one_mem' := fun _ ↦ by simp
  mul_mem' := fun {u v} hu hv i ↦ by simp [mul_pos (hu i) (hv i)]
  inv_mem' := fun {u} hu i ↦ by
    have hmul : σ i (u : K) * σ i ((u⁻¹ : O.toSubalgebraˣ) : K) = 1 := by
      rw [← map_mul, ← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; simp
    nlinarith [hu i]

omit [IsTotallyReal K] in
@[simp, grind =] theorem mem_totallyPosOrderUnits_iff (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) {u : O.toSubalgebraˣ} :
    u ∈ totallyPosOrderUnits σ O ↔ ∀ i : Fin 3, 0 < σ i (u : K) := by
  rw [totallyPosOrderUnits]; rfl

/-- The logarithmic lattice $\psi_\sigma(\mathcal{O}^{\times, +}) \le \mathfrak{a}$ of totally
positive units of $\mathcal{O}$. -/
def cubicOrderPosCartanLattice (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    Submodule ℤ CartanSubspace :=
  AddSubgroup.toIntSubmodule
    { carrier := {v : CartanSubspace | ∃ u ∈ totallyPosOrderUnits σ O, cubicLogEmbed σ u = v}
      zero_mem' := ⟨1, (totallyPosOrderUnits σ O).one_mem, cubicLogEmbed_one σ⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨u * w, (totallyPosOrderUnits σ O).mul_mem hu hw, cubicLogEmbed_mul σ u w⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u⁻¹, (totallyPosOrderUnits σ O).inv_mem hu, cubicLogEmbed_inv σ u⟩ }

@[simp, grind =] theorem mem_cubicOrderPosCartanLattice_iff (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) {v : CartanSubspace} :
    v ∈ cubicOrderPosCartanLattice σ O ↔
      ∃ u ∈ totallyPosOrderUnits σ O, cubicLogEmbed σ u = v := by
  rw [cubicOrderPosCartanLattice]; rfl

theorem cubicOrderPosCartanLattice_le (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    cubicOrderPosCartanLattice σ O ≤ cubicOrderCartanLattice σ O := by
  intro v hv
  rcases (mem_cubicOrderPosCartanLattice_iff σ O).mp hv with ⟨u, _, rfl⟩
  exact (mem_cubicOrderCartanLattice_iff σ O).mpr ⟨u, rfl⟩

instance instDiscreteTopologyCubicOrderPosCartanLattice (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) : DiscreteTopology (cubicOrderPosCartanLattice σ O) := by
  have hmem : ∀ y : cubicOrderPosCartanLattice σ O, y.1 ∈ cubicOrderCartanLattice σ O :=
    fun y ↦ cubicOrderPosCartanLattice_le σ O y.2
  exact DiscreteTopology.of_continuous_injective
    (f := fun y : cubicOrderPosCartanLattice σ O ↦
      (⟨y.1, hmem y⟩ : cubicOrderCartanLattice σ O))
    (continuous_subtype_val.subtype_mk hmem)
    (fun x₁ x₂ hab ↦ by
      apply Subtype.ext
      exact congrArg (Subtype.val : cubicOrderCartanLattice σ O → CartanSubspace) hab)

instance instIsZLatticeCubicOrderPosCartanLattice (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) : IsZLattice ℝ (cubicOrderPosCartanLattice σ O) where
  span_top := by
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := cubicOrderCartanLattice σ O),
      Submodule.span_le]
    intro v hv
    rcases (mem_cubicOrderCartanLattice_iff σ O).mp hv with ⟨u, rfl⟩
    have hu2 : u ^ (2 : ℤ) ∈ totallyPosOrderUnits σ O := by
      rw [mem_totallyPosOrderUnits_iff]
      intro i
      have hne : σ i (u : K) ≠ 0 := by
        have : IsUnit ((u : O.toSubalgebra) : K) :=
          (Units.map O.toSubalgebra.val.toMonoidHom u).isUnit
        exact (this.map (σ i)).ne_zero
      change 0 < σ i (((u ^ (2 : ℕ) : O.toSubalgebraˣ) : O.toSubalgebra) : K)
      simp [sq_pos_of_ne_zero hne]
    have h2v : (2 : ℝ) • cubicLogEmbed σ u ∈
        Submodule.span ℝ (cubicOrderPosCartanLattice σ O : Set CartanSubspace) := by
      refine Submodule.subset_span
        ((mem_cubicOrderPosCartanLattice_iff σ O).mpr ⟨u ^ (2 : ℤ), hu2, ?_⟩)
      rw [cubicLogEmbed_zpow]; norm_cast
    simpa using (Submodule.span ℝ (cubicOrderPosCartanLattice σ O : Set CartanSubspace)).smul_mem
      (1 / 2 : ℝ) h2v

/-- Shape $[\psi_\sigma(\mathcal{O}^{\times, +})] \in \mathrm{SL}(2, \mathbb{R}) /
\mathrm{SL}(2, \mathbb{Z})$ of the totally positive unit lattice of $\mathcal{O}$ (Section 5.4). -/
def cubicOrderPosUnitShape (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2 :=
  cartanLatticeShape (cubicOrderPosCartanLattice σ O)

theorem cubicOrderPosUnitShape_def (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    cubicOrderPosUnitShape σ O = cartanLatticeShape (cubicOrderPosCartanLattice σ O) := by
  rw [cubicOrderPosUnitShape]

/-- **Theorem 2.2** (`th:dut`, Dirichlet's unit theorem for totally real cubic orders): for any
order $\mathcal{O}$ in a totally real cubic field $K$, $\mathcal{O}^\times \cong \mathbb{Z}^2 \times
\{\pm 1\}$ and there exist $\alpha, \beta \in \mathcal{O}^\times$ generating $\mathcal{O}^\times$
together with $-1$. -/
theorem dirichlet_unit_theorem_cubic_order (hK : Module.finrank ℚ K = 3)
    (O : NumberFieldOrder K) :
    Nonempty (O.toSubalgebraˣ ≃* (Multiplicative (Fin 2 → ℤ) × ℤˣ)) ∧
      ∃ α β : O.toSubalgebraˣ, Subgroup.closure {α, β, -1} = ⊤ := by
  refine ⟨O.nonempty_cubicUnitsMulEquiv hK, ?_⟩
  obtain ⟨α, β, hcl, _⟩ := O.exists_cubic_fundamental_units hK
  exact ⟨α, β, hcl⟩

/-- **Theorem 2.4** (`th:cusick`, Cusick's cubic regulator bound): for any order $\mathcal{O}$ in a
totally real cubic number field $K$, $\mathrm{disc}(\mathcal{O}) > 4$ and
$R(\mathcal{O}) \ge \frac{1}{16} \log^2(\mathrm{disc}(\mathcal{O}) / 4)$. -/
theorem cusick_cubic_order_regulator_bound (hK : Module.finrank ℚ K = 3)
    (O : NumberFieldOrder K) :
    (4 : ℝ) < (O.discr : ℝ) ∧
      (1 / 16 : ℝ) * (Real.log ((O.discr : ℝ) / 4)) ^ 2 ≤ O.regulator :=
  O.cusick_regulator_bound hK

end CubicOrders

/-! ### 3. Example 2.1 (`re:example_of_order`): monogenic orders and Vandermonde discriminant -/

section MonogenicOrder
variable {K : Type*} [Field K] [NumberField K]

/-- Given an integral primitive element $\theta \in K$ (`IsIntegral ℤ θ` and `ℚ[θ] = K`), the
monogenic subalgebra $\mathbb{Z}[\theta] \subseteq K$ forms a `NumberFieldOrder K`. -/
def monogenicOrder (θ : K) (hint : IsIntegral ℤ θ) (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    NumberFieldOrder K where
  toSubalgebra := Algebra.adjoin ℤ ({θ} : Set K)
  finite := (Algebra.adjoin.powerBasis' hint).finite
  spans := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ({θ} : Set K) := by rw [hgen]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
    rcases hx with ⟨P, rfl⟩
    rw [Polynomial.aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) i))

@[simp, grind =] theorem monogenicOrder_toSubalgebra (θ : K) (hint : IsIntegral ℤ θ)
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    (monogenicOrder θ hint hgen).toSubalgebra = Algebra.adjoin ℤ ({θ} : Set K) := by
  rw [monogenicOrder]

/-- The discriminant of the monogenic order $\mathbb{Z}[\theta]$ equals the polynomial discriminant
of the minimal polynomial of $\theta$ over $\mathbb{Z}$. -/
theorem monogenicOrder_discr_eq_minpoly_discr (θ : K) (hint : IsIntegral ℤ θ)
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    (monogenicOrder θ hint hgen).discr = (minpoly ℤ θ).discr := by
  let θ₀ : 𝓞 K := IsIntegralClosure.mk' (𝓞 K) θ hint
  have hθ₀_coe : (θ₀ : K) = θ := IsIntegralClosure.algebraMap_mk' (𝓞 K) θ hint
  let prim : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨θ₀, by rwa [hθ₀_coe]⟩
  let O := monogenicOrder θ hint hgen
  have hcoe_aeval : ∀ G : ℤ[X], ((aeval θ₀ G : 𝓞 K) : K) = aeval θ G := fun G ↦ by
    rw [← hθ₀_coe]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K) θ₀ G).symm
  have hadj : O.toRingOfIntegers = prim.adjoin := by
    ext x
    rw [O.mem_toRingOfIntegers, monogenicOrder_toSubalgebra, prim.mem_adjoin_iff,
      Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
    constructor
    · rintro ⟨G, hG⟩
      refine ⟨G, ?_⟩
      apply NumberField.RingOfIntegers.ext
      change ((aeval θ₀ G : 𝓞 K) : K) = (x : K)
      rw [hcoe_aeval, hG]
    · rintro ⟨G, hG⟩
      refine ⟨G, ?_⟩
      have hG' : ((aeval θ₀ G : 𝓞 K) : K) = (x : K) := congrArg NumberField.RingOfIntegers.val hG
      rwa [hcoe_aeval] at hG'
  have hidx : O.index = prim.index := by
    rw [O.index_def, prim.index_def, hadj]
  have hmin : minpoly ℤ prim.1 = minpoly ℤ θ := by
    change minpoly ℤ θ₀ = minpoly ℤ θ
    rw [← NumberField.RingOfIntegers.minpoly_coe θ₀, hθ₀_coe]
  rw [O.discr_eq_index_sq_mul, hidx, ← prim.discr_minpoly_eq_index_sq_mul_discr, hmin]

/-- If $f \in \mathbb{Z}[X]$ is monic, irreducible over $\mathbb{Q}$, and annihilates $\theta$ with
$\mathbb{Q}[\theta] = K$, then $\mathrm{disc}(\mathbb{Z}[\theta]) = \mathrm{disc}(f)$. -/
theorem monogenicOrder_discr_eq_poly_discr (θ : K) {f : ℤ[X]} (hmon : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (haeval : aeval θ f = 0)
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) (hint : IsIntegral ℤ θ) :
    (monogenicOrder θ hint hgen).discr = f.discr := by
  let θ₀ : 𝓞 K := IsIntegralClosure.mk' (𝓞 K) θ hint
  have hθ₀_coe : (θ₀ : K) = θ := IsIntegralClosure.algebraMap_mk' (𝓞 K) θ hint
  have haevalℚ : aeval θ (f.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [Polynomial.aeval_map_algebraMap]
  have hminℚ : minpoly ℚ θ = f.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic (by simpa using hirr) haevalℚ (hmon.map _)).symm
  have hminℤ : minpoly ℤ θ = f := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← hθ₀_coe, NumberField.RingOfIntegers.minpoly_coe θ₀,
      ← _root_.NumberField.RingOfIntegers.minpoly_rat_coe θ₀, hθ₀_coe]
    exact hminℚ
  rw [monogenicOrder_discr_eq_minpoly_discr θ hint hgen, hminℤ]

private lemma prod_fin_three_ioi_sq {m : ℕ} (hm : m = 3) (g : Fin 3 → ℂ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (g (finCongr hm j) - g (finCongr hm i)) ^ 2) =
      ((g 0 - g 1) * (g 0 - g 2) * (g 1 - g 2)) ^ 2 := by
  subst hm
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [Fin.prod_univ_three, h0, h1, h2]; simp; ring

/-- **Example 2.1** (`re:example_of_order`): for a totally real cubic field $K$ generated by an
integral root $\theta$ of a monic cubic polynomial $f \in \mathbb{Z}[X]$ irreducible over
$\mathbb{Q}$, the monogenic order $\mathcal{O} = \mathbb{Z}[\theta]$ has discriminant
$\mathrm{disc}(\mathcal{O}) = \mathrm{disc}(f) = \prod_{0 \le i < j < 3} (\sigma_i(\theta) -
\sigma_j(\theta))^2$. -/
theorem monogenicCubicOrder_discr_eq_prod_sub_sq (hK : Module.finrank ℚ K = 3)
    (σ : Fin 3 ≃ (K →+* ℝ)) (θ : K) (hint : IsIntegral ℤ θ)
    (hgen : Algebra.adjoin ℚ ({θ} : Set K) = ⊤) :
    ((monogenicOrder θ hint hgen).discr : ℝ) =
      ((σ 0 θ - σ 1 θ) * (σ 0 θ - σ 2 θ) * (σ 1 θ - σ 2 θ)) ^ 2 := by
  let θ₀ : 𝓞 K := IsIntegralClosure.mk' (𝓞 K) θ hint
  have hθ₀_coe : (θ₀ : K) = θ := IsIntegralClosure.algebraMap_mk' (𝓞 K) θ hint
  let prim : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨θ₀, by rwa [hθ₀_coe]⟩
  let φ : Fin 3 → (K →ₐ[ℚ] ℂ) := fun i ↦ (Complex.ofRealHom.comp (σ i)).toRatAlgHom
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ σ.injective (RingHom.ext fun x ↦
      Complex.ofReal_injective (AlgHom.congr_fun hij x)), ?_⟩
    rw [Fintype.card_fin, AlgHom.card ℚ K ℂ, hK]
  let eℂ : Fin 3 ≃ (K →ₐ[ℚ] ℂ) := Equiv.ofBijective φ hφ_bij
  have hdim : prim.powerBasis.dim = 3 := by rw [← prim.powerBasis.finrank, hK]
  have hmin : minpoly ℤ prim.1 = minpoly ℤ θ := by
    change minpoly ℤ θ₀ = minpoly ℤ θ
    rw [← NumberField.RingOfIntegers.minpoly_coe θ₀, hθ₀_coe]
  rw [monogenicOrder_discr_eq_minpoly_discr θ hint hgen, ← hmin]
  apply Complex.ofReal_injective
  have hpb := congrArg (algebraMap ℚ ℂ) prim.discr_powerBasis_eq_minpoly_discr
  rw [← IsScalarTower.algebraMap_apply ℤ ℚ ℂ, eq_intCast] at hpb
  have hprod_pb := Algebra.discr_powerBasis_eq_prod ℚ ℂ prim.powerBasis ((finCongr hdim).trans eℂ)
  have hgen_θ : prim.powerBasis.gen = θ := prim.powerBasis_gen.trans hθ₀_coe
  rw [Complex.ofReal_intCast]
  change ((minpoly ℤ prim.1).discr : ℂ) = _
  rw [← hpb, hprod_pb, hgen_θ]
  have hg' : ∀ i : Fin prim.powerBasis.dim, ((finCongr hdim).trans eℂ) i θ =
      (σ (finCongr hdim i) θ : ℂ) := fun _ ↦ rfl
  simp_rw [hg']
  rw [prod_fin_three_ioi_sq hdim (fun k ↦ (σ k θ : ℂ))]
  push_cast; ring

end MonogenicOrder

end Papers.arxiv_2502_12754
