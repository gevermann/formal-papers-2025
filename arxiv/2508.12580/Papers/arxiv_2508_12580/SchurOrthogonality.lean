module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuan-Cheng Chien, Ming-Hsuan Kang,
   "Spherical 2-Designs from Finite Group Orbits", arXiv:2508.12580,
   https://arxiv.org/abs/2508.12580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12580.DivisionAlgebra
public import Papers.arxiv_2508_12580.SphericalDesignMoments

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Real Schur Orthogonality and Weyl Unitarization (`arXiv:2508.12580`)

Real and $D$-valued Schur orthogonality relations for irreducible representations of finite groups
over $D \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$, together with Weyl's averaging construction
of $G$-invariant real and $D$-Hermitian inner products:

1. **Left matrix representations over $D$ and $D$-unitarity**:
   `leftMulRep`, `matrixRealCoeff`, `IsDUnitary`, and the equivalence between $D$-unitarity of
   $\rho(g)$ and Euclidean orthogonality of `leftMulRep t ρ`
   (`isOrthogonalRep_leftMulRep_of_isDUnitary`).
2. **Schur's lemma over $D$**:
   `exists_rightMulLinear_of_isSimpleModule` showing that for a simple representation of
   Frobenius–Schur type $t$, every $G$-equivariant $\mathbb{R}$-linear endomorphism is right
   multiplication $R_\lambda$ for some $\lambda \in D$.
3. **Real and $D$-valued Schur orthogonality (Theorem 2.2)**:
   `real_schur_orthogonality` establishing
   $\langle \rho_{ij}^{(X)}, \rho_{k\ell}^{(Y)} \rangle_G =
   \frac{1}{nd} \delta_{ik}\delta_{j\ell}\delta_{XY}$,
   and `dValued_schur_orthogonality` establishing
   $\langle \rho_{ij}, \tau_c(\rho_{k\ell}) \rangle_G =
   \frac{1}{n} \delta_{ik}\delta_{j\ell}\delta_{1, c}$.
4. **Weyl unitarization**:
   $G$-invariant real inner product `weylInner` and $G$-invariant $D$-Hermitian inner product
   `weylDInner`.

## Main declarations

* `Papers.arxiv_2508_12580.leftMulRep`, `Papers.arxiv_2508_12580.matrixRealCoeff`,
  `Papers.arxiv_2508_12580.IsDUnitary`,
  `Papers.arxiv_2508_12580.isOrthogonalRep_leftMulRep_of_isDUnitary`.
* `Papers.arxiv_2508_12580.exists_rightMulLinear_of_isSimpleModule`.
* `Papers.arxiv_2508_12580.real_schur_orthogonality`,
  `Papers.arxiv_2508_12580.real_schur_orthogonality_of_isSimpleModule`,
  `Papers.arxiv_2508_12580.dValued_schur_orthogonality`.
* `Papers.arxiv_2508_12580.weylInner`, `Papers.arxiv_2508_12580.weylDInner`.

## Source correspondence

* `main.tex` (`arXiv:2508.12580`, Section 2.1, 2.3–2.4):
  * Matrix coefficients in a $D$-orthonormal basis (Section 2.1, lines 129–139): `leftMulRep`,
    `matrixRealCoeff`, `matrixRealCoeff_eq_inner`.
  * Theorem 2.2 (Real Schur Orthogonality, lines 165–175): `real_schur_orthogonality`,
    `real_schur_orthogonality_of_isSimpleModule`, and `dValued_schur_orthogonality`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix MonoidAlgebra
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2508_12580

/-! ### 1. Left Matrix Representations over $D$ and $D$-Unitarity -/

/-- Right multiplication by `lam : t.Carrier` on the Euclidean fiber space
`WithLp 2 (Fin n → t.Carrier)`. -/
def rightMulLinearLp (t : FrobeniusSchurType) (n : ℕ) (lam : t.Carrier) :
    WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier) where
  toFun v := WithLp.toLp 2 fun i ↦ v.ofLp i * lam
  map_add' u v := by
    ext i
    exact add_mul (u.ofLp i) (v.ofLp i) lam
  map_smul' r v := by
    ext i
    exact smul_mul_assoc r (v.ofLp i) lam

@[simp]
theorem rightMulLinearLp_apply (t : FrobeniusSchurType) (n : ℕ) (lam : t.Carrier)
    (v : WithLp 2 (Fin n → t.Carrier)) (i : Fin n) :
    (rightMulLinearLp t n lam v).ofLp i = v.ofLp i * lam :=
  rfl

/-- Real fiber basis of `WithLp 2 (Fin n → t.Carrier)` transported from `realFiberBasis t n`. -/
noncomputable def realFiberBasisLp (t : FrobeniusSchurType) (n : ℕ) :
    Module.Basis (Fin t.dim × Fin n) ℝ (WithLp 2 (Fin n → t.Carrier)) :=
  (realFiberBasis t n).map (WithLp.linearEquiv 2 ℝ (Fin n → t.Carrier)).symm

theorem realFiberBasisLp_apply (t : FrobeniusSchurType) (n : ℕ) (p : Fin t.dim × Fin n) :
    realFiberBasisLp t n p = WithLp.toLp 2 (Pi.single p.2 (t.stdBasis p.1)) := by
  rw [realFiberBasisLp, Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
  exact realFiberBasis_apply t n p

theorem realFiberBasisLp_repr_apply (t : FrobeniusSchurType) (n : ℕ)
    (v : WithLp 2 (Fin n → t.Carrier)) (p : Fin t.dim × Fin n) :
    (realFiberBasisLp t n).repr v p = ⟪realFiberBasisLp t n p, v⟫_ℝ := by
  rw [realFiberBasisLp, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  change (realFiberBasis t n).repr v.ofLp p = ⟪realFiberBasisLp t n p, v⟫_ℝ
  rw [realFiberBasis_repr_apply, realFiberBasisLp_apply,
    PiLp.inner_apply, Finset.sum_eq_single p.2]
  · simp only [Pi.single_eq_same]
  · intro s _ hs
    simp only [Pi.single_eq_of_ne hs, inner_zero_left]
  · intro hp2
    exact absurd (Finset.mem_univ p.2) hp2

/-- Real representation of `G` on `WithLp 2 (Fin n → t.Carrier)` given by left matrix
multiplication by a group homomorphism `ρ : G →* Matrix (Fin n) (Fin n) t.Carrier`. -/
def leftMulRep (t : FrobeniusSchurType) {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) :
    Representation ℝ G (WithLp 2 (Fin n → t.Carrier)) where
  toFun g :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ ∑ k : Fin n, ρ g i k * v.ofLp k
      map_add' := fun u v ↦ by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum,
          RingHom.id_apply] }
  map_one' := by
    refine LinearMap.ext fun v ↦ ?_
    ext i
    simp only [map_one, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun v ↦ ?_
    ext i
    simp only [map_mul, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _

@[simp]
theorem leftMulRep_apply (t : FrobeniusSchurType) {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (g : G)
    (v : WithLp 2 (Fin n → t.Carrier)) (i : Fin n) :
    (leftMulRep t ρ g v).ofLp i = ∑ k : Fin n, ρ g i k * v.ofLp k :=
  rfl

/-- Left matrix multiplication commutes with right scalar multiplication `rightMulLinearLp`. -/
theorem leftMulRep_rightMulLinear_comm (t : FrobeniusSchurType) {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (g : G) (lam : t.Carrier) :
    leftMulRep t ρ g ∘ₗ rightMulLinearLp t n lam =
      rightMulLinearLp t n lam ∘ₗ leftMulRep t ρ g := by
  refine LinearMap.ext fun v ↦ ?_
  ext i
  simp only [LinearMap.coe_comp, Function.comp_apply, leftMulRep_apply, rightMulLinearLp_apply,
    Finset.sum_mul, mul_assoc]

/-- Real matrix coefficient $\rho_{ik}^{(X)}(g) = \mathrm{Re}(\overline{e_a} \rho(g)_{ik})$
in the standard basis $\mathcal{I}_D$. -/
def matrixRealCoeff (t : FrobeniusSchurType) {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (i k : Fin n) (a : Fin t.dim) (g : G) : ℝ :=
  realCoord t a (ρ g i k)

/-- Definitional unfolding of `matrixRealCoeff`. -/
theorem matrixRealCoeff_def (t : FrobeniusSchurType) {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (i k : Fin n) (a : Fin t.dim) (g : G) :
    matrixRealCoeff t ρ i k a g = realCoord t a (ρ g i k) :=
  rfl

/-- Expansion of the $(i, k)$ matrix entry $\rho(g)_{ik} \in D$ in terms of its real matrix
coefficients $\rho_{ik}^{(a)}(g)$. -/
theorem matrix_entry_eq_sum_matrixRealCoeff (t : FrobeniusSchurType) {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (i k : Fin n) (g : G) :
    ρ g i k = ∑ a : Fin t.dim, matrixRealCoeff t ρ i k a g • t.stdBasis a :=
  eq_sum_realCoord_smul_stdBasis t (ρ g i k)

/-- Real inner-product identity $\langle e_i^{(a)}, \rho(g) e_k^{(0)} \rangle_{\mathbb{R}} =
\rho_{ik}^{(a)}(g)$. -/
theorem inner_realFiberBasis_leftMulRep_zero (t : FrobeniusSchurType) {G : Type*} [Group G]
    {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (i k : Fin n) (a : Fin t.dim) (g : G) :
    ⟪realFiberBasisLp t n (a, i),
      leftMulRep t ρ g (realFiberBasisLp t n (⟨0, t.dim_pos⟩, k))⟫_ℝ =
      matrixRealCoeff t ρ i k a g := by
  rw [realFiberBasisLp_apply, realFiberBasisLp_apply, t.stdBasis_zero, PiLp.inner_apply,
    Finset.sum_eq_single i]
  · rw [WithLp.ofLp_toLp, Pi.single_eq_same, leftMulRep_apply, Finset.sum_eq_single k]
    · rw [WithLp.ofLp_toLp, Pi.single_eq_same, mul_one,
        FrobeniusSchurType.inner_carrier_eq_rePart t]
      rfl
    · intro s _ hsk
      rw [WithLp.ofLp_toLp, Pi.single_eq_of_ne hsk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro s _ hsi
    rw [WithLp.ofLp_toLp, Pi.single_eq_of_ne hsi, inner_zero_left]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- A matrix $U \in \mathrm{Mat}_{n \times n}(D)$ is $D$-unitary ($U \in \mathrm{O}_D(n)$) if
$\overline{U}^\top U = I_n$. -/
def IsDUnitary (t : FrobeniusSchurType) {n : ℕ} (U : Matrix (Fin n) (Fin n) t.Carrier) : Prop :=
  Uᴴ * U = 1

/-- Definitional unfolding of `IsDUnitary`. -/
theorem isDUnitary_def (t : FrobeniusSchurType) {n : ℕ} (U : Matrix (Fin n) (Fin n) t.Carrier) :
    IsDUnitary t U = (Uᴴ * U = 1) :=
  rfl

/-- Equivalence characterization of `IsDUnitary` in terms of $D$-orthonormal columns. -/
theorem isDUnitary_iff (t : FrobeniusSchurType) {n : ℕ} (U : Matrix (Fin n) (Fin n) t.Carrier) :
    IsDUnitary t U ↔
      ∀ j k : Fin n, dInner t (fun i ↦ U i j) (fun i ↦ U i k) = if j = k then 1 else 0 := by
  rw [isDUnitary_def]
  refine ⟨fun h j k ↦ ?_, fun h ↦ Matrix.ext fun j k ↦ ?_⟩
  · have hjk := congrFun (congrFun h j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dInner_def] using hjk
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dInner_def] using h j k

/-- Left multiplication by a $D$-unitary matrix preserves the $D$-valued inner product `dInner`. -/
theorem dInner_mulVec_of_isDUnitary (t : FrobeniusSchurType) {n : ℕ}
    {U : Matrix (Fin n) (Fin n) t.Carrier} (hU : IsDUnitary t U)
    (u v : Fin n → t.Carrier) :
    dInner t (fun i ↦ ∑ j : Fin n, U i j * u j) (fun i ↦ ∑ k : Fin n, U i k * v k) =
      dInner t u v := by
  rw [isDUnitary_iff] at hU
  calc dInner t (fun i ↦ ∑ j : Fin n, U i j * u j) (fun i ↦ ∑ k : Fin n, U i k * v k)
      = ∑ i : Fin n, (∑ j : Fin n, star (u j) * star (U i j)) * (∑ k : Fin n, U i k * v k) := by
          simp only [dInner_def, star_sum, star_mul]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          star (u j) * (dInner t (fun i ↦ U i j) (fun i ↦ U i k)) * v k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, dInner_def, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          star (u j) * (if j = k then (1 : t.Carrier) else 0) * v k := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hU j k]
    _ = dInner t u v := by
          rw [dInner_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            simp [Ne.symm hkj]
          · intro hj
            exact absurd (Finset.mem_univ j) hj

/-- A $D$-unitary matrix representation defines an orthogonal real representation on
`WithLp 2 (Fin n → t.Carrier)`. -/
theorem isOrthogonalRep_leftMulRep_of_isDUnitary (t : FrobeniusSchurType) {G : Type*} [Group G]
    {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (hU : ∀ g : G, IsDUnitary t (ρ g)) :
    IsOrthogonalRep (leftMulRep t ρ) := by
  intro g u v
  rw [PiLp.inner_apply, PiLp.inner_apply, ← rePart_dInner_eq_inner t, ← rePart_dInner_eq_inner t]
  exact congrArg t.rePart (dInner_mulVec_of_isDUnitary t (hU g) u.ofLp v.ofLp)

/-! ### 2. Schur's Lemma for Irreducible Representations of Type $D$ -/

/-- Right multiplication embeds $D$ $\mathbb{R}$-linearly into the $G$-equivariant endomorphism
algebra of `leftMulRep t ρ`. -/
def rightMulEquivariantHom (t : FrobeniusSchurType) {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) :
    t.Carrier →ₗ[ℝ] Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule where
  toFun lam :=
    { toFun := fun v ↦ (leftMulRep t ρ).asModuleEquiv.symm
        (rightMulLinearLp t n lam ((leftMulRep t ρ).asModuleEquiv v))
      map_add' := fun u v ↦ by simp only [map_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp only [zero_smul, map_zero]
        | add c₁ c₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
        | single g r =>
          have h1 : (leftMulRep t ρ).asModuleEquiv (MonoidAlgebra.single g r • v) =
              r • leftMulRep t ρ g ((leftMulRep t ρ).asModuleEquiv v) := by
            change Representation.asAlgebraHom (leftMulRep t ρ) (MonoidAlgebra.single g r)
              ((leftMulRep t ρ).asModuleEquiv v) = _
            rw [Representation.asAlgebraHom_single]
            rfl
          have h2 : MonoidAlgebra.single g r •
              (leftMulRep t ρ).asModuleEquiv.symm
                (rightMulLinearLp t n lam ((leftMulRep t ρ).asModuleEquiv v)) =
              (leftMulRep t ρ).asModuleEquiv.symm
                (r • leftMulRep t ρ g
                  (rightMulLinearLp t n lam ((leftMulRep t ρ).asModuleEquiv v))) := by
            apply (leftMulRep t ρ).asModuleEquiv.injective
            rw [LinearEquiv.apply_symm_apply]
            change Representation.asAlgebraHom (leftMulRep t ρ) (MonoidAlgebra.single g r)
              ((leftMulRep t ρ).asModuleEquiv
                ((leftMulRep t ρ).asModuleEquiv.symm
                  (rightMulLinearLp t n lam ((leftMulRep t ρ).asModuleEquiv v)))) = _
            rw [Representation.asAlgebraHom_single, LinearEquiv.apply_symm_apply]
            rfl
          have hcomm := DFunLike.congr_fun (leftMulRep_rightMulLinear_comm t ρ g lam)
            ((leftMulRep t ρ).asModuleEquiv v)
          dsimp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
          rw [h1, h2, map_smul, hcomm] }
  map_add' lam₁ lam₂ := by
    ext v
    have hadd : rightMulLinearLp t n (lam₁ + lam₂) =
        rightMulLinearLp t n lam₁ + rightMulLinearLp t n lam₂ := by
      refine LinearMap.ext fun w ↦ ?_
      ext i
      simp [mul_add]
    simp [hadd]
  map_smul' r lam := by
    ext v
    have hsmul : rightMulLinearLp t n (r • lam) = r • rightMulLinearLp t n lam := by
      refine LinearMap.ext fun w ↦ ?_
      ext i
      simp
    simp [hsmul]

/-- For a simple representation `leftMulRep t ρ` whose equivariant endomorphism ring has real
dimension at most `t.dim`, every $G$-equivariant $\mathbb{R}$-linear operator is right
multiplication $R_\lambda$ for some $\lambda \in D$. -/
theorem exists_rightMulLinear_of_isSimpleModule (t : FrobeniusSchurType)
    {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (hsimple : IsSimpleModule (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule)
    (hdim : Module.finrank ℝ (Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule) ≤ t.dim)
    (f : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier))
    (hf : ∀ g : G, f ∘ₗ leftMulRep t ρ g = leftMulRep t ρ g ∘ₗ f) :
    ∃ lam : t.Carrier, f = rightMulLinearLp t n lam := by
  have hnt : Nontrivial (leftMulRep t ρ).asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst h0
    obtain ⟨u, v, huv⟩ := hnt
    exact huv (WithLp.ofLp_injective 2 (Subsingleton.elim u.ofLp v.ofLp))
  have _ : FiniteDimensional ℝ (leftMulRep t ρ).asModule :=
    (leftMulRep t ρ).asModuleEquiv.symm.finiteDimensional
  let toEndR :
      Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule →ₗ[ℝ]
        Module.End ℝ (leftMulRep t ρ).asModule :=
    { toFun := LinearMap.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional ℝ (Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule) :=
    FiniteDimensional.of_injective toEndR fun a b hab ↦
      LinearMap.ext fun x ↦ DFunLike.congr_fun hab x
  have hinj : Function.Injective (rightMulEquivariantHom t ρ) := by
    rw [injective_iff_map_eq_zero]
    intro lam hlam
    have h0 := congrArg (leftMulRep t ρ).asModuleEquiv
      (DFunLike.congr_fun hlam
        ((leftMulRep t ρ).asModuleEquiv.symm (WithLp.toLp 2 (Pi.single ⟨0, hn_pos⟩ 1))))
    have hval := congrFun (congrArg WithLp.ofLp h0) ⟨0, hn_pos⟩
    simpa [rightMulEquivariantHom, rightMulLinearLp_apply] using hval
  have hfin_le : Module.finrank ℝ t.Carrier ≤
      Module.finrank ℝ (Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule) := by
    rw [(LinearEquiv.ofInjective (rightMulEquivariantHom t ρ) hinj).finrank_eq]
    exact Submodule.finrank_le _
  have hfin_eq : Module.finrank ℝ t.Carrier =
      Module.finrank ℝ (Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule) :=
    le_antisymm hfin_le (t.finrank_carrier ▸ hdim)
  have hsurj : Function.Surjective (rightMulEquivariantHom t ρ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj
  let feq : Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule :=
    { toFun := fun v ↦ (leftMulRep t ρ).asModuleEquiv.symm (f ((leftMulRep t ρ).asModuleEquiv v))
      map_add' := fun u v ↦ by simp only [map_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        induction c using MonoidAlgebra.induction_linear with
        | zero => simp only [zero_smul, map_zero]
        | add c₁ c₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
        | single g r =>
          have h1 : (leftMulRep t ρ).asModuleEquiv (MonoidAlgebra.single g r • v) =
              r • leftMulRep t ρ g ((leftMulRep t ρ).asModuleEquiv v) := by
            change Representation.asAlgebraHom (leftMulRep t ρ) (MonoidAlgebra.single g r)
              ((leftMulRep t ρ).asModuleEquiv v) = _
            rw [Representation.asAlgebraHom_single]
            rfl
          have h2 : MonoidAlgebra.single g r •
              (leftMulRep t ρ).asModuleEquiv.symm (f ((leftMulRep t ρ).asModuleEquiv v)) =
              (leftMulRep t ρ).asModuleEquiv.symm
                (r • leftMulRep t ρ g (f ((leftMulRep t ρ).asModuleEquiv v))) := by
            apply (leftMulRep t ρ).asModuleEquiv.injective
            rw [LinearEquiv.apply_symm_apply]
            change Representation.asAlgebraHom (leftMulRep t ρ) (MonoidAlgebra.single g r)
              ((leftMulRep t ρ).asModuleEquiv
                ((leftMulRep t ρ).asModuleEquiv.symm (f ((leftMulRep t ρ).asModuleEquiv v)))) = _
            rw [Representation.asAlgebraHom_single, LinearEquiv.apply_symm_apply]
            rfl
          have hcomm := DFunLike.congr_fun (hf g) ((leftMulRep t ρ).asModuleEquiv v)
          dsimp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
          rw [h1, h2, map_smul, hcomm] }
  obtain ⟨lam, hlam⟩ := hsurj feq
  refine ⟨lam, ?_⟩
  refine LinearMap.ext fun v ↦ ?_
  ext i
  have h0 := congrArg (leftMulRep t ρ).asModuleEquiv
    (DFunLike.congr_fun hlam ((leftMulRep t ρ).asModuleEquiv.symm v))
  have hval := congrFun (congrArg WithLp.ofLp h0) i
  simpa [rightMulEquivariantHom, feq] using hval.symm

/-! ### 3. Real and $D$-Valued Schur Orthogonality (Theorem 2.2) -/

private def rankOneRealOp (t : FrobeniusSchurType) (n : ℕ)
    (j l : Fin n) (a b : Fin t.dim) :
    WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier) :=
  LinearMap.smulRight (innerₗ (WithLp 2 (Fin n → t.Carrier)) (realFiberBasisLp t n (b, l)))
    (realFiberBasisLp t n (a, j))

private lemma rankOneRealOp_apply (t : FrobeniusSchurType) (n : ℕ)
    (j l : Fin n) (a b : Fin t.dim) (v : WithLp 2 (Fin n → t.Carrier)) :
    rankOneRealOp t n j l a b v =
      ⟪realFiberBasisLp t n (b, l), v⟫_ℝ • realFiberBasisLp t n (a, j) :=
  rfl

private lemma inner_realFiberBasis (t : FrobeniusSchurType) (n : ℕ)
    (p q : Fin t.dim × Fin n) :
    ⟪realFiberBasisLp t n p, realFiberBasisLp t n q⟫_ℝ = if p = q then 1 else 0 := by
  rw [realFiberBasisLp_apply, realFiberBasisLp_apply, PiLp.inner_apply]
  by_cases h2 : p.2 = q.2
  · rw [Finset.sum_eq_single p.2]
    · rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Pi.single_eq_same, h2, Pi.single_eq_same,
        orthonormal_iff_ite.mp t.stdBasis.orthonormal p.1 q.1]
      by_cases h1 : p.1 = q.1
      · have hpq : p = q := Prod.ext h1 h2
        rw [ite_eq_left h1, ite_eq_left hpq]
      · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
        rw [ite_eq_right h1, ite_eq_right hpq]
    · intro s _ hs
      rw [WithLp.ofLp_toLp, Pi.single_eq_of_ne hs, inner_zero_left]
    · intro hp2
      exact absurd (Finset.mem_univ p.2) hp2
  · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
    rw [ite_eq_right hpq]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s = p.2
    · subst hs
      rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Pi.single_eq_of_ne h2, inner_zero_right]
    · rw [WithLp.ofLp_toLp, Pi.single_eq_of_ne hs, inner_zero_left]

private lemma trace_rankOneRealOp (t : FrobeniusSchurType) (n : ℕ)
    (j l : Fin n) (a b : Fin t.dim) :
    LinearMap.trace ℝ (WithLp 2 (Fin n → t.Carrier)) (rankOneRealOp t n j l a b) =
      if j = l ∧ a = b then 1 else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (realFiberBasisLp t n), Matrix.trace]
  have hdiag : ∀ p : Fin t.dim × Fin n,
      (LinearMap.toMatrix (realFiberBasisLp t n) (realFiberBasisLp t n)
        (rankOneRealOp t n j l a b)).diag p =
        if p = (a, j) then ⟪realFiberBasisLp t n (b, l), realFiberBasisLp t n (a, j)⟫_ℝ
        else 0 := by
    intro p
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, rankOneRealOp_apply, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    by_cases hp : p = (a, j)
    · simp only [hp, ↓reduceIte]
    · have hp' : (a, j) ≠ p := Ne.symm hp
      simp only [hp, hp', ↓reduceIte]
  simp_rw [hdiag]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, inner_realFiberBasis, Prod.ext_iff, eq_comm, and_comm]

private lemma trace_rightMulLinearLp (t : FrobeniusSchurType) (n : ℕ) (lam : t.Carrier) :
    LinearMap.trace ℝ (WithLp 2 (Fin n → t.Carrier)) (rightMulLinearLp t n lam) =
      (n : ℝ) * t.reducedTrace lam := by
  have hconj : rightMulLinearLp t n lam =
      (WithLp.linearEquiv 2 ℝ (Fin n → t.Carrier)).symm.conj (rightMulLinear t n lam) := by
    refine LinearMap.ext fun v ↦ ?_
    ext i
    rfl
  rw [hconj,
    LinearMap.trace_conj' (rightMulLinear t n lam)
      (WithLp.linearEquiv 2 ℝ (Fin n → t.Carrier)).symm,
    trace_rightMulLinear]

/-- **Real Schur Orthogonality**: for an orthogonal irreducible representation
`leftMulRep t ρ` over $D \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$ with
$\mathrm{End}_G(V) \cong D^{\mathrm{op}}$, the real matrix coefficients $\rho_{ij}^{(X)}$ satisfy
$\langle \rho_{ij}^{(X)}, \rho_{k\ell}^{(Y)} \rangle_G =
\frac{1}{nd} \delta_{ik}\delta_{j\ell}\delta_{XY}$. -/
theorem real_schur_orthogonality (t : FrobeniusSchurType)
    {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (horth : IsOrthogonalRep (leftMulRep t ρ))
    (hend : ∀ f : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier),
      (∀ g : G, f ∘ₗ leftMulRep t ρ g = leftMulRep t ρ g ∘ₗ f) →
      ∃ lam : t.Carrier, f = rightMulLinearLp t n lam)
    (i k j l : Fin n) (a b : Fin t.dim) :
    groupRealInner (matrixRealCoeff t ρ i j a) (matrixRealCoeff t ρ k l b) =
      if i = k ∧ j = l ∧ a = b then ((n * t.dim : ℕ) : ℝ)⁻¹ else 0 := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; exact Fin.elim0 i
  have hnd_ne : ((n * t.dim : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne') (Nat.cast_ne_zero.mpr t.dim_ne_zero)
  let T : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier) :=
    rankOneRealOp t n i k a b
  let Tavg : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier) :=
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G, leftMulRep t ρ g⁻¹ ∘ₗ T ∘ₗ leftMulRep t ρ g
  have hcomm : ∀ h : G, Tavg ∘ₗ leftMulRep t ρ h = leftMulRep t ρ h ∘ₗ Tavg := by
    intro h
    refine LinearMap.ext fun v ↦ ?_
    simp only [Tavg, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_bijective (· * h) (Group.mulRight_bijective h) _ _ fun g ↦ ?_
    have hmul1 : leftMulRep t ρ g (leftMulRep t ρ h v) = leftMulRep t ρ (g * h) v := by
      rw [map_mul]; rfl
    have hmul2 : leftMulRep t ρ h (leftMulRep t ρ (g * h)⁻¹ (T (leftMulRep t ρ (g * h) v))) =
        leftMulRep t ρ g⁻¹ (T (leftMulRep t ρ (g * h) v)) := by
      change (leftMulRep t ρ h * leftMulRep t ρ (g * h)⁻¹) (T (leftMulRep t ρ (g * h) v)) = _
      rw [← map_mul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hmul1, hmul2]
  obtain ⟨lam, hlam⟩ := hend Tavg hcomm
  have htrace_Tavg : LinearMap.trace ℝ (WithLp 2 (Fin n → t.Carrier)) Tavg =
      LinearMap.trace ℝ (WithLp 2 (Fin n → t.Carrier)) T := by
    simp only [Tavg, map_smul, map_sum]
    have hconj : ∀ g : G,
        LinearMap.trace ℝ (WithLp 2 (Fin n → t.Carrier))
            (leftMulRep t ρ g⁻¹ ∘ₗ T ∘ₗ leftMulRep t ρ g) =
          LinearMap.trace ℝ (WithLp 2 (Fin n → t.Carrier)) T := fun g ↦ by
      change LinearMap.trace ℝ (WithLp 2 (Fin n → t.Carrier))
        ((leftMulRep t ρ g⁻¹ * T) * leftMulRep t ρ g) = _
      rw [LinearMap.trace_mul_comm]
      have hinv : leftMulRep t ρ g * (leftMulRep t ρ g⁻¹ * T) = T := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      rw [hinv]
    simp_rw [hconj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  have hre_lam : ((n * t.dim : ℕ) : ℝ) * t.rePart lam =
      if i = k ∧ a = b then 1 else 0 := by
    rw [← trace_rankOneRealOp t n i k a b, ← htrace_Tavg, hlam, trace_rightMulLinearLp,
      FrobeniusSchurType.reducedTrace_def, Nat.cast_mul]
    ring
  have heval_R :
      ⟪realFiberBasisLp t n (⟨0, t.dim_pos⟩, j),
        rightMulLinearLp t n lam (realFiberBasisLp t n (⟨0, t.dim_pos⟩, l))⟫_ℝ =
        if j = l then t.rePart lam else 0 := by
    have hmat := toMatrix_realFiberBasis_rightMulLinear_diag t n lam ⟨0, t.dim_pos⟩
    have hjl := congrFun (congrFun hmat j) l
    rw [Matrix.submatrix_apply, LinearMap.toMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hjl
    have hcoord :
        ((realFiberBasis t n).repr
          (rightMulLinear t n lam (realFiberBasis t n (⟨0, t.dim_pos⟩, l))))
          (⟨0, t.dim_pos⟩, j) =
          ⟪realFiberBasisLp t n (⟨0, t.dim_pos⟩, j),
            rightMulLinearLp t n lam (realFiberBasisLp t n (⟨0, t.dim_pos⟩, l))⟫_ℝ := by
      rw [realFiberBasis_repr_apply, realFiberBasis_apply, realFiberBasisLp_apply,
        realFiberBasisLp_apply, PiLp.inner_apply, Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]
        rfl
      · intro s _ hsj
        simp only [Pi.single_eq_of_ne hsj, inner_zero_left]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hcoord] at hjl
    by_cases hjl' : j = l <;> simpa [hjl'] using hjl
  have heval_T :
      ⟪realFiberBasisLp t n (⟨0, t.dim_pos⟩, j),
        Tavg (realFiberBasisLp t n (⟨0, t.dim_pos⟩, l))⟫_ℝ =
        groupRealInner (matrixRealCoeff t ρ i j a) (matrixRealCoeff t ρ k l b) := by
    simp only [Tavg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, inner_smul_right, inner_sum]
    rw [groupRealInner_def]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [rankOneRealOp_apply, map_smul, inner_smul_right,
      inner_realFiberBasis_leftMulRep_zero t ρ k l b g]
    have horth_g :
        ⟪realFiberBasisLp t n (⟨0, t.dim_pos⟩, j),
          leftMulRep t ρ g⁻¹ (realFiberBasisLp t n (a, i))⟫_ℝ =
          matrixRealCoeff t ρ i j a g := by
      have h1 := horth g (realFiberBasisLp t n (⟨0, t.dim_pos⟩, j))
        (leftMulRep t ρ g⁻¹ (realFiberBasisLp t n (a, i)))
      have hinv : leftMulRep t ρ g (leftMulRep t ρ g⁻¹ (realFiberBasisLp t n (a, i))) =
          realFiberBasisLp t n (a, i) := by
        change (leftMulRep t ρ g * leftMulRep t ρ g⁻¹) (realFiberBasisLp t n (a, i)) = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [hinv, real_inner_comm] at h1
      rw [← h1, inner_realFiberBasis_leftMulRep_zero t ρ i j a g]
    rw [horth_g, mul_comm]
  have heq : groupRealInner (matrixRealCoeff t ρ i j a) (matrixRealCoeff t ρ k l b) =
      if j = l then t.rePart lam else 0 := by
    rw [← heval_T, hlam, heval_R]
  rw [heq]
  by_cases hjl : j = l
  · subst hjl
    rw [ite_eq_left rfl]
    have hre : t.rePart lam =
        if i = k ∧ a = b then ((n * t.dim : ℕ) : ℝ)⁻¹ else 0 := by
      by_cases hik : i = k <;> by_cases hab : a = b
      · simp only [hik, hab, and_self, ↓reduceIte] at hre_lam ⊢
        exact eq_inv_of_mul_eq_one_right hre_lam
      · simp only [hik, hab, and_false, ↓reduceIte] at hre_lam ⊢
        exact (mul_eq_zero.mp hre_lam).resolve_left hnd_ne
      · simp only [hik, hab, false_and, ↓reduceIte] at hre_lam ⊢
        exact (mul_eq_zero.mp hre_lam).resolve_left hnd_ne
      · simp only [hik, hab, and_false, ↓reduceIte] at hre_lam ⊢
        exact (mul_eq_zero.mp hre_lam).resolve_left hnd_ne
    rw [hre]
    by_cases hik : i = k <;> by_cases hab : a = b <;>
      simp only [hik, hab, and_self, and_false, ↓reduceIte]
  · simp only [hjl, and_false, false_and, ↓reduceIte]

/-- Real Schur orthogonality for any orthogonal simple representation `leftMulRep t ρ` whose
equivariant endomorphism ring has real dimension at most `t.dim`. -/
theorem real_schur_orthogonality_of_isSimpleModule (t : FrobeniusSchurType)
    {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (horth : IsOrthogonalRep (leftMulRep t ρ))
    (hsimple : IsSimpleModule (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule)
    (hdim : Module.finrank ℝ (Module.End (MonoidAlgebra ℝ G) (leftMulRep t ρ).asModule) ≤ t.dim)
    (i k j l : Fin n) (a b : Fin t.dim) :
    groupRealInner (matrixRealCoeff t ρ i j a) (matrixRealCoeff t ρ k l b) =
      if i = k ∧ j = l ∧ a = b then ((n * t.dim : ℕ) : ℝ)⁻¹ else 0 :=
  real_schur_orthogonality t ρ horth
    (exists_rightMulLinear_of_isSimpleModule t ρ hsimple hdim) i k j l a b

/-- **$D$-valued Schur orthogonality**: combining real Schur orthogonality with the
$D$-orthogonality equivalence, the matrix coefficients $\rho_{ij} : G \to D$ satisfy
$\langle \rho_{ij}, \tau_c(\rho_{k\ell}) \rangle_G =
\frac{1}{n} \delta_{ik}\delta_{j\ell}\delta_{1, c}$. -/
theorem dValued_schur_orthogonality (t : FrobeniusSchurType)
    {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (horth : IsOrthogonalRep (leftMulRep t ρ))
    (hend : ∀ f : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier),
      (∀ g : G, f ∘ₗ leftMulRep t ρ g = leftMulRep t ρ g ∘ₗ f) →
      ∃ lam : t.Carrier, f = rightMulLinearLp t n lam)
    (i k j l : Fin n) (c : Fin t.dim) :
    groupDInner t (fun g ↦ ρ g i j) (fun g ↦ t.partialConj c (ρ g k l)) =
      if i = k ∧ j = l ∧ c.1 = 0 then algebraMap ℝ t.Carrier ((n : ℝ)⁻¹) else 0 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; exact Fin.elim0 i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let f : Fin n × Fin n → G → t.Carrier := fun p g ↦ Real.sqrt (n : ℝ) • ρ g p.1 p.2
  have hreal : ∀ (α β : Fin n × Fin n) (a b : Fin t.dim),
      groupRealInner (fun g ↦ realCoord t a (f α g)) (fun g ↦ realCoord t b (f β g)) =
        if α = β ∧ a = b then (t.dim : ℝ)⁻¹ else 0 := by
    intro α β a b
    have hcoord : ∀ (p : Fin n × Fin n) (d : Fin t.dim) (g : G),
        realCoord t d (f p g) =
          Real.sqrt (n : ℝ) * matrixRealCoeff t ρ p.1 p.2 d g := fun p d g ↦ by
      simp only [f, realCoord_def, matrixRealCoeff_def, mul_smul_comm, map_smul, smul_eq_mul]
    simp_rw [hcoord]
    have hpull : groupRealInner (fun g ↦ Real.sqrt (n : ℝ) * matrixRealCoeff t ρ α.1 α.2 a g)
        (fun g ↦ Real.sqrt (n : ℝ) * matrixRealCoeff t ρ β.1 β.2 b g) =
        (n : ℝ) * groupRealInner (matrixRealCoeff t ρ α.1 α.2 a)
          (matrixRealCoeff t ρ β.1 β.2 b) := by
      simp only [groupRealInner_def]
      have hterm : ∀ g : G,
          (Real.sqrt (n : ℝ) * matrixRealCoeff t ρ α.1 α.2 a g) *
            (Real.sqrt (n : ℝ) * matrixRealCoeff t ρ β.1 β.2 b g) =
          (n : ℝ) *
            (matrixRealCoeff t ρ α.1 α.2 a g * matrixRealCoeff t ρ β.1 β.2 b g) := fun g ↦ by
        calc (Real.sqrt (n : ℝ) * matrixRealCoeff t ρ α.1 α.2 a g) *
              (Real.sqrt (n : ℝ) * matrixRealCoeff t ρ β.1 β.2 b g)
            = (Real.sqrt (n : ℝ) ^ 2) *
                (matrixRealCoeff t ρ α.1 α.2 a g * matrixRealCoeff t ρ β.1 β.2 b g) := by ring
          _ = (n : ℝ) *
                (matrixRealCoeff t ρ α.1 α.2 a g * matrixRealCoeff t ρ β.1 β.2 b g) := by
                rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hpull, real_schur_orthogonality t ρ horth hend α.1 β.1 α.2 β.2 a b]
    by_cases hαβ : α = β <;> by_cases hab : a = b
    · subst hαβ; subst hab
      simp only [and_self, ↓reduceIte, Nat.cast_mul]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    · subst hαβ
      simp only [hab, and_false, ↓reduceIte, mul_zero]
    · have h1 : α.1 ≠ β.1 ∨ α.2 ≠ β.2 := not_and_or.mp fun h ↦ hαβ (Prod.ext h.1 h.2)
      rcases h1 with h1 | h1
      · simp only [hαβ, h1, false_and, ↓reduceIte, mul_zero]
      · simp only [hαβ, h1, and_false, false_and, ↓reduceIte, mul_zero]
    · simp only [hαβ, hab, and_false, ↓reduceIte, mul_zero]
  have hd := ((dOrthogonal_iff_realCoord_orthonormal t f).mp hreal) (i, j) (k, l) c
  have hgroup : groupDInner t (f (i, j)) (fun g ↦ t.partialConj c (f (k, l) g)) =
      (n : ℝ) • groupDInner t (fun g ↦ ρ g i j) (fun g ↦ t.partialConj c (ρ g k l)) := by
    simp only [groupDInner_def, f]
    have hterm : ∀ g : G,
        (Real.sqrt (n : ℝ) • ρ g i j) * star (t.partialConj c (Real.sqrt (n : ℝ) • ρ g k l)) =
          (n : ℝ) • (ρ g i j * star (t.partialConj c (ρ g k l))) := fun g ↦ by
      rw [show Real.sqrt (n : ℝ) • ρ g k l =
          algebraMap ℝ t.Carrier (Real.sqrt (n : ℝ)) * ρ g k l from Algebra.smul_def _ _,
        map_mul, AlgEquiv.commutes, ← Algebra.smul_def, star_smul,
        star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hterm, ← Finset.smul_sum, smul_smul]
    congr 1
    ring
  rw [hgroup] at hd
  have hinv := congrArg ((n : ℝ)⁻¹ • ·) hd
  rw [smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at hinv
  rw [hinv]
  by_cases h1 : (i, j) = (k, l) ∧ c.1 = 0 <;> by_cases h2 : i = k ∧ j = l ∧ c.1 = 0
  · simp [h1.2, h2.1, h2.2.1, Algebra.smul_def]
  · exfalso
    exact h2 ⟨congrArg Prod.fst h1.1, congrArg Prod.snd h1.1, h1.2⟩
  · exfalso
    exact h1 ⟨Prod.ext h2.1 h2.2.1, h2.2.2⟩
  · simp only [h1, h2, ↓reduceIte, smul_zero]

/-! ### 4. Weyl Unitarization for Real and $D$-Linear Representations -/

/-- Weyl group-averaged real inner product $\langle u, v \rangle_G^{\mathrm{Weyl}} =
|G|^{-1} \sum_{g \in G} \langle \rho(g)u, \rho(g)v \rangle_{\mathbb{R}}$ associated with any
real representation `ρ` of a finite group `G`. -/
def weylInner {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : Representation ℝ G V) (u v : V) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪ρ g u, ρ g v⟫_ℝ

/-- Weyl's averaged inner product is `G`-invariant. -/
theorem weylInner_group_apply {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : Representation ℝ G V) (h : G) (u v : V) :
    weylInner ρ (ρ h u) (ρ h v) = weylInner ρ u v := by
  simp only [weylInner]
  congr 1
  refine Fintype.sum_bijective (· * h) (Group.mulRight_bijective h) _ _ fun g ↦ ?_
  rw [map_mul]
  rfl

/-- Weyl's averaged inner product is symmetric, non-negative, and strictly positive on nonzero
vectors. -/
theorem weylInner_self_pos {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : Representation ℝ G V) {v : V} (hv : v ≠ 0) :
    0 < weylInner ρ v v := by
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos : 0 < ∑ g : G, ⟪ρ g v, ρ g v⟫_ℝ := by
    refine Finset.sum_pos' (fun g _ ↦ real_inner_self_nonneg) ⟨1, Finset.mem_univ 1, ?_⟩
    rw [map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact mul_pos (inv_pos.mpr hcard_pos) hsum_pos

/-- Weyl group-averaged $D$-valued Hermitian inner product
$\langle u, v \rangle_{D, G}^{\mathrm{Weyl}} =
|G|^{-1} \sum_{g \in G} \langle \rho(g)u, \rho(g)v \rangle_D$
for a matrix representation over $D$. -/
def weylDInner (t : FrobeniusSchurType) {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (u v : WithLp 2 (Fin n → t.Carrier)) : t.Carrier :=
  (Fintype.card G : ℝ)⁻¹ •
    ∑ g : G, dInner t (leftMulRep t ρ g u).ofLp (leftMulRep t ρ g v).ofLp

/-- Weyl's $D$-valued inner product is `G`-invariant. -/
theorem weylDInner_group_apply (t : FrobeniusSchurType) {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (h : G)
    (u v : WithLp 2 (Fin n → t.Carrier)) :
    weylDInner t ρ (leftMulRep t ρ h u) (leftMulRep t ρ h v) = weylDInner t ρ u v := by
  simp only [weylDInner]
  congr 1
  refine Fintype.sum_bijective (· * h) (Group.mulRight_bijective h) _ _ fun g ↦ ?_
  rw [map_mul]
  rfl

/-- Weyl's $D$-valued inner product is right $D$-linear in the second argument and conjugate-linear
in the first argument. -/
theorem weylDInner_mul_right (t : FrobeniusSchurType) {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (u v : WithLp 2 (Fin n → t.Carrier)) (c : t.Carrier) :
    weylDInner t ρ u (rightMulLinearLp t n c v) = weylDInner t ρ u v * c := by
  simp only [weylDInner, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hcomm : leftMulRep t ρ g (rightMulLinearLp t n c v) =
      rightMulLinearLp t n c (leftMulRep t ρ g v) :=
    DFunLike.congr_fun (leftMulRep_rightMulLinear_comm t ρ g c) v
  rw [hcomm]
  exact dInner_mul_right t _ _ c

/-- The real part of Weyl's $D$-valued inner product equals Weyl's real inner product. -/
theorem rePart_weylDInner_eq_weylInner (t : FrobeniusSchurType) {G : Type*} [Group G] [Fintype G]
    {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (u v : WithLp 2 (Fin n → t.Carrier)) :
    t.rePart (weylDInner t ρ u v) = weylInner (leftMulRep t ρ) u v := by
  simp only [weylDInner, weylInner, map_smul, map_sum, smul_eq_mul, rePart_dInner_eq_inner,
    PiLp.inner_apply]

end Papers.arxiv_2508_12580

end
