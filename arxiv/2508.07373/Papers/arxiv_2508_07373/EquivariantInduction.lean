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
public import Papers.arxiv_2508_07373.EquivariantExplicit

/-!
# Equivariant Induction and Inflation Properties for Graph Ihara Zeta Functions

Formalizes §4.6 of Gambheera and Vallières (`arXiv:2508.07373v1`) over
arbitrary characteristic-zero fields $K$: coset bases of $K[G]$, $K[G]\llbracket u \rrbracket$,
and $K[G][u]$ over $K[H]$, $K[H]\llbracket u \rrbracket$, and $K[H][u]$ of rank $[G : H]$; the
relative trace and norm maps $T_{G/H}$ and $N_{G/H}$ (`(4.7)`–`(4.9)`); Remark 4.8; Lemmas 4.9,
4.10, and 4.11; Theorem 4.12; and
the quotient polynomial projection $\pi_H$. Example 4.13 and `(4.15)` are in
`EquivariantInductionEx`.
-/

public section
open scoped BigOperators Matrix Polynomial TensorProduct
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ModulePowerSeries
noncomputable section
open Finset Polynomial PowerSeries TensorProduct TauCeti TauCeti.SerreGraph

/-! ### Coset Bases and Relative Trace / Norm Maps (`(4.7)`–`(4.9)`) -/

section CosetBases

/-- Membership `(rep (e⁻¹(gH)))⁻¹ * g ∈ H` for any coset representative family `rep`. -/
lemma cosetRep_inv_mul_mem {G : Type*} [Group G] (H : Subgroup G) {ι : Type*} (e : ι ≃ G ⧸ H)
    (rep : ι → G) (hrep : ∀ i, (QuotientGroup.mk (rep i) : G ⧸ H) = e i) (g : G) :
    (rep (e.symm (QuotientGroup.mk g)))⁻¹ * g ∈ H := by
  apply QuotientGroup.eq.mp; rw [hrep, Equiv.apply_symm_apply]

/-- Explicit `K[H]`-basis of `K[G]` associated to coset representatives `rep : ι → G`. -/
def subgroupCosetBasisOfRep (K : Type*) [CommRing K] {G : Type*} [CommGroup G] (H : Subgroup G)
    {ι : Type*} (e : ι ≃ G ⧸ H) (rep : ι → G)
    (hrep : ∀ i, (QuotientGroup.mk (rep i) : G ⧸ H) = e i) :
    Module.Basis ι (MonoidAlgebra K H) (MonoidAlgebra K G) := by
  let R := MonoidAlgebra K H; let A := MonoidAlgebra K G
  let fwd : (ι →₀ R) →ₗ[R] A :=
    Finsupp.linearCombination R fun i ↦ MonoidAlgebra.single (rep i) (1 : K)
  let term (g : G) : ι →₀ R :=
    let i := e.symm (QuotientGroup.mk g)
    Finsupp.single i (MonoidAlgebra.single ⟨(rep i)⁻¹ * g, cosetRep_inv_mul_mem H e rep hrep g⟩ 1)
  let invK : A →ₗ[K] (ι →₀ R) :=
    (Finsupp.linearCombination K term).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have hsmul (h : H) (d : K) (g : G) (c : K) :
      (MonoidAlgebra.single h d : R) • (MonoidAlgebra.single g c : A) =
        MonoidAlgebra.single ((h : G) * g) (d * c) := by
    change subgroupAlgHom K H (MonoidAlgebra.single h d) * MonoidAlgebra.single g c = _
    rw [subgroupAlgHom_single, MonoidAlgebra.single_mul_single]
  have hleft (f : ι →₀ R) : invK (fwd f) = f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single i r =>
      rw [Finsupp.linearCombination_single]
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hr₁ hr₂ => rw [add_smul, map_add, hr₁, hr₂, Finsupp.single_add]
      | single h d =>
        rw [hsmul, mul_one]
        change (Finsupp.linearCombination K term) (Finsupp.single ((h : G) * rep i) d) =
          Finsupp.single i (MonoidAlgebra.single h d)
        rw [Finsupp.linearCombination_single]; dsimp only [term]
        have hi : e.symm (QuotientGroup.mk ((h : G) * rep i)) = i := by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, one_mul, hrep,
            Equiv.symm_apply_apply]
        have hval : (⟨(rep (e.symm (QuotientGroup.mk ((h : G) * rep i))))⁻¹ * ((h : G) * rep i),
            cosetRep_inv_mul_mem H e rep hrep ((h : G) * rep i)⟩ : H) = h := by
          apply Subtype.ext; dsimp only; rw [hi, mul_comm (h : G) (rep i), inv_mul_cancel_left]
        rw [hval, hi, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hright (x : A) : fwd (invK x) = x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
    | single g c =>
      have hinv : invK (MonoidAlgebra.single g c) = c • term g := by
        change (Finsupp.linearCombination K term) (Finsupp.single g c) = _
        exact Finsupp.linearCombination_single ..
      rw [hinv]; dsimp only [term]
      rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        Finsupp.linearCombination_single, hsmul, mul_one]
      congr 1; rw [mul_comm _ (rep _), mul_inv_cancel_left]
  have hbij : Function.Bijective fwd :=
    ⟨fun _ _ h ↦ by simpa [hleft] using congrArg invK h, fun x ↦ ⟨invK x, hright x⟩⟩
  exact Module.Basis.ofRepr (LinearEquiv.ofBijective fwd hbij).symm

@[simp] theorem subgroupCosetBasisOfRep_apply (K : Type*) [CommRing K] {G : Type*} [CommGroup G]
    (H : Subgroup G) {ι : Type*} (e : ι ≃ G ⧸ H) (rep : ι → G)
    (hrep : ∀ i, (QuotientGroup.mk (rep i) : G ⧸ H) = e i) (i : ι) :
    subgroupCosetBasisOfRep K H e rep hrep i = MonoidAlgebra.single (rep i) (1 : K) := by
  simp only [subgroupCosetBasisOfRep, Module.Basis.coe_ofRepr, LinearEquiv.symm_symm]
  erw [Finsupp.linearCombination_single]; exact one_smul _ _

@[simp] theorem subgroupCosetBasisOfRep_repr_single (K : Type*) [CommRing K] {G : Type*}
    [CommGroup G] (H : Subgroup G) {ι : Type*} (e : ι ≃ G ⧸ H) (rep : ι → G)
    (hrep : ∀ i, (QuotientGroup.mk (rep i) : G ⧸ H) = e i) (g : G) (c : K) :
    (subgroupCosetBasisOfRep K H e rep hrep).repr (MonoidAlgebra.single g c) =
      Finsupp.single (e.symm (QuotientGroup.mk g)) (MonoidAlgebra.single
        ⟨(rep (e.symm (QuotientGroup.mk g)))⁻¹ * g, cosetRep_inv_mul_mem H e rep hrep g⟩ c) := by
  let b := subgroupCosetBasisOfRep K H e rep hrep; apply b.repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, b.repr_symm_apply, Finsupp.linearCombination_single,
    subgroupCosetBasisOfRep_apply]; symm; change subgroupAlgHom K H _ * _ = _
  rw [subgroupAlgHom_single, MonoidAlgebra.single_mul_single, mul_one]
  congr 1; dsimp only; rw [mul_comm _ (rep _), mul_inv_cancel_left]

/-- Canonical `K[H]`-basis of `K[G]` indexed by `G ⧸ H` using `Quotient.out` representatives. -/
def subgroupCosetBasis (K G : Type*) [CommRing K] [CommGroup G] (H : Subgroup G) :
    Module.Basis (G ⧸ H) (MonoidAlgebra K H) (MonoidAlgebra K G) :=
  subgroupCosetBasisOfRep K H (Equiv.refl (G ⧸ H)) Quotient.out Quotient.out_eq

@[simp] theorem subgroupCosetBasis_apply (K G : Type*) [CommRing K] [CommGroup G] (H : Subgroup G)
    (q : G ⧸ H) : subgroupCosetBasis K G H q = MonoidAlgebra.single q.out (1 : K) :=
  subgroupCosetBasisOfRep_apply K H (Equiv.refl (G ⧸ H)) Quotient.out Quotient.out_eq q

@[simp] theorem subgroupCosetBasis_repr_single (K G : Type*) [CommRing K] [CommGroup G]
    (H : Subgroup G) (g : G) (c : K) :
    (subgroupCosetBasis K G H).repr (MonoidAlgebra.single g c) =
      Finsupp.single (QuotientGroup.mk g) (MonoidAlgebra.single
        ⟨(Quotient.out (QuotientGroup.mk g))⁻¹ * g,
          cosetRep_inv_mul_mem H (Equiv.refl (G ⧸ H)) Quotient.out Quotient.out_eq g⟩ c) :=
  subgroupCosetBasisOfRep_repr_single K H (Equiv.refl (G ⧸ H)) Quotient.out Quotient.out_eq g c

scoped instance instModuleFreeSubgroupMonoidAlgebra {K G : Type*} [CommRing K] [CommGroup G]
    {H : Subgroup G} : Module.Free (MonoidAlgebra K H) (MonoidAlgebra K G) :=
  Module.Free.of_basis (subgroupCosetBasis K G H)

scoped instance instModuleFiniteSubgroupMonoidAlgebra {K G : Type*} [CommRing K] [CommGroup G]
    [Finite G] {H : Subgroup G} : Module.Finite (MonoidAlgebra K H) (MonoidAlgebra K G) := by
  let _ := Fintype.ofFinite (G ⧸ H); exact Module.Finite.of_basis (subgroupCosetBasis K G H)

/-- Rank of `K[G]` over `K[H]` equals `[G : H]`. -/
theorem finrank_monoidAlgebra_subgroup (K G : Type*) [CommRing K] [Nontrivial K] [CommGroup G]
    (H : Subgroup G) :
    Module.finrank (MonoidAlgebra K H) (MonoidAlgebra K G) = H.index := by
  rw [Module.finrank_eq_nat_card_basis (subgroupCosetBasis K G H), Subgroup.index]

/-- Transport of a finite `R`-basis of a commutative `R`-algebra `A` to an `R⟦X⟧`-basis. -/
def powerSeriesBasis {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
    (b : Module.Basis ι R A) : Module.Basis ι R⟦X⟧ A⟦X⟧ := by
  classical
  have hsmul (f : R⟦X⟧) (a : A) (k : ℕ) :
      PowerSeries.coeff k (f • PowerSeries.C a) = PowerSeries.coeff k f • a := by
    change PowerSeries.coeff k (PowerSeries.map (algebraMap R A) f * PowerSeries.C a) = _
    rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, Algebra.smul_def, mul_comm]
  exact (Pi.basisFun R⟦X⟧ ι).map
    { toFun v := ∑ i : ι, v i • PowerSeries.C (b i)
      invFun F i := PowerSeries.mk fun k ↦ b.repr (PowerSeries.coeff k F) i
      left_inv v := funext fun i ↦ PowerSeries.ext fun k ↦ by
        simp [map_sum, hsmul, Finsupp.single_apply]
      right_inv F := PowerSeries.ext fun k ↦ by simp [map_sum, hsmul, b.sum_repr]
      map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.smul_sum, mul_smul] }

@[simp] theorem powerSeriesBasis_apply {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] (b : Module.Basis ι R A) (i : ι) : powerSeriesBasis b i = PowerSeries.C (b i) := by
  classical
  unfold powerSeriesBasis; rw [Module.Basis.map_apply]
  dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [Pi.basisFun_apply, Pi.single_eq_of_ne hj, zero_smul]) (by simp),
    Pi.basisFun_apply, Pi.single_eq_same, one_smul]

@[simp] theorem coeff_powerSeriesBasis_repr {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] (b : Module.Basis ι R A) (F : A⟦X⟧) (i : ι) (k : ℕ) :
    PowerSeries.coeff k ((powerSeriesBasis b).repr F i) = b.repr (PowerSeries.coeff k F) i := by
  classical
  unfold powerSeriesBasis
  exact PowerSeries.coeff_mk k fun n ↦ b.repr (PowerSeries.coeff n F) i

private lemma coeff_polyBasisInv {R A ι : Type*} [CommRing R] [CommRing A] [Module R A]
    (b : Module.Basis ι R A) (P : A[X]) (i : ι) (k : ℕ) :
    (P.sum fun n a ↦ Polynomial.monomial n (b.repr a i)).coeff k = b.repr (P.coeff k) i := by
  rw [Polynomial.sum_def, finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun n _ hn ↦ by simp [Polynomial.coeff_monomial, hn])
      (fun h ↦ absurd hk h)]; simp
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero, Finsupp.zero_apply]
    exact Finset.sum_eq_zero fun n hn ↦ by
      simp [Polynomial.coeff_monomial, show n ≠ k from fun h ↦ hk (h ▸ hn)]

/-- Transport of a finite `R`-basis of a commutative `R`-algebra `A` to an `R[X]`-basis. -/
def polyBasis {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
    (b : Module.Basis ι R A) : Module.Basis ι R[X] A[X] := by
  classical
  have hsmul (p : R[X]) (a : A) (k : ℕ) : (p • Polynomial.C a).coeff k = p.coeff k • a := by
    change (Polynomial.map (algebraMap R A) p * Polynomial.C a).coeff k = _
    rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_map, Algebra.smul_def, mul_comm]
  exact (Pi.basisFun R[X] ι).map
    { toFun v := ∑ i : ι, v i • Polynomial.C (b i)
      invFun P i := P.sum fun n a ↦ Polynomial.monomial n (b.repr a i)
      left_inv v := funext fun i ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
        rw [coeff_polyBasisInv, finsetSum_coeff]; simp [hsmul, map_sum, Finsupp.single_apply]
      right_inv P := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
        rw [finsetSum_coeff]; simp only [hsmul, coeff_polyBasisInv, b.sum_repr]
      map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.smul_sum, mul_smul] }

@[simp] theorem polyBasis_apply {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] (b : Module.Basis ι R A) (i : ι) : polyBasis b i = Polynomial.C (b i) := by
  classical
  unfold polyBasis; rw [Module.Basis.map_apply]
  dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [Pi.basisFun_apply, Pi.single_eq_of_ne hj, zero_smul]) (by simp),
    Pi.basisFun_apply, Pi.single_eq_same, one_smul]

@[simp] theorem coeff_polyBasis_repr {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] (b : Module.Basis ι R A) (P : A[X]) (i : ι) (k : ℕ) :
    ((polyBasis b).repr P i).coeff k = b.repr (P.coeff k) i := by
  classical
  unfold polyBasis; exact coeff_polyBasisInv b P i k

scoped instance instModuleFreeSubgroupPowerSeries {K G : Type*} [CommRing K] [CommGroup G]
    [Finite G] {H : Subgroup G} :
    Module.Free (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G)) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  exact Module.Free.of_basis (powerSeriesBasis (subgroupCosetBasis K G H))

scoped instance instModuleFiniteSubgroupPowerSeries {K G : Type*} [CommRing K] [CommGroup G]
    [Finite G] {H : Subgroup G} :
    Module.Finite (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G)) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  exact Module.Finite.of_basis (powerSeriesBasis (subgroupCosetBasis K G H))

/-- Rank of `K[G]⟦u⟧` over `K[H]⟦u⟧` equals `[G : H]`. -/
theorem finrank_powerSeries_subgroup (K G : Type*) [CommRing K] [Nontrivial K] [CommGroup G]
    [Finite G] (H : Subgroup G) :
    Module.finrank (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G)) =
      H.index := by
  let _ := Fintype.ofFinite (G ⧸ H)
  rw [Module.finrank_eq_nat_card_basis (powerSeriesBasis (subgroupCosetBasis K G H)),
    Subgroup.index]

scoped instance instModuleFreeSubgroupPolynomial {K G : Type*} [CommRing K] [CommGroup G]
    [Finite G] {H : Subgroup G} :
    Module.Free (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G)) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  exact Module.Free.of_basis (polyBasis (subgroupCosetBasis K G H))

scoped instance instModuleFiniteSubgroupPolynomial {K G : Type*} [CommRing K] [CommGroup G]
    [Finite G] {H : Subgroup G} :
    Module.Finite (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G)) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  exact Module.Finite.of_basis (polyBasis (subgroupCosetBasis K G H))

/-- Rank of `K[G][u]` over `K[H][u]` equals `[G : H]`. -/
theorem finrank_polynomial_subgroup (K G : Type*) [CommRing K] [Nontrivial K] [CommGroup G]
    [Finite G] (H : Subgroup G) :
    Module.finrank (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G)) =
      H.index := by
  let _ := Fintype.ofFinite (G ⧸ H)
  rw [Module.finrank_eq_nat_card_basis (polyBasis (subgroupCosetBasis K G H)), Subgroup.index]

end CosetBases

section RelTraceAndNormDefs
variable (K G : Type*) [CommRing K] [CommGroup G] (H : Subgroup G)

/-- Equation `(4.7)`: relative trace `T_{G/H} : K[G] →ₗ[K[H]] K[H]`. -/
def relTrace : MonoidAlgebra K G →ₗ[MonoidAlgebra K H] MonoidAlgebra K H :=
  (LinearMap.trace (MonoidAlgebra K H) (MonoidAlgebra K G)).comp
    (Algebra.lmul (MonoidAlgebra K H) (MonoidAlgebra K G)).toLinearMap
theorem relTrace_def (x : MonoidAlgebra K G) : relTrace K G H x =
    LinearMap.trace (MonoidAlgebra K H) (MonoidAlgebra K G)
      (Algebra.lmul (MonoidAlgebra K H) (MonoidAlgebra K G) x) := by unfold relTrace; rfl

/-- Equation `(4.7)`: relative norm `N_{G/H} : K[G] →* K[H]`. -/
def relNorm : MonoidAlgebra K G →* MonoidAlgebra K H :=
  LinearMap.det.comp (Algebra.lmul (MonoidAlgebra K H) (MonoidAlgebra K G)).toMonoidHom
theorem relNorm_def (x : MonoidAlgebra K G) : relNorm K G H x =
    LinearMap.det (Algebra.lmul (MonoidAlgebra K H) (MonoidAlgebra K G) x) := by
  unfold relNorm; rfl

/-- Equation `(4.9)`: relative trace `T_{G/H}` on formal power series. -/
def relTraceSeries : PowerSeries (MonoidAlgebra K G) →ₗ[PowerSeries (MonoidAlgebra K H)]
    PowerSeries (MonoidAlgebra K H) :=
  (LinearMap.trace (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G))).comp
    (Algebra.lmul (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G))).toLinearMap
theorem relTraceSeries_def (P : PowerSeries (MonoidAlgebra K G)) : relTraceSeries K G H P =
    LinearMap.trace (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G))
      (Algebra.lmul (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G)) P) := by
  unfold relTraceSeries; rfl

/-- Equation `(4.9)`: relative norm `N_{G/H} : K[G]⟦u⟧ →* K[H]⟦u⟧`. -/
def relNormSeries : PowerSeries (MonoidAlgebra K G) →* PowerSeries (MonoidAlgebra K H) :=
  LinearMap.det.comp
    (Algebra.lmul (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G))).toMonoidHom
theorem relNormSeries_def (P : PowerSeries (MonoidAlgebra K G)) : relNormSeries K G H P =
    LinearMap.det
      (Algebra.lmul (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G)) P) := by
  unfold relNormSeries; rfl

/-- Polynomial relative trace `T_{G/H} : K[G][u] →ₗ[K[H][u]] K[H][u]`. -/
def relTracePoly : Polynomial (MonoidAlgebra K G) →ₗ[Polynomial (MonoidAlgebra K H)]
    Polynomial (MonoidAlgebra K H) :=
  (LinearMap.trace (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G))).comp
    (Algebra.lmul (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G))).toLinearMap
theorem relTracePoly_def (P : Polynomial (MonoidAlgebra K G)) : relTracePoly K G H P =
    LinearMap.trace (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G))
      (Algebra.lmul (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G)) P) := by
  unfold relTracePoly; rfl

/-- Polynomial relative norm `N_{G/H} : K[G][u] →* K[H][u]`. -/
def relNormPoly : Polynomial (MonoidAlgebra K G) →* Polynomial (MonoidAlgebra K H) :=
  LinearMap.det.comp
    (Algebra.lmul (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G))).toMonoidHom
theorem relNormPoly_def (P : Polynomial (MonoidAlgebra K G)) : relNormPoly K G H P =
    LinearMap.det
      (Algebra.lmul (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G)) P) := by
  unfold relNormPoly; rfl

/-- Complex specialization of relative trace `T_{G/H} : ℂ[G] →ₗ[ℂ[H]] ℂ[H]`. -/
abbrev relTraceC : MonoidAlgebra ℂ G →ₗ[MonoidAlgebra ℂ H] MonoidAlgebra ℂ H := relTrace ℂ G H
/-- Complex specialization of relative norm `N_{G/H} : ℂ[G] →* ℂ[H]`. -/
abbrev relNormC : MonoidAlgebra ℂ G →* MonoidAlgebra ℂ H := relNorm ℂ G H
/-- Complex specialization of power-series relative trace `T_{G/H} : ℂ[G]⟦u⟧ →ₗ ℂ[H]⟦u⟧`. -/
abbrev relTraceSeriesC : PowerSeries (MonoidAlgebra ℂ G) →ₗ[PowerSeries (MonoidAlgebra ℂ H)]
    PowerSeries (MonoidAlgebra ℂ H) := relTraceSeries ℂ G H
/-- Complex specialization of power-series relative norm `N_{G/H} : ℂ[G]⟦u⟧ →* ℂ[H]⟦u⟧`. -/
abbrev relNormSeriesC : PowerSeries (MonoidAlgebra ℂ G) →* PowerSeries (MonoidAlgebra ℂ H) :=
  relNormSeries ℂ G H
/-- Complex specialization of polynomial relative trace `T_{G/H} : ℂ[G][u] →ₗ ℂ[H][u]`. -/
abbrev relTracePolyC : Polynomial (MonoidAlgebra ℂ G) →ₗ[Polynomial (MonoidAlgebra ℂ H)]
    Polynomial (MonoidAlgebra ℂ H) := relTracePoly ℂ G H
/-- Complex specialization of polynomial relative norm `N_{G/H} : ℂ[G][u] →* ℂ[H][u]`. -/
abbrev relNormPolyC : Polynomial (MonoidAlgebra ℂ G) →* Polynomial (MonoidAlgebra ℂ H) :=
  relNormPoly ℂ G H

end RelTraceAndNormDefs

section RelTraceAndNormAPI
variable (K G : Type*) [CommRing K] [CommGroup G] [Finite G] (H : Subgroup G)

lemma coeff_toMatrix_lmul_powerSeriesBasis {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (F : A⟦X⟧) (i j : ι) (k : ℕ) :
    PowerSeries.coeff k (LinearMap.toMatrix (powerSeriesBasis b) (powerSeriesBasis b)
        (Algebra.lmul R⟦X⟧ A⟦X⟧ F) i j) =
      LinearMap.toMatrix b b (Algebra.lmul R A (PowerSeries.coeff k F)) i j := by
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, powerSeriesBasis_apply]
  change PowerSeries.coeff k ((powerSeriesBasis b).repr (F * PowerSeries.C (b j)) i) =
    b.repr (PowerSeries.coeff k F * b j) i
  rw [coeff_powerSeriesBasis_repr, mul_comm F, PowerSeries.coeff_C_mul, mul_comm]

lemma coeff_toMatrix_lmul_polyBasis {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (P : A[X]) (i j : ι) (k : ℕ) :
    (LinearMap.toMatrix (polyBasis b) (polyBasis b) (Algebra.lmul R[X] A[X] P) i j).coeff k =
      LinearMap.toMatrix b b (Algebra.lmul R A (P.coeff k)) i j := by
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, polyBasis_apply]
  change ((polyBasis b).repr (P * Polynomial.C (b j)) i).coeff k = b.repr (P.coeff k * b j) i
  rw [coeff_polyBasis_repr, mul_comm P, Polynomial.coeff_C_mul, mul_comm]

private lemma toMatrix_lmul_C_series {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (x : A) :
    LinearMap.toMatrix (powerSeriesBasis b) (powerSeriesBasis b)
        (Algebra.lmul R⟦X⟧ A⟦X⟧ (PowerSeries.C x)) =
      (PowerSeries.C : R →+* R⟦X⟧).mapMatrix (LinearMap.toMatrix b b (Algebra.lmul R A x)) := by
  apply Matrix.ext; intro i j; apply PowerSeries.ext; intro k
  rw [coeff_toMatrix_lmul_powerSeriesBasis, RingHom.mapMatrix_apply, Matrix.map_apply]
  rcases k with _ | k <;> simp [PowerSeries.coeff_C]

private lemma toMatrix_lmul_C_poly {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (x : A) :
    LinearMap.toMatrix (polyBasis b) (polyBasis b) (Algebra.lmul R[X] A[X] (Polynomial.C x)) =
      (Polynomial.C : R →+* R[X]).mapMatrix (LinearMap.toMatrix b b (Algebra.lmul R A x)) := by
  apply Matrix.ext; intro i j; refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_toMatrix_lmul_polyBasis, RingHom.mapMatrix_apply, Matrix.map_apply]
  rcases k with _ | k <;> simp [Polynomial.coeff_C]

@[simp] theorem relTraceSeries_C (x : MonoidAlgebra K G) :
    relTraceSeries K G H (PowerSeries.C x) = PowerSeries.C (relTrace K G H x) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  rw [relTraceSeries_def, relTrace_def, LinearMap.trace_eq_matrix_trace _ (powerSeriesBasis b),
    LinearMap.trace_eq_matrix_trace _ b, toMatrix_lmul_C_series]; simp [Matrix.trace, Matrix.diag]

@[simp] theorem relNormSeries_C (x : MonoidAlgebra K G) :
    relNormSeries K G H (PowerSeries.C x) = PowerSeries.C (relNorm K G H x) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  rw [relNormSeries_def, relNorm_def, ← LinearMap.det_toMatrix (powerSeriesBasis b),
    ← LinearMap.det_toMatrix b, toMatrix_lmul_C_series, RingHom.map_det]

@[simp] theorem relTracePoly_C (x : MonoidAlgebra K G) :
    relTracePoly K G H (Polynomial.C x) = Polynomial.C (relTrace K G H x) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  rw [relTracePoly_def, relTrace_def, LinearMap.trace_eq_matrix_trace _ (polyBasis b),
    LinearMap.trace_eq_matrix_trace _ b, toMatrix_lmul_C_poly]; simp [Matrix.trace, Matrix.diag]

@[simp] theorem relNormPoly_C (x : MonoidAlgebra K G) :
    relNormPoly K G H (Polynomial.C x) = Polynomial.C (relNorm K G H x) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  rw [relNormPoly_def, relNorm_def, ← LinearMap.det_toMatrix (polyBasis b),
    ← LinearMap.det_toMatrix b, toMatrix_lmul_C_poly, RingHom.map_det]

@[simp] theorem constantCoeff_relTraceSeries (F : PowerSeries (MonoidAlgebra K G)) :
    PowerSeries.constantCoeff (relTraceSeries K G H F) =
      relTrace K G H (PowerSeries.constantCoeff F) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  rw [relTraceSeries_def, relTrace_def, LinearMap.trace_eq_matrix_trace _ (powerSeriesBasis b),
    LinearMap.trace_eq_matrix_trace _ b]; simp only [Matrix.trace, Matrix.diag, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa using coeff_toMatrix_lmul_powerSeriesBasis b F i i 0

@[simp] theorem constantCoeff_relNormSeries (F : PowerSeries (MonoidAlgebra K G)) :
    PowerSeries.constantCoeff (relNormSeries K G H F) =
      relNorm K G H (PowerSeries.constantCoeff F) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  have hmat : (PowerSeries.constantCoeff : PowerSeries (MonoidAlgebra K H) →+* _).mapMatrix
      (LinearMap.toMatrix (powerSeriesBasis b) (powerSeriesBasis b) (Algebra.lmul _ _ F)) =
      LinearMap.toMatrix b b (Algebra.lmul _ _ (PowerSeries.constantCoeff F)) :=
    Matrix.ext fun i j ↦ by simpa using coeff_toMatrix_lmul_powerSeriesBasis b F i j 0
  rw [relNormSeries_def, relNorm_def, ← LinearMap.det_toMatrix (powerSeriesBasis b),
    ← LinearMap.det_toMatrix b, ← hmat, RingHom.map_det]

/-- First inclusion in Lemma 4.9: `T_{G/H}(u K[G]⟦u⟧) ⊆ u K[H]⟦u⟧`. -/
theorem constantCoeff_relTraceSeries_eq_zero {P : PowerSeries (MonoidAlgebra K G)}
    (hP : PowerSeries.constantCoeff P = 0) :
    PowerSeries.constantCoeff (relTraceSeries K G H P) = 0 := by
  rw [constantCoeff_relTraceSeries, hP, map_zero]

/-- Second inclusion in Lemma 4.9: `N_{G/H}(1 + u K[G]⟦u⟧) ⊆ 1 + u K[H]⟦u⟧`. -/
theorem constantCoeff_relNormSeries_eq_one {Q : PowerSeries (MonoidAlgebra K G)}
    (hQ : PowerSeries.constantCoeff Q = 1) :
    PowerSeries.constantCoeff (relNormSeries K G H Q) = 1 := by
  rw [constantCoeff_relNormSeries, hQ, map_one]

end RelTraceAndNormAPI

/-! ### Remark 4.8: Base Change and Polynomials -/

section BaseChangeRemark

private lemma isNoetherianRing_monoidAlgebra_of_field (K M : Type*) [Field K] [CommMonoid M]
    [Finite M] : IsNoetherianRing (MonoidAlgebra K M) := by
  let _ := Fintype.ofFinite M
  have _ : Module.Finite K (MonoidAlgebra K M) := Module.Finite.of_basis (MonoidAlgebra.basis M K)
  have hNoeth : IsNoetherian K (MonoidAlgebra K M) := inferInstance
  rw [isNoetherianRing_iff, isNoetherian_def]; intro I
  obtain ⟨s, hs⟩ := isNoetherian_def.mp hNoeth (I.restrictScalars K)
  refine ⟨s, le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · have hmem : x ∈ I.restrictScalars K := hs ▸ Submodule.subset_span hx
    exact hmem
  · have hxK : x ∈ Submodule.span K (s : Set (MonoidAlgebra K M)) :=
      hs.symm ▸ (hx : x ∈ I.restrictScalars K)
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun c y _ hy ↦ ?_) hxK
    rw [← IsScalarTower.algebraMap_smul (MonoidAlgebra K M) c y]
    exact Submodule.smul_mem _ _ hy

private def modulePolyAlgebraEquiv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    ModulePoly R A ≃ₗ[R[X]] A[X] where
  toAddEquiv := PolynomialModule.coeffAddEquiv.trans AddMonoidAlgebra.coeffAddEquiv.symm
  map_smul' p x := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    change (p • x).coeff k = (Polynomial.map (algebraMap R A) p *
      (AddMonoidAlgebra.ofCoeff x.coeff : A[X])).coeff k
    rw [PolynomialModule.smul_apply, Polynomial.coeff_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.coeff_map, Algebra.smul_def]

private def modulePowerSeriesAlgebraEquiv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    ModulePowerSeries R A ≃ₗ[R⟦X⟧] A⟦X⟧ where
  toFun x := PowerSeries.mk x.coeff
  invFun F := ⟨fun k ↦ PowerSeries.coeff k F⟩
  left_inv _ := by ext k; simp
  right_inv _ := PowerSeries.ext fun k ↦ by simp
  map_add' _ _ := PowerSeries.ext fun k ↦ by simp
  map_smul' f x := PowerSeries.ext fun k ↦ by
    change PowerSeries.coeff k (PowerSeries.mk (f • x).coeff) =
      PowerSeries.coeff k (PowerSeries.map (algebraMap R A) f * PowerSeries.mk x.coeff)
    rw [PowerSeries.coeff_mk, ModulePowerSeries.coeff_smul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, Algebra.smul_def]

@[simp] private lemma coeff_modulePowerSeriesAlgebraEquiv {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (x : ModulePowerSeries R A) (k : ℕ) :
    PowerSeries.coeff k (modulePowerSeriesAlgebraEquiv R A x) = x.coeff k :=
  PowerSeries.coeff_mk k x.coeff

/-- Equation `(4.10)`: `K[H]⟦u⟧`-linear base-change isomorphism
`K[H]⟦u⟧ ⊗_{K[H][u]} K[G][u] ≃ₗ[K[H]⟦u⟧] K[G]⟦u⟧` obtained from `compBaseChange`. -/
def seriesPolyBaseChangeEquiv (K G : Type*) [Field K] [CommGroup G] [Finite G] (H : Subgroup G) :
    (PowerSeries (MonoidAlgebra K H) ⊗[Polynomial (MonoidAlgebra K H)]
        Polynomial (MonoidAlgebra K G)) ≃ₗ[PowerSeries (MonoidAlgebra K H)]
      PowerSeries (MonoidAlgebra K G) :=
  let R := MonoidAlgebra K H; let A := MonoidAlgebra K G
  let _ : IsNoetherianRing R := isNoetherianRing_monoidAlgebra_of_field K H
  ((AlgebraTensorModule.congr (LinearEquiv.refl R⟦X⟧ R⟦X⟧)
      (modulePolyAlgebraEquiv R A).symm).trans
    (compBaseChange R A)).trans (modulePowerSeriesAlgebraEquiv R A)

@[simp] theorem seriesPolyBaseChangeEquiv_tmul (K G : Type*) [Field K] [CommGroup G] [Finite G]
    (H : Subgroup G) (f : PowerSeries (MonoidAlgebra K H)) (P : Polynomial (MonoidAlgebra K G)) :
    seriesPolyBaseChangeEquiv K G H (f ⊗ₜ[Polynomial (MonoidAlgebra K H)] P) =
      f • (P : PowerSeries (MonoidAlgebra K G)) := by
  let _ : IsNoetherianRing (MonoidAlgebra K H) := isNoetherianRing_monoidAlgebra_of_field K H
  rw [seriesPolyBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, compBaseChange_tmul, map_smul]; congr 1

/-- Commutativity of the multiplication diagram in Remark 4.8. -/
theorem seriesPolyBaseChange_mul_comm (K G : Type*) [Field K] [CommGroup G] [Finite G]
    (H : Subgroup G) (P : Polynomial (MonoidAlgebra K G)) :
    ((seriesPolyBaseChangeEquiv K G H).symm.toLinearMap.comp
      (Algebra.lmul (PowerSeries (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K G))
        (P : PowerSeries (MonoidAlgebra K G)))) =
      (LinearMap.baseChange (PowerSeries (MonoidAlgebra K H))
        (Algebra.lmul (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G)) P)).comp
        (seriesPolyBaseChangeEquiv K G H).symm.toLinearMap := by
  apply LinearMap.ext; intro F; obtain ⟨z, rfl⟩ := (seriesPolyBaseChangeEquiv K G H).surjective F
  apply (seriesPolyBaseChangeEquiv K G H).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul f Q =>
    rw [LinearMap.baseChange_tmul, seriesPolyBaseChangeEquiv_tmul, seriesPolyBaseChangeEquiv_tmul]
    change (P : PowerSeries (MonoidAlgebra K G)) * (f • (Q : PowerSeries (MonoidAlgebra K G))) =
      f • (((P * Q : Polynomial (MonoidAlgebra K G)) : PowerSeries (MonoidAlgebra K G)))
    rw [Polynomial.coe_mul]; exact mul_smul_comm f _ _
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma toMatrix_lmul_coe_poly (K G : Type*) [CommRing K] [CommGroup G]
    (H : Subgroup G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (MonoidAlgebra K H) (MonoidAlgebra K G))
    (P : Polynomial (MonoidAlgebra K G)) :
    LinearMap.toMatrix (powerSeriesBasis b) (powerSeriesBasis b)
        (Algebra.lmul _ _ (P : PowerSeries (MonoidAlgebra K G))) =
      (algebraMap (Polynomial (MonoidAlgebra K H)) (PowerSeries (MonoidAlgebra K H))).mapMatrix
        (LinearMap.toMatrix (polyBasis b) (polyBasis b) (Algebra.lmul _ _ P)) := by
  apply Matrix.ext; intro i j; apply PowerSeries.ext; intro k
  rw [coeff_toMatrix_lmul_powerSeriesBasis, RingHom.mapMatrix_apply, Matrix.map_apply,
    Polynomial.coeff_coe, ← coeff_toMatrix_lmul_polyBasis]; exact (Polynomial.coeff_coe _ k).symm

/-- Remark 4.8: `T_{G/H}(K[G][u]) ⊆ K[H][u]`. -/
@[simp] theorem relTraceSeries_coe_poly (K G : Type*) [CommRing K] [CommGroup G] [Finite G]
    (H : Subgroup G) (P : Polynomial (MonoidAlgebra K G)) :
    relTraceSeries K G H (P : PowerSeries (MonoidAlgebra K G)) =
      (relTracePoly K G H P : PowerSeries (MonoidAlgebra K H)) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  rw [relTraceSeries_def, relTracePoly_def, LinearMap.trace_eq_matrix_trace _ (powerSeriesBasis b),
    LinearMap.trace_eq_matrix_trace _ (polyBasis b), toMatrix_lmul_coe_poly K G H b P]
  simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← map_sum]; rfl

/-- Remark 4.8: `N_{G/H}(K[G][u]) ⊆ K[H][u]`. -/
@[simp] theorem relNormSeries_coe_poly (K G : Type*) [CommRing K] [CommGroup G] [Finite G]
    (H : Subgroup G) (P : Polynomial (MonoidAlgebra K G)) :
    relNormSeries K G H (P : PowerSeries (MonoidAlgebra K G)) =
      (relNormPoly K G H P : PowerSeries (MonoidAlgebra K H)) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  rw [relNormSeries_def, relNormPoly_def, ← LinearMap.det_toMatrix (powerSeriesBasis b),
    ← LinearMap.det_toMatrix (polyBasis b), toMatrix_lmul_coe_poly K G H b P, ← RingHom.map_det]
  rfl

end BaseChangeRemark

/-! ### Lemma 4.9: Exponential, Trace, and Norm -/

section ExpAndTraceNorm

private def restrictScalarsRatSeries {R X Y : Type*} [CommRing R] [Algebra ℚ R]
    [Ring X] [Algebra ℚ X] [Algebra R X] [IsScalarTower ℚ R X]
    [Ring Y] [Algebra ℚ Y] [Algebra R Y] [IsScalarTower ℚ R Y]
    (φ : X⟦X⟧ →ₐ[R⟦X⟧] Y⟦X⟧) : X⟦X⟧ →ₐ[ℚ⟦X⟧] Y⟦X⟧ where
  toRingHom := φ.toRingHom
  commutes' q := by
    have hX : algebraMap ℚ⟦X⟧ X⟦X⟧ q =
        algebraMap R⟦X⟧ X⟦X⟧ (PowerSeries.map (algebraMap ℚ R) q) := PowerSeries.ext fun k ↦ by
      change PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ X) q) =
        PowerSeries.coeff k (PowerSeries.map (algebraMap R X) (PowerSeries.map (algebraMap ℚ R) q))
      simp only [PowerSeries.coeff_map]; exact IsScalarTower.algebraMap_apply ℚ R X _
    have hY : algebraMap ℚ⟦X⟧ Y⟦X⟧ q =
        algebraMap R⟦X⟧ Y⟦X⟧ (PowerSeries.map (algebraMap ℚ R) q) := PowerSeries.ext fun k ↦ by
      change PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ Y) q) =
        PowerSeries.coeff k (PowerSeries.map (algebraMap R Y) (PowerSeries.map (algebraMap ℚ R) q))
      simp only [PowerSeries.coeff_map]; exact IsScalarTower.algebraMap_apply ℚ R Y _
    exact (congrArg φ hX).trans ((φ.commutes _).trans hY.symm)

private lemma isScalarTower_rat_monoidAlgebra (K M : Type*) [Field K] [CharZero K] [Monoid M] :
    IsScalarTower ℚ K (MonoidAlgebra K M) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

/-- Lemma 4.9: for any `P ∈ u K[G]⟦u⟧`,
`N_{G/H}(exp_{K[G]}(P)) = exp_{K[H]}(T_{G/H}(P))`. -/
theorem exp_and_T_N (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Finite G] (H : Subgroup G)
    {P : PowerSeries (MonoidAlgebra K G)} (hP : PowerSeries.constantCoeff P = 0) :
    relNormSeries K G H (expPowerSeries (MonoidAlgebra K G) P) =
      expPowerSeries (MonoidAlgebra K H) (relTraceSeries K G H P) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let R := MonoidAlgebra K H; let A := MonoidAlgebra K G; let E := Module.End R A
  let _ : IsScalarTower ℚ K R := isScalarTower_rat_monoidAlgebra K H
  let _ : IsScalarTower ℚ K A := isScalarTower_rat_monoidAlgebra K G
  let _ : IsScalarTower ℚ R A := IsScalarTower.of_algebraMap_eq fun q ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ K A, IsScalarTower.algebraMap_apply ℚ K R,
      IsScalarTower.algebraMap_apply K R A]
  let b := subgroupCosetBasis K G H; let eRing := modulePowerSeriesAlgebraEquiv R A
  let bPS : Module.Basis (G ⧸ H) R⟦X⟧ (ModulePowerSeries R A) := ModulePowerSeries.basis b
  have hb_map : bPS.map eRing = powerSeriesBasis b := by
    ext i : 1; apply PowerSeries.ext; intro k
    rcases k with _ | k <;> simp [bPS, eRing, PowerSeries.coeff_C]
  let endConj : Module.End R⟦X⟧ (ModulePowerSeries R A) ≃ₐ[R⟦X⟧] Module.End R⟦X⟧ A⟦X⟧ :=
    AlgEquiv.ofLinearEquiv (LinearEquiv.arrowCongr eRing eRing)
      (LinearMap.ext fun x ↦ eRing.apply_symm_apply x)
      (fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [LinearEquiv.arrowCongr])
  let β_omega : A⟦X⟧ →ₐ[R⟦X⟧] E⟦X⟧ :=
    (omegaPowerSeries R A).symm.toAlgHom.comp (endConj.symm.toAlgHom.comp (Algebra.lmul R⟦X⟧ A⟦X⟧))
  let φ₁ : A⟦X⟧ →ₐ[ℚ⟦X⟧] E⟦X⟧ := restrictScalarsRatSeries β_omega
  have hlmul_exp : endConj.symm (Algebra.lmul R⟦X⟧ A⟦X⟧ (expPowerSeries A P)) =
      omegaPowerSeries R A (expPowerSeries E (φ₁ P)) := by
    simpa [φ₁, restrictScalarsRatSeries, β_omega] using
      congrArg (omegaPowerSeries R A) (algHom_expPowerSeries φ₁ hP)
  let toMatE : E ≃ₐ[R] Matrix (G ⧸ H) (G ⧸ H) R := LinearMap.toMatrixAlgEquiv b
  let ψ₂ : E⟦X⟧ →ₐ[ℚ⟦X⟧] PowerSeries (Matrix (G ⧸ H) (G ⧸ H) R) :=
    restrictScalarsRatSeries (powerSeriesMapAlgHom toMatE.toAlgHom)
  have hbPS_repr (x : ModulePowerSeries R A) (i : G ⧸ H) (k : ℕ) :
      PowerSeries.coeff k (bPS.repr x i) = b.repr (x.coeff k) i := by
    rw [show bPS.repr x = (powerSeriesBasis b).repr (eRing x) by
      rw [← hb_map, Module.Basis.map_repr, LinearEquiv.trans_apply, eRing.symm_apply_apply],
      coeff_powerSeriesBasis_repr, coeff_modulePowerSeriesAlgebraEquiv]
  have htoMat_omega (G_E : E⟦X⟧) :
      LinearMap.toMatrix bPS bPS (omegaPowerSeries R A G_E) =
        (matrixPowerSeriesEquiv (G ⧸ H) R).symm (ψ₂ G_E) := by
    apply Matrix.ext; intro i j; apply PowerSeries.ext; intro k
    rw [coeff_matrixPowerSeriesEquiv_symm_apply, LinearMap.toMatrix_apply, hbPS_repr,
      ModulePowerSeries.basis_apply, coeff_omegaPowerSeries_apply,
      show ψ₂ G_E = PowerSeries.map toMatE.toAlgHom.toRingHom G_E from rfl,
      PowerSeries.coeff_map, Finset.sum_eq_single (k, 0) (fun ab hab hne ↦ by
        simp [show ab.2 ≠ 0 from fun h0 ↦ hne (Prod.ext
          (by have := mem_antidiagonal.mp hab; omega) h0)]) (by simp)]
    simp only [ModulePowerSeries.coeff_ofModule, ↓reduceIte]
    exact (LinearMap.toMatrix_apply b b (PowerSeries.coeff k G_E) i j).symm
  have hmat_exp : LinearMap.toMatrix bPS bPS (omegaPowerSeries R A (expPowerSeries E (φ₁ P))) =
      expMatrixPowerSeries (LinearMap.toMatrix bPS bPS (omegaPowerSeries R A (φ₁ P))) := by
    rw [htoMat_omega, algHom_expPowerSeries ψ₂ (constantCoeff_algHom_eq_zero φ₁ hP)]
    apply Matrix.ext; intro i j; apply PowerSeries.ext; intro d
    rw [coeff_matrixPowerSeriesEquiv_symm_apply, coeff_expMatrixPowerSeries_entry,
      coeff_expPowerSeries, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      Algebra.smul_def]
    congr 1; rw [htoMat_omega]
    have hm : (matrixPowerSeriesEquiv (G ⧸ H) R).symm (ψ₂ (φ₁ P)) ^ k =
        (matrixPowerSeriesEquiv (G ⧸ H) R).symm (ψ₂ (φ₁ P) ^ k) := (map_pow _ _ _).symm
    rw [hm, coeff_matrixPowerSeriesEquiv_symm_apply]
  have heC (j : G ⧸ H) : eRing (ModulePowerSeries.ofModule R A (b j)) = PowerSeries.C (b j) :=
    PowerSeries.ext fun n ↦ by rcases n with _ | n <;> simp [eRing, PowerSeries.coeff_C]
  have hconj_toMatrix (f : Module.End R⟦X⟧ A⟦X⟧) : LinearMap.toMatrix bPS bPS (endConj.symm f) =
      LinearMap.toMatrix (powerSeriesBasis b) (powerSeriesBasis b) f := by
    apply Matrix.ext; intro i j; apply PowerSeries.ext; intro k
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbPS_repr, coeff_powerSeriesBasis_repr,
      ModulePowerSeries.basis_apply, powerSeriesBasis_apply]
    change b.repr ((eRing.symm (f (eRing (ModulePowerSeries.ofModule R A (b j))))).coeff k) i = _
    rw [heC j]; rfl
  set M := LinearMap.toMatrix (powerSeriesBasis b) (powerSeriesBasis b) (Algebra.lmul R⟦X⟧ A⟦X⟧ P)
  have hφ₁_P : omegaPowerSeries R A (φ₁ P) = endConj.symm (Algebra.lmul R⟦X⟧ A⟦X⟧ P) :=
    (omegaPowerSeries R A).apply_symm_apply _
  have hM_eq : LinearMap.toMatrix bPS bPS (omegaPowerSeries R A (φ₁ P)) = M := by
    rw [hφ₁_P, hconj_toMatrix]
  have hM_zero (i j : G ⧸ H) : PowerSeries.constantCoeff (M i j) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toMatrix_lmul_powerSeriesBasis,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, map_zero, map_zero, Matrix.zero_apply]
  rw [relNormSeries_def, ← LinearMap.det_toMatrix (powerSeriesBasis b), ← hconj_toMatrix,
    hlmul_exp, hmat_exp, hM_eq, det_expMatrixPowerSeries hM_zero, relTraceSeries_def,
    LinearMap.trace_eq_matrix_trace _ (powerSeriesBasis b)]

end ExpAndTraceNorm

/-! ### Lemma 4.10: $T_{G/H}$ and the Equivariant Euler Characteristic -/

section EulerAndTrace

/-- Value of `relTrace K G H` on `MonoidAlgebra.single g c`. -/
theorem relTrace_single (K G : Type*) [CommRing K] [CommGroup G] [Finite G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (g : G) (c : K) :
    relTrace K G H (MonoidAlgebra.single g c) =
      if hg : g ∈ H then (H.index : K) • MonoidAlgebra.single ⟨g, hg⟩ c else 0 := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H); let b := subgroupCosetBasis K G H
  have hentry (q : G ⧸ H) :
      LinearMap.toMatrix b b (Algebra.lmul _ _ (MonoidAlgebra.single g c)) q q =
        if hg : g ∈ H then MonoidAlgebra.single ⟨g, hg⟩ c else 0 := by
    rw [LinearMap.toMatrix_apply, subgroupCosetBasis_apply]
    change (subgroupCosetBasis K G H).repr (MonoidAlgebra.single g c * MonoidAlgebra.single q.out 1)
      q = _
    rw [MonoidAlgebra.single_mul_single, mul_one, subgroupCosetBasis_repr_single]
    have hq_out : (QuotientGroup.mk q.out : G ⧸ H) = q := Quotient.out_eq q
    split_ifs with hg
    · have hq : (QuotientGroup.mk (g * q.out) : G ⧸ H) = q := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g).mpr hg, one_mul, hq_out]
      have hval : (⟨(Quotient.out (QuotientGroup.mk (g * q.out)))⁻¹ * (g * q.out),
          cosetRep_inv_mul_mem H (Equiv.refl (G ⧸ H)) Quotient.out Quotient.out_eq
            (g * q.out)⟩ : H) = ⟨g, hg⟩ := by
        apply Subtype.ext; dsimp only; rw [hq, mul_comm g q.out, inv_mul_cancel_left]
      rw [hval, hq, Finsupp.single_eq_same]
    · exact Finsupp.single_eq_of_ne (fun heq ↦ hg <| (QuotientGroup.eq_one_iff g).mp <| by
        have h1 := heq.symm; rw [QuotientGroup.mk_mul, hq_out, mul_eq_right] at h1; exact h1)
  rw [relTrace_def, LinearMap.trace_eq_matrix_trace _ b]
  simp only [Matrix.trace, Matrix.diag, hentry]
  split_ifs with hg
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index,
      Nat.cast_smul_eq_nsmul]
  · exact Finset.sum_const_zero

/-- Subgroup-idempotent trace identity: `T_{G/H}(e_L) = ((G : L) / (H : H ∩ L)) • e_{H ∩ L}`. -/
theorem relTrace_subgroupIdem (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (H : Subgroup G) [Fintype H] (L : Subgroup G) :
    relTrace K G H (subgroupIdem K L) =
      ((L.index : K) / (((H ⊓ L).subgroupOf H).index : K)) •
        subgroupIdem K ((H ⊓ L).subgroupOf H) := by
  classical
  let HL := (H ⊓ L).subgroupOf H; let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite HL
  have hnorm : relTrace K G H (subgroupNorm K L) = (H.index : K) • subgroupNorm K HL := by
    rw [subgroupNorm_eq_subgroupCharSum, subgroupNorm_eq_subgroupCharSum,
      TauCeti.subgroupCharSum_def, TauCeti.subgroupCharSum_def]
    have hlin : relTrace K G H (∑ x : L, (1 : G →* K) (x : G) • MonoidAlgebra.of K G (x : G)) =
        ∑ x : L, relTrace K G H (MonoidAlgebra.single (x : G) (1 : K)) := by
      simp_rw [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply]
      exact map_sum ((relTrace K G H).restrictScalars K) _ _
    rw [hlin, Finset.smul_sum]; simp_rw [relTrace_single]
    rw [(Finset.sum_subset (Finset.subset_univ _) fun (x : L) _ hnot ↦
      dite_eq_right_of_eq_false (eq_false fun h : (x : G) ∈ H ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).symm]
    refine Finset.sum_bij (fun (x : L) hx ↦ (⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩,
        Subgroup.mem_subgroupOf.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩⟩ : HL))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : HL ↦ (z.1 : G)) h))
      (fun z _ ↦ ⟨⟨z.1.1, (Subgroup.mem_subgroupOf.mp z.2).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2⟩, Subtype.ext (Subtype.ext rfl)⟩)
      (fun x hx ↦ by
        rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp hx).2)]
        simp [MonoidAlgebra.of_apply])
  have hHL_card : (Nat.card HL : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hL_card : (Nat.card L : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hHL_idx : (HL.index : K) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ Nat.card_pos.ne' <| by
    have hmul := Subgroup.index_mul_card HL; rw [h0, zero_mul] at hmul; exact hmul.symm
  have hnorm_idem : subgroupNorm K HL = (Nat.card HL : K) • subgroupIdem K HL := by
    rw [subgroupIdem_def, smul_smul, mul_inv_cancel₀ hHL_card, one_smul]
  have htr : relTrace K G H (subgroupIdem K L) =
      ((Nat.card L : K)⁻¹ * (H.index : K) * (Nat.card HL : K)) • subgroupIdem K HL := by
    rw [show relTrace K G H (subgroupIdem K L) = (Nat.card L : K)⁻¹ • relTrace K G H
      (subgroupNorm K L) from map_smul ((relTrace K G H).restrictScalars K) _ _,
      hnorm, hnorm_idem, smul_smul, smul_smul, mul_assoc]
  rw [htr]; congr 1
  have hcast : (H.index : K) * ((HL.index : K) * (Nat.card HL : K)) =
      (L.index : K) * (Nat.card L : K) := by
    exact_mod_cast (by rw [Subgroup.index_mul_card HL, Subgroup.index_mul_card H,
      Subgroup.index_mul_card L] : H.index * (HL.index * Nat.card HL) = L.index * Nat.card L)
  rw [mul_assoc, inv_mul_eq_div, div_eq_div_iff hL_card hHL_idx]
  exact (by ring : (H.index : K) * (Nat.card HL : K) * (HL.index : K) =
    (H.index : K) * ((HL.index : K) * (Nat.card HL : K))).trans hcast

/-- Equation `(4.11)`: `(G : L)⁻¹ • T_{G/H}(e_L) = (H : H ∩ L)⁻¹ • e_{H ∩ L}`. -/
theorem inv_index_smul_relTrace_subgroupIdem (K G : Type*) [Field K] [CharZero K] [CommGroup G]
    [Fintype G] (H : Subgroup G) [Fintype H] (L : Subgroup G) :
    ((L.index : K)⁻¹) • relTrace K G H (subgroupIdem K L) =
      ((((H ⊓ L).subgroupOf H).index : K)⁻¹) • subgroupIdem K ((H ⊓ L).subgroupOf H) := by
  have hL_idx : (L.index : K) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ Nat.card_pos.ne' <| by
    have hmul := Subgroup.index_mul_card L; rw [h0, zero_mul] at hmul; exact hmul.symm
  rw [relTrace_subgroupIdem, smul_smul]; congr 1; field_simp [hL_idx]

private lemma card_filter_orbit_eq_index {Γ T : Type*} [Group Γ] [MulAction Γ T]
    [Fintype T] [DecidableEq (MulAction.orbitRel.Quotient Γ T)] (t₀ : T) :
    (Finset.univ.filter fun t : T ↦
        Quotient.mk (MulAction.orbitRel Γ T) t = Quotient.mk (MulAction.orbitRel Γ T) t₀).card =
      (MulAction.stabilizer Γ t₀).index := by
  let s := Finset.univ.filter fun t : T ↦
    Quotient.mk (MulAction.orbitRel Γ T) t = Quotient.mk (MulAction.orbitRel Γ T) t₀
  have heq : s ≃ MulAction.orbit Γ t₀ := Equiv.subtypeEquivRight fun t ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
      MulAction.orbitRel_apply]
  rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card, Nat.card_congr heq,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Γ t₀), Subgroup.index]

private lemma relTrace_sum_orbitStabilizer (K G : Type*) [Field K] [CharZero K] [CommGroup G]
    [Fintype G] (H : Subgroup G) [Fintype H] (T : Type*) [MulAction G T] [Finite T]
    [Fintype (MulAction.orbitRel.Quotient G T)] [Fintype (MulAction.orbitRel.Quotient H T)] :
    relTrace K G H
        (∑ v : MulAction.orbitRel.Quotient G T, subgroupIdem K (orbitStabilizer G v)) =
      ∑ u : MulAction.orbitRel.Quotient H T, subgroupIdem K (orbitStabilizer H u) := by
  classical
  let _ := Fintype.ofFinite T
  let proj (u : MulAction.orbitRel.Quotient H T) : MulAction.orbitRel.Quotient G T :=
    Quotient.map' id (fun _ _ hab ↦ by
      obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hab
      exact MulAction.mem_orbit_iff.mpr ⟨(h : G), hh⟩) u
  rw [map_sum, ← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  induction v using Quotient.inductionOn' with
  | h w₀ =>
    rw [orbitStabilizer_mk, relTrace_subgroupIdem]
    set Gw := MulAction.stabilizer G w₀; set Hw := (H ⊓ Gw).subgroupOf H
    let fibH := Finset.univ.filter fun u : MulAction.orbitRel.Quotient H T ↦
      proj u = Quotient.mk (MulAction.orbitRel G T) w₀
    have hstab_fiber : ∀ u ∈ fibH, orbitStabilizer H u = Hw := fun u hu ↦ by
      have hproj := (Finset.mem_filter.mp hu).2
      induction u using Quotient.inductionOn' with
      | h w =>
        obtain ⟨σ, hσ⟩ := Quotient.exact hproj; change σ • w₀ = w at hσ; rw [orbitStabilizer_mk]
        ext h; simp only [Hw, Subgroup.mem_subgroupOf, Subgroup.mem_inf, SetLike.coe_mem, true_and,
          Gw, MulAction.mem_stabilizer_iff]; change (h : G) • w = w ↔ (h : G) • w₀ = w₀
        rw [← hσ, ← mul_smul, mul_comm (h : G) σ, mul_smul]
        exact ⟨fun h1 ↦ smul_left_cancel σ h1, fun h1 ↦ by rw [h1]⟩
    rw [Finset.sum_congr rfl fun u hu ↦ congrArg (subgroupIdem K) (hstab_fiber u hu),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul K]; congr 1
    let qH (t : T) : MulAction.orbitRel.Quotient H T := Quotient.mk (MulAction.orbitRel H T) t
    let orbG := Finset.univ.filter fun t : T ↦
      Quotient.mk (MulAction.orbitRel G T) t = Quotient.mk (MulAction.orbitRel G T) w₀
    have hpart : orbG.card = ∑ u ∈ fibH, (Finset.univ.filter fun t : T ↦ qH t = u).card := by
      have hsub : orbG = fibH.biUnion fun u ↦ Finset.univ.filter fun t : T ↦ qH t = u := by
        ext t; simp only [orbG, fibH, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        exact ⟨fun ht ↦ ⟨qH t, ht, rfl⟩, fun ⟨u, hu, htu⟩ ↦ by rw [← htu] at hu; exact hu⟩
      rw [hsub, Finset.card_biUnion]
      exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ht₁ ht₂ ↦
        hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
    have horbH : ∀ u ∈ fibH, (Finset.univ.filter fun t : T ↦ qH t = u).card = Hw.index := by
      intro u hu; have hs := hstab_fiber u hu; induction u using Quotient.inductionOn' with
      | h w => rw [orbitStabilizer_mk] at hs; rw [card_filter_orbit_eq_index w, hs]
    rw [card_filter_orbit_eq_index w₀, Finset.sum_congr rfl horbH, Finset.sum_const,
      smul_eq_mul] at hpart
    have hHw_ne : (Hw.index : K) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ Nat.card_pos.ne' <| by
      have hmul := Subgroup.index_mul_card Hw; rw [h0, zero_mul] at hmul; exact hmul.symm
    rw [div_eq_iff hHw_ne]; exact_mod_cast hpart

private lemma two_smul_sum_orientation_idem (K Γ : Type*) [Field K] [CommGroup Γ] [Fintype Γ]
    (Y : SerreGraph) [MulAction Γ Y.V] [MulAction Γ Y.E] [IsSerreGraphAction Γ Y]
    [ActsWithoutInversion Γ Y] [Fintype (quotientGraph Γ Y).E]
    {O : Set (quotientGraph Γ Y).E} (hO : (quotientGraph Γ Y).IsOrientation O) [Fintype O] :
    (2 : K) • ∑ s : O, subgroupIdem K (orbitStabilizer Γ s.1) =
      ∑ q : (quotientGraph Γ Y).E, subgroupIdem K (orbitStabilizer Γ q) := by
  let eO := isOrientationDartEquiv (quotientGraph Γ Y) hO
  let g : (quotientGraph Γ Y).E → MonoidAlgebra K Γ := fun q ↦ subgroupIdem K (orbitStabilizer Γ q)
  have h1 : (∑ s : O, g (eO (Sum.inl s))) = ∑ s : O, g s.1 :=
    Finset.sum_congr rfl fun s _ ↦ congrArg g (isOrientationDartEquiv_inl (quotientGraph Γ Y) hO s)
  have h2 : (∑ s : O, g (eO (Sum.inr s))) = ∑ s : O, g s.1 :=
    Finset.sum_congr rfl fun ⟨q, hq⟩ _ ↦ by
      dsimp only [g]; rw [isOrientationDartEquiv_inr (quotientGraph Γ Y) hO ⟨q, hq⟩]
      induction q using Quotient.inductionOn' with
      | h e => exact congrArg (subgroupIdem K) (orbitStabilizer_quotient_rev e)
  change (2 : K) • ∑ s : O, g s.1 = ∑ q : (quotientGraph Γ Y).E, g q
  symm; rw [← Equiv.sum_comp eO g, Fintype.sum_sum_type, h1, h2, ← two_smul K]

/-- Lemma 4.10: `T_{G/H}(χ_{K[G]}(Y)) = χ_{K[H]}(Y)`. -/
theorem eul_and_T (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (H : Subgroup G) [Fintype H] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [Finite Y.V] [Finite Y.E] :
    relTrace K G H (equivEulerChar K G Y) = equivEulerChar K H Y := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.V) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.E) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient H Y.V) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient H Y.E) := Fintype.ofFinite _
  let _ : Fintype (quotientGraph G Y).V := ‹_›; let _ : Fintype (quotientGraph G Y).E := ‹_›
  let _ : Fintype (quotientGraph H Y).V := ‹_›; let _ : Fintype (quotientGraph H Y).E := ‹_›
  obtain ⟨OG, hOG⟩ := exists_isOrientation (quotientGraph G Y)
  obtain ⟨OH, hOH⟩ := exists_isOrientation (quotientGraph H Y)
  let _ := Fintype.ofFinite OG; let _ := Fintype.ofFinite OH
  rw [exp_equi_euler_char K G Y hOG, exp_equi_euler_char K H Y hOH, map_sub]; congr 1
  · exact relTrace_sum_orbitStabilizer K G H Y.V
  · have hdbl : (2 : K) • relTrace K G H (∑ s : OG, subgroupIdem K (orbitStabilizer G s.1)) =
        (2 : K) • ∑ s : OH, subgroupIdem K (orbitStabilizer H s.1) :=
      ((map_smul ((relTrace K G H).restrictScalars K) (2 : K) _).symm.trans
        (congrArg (relTrace K G H) (two_smul_sum_orientation_idem K G Y hOG))).trans
        ((relTrace_sum_orbitStabilizer K G H Y.E).trans
          (two_smul_sum_orientation_idem K H Y hOH).symm)
    rw [← inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0) (relTrace K G H _), hdbl,
      inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)]

end EulerAndTrace

/-! ### Lemma 4.11: $N_{G/H}$ and Projective Determinants -/

section DetAndNorm

/-- Restricted `K[H][u]`-module structure on `M[u] = ModulePoly K[G] M` via `K[H][u] → K[G][u]`. -/
scoped instance instModuleSubgroupPolyModulePoly {K G : Type*} [CommRing K] [CommGroup G]
    {H : Subgroup G} {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    Module (Polynomial (MonoidAlgebra K H)) (ModulePoly (MonoidAlgebra K G) M) :=
  Module.compHom _ (algebraMap (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G)))

scoped instance instIsScalarTowerSubgroupPolyModulePoly {K G : Type*} [CommRing K] [CommGroup G]
    {H : Subgroup G} {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    IsScalarTower (Polynomial (MonoidAlgebra K H)) (Polynomial (MonoidAlgebra K G))
      (ModulePoly (MonoidAlgebra K G) M) :=
  ⟨fun p q x ↦ mul_smul (algebraMap _ _ p) q x⟩

private def modulePolyCongrLocal {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) : ModulePoly R M₁ ≃ₗ[R[X]] ModulePoly R M₂ :=
  { ModulePoly.map e.toLinearMap with
    invFun := ModulePoly.map e.symm.toLinearMap
    left_inv z := PolynomialModule.ext <| Finsupp.ext fun k ↦ e.symm_apply_apply (z.coeff k)
    right_inv z := PolynomialModule.ext <| Finsupp.ext fun k ↦ e.apply_symm_apply (z.coeff k) }

private lemma fin_proj_modulePoly_subgroup (K G : Type*) [Field K] [CharZero K] [CommGroup G]
    [Finite G] (H : Subgroup G) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    [Module.Finite (MonoidAlgebra K G) M] :
    Module.Finite (Polynomial (MonoidAlgebra K H)) (ModulePoly (MonoidAlgebra K G) M) ∧
      Module.Projective (Polynomial (MonoidAlgebra K H)) (ModulePoly (MonoidAlgebra K G) M) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let R := MonoidAlgebra K H; let A := MonoidAlgebra K G
  obtain ⟨m, π, σ, -, -, hπσ⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let N := LinearMap.ker π
  let ePolyH : (ModulePoly A M × ModulePoly A N) ≃ₗ[R[X]] ModulePoly A (Fin m → A) :=
    ((modulePolyProdEquiv A M N).trans
      (modulePolyCongrLocal (LinearMap.splitProdKerEquiv π σ hπσ))).restrictScalars R[X]
  let bMN := (polyBasis (subgroupCosetBasis K G H)).smulTower
    (ModulePoly.basis (Pi.basisFun A (Fin m)))
  have _ : Module.Finite R[X] (ModulePoly A (Fin m → A)) := Module.Finite.of_basis bMN
  have _ : Module.Free R[X] (ModulePoly A (Fin m → A)) := Module.Free.of_basis bMN
  exact ⟨Module.Finite.of_surjective
      (LinearMap.fst R[X] (ModulePoly A M) (ModulePoly A N) ∘ₗ ePolyH.symm.toLinearMap)
      ((Prod.fst_surjective (β := ModulePoly A N)).comp ePolyH.symm.surjective),
    Module.Projective.of_split
      (ePolyH.toLinearMap ∘ₗ LinearMap.inl R[X] (ModulePoly A M) (ModulePoly A N))
      (LinearMap.fst R[X] (ModulePoly A M) (ModulePoly A N) ∘ₗ ePolyH.symm.toLinearMap)
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ePolyH.symm_apply_apply]
        rfl)⟩

scoped instance instModuleFiniteSubgroupPolyModulePoly {K G : Type*} [Field K] [CharZero K]
    [CommGroup G] [Finite G] {H : Subgroup G} {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] [Module.Finite (MonoidAlgebra K G) M] :
    Module.Finite (Polynomial (MonoidAlgebra K H)) (ModulePoly (MonoidAlgebra K G) M) :=
  (fin_proj_modulePoly_subgroup K G H M).1

scoped instance instModuleProjectiveSubgroupPolyModulePoly {K G : Type*} [Field K] [CharZero K]
    [CommGroup G] [Finite G] {H : Subgroup G} {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] [Module.Finite (MonoidAlgebra K G) M] :
    Module.Projective (Polynomial (MonoidAlgebra K H)) (ModulePoly (MonoidAlgebra K G) M) :=
  (fin_proj_modulePoly_subgroup K G H M).2

/-- Lemma 4.11: for any finitely generated `K[G]`-module `M` and any
`f ∈ End_{K[G][u]}(M[u])`, `N_{G/H}(det_{K[G][u]}(f)) = det_{K[H][u]}(f)`. -/
theorem det_and_N (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Finite G] (H : Subgroup G)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    [Module.Finite (MonoidAlgebra K G) M]
    (f : Module.End (Polynomial (MonoidAlgebra K G)) (ModulePoly (MonoidAlgebra K G) M)) :
    relNormPoly K G H (LinearMap.projectiveDet f) =
      LinearMap.projectiveDet (f.restrictScalars (Polynomial (MonoidAlgebra K H))) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let R := MonoidAlgebra K H; let A := MonoidAlgebra K G
  obtain ⟨m, π, σ, -, -, hπσ⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let N := LinearMap.ker π
  let ePoly : (ModulePoly A M × ModulePoly A N) ≃ₗ[A[X]] ModulePoly A (Fin m → A) :=
    (modulePolyProdEquiv A M N).trans (modulePolyCongrLocal (LinearMap.splitProdKerEquiv π σ hπσ))
  let ePolyH : (ModulePoly A M × ModulePoly A N) ≃ₗ[R[X]] ModulePoly A (Fin m → A) :=
    ePoly.restrictScalars R[X]
  let F : Module.End A[X] (ModulePoly A (Fin m → A)) :=
    ePoly.conj (f.prodMap (LinearMap.id : Module.End A[X] (ModulePoly A N)))
  have hFH : ePolyH.conj ((f.restrictScalars R[X]).prodMap
      (LinearMap.id : Module.End R[X] (ModulePoly A N))) = F.restrictScalars R[X] :=
    LinearMap.ext fun _ ↦ rfl
  set n := Fintype.card (G ⧸ H)
  let bAX : Module.Basis (Fin n) R[X] A[X] :=
    polyBasis ((subgroupCosetBasis K G H).reindex (Fintype.equivFin (G ⧸ H)))
  let bM : Module.Basis (Fin m) A[X] (ModulePoly A (Fin m → A)) :=
    ModulePoly.basis (Pi.basisFun A (Fin m))
  let eIdx : Fin n × Fin m ≃ Fin (m * n) := (Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv
  let bMN : Module.Basis (Fin (m * n)) R[X] (ModulePoly A (Fin m → A)) :=
    (bAX.smulTower bM).reindex eIdx
  have _ : Module.Finite A[X] (ModulePoly A (Fin m → A)) := Module.Finite.of_basis bM
  have _ : Module.Free A[X] (ModulePoly A (Fin m → A)) := Module.Free.of_basis bM
  have _ : Module.Finite R[X] (ModulePoly A (Fin m → A)) := Module.Finite.of_basis bMN
  have _ : Module.Free R[X] (ModulePoly A (Fin m → A)) := Module.Free.of_basis bMN
  let ρ : A[X] →+* Matrix (Fin n) (Fin n) R[X] :=
    (LinearMap.toMatrixAlgEquiv bAX).toRingHom.comp (Algebra.lmul R[X] A[X]).toRingHom
  have hρ_det (P : A[X]) : (ρ P).det = relNormPoly K G H P := by
    rw [relNormPoly_def, ← LinearMap.det_toMatrix bAX]; rfl
  rw [projectiveDet_eq_det_of_equiv_prod ePoly f, ← LinearMap.det_toMatrix bM, ← hρ_det,
    ← silvester_fin_block_det ρ, projectiveDet_eq_det_of_equiv_prod ePolyH (f.restrictScalars R[X]),
    hFH, ← LinearMap.det_toMatrix bMN]
  congr 1; apply Matrix.ext; intro k₁ k₂
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective k₁
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k₂
  rw [blockFlattenFinAlgEquiv_apply_finProdFinEquiv, RingHom.mapMatrix_apply, Matrix.map_apply]
  change LinearMap.toMatrix bAX bAX (Algebra.lmul R[X] A[X] (LinearMap.toMatrix bM bM F i₁ i₂))
      j₁ j₂ = LinearMap.toMatrix bMN bMN (F.restrictScalars R[X])
      (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂))
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have heIdx (i : Fin m) (j : Fin n) : eIdx.symm (finProdFinEquiv (i, j)) = (j, i) :=
    eIdx.injective (by simp [eIdx])
  simp only [bMN, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, heIdx,
    Module.Basis.smulTower_apply, LinearMap.restrictScalars_apply, F.map_smul,
    Module.Basis.smulTower_repr, map_smul, Finsupp.smul_apply, smul_eq_mul]
  change bAX.repr (bM.repr (F (bM i₂)) i₁ * bAX j₂) j₁ = _; rw [mul_comm]

end DetAndNorm

/-! ### Theorem 4.12: Equivariant Induction Formulas -/

section EquivariantInductionTheorem

private def modulePolyRestrictEquiv {R A M₁ M₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃+ M₂) (he : ∀ (r : R) (m : M₁), e (algebraMap R A r • m) = r • e m) :
    let _ : Module R[X] (ModulePoly A M₁) := Module.compHom _ (algebraMap R[X] A[X])
    ModulePoly A M₁ ≃ₗ[R[X]] ModulePoly R M₂ :=
  let _ : Module R[X] (ModulePoly A M₁) := Module.compHom _ (algebraMap R[X] A[X])
  { toFun z := PolynomialModule.ofCoeff R (z.coeff.mapRange e e.map_zero)
    invFun z := PolynomialModule.ofCoeff A (z.coeff.mapRange e.symm e.symm.map_zero)
    left_inv z := PolynomialModule.ext <| Finsupp.ext fun _ ↦ by simp
    right_inv z := PolynomialModule.ext <| Finsupp.ext fun _ ↦ by simp
    map_add' _ _ := PolynomialModule.ext <| Finsupp.ext fun _ ↦ by simp
    map_smul' p z := PolynomialModule.ext <| Finsupp.ext fun k ↦ by
      change (PolynomialModule.ofCoeff R
          (((algebraMap R[X] A[X] p) • z).coeff.mapRange e e.map_zero)).coeff k =
        (p • PolynomialModule.ofCoeff R (z.coeff.mapRange e e.map_zero)).coeff k
      rw [PolynomialModule.coeff_ofCoeff, Finsupp.mapRange_apply, PolynomialModule.smul_apply,
        PolynomialModule.smul_apply, map_sum]
      exact Finset.sum_congr rfl fun ij _ ↦ by
        change e ((Polynomial.map (algebraMap R A) p).coeff ij.1 • z.coeff ij.2) =
          p.coeff ij.1 • e (z.coeff ij.2); rw [Polynomial.coeff_map, he] }

@[simp] private lemma coeff_modulePolyRestrictEquiv {R A M₁ M₂ : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃+ M₂) (he : ∀ (r : R) (m : M₁), e (algebraMap R A r • m) = r • e m)
    (z : ModulePoly A M₁) (k : ℕ) : (modulePolyRestrictEquiv e he z).coeff k = e (z.coeff k) := by
  change (PolynomialModule.ofCoeff R (z.coeff.mapRange e e.map_zero)).coeff k = e (z.coeff k)
  rw [PolynomialModule.coeff_ofCoeff, Finsupp.mapRange_apply]

@[simp] private lemma coeff_modulePolyRestrictEquiv_symm {R A M₁ M₂ : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃+ M₂) (he : ∀ (r : R) (m : M₁), e (algebraMap R A r • m) = r • e m)
    (z : ModulePoly R M₂) (k : ℕ) :
    ((modulePolyRestrictEquiv e he).symm z).coeff k = e.symm (z.coeff k) := by
  change (PolynomialModule.ofCoeff A (z.coeff.mapRange e.symm e.symm.map_zero)).coeff k = _
  rw [PolynomialModule.coeff_ofCoeff, Finsupp.mapRange_apply]

private def equivChain0SubgroupEquivK (K G : Type*) [CommRing K] [CommGroup G] (H : Subgroup G)
    (Y : SerreGraph) [MulAction G Y.V] : EquivChain0 K G Y ≃ₗ[K] EquivChain0 K H Y :=
  (equivChain0LinearEquiv K G Y).trans (equivChain0LinearEquiv K H Y).symm

private lemma equivChain0SubgroupEquivK_permBasisVec (K G : Type*) [CommRing K] [CommGroup G]
    (H : Subgroup G) (Y : SerreGraph) [MulAction G Y.V] (w : Y.V) :
    equivChain0SubgroupEquivK K G H Y (permBasisVec K G w) = permBasisVec K H w := by
  simp [equivChain0SubgroupEquivK]

private lemma equivChain0SubgroupEquivK_smul (K G : Type*) [CommRing K] [CommGroup G]
    (H : Subgroup G) (Y : SerreGraph) [MulAction G Y.V] (r : MonoidAlgebra K H)
    (x : EquivChain0 K G Y) : equivChain0SubgroupEquivK K G H Y
      (algebraMap (MonoidAlgebra K H) (MonoidAlgebra K G) r • x) =
      r • equivChain0SubgroupEquivK K G H Y x := by
  let eK := equivChain0SubgroupEquivK K G H Y; change eK (subgroupAlgHom K H r • x) = r • eK x
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, add_smul, map_add, h₁, h₂, add_smul]
  | single h c =>
    rw [subgroupAlgHom_single, show MonoidAlgebra.single (h : G) c = c • MonoidAlgebra.single
      (h : G) (1 : K) by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      show MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : K) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      smul_assoc, smul_assoc, map_smul]; congr 1
    let actG : EquivChain0 K G Y →ₗ[K] EquivChain0 K G Y :=
      { toFun := (MonoidAlgebra.single (h : G) (1 : K) • ·), map_add' := smul_add _,
        map_smul' := fun a y ↦ smul_comm _ a y }
    let actH : EquivChain0 K H Y →ₗ[K] EquivChain0 K H Y :=
      { toFun := (MonoidAlgebra.single h (1 : K) • ·), map_add' := smul_add _,
        map_smul' := fun a y ↦ smul_comm _ a y }
    suffices eK.toLinearMap.comp actG = actH.comp eK.toLinearMap from DFunLike.congr_fun this x
    refine (permModuleBasis K G Y.V).ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, actG, actH, LinearMap.coe_mk,
      AddHom.coe_mk, permModuleBasis_apply, single_smul_permBasisVec, one_smul, eK,
      equivChain0SubgroupEquivK_permBasisVec]; rfl

private def equivChain0SubgroupPolyEquiv (K G : Type*) [CommRing K] [CommGroup G] (H : Subgroup G)
    (Y : SerreGraph) [MulAction G Y.V] :
    ModulePoly (MonoidAlgebra K G) (EquivChain0 K G Y) ≃ₗ[Polynomial (MonoidAlgebra K H)]
      ModulePoly (MonoidAlgebra K H) (EquivChain0 K H Y) :=
  modulePolyRestrictEquiv (equivChain0SubgroupEquivK K G H Y).toAddEquiv
    (equivChain0SubgroupEquivK_smul K G H Y)

/-- First identity in Theorem 4.12:
`N_{G/H}(γ_{(Y, G)}(u)) = γ_{(Y, H)}(u)`. -/
theorem relNormSeries_equivGamma (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (H : Subgroup G) [Fintype H] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [Finite Y.V] [Finite Y.E] :
    relNormSeries K G H (equivGamma K G Y) = equivGamma K H Y := by
  let R := MonoidAlgebra K H; let A := MonoidAlgebra K G
  let _ : IsScalarTower ℚ K R := isScalarTower_rat_monoidAlgebra K H
  let _ : IsScalarTower ℚ K A := isScalarTower_rat_monoidAlgebra K G
  let ιQ : R →ₐ[ℚ] A := (subgroupAlgHom K H).restrictScalars ℚ
  have hlog : logPowerSeries A (1 - (PowerSeries.X : A⟦X⟧) ^ 2) =
      algebraMap R⟦X⟧ A⟦X⟧ (logPowerSeries R (1 - (PowerSeries.X : R⟦X⟧) ^ 2)) := by
    have hmap := algHom_logPowerSeries (powerSeriesMapAlgHom ιQ)
      (by simp : PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ 2) = 1)
    rw [show powerSeriesMapAlgHom ιQ (1 - (PowerSeries.X : R⟦X⟧) ^ 2) =
      1 - (PowerSeries.X : A⟦X⟧) ^ 2 by
        rw [map_sub, map_one, map_pow, powerSeriesMapAlgHom_apply, PowerSeries.map_X]] at hmap
    exact hmap.symm
  have hzero : PowerSeries.constantCoeff
      (PowerSeries.C (-equivEulerChar K G Y) * logPowerSeries A (1 - (PowerSeries.X : A⟦X⟧) ^ 2)) =
      0 := by rw [map_mul, constantCoeff_logPowerSeries, mul_zero]
  rw [equivGamma_def, equivGamma_def, powerSeriesPow_def, powerSeriesPow_def,
    exp_and_T_N K G H hzero]; congr 1
  rw [show PowerSeries.C (-equivEulerChar K G Y) *
      logPowerSeries A (1 - (PowerSeries.X : A⟦X⟧) ^ 2) =
      logPowerSeries R (1 - (PowerSeries.X : R⟦X⟧) ^ 2) • PowerSeries.C (-equivEulerChar K G Y) by
        rw [hlog, Algebra.smul_def, mul_comm],
    LinearMap.map_smul, relTraceSeries_C, map_neg, eul_and_T K G H Y, smul_eq_mul, mul_comm]

/-- Second identity in Theorem 4.12:
`N_{G/H}(η_{(Y, G)}(u)) = η_{(Y, H)}(u)`. -/
theorem relNormPoly_equivEta (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (H : Subgroup G) [Fintype H] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.V] [Fintype Y.E] :
    relNormPoly K G H (equivEta K G Y) = equivEta K H Y := by
  classical
  let R := MonoidAlgebra K H; let A := MonoidAlgebra K G
  let eChain := equivChain0SubgroupPolyEquiv K G H Y; let eK := equivChain0SubgroupEquivK K G H Y
  let fG := omegaPoly A (EquivChain0 K G Y) (equivDeltaPoly K G Y)
  let fH := omegaPoly R (EquivChain0 K H Y) (equivDeltaPoly K H Y)
  rw [equivEta_def, equivEta_def, det_and_N K G H (EquivChain0 K G Y) fG]
  have hconj : eChain.conj (fG.restrictScalars R[X]) = fH := by
    dsimp only [eChain, equivChain0SubgroupPolyEquiv]
    apply LinearMap.ext; intro z; apply PolynomialModule.ext; ext k
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
      coeff_modulePolyRestrictEquiv, coeff_omegaPoly_apply, coeff_omegaPoly_apply, map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_; rw [coeff_modulePolyRestrictEquiv_symm]
    let lhsL : EquivChain0 K H Y →ₗ[K] EquivChain0 K H Y :=
      eK.toLinearMap.comp (((equivDeltaPoly K G Y).coeff ij.1).restrictScalars K |>.comp
        eK.symm.toLinearMap)
    let rhsL : EquivChain0 K H Y →ₗ[K] EquivChain0 K H Y :=
      ((equivDeltaPoly K H Y).coeff ij.1).restrictScalars K
    suffices lhsL = rhsL from DFunLike.congr_fun this (z.coeff ij.2)
    refine (permModuleBasis K H Y.V).ext fun w ↦ ?_
    have hsymm_w : eK.symm (permBasisVec K H w) = permBasisVec K G w := eK.injective (by
      rw [eK.apply_symm_apply]; exact (equivChain0SubgroupEquivK_permBasisVec K G H Y w).symm)
    simp only [lhsL, rhsL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.restrictScalars_apply, permModuleBasis_apply, hsymm_w]
    rcases ij.1 with _ | _ | _ | d
    · dsimp only [eK]; simp [equivDeltaPoly_def, equivChain0SubgroupEquivK_permBasisVec]
    · rw [show (equivDeltaPoly K G Y).coeff 1 = -equivAdjOp K G Y by
        simp [equivDeltaPoly_def, Polynomial.coeff_one],
        show (equivDeltaPoly K H Y).coeff 1 = -equivAdjOp K H Y by
          simp [equivDeltaPoly_def, Polynomial.coeff_one],
        LinearMap.neg_apply, LinearMap.neg_apply, map_neg, equivAdjOp_permBasisVec,
        equivAdjOp_permBasisVec, map_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ equivChain0SubgroupEquivK_permBasisVec ..
    · dsimp only [eK]; rw [show (equivDeltaPoly K G Y).coeff 2 = equivQOp K G Y by
        simp [equivDeltaPoly_def, Polynomial.coeff_one],
        show (equivDeltaPoly K H Y).coeff 2 = equivQOp K H Y by
          simp [equivDeltaPoly_def, Polynomial.coeff_one],
        equivQOp_apply, equivQOp_apply, equivValencyOp_permBasisVec, equivValencyOp_permBasisVec,
        map_sub, map_smul, equivChain0SubgroupEquivK_permBasisVec]
    · rw [show (equivDeltaPoly K G Y).coeff (d + 3) = 0 by
        rw [equivDeltaPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]; simp,
        show (equivDeltaPoly K H Y).coeff (d + 3) = 0 by
          rw [equivDeltaPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]; simp,
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  dsimp only [fG, fH, R, A] at hconj ⊢
  rw [← hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.projectiveDet_conj]

/-- Third identity in Theorem 4.12:
`N_{G/H}(θ_{(Y, G)}(u)) = θ_{(Y, H)}(u)`. -/
theorem relNormSeries_equivIharaZeta (K G : Type*) [Field K] [CharZero K] [CommGroup G]
    [Fintype G] (H : Subgroup G) [Fintype H] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [Finite Y.V] [Fintype Y.E] :
    relNormSeries K G H (equivIharaZeta K G Y) = equivIharaZeta K H Y := by
  have hG := (equivIharaZeta_inv_eq K G Y).2; have hH := (equivIharaZeta_inv_eq K H Y).2
  have hmap := congrArg (relNormSeries K G H) hG
  rw [map_mul, map_mul, map_one, relNormSeries_equivGamma K G H Y, relNormSeries_coe_poly,
    relNormPoly_equivEta K G H Y] at hmap
  calc relNormSeries K G H (equivIharaZeta K G Y)
    _ = relNormSeries K G H (equivIharaZeta K G Y) * (equivIharaZeta K H Y * (equivGamma K H Y *
          ((equivEta K H Y : Polynomial (MonoidAlgebra K H)) :
            PowerSeries (MonoidAlgebra K H)))) := by rw [hH, mul_one]
    _ = (relNormSeries K G H (equivIharaZeta K G Y) * (equivGamma K H Y *
          ((equivEta K H Y : Polynomial (MonoidAlgebra K H)) :
            PowerSeries (MonoidAlgebra K H)))) * equivIharaZeta K H Y := by ring
    _ = equivIharaZeta K H Y := by rw [hmap, one_mul]

/-- Theorem 4.12: equivariant induction formulas for `γ`, `η`, and `θ`. -/
theorem ind_really (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (H : Subgroup G) [Fintype H] (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [Finite Y.V] [Fintype Y.E] :
    relNormSeries K G H (equivGamma K G Y) = equivGamma K H Y ∧
      relNormPoly K G H (equivEta K G Y) = equivEta K H Y ∧
      relNormSeries K G H (equivIharaZeta K G Y) = equivIharaZeta K H Y :=
  ⟨relNormSeries_equivGamma K G H Y, relNormPoly_equivEta K G H Y,
    relNormSeries_equivIharaZeta K G H Y⟩

/-- Coefficientwise quotient projection `π_H : K[G][u] →ₐ[K[u]] K[G ⧸ H][u]`. -/
def quotProjPolyAlgHom (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G] (H : Subgroup G) :
    Polynomial (MonoidAlgebra K G) →ₐ[K[X]] Polynomial (MonoidAlgebra K (G ⧸ H)) :=
  polyMapAlgHom (quotProjAlgHom K H)

theorem quotProjPolyAlgHom_def (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G]
    (H : Subgroup G) (P : Polynomial (MonoidAlgebra K G)) :
    quotProjPolyAlgHom K H P = Polynomial.map (quotProjAlgHom K H).toRingHom P := by
  unfold quotProjPolyAlgHom; rfl

@[simp] theorem quotProjPolyAlgHom_C (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G]
    (H : Subgroup G) (x : MonoidAlgebra K G) :
    quotProjPolyAlgHom K H (Polynomial.C x) = Polynomial.C (quotProjAlgHom K H x) := by
  simp [quotProjPolyAlgHom_def]

@[simp] theorem quotProjPolyAlgHom_X (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G]
    (H : Subgroup G) : quotProjPolyAlgHom K H Polynomial.X = Polynomial.X := by
  simp [quotProjPolyAlgHom_def]

end EquivariantInductionTheorem

end
end Papers.arxiv_2508_07373
