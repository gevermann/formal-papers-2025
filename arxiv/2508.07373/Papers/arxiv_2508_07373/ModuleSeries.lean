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

public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Polynomial and Power Series Modules and Convolution Endomorphism Algebras

Formalizes §2.1 and §2.1.1 of Gambheera–Vallières
(`arXiv:2508.07373v1`) under standard Lean axioms: scalar algebra structures on polynomial and
formal power series rings over not-necessarily-commutative $R$-algebras, polynomial and formal
power series modules $M[u]$ and $M\llbracket u \rrbracket$, Cauchy convolution endomorphism
algebra isomorphisms, and Noetherian base-change compatibility.

## Main declarations

- `instAlgebraPolyOfAlgebra`, `instAlgebraPowerSeriesOfAlgebra`: $R[X]$-algebra and
  $R\llbracket X \rrbracket$-algebra structures on $A[X]$ and $A\llbracket X \rrbracket$ for a
  not-necessarily-commutative $R$-algebra $A$.
- `polyMapAlgHom`, `powerSeriesMapAlgHom`: coefficientwise $R[X]$-algebra and
  $R\llbracket X \rrbracket$-algebra morphisms induced by $\varphi : A \to B$.
- `ModulePowerSeries`, `ModulePoly`: formal power series $M\llbracket u \rrbracket$ and formal
  polynomials $M[u]$ (`PolynomialModule R M`) with coefficients in an $R$-module $M$, together
  with scalar towers, functorial `map`, basis transport (`ModulePowerSeries.basis`,
  `ModulePoly.basis`), and inclusion `ModulePoly.toPowerSeries`.
- `polyTensorEquiv`, `powerSeriesTensorHom`, `powerSeriesTensorEquiv`: tensor-product comparisons
  $R[u] \otimes_R M \simeq M[u]$ and $R\llbracket u \rrbracket \otimes_R M \simeq
  M\llbracket u \rrbracket$.
- `omegaPolyHom`, `omegaPoly`: Cauchy convolution $R[u]$-algebra morphism and isomorphism
  $\mathrm{End}_R(M)[u] \xrightarrow{\sim} \mathrm{End}_{R[u]}(M[u])$.
- `compBaseChange`: base-change isomorphism $R\llbracket u \rrbracket \otimes_{R[u]} M[u] \simeq
  M\llbracket u \rrbracket$ over a Noetherian commutative ring $R$.
- `omegaPowerSeries`: Cauchy convolution $R\llbracket u \rrbracket$-algebra isomorphism
  $\mathrm{End}_R(M)\llbracket u \rrbracket \xrightarrow{\sim}
  \mathrm{End}_{R\llbracket u \rrbracket}(M\llbracket u \rrbracket)$.

## Source correspondence

- §2.1.1, scalar action and tensor/basis remarks ->
  `instAlgebraPolyOfAlgebra`, `instAlgebraPowerSeriesOfAlgebra`, `polyMapAlgHom`,
  `powerSeriesMapAlgHom`, `ModulePoly`, `ModulePowerSeries`, `polyTensorEquiv`,
  `ModulePoly.basis`, `ModulePowerSeries.basis`.
- Theorem 2.1 -> `omegaPoly`, `coeff_omegaPoly_apply` (extending
  `omegaPolyHom`, `coeff_omegaPolyHom_apply`).
- Proposition 2.2 -> `compBaseChange`, `compBaseChange_tmul`
  (via `powerSeriesTensorHom`, `powerSeriesTensorEquiv`).
- Theorem 2.3 -> `omegaPowerSeries`, `coeff_omegaPowerSeries_apply`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2508_07373
noncomputable section
open Finset Polynomial PowerSeries TensorProduct

private lemma sum_antidiag_swap {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (k : ℕ) :
    (∑ ij ∈ antidiagonal k, f ij.1 ij.2) = ∑ ij ∈ antidiagonal k, f ij.2 ij.1 :=
  Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun p ↦ f p.2 p.1)

private lemma sum_antidiag_assoc {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M) (k : ℕ) :
    (∑ pq ∈ antidiagonal k, ∑ ij ∈ antidiagonal pq.1, F ij.1 ij.2 pq.2) =
      ∑ rs ∈ antidiagonal k, ∑ jl ∈ antidiagonal rs.2, F rs.1 jl.1 jl.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ h; dsimp; rw [mem_sigma] at h ⊢
    change (ab, c) ∈ antidiagonal k ∧ (a, b) ∈ antidiagonal ab at h
    change (a, b + c) ∈ antidiagonal k ∧ (b, c) ∈ antidiagonal (b + c)
    rw [mem_antidiagonal, mem_antidiagonal] at h ⊢
    change ab + c = k ∧ a + b = ab at h; change a + (b + c) = k ∧ b + c = b + c; omega
  · rintro ⟨⟨ab₁, c₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨ab₂, c₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq
    simp only [mem_sigma, mem_antidiagonal] at h₁ h₂; dsimp only at heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨hfst, hsnd⟩
    obtain rfl := congrArg Prod.fst hfst; obtain rfl := congrArg Prod.fst (eq_of_heq hsnd)
    obtain rfl := congrArg Prod.snd (eq_of_heq hsnd); obtain rfl : ab₁ = ab₂ := by omega
    rfl
  · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ h; rw [mem_sigma] at h
    change (a, bc) ∈ antidiagonal k ∧ (b, c) ∈ antidiagonal bc at h
    rw [mem_antidiagonal, mem_antidiagonal] at h; change a + bc = k ∧ b + c = bc at h
    refine ⟨⟨(a + b, c), (a, b)⟩, ?_, Sigma.ext (Prod.ext rfl h.2) HEq.rfl⟩
    rw [mem_sigma]; change (a + b, c) ∈ antidiagonal k ∧ (a, b) ∈ antidiagonal (a + b)
    rw [mem_antidiagonal, mem_antidiagonal]; change (a + b) + c = k ∧ a + b = a + b; omega

private lemma sum_antidiag_comm_assoc {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M) (k : ℕ) :
    (∑ pq ∈ antidiagonal k, ∑ ij ∈ antidiagonal pq.2, F ij.1 pq.1 ij.2) =
      ∑ rs ∈ antidiagonal k, ∑ jl ∈ antidiagonal rs.2, F rs.1 jl.1 jl.2 := by
  rw [← sum_antidiag_assoc (fun a b c ↦ F b a c) k, ← sum_antidiag_assoc F k]
  exact sum_congr rfl fun ab _ ↦ sum_antidiag_swap (fun a b ↦ F b a ab.2) ab.1

section NonCommSeriesAlgebra
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Natural $R[X]$-algebra structure on $A[X]$ for a not-necessarily-commutative $R$-algebra
$A$. -/
scoped instance (priority := 900) instAlgebraPolyOfAlgebra : Algebra R[X] A[X] :=
  (Polynomial.mapRingHom (algebraMap R A)).toAlgebra' fun p q ↦ by
    ext k; simp only [Polynomial.coeff_mul, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (sum_antidiag_swap (fun i j ↦ algebraMap R A (p.coeff i) * q.coeff j) k).trans
      (sum_congr rfl fun _ _ ↦ Algebra.commutes _ _)

/-- Natural $R\llbracket X \rrbracket$-algebra structure on $A\llbracket X \rrbracket$. -/
scoped instance (priority := 900) instAlgebraPowerSeriesOfAlgebra : Algebra R⟦X⟧ A⟦X⟧ :=
  (PowerSeries.map (algebraMap R A)).toAlgebra' fun f g ↦ by
    ext k; simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map]
    exact (sum_antidiag_swap (fun i j ↦ algebraMap R A (PowerSeries.coeff i f) *
      PowerSeries.coeff j g) k).trans (sum_congr rfl fun _ _ ↦ Algebra.commutes _ _)

/-- Coefficientwise $R[X]$-algebra morphism $A[X] \to B[X]$ induced by $\varphi : A \to B$. -/
@[expose] def polyMapAlgHom (φ : A →ₐ[R] B) : A[X] →ₐ[R[X]] B[X] :=
  { toRingHom := Polynomial.mapRingHom φ.toRingHom
    commutes' p := by
      change Polynomial.map φ.toRingHom (Polynomial.map (algebraMap R A) p) =
        Polynomial.map (algebraMap R B) p; ext k; simp [φ.commutes] }

@[simp] theorem polyMapAlgHom_apply (φ : A →ₐ[R] B) (p : A[X]) :
    polyMapAlgHom φ p = Polynomial.map φ.toRingHom p := rfl

/-- Coefficientwise $R\llbracket X \rrbracket$-algebra morphism induced by $\varphi : A \to B$. -/
@[expose] def powerSeriesMapAlgHom (φ : A →ₐ[R] B) : A⟦X⟧ →ₐ[R⟦X⟧] B⟦X⟧ :=
  { toRingHom := PowerSeries.map φ.toRingHom
    commutes' f := by
      change PowerSeries.map φ.toRingHom (PowerSeries.map (algebraMap R A) f) =
        PowerSeries.map (algebraMap R B) f; ext k; simp [φ.commutes] }

@[simp] theorem powerSeriesMapAlgHom_apply (φ : A →ₐ[R] B) (F : A⟦X⟧) :
    powerSeriesMapAlgHom φ F = PowerSeries.map φ.toRingHom F := rfl
end NonCommSeriesAlgebra

/-- Formal power series $M\llbracket u \rrbracket$ with coefficients in an $R$-module $M$. -/
structure ModulePowerSeries (R M : Type*) where
  /-- Coefficient sequence `ℕ → M`. -/
  coeff : ℕ → M

namespace ModulePowerSeries
/-- Extensionality of formal power series with module coefficients via `coeff`. -/
@[ext] theorem ext {R M : Type*} {x y : ModulePowerSeries R M} (h : ∀ n, x.coeff n = y.coeff n) :
    x = y := by cases x; cases y; simp only [mk.injEq]; funext n; exact h n

/-- Equivalence `ModulePowerSeries R M ≃ (ℕ → M)`. -/
@[expose] def coeffEquiv (R M : Type*) : ModulePowerSeries R M ≃ (ℕ → M) :=
  ⟨coeff, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

section AddGroup
variable {R M : Type*} [AddCommGroup M]

/-- Coefficientwise additive commutative group structure on `ModulePowerSeries R M`. -/
scoped instance instAddCommGroup : AddCommGroup (ModulePowerSeries R M) :=
  (coeffEquiv R M).addCommGroup

variable (R M) in
/-- Additive equivalence `ModulePowerSeries R M ≃+ (ℕ → M)`. -/
@[expose] def coeffAddEquiv : ModulePowerSeries R M ≃+ (ℕ → M) := (coeffEquiv R M).addEquiv

@[simp] theorem coeff_zero (n : ℕ) : (0 : ModulePowerSeries R M).coeff n = 0 := rfl
@[simp] theorem coeff_add (x y : ModulePowerSeries R M) (n : ℕ) :
    (x + y).coeff n = x.coeff n + y.coeff n := rfl
@[simp] theorem coeff_neg (x : ModulePowerSeries R M) (n : ℕ) : (-x).coeff n = -x.coeff n := rfl
@[simp] theorem coeff_sub (x y : ModulePowerSeries R M) (n : ℕ) :
    (x - y).coeff n = x.coeff n - y.coeff n := rfl
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ModulePowerSeries R M) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (AddMonoidHom.mk' (fun x : ModulePowerSeries R M ↦ x.coeff n) fun _ _ ↦ rfl) f s
end AddGroup

section Module
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Coefficientwise $R$-module structure on `ModulePowerSeries R M`. -/
scoped instance instModuleBase : Module R (ModulePowerSeries R M) := (coeffAddEquiv R M).module R

@[simp] theorem coeff_smul_base (r : R) (x : ModulePowerSeries R M) (n : ℕ) :
    (r • x).coeff n = r • x.coeff n := rfl

/-- Cauchy convolution scalar action of $R\llbracket X \rrbracket$ on `ModulePowerSeries R M`. -/
scoped instance instSMulPowerSeries : SMul R⟦X⟧ (ModulePowerSeries R M) :=
  ⟨fun f x ↦ ⟨fun k ↦ ∑ ij ∈ antidiagonal k, PowerSeries.coeff ij.1 f • x.coeff ij.2⟩⟩

@[simp] theorem coeff_smul (f : R⟦X⟧) (x : ModulePowerSeries R M) (k : ℕ) :
    (f • x).coeff k = ∑ ij ∈ antidiagonal k, PowerSeries.coeff ij.1 f • x.coeff ij.2 := rfl

/-- Natural $R\llbracket X \rrbracket$-module structure on `ModulePowerSeries R M`. -/
scoped instance instModulePowerSeries : Module R⟦X⟧ (ModulePowerSeries R M) where
  one_smul x := ext fun k ↦ by
    rw [coeff_smul, sum_eq_single (0, k) (fun ij hij hne ↦ ?_) (by simp)]; · simp
    simp [PowerSeries.coeff_one,
      show ij.1 ≠ 0 from fun h1 ↦ hne (Prod.ext h1 (by have := mem_antidiagonal.mp hij; omega))]
  mul_smul f g x := ext fun k ↦ by
    simp only [coeff_smul, PowerSeries.coeff_mul, sum_smul, mul_smul, smul_sum]
    exact sum_antidiag_assoc
      (fun a b c ↦ PowerSeries.coeff a f • PowerSeries.coeff b g • x.coeff c) k
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp [smul_add, sum_add_distrib]
  add_smul _ _ _ := ext fun _ ↦ by simp [add_smul, sum_add_distrib]
  zero_smul _ := ext fun _ ↦ by simp

/-- Restricted $R[X]$-module structure on `ModulePowerSeries R M` along
$R[X] \to R\llbracket X \rrbracket$. -/
scoped instance instModulePoly : Module R[X] (ModulePowerSeries R M) :=
  Module.compHom (ModulePowerSeries R M) (algebraMap R[X] R⟦X⟧)

/-- Scalar tower compatibility `IsScalarTower R R⟦X⟧ (ModulePowerSeries R M)`. -/
scoped instance instIsScalarTowerBase : IsScalarTower R R⟦X⟧ (ModulePowerSeries R M) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ by simp [smul_sum, mul_smul]⟩

/-- Scalar tower compatibility `IsScalarTower R[X] R⟦X⟧ (ModulePowerSeries R M)`. -/
scoped instance instIsScalarTowerPoly : IsScalarTower R[X] R⟦X⟧ (ModulePowerSeries R M) :=
  ⟨fun p f x ↦ mul_smul (algebraMap R[X] R⟦X⟧ p) f x⟩

/-- Scalar tower compatibility `IsScalarTower R R[X] (ModulePowerSeries R M)`. -/
scoped instance instIsScalarTowerBasePoly : IsScalarTower R R[X] (ModulePowerSeries R M) where
  smul_assoc r p x := by
    change (algebraMap R[X] R⟦X⟧ (r • p)) • x = r • ((algebraMap R[X] R⟦X⟧ p) • x)
    rw [Algebra.smul_def, map_mul, mul_smul, ← IsScalarTower.algebraMap_apply]
    exact IsScalarTower.algebraMap_smul R⟦X⟧ r _

variable (R M) in
/-- Constant-term $R$-linear embedding $M \hookrightarrow M\llbracket u \rrbracket$. -/
@[expose] def ofModule : M →ₗ[R] ModulePowerSeries R M :=
  { toFun m := ⟨fun k ↦ if k = 0 then m else 0⟩
    map_add' _ _ := ext fun _ ↦ by dsimp; split_ifs <;> simp
    map_smul' _ _ := ext fun _ ↦ by dsimp; split_ifs <;> simp }

@[simp] theorem coeff_ofModule (m : M) (k : ℕ) :
    (ofModule R M m).coeff k = if k = 0 then m else 0 := rfl

/-- Coefficient shift formula for scalar multiplication by $X^n \in R\llbracket X \rrbracket$. -/
lemma coeff_X_pow_smul (n : ℕ) (x : ModulePowerSeries R M) (k : ℕ) :
    ((PowerSeries.X ^ n : R⟦X⟧) • x).coeff k = if n ≤ k then x.coeff (k - n) else 0 := by
  simp only [coeff_smul, PowerSeries.coeff_X_pow]; split_ifs with hnk
  · rw [sum_eq_single (n, k - n) (fun ij hij hne ↦ ?_)
      (fun h ↦ absurd (mem_antidiagonal.mpr (Nat.add_sub_of_le hnk)) h)]; · simp
    have h1 : ij.1 ≠ n := fun h1 ↦ hne (Prod.ext h1 (by have := mem_antidiagonal.mp hij; omega))
    simp [h1]
  · exact sum_eq_zero fun ij hij ↦ by
      simp [show ij.1 ≠ n by have := mem_antidiagonal.mp hij; omega]

private lemma decomp_trunc (x : ModulePowerSeries R M) (N : ℕ) :
    x = (∑ j ∈ range N, (PowerSeries.X ^ j : R⟦X⟧) • ofModule R M (x.coeff j)) +
      (PowerSeries.X ^ N : R⟦X⟧) • ⟨fun j ↦ x.coeff (N + j)⟩ := by
  ext k; rw [coeff_add, coeff_sum, coeff_X_pow_smul]; split_ifs with hNk
  · rw [sum_eq_zero fun j hj ↦ ?_, zero_add]
    · exact congrArg x.coeff (Nat.add_sub_of_le hNk).symm
    have hjk : j < k := lt_of_lt_of_le (mem_range.mp hj) hNk
    rw [coeff_X_pow_smul, ite_eq_left_iff.mpr fun h ↦ absurd hjk.le h, coeff_ofModule,
      ite_eq_right_iff.mpr (by omega)]
  · rw [add_zero, sum_eq_single k (fun j _ hj ↦ ?_)
      (fun h ↦ absurd (mem_range.mpr (not_le.mp hNk)) h)]
    · rw [coeff_X_pow_smul]; simp
    · rw [coeff_X_pow_smul]; split_ifs <;> [exact ite_eq_right_iff.mpr (by omega); rfl]

/-- Functorial $R\llbracket u \rrbracket$-linear map induced by $\varphi : M \to N$. -/
@[expose] def map (φ : M →ₗ[R] N) : ModulePowerSeries R M →ₗ[R⟦X⟧] ModulePowerSeries R N :=
  { toFun x := ⟨fun k ↦ φ (x.coeff k)⟩, map_add' _ _ := ext fun _ ↦ map_add φ _ _,
    map_smul' _ _ := ext fun _ ↦ by simp [map_sum] }

@[simp] theorem coeff_map (φ : M →ₗ[R] N) (x : ModulePowerSeries R M) (k : ℕ) :
    (map φ x).coeff k = φ (x.coeff k) := rfl
end Module
end ModulePowerSeries
open scoped ModulePowerSeries

/-- Canonical $R\llbracket u \rrbracket$-algebra isomorphism
$\mathrm{End}_R(M)\llbracket u \rrbracket \xrightarrow{\sim}
\mathrm{End}_{R\llbracket u \rrbracket}(M\llbracket u \rrbracket)$ given by Cauchy convolution
for an arbitrary $R$-module $M$. -/
@[expose] def omegaPowerSeries (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    PowerSeries (Module.End R M) ≃ₐ[R⟦X⟧] Module.End R⟦X⟧ (ModulePowerSeries R M) where
  toFun P :=
    { toFun x := ⟨fun k ↦ ∑ ij ∈ antidiagonal k, PowerSeries.coeff ij.1 P (x.coeff ij.2)⟩
      map_add' _ _ := ModulePowerSeries.ext fun _ ↦ by simp [sum_add_distrib]
      map_smul' Q x := ModulePowerSeries.ext fun k ↦ by
        simp_rw [ModulePowerSeries.coeff_smul, map_sum, map_smul, smul_sum]
        exact sum_antidiag_comm_assoc
          (fun a b c ↦ PowerSeries.coeff a Q • PowerSeries.coeff b P (x.coeff c)) k }
  invFun F := PowerSeries.mk fun i ↦
    { toFun m := (F (ModulePowerSeries.ofModule R M m)).coeff i, map_add' _ _ := by simp,
      map_smul' r a := by
        have hr : ModulePowerSeries.ofModule R M (r • a) =
            PowerSeries.C r • ModulePowerSeries.ofModule R M a := by
          rw [← PowerSeries.algebraMap_eq, IsScalarTower.algebraMap_smul]; exact map_smul _ r a
        rw [hr, F.map_smul, ModulePowerSeries.coeff_smul,
          sum_eq_single (0, i) (fun ij hij hne ↦ ?_) (by simp)]; · simp
        have h0 : ij.1 ≠ 0 :=
          fun h1 ↦ hne (Prod.ext h1 (by have := mem_antidiagonal.mp hij; omega))
        simp [PowerSeries.coeff_C, h0] }
  left_inv P := by
    ext i m; simp only [PowerSeries.coeff_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ModulePowerSeries.coeff_ofModule]
    rw [sum_eq_single (i, 0) (fun ij hij hne ↦ ?_) (by simp)]; · simp
    have h2 : ij.2 ≠ 0 := fun h2 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hij; omega) h2)
    simp [h2]
  right_inv F := LinearMap.ext fun x ↦ ModulePowerSeries.ext fun k ↦ by
    conv_rhs => rw [ModulePowerSeries.decomp_trunc x (k + 1)]
    rw [map_add, map_sum, F.map_smul, ModulePowerSeries.coeff_add,
      ModulePowerSeries.coeff_X_pow_smul, ite_eq_right_iff.mpr (by omega), add_zero,
      ModulePowerSeries.coeff_sum]; dsimp
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_flip]; refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [F.map_smul, ModulePowerSeries.coeff_X_pow_smul, ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
    simp [Nat.sub_sub_self hjk]
  map_mul' P Q := LinearMap.ext fun x ↦ ModulePowerSeries.ext fun k ↦ by
    change (∑ pq ∈ antidiagonal k, PowerSeries.coeff pq.1 (P * Q) (x.coeff pq.2)) =
      ∑ rs ∈ antidiagonal k, PowerSeries.coeff rs.1 P
        (∑ jl ∈ antidiagonal rs.2, PowerSeries.coeff jl.1 Q (x.coeff jl.2))
    simp_rw [PowerSeries.coeff_mul, LinearMap.sum_apply, map_sum]
    exact sum_antidiag_assoc
      (fun a b c ↦ PowerSeries.coeff a P (PowerSeries.coeff b Q (x.coeff c))) k
  map_add' _ _ := LinearMap.ext fun _ ↦ ModulePowerSeries.ext fun _ ↦ by simp [sum_add_distrib]
  commutes' f := LinearMap.ext fun x ↦ ModulePowerSeries.ext fun k ↦ by
    change (∑ ij ∈ antidiagonal k, PowerSeries.coeff ij.1
      (PowerSeries.map (algebraMap R (Module.End R M)) f) (x.coeff ij.2)) = (f • x).coeff k
    simp [Module.algebraMap_end_apply]

/-- Formal polynomials $M[u]$ over $R[u]$, backed by canonical `PolynomialModule R M`. -/
abbrev ModulePoly (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Type _ :=
  PolynomialModule R M

namespace ModulePoly
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (R) in
/-- Monomial $R$-linear map $m \mapsto m u^n$ into $M[u]$. -/
abbrev single (n : ℕ) : M →ₗ[R] ModulePoly R M := PolynomialModule.lsingle R n

variable (R M) in
/-- Constant-term $R$-linear embedding $M \hookrightarrow M[u]$. -/
abbrev ofModule : M →ₗ[R] ModulePoly R M := PolynomialModule.lsingle R 0

/-- Functorial $R[u]$-linear map $M[u] \to N[u]$ induced by $\varphi : M \to N$. -/
@[expose] def map (φ : M →ₗ[R] N) : ModulePoly R M →ₗ[R[X]] ModulePoly R N :=
  { toFun := PolynomialModule.map R φ, map_add' := map_add (PolynomialModule.map R φ),
    map_smul' p q := by simpa using PolynomialModule.map_smul R φ p q }

@[simp] theorem coeff_map (φ : M →ₗ[R] N) (x : ModulePoly R M) (k : ℕ) :
    (map φ x).coeff k = φ (x.coeff k) := rfl

/-- Canonical $R[u]$-linear inclusion $M[u] \hookrightarrow M\llbracket u \rrbracket$. -/
@[expose] def toPowerSeries : ModulePoly R M →ₗ[R[X]] ModulePowerSeries R M :=
  { toFun x := ⟨fun k ↦ x.coeff k⟩, map_add' _ _ := rfl,
    map_smul' P x := ModulePowerSeries.ext fun k ↦ by
      change (P • x).coeff k =
        ((P : R⟦X⟧) • (⟨fun n ↦ x.coeff n⟩ : ModulePowerSeries R M)).coeff k
      simp [PolynomialModule.smul_apply] }

@[simp] theorem coeff_toPowerSeries (x : ModulePoly R M) (k : ℕ) :
    (toPowerSeries x).coeff k = x.coeff k := rfl
end ModulePoly

/-- Canonical $R[u]$-linear isomorphism $R[u] \otimes_R M \simeq M[u]$. -/
@[expose] def polyTensorEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    R[X] ⊗[R] M ≃ₗ[R[X]] ModulePoly R M :=
  PolynomialModule.polynomialTensorProductLEquivPolynomialModule R M

section ModuleSeriesAPI
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

@[simp] theorem coeff_omegaPowerSeries_apply (P : PowerSeries (Module.End R M))
    (x : ModulePowerSeries R M) (k : ℕ) : (omegaPowerSeries R M P x).coeff k =
      ∑ ij ∈ antidiagonal k, PowerSeries.coeff ij.1 P (x.coeff ij.2) := rfl

/-- Transport of a finite $R$-basis of $M$ to an $R\llbracket u \rrbracket$-basis. -/
def ModulePowerSeries.basis [Fintype ι] (b : Module.Basis ι R M) :
    Module.Basis ι R⟦X⟧ (ModulePowerSeries R M) := by
  classical
  exact (Pi.basisFun R⟦X⟧ ι).map
    { toFun v := ⟨fun k ↦ ∑ i : ι, PowerSeries.coeff k (v i) • b i⟩
      invFun x i := PowerSeries.mk fun k ↦ b.repr (x.coeff k) i
      left_inv v := funext fun i ↦ PowerSeries.ext fun k ↦ by simp [map_sum, Finsupp.single_apply]
      right_inv x := ModulePowerSeries.ext fun k ↦ by simp [b.sum_repr]
      map_add' _ _ := ModulePowerSeries.ext fun _ ↦ by simp [add_smul, sum_add_distrib]
      map_smul' f v := ModulePowerSeries.ext fun k ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mul,
          ModulePowerSeries.coeff_smul, sum_smul, mul_smul, smul_sum]; exact sum_comm }

@[simp] theorem ModulePowerSeries.basis_apply [Fintype ι] (b : Module.Basis ι R M) (i : ι) :
    ModulePowerSeries.basis b i = ModulePowerSeries.ofModule R M (b i) := by
  classical
  ext k; simp only [ModulePowerSeries.basis, Module.Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp [PowerSeries.coeff_one]

@[simp] theorem polyTensorEquiv_tmul (P : R[X]) (m : M) :
    polyTensorEquiv R M (P ⊗ₜ[R] m) = P • ModulePoly.ofModule R M m := rfl

/-- Transport of an $R$-basis of $M$ to an $R[u]$-basis of $M[u]$. -/
def ModulePoly.basis (b : Module.Basis ι R M) : Module.Basis ι R[X] (ModulePoly R M) :=
  (b.baseChange R[X]).map (polyTensorEquiv R M)

@[simp] theorem ModulePoly.basis_apply (b : Module.Basis ι R M) (i : ι) :
    ModulePoly.basis b i = ModulePoly.ofModule R M (b i) := by
  simp [ModulePoly.basis, Module.Basis.baseChange_apply]

private def omegaPolyLin (P : Polynomial (Module.End R M)) :
    ModulePoly R M →ₗ[R[X]] ModulePoly R M where
  toFun x := .ofCoeff R <| Finsupp.ofSupportFinite
    (fun k ↦ ∑ ij ∈ antidiagonal k, P.coeff ij.1 (x.coeff ij.2)) (by
      classical
      refine ((P.support ×ˢ x.coeff.support).image fun p ↦ p.1 + p.2).finite_toSet.subset
        fun k hk ↦ ?_
      obtain ⟨ij, hij, hne⟩ := exists_ne_zero_of_sum_ne_zero (Function.mem_support.mp hk)
      exact mem_coe.mpr (mem_image.mpr ⟨ij, mem_product.mpr
        ⟨Polynomial.mem_support_iff.mpr fun h0 ↦ hne (by simp [h0]),
         Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [h0])⟩, mem_antidiagonal.mp hij⟩))
  map_add' _ _ := by ext; simp [sum_add_distrib]
  map_smul' Q x := by
    ext k; simp only [Finsupp.ofSupportFinite_coe, RingHom.id_apply, PolynomialModule.smul_apply]
    simp_rw [map_sum, map_smul, smul_sum]
    exact sum_antidiag_comm_assoc (fun a b c ↦ Q.coeff a • P.coeff b (x.coeff c)) k

@[simp] private lemma coeff_omegaPolyLin (P : Polynomial (Module.End R M)) (x : ModulePoly R M)
    (k : ℕ) :
    (omegaPolyLin P x).coeff k = ∑ ij ∈ antidiagonal k, P.coeff ij.1 (x.coeff ij.2) := by
  simp [omegaPolyLin]
end ModuleSeriesAPI

/-- Natural $R[u]$-algebra morphism $\mathrm{End}_R(M)[u] \to \mathrm{End}_{R[u]}(M[u])$. -/
def omegaPolyHom (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Polynomial (Module.End R M) →ₐ[R[X]] Module.End R[X] (ModulePoly R M) where
  toFun := omegaPolyLin
  map_one' := LinearMap.ext fun x ↦ PolynomialModule.ext <| Finsupp.ext fun k ↦ by
    change (omegaPolyLin 1 x).coeff k = x.coeff k
    rw [coeff_omegaPolyLin, sum_eq_single (0, k) (fun ij hij hne ↦ ?_) (by simp)]; · simp
    simp [Polynomial.coeff_one,
      show ij.1 ≠ 0 from fun h1 ↦ hne (Prod.ext h1 (by have := mem_antidiagonal.mp hij; omega))]
  map_mul' P Q := LinearMap.ext fun x ↦ PolynomialModule.ext <| Finsupp.ext fun k ↦ by
    change (omegaPolyLin (P * Q) x).coeff k = (omegaPolyLin P (omegaPolyLin Q x)).coeff k
    simp_rw [coeff_omegaPolyLin, Polynomial.coeff_mul, LinearMap.sum_apply, map_sum]
    exact sum_antidiag_assoc (fun a b c ↦ P.coeff a (Q.coeff b (x.coeff c))) k
  map_zero' := LinearMap.ext fun x ↦ PolynomialModule.ext <| Finsupp.ext fun k ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ PolynomialModule.ext <| Finsupp.ext fun _ ↦ by
    simp [sum_add_distrib]
  commutes' p := LinearMap.ext fun x ↦ PolynomialModule.ext <| Finsupp.ext fun k ↦ by
    change (omegaPolyLin (Polynomial.map (algebraMap R (Module.End R M)) p) x).coeff k =
      (p • x).coeff k
    simp [Module.algebraMap_end_apply, PolynomialModule.smul_apply]

@[simp] theorem coeff_omegaPolyHom_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Polynomial (Module.End R M)) (x : ModulePoly R M) (k : ℕ) :
    (omegaPolyHom R M P x).coeff k = ∑ ij ∈ antidiagonal k, P.coeff ij.1 (x.coeff ij.2) :=
  coeff_omegaPolyLin P x k

/-- Canonical $R[u]$-algebra isomorphism $\mathrm{End}_R(M)[u] \xrightarrow{\sim}
\mathrm{End}_{R[u]}(M[u])$ given by Cauchy convolution for a finitely generated $R$-module $M$. -/
def omegaPoly (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Polynomial (Module.End R M) ≃ₐ[R[X]] Module.End R[X] (ModulePoly R M) :=
  AlgEquiv.ofBijective (omegaPolyHom R M) ⟨fun P Q hPQ ↦ by
    ext i m
    have h := congrArg (fun F : Module.End _ _ ↦ (F (ModulePoly.ofModule R M m)).coeff i) hPQ
    have ev (A : Polynomial (Module.End R M)) :
        (omegaPolyHom R M A (ModulePoly.ofModule R M m)).coeff i = A.coeff i m := by
      rw [coeff_omegaPolyHom_apply, sum_eq_single (i, 0) (fun ij hij hne ↦ ?_) (by simp)]
      · simp [PolynomialModule.lsingle_apply]
      · have : ij.2 ≠ 0 := fun h2 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hij; omega) h2)
        simp [PolynomialModule.lsingle_apply, this.symm]
    rwa [ev, ev] at h, fun F ↦ by
    classical
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    let f : ℕ → Module.End R M := fun i ↦
      { toFun m := (F (ModulePoly.ofModule R M m)).coeff i, map_add' _ _ := by simp,
        map_smul' r a := by
          have hr : ModulePoly.ofModule R M (r • a) =
              Polynomial.C r • ModulePoly.ofModule R M a := by
            rw [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]; exact map_smul _ r a
          rw [hr, F.map_smul, PolynomialModule.smul_apply,
            sum_eq_single (0, i) (fun ij hij hne ↦ ?_) (by simp)]; · simp
          have h0 : ij.1 ≠ 0 :=
            fun h1 ↦ hne (Prod.ext h1 (by have := mem_antidiagonal.mp hij; omega))
          simp [Polynomial.coeff_C, h0] }
    let S : Finset ℕ := s.biUnion fun g ↦ (F (ModulePoly.ofModule R M g)).coeff.support
    have hf0 (i : ℕ) (hi : i ∉ S) : f i = 0 := by
      have hle : (⊤ : Submodule R M) ≤ LinearMap.ker (f i) := hs ▸ Submodule.span_le.mpr
        fun g hg ↦ Finsupp.notMem_support_iff.mp fun hm ↦ hi (mem_biUnion.mpr ⟨g, hg, hm⟩)
      ext m; exact hle Submodule.mem_top
    refine ⟨∑ i ∈ S, Polynomial.monomial i (f i), LinearMap.ext fun x ↦ ?_⟩
    induction x using PolynomialModule.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | single n m =>
      have hsm : PolynomialModule.single R n m =
          (Polynomial.monomial n (1 : R)) • ModulePoly.ofModule R M m := by
        change PolynomialModule.single R n m = _ • PolynomialModule.single R 0 m
        rw [PolynomialModule.monomial_smul_single, add_zero, one_smul]
      rw [hsm, map_smul, map_smul]; congr 1; apply PolynomialModule.ext; ext k
      rw [coeff_omegaPolyHom_apply, sum_eq_single (k, 0) (fun ij hij hne ↦ by
        have : ij.2 ≠ 0 := fun h2 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hij; omega) h2)
        simp [PolynomialModule.lsingle_apply, this.symm]) (by simp)]
      simp only [PolynomialModule.lsingle_apply, ↓reduceIte, finsetSum_coeff,
        Polynomial.coeff_monomial]
      by_cases hk : k ∈ S
      · rw [sum_eq_single k (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd hk h)]; simp [f]
      · rw [sum_eq_zero fun b hb ↦ by simp [show b ≠ k from fun h ↦ hk (h ▸ hb)]]
        exact (congr($((hf0 k hk)) m)).symm⟩

@[simp] theorem coeff_omegaPoly_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (P : Polynomial (Module.End R M)) (x : ModulePoly R M) (k : ℕ) :
    (omegaPoly R M P x).coeff k = ∑ ij ∈ antidiagonal k, P.coeff ij.1 (x.coeff ij.2) := by
  change (omegaPolyHom R M P x).coeff k = _
  exact coeff_omegaPolyHom_apply P x k

/-- Canonical $R\llbracket u \rrbracket$-linear map $R\llbracket u \rrbracket \otimes_R M \to
M\llbracket u \rrbracket$. -/
@[expose] def powerSeriesTensorHom (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    R⟦X⟧ ⊗[R] M →ₗ[R⟦X⟧] ModulePowerSeries R M :=
  LinearMap.liftBaseChange R⟦X⟧ (ModulePowerSeries.ofModule R M)

section CompBaseChangeHelpers
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma coeff_psTensor_tmul (f : R⟦X⟧) (m : M) (k : ℕ) :
    (powerSeriesTensorHom R M (f ⊗ₜ[R] m)).coeff k = PowerSeries.coeff k f • m := by
  simp only [powerSeriesTensorHom, LinearMap.liftBaseChange_tmul, ModulePowerSeries.coeff_smul,
    ModulePowerSeries.coeff_ofModule]
  rw [sum_eq_single (k, 0) (fun ij hij hne ↦ ?_) (by simp)]; · simp
  simp [show ij.2 ≠ 0 from fun h2 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hij; omega) h2)]

private lemma map_psTensor (φ : M →ₗ[R] N) (z : R⟦X⟧ ⊗[R] M) :
    ModulePowerSeries.map φ (powerSeriesTensorHom R M z) =
      powerSeriesTensorHom R N (LinearMap.lTensor R⟦X⟧ φ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => ext; simp [coeff_psTensor_tmul]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private lemma psTensor_fin_bij (n : ℕ) :
    Function.Bijective (powerSeriesTensorHom R (Fin n → R)) := by
  let inv : ModulePowerSeries R (Fin n → R) → R⟦X⟧ ⊗[R] (Fin n → R) :=
    fun x ↦ ∑ i : Fin n, PowerSeries.mk (fun k ↦ x.coeff k i) ⊗ₜ[R] Pi.single i (1 : R)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z ↦ ?_, fun x ↦ ?_⟩
  · have inv_add (a b : ModulePowerSeries R (Fin n → R)) : inv (a + b) = inv a + inv b := by
      simp only [inv, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_; rw [← add_tmul]; rfl
    induction z using TensorProduct.inductionOn with
    | tmul f v =>
      have hmk (i : Fin n) :
          (PowerSeries.mk fun k ↦ (powerSeriesTensorHom R (Fin n → R) (f ⊗ₜ[R] v)).coeff k i) =
            v i • f := by ext k; simp [coeff_psTensor_tmul, mul_comm]
      simp only [inv, hmk, smul_tmul, ← tmul_sum]; congr 1; ext i; simp [Pi.single_apply]
    | add _ _ ha hb => rw [map_add, inv_add, ha, hb]
  · ext k j; simp [inv, map_sum, coeff_psTensor_tmul, Pi.single_apply]

private lemma psTensor_surj [Module.Finite R N] :
    Function.Surjective (powerSeriesTensorHom R N) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R N; obtain ⟨s, hs⟩ := hp.hasRightInverse
  intro y; obtain ⟨w, hw⟩ := (psTensor_fin_bij (R := R) n).2 ⟨fun k ↦ s (y.coeff k)⟩
  exact ⟨LinearMap.lTensor R⟦X⟧ p w, by rw [← map_psTensor, hw]; ext k; exact hs (y.coeff k)⟩

private theorem psTensor_bij [IsNoetherianRing R] [Module.Finite R M] :
    Function.Bijective (powerSeriesTensorHom R M) := by
  refine ⟨?_, psTensor_surj⟩; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective R⟦X⟧ hp z
  rw [LinearMap.mem_ker, ← map_psTensor] at hz
  let K : Submodule R (Fin n → R) := LinearMap.ker p
  obtain ⟨v, hv⟩ := psTensor_surj (R := R) (N := K) ⟨fun k ↦
    ⟨(powerSeriesTensorHom R (Fin n → R) w).coeff k,
     LinearMap.mem_ker.mpr (congrArg (fun t : ModulePowerSeries R M ↦ t.coeff k) hz)⟩⟩
  have hw : LinearMap.lTensor R⟦X⟧ K.subtype v = w :=
    (psTensor_fin_bij (R := R) n).1 (by rw [← map_psTensor, hv]; rfl)
  rw [← hw, ← LinearMap.lTensor_comp_apply,
    show p ∘ₗ K.subtype = 0 from LinearMap.ext Subtype.prop,
    LinearMap.lTensor_zero, LinearMap.zero_apply]
end CompBaseChangeHelpers

/-- Isomorphism $R\llbracket u \rrbracket \otimes_R M \simeq M\llbracket u \rrbracket$ for
finitely generated $M$ over Noetherian $R$. -/
def powerSeriesTensorEquiv (R M : Type*) [CommRing R] [IsNoetherianRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] : R⟦X⟧ ⊗[R] M ≃ₗ[R⟦X⟧] ModulePowerSeries R M :=
  LinearEquiv.ofBijective (powerSeriesTensorHom R M) psTensor_bij

/-- Canonical $R\llbracket u \rrbracket$-linear base-change isomorphism
$R\llbracket u \rrbracket \otimes_{R[u]} M[u] \simeq M\llbracket u \rrbracket$ for a finitely
generated module $M$ over a Noetherian commutative ring $R$. -/
def compBaseChange (R M : Type*) [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : R⟦X⟧ ⊗[R[X]] ModulePoly R M ≃ₗ[R⟦X⟧] ModulePowerSeries R M :=
  ((AlgebraTensorModule.congr (LinearEquiv.refl R⟦X⟧ R⟦X⟧) (polyTensorEquiv R M).symm).trans
    (AlgebraTensorModule.cancelBaseChange R R[X] R⟦X⟧ R⟦X⟧ M)).trans (powerSeriesTensorEquiv R M)

@[simp] theorem compBaseChange_tmul {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (f : R⟦X⟧) (x : ModulePoly R M) :
    compBaseChange R M (f ⊗ₜ[R[X]] x) = f • ModulePoly.toPowerSeries x := by
  obtain ⟨z, rfl⟩ := (polyTensorEquiv R M).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul P m =>
    rw [compBaseChange, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
      AlgebraTensorModule.cancelBaseChange_tmul, powerSeriesTensorEquiv,
      LinearEquiv.ofBijective_apply, powerSeriesTensorHom, LinearMap.liftBaseChange_tmul,
      polyTensorEquiv_tmul, map_smul]
    have hof : ModulePoly.toPowerSeries (ModulePoly.ofModule R M m) =
        ModulePowerSeries.ofModule R M m := by
      ext k; simp [PolynomialModule.lsingle_apply, eq_comm]
    rw [hof]
    change (algebraMap R[X] R⟦X⟧ P * f) • ModulePowerSeries.ofModule R M m =
      f • (algebraMap R[X] R⟦X⟧ P • ModulePowerSeries.ofModule R M m)
    rw [mul_comm, mul_smul]
  | add _ _ ha hb => rw [map_add, tmul_add, map_add, ha, hb, map_add, smul_add]

end
end Papers.arxiv_2508_07373
