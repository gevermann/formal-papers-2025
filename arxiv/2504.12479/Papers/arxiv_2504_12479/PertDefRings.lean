module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim Gritskov, Andrey Losev,
   "Perturbations vs deformations", arXiv:2504.12479 (v1), https://arxiv.org/abs/2504.12479v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Perturbative and Deformational Rings (`arXiv:2504.12479v1`)

This module formalizes the commutative algebras $\mathrm{Pert}_{n,k}(\lambda)$ and
$\mathrm{Def}_{n,k}(\epsilon)$ from Section 2.1 of Maksim Gritskov and Andrey Losev,
*Perturbations vs. Deformations* (`arXiv:2504.12479v1`), their inductive chains and tensor-power
decomposition (Appendix B), homogeneous grading, $\mathrm{S}_k$-action, and invariant-ring
isomorphism (Appendix A).

## Main declarations

- **Perturbative ring $\mathrm{Pert}_{n,k}(\lambda)$**: `pertIdeal`, `PertRing`, `PertRing.mk`,
  `PertRing.lam`, `PertRing.prod_lam_eq_zero`, `PertRing.pow_lam_eq_zero`, `PertRing.lift`,
  `PertRing.mem_pertIdeal_iff`, `PertRing.basis`, `PertRing.coeff`, `PertRing.ext_coeff`,
  `PertRing.aug`, `PertRing.pow_eq_zero_of_aug_eq_zero`, `PertRing.isUnit_iff_aug_ne_zero`,
  `PertRing.instIsLocalRing`, `PertRing.proj`, `PertRing.proj_surjective`,
  `PertRing.ofMvPowerSeries`, `PertRing.ofMvPowerSeries_surjective`,
  `PertRing.mem_ker_ofMvPowerSeries_iff`.
- **Deformational ring $\mathrm{Def}_{n,k}(\epsilon)$**: `defIdeal`, `DefRing`, `DefRing.mk`,
  `DefRing.eps`, `DefRing.eps_mul_eps`, `DefRing.lift`, `DefRing.mem_defIdeal_iff`,
  `DefRing.basis`, `DefRing.coeff`, `DefRing.ext_coeff`, `DefRing.aug`,
  `DefRing.pow_eq_zero_of_aug_eq_zero`, `DefRing.isUnit_iff_aug_ne_zero`,
  `DefRing.instIsLocalRing`, `DefRing.incl`, `DefRing.retract`, `DefRing.incl_injective`,
  `DefRing.inclLE`, `DefRing.inclLE_injective`, `DefRing.tensorSuccEquiv`,
  `DefRing.tensorPowEquiv`, `DefRing.supportCount`, `DefRing.gradeSubmodule`,
  `DefRing.instGradeDecomposition`.
- **Symmetric group action & invariants**: `DefRing.permAlgEquiv`, `DefRing.perm_eps`,
  `DefRing.perm_basis`, `DefRing.coeff_perm`, `DefRing.symmEmbed`, `DefRing.symmEmbed_lam`,
  `DefRing.symmEmbed_injective`, `DefRing.perm_symmEmbed`,
  `DefRing.range_symmEmbed_eq_invariants`, `DefRing.symmEmbedAlgHomRange_eq`,
  `DefRing.pertEquivInvariants`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 2.1 (lines 90–147,
  Definitions 1 & 3, Remark line 104, $\mathcal{I}_S$), Appendix A (lines 267–339, first and
  second statements at lines 267–276 and 294–299, eq. (303)), and Appendix B (lines 343–351,
  eqs. (345) & (349)).

## Formalization Notes

- Appendix A, eq. (303) (`main.tex` line 303) writes the grading direct sum over $1 \le m \le k$,
  omitting the $m = 0$ scalar summand $K \cdot 1$ (see `DefRing.one_notMem_iSup_Icc_gradeSubmodule`
  in `DeformationRecurrence`); `DefRing.gradeSubmodule` is indexed over $m \in \mathbb{N}$ so that
  $m = 0$ is included in `DefRing.instGradeDecomposition`.
-/

public section
noncomputable section
open scoped TensorProduct DirectSum
namespace Papers.arxiv_2504_12479

private theorem sum_finset_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (g : ι → α →₀ ℕ) (f : α → ℕ → M) (hf0 : ∀ a, f a 0 = 0)
    (hfadd : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) :
    (∑ i ∈ s, g i).sum f = ∑ i ∈ s, (g i).sum f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' hf0 hfadd, ih]
private theorem monomial_sum_one {σ R ι : Type*} [CommSemiring R] (s : Finset ι) (g : ι → σ →₀ ℕ) :
    (MvPolynomial.monomial (∑ i ∈ s, g i) (1 : R)) = ∏ i ∈ s, MvPolynomial.monomial (g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.monomial_mul_monomial,
      one_mul]
private theorem prod_X_eq_monomial_sum {σ R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  have hX : ∀ α : σ, (MvPolynomial.X α : MvPolynomial σ R) =
      MvPolynomial.monomial (Finsupp.single α 1) 1 := fun _ ↦ rfl
  simp_rw [hX, ← monomial_sum_one]
private theorem exists_tuple_sum_of_mem_support_pow {σ K : Type*} [CommRing K]
    (P : MvPolynomial σ K) : ∀ (m : ℕ) (d : σ →₀ ℕ), d ∈ (P ^ m).support →
      ∃ g : Fin m → σ →₀ ℕ, (∀ j, g j ∈ P.support) ∧ d = ∑ j : Fin m, g j
  | 0, d, hd => by
    classical
    rw [pow_zero] at hd; have h1 : (1 : MvPolynomial σ K) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hd; obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
  | m + 1, d, hd => by
    classical
    rw [pow_succ] at hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (P ^ m) P hd)
    obtain ⟨g, hg_mem, rfl⟩ := exists_tuple_sum_of_mem_support_pow P m d₁ hd₁
    refine ⟨Fin.snoc g d₂, fun j ↦ ?_, by rw [Fin.sum_univ_castSucc]; simp⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> [simpa using hd₂; simpa using hg_mem i]
private theorem isUnit_iff_aug_ne_zero_aux {R K : Type*} [CommRing R] [Field K] [Algebra K R]
    (k : ℕ) (aug : R →ₐ[K] K) (hpow : ∀ x : R, aug x = 0 → x ^ (k + 1) = 0) (x : R) :
    IsUnit x ↔ aug x ≠ 0 := by
  refine ⟨fun hx h0 ↦ not_isUnit_zero (h0 ▸ hx.map aug.toRingHom), fun h0 ↦ ?_⟩
  let c : K := (aug x)⁻¹; let y : R := 1 - c • x
  have hgeom : x * (c • ∑ j ∈ Finset.range (k + 1), y ^ j) = 1 := by
    have h := geom_sum_mul_neg y (k + 1)
    rw [hpow y (by simp [y, c, h0]), sub_zero, mul_comm, show (1 : R) - y = c • x by simp [y],
      smul_mul_assoc, ← mul_smul_comm] at h; exact h
  exact IsUnit.of_mul_eq_one _ hgeom
private theorem isLocalRing_of_aug {R K : Type*} [CommRing R] [Field K] [Algebra K R]
    (aug : R →ₐ[K] K) (hunit : ∀ x : R, IsUnit x ↔ aug x ≠ 0) : IsLocalRing R := by
  have hnt : Nontrivial R := aug.toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases ha : aug a = 0 <;> [exact Or.inr ((hunit (1 - a)).mpr (by simp [ha]));
    exact Or.inl ((hunit a).mpr ha)]

/-! ### Section 1: Perturbative Ring `PertRing` -/

/-- The ideal in $K[\lambda^0, \dots, \lambda^{n-1}]$ generated by all $(k+1)$-fold products
$\lambda^{\alpha_0} \cdots \lambda^{\alpha_k}$. -/
@[expose] def pertIdeal (n k : ℕ) (K : Type*) [CommRing K] : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span { p | ∃ f : Fin (k + 1) → Fin n, p = ∏ i : Fin (k + 1), MvPolynomial.X (f i) }
/-- The $k$-th order perturbative ring $\mathrm{Pert}_{n,k}(\lambda) =
K[\lambda^0, \dots, \lambda^{n-1}] / (\{\lambda^{\alpha_0} \cdots \lambda^{\alpha_k}\})$. -/
@[expose] def PertRing (n k : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (Fin n) K ⧸ pertIdeal n k K
namespace PertRing
/-- Commutative ring structure on $\mathrm{Pert}_{n,k}(\lambda)$. -/
instance instCommRing (n k : ℕ) (K : Type*) [CommRing K] : CommRing (PertRing n k K) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin n) K ⧸ pertIdeal n k K))
/-- $K$-algebra structure on $\mathrm{Pert}_{n,k}(\lambda)$. -/
instance instAlgebra (n k : ℕ) (K : Type*) [CommRing K] : Algebra K (PertRing n k K) :=
  inferInstanceAs (Algebra K (MvPolynomial (Fin n) K ⧸ pertIdeal n k K))
/-- Default element $0$ of $\mathrm{Pert}_{n,k}(\lambda)$. -/
instance instInhabited (n k : ℕ) (K : Type*) [CommRing K] : Inhabited (PertRing n k K) := ⟨0⟩
/-- Canonical quotient homomorphism $K[\lambda^0, \dots, \lambda^{n-1}] \to_K
\mathrm{Pert}_{n,k}(\lambda)$. -/
@[expose] def mk {n k : ℕ} {K : Type*} [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] PertRing n k K := Ideal.Quotient.mkₐ K (pertIdeal n k K)
/-- The $\alpha$-th perturbative generator $\lambda^\alpha$ in $\mathrm{Pert}_{n,k}(\lambda)$. -/
@[expose] def lam {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n) : PertRing n k K :=
  mk (MvPolynomial.X α)
@[simp] theorem mk_X {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n) :
    mk (MvPolynomial.X α) = (lam α : PertRing n k K) := rfl
private theorem mk_eq_zero_iff {n k : ℕ} {K : Type*} [CommRing K] (P : MvPolynomial (Fin n) K) :
    (mk P : PertRing n k K) = 0 ↔ P ∈ pertIdeal n k K := Ideal.Quotient.eq_zero_iff_mem
private theorem mk_surjective {n k : ℕ} {K : Type*} [CommRing K] :
    Function.Surjective (mk : MvPolynomial (Fin n) K →ₐ[K] PertRing n k K) :=
  Ideal.Quotient.mkₐ_surjective K (pertIdeal n k K)

/-- Every $(k+1)$-fold product of generators $\lambda^{\alpha_0} \cdots \lambda^{\alpha_k}$
vanishes in $\mathrm{Pert}_{n,k}(\lambda)$. -/
theorem prod_lam_eq_zero {n k : ℕ} {K : Type*} [CommRing K] (f : Fin (k + 1) → Fin n) :
    (∏ i : Fin (k + 1), (lam (f i) : PertRing n k K)) = 0 := by
  simp_rw [lam]; rw [← map_prod mk (fun i ↦ MvPolynomial.X (f i)), mk_eq_zero_iff]
  exact Ideal.subset_span ⟨f, rfl⟩

/-- Every $(k+1)$-st power $(\lambda^\alpha)^{k+1}$ vanishes in $\mathrm{Pert}_{n,k}(\lambda)$. -/
theorem pow_lam_eq_zero {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n) :
    (lam α : PertRing n k K) ^ (k + 1) = 0 := by
  simpa using prod_lam_eq_zero (n := n) (k := k) (K := K) (fun _ ↦ α)
private theorem exists_tuple_add_of_le_sum {n : ℕ} :
    ∀ (m : ℕ) (d : Fin n →₀ ℕ), m ≤ d.sum (fun _ e ↦ e) →
      ∃ (f : Fin m → Fin n) (d' : Fin n →₀ ℕ), d = d' + ∑ i : Fin m, Finsupp.single (f i) 1
  | 0, d, _ => ⟨Fin.elim0, d, by simp⟩
  | m + 1, d, hm => by
    classical
    obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp (fun h : d = 0 ↦ by subst h; simp at hm)
    let d₁ : Fin n →₀ ℕ := d - Finsupp.single α 1
    have hd_eq : d = d₁ + Finsupp.single α 1 := by
      ext β; simp only [d₁, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hβα
      · subst hβα; have := Nat.pos_of_ne_zero hα; omega
      · omega
    have hsum_d₁ : m ≤ d₁.sum (fun _ e ↦ e) := by
      have hsum := congrArg (fun x : Fin n →₀ ℕ ↦ x.sum (fun _ e ↦ e)) hd_eq
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index (by simp)] at hsum; omega
    obtain ⟨f₁, d', hd₁_eq⟩ := exists_tuple_add_of_le_sum m d₁ hsum_d₁
    exact ⟨Fin.snoc f₁ α, d', by rw [hd_eq, hd₁_eq, Fin.sum_univ_castSucc]; simp [add_assoc]⟩
private def pertDegreeIdeal (n k : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (Fin n) K) where
  carrier := { P | ∀ d ∈ P.support, k + 1 ≤ d.sum (fun _ e ↦ e) }
  zero_mem' d hd := by simp at hd
  add_mem' {P Q} hP hQ d hd :=
    (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hP d) (hQ d)
  smul_mem' Q P hP d hd := by
    obtain ⟨_, _, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul Q P hd)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Nat.le_add_left_of_le (hP d₂ hd₂)
private theorem monomial_add_sum_single_eq {n k : ℕ} (K : Type*) [CommRing K]
    (d' : Fin n →₀ ℕ) (f : Fin (k + 1) → Fin n) :
    MvPolynomial.monomial (d' + ∑ i : Fin (k + 1), Finsupp.single (f i) 1) (1 : K) =
      MvPolynomial.monomial d' 1 * ∏ i : Fin (k + 1), MvPolynomial.X (f i) := by
  rw [prod_X_eq_monomial_sum, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Membership in `pertIdeal n k K`: a polynomial lies in `pertIdeal n k K` if and only if every
monomial in its support has total degree at least `k + 1`. -/
theorem mem_pertIdeal_iff {n k : ℕ} {K : Type*} [CommRing K] (P : MvPolynomial (Fin n) K) :
    P ∈ pertIdeal n k K ↔ ∀ d ∈ P.support, k + 1 ≤ d.sum (fun _ e ↦ e) := by
  constructor
  · refine fun hP ↦ (Ideal.span_le (I := pertDegreeIdeal n k K)).mpr ?_ hP
    rintro p ⟨f, rfl⟩ d hd; rw [prod_X_eq_monomial_sum] at hd
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    rw [sum_finset_sum_apply _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
  · intro hP; rw [P.as_sum]; refine Submodule.sum_mem (pertIdeal n k K) fun d hd ↦ ?_
    obtain ⟨f, d', rfl⟩ := exists_tuple_add_of_le_sum (k + 1) d (hP d hd)
    rw [← mul_one (P.coeff _), ← MvPolynomial.C_mul_monomial, monomial_add_sum_single_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, rfl⟩))

/-- Universal property of $\mathrm{Pert}_{n,k}(\lambda)$: any $n$-tuple of elements in a
$K$-algebra $A$ whose $(k+1)$-fold products all vanish induces a unique $K$-algebra homomorphism
$\mathrm{Pert}_{n,k}(\lambda) \to_K A$. -/
@[expose] def lift {n k : ℕ} {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A]
    (f : Fin n → A) (hf : ∀ g : Fin (k + 1) → Fin n, ∏ i : Fin (k + 1), f (g i) = 0) :
    PertRing n k K →ₐ[K] A where
  toRingHom := Ideal.Quotient.lift (pertIdeal n k K) (MvPolynomial.aeval f).toRingHom fun P hP ↦ by
    change MvPolynomial.aeval f P = 0; rw [P.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    obtain ⟨g, d', rfl⟩ := exists_tuple_add_of_le_sum (k + 1) d ((mem_pertIdeal_iff P).mp hP d hd)
    rw [← mul_one (P.coeff _), ← MvPolynomial.C_mul_monomial, monomial_add_sum_single_eq,
      map_mul, map_mul, map_prod]; simp [hf g]
  commutes' r := by
    change (Ideal.Quotient.lift (pertIdeal n k K) (MvPolynomial.aeval (R := K) f).toRingHom _)
      (Ideal.Quotient.mk (pertIdeal n k K) (algebraMap K (MvPolynomial (Fin n) K) r)) =
      algebraMap K A r
    rw [Ideal.Quotient.lift_mk]; exact (MvPolynomial.aeval (R := K) f).commutes r
@[simp] theorem lift_lam {n k : ℕ} {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A]
    (f : Fin n → A) (hf : ∀ g : Fin (k + 1) → Fin n, ∏ i : Fin (k + 1), f (g i) = 0)
    (α : Fin n) : lift f hf (lam α : PertRing n k K) = f α := MvPolynomial.aeval_X (R := K) f α
@[ext] theorem algHom_ext {n k : ℕ} {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A]
    {φ ψ : PertRing n k K →ₐ[K] A} (h : ∀ α : Fin n, φ (lam α) = ψ (lam α)) : φ = ψ :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext h)

private def pertToFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    PertRing n k K →ₗ[K] ({ d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } →₀ K) :=
  let polyMap (P : MvPolynomial (Fin n) K) :
      { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } →₀ K :=
    Finsupp.onFinset (P.support.subtype fun d ↦ d.sum (fun _ e ↦ e) ≤ k) (fun d ↦ P.coeff d.1)
      (fun d hd ↦ Finset.mem_subtype.mpr (MvPolynomial.mem_support_iff.mpr hd))
  { toFun := fun x ↦ Quotient.liftOn' x polyMap fun P Q hPQ ↦ by
      rw [Submodule.quotientRel_def] at hPQ; ext ⟨d, hd⟩
      simp only [polyMap, Finsupp.onFinset_apply]; rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
      by_contra hne; exact absurd hd (not_le.mpr
        ((mem_pertIdeal_iff (P - Q)).mp hPQ d (MvPolynomial.mem_support_iff.mpr hne)))
    map_add' := fun x y ↦ by
      obtain ⟨P, rfl⟩ := mk_surjective x; obtain ⟨Q, rfl⟩ := mk_surjective y
      rw [← map_add mk]; ext ⟨d, _⟩; change (P + Q).coeff d = P.coeff d + Q.coeff d; simp
    map_smul' := fun c x ↦ by
      obtain ⟨P, rfl⟩ := mk_surjective x; rw [← map_smul mk]; ext ⟨d, _⟩
      change (c • P).coeff d = c * P.coeff d; simp }
private theorem pertToFinsupp_mk (n k : ℕ) (K : Type*) [CommRing K] (P : MvPolynomial (Fin n) K)
    (d : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }) :
    pertToFinsupp n k K (mk P) d = P.coeff d.1 := rfl
private def pertOfFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    ({ d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } →₀ K) →ₗ[K] PertRing n k K :=
  Finsupp.linearCombination K fun d ↦ mk (MvPolynomial.monomial d.1 1)
private theorem pertToFinsupp_comp_ofFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    (pertToFinsupp n k K).comp (pertOfFinsupp n k K) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_; induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv
  | single d c =>
    ext d'; change pertToFinsupp n k K (pertOfFinsupp n k K (Finsupp.single d c)) d' =
      Finsupp.single d c d'
    rw [pertOfFinsupp, Finsupp.linearCombination_single, map_smul, Finsupp.smul_apply,
      pertToFinsupp_mk, MvPolynomial.coeff_monomial, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all [Subtype.ext_iff]
private theorem pertOfFinsupp_comp_toFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    (pertOfFinsupp n k K).comp (pertToFinsupp n k K) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨P, rfl⟩ := mk_surjective x
  rw [LinearMap.comp_apply, LinearMap.id_apply, P.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsmul : MvPolynomial.monomial d (P.coeff d) =
      P.coeff d • MvPolynomial.monomial d (1 : K) := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsmul, map_smul, map_smul, map_smul]; congr 1
  by_cases hd : d.sum (fun _ e ↦ e) ≤ k
  · have hs : pertToFinsupp n k K (mk (MvPolynomial.monomial d 1)) = Finsupp.single ⟨d, hd⟩ 1 := by
      ext ⟨d', _⟩; rw [pertToFinsupp_mk, MvPolynomial.coeff_monomial, Finsupp.single_apply]
      simp only [Subtype.ext_iff]
    rw [hs, pertOfFinsupp, Finsupp.linearCombination_single, one_smul]
  · have h0 : pertToFinsupp n k K (mk (MvPolynomial.monomial d 1)) = 0 := by
      ext ⟨d', hd'⟩; rw [pertToFinsupp_mk, MvPolynomial.coeff_monomial, Finsupp.zero_apply,
        ite_eq_right_iff]; rintro rfl; exact absurd hd' hd
    have hr : (mk (MvPolynomial.monomial d 1) : PertRing n k K) = 0 := by
      rw [mk_eq_zero_iff, mem_pertIdeal_iff]; intro d' hd'
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
      exact Nat.lt_of_not_ge hd
    rw [h0, map_zero, hr]

/-- The canonical free $K$-basis of $\mathrm{Pert}_{n,k}(\lambda)$ indexed by multi-indices
$d : \mathrm{Fin}\, n \to_0 \mathbb{N}$ of total degree $\sum_\alpha d(\alpha) \le k$. -/
def basis (n k : ℕ) (K : Type*) [CommRing K] :
    Module.Basis { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } K (PertRing n k K) :=
  Module.Basis.ofRepr (LinearEquiv.ofLinearMap (pertToFinsupp n k K) (pertOfFinsupp n k K)
    (pertToFinsupp_comp_ofFinsupp n k K) (pertOfFinsupp_comp_toFinsupp n k K))
theorem basis_apply (n k : ℕ) (K : Type*) [CommRing K]
    (d : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }) :
    basis n k K d = mk (MvPolynomial.monomial d.1 1) := by
  rw [basis, Module.Basis.coe_ofRepr]; change pertOfFinsupp n k K (Finsupp.single d 1) = _
  rw [pertOfFinsupp, Finsupp.linearCombination_single, one_smul]
theorem basis_eq_prod_lam (n k : ℕ) (K : Type*) [CommRing K]
    (d : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }) :
    basis n k K d = ∏ α : Fin n, (lam α : PertRing n k K) ^ d.1 α := by
  rw [basis_apply, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _)] <;> simp [mk_X]

/-- Extract the coefficient of the monomial $\lambda^d$ in an element of
$\mathrm{Pert}_{n,k}(\lambda)$ (returning `0` when the total degree of `d` exceeds `k`). -/
def coeff {n k : ℕ} {K : Type*} [CommRing K] (d : Fin n →₀ ℕ) (x : PertRing n k K) : K :=
  if h : d.sum (fun _ e ↦ e) ≤ k then (basis n k K).repr x ⟨d, h⟩ else 0
@[simp] theorem coeff_mk {n k : ℕ} {K : Type*} [CommRing K] (d : Fin n →₀ ℕ)
    (P : MvPolynomial (Fin n) K) :
    coeff d (mk P : PertRing n k K) = if d.sum (fun _ e ↦ e) ≤ k then P.coeff d else 0 := by
  rw [coeff]; split_ifs with hd <;> [exact pertToFinsupp_mk n k K P ⟨d, hd⟩; rfl]
@[simp] theorem coeff_basis_self {n k : ℕ} {K : Type*} [CommRing K]
    (d : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }) : coeff d.1 (basis n k K d) = 1 := by
  rw [coeff, dite_eq_left d.2, Module.Basis.repr_self, Finsupp.single_eq_same]
@[simp] theorem coeff_basis_ne {n k : ℕ} {K : Type*} [CommRing K] {d : Fin n →₀ ℕ}
    {b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }} (h : d ≠ b.1) :
    coeff d (basis n k K b) = 0 := by
  rw [coeff]; split_ifs with hd
  · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (fun h' ↦ h (congrArg Subtype.val h'))]
  · rfl
@[simp] theorem coeff_one {n k : ℕ} {K : Type*} [CommRing K] (d : Fin n →₀ ℕ) :
    coeff d (1 : PertRing n k K) = if d = 0 then 1 else 0 := by
  rw [← map_one (mk : MvPolynomial (Fin n) K →ₐ[K] PertRing n k K), coeff_mk,
    MvPolynomial.coeff_one]
  by_cases hd : d = 0
  · subst hd; simp
  · simp [hd, eq_comm]
@[simp] theorem coeff_lam {n k : ℕ} {K : Type*} [CommRing K] (d : Fin n →₀ ℕ) (α : Fin n) :
    coeff d (lam α : PertRing n k K) = if d = Finsupp.single α 1 ∧ 1 ≤ k then 1 else 0 := by
  classical
  rw [lam, coeff_mk, MvPolynomial.coeff_X]
  by_cases hd : d = Finsupp.single α 1
  · subst hd; simp
  · simp [hd, eq_comm]
@[simp] theorem coeff_add {n k : ℕ} {K : Type*} [CommRing K] (d : Fin n →₀ ℕ)
    (x y : PertRing n k K) : coeff d (x + y) = coeff d x + coeff d y := by
  rw [coeff, coeff, coeff]; split_ifs <;> simp
@[simp] theorem coeff_smul {n k : ℕ} {K : Type*} [CommRing K] (d : Fin n →₀ ℕ) (c : K)
    (x : PertRing n k K) : coeff d (c • x) = c * coeff d x := by
  rw [coeff, coeff]; split_ifs <;> simp
theorem ext_coeff {n k : ℕ} {K : Type*} [CommRing K] {x y : PertRing n k K}
    (h : ∀ d : Fin n →₀ ℕ, coeff d x = coeff d y) : x = y := by
  apply (basis n k K).repr.injective; ext ⟨d, hd⟩; simpa [coeff, dite_eq_left hd] using h d

/-- The canonical augmentation homomorphism $\mathrm{Pert}_{n,k}(\lambda) \to_K K$ sending
every $\lambda^\alpha$ to `0`. -/
@[expose] def aug {n k : ℕ} {K : Type*} [CommRing K] : PertRing n k K →ₐ[K] K :=
  lift (fun _ ↦ 0) (fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ 0) rfl)
@[simp] theorem aug_lam {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n) :
    aug (lam α : PertRing n k K) = 0 := lift_lam _ _ α

/-- Every element in the kernel of `PertRing.aug` satisfies $x^{k+1} = 0$. -/
theorem pow_eq_zero_of_aug_eq_zero {n k : ℕ} {K : Type*} [CommRing K] {x : PertRing n k K}
    (hx : aug x = 0) : x ^ (k + 1) = 0 := by
  obtain ⟨P, rfl⟩ := mk_surjective x
  have hcomp : (aug (n := n) (k := k) (K := K)).comp mk = MvPolynomial.aeval 0 :=
    MvPolynomial.algHom_ext fun α ↦ by simp
  have h0 : (0 : Fin n →₀ ℕ) ∉ P.support := by
    have h2 : MvPolynomial.aeval (0 : Fin n → K) P = 0 := (AlgHom.congr_fun hcomp P).symm.trans hx
    change MvPolynomial.eval 0 P = 0 at h2; rw [MvPolynomial.eval_zero] at h2
    exact MvPolynomial.mem_support_iff.not.mpr (not_not.mpr h2)
  rw [← map_pow mk P (k + 1), mk_eq_zero_iff, mem_pertIdeal_iff]
  intro d hd; obtain ⟨g, hg_mem, rfl⟩ := exists_tuple_sum_of_mem_support_pow P (k + 1) d hd
  rw [sum_finset_sum_apply _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  have hge1 : ∀ j : Fin (k + 1), 1 ≤ (g j).sum (fun _ e ↦ e) := fun j ↦ by
    obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp (fun h : g j = 0 ↦ h0 (h ▸ hg_mem j))
    exact (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hα)).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hα))
  simpa using Finset.card_nsmul_le_sum Finset.univ (fun j ↦ (g j).sum (fun _ e ↦ e)) 1
    (fun j _ ↦ hge1 j)

/-- Over a field `K`, an element of $\mathrm{Pert}_{n,k}(\lambda)$ is a unit if and only if
its augmentation is nonzero. -/
theorem isUnit_iff_aug_ne_zero {n k : ℕ} {K : Type*} [Field K] (x : PertRing n k K) :
    IsUnit x ↔ aug x ≠ 0 :=
  isUnit_iff_aug_ne_zero_aux k aug (fun _ h ↦ pow_eq_zero_of_aug_eq_zero h) x
/-- Over a field $K$, $\mathrm{Pert}_{n,k}(\lambda)$ is a local ring. -/
instance instIsLocalRing (n k : ℕ) (K : Type*) [Field K] : IsLocalRing (PertRing n k K) :=
  isLocalRing_of_aug aug isUnit_iff_aug_ne_zero
/-- Canonical truncation homomorphism $\mathrm{Pert}_{n,k}(\lambda) \twoheadrightarrow_K
\mathrm{Pert}_{n,m}(\lambda)$ for $m \le k$. -/
@[expose] def proj {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k) :
    PertRing n k K →ₐ[K] PertRing n m K :=
  lift (fun α ↦ lam α) fun g ↦ by
    simp_rw [lam]; rw [← map_prod mk (fun i ↦ MvPolynomial.X (g i)), mk_eq_zero_iff,
      mem_pertIdeal_iff]
    intro d hd; rw [prod_X_eq_monomial_sum] at hd
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    rw [sum_finset_sum_apply _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp; omega
@[simp] theorem proj_lam {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k) (α : Fin n) :
    proj h (lam α : PertRing n k K) = lam α := lift_lam _ _ α
/-- Surjectivity of `PertRing.proj h` for $m \le k$. -/
theorem proj_surjective {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k) :
    Function.Surjective (proj h : PertRing n k K →ₐ[K] PertRing n m K) := by
  have hcomp : (proj (n := n) (K := K) h).comp mk = mk := MvPolynomial.algHom_ext fun α ↦ by simp
  intro y; obtain ⟨P, rfl⟩ := mk_surjective y; exact ⟨mk P, by rw [← AlgHom.comp_apply, hcomp]⟩
theorem aug_comp_proj {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k) :
    (aug (n := n) (k := m) (K := K)).comp (proj h) = aug := by ext α; simp
private theorem mk_truncTotal_eq {n k : ℕ} {K : Type*} [CommRing K] (P Q : MvPolynomial (Fin n) K)
    (h : ∀ d : Fin n →₀ ℕ, d.degree < k + 1 → P.coeff d = Q.coeff d) :
    (mk P : PertRing n k K) = mk Q := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, mem_pertIdeal_iff]; intro d hd; by_contra hlt
  exact MvPolynomial.mem_support_iff.mp hd
    (by rw [MvPolynomial.coeff_sub, h d (Nat.lt_of_not_ge hlt), sub_self])
/-- Total-degree truncation homomorphism from $K\llbracket \lambda^0, \dots, \lambda^{n-1}
\rrbracket$ to $\mathrm{Pert}_{n,k}(\lambda)$. -/
@[expose] def ofMvPowerSeries {n k : ℕ} {K : Type*} [CommRing K] :
    MvPowerSeries (Fin n) K →ₐ[K] PertRing n k K where
  toFun f := mk (MvPowerSeries.truncTotal (k + 1) f)
  map_one' := by rw [MvPowerSeries.truncTotal_one (Nat.succ_ne_zero k), map_one]
  map_mul' f g := by
    rw [← map_mul]; refine mk_truncTotal_eq _ _ fun d hd ↦ ?_
    rw [MvPowerSeries.coeff_truncTotal _ hd,
      MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul f g hd]
  map_zero' := by simp
  map_add' f g := by simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, MvPowerSeries.truncTotal_one (Nat.succ_ne_zero k),
      map_smul, map_one, Algebra.algebraMap_eq_smul_one]
/-- Surjectivity of `PertRing.ofMvPowerSeries`. -/
theorem ofMvPowerSeries_surjective {n k : ℕ} {K : Type*} [CommRing K] :
    Function.Surjective (ofMvPowerSeries : MvPowerSeries (Fin n) K →ₐ[K] PertRing n k K) := by
  intro x; obtain ⟨P, rfl⟩ := mk_surjective x
  refine ⟨P.toMvPowerSeries, mk_truncTotal_eq _ _ fun d hd ↦ ?_⟩
  rw [MvPowerSeries.coeff_truncTotal _ hd, MvPolynomial.coeff_coe]
/-- Kernel characterization of `PertRing.ofMvPowerSeries`. -/
theorem mem_ker_ofMvPowerSeries_iff {n k : ℕ} {K : Type*} [CommRing K]
    (f : MvPowerSeries (Fin n) K) :
    f ∈ RingHom.ker (ofMvPowerSeries : MvPowerSeries (Fin n) K →ₐ[K] PertRing n k K).toRingHom ↔
      ∀ d : Fin n →₀ ℕ, d.sum (fun _ e ↦ e) ≤ k → MvPowerSeries.coeff d f = 0 := by
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change mk (MvPowerSeries.truncTotal (k + 1) f) = 0 ↔ _
  rw [mk_eq_zero_iff, mem_pertIdeal_iff]; constructor
  · intro h d hd; have hlt : d.degree < k + 1 := Nat.lt_succ_of_le hd; by_contra hne
    exact absurd (h d (MvPolynomial.mem_support_iff.mpr
      (by rw [MvPowerSeries.coeff_truncTotal f hlt]; exact hne))) (not_le.mpr hlt)
  · intro h d hd; by_contra hlt
    have hle : d.sum (fun _ e ↦ e) ≤ k := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    exact MvPolynomial.mem_support_iff.mp hd
      (by rw [MvPowerSeries.coeff_truncTotal f (Nat.lt_succ_of_le hle)]; exact h d hle)
end PertRing
/-! ### Section 2: Deformational Ring `DefRing` -/
/-- The ideal in $K[\epsilon_i^\alpha]$ generated by all quadratic products
$\epsilon_i^\alpha \epsilon_i^\beta$ sharing the same deformation index $i \in \mathrm{Fin}\, k$. -/
@[expose] def defIdeal (n k : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (Fin k × Fin n) K) := Ideal.span
  { p | ∃ (i : Fin k) (α β : Fin n), p = MvPolynomial.X (i, α) * MvPolynomial.X (i, β) }
/-- The $k$-th order deformational ring $\mathrm{Def}_{n,k}(\epsilon) =
K[\epsilon_i^\alpha] / (\{\epsilon_i^\alpha \epsilon_i^\beta\})$. -/
@[expose] def DefRing (n k : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (Fin k × Fin n) K ⧸ defIdeal n k K
namespace DefRing
/-- Commutative ring structure on $\mathrm{Def}_{n,k}(\epsilon)$. -/
instance instCommRing (n k : ℕ) (K : Type*) [CommRing K] : CommRing (DefRing n k K) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin k × Fin n) K ⧸ defIdeal n k K))
/-- $K$-algebra structure on $\mathrm{Def}_{n,k}(\epsilon)$. -/
instance instAlgebra (n k : ℕ) (K : Type*) [CommRing K] : Algebra K (DefRing n k K) :=
  inferInstanceAs (Algebra K (MvPolynomial (Fin k × Fin n) K ⧸ defIdeal n k K))
/-- Default element $0$ of $\mathrm{Def}_{n,k}(\epsilon)$. -/
instance instInhabited (n k : ℕ) (K : Type*) [CommRing K] : Inhabited (DefRing n k K) := ⟨0⟩
/-- Canonical quotient homomorphism $K[\epsilon_i^\alpha] \to_K \mathrm{Def}_{n,k}(\epsilon)$. -/
@[expose] def mk {n k : ℕ} {K : Type*} [CommRing K] :
    MvPolynomial (Fin k × Fin n) K →ₐ[K] DefRing n k K := Ideal.Quotient.mkₐ K (defIdeal n k K)
/-- The deformational generator $\epsilon_i^\alpha$ in $\mathrm{Def}_{n,k}(\epsilon)$. -/
@[expose] def eps {n k : ℕ} {K : Type*} [CommRing K] (i : Fin k) (α : Fin n) : DefRing n k K :=
  mk (MvPolynomial.X (i, α))
@[simp] theorem mk_X {n k : ℕ} {K : Type*} [CommRing K] (i : Fin k) (α : Fin n) :
    mk (MvPolynomial.X (i, α)) = (eps i α : DefRing n k K) := rfl
private theorem mk_eq_zero_iff {n k : ℕ} {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin k × Fin n) K) :
    (mk P : DefRing n k K) = 0 ↔ P ∈ defIdeal n k K := Ideal.Quotient.eq_zero_iff_mem
private theorem mk_surjective {n k : ℕ} {K : Type*} [CommRing K] :
    Function.Surjective (mk : MvPolynomial (Fin k × Fin n) K →ₐ[K] DefRing n k K) :=
  Ideal.Quotient.mkₐ_surjective K (defIdeal n k K)
@[simp] theorem eps_mul_eps {n k : ℕ} {K : Type*} [CommRing K] (i : Fin k) (α β : Fin n) :
    (eps i α : DefRing n k K) * eps i β = 0 := by
  rw [eps, eps, ← map_mul mk, mk_eq_zero_iff]; exact Ideal.subset_span ⟨i, α, β, rfl⟩
private def defDegreeIdeal (n k : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (Fin k × Fin n) K) where
  carrier := { P | ∀ d ∈ P.support, ∃ i : Fin k, 2 ≤ ∑ α : Fin n, d (i, α) }
  zero_mem' d hd := by simp at hd
  add_mem' {P Q} hP hQ d hd :=
    (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hP d) (hQ d)
  smul_mem' Q P hP d hd := by
    obtain ⟨_, _, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul Q P hd)
    obtain ⟨i, hi⟩ := hP d₂ hd₂
    exact ⟨i, by simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]; omega⟩
private theorem exists_pair_le_of_two_le_sum {n : ℕ} (c : Fin n → ℕ) (hc : 2 ≤ ∑ α : Fin n, c α) :
    ∃ α β : Fin n, ∀ γ : Fin n, (if γ = α then 1 else 0) + (if γ = β then 1 else 0) ≤ c γ := by
  classical
  by_cases hex : ∃ α : Fin n, 2 ≤ c α
  · obtain ⟨α, hα⟩ := hex; refine ⟨α, α, fun γ ↦ ?_⟩
    by_cases h : γ = α
    · subst h; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right h]; omega
  · push Not at hex; have hle1 : ∀ α : Fin n, c α ≤ 1 := fun α ↦ Nat.lt_succ_iff.mp (hex α)
    let S : Finset (Fin n) := Finset.univ.filter fun α ↦ c α = 1
    have hcard : S.card = ∑ α : Fin n, c α := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      have := hle1 α; split_ifs <;> omega
    obtain ⟨α, hαS, β, hβS, hαβ⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hα1 : c α = 1 := (Finset.mem_filter.mp hαS).2
    have hβ1 : c β = 1 := (Finset.mem_filter.mp hβS).2
    refine ⟨α, β, fun γ ↦ ?_⟩
    by_cases h1 : γ = α
    · subst h1; rw [ite_eq_left rfl, ite_eq_right hαβ, hα1]
    · by_cases h2 : γ = β
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, hβ1]
      · rw [ite_eq_right h1, ite_eq_right h2]; exact Nat.zero_le _
private theorem exists_quad_decomp {n k : ℕ} (d : Fin k × Fin n →₀ ℕ) (i : Fin k)
    (hi : 2 ≤ ∑ α : Fin n, d (i, α)) : ∃ (α β : Fin n) (d' : Fin k × Fin n →₀ ℕ),
      d = d' + (Finsupp.single (i, α) 1 + Finsupp.single (i, β) 1) := by
  obtain ⟨α, β, hle⟩ := exists_pair_le_of_two_le_sum (fun α ↦ d (i, α)) hi
  have hsub : Finsupp.single (i, α) 1 + Finsupp.single (i, β) 1 ≤ d := by
    rintro ⟨j, γ⟩; by_cases hj : j = i
    · subst hj; simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, true_and]
      have h := hle γ; simp only [eq_comm] at h; exact h
    · have hij : i ≠ j := fun h ↦ hj h.symm
      simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, hij, false_and,
        ↓reduceIte, add_zero, zero_le]
  exact ⟨α, β, d - (Finsupp.single (i, α) 1 + Finsupp.single (i, β) 1),
    (tsub_add_cancel_of_le hsub).symm⟩
private theorem monomial_quad_eq {n k : ℕ} (K : Type*) [CommRing K]
    (d' : Fin k × Fin n →₀ ℕ) (i : Fin k) (α β : Fin n) :
    MvPolynomial.monomial (d' + (Finsupp.single (i, α) 1 + Finsupp.single (i, β) 1)) (1 : K) =
      MvPolynomial.monomial d' 1 * (MvPolynomial.X (i, α) * MvPolynomial.X (i, β)) := by
  have hX : ∀ p : Fin k × Fin n, (MvPolynomial.X p : MvPolynomial (Fin k × Fin n) K) =
      MvPolynomial.monomial (Finsupp.single p 1) 1 := fun _ ↦ rfl
  rw [hX, hX, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul, one_mul]
theorem mem_defIdeal_iff {n k : ℕ} {K : Type*} [CommRing K] (P : MvPolynomial (Fin k × Fin n) K) :
    P ∈ defIdeal n k K ↔ ∀ d ∈ P.support, ∃ i : Fin k, 2 ≤ ∑ α : Fin n, d (i, α) := by
  classical
  constructor
  · refine fun hP ↦ (Ideal.span_le (I := defDegreeIdeal n k K)).mpr ?_ hP
    rintro p ⟨i, α, β, rfl⟩ d hd
    have hprod : (MvPolynomial.X (i, α) * MvPolynomial.X (i, β) :
        MvPolynomial (Fin k × Fin n) K) =
        MvPolynomial.monomial (Finsupp.single (i, α) 1 + Finsupp.single (i, β) 1) 1 := by
      have hX : ∀ q : Fin k × Fin n, (MvPolynomial.X q : MvPolynomial (Fin k × Fin n) K) =
          MvPolynomial.monomial (Finsupp.single q 1) 1 := fun _ ↦ rfl
      rw [hX, hX, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hprod] at hd; obtain rfl :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    refine ⟨i, ?_⟩
    simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, true_and,
      Finset.sum_add_distrib]; rw [Finset.sum_ite_eq, Finset.sum_ite_eq]; simp
  · intro hP; rw [P.as_sum]; refine Submodule.sum_mem (defIdeal n k K) fun d hd ↦ ?_
    obtain ⟨i, hi⟩ := hP d hd; obtain ⟨α, β, d', rfl⟩ := exists_quad_decomp d i hi
    rw [← mul_one (P.coeff _), ← MvPolynomial.C_mul_monomial, monomial_quad_eq K d' i α β]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, α, β, rfl⟩))

/-- Universal property of $\mathrm{Def}_{n,k}(\epsilon)$: any family $(f_i^\alpha)_{i,\alpha}$ in a
$K$-algebra $A$ satisfying $f_i^\alpha f_i^\beta = 0$ for all $i, \alpha, \beta$ induces a
unique $K$-algebra homomorphism $\mathrm{Def}_{n,k}(\epsilon) \to_K A$. -/
@[expose] def lift {n k : ℕ} {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A]
    (f : Fin k → Fin n → A) (hf : ∀ (i : Fin k) (α β : Fin n), f i α * f i β = 0) :
    DefRing n k K →ₐ[K] A where
  toRingHom := Ideal.Quotient.lift (defIdeal n k K)
    (MvPolynomial.aeval fun p : Fin k × Fin n ↦ f p.1 p.2).toRingHom fun P hP ↦ by
      classical
      change MvPolynomial.aeval (fun p : Fin k × Fin n ↦ f p.1 p.2) P = 0
      rw [P.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
      obtain ⟨i, hi⟩ := (mem_defIdeal_iff P).mp hP d hd
      obtain ⟨α, β, d', rfl⟩ := exists_quad_decomp d i hi
      rw [← mul_one (P.coeff _), ← MvPolynomial.C_mul_monomial, monomial_quad_eq K d' i α β,
        map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hf i α β,
        mul_zero, mul_zero]
  commutes' r := by
    change (Ideal.Quotient.lift (defIdeal n k K)
      (MvPolynomial.aeval (R := K) fun p : Fin k × Fin n ↦ f p.1 p.2).toRingHom _)
      (Ideal.Quotient.mk (defIdeal n k K) (algebraMap K (MvPolynomial (Fin k × Fin n) K) r)) =
      algebraMap K A r
    rw [Ideal.Quotient.lift_mk]
    exact (MvPolynomial.aeval (R := K) fun p : Fin k × Fin n ↦ f p.1 p.2).commutes r
@[simp] theorem lift_eps {n k : ℕ} {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A]
    (f : Fin k → Fin n → A) (hf : ∀ (i : Fin k) (α β : Fin n), f i α * f i β = 0)
    (i : Fin k) (α : Fin n) : lift f hf (eps i α : DefRing n k K) = f i α :=
  MvPolynomial.aeval_X (R := K) (fun p : Fin k × Fin n ↦ f p.1 p.2) (i, α)
@[ext] theorem algHom_ext {n k : ℕ} {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A]
    {φ ψ : DefRing n k K →ₐ[K] A} (h : ∀ (i : Fin k) (α : Fin n), φ (eps i α) = ψ (eps i α)) :
    φ = ψ := Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun p ↦ h p.1 p.2)

/-- The multi-index in `Fin k × Fin n →₀ ℕ` corresponding to a square-free basis label
`f : Fin k → Option (Fin n)`. -/
@[expose] def toExponent {n k : ℕ} (f : Fin k → Option (Fin n)) : Fin k × Fin n →₀ ℕ :=
  ∑ i : Fin k, Option.elim (f i) 0 (fun α ↦ Finsupp.single (i, α) 1)
private theorem toExponent_apply {n k : ℕ} (f : Fin k → Option (Fin n)) (i : Fin k) (α : Fin n) :
    toExponent f (i, α) = if f i = some α then 1 else 0 := by
  have hsum : ∀ s : Finset (Fin k),
      (∑ j ∈ s, Option.elim (f j) (0 : Fin k × Fin n →₀ ℕ) (fun β ↦ Finsupp.single (j, β) 1))
        (i, α) = ∑ j ∈ s, (Option.elim (f j) (0 : Fin k × Fin n →₀ ℕ)
          (fun β ↦ Finsupp.single (j, β) 1)) (i, α) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [toExponent, hsum Finset.univ, Finset.sum_eq_single i]
  · cases hfi : f i with
    | none => simp
    | some β => simp only [Option.elim_some, Finsupp.single_apply, Prod.mk.injEq, true_and,
        Option.some.injEq]
  · intro j _ hji; cases hfj : f j with
    | none => simp
    | some β => rw [Option.elim_some, Finsupp.single_apply,
        ite_eq_right (fun h ↦ hji (Prod.mk.inj h).1)]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private theorem toExponent_injective {n k : ℕ} :
    Function.Injective (toExponent (n := n) (k := k)) := by
  intro f g hfg; ext i; cases hfi : f i with
  | none => cases hgi : g i with
    | none => rfl
    | some β => have h1 := congrArg (fun d : Fin k × Fin n →₀ ℕ ↦ d (i, β)) hfg
                rw [toExponent_apply, toExponent_apply, hfi, hgi] at h1; simp at h1
  | some α => cases hgi : g i with
    | none => have h1 := congrArg (fun d : Fin k × Fin n →₀ ℕ ↦ d (i, α)) hfg
              rw [toExponent_apply, toExponent_apply, hfi, hgi] at h1; simp at h1
    | some β =>
      have h1 := congrArg (fun d : Fin k × Fin n →₀ ℕ ↦ d (i, α)) hfg
      rw [toExponent_apply, toExponent_apply, hfi, hgi] at h1; split_ifs at h1 <;> simp_all
private theorem sum_toExponent_le_one {n k : ℕ} (f : Fin k → Option (Fin n)) (i : Fin k) :
    ∑ α : Fin n, toExponent f (i, α) ≤ 1 := by
  simp_rw [toExponent_apply]; cases hfi : f i with
  | none => simp
  | some α => rw [Finset.sum_eq_single α] <;> simp_all [eq_comm]
private theorem exists_toExponent_eq {n k : ℕ} (d : Fin k × Fin n →₀ ℕ)
    (hd : ∀ i : Fin k, ∑ α : Fin n, d (i, α) ≤ 1) :
    ∃ f : Fin k → Option (Fin n), toExponent f = d := by
  classical
  let f : Fin k → Option (Fin n) := fun i ↦
    if h : ∃ α : Fin n, d (i, α) = 1 then some h.choose else none
  refine ⟨f, ?_⟩; ext ⟨i, α⟩; rw [toExponent_apply]
  have hle : d (i, α) ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)).trans (hd i)
  by_cases h1 : d (i, α) = 1
  · have hex : ∃ β : Fin n, d (i, β) = 1 := ⟨α, h1⟩
    have hf_eq : f i = some hex.choose := dite_eq_left hex
    have hchoose_eq : hex.choose = α := by
      by_contra hne
      have hsum_pair : ∑ β ∈ ({hex.choose, α} : Finset (Fin n)), d (i, β) ≤
          ∑ β : Fin n, d (i, β) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair hne, hex.choose_spec, h1] at hsum_pair; have := hd i; omega
    rw [hf_eq, hchoose_eq]; simp [h1]
  · have hd0 : d (i, α) = 0 := by omega
    rw [hd0]; by_cases hex : ∃ β : Fin n, d (i, β) = 1
    · have hf_eq : f i = some hex.choose := dite_eq_left hex
      have hne : hex.choose ≠ α := by rintro rfl; exact h1 hex.choose_spec
      rw [hf_eq]; simp [hne]
    · rw [show f i = none from dite_eq_right hex]; simp
private theorem mk_monomial_toExponent {n k : ℕ} {K : Type*} [CommRing K]
    (f : Fin k → Option (Fin n)) : (mk (MvPolynomial.monomial (toExponent f) 1) : DefRing n k K) =
      ∏ i : Fin k, Option.elim (f i) 1 (fun α ↦ eps i α) := by
  rw [toExponent, monomial_sum_one, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by cases f i <;> rfl
private def defToFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    DefRing n k K →ₗ[K] ((Fin k → Option (Fin n)) →₀ K) :=
  let polyMap (P : MvPolynomial (Fin k × Fin n) K) : (Fin k → Option (Fin n)) →₀ K :=
    Finsupp.onFinset Finset.univ (fun f ↦ P.coeff (toExponent f)) (fun _ _ ↦ Finset.mem_univ _)
  { toFun := fun x ↦ Quotient.liftOn' x polyMap fun P Q hPQ ↦ by
      rw [Submodule.quotientRel_def] at hPQ; ext f
      simp only [polyMap, Finsupp.onFinset_apply]; rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
      by_contra hne; obtain ⟨i, hi⟩ :=
        (mem_defIdeal_iff (P - Q)).mp hPQ (toExponent f) (MvPolynomial.mem_support_iff.mpr hne)
      exact absurd (sum_toExponent_le_one f i) (not_le.mpr hi)
    map_add' := fun x y ↦ by
      obtain ⟨P, rfl⟩ := mk_surjective x; obtain ⟨Q, rfl⟩ := mk_surjective y
      rw [← map_add mk]; ext f
      change (P + Q).coeff (toExponent f) = P.coeff (toExponent f) + Q.coeff (toExponent f); simp
    map_smul' := fun c x ↦ by
      obtain ⟨P, rfl⟩ := mk_surjective x; rw [← map_smul mk]; ext f
      change (c • P).coeff (toExponent f) = c * P.coeff (toExponent f); simp }
private theorem defToFinsupp_mk (n k : ℕ) (K : Type*) [CommRing K]
    (P : MvPolynomial (Fin k × Fin n) K) (f : Fin k → Option (Fin n)) :
    defToFinsupp n k K (mk P) f = P.coeff (toExponent f) := rfl
private def defOfFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    ((Fin k → Option (Fin n)) →₀ K) →ₗ[K] DefRing n k K :=
  Finsupp.linearCombination K fun f ↦ ∏ i : Fin k, Option.elim (f i) 1 (fun α ↦ eps i α)
private theorem defToFinsupp_comp_ofFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    (defToFinsupp n k K).comp (defOfFinsupp n k K) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_; induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add]; exact congrArg₂ (· + ·) hu hv
  | single f c =>
    ext g; change defToFinsupp n k K (defOfFinsupp n k K (Finsupp.single f c)) g =
      Finsupp.single f c g
    rw [defOfFinsupp, Finsupp.linearCombination_single, ← mk_monomial_toExponent, map_smul,
      Finsupp.smul_apply, defToFinsupp_mk, MvPolynomial.coeff_monomial, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all [toExponent_injective.eq_iff]
private theorem defOfFinsupp_comp_toFinsupp (n k : ℕ) (K : Type*) [CommRing K] :
    (defOfFinsupp n k K).comp (defToFinsupp n k K) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨P, rfl⟩ := mk_surjective x
  rw [LinearMap.comp_apply, LinearMap.id_apply, P.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsmul : MvPolynomial.monomial d (P.coeff d) =
      P.coeff d • MvPolynomial.monomial d (1 : K) := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsmul, map_smul, map_smul, map_smul]; congr 1
  by_cases hd : ∀ i : Fin k, ∑ α : Fin n, d (i, α) ≤ 1
  · obtain ⟨f, rfl⟩ := exists_toExponent_eq d hd
    have hs : defToFinsupp n k K (mk (MvPolynomial.monomial (toExponent f) 1)) =
        Finsupp.single f 1 := by
      ext g; rw [defToFinsupp_mk, MvPolynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (toExponent_injective h1) h2
      · exact absurd (congrArg toExponent h2) h1
      · rfl
    rw [hs, defOfFinsupp, Finsupp.linearCombination_single, one_smul, mk_monomial_toExponent]
  · push Not at hd; obtain ⟨i, hi⟩ := hd
    have hzero_left : defToFinsupp n k K (mk (MvPolynomial.monomial d 1)) = 0 := by
      ext f; rw [defToFinsupp_mk, MvPolynomial.coeff_monomial, Finsupp.zero_apply,
        ite_eq_right_iff]; rintro rfl; exact absurd (sum_toExponent_le_one f i) (not_le.mpr hi)
    have hzero_right : (mk (MvPolynomial.monomial d 1) : DefRing n k K) = 0 := by
      rw [mk_eq_zero_iff, mem_defIdeal_iff]; intro d' hd'
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
      exact ⟨i, hi⟩
    rw [hzero_left, map_zero, hzero_right]

/-- The canonical free $K$-basis of $\mathrm{Def}_{n,k}(\epsilon)$ indexed by
`Fin k → Option (Fin n)`, sending `f` to $\prod_i \epsilon_i^{f(i)}$. -/
def basis (n k : ℕ) (K : Type*) [CommRing K] :
    Module.Basis (Fin k → Option (Fin n)) K (DefRing n k K) :=
  Module.Basis.ofRepr (LinearEquiv.ofLinearMap (defToFinsupp n k K) (defOfFinsupp n k K)
    (defToFinsupp_comp_ofFinsupp n k K) (defOfFinsupp_comp_toFinsupp n k K))
theorem basis_apply (n k : ℕ) (K : Type*) [CommRing K] (f : Fin k → Option (Fin n)) :
    basis n k K f = ∏ i : Fin k, Option.elim (f i) 1 (fun α ↦ eps i α) := by
  rw [basis, Module.Basis.coe_ofRepr]; change defOfFinsupp n k K (Finsupp.single f 1) = _
  rw [defOfFinsupp, Finsupp.linearCombination_single, one_smul]

/-- Extract the coefficient of the basis monomial `basis n k K f` in an element of
$\mathrm{Def}_{n,k}(\epsilon)$. -/
def coeff {n k : ℕ} {K : Type*} [CommRing K] (f : Fin k → Option (Fin n))
    (x : DefRing n k K) : K := (basis n k K).repr x f
@[simp] theorem coeff_mk {n k : ℕ} {K : Type*} [CommRing K] (f : Fin k → Option (Fin n))
    (P : MvPolynomial (Fin k × Fin n) K) :
    coeff f (mk P : DefRing n k K) = P.coeff (toExponent f) := defToFinsupp_mk n k K P f
@[simp] theorem coeff_basis_self {n k : ℕ} {K : Type*} [CommRing K] (f : Fin k → Option (Fin n)) :
    coeff f (basis n k K f) = 1 := by rw [coeff, Module.Basis.repr_self, Finsupp.single_eq_same]
@[simp] theorem coeff_basis_ne {n k : ℕ} {K : Type*} [CommRing K] {f g : Fin k → Option (Fin n)}
    (h : f ≠ g) : coeff f (basis n k K g) = 0 := by
  rw [coeff, Module.Basis.repr_self, Finsupp.single_eq_of_ne h]
@[simp] theorem coeff_one {n k : ℕ} {K : Type*} [CommRing K] (f : Fin k → Option (Fin n)) :
    coeff f (1 : DefRing n k K) = if f = (fun _ ↦ none) then 1 else 0 := by
  have h1 : (1 : DefRing n k K) = basis n k K (fun _ ↦ none) := by simp [basis_apply]
  rw [h1]; by_cases h : f = (fun _ ↦ none)
  · subst h; simp
  · simp [h]
@[simp] theorem coeff_eps {n k : ℕ} {K : Type*} [CommRing K] (f : Fin k → Option (Fin n))
    (i : Fin k) (α : Fin n) : coeff f (eps i α : DefRing n k K) =
      if f = Function.update (fun _ ↦ none) i (some α) then 1 else 0 := by
  have heps : (eps i α : DefRing n k K) =
      basis n k K (Function.update (fun _ ↦ none) i (some α)) := by
    rw [basis_apply, Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heps]; by_cases h : f = Function.update (fun _ ↦ none) i (some α)
  · subst h; simp
  · simp [h]
@[simp] theorem coeff_add {n k : ℕ} {K : Type*} [CommRing K] (f : Fin k → Option (Fin n))
    (x y : DefRing n k K) : coeff f (x + y) = coeff f x + coeff f y := by simp [coeff]
@[simp] theorem coeff_smul {n k : ℕ} {K : Type*} [CommRing K] (f : Fin k → Option (Fin n))
    (c : K) (x : DefRing n k K) : coeff f (c • x) = c * coeff f x := by simp [coeff]
private theorem coeff_sum {n k : ℕ} {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : Fin k → Option (Fin n)) (x : ι → DefRing n k K) :
    coeff f (∑ i ∈ s, x i) = ∑ i ∈ s, coeff f (x i) := by simp [coeff]
theorem ext_coeff {n k : ℕ} {K : Type*} [CommRing K] {x y : DefRing n k K}
    (h : ∀ f : Fin k → Option (Fin n), coeff f x = coeff f y) : x = y := by
  apply (basis n k K).repr.injective; ext f; exact h f

/-- The canonical augmentation homomorphism $\mathrm{Def}_{n,k}(\epsilon) \to_K K$ sending
every $\epsilon_i^\alpha$ to `0`. -/
@[expose] def aug {n k : ℕ} {K : Type*} [CommRing K] : DefRing n k K →ₐ[K] K :=
  lift (fun _ _ ↦ 0) (fun _ _ _ ↦ mul_zero 0)
@[simp] theorem aug_eps {n k : ℕ} {K : Type*} [CommRing K] (i : Fin k) (α : Fin n) :
    aug (eps i α : DefRing n k K) = 0 := lift_eps _ _ i α

/-- Every element in the kernel of `DefRing.aug` satisfies $x^{k+1} = 0$. -/
theorem pow_eq_zero_of_aug_eq_zero {n k : ℕ} {K : Type*} [CommRing K] {x : DefRing n k K}
    (hx : aug x = 0) : x ^ (k + 1) = 0 := by
  classical
  obtain ⟨P, rfl⟩ := mk_surjective x
  have hcomp : (aug (n := n) (k := k) (K := K)).comp mk = MvPolynomial.aeval 0 :=
    MvPolynomial.algHom_ext fun ⟨_, _⟩ ↦ by simp
  have h0 : (0 : Fin k × Fin n →₀ ℕ) ∉ P.support := by
    have h2 : MvPolynomial.aeval (0 : Fin k × Fin n → K) P = 0 :=
      (AlgHom.congr_fun hcomp P).symm.trans hx
    change MvPolynomial.eval 0 P = 0 at h2; rw [MvPolynomial.eval_zero] at h2
    exact MvPolynomial.mem_support_iff.not.mpr (not_not.mpr h2)
  rw [← map_pow mk P (k + 1), mk_eq_zero_iff, mem_defIdeal_iff]
  intro d hd; obtain ⟨g, hg_mem, rfl⟩ := exists_tuple_sum_of_mem_support_pow P (k + 1) d hd
  have hcoord : ∀ j : Fin (k + 1), ∃ p : Fin k × Fin n, 1 ≤ g j p := fun j ↦ by
    obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp (fun h : g j = 0 ↦ h0 (h ▸ hg_mem j))
    exact ⟨p, Nat.pos_of_ne_zero hp⟩
  let idx : Fin (k + 1) → Fin k := fun j ↦ (hcoord j).choose.1
  obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx
    (by simp : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)))
  let i : Fin k := idx j₁; refine ⟨i, ?_⟩
  have hsum_apply : ∀ (s : Finset (Fin (k + 1))) (α : Fin n),
      (∑ j ∈ s, g j) (i, α) = ∑ j ∈ s, g j (i, α) := fun s α ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  have hsum_ge : ∑ α : Fin n, (∑ j : Fin (k + 1), g j) (i, α) =
      ∑ j : Fin (k + 1), ∑ α : Fin n, g j (i, α) := by simp_rw [hsum_apply]; exact Finset.sum_comm
  rw [hsum_ge, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase (Finset.univ.erase j₁) _
      (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₂⟩)]
  have hs1 : 1 ≤ ∑ α : Fin n, g j₁ (i, α) := (hcoord j₁).choose_spec.trans
    (Finset.single_le_sum (fun α _ ↦ Nat.zero_le (g j₁ (i, α)))
      (Finset.mem_univ (hcoord j₁).choose.2))
  have hs2 : 1 ≤ ∑ α : Fin n, g j₂ (i, α) := by
    have hspec : 1 ≤ g j₂ (i, (hcoord j₂).choose.2) := by convert (hcoord j₂).choose_spec
    exact hspec.trans (Finset.single_le_sum (fun α _ ↦ Nat.zero_le (g j₂ (i, α)))
      (Finset.mem_univ (hcoord j₂).choose.2))
  omega

/-- Over a field `K`, an element of $\mathrm{Def}_{n,k}(\epsilon)$ is a unit if and only if
its augmentation is nonzero. -/
theorem isUnit_iff_aug_ne_zero {n k : ℕ} {K : Type*} [Field K] (x : DefRing n k K) :
    IsUnit x ↔ aug x ≠ 0 :=
  isUnit_iff_aug_ne_zero_aux k aug (fun _ h ↦ pow_eq_zero_of_aug_eq_zero h) x
/-- Over a field $K$, $\mathrm{Def}_{n,k}(\epsilon)$ is a local ring. -/
instance instIsLocalRing (n k : ℕ) (K : Type*) [Field K] : IsLocalRing (DefRing n k K) :=
  isLocalRing_of_aug aug isUnit_iff_aug_ne_zero
/-- Canonical inclusion $\mathrm{Def}_{n,k}(\epsilon) \hookrightarrow_K
\mathrm{Def}_{n,k+1}(\epsilon)$. -/
@[expose] def incl {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] :
    DefRing n k K →ₐ[K] DefRing n (k + 1) K :=
  lift (fun i α ↦ eps i.castSucc α) (fun i α β ↦ eps_mul_eps i.castSucc α β)
@[simp] theorem incl_eps {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] (i : Fin k) (α : Fin n) :
    incl k (eps i α : DefRing n k K) = eps i.castSucc α := lift_eps _ _ i α
/-- Canonical retraction $\mathrm{Def}_{n,k+1}(\epsilon) \twoheadrightarrow_K
\mathrm{Def}_{n,k}(\epsilon)$ killing $\epsilon_k^\alpha$. -/
@[expose] def retract {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] :
    DefRing n (k + 1) K →ₐ[K] DefRing n k K :=
  lift (fun i α ↦ if h : i.1 < k then eps ⟨i.1, h⟩ α else 0) fun i α β ↦ by
    split_ifs with hi <;> [exact eps_mul_eps ⟨i.1, hi⟩ α β; exact mul_zero 0]
@[simp] theorem retract_eps_castSucc {n : ℕ} (k : ℕ) {K : Type*} [CommRing K]
    (i : Fin k) (α : Fin n) : retract k (eps i.castSucc α : DefRing n (k + 1) K) = eps i α := by
  rw [retract, lift_eps]; simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
@[simp] theorem retract_eps_last {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] (α : Fin n) :
    retract k (eps (Fin.last k) α : DefRing n (k + 1) K) = 0 := by
  rw [retract, lift_eps]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
theorem retract_comp_incl {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] :
    (retract (n := n) k (K := K)).comp (incl k) = AlgHom.id K (DefRing n k K) := by ext i α; simp
theorem incl_injective {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] :
    Function.Injective (incl (n := n) k (K := K)) :=
  Function.HasLeftInverse.injective ⟨retract k, fun x ↦ AlgHom.congr_fun (retract_comp_incl k) x⟩
/-- Canonical inclusion $\mathrm{Def}_{n,m}(\epsilon) \hookrightarrow_K
\mathrm{Def}_{n,k}(\epsilon)$ for $m \le k$. -/
@[expose] def inclLE {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k) :
    DefRing n m K →ₐ[K] DefRing n k K :=
  lift (fun i α ↦ eps (Fin.castLE h i) α) (fun i α β ↦ eps_mul_eps (Fin.castLE h i) α β)
@[simp] theorem inclLE_eps {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k) (i : Fin m)
    (α : Fin n) : inclLE h (eps i α : DefRing n m K) = eps (Fin.castLE h i) α := lift_eps _ _ i α
theorem inclLE_injective {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k) :
    Function.Injective (inclLE (n := n) (K := K) h) := by
  let ret : DefRing n k K →ₐ[K] DefRing n m K :=
    lift (fun i α ↦ if hi : i.1 < m then eps ⟨i.1, hi⟩ α else 0) fun i α β ↦ by
      split_ifs with hi <;> [exact eps_mul_eps ⟨i.1, hi⟩ α β; exact mul_zero 0]
  refine Function.HasLeftInverse.injective ⟨ret, fun x ↦ ?_⟩
  exact AlgHom.congr_fun (by ext i α; simp [ret] : ret.comp (inclLE h) = AlgHom.id K _) x
/-- Inductive tensor-product equivalence $\mathrm{Def}_{n,k+1}(\epsilon) \simeq_K
\mathrm{Def}_{n,k}(\epsilon) \otimes_K \mathrm{Def}_{n,1}(\epsilon)$. -/
def tensorSuccEquiv {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] :
    DefRing n (k + 1) K ≃ₐ[K] DefRing n k K ⊗[K] DefRing n 1 K := by
  let toTensor : DefRing n (k + 1) K →ₐ[K] DefRing n k K ⊗[K] DefRing n 1 K :=
    lift (fun i α ↦ if h : i.1 < k then eps ⟨i.1, h⟩ α ⊗ₜ[K] 1 else 1 ⊗ₜ[K] eps 0 α)
      fun i α β ↦ by split_ifs <;> simp [Algebra.TensorProduct.tmul_mul_tmul]
  let lastHom : DefRing n 1 K →ₐ[K] DefRing n (k + 1) K :=
    lift (fun _ α ↦ eps (Fin.last k) α) (fun _ α β ↦ eps_mul_eps (Fin.last k) α β)
  let ofTensor : DefRing n k K ⊗[K] DefRing n 1 K →ₐ[K] DefRing n (k + 1) K :=
    Algebra.TensorProduct.lift (incl k) lastHom (fun _ _ ↦ mul_comm _ _)
  have hofTensor : ∀ (a : DefRing n k K) (b : DefRing n 1 K),
      ofTensor (a ⊗ₜ[K] b) = incl k a * lastHom b :=
    fun a b ↦ Algebra.TensorProduct.lift_tmul (incl k) lastHom (fun _ _ ↦ Commute.all _ _) a b
  refine AlgEquiv.ofAlgHom toTensor ofTensor ?_ ?_
  · apply Algebra.TensorProduct.ext
    · ext i α; change toTensor (ofTensor (Algebra.TensorProduct.includeLeft (R := K) (S := K)
        (A := DefRing n k K) (B := DefRing n 1 K) (eps i α))) = _
      rw [Algebra.TensorProduct.includeLeft_apply, hofTensor, map_one, mul_one, incl_eps]
      dsimp only [toTensor]; rw [lift_eps, Fin.val_castSucc, dite_eq_left i.2]; rfl
    · ext i α; fin_cases i; change toTensor (ofTensor (Algebra.TensorProduct.includeRight (R := K)
        (A := DefRing n k K) (eps 0 α))) = _
      rw [Algebra.TensorProduct.includeRight_apply, hofTensor, map_one, one_mul]
      dsimp only [lastHom, toTensor]
      rw [lift_eps, lift_eps, Fin.val_last, dite_eq_right (lt_irrefl k)]; rfl
  · ext i α; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [AlgHom.comp_apply, AlgHom.id_apply]; dsimp only [toTensor]
      rw [lift_eps, Fin.val_last, dite_eq_right (lt_irrefl k), hofTensor, map_one, one_mul]
      dsimp only [lastHom]; rw [lift_eps]
    · rw [AlgHom.comp_apply, AlgHom.id_apply]; dsimp only [toTensor]
      rw [lift_eps, Fin.val_castSucc, dite_eq_left j.2, hofTensor, map_one, mul_one, incl_eps]
/-- Iterated tensor-power equivalence $\mathrm{Def}_{n,k}(\epsilon) \simeq_K
\bigotimes_{i \in \mathrm{Fin}\, k} \mathrm{Def}_{n,1}(\epsilon)$. -/
def tensorPowEquiv {n : ℕ} (k : ℕ) {K : Type*} [CommRing K] :
    DefRing n k K ≃ₐ[K] (⨂[K] _ : Fin k, DefRing n 1 K) := by
  let toPow : DefRing n k K →ₐ[K] (⨂[K] _ : Fin k, DefRing n 1 K) :=
    lift (fun i α ↦ PiTensorProduct.singleAlgHom i (eps 0 α)) fun i α β ↦ by
      rw [← map_mul, eps_mul_eps, map_zero]
  let factorHom : Fin k → DefRing n 1 K →ₐ[K] DefRing n k K := fun i ↦
    lift (fun _ α ↦ eps i α) (fun _ α β ↦ eps_mul_eps i α β)
  let ofPow : (⨂[K] _ : Fin k, DefRing n 1 K) →ₐ[K] DefRing n k K :=
    PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra K (Fin k) (DefRing n k K)).compLinearMap
      fun i ↦ (factorHom i).toLinearMap) (by simp) (fun x y ↦ by simp [Finset.prod_mul_distrib])
  have hofPow_single : ∀ (i : Fin k) (a : DefRing n 1 K),
      ofPow (PiTensorProduct.singleAlgHom i a) = factorHom i a := fun i a ↦ by
    rw [PiTensorProduct.singleAlgHom_apply]
    change PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin k)
      (DefRing n k K)).compLinearMap fun j ↦ (factorHom j).toLinearMap)
      (PiTensorProduct.tprod K (MonoidHom.mulSingle (fun _ : Fin k ↦ DefRing n 1 K) i a)) = _
    rw [PiTensorProduct.lift.tprod]; simp only [MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
    refine (Finset.prod_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hji, map_one]
  refine AlgEquiv.ofAlgHom toPow ofPow ?_ ?_
  · apply PiTensorProduct.algHom_ext; intro i; ext j α; fin_cases j
    rw [AlgHom.id_comp, AlgHom.comp_apply, AlgHom.comp_apply]
    change toPow (ofPow (PiTensorProduct.singleAlgHom i (eps 0 α))) = _
    rw [hofPow_single]; dsimp only [factorHom, toPow]; rw [lift_eps, lift_eps]; rfl
  · ext i α; rw [AlgHom.comp_apply, AlgHom.id_apply]; dsimp only [toPow]
    rw [lift_eps, hofPow_single]; dsimp only [factorHom]; rw [lift_eps]
/-- Number of active deformation indices `i : Fin k` in `f : Fin k → Option (Fin n)`. -/
@[expose] def supportCount {n k : ℕ} (f : Fin k → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ (f i).isSome).card
theorem supportCount_le {n k : ℕ} (f : Fin k → Option (Fin n)) : supportCount f ≤ k :=
  (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin k)
/-- Degree-`m` homogeneous submodule $\mathrm{Def}_{n,k}^{(m)}(\epsilon)$ spanned by monomials of
length $m$. -/
@[expose] def gradeSubmodule (n k m : ℕ) (K : Type*) [CommRing K] :
    Submodule K (DefRing n k K) where
  carrier := { x | ∀ f : Fin k → Option (Fin n), supportCount f ≠ m → coeff f x = 0 }
  zero_mem' f _ := by simp [coeff]
  add_mem' {x y} hx hy f hf := by simp [hx f hf, hy f hf]
  smul_mem' c {x} hx f hf := by simp [hx f hf]
theorem mem_gradeSubmodule_iff {n k m : ℕ} {K : Type*} [CommRing K] (x : DefRing n k K) :
    x ∈ gradeSubmodule n k m K ↔
      ∀ f : Fin k → Option (Fin n), supportCount f ≠ m → coeff f x = 0 := Iff.rfl
theorem basis_mem_gradeSubmodule {n k m : ℕ} {K : Type*} [CommRing K]
    (f : Fin k → Option (Fin n)) (hf : supportCount f = m) :
    basis n k K f ∈ gradeSubmodule n k m K := fun _ hg ↦ coeff_basis_ne (fun h ↦ hg (h ▸ hf))
/-- Direct-sum decomposition $\mathrm{Def}_{n,k}(\epsilon) = \bigoplus_{m \in \mathbb{N}}
\mathrm{Def}_{n,k}^{(m)}(\epsilon)$. -/
instance instGradeDecomposition (n k : ℕ) (K : Type*) [CommRing K] :
    DirectSum.Decomposition (fun m ↦ gradeSubmodule n k m K) := by
  classical
  have hcoeff_sum : ∀ (s : Finset (Fin k → Option (Fin n))) (f : Fin k → Option (Fin n))
      (x : (Fin k → Option (Fin n)) → DefRing n k K),
      coeff f (∑ i ∈ s, x i) = ∑ i ∈ s, coeff f (x i) := fun s f x ↦ by simp [coeff]
  let gradeProj : ∀ m : ℕ, DefRing n k K →ₗ[K] gradeSubmodule n k m K := fun m ↦
    { toFun := fun x ↦
        ⟨∑ f ∈ Finset.univ.filter (fun f : Fin k → Option (Fin n) ↦ supportCount f = m),
          coeff f x • basis n k K f, fun g hg ↦ by
          rw [hcoeff_sum]; exact Finset.sum_eq_zero fun f hf ↦ by
            rw [coeff_smul, coeff_basis_ne
              (fun h ↦ by subst h; exact hg (Finset.mem_filter.mp hf).2), mul_zero]⟩
      map_add' := fun x y ↦ by ext1; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext1; simp only [RingHom.id_apply, SetLike.val_smul, coeff_smul, mul_smul,
          Finset.smul_sum] }
  have hcoeff_proj : ∀ (m : ℕ) (x : DefRing n k K) (f : Fin k → Option (Fin n)),
      coeff f (gradeProj m x : DefRing n k K) = if supportCount f = m then coeff f x else 0 :=
    fun m x f ↦ by
    change coeff f (∑ g ∈ Finset.univ.filter
      (fun g : Fin k → Option (Fin n) ↦ supportCount g = m), coeff g x • basis n k K g) = _
    rw [hcoeff_sum]; split_ifs with hfm
    · rw [Finset.sum_eq_single f (fun g _ hgf ↦ by rw [coeff_smul, coeff_basis_ne hgf.symm,
        mul_zero]) (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfm⟩) h),
        coeff_smul, coeff_basis_self, mul_one]
    · exact Finset.sum_eq_zero fun g hg ↦ by
        rw [coeff_smul, coeff_basis_ne (fun h ↦ by subst h; exact hfm (Finset.mem_filter.mp hg).2),
          mul_zero]
  let decomposeMap : DefRing n k K →ₗ[K] (⨁ m : ℕ, gradeSubmodule n k m K) :=
    ∑ m ∈ Finset.range (k + 1),
      (DirectSum.lof K ℕ (fun m ↦ gradeSubmodule n k m K) m).comp (gradeProj m)
  refine DirectSum.Decomposition.ofLinearMap (fun m ↦ gradeSubmodule n k m K) decomposeMap ?_ ?_
  · ext1 x; simp only [LinearMap.comp_apply, decomposeMap, LinearMap.coe_sum, Finset.sum_apply,
      map_sum, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    apply ext_coeff; intro f
    have hsum_range : ∀ (s : Finset ℕ) (g : ℕ → DefRing n k K),
        coeff f (∑ m ∈ s, g m) = ∑ m ∈ s, coeff f (g m) := fun s g ↦ by simp [coeff]
    rw [hsum_range]; simp_rw [hcoeff_proj]
    have hmem : supportCount f ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (supportCount_le f))
    rw [Finset.sum_eq_single (supportCount f) (fun m _ hm ↦ by simp [hm.symm])
      (fun h ↦ absurd hmem h), ite_eq_left rfl]
  · apply DirectSum.linearMap_ext; intro m; ext1 y
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply,
      decomposeMap, LinearMap.coe_sum, Finset.sum_apply]
    by_cases hy : y = 0
    · subst hy; simp
    · have hzero0 : ∀ g : Fin k → Option (Fin n), coeff g (0 : DefRing n k K) = 0 :=
        fun g ↦ by simp [coeff]
      have hmem : m ∈ Finset.range (k + 1) := by
        by_contra hm_not; refine hy (Subtype.ext (ext_coeff fun f ↦ ?_))
        rw [ZeroMemClass.coe_zero, hzero0 f]; exact y.2 f fun hf ↦
          hm_not (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf ▸ supportCount_le f)))
      rw [Finset.sum_eq_single m]
      · congr 1; ext1; apply ext_coeff; intro f; rw [hcoeff_proj]
        split_ifs with hf <;> [rfl; exact (y.2 f hf).symm]
      · intro m' _ hm'
        have hproj : gradeProj m' (y : DefRing n k K) = 0 := by
          ext1; apply ext_coeff; intro f; rw [hcoeff_proj, ZeroMemClass.coe_zero, hzero0 f]
          split_ifs with hf <;> [exact y.2 f (hf ▸ hm'); rfl]
        rw [hproj, map_zero]
      · intro hm_not; exact absurd hmem hm_not
/-! ### Section 3: Symmetric Group Action & Invariant Ring Isomorphism -/
/-- Action of a permutation $\sigma \in \mathrm{S}_k$ on $\mathrm{Def}_{n,k}(\epsilon)$ by
$K$-algebra automorphisms sending $\epsilon_i^\alpha \mapsto \epsilon_{\sigma(i)}^\alpha$. -/
@[expose] def permAlgEquiv {n k : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin k)) :
    DefRing n k K ≃ₐ[K] DefRing n k K :=
  let toHom : Equiv.Perm (Fin k) → DefRing n k K →ₐ[K] DefRing n k K := fun τ ↦
    lift (fun i α ↦ eps (τ i) α) (fun i α β ↦ eps_mul_eps (τ i) α β)
  have hcomp : ∀ τ₁ τ₂ : Equiv.Perm (Fin k), (toHom τ₁).comp (toHom τ₂) = toHom (τ₁ * τ₂) :=
    fun τ₁ τ₂ ↦ by
      ext i α; dsimp only [toHom]; rw [AlgHom.comp_apply, lift_eps, lift_eps, lift_eps]; rfl
  have hone : toHom 1 = AlgHom.id K (DefRing n k K) := by
    ext i α; dsimp only [toHom]; rw [AlgHom.id_apply, lift_eps]; rfl
  AlgEquiv.ofAlgHom (toHom σ) (toHom σ⁻¹) (by rw [hcomp, mul_inv_cancel, hone])
    (by rw [hcomp, inv_mul_cancel, hone])
@[simp] theorem permAlgEquiv_eps {n k : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin k))
    (i : Fin k) (α : Fin n) : permAlgEquiv σ (eps i α : DefRing n k K) = eps (σ i) α := by
  rw [permAlgEquiv]; dsimp only; rw [AlgEquiv.ofAlgHom_apply, lift_eps]
/-- Multiplicative semiring action of $\mathrm{S}_k$ on $\mathrm{Def}_{n,k}(\epsilon)$. -/
instance instPermMulSemiringAction (n k : ℕ) (K : Type*) [CommRing K] :
    MulSemiringAction (Equiv.Perm (Fin k)) (DefRing n k K) where
  smul σ x := permAlgEquiv σ x
  one_smul x := AlgHom.congr_fun (by ext i α; simp :
    (permAlgEquiv (1 : Equiv.Perm (Fin k))).toAlgHom = AlgHom.id K (DefRing n k K)) x
  mul_smul σ τ x := AlgHom.congr_fun (by ext i α; simp : (permAlgEquiv (σ * τ)).toAlgHom =
    (permAlgEquiv σ).toAlgHom.comp (permAlgEquiv τ).toAlgHom) x
  smul_zero σ := map_zero (permAlgEquiv σ)
  smul_add σ x y := map_add (permAlgEquiv σ) x y
  smul_one σ := map_one (permAlgEquiv σ)
  smul_mul σ x y := map_mul (permAlgEquiv σ) x y
/-- Compatibility of the $\mathrm{S}_k$-action on $\mathrm{Def}_{n,k}(\epsilon)$ with $K$. -/
instance instPermSMulCommClass (n k : ℕ) (K : Type*) [CommRing K] :
    SMulCommClass (Equiv.Perm (Fin k)) K (DefRing n k K) where
  smul_comm σ c x := map_smul (permAlgEquiv σ) c x
/-- Commutative ring structure on $\mathrm{S}_k$-invariants of $\mathrm{Def}_{n,k}(\epsilon)$. -/
instance instCommRingFixedPoints (n k : ℕ) (K : Type*) [CommRing K] :
    CommRing (MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefRing n k K)) :=
  inferInstanceAs (CommRing (FixedPoints.subalgebra K (DefRing n k K) (Equiv.Perm (Fin k))))
/-- $K$-algebra structure on the $\mathrm{S}_k$-invariants of $\mathrm{Def}_{n,k}(\epsilon)$. -/
instance instAlgebraFixedPoints (n k : ℕ) (K : Type*) [CommRing K] :
    Algebra K (MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefRing n k K)) :=
  inferInstanceAs (Algebra K (FixedPoints.subalgebra K (DefRing n k K) (Equiv.Perm (Fin k))))
@[simp] theorem perm_eps {n k : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin k))
    (i : Fin k) (α : Fin n) : σ • (eps i α : DefRing n k K) = eps (σ i) α :=
  permAlgEquiv_eps σ i α
@[simp] theorem perm_basis {n k : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin k))
    (f : Fin k → Option (Fin n)) : σ • basis n k K f = basis n k K (f ∘ ⇑σ⁻¹) := by
  rw [basis_apply, basis_apply]
  change permAlgEquiv σ (∏ i : Fin k, Option.elim (f i) 1 (fun α ↦ eps i α)) = _; rw [map_prod]
  refine Fintype.prod_equiv σ (fun i ↦ permAlgEquiv σ (Option.elim (f i) 1 (fun α ↦ eps i α)))
    (fun j ↦ Option.elim (f (σ⁻¹ j)) 1 (fun α ↦ eps j α)) fun i ↦ ?_
  cases hfi : f i <;> simp [hfi]
@[simp] theorem coeff_perm {n k : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin k))
    (f : Fin k → Option (Fin n)) (x : DefRing n k K) : coeff f (σ • x) = coeff (f ∘ ⇑σ) x := by
  conv_lhs => rw [← (basis n k K).sum_repr x]
  rw [Finset.smul_sum]; simp_rw [smul_comm σ _ (basis n k K _), perm_basis]
  rw [coeff_sum]; simp_rw [coeff_smul]; rw [Finset.sum_eq_single (f ∘ ⇑σ)]
  · have hcomp : (f ∘ ⇑σ) ∘ ⇑σ⁻¹ = f := funext fun i ↦ by simp
    rw [hcomp, coeff_basis_self, mul_one]; rfl
  · intro g _ hgf; exact mul_eq_zero_of_right _ (coeff_basis_ne
      fun h ↦ hgf (funext fun i ↦ by simpa using (congrFun h (σ i)).symm))
  · intro h; exact absurd (Finset.mem_univ (f ∘ ⇑σ)) h
/-- Canonical symmetrization homomorphism $\mathcal{I}_S : \mathrm{Pert}_{n,k}(\lambda) \to_K
\mathrm{Def}_{n,k}(\epsilon)$ sending $\lambda^\alpha \mapsto \sum_i \epsilon_i^\alpha$. -/
@[expose] def symmEmbed (n k : ℕ) (K : Type*) [CommRing K] : PertRing n k K →ₐ[K] DefRing n k K :=
  PertRing.lift (fun α ↦ ∑ i : Fin k, eps i α) fun g ↦ by
    classical
    rw [Finset.prod_univ_sum]; refine Finset.sum_eq_zero fun h _ ↦ ?_
    obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt h
      (by simp : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₂⟩),
      ← mul_assoc, hj_eq, eps_mul_eps, zero_mul]
@[simp] theorem symmEmbed_lam {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n) :
    symmEmbed n k K (PertRing.lam α) = ∑ i : Fin k, eps i α := PertRing.lift_lam _ _ α
theorem aug_comp_symmEmbed (n k : ℕ) (K : Type*) [CommRing K] :
    (aug (n := n) (k := k) (K := K)).comp (symmEmbed n k K) = PertRing.aug := by ext α; simp

/-- Every element in the image of `DefRing.symmEmbed` is invariant under the
$\mathrm{S}_k$-action. -/
theorem perm_symmEmbed {n k : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin k))
    (x : PertRing n k K) : σ • symmEmbed n k K x = symmEmbed n k K x := by
  change (permAlgEquiv σ).toAlgHom (symmEmbed n k K x) = symmEmbed n k K x
  rw [← AlgHom.comp_apply]
  suffices h : (permAlgEquiv σ).toAlgHom.comp (symmEmbed n k K) = symmEmbed n k K from
    AlgHom.congr_fun h x
  ext α; rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, symmEmbed_lam, map_sum,
    Finset.sum_congr rfl (fun i _ ↦ permAlgEquiv_eps σ i α)]
  exact Equiv.sum_comp σ (fun i ↦ eps i α)
private def optionCounts {n k : ℕ} (f : Fin k → Option (Fin n)) : Fin n →₀ ℕ :=
  ∑ i : Fin k, Option.elim (f i) 0 (fun α ↦ Finsupp.single α 1)
private theorem optionCounts_apply {n k : ℕ} (f : Fin k → Option (Fin n)) (α : Fin n) :
    optionCounts f α = (Finset.univ.filter fun i : Fin k ↦ f i = some α).card := by
  rw [optionCounts, Finset.card_filter]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
    congr 1; cases f i <;> simp [Finsupp.single_apply, Option.some.injEq, eq_comm]
private theorem sum_optionCounts_le {n k : ℕ} (f : Fin k → Option (Fin n)) :
    (optionCounts f).sum (fun _ e ↦ e) ≤ k := by
  rw [optionCounts, sum_finset_sum_apply _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact (Finset.sum_le_card_nsmul Finset.univ _ 1
    fun i _ ↦ by cases f i <;> simp).trans (by simp)
private def optionFunOfEmbedding {n k : ℕ} (d : Fin n →₀ ℕ)
    (e : (Σ α : Fin n, Fin (d α)) ↪ Fin k) (i : Fin k) : Option (Fin n) :=
  if h : ∃ t, e t = i then some h.choose.1 else none
private theorem optionFunOfEmbedding_eq_some_iff {n k : ℕ} (d : Fin n →₀ ℕ)
    (e : (Σ α : Fin n, Fin (d α)) ↪ Fin k) (i : Fin k) (α : Fin n) :
    optionFunOfEmbedding d e i = some α ↔ ∃ r : Fin (d α), e ⟨α, r⟩ = i := by
  constructor
  · intro h; by_cases hex : ∃ t, e t = i
    · have hval : optionFunOfEmbedding d e i = some hex.choose.1 := by
        rw [optionFunOfEmbedding, dite_eq_left hex]
      rcases hch : hex.choose with ⟨α', r⟩
      have hα : α' = α := Option.some.inj (by simpa [hch] using hval.symm.trans h)
      subst hα; exact ⟨r, hch ▸ hex.choose_spec⟩
    · rw [optionFunOfEmbedding, dite_eq_right hex] at h; simp at h
  · rintro ⟨r, rfl⟩; have hex : ∃ t, e t = e ⟨α, r⟩ := ⟨⟨α, r⟩, rfl⟩
    rw [optionFunOfEmbedding, dite_eq_left hex]
    exact congrArg (some ∘ Sigma.fst) (e.injective hex.choose_spec)
private theorem exists_optionFun_with_counts {n k : ℕ} (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ e ↦ e) ≤ k) : ∃ f : Fin k → Option (Fin n), optionCounts f = d := by
  classical
  let T := Σ α : Fin n, Fin (d α)
  have hcard : Fintype.card T ≤ k := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    exact (Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)).symm.trans_le hd
  let e : T ↪ Fin k := (Fintype.equivFin T).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨optionFunOfEmbedding d e, ?_⟩; ext α; rw [optionCounts_apply]
  have hfilter : (Finset.univ.filter fun i : Fin k ↦ optionFunOfEmbedding d e i = some α) =
      Finset.univ.image (fun r : Fin (d α) ↦ e ⟨α, r⟩) := by
    ext i; simp [optionFunOfEmbedding_eq_some_iff]
  rw [hfilter, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h12; exact eq_of_heq (Sigma.ext_iff.mp (e.injective h12)).2
private theorem sum_eps_pow_eq_factorial_mul_powersetCard {n k : ℕ} {K : Type*} [CommRing K]
    (α : Fin n) : ∀ r : ℕ, (∑ i : Fin k, (eps i α : DefRing n k K)) ^ r =
      (r.factorial : K) • ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
        ∏ i ∈ S, (eps i α : DefRing n k K)
  | 0 => by simp
  | r + 1 => by
    classical
    rw [pow_succ', sum_eps_pow_eq_factorial_mul_powersetCard α r, mul_smul_comm,
      Nat.factorial_succ, Nat.mul_comm (r + 1) r.factorial, Nat.cast_mul, mul_smul]
    simp_rw [Nat.cast_smul_eq_nsmul K]; congr 1; rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, mul_comm (eps _ α : DefRing n k K)]
    have hkill : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
        (∑ j : Fin k, (∏ i ∈ S, (eps i α : DefRing n k K)) * eps j α) =
          ∑ j : Fin k, if j ∉ S then ∏ i ∈ insert j S, (eps i α : DefRing n k K) else 0 :=
      fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hj <;> [rw [← Finset.prod_erase_mul S _ hj, mul_assoc, eps_mul_eps,
          mul_zero]; rw [Finset.prod_insert hj, mul_comm]]
    rw [Finset.sum_congr rfl hkill, Finset.sum_comm]
    have hrhs : (r + 1) • (∑ T ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin k)),
        ∏ i ∈ T, (eps i α : DefRing n k K)) =
        ∑ j : Fin k, ∑ T ∈ (Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin k))).filter
          (fun T ↦ j ∈ T), ∏ i ∈ T, (eps i α : DefRing n k K) := by
      rw [Finset.smul_sum]
      have hconst : ∀ T ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin k)),
          (r + 1) • (∏ i ∈ T, (eps i α : DefRing n k K)) =
            ∑ j : Fin k, if j ∈ T then ∏ i ∈ T, (eps i α : DefRing n k K) else 0 :=
        fun T hT ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          (Finset.mem_powersetCard.mp hT).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
    have hinner : ∀ j : Fin k,
        (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
          if j ∉ S then ∏ i ∈ insert j S, (eps i α : DefRing n k K) else 0) =
          ∑ T ∈ (Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin k))).filter
            (fun T ↦ j ∈ T), ∏ i ∈ T, (eps i α : DefRing n k K) := fun j ↦ by
      have himg : (Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin k))).filter
          (fun T ↦ j ∈ T) = ((Finset.powersetCard r (Finset.univ : Finset (Fin k))).filter
            (fun S ↦ j ∉ S)).image (insert j) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image]; constructor
        · rintro ⟨hcard, hjT⟩
          exact ⟨T.erase j, ⟨by rw [Finset.card_erase_of_mem hjT, hcard, Nat.add_sub_cancel],
            Finset.notMem_erase j T⟩, Finset.insert_erase hjT⟩
        · rintro ⟨S, ⟨hcard, hjS⟩, rfl⟩
          exact ⟨by rw [Finset.card_insert_of_notMem hjS, hcard], Finset.mem_insert_self j S⟩
      rw [himg, Finset.sum_image, ← Finset.sum_filter]
      intro S₁ hS₁ S₂ hS₂ h12; rw [← Finset.erase_insert (Finset.mem_filter.mp hS₁).2, h12,
        Finset.erase_insert (Finset.mem_filter.mp hS₂).2]
    rw [hrhs]; exact Finset.sum_congr rfl fun j _ ↦ hinner j
private def setsToOptionFun {n k : ℕ} (S : Fin n → Finset (Fin k)) (i : Fin k) : Option (Fin n) :=
  if h : ∃ α : Fin n, i ∈ S α then some h.choose else none
private theorem setsToOptionFun_eq_some_iff {n k : ℕ} {S : Fin n → Finset (Fin k)}
    (hdisj : Pairwise (fun α β ↦ Disjoint (S α) (S β))) (i : Fin k) (α : Fin n) :
    setsToOptionFun S i = some α ↔ i ∈ S α := by
  constructor
  · intro h; by_cases hex : ∃ β : Fin n, i ∈ S β
    · have hval : setsToOptionFun S i = some hex.choose := by rw [setsToOptionFun, dite_eq_left hex]
      exact Option.some.inj (hval.symm.trans h) ▸ hex.choose_spec
    · rw [setsToOptionFun, dite_eq_right hex] at h; simp at h
  · intro hi; have hex : ∃ β : Fin n, i ∈ S β := ⟨α, hi⟩
    have hchoose : hex.choose = α :=
      by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hi
    rw [setsToOptionFun, dite_eq_left hex, hchoose]
private theorem symmEmbed_basis_eq {n k : ℕ} {K : Type*} [CommRing K]
    (b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }) :
    symmEmbed n k K (PertRing.basis n k K b) = (∏ α : Fin n, ((b.1 α).factorial : K)) •
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Option (Fin n) ↦ optionCounts f = b.1),
        basis n k K f := by
  classical
  rw [PertRing.basis_eq_prod_lam, map_prod]
  simp_rw [map_pow, symmEmbed_lam, sum_eps_pow_eq_factorial_mul_powersetCard,
    Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  congr 1
  let P : Fin n → Finset (Finset (Fin k)) := fun α ↦
    Finset.powersetCard (b.1 α) (Finset.univ : Finset (Fin k))
  let ePi : (∀ α : Fin n, P α) ≃ Fintype.piFinset P :=
    { toFun := fun S ↦ ⟨fun α ↦ (S α).1, Fintype.mem_piFinset.mpr fun α ↦ (S α).2⟩
      invFun := fun S α ↦ ⟨S.1 α, Fintype.mem_piFinset.mp S.2 α⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpi : (∏ α : Fin n, ∑ S ∈ P α, ∏ i ∈ S, (eps i α : DefRing n k K)) =
      ∑ S ∈ Fintype.piFinset P, ∏ α : Fin n, ∏ i ∈ S α, (eps i α : DefRing n k K) := by
    rw [Finset.prod_congr rfl fun α _ ↦ (Finset.sum_coe_sort (P α) _).symm,
      Fintype.prod_sum fun α (S : P α) ↦ ∏ i ∈ S.1, (eps i α : DefRing n k K),
      ← Finset.sum_coe_sort (Fintype.piFinset P)]
    exact Fintype.sum_equiv ePi _ _ fun _ ↦ rfl
  rw [hpi]
  let Q : (Fin n → Finset (Fin k)) → Prop := fun S ↦ Pairwise (fun α β ↦ Disjoint (S α) (S β))
  rw [← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset P) Q]
  have hzero : (∑ S ∈ (Fintype.piFinset P).filter (fun S ↦ ¬ Q S),
      ∏ α : Fin n, ∏ i ∈ S α, (eps i α : DefRing n k K)) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hnotQ := (Finset.mem_filter.mp hS).2; simp only [Q, Pairwise, not_forall] at hnotQ
    obtain ⟨α, β, hαβ, hnotDisj⟩ := hnotQ
    obtain ⟨i, hiα, hiβ⟩ := Finset.not_disjoint_iff.mp hnotDisj
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
      ← Finset.mul_prod_erase (Finset.univ.erase α) _
        (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩),
      ← Finset.prod_erase_mul (S α) _ hiα, ← Finset.prod_erase_mul (S β) _ hiβ,
      show (∏ x ∈ (S α).erase i, eps x α) * eps i α * ((∏ x ∈ (S β).erase i, eps x β) * eps i β *
          ∏ x ∈ (Finset.univ.erase α).erase β, ∏ j ∈ S x, eps j x) =
        (eps i α * eps i β) * ((∏ x ∈ (S α).erase i, eps x α) *
          (∏ x ∈ (S β).erase i, eps x β) *
          ∏ x ∈ (Finset.univ.erase α).erase β, ∏ j ∈ S x, eps j x) by ring,
      eps_mul_eps, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij' (fun S _ ↦ setsToOptionFun S)
    (fun f _ α ↦ Finset.univ.filter fun i : Fin k ↦ f i = some α) ?_ ?_ ?_ ?_ ?_
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSP, hdisj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ext α
    have hS_eq : S α = Finset.univ.filter (fun i : Fin k ↦ setsToOptionFun S i = some α) := by
      ext i; simp [setsToOptionFun_eq_some_iff hdisj]
    rw [optionCounts_apply, ← hS_eq,
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hSP α)).2]
  · intro f hf; have hfc : optionCounts f = b.1 := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun α ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [← optionCounts_apply, hfc]⟩,
      fun α β hαβ ↦ Finset.disjoint_left.mpr fun i hiα hiβ ↦ hαβ (Option.some.inj
        ((Finset.mem_filter.mp hiα).2.symm.trans (Finset.mem_filter.mp hiβ).2))⟩
  · intro S hS; ext α i; simp [setsToOptionFun_eq_some_iff (Finset.mem_filter.mp hS).2]
  · intro f _
    have hdisj : Pairwise (fun α β : Fin n ↦
        Disjoint (Finset.univ.filter fun i : Fin k ↦ f i = some α)
          (Finset.univ.filter fun i : Fin k ↦ f i = some β)) :=
      fun α β hαβ ↦ Finset.disjoint_left.mpr fun i hiα hiβ ↦ hαβ (Option.some.inj
        ((Finset.mem_filter.mp hiα).2.symm.trans (Finset.mem_filter.mp hiβ).2))
    ext i α; rw [setsToOptionFun_eq_some_iff hdisj i α, Finset.mem_filter]; simp
  · intro S hS; have hdisj := (Finset.mem_filter.mp hS).2; rw [basis_apply]
    have hprod_eq : (∏ i : Fin k, Option.elim (setsToOptionFun S i) (1 : DefRing n k K)
        (fun α ↦ eps i α)) = ∏ i : Fin k, ∏ α : Fin n, if i ∈ S α then eps i α else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by
        by_cases hex : ∃ α : Fin n, i ∈ S α
        · obtain ⟨α, hiα⟩ := hex
          rw [(setsToOptionFun_eq_some_iff hdisj i α).mpr hiα, Option.elim_some,
            Finset.prod_eq_single α
              (fun β _ hβα ↦ ite_eq_right fun h ↦ Finset.disjoint_left.mp (hdisj hβα.symm) hiα h)
              (fun h ↦ absurd (Finset.mem_univ α) h), ite_eq_left hiα]
        · rw [setsToOptionFun, dite_eq_right hex, Option.elim_none, eq_comm]
          exact Finset.prod_eq_one fun α _ ↦ ite_eq_right fun h ↦ hex ⟨α, h⟩
    rw [hprod_eq, Finset.prod_comm]; exact Finset.prod_congr rfl fun α _ ↦ by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
private theorem coeff_symmEmbed {n k : ℕ} {K : Type*} [CommRing K]
    (f : Fin k → Option (Fin n)) (x : PertRing n k K) :
    coeff f (symmEmbed n k K x) = (∏ α : Fin n, (((optionCounts f) α).factorial : K)) *
      PertRing.coeff (optionCounts f) x := by
  classical
  have hx : x = ((PertRing.basis n k K).repr x).sum (fun b c ↦ c • PertRing.basis n k K b) := by
    conv_lhs => rw [← (PertRing.basis n k K).linearCombination_repr x,
      Finsupp.linearCombination_apply]
  have hterm : ∀ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
      coeff f (symmEmbed n k K (PertRing.basis n k K b)) =
        if b.1 = optionCounts f then ∏ α : Fin n, ((b.1 α).factorial : K) else 0 := fun b ↦ by
    rw [symmEmbed_basis_eq, coeff_smul, coeff_sum]
    split_ifs with hb
    · have hsum1 : (∑ g ∈ Finset.univ.filter
          (fun g : Fin k → Option (Fin n) ↦ optionCounts g = b.1), coeff f (basis n k K g)) = 1 :=
        (Finset.sum_eq_single f (fun _ _ hgf ↦ coeff_basis_ne hgf.symm)
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hb.symm⟩) h)).trans
          (coeff_basis_self f)
      rw [hsum1, mul_one]
    · rw [Finset.sum_eq_zero fun g hg ↦
        coeff_basis_ne (fun h ↦ hb (h ▸ (Finset.mem_filter.mp hg).2).symm), mul_zero]
  conv_lhs => rw [hx, Finsupp.sum, map_sum, coeff_sum]
  simp_rw [map_smul, coeff_smul, hterm]
  let b₀ : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } :=
    ⟨optionCounts f, sum_optionCounts_le f⟩
  let term : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } → K := fun b ↦
    ((PertRing.basis n k K).repr x) b *
      if b.1 = optionCounts f then ∏ α : Fin n, ((b.1 α).factorial : K) else 0
  have hsum_eq : (∑ b ∈ ((PertRing.basis n k K).repr x).support, term b) =
      ((PertRing.basis n k K).repr x) b₀ * ∏ α : Fin n, ((b₀.1 α).factorial : K) := by
    by_cases hb₀ : b₀ ∈ ((PertRing.basis n k K).repr x).support
    · have hb₀_val : term b₀ = ((PertRing.basis n k K).repr x) b₀ *
          ∏ α : Fin n, ((b₀.1 α).factorial : K) := by simp [term, b₀]
      rw [← hb₀_val]; refine Finset.sum_eq_single b₀ (fun b _ hb ↦ ?_) (fun h ↦ absurd hb₀ h)
      simp [term, show b.1 ≠ optionCounts f from fun h ↦ hb (Subtype.ext h)]
    · rw [Finsupp.notMem_support_iff.mp hb₀, zero_mul]
      exact Finset.sum_eq_zero fun b hb ↦ by
        simp [term, show b.1 ≠ optionCounts f from
          fun h ↦ hb₀ ((show b = b₀ from Subtype.ext h) ▸ hb)]
  have hcoeff : ((PertRing.basis n k K).repr x) b₀ = PertRing.coeff (optionCounts f) x := by
    rw [PertRing.coeff, dite_eq_left b₀.2]
  change (∑ b ∈ ((PertRing.basis n k K).repr x).support, term b) = _; rw [hsum_eq, hcoeff, mul_comm]
private theorem factorial_prod_mul_inv {n : ℕ} (K : Type*) [CommRing K] [Algebra ℚ K]
    (d : Fin n →₀ ℕ) : algebraMap ℚ K ((∏ α : Fin n, (d α).factorial : ℕ) : ℚ)⁻¹ *
      (∏ α : Fin n, ((d α).factorial : K)) = 1 := by
  let N : ℕ := ∏ α : Fin n, (d α).factorial
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun α _ ↦ Nat.factorial_ne_zero (d α))
  have hN_cast : (∏ α : Fin n, ((d α).factorial : K)) = algebraMap ℚ K (N : ℚ) := by simp [N]
  rw [hN_cast, ← map_mul, inv_mul_cancel₀ hN_ne, map_one]

/-- The symmetrization homomorphism $\mathcal{I}_S : \mathrm{Pert}_{n,k}(\lambda) \to_K
\mathrm{Def}_{n,k}(\epsilon)$ is injective over any commutative $\mathbb{Q}$-algebra. -/
theorem symmEmbed_injective (n k : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    Function.Injective (symmEmbed n k K) := by
  intro x y hxy; rw [← sub_eq_zero]; apply PertRing.ext_coeff; intro d
  rw [show PertRing.coeff d (0 : PertRing n k K) = 0 from by simp [PertRing.coeff]]
  by_cases hd : d.sum (fun _ e ↦ e) ≤ k
  · obtain ⟨f, hf⟩ := exists_optionFun_with_counts d hd
    have hzero : coeff f (symmEmbed n k K (x - y)) = 0 := by
      rw [map_sub, hxy, sub_self, coeff, map_zero, Finsupp.zero_apply]
    rw [coeff_symmEmbed, hf] at hzero
    calc PertRing.coeff d (x - y)
        = (algebraMap ℚ K ((∏ α : Fin n, (d α).factorial : ℕ) : ℚ)⁻¹ *
            (∏ α : Fin n, ((d α).factorial : K))) * PertRing.coeff d (x - y) := by
          rw [factorial_prod_mul_inv K d, one_mul]
      _ = algebraMap ℚ K ((∏ α : Fin n, (d α).factorial : ℕ) : ℚ)⁻¹ *
            ((∏ α : Fin n, ((d α).factorial : K)) * PertRing.coeff d (x - y)) := by rw [mul_assoc]
      _ = 0 := by rw [hzero, mul_zero]
  · rw [PertRing.coeff, dite_eq_right hd]
private theorem exists_perm_of_optionCounts_eq {n k : ℕ} {f g : Fin k → Option (Fin n)}
    (h : optionCounts f = optionCounts g) : ∃ σ : Equiv.Perm (Fin k), f = g ∘ ⇑σ := by
  classical
  have hsome : ∀ α : Fin n, Fintype.card { i : Fin k // f i = some α } =
      Fintype.card { i : Fin k // g i = some α } :=
    fun α ↦ by simp_rw [Fintype.card_subtype, ← optionCounts_apply, h]
  have hnone : Fintype.card { i : Fin k // f i = none } =
      Fintype.card { i : Fin k // g i = none } := by
    have hsum_f : Fintype.card { i : Fin k // f i = none } +
        ∑ α : Fin n, Fintype.card { i : Fin k // f i = some α } = k := by
      have htot := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
      rwa [Fintype.card_sigma, Fintype.sum_option, Fintype.card_fin] at htot
    have hsum_g : Fintype.card { i : Fin k // g i = none } +
        ∑ α : Fin n, Fintype.card { i : Fin k // g i = some α } = k := by
      have htot := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
      rwa [Fintype.card_sigma, Fintype.sum_option, Fintype.card_fin] at htot
    have hsum_some : (∑ α : Fin n, Fintype.card { i : Fin k // f i = some α }) =
        ∑ α : Fin n, Fintype.card { i : Fin k // g i = some α } :=
      Finset.sum_congr rfl fun α _ ↦ hsome α
    omega
  have hfib : ∀ o : Option (Fin n), { i : Fin k // f i = o } ≃ { i : Fin k // g i = o } := by
    rintro (_ | α) <;> [exact Fintype.equivOfCardEq hnone; exact Fintype.equivOfCardEq (hsome α)]
  exact ⟨Equiv.ofFiberEquiv hfib, funext fun i ↦ (Equiv.ofFiberEquiv_map hfib i).symm⟩

/-- The image of `DefRing.symmEmbed n k K` equals the $\mathrm{S}_k$-fixed points of
$\mathrm{Def}_{n,k}(\epsilon)$ over any commutative $\mathbb{Q}$-algebra. -/
theorem range_symmEmbed_eq_invariants (n k : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    Set.range (symmEmbed n k K) = MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefRing n k K) := by
  classical
  ext y; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩ σ; exact perm_symmEmbed σ x
  · let canon : ∀ d : Fin n →₀ ℕ, d.sum (fun _ e ↦ e) ≤ k → (Fin k → Option (Fin n)) :=
      fun d hd ↦ (exists_optionFun_with_counts d hd).choose
    have hcanon : ∀ (d : Fin n →₀ ℕ) (hd : d.sum (fun _ e ↦ e) ≤ k),
        optionCounts (canon d hd) = d := fun d hd ↦ (exists_optionFun_with_counts d hd).choose_spec
    let supportIdx : Finset { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } :=
      Finset.univ.image fun f : Fin k → Option (Fin n) ↦ ⟨optionCounts f, sum_optionCounts_le f⟩
    let x : PertRing n k K := ∑ b ∈ supportIdx, (algebraMap ℚ K
      ((∏ α : Fin n, (b.1 α).factorial : ℕ) : ℚ)⁻¹ * coeff (canon b.1 b.2) y) •
      PertRing.basis n k K b
    refine ⟨x, ext_coeff fun f ↦ ?_⟩; rw [coeff_symmEmbed]
    let b₀ : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } :=
      ⟨optionCounts f, sum_optionCounts_le f⟩
    have hrepr_sum : ∀ (s : Finset { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k })
        (g : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } → PertRing n k K),
        ((PertRing.basis n k K).repr (∑ b ∈ s, g b)) b₀ =
          ∑ b ∈ s, ((PertRing.basis n k K).repr (g b)) b₀ := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, Finsupp.add_apply, ih]
    have hcoeff_x : PertRing.coeff (optionCounts f) x = algebraMap ℚ K
        ((∏ α : Fin n, ((optionCounts f) α).factorial : ℕ) : ℚ)⁻¹ *
          coeff (canon (optionCounts f) (sum_optionCounts_le f)) y := by
      rw [PertRing.coeff, dite_eq_left (sum_optionCounts_le f)]; dsimp only [x]
      rw [hrepr_sum, Finset.sum_eq_single b₀]
      · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro b _ hb; rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hb.symm, smul_eq_mul, mul_zero]
      · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ f)) hnot
    rw [hcoeff_x, ← mul_assoc, mul_comm (∏ α : Fin n, (((optionCounts f) α).factorial : K)),
      factorial_prod_mul_inv K (optionCounts f), one_mul]
    obtain ⟨σ, hσ⟩ :=
      exists_perm_of_optionCounts_eq (hcanon (optionCounts f) (sum_optionCounts_le f))
    rw [hσ, ← coeff_perm, hy σ]
theorem symmEmbedAlgHomRange_eq (n k : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    (symmEmbed n k K).range = FixedPoints.subalgebra K (DefRing n k K) (Equiv.Perm (Fin k)) :=
  SetLike.ext' (range_symmEmbed_eq_invariants n k K)
/-- Canonical isomorphism $\mathrm{Pert}_{n,k}(\lambda) \simeq_K
\mathrm{Def}_{n,k}(\epsilon)^{\mathrm{S}_k}$ over a commutative $\mathbb{Q}$-algebra. -/
@[expose] def pertEquivInvariants (n k : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    PertRing n k K ≃ₐ[K] MulAction.fixedPoints (Equiv.Perm (Fin k)) (DefRing n k K) :=
  AlgEquiv.ofBijective
    { toFun := fun x ↦ ⟨symmEmbed n k K x, fun σ ↦ perm_symmEmbed σ x⟩
      map_one' := Subtype.ext (map_one (symmEmbed n k K))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (symmEmbed n k K) x y)
      map_zero' := Subtype.ext (map_zero (symmEmbed n k K))
      map_add' := fun x y ↦ Subtype.ext (map_add (symmEmbed n k K) x y)
      commutes' := fun r ↦ Subtype.ext ((symmEmbed n k K).commutes r) }
    ⟨fun _ _ h ↦ symmEmbed_injective n k K (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := (range_symmEmbed_eq_invariants n k K).symm ▸ hy; exact ⟨x, rfl⟩⟩
@[simp] theorem pertEquivInvariants_apply (n k : ℕ) (K : Type*) [CommRing K] [Algebra ℚ K]
    (x : PertRing n k K) :
    (pertEquivInvariants n k K x : DefRing n k K) = symmEmbed n k K x := rfl
end DefRing
end Papers.arxiv_2504_12479
