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

public import Papers.arxiv_2504_12479.PertDefRings
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraTower

/-!
# Perturbative Beta Fields (`arXiv:2504.12479v1`)

This module formalizes Section 3.1 of Maksim Gritskov and Andrey Losev, *Perturbations vs.
Deformations* (`arXiv:2504.12479v1`): augmentation-preserving endomorphisms of
$\mathrm{Pert}_{n,k}(\lambda)$, coordinate-wise differentiation at $t = 0$, the general
$g_0$-derivation Leibniz law, the perturbative $\beta_g$-field, and its invariant-subvariety
obstruction theorems.

## Main declarations

- **Perturbative ring helpers**: `instFinitePertIndex`, `PertRing.coeff_zero`,
  `PertRing.coeff_sum`, `PertRing.coeff_eq_basis_repr`, `PertRing.adjoin_range_lam_eq_top`,
  `PertRing.prod_lam_eq_zero_of_le`, `PertRing.aug_eq_coeff_zero`,
  `PertRing.prod_eq_zero_of_aug_eq_zero`.
- **Augmentation-preserving endomorphisms**: `pertEndoOfCoeffs`, `pertEndoOfCoeffs_lam`,
  `aug_comp_pertEndoOfCoeffs`, `exists_pertEndoOfCoeffs_eq`.
- **Coordinate differentiation & Beta field**: `linearDerivAtZero`, `algHomDerivAtZero`,
  `algHomDerivAtZero_mul`, `derivationOfAlgHomFamily`, `betaField`, `betaField_apply`,
  `betaField_pertEndoOfCoeffs_lam`, `betaField_eq_zero_of_fixed`,
  `betaField_eq_zero_of_eq_id`, `exists_ne_id_of_betaField_ne_zero`,
  `betaField_mem_ideal_of_invariant`, `pertChartTransfer`, `pertChartTransfer_comp`,
  `no_pointwise_invariant_subvariety_of_betaField_ne_zero`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 3.1 (lines 216–225),
  including eq. (220), eq. (222), and the invariant-subvariety obstruction (line 224).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2504_12479

/-! ### Section 1: Perturbative Ring API Helpers -/

/-- Finiteness of the monomial basis index set `{ d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }`
of $\mathrm{Pert}_{n,k}(\lambda)$. -/
scoped instance instFinitePertIndex (n k : ℕ) :
    Finite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } :=
  Finite.of_injective
    (fun d (α : Fin n) ↦ ⟨d.1 α, Nat.lt_succ_of_le
      (((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)).trans_eq
        (Finsupp.sum_fintype d.1 (fun _ e ↦ e) (fun _ ↦ rfl)).symm).trans d.2)⟩)
    (fun _ _ h ↦ Subtype.ext (Finsupp.ext fun α ↦ congrArg Fin.val (congrFun h α)))

private theorem finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

@[simp]
theorem PertRing.coeff_zero (n k : ℕ) (K : Type*) [CommRing K] (d : Fin n →₀ ℕ) :
    PertRing.coeff d (0 : PertRing n k K) = 0 := by
  simpa using PertRing.coeff_smul d (0 : K) (0 : PertRing n k K)

/-- Linearity of `PertRing.coeff d` over finite sums. -/
theorem PertRing.coeff_sum {n k : ℕ} {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (d : Fin n →₀ ℕ) (x : ι → PertRing n k K) :
    PertRing.coeff d (∑ i ∈ s, x i) = ∑ i ∈ s, PertRing.coeff d (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PertRing.coeff_add, ih]

/-- Agreement of `PertRing.coeff b.1 x` with the basis coordinate
`(PertRing.basis n k K).repr x b`. -/
theorem PertRing.coeff_eq_basis_repr {n k : ℕ} {K : Type*} [CommRing K]
    (b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }) (x : PertRing n k K) :
    PertRing.coeff b.1 x = (PertRing.basis n k K).repr x b := by
  classical
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  conv_lhs => rw [← (PertRing.basis n k K).sum_repr x]
  rw [PertRing.coeff_sum, Finset.sum_eq_single b]
  · rw [PertRing.coeff_smul, PertRing.coeff_basis_self, mul_one]
  · intro c _ hcb
    rw [PertRing.coeff_smul, PertRing.coeff_basis_ne (fun h ↦ hcb (Subtype.ext h.symm)), mul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- The generators $\lambda^0, \dots, \lambda^{n-1}$ generate $\mathrm{Pert}_{n,k}(\lambda)$ as a
$K$-algebra. -/
theorem PertRing.adjoin_range_lam_eq_top (n k : ℕ) (K : Type*) [CommRing K] :
    Algebra.adjoin K (Set.range (PertRing.lam : Fin n → PertRing n k K)) = ⊤ := by
  classical
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  refine top_unique fun x _ ↦ ?_
  rw [← (PertRing.basis n k K).sum_repr x]
  refine Subalgebra.sum_mem _ fun b _ ↦ Subalgebra.smul_mem _ ?_ _
  rw [PertRing.basis_eq_prod_lam]
  exact Subalgebra.prod_mem _ fun α _ ↦
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self α)) _

/-- Every $m$-fold product of generators $\lambda^{f(0)} \cdots \lambda^{f(m-1)}$ vanishes in
$\mathrm{Pert}_{n,k}(\lambda)$ whenever $k + 1 \le m$. -/
theorem PertRing.prod_lam_eq_zero_of_le {n k m : ℕ} {K : Type*} [CommRing K]
    (hm : k + 1 ≤ m) (f : Fin m → Fin n) :
    (∏ j : Fin m, (PertRing.lam (f j) : PertRing n k K)) = 0 := by
  classical
  let s : Finset (Fin m) := Finset.univ.image (Fin.castLE hm)
  rw [← Finset.prod_sdiff (Finset.subset_univ s),
    Finset.prod_image (fun i _ j _ hij ↦ Fin.castLE_injective hm hij),
    PertRing.prod_lam_eq_zero, mul_zero]

private def tupleCounts {n m : ℕ} (f : Fin m → Fin n) : Fin n →₀ ℕ :=
  ∑ j : Fin m, Finsupp.single (f j) 1

private theorem tupleCounts_apply {n m : ℕ} (f : Fin m → Fin n) (α : Fin n) :
    tupleCounts f α = (Finset.univ.filter fun j : Fin m ↦ f j = α).card := by
  rw [tupleCounts, finsupp_sum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.single_apply, eq_comm]

private theorem sum_tupleCounts {n m : ℕ} (f : Fin m → Fin n) :
    (tupleCounts f).sum (fun _ e ↦ e) = m := by
  have h : ∀ s : Finset (Fin m),
      (∑ j ∈ s, Finsupp.single (f j) 1).sum (fun _ e ↦ e) = s.card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index (by simp), ih, Finset.card_insert_of_notMem hj, add_comm]
  exact (h Finset.univ).trans (Finset.card_fin m)

private theorem tupleCounts_comp_perm {n m : ℕ} (f : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    tupleCounts (f ∘ ⇑σ) = tupleCounts f :=
  Equiv.sum_comp σ (fun j ↦ Finsupp.single (f j) 1)

private theorem prod_pow_tupleCounts {n m : ℕ} {M : Type*} [CommMonoid M]
    (g : Fin n → M) (f : Fin m → Fin n) :
    (∏ α : Fin n, g α ^ (tupleCounts f α)) = ∏ j : Fin m, g (f j) := by
  classical
  have h : ∀ s : Finset (Fin m),
      (∏ α : Fin n, g α ^ ((∑ j ∈ s, Finsupp.single (f j) 1 : Fin n →₀ ℕ) α)) =
        ∏ j ∈ s, g (f j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ← ih]
      have hs : (∏ α : Fin n, g α ^ (Finsupp.single (f j) 1 α)) = g (f j) := by
        rw [Finset.prod_eq_single (f j)] <;> simp +contextual
      rw [← hs, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ ↦ by rw [Finsupp.add_apply, pow_add]
  exact h Finset.univ

private theorem exists_tuple_of_sum_eq {n : ℕ} :
    ∀ (m : ℕ) (d : Fin n →₀ ℕ), d.sum (fun _ e ↦ e) = m →
      ∃ f : Fin m → Fin n, tupleCounts f = d
  | 0, d, hd => by
    refine ⟨Fin.elim0, Finsupp.ext fun α ↦ ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
    have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)).trans_eq hd
    simp [tupleCounts, Nat.eq_zero_of_le_zero hle]
  | m + 1, d, hd => by
    classical
    obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp (fun h : d = 0 ↦ by subst h; simp at hd)
    let d₁ : Fin n →₀ ℕ := d - Finsupp.single α 1
    have hd_eq : d = d₁ + Finsupp.single α 1 := by
      ext β; simp only [d₁, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hβα
      · subst hβα; have := Nat.pos_of_ne_zero hα; omega
      · omega
    have hsum_d₁ : d₁.sum (fun _ e ↦ e) = m := by
      have hsum := congrArg (fun x : Fin n →₀ ℕ ↦ x.sum (fun _ e ↦ e)) hd_eq
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index (by simp)] at hsum
      omega
    obtain ⟨f₁, hf₁⟩ := exists_tuple_of_sum_eq m d₁ hsum_d₁
    refine ⟨Fin.cons α f₁, ?_⟩
    rw [tupleCounts, Fin.sum_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]; rw [← tupleCounts, hf₁, hd_eq, add_comm]

/-- The augmentation `PertRing.aug x` equals the degree-`0` coefficient `PertRing.coeff 0 x`. -/
theorem PertRing.aug_eq_coeff_zero {n k : ℕ} {K : Type*} [CommRing K] (x : PertRing n k K) :
    PertRing.aug x = PertRing.coeff 0 x := by
  classical
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  let b₀ : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } := ⟨0, by simp⟩
  conv_lhs => rw [← (PertRing.basis n k K).sum_repr x]
  rw [map_sum]; simp_rw [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single b₀]
  · have hb₀ : PertRing.basis n k K b₀ = 1 := by rw [PertRing.basis_eq_prod_lam]; simp [b₀]
    rw [hb₀, map_one, mul_one, ← PertRing.coeff_eq_basis_repr b₀ x]
  · intro b _ hb
    obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp (fun h ↦ hb (Subtype.ext h))
    rw [PertRing.basis_eq_prod_lam, map_prod,
      Finset.prod_eq_zero (Finset.mem_univ α) (by rw [map_pow, PertRing.aug_lam, zero_pow hα]),
      mul_zero]
  · intro hb₀; exact absurd (Finset.mem_univ b₀) hb₀

/-- Any $(k+1)$-fold product of elements in the augmentation ideal of $\mathrm{Pert}_{n,k}(\lambda)$
vanishes. -/
theorem PertRing.prod_eq_zero_of_aug_eq_zero {n k : ℕ} {K : Type*} [CommRing K]
    {x : Fin (k + 1) → PertRing n k K} (hx : ∀ i, PertRing.aug (x i) = 0) :
    (∏ i : Fin (k + 1), x i) = 0 := by
  classical
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  let P : Finset { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } :=
    Finset.univ.filter fun b ↦ b.1 ≠ 0
  have hx_sum : ∀ i : Fin (k + 1),
      x i = ∑ b ∈ P, (PertRing.basis n k K).repr (x i) b • PertRing.basis n k K b := fun i ↦ by
    conv_lhs => rw [← (PertRing.basis n k K).sum_repr (x i)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦ b.1 ≠ 0)]
    have h0 : (∑ b ∈ Finset.univ.filter (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦
        ¬ b.1 ≠ 0), (PertRing.basis n k K).repr (x i) b • PertRing.basis n k K b) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hb0 : b.1 = 0 := not_not.mp (Finset.mem_filter.mp hb).2
        have hr : (PertRing.basis n k K).repr (x i) b = 0 := by
          rw [← PertRing.coeff_eq_basis_repr b (x i), hb0, ← PertRing.aug_eq_coeff_zero, hx i]
        rw [hr, zero_smul]
    rw [h0, add_zero]
  rw [Finset.prod_congr rfl (fun i _ ↦ hx_sum i), Finset.prod_sum]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  let bi : Fin (k + 1) → { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } :=
    fun i ↦ B i (Finset.mem_univ i)
  rw [Finset.prod_attach Finset.univ (fun i ↦
    (PertRing.basis n k K).repr (x i) (bi i) • PertRing.basis n k K (bi i))]
  have hdeg_ge1 : ∀ i : Fin (k + 1), 1 ≤ (bi i).1.sum (fun _ e ↦ e) := fun i ↦ by
    obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp
      (Finset.mem_filter.mp ((Finset.mem_pi.mp hB) i (Finset.mem_univ i))).2
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hα)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α))
  let dSum : Fin n →₀ ℕ := ∑ i : Fin (k + 1), (bi i).1
  have hdSum_ge : k + 1 ≤ dSum.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp_rw [dSum, finsupp_sum_apply]
    have h1 : (∑ _i : Fin (k + 1), 1) = k + 1 := by simp
    rw [Finset.sum_comm]; conv_lhs => rw [← h1]
    exact Finset.sum_le_sum fun i _ ↦ (hdeg_ge1 i).trans_eq
      (Finsupp.sum_fintype (bi i).1 (fun _ e ↦ e) (fun _ ↦ rfl))
  obtain ⟨f, hf⟩ := exists_tuple_of_sum_eq (dSum.sum (fun _ e ↦ e)) dSum rfl
  have hprod_basis : (∏ i : Fin (k + 1), PertRing.basis n k K (bi i)) =
      ∏ j : Fin (dSum.sum (fun _ e ↦ e)), PertRing.lam (f j) := by
    simp_rw [PertRing.basis_eq_prod_lam]; rw [Finset.prod_comm]
    have hpow : ∀ α : Fin n, (∏ i : Fin (k + 1), (PertRing.lam α : PertRing n k K) ^ (bi i).1 α) =
          (PertRing.lam α : PertRing n k K) ^ (tupleCounts f α) := fun α ↦ by
      dsimp only [dSum]; rw [hf, finsupp_sum_apply, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [hpow, prod_pow_tupleCounts]
  have hprod_smul : (∏ i : Fin (k + 1),
      (PertRing.basis n k K).repr (x i) (bi i) • PertRing.basis n k K (bi i)) =
      (∏ i : Fin (k + 1), (PertRing.basis n k K).repr (x i) (bi i)) •
        ∏ i : Fin (k + 1), PertRing.basis n k K (bi i) := by
    simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  rw [hprod_smul, hprod_basis, PertRing.prod_lam_eq_zero_of_le hdSum_ge f, smul_zero]

/-! ### Section 2: Augmentation-Preserving Endomorphisms of `PertRing` -/

/-- Construct an augmentation-preserving $K$-algebra endomorphism of $\mathrm{Pert}_{n,k}(\lambda)$
from degree-wise coefficients $c_m^\alpha(f)$ for $1 \le m \le k$. -/
def pertEndoOfCoeffs (n k : ℕ) (K : Type*) [CommRing K]
    (c : ∀ m : ℕ, Fin n → (Fin m → Fin n) → K) : PertRing n k K →ₐ[K] PertRing n k K :=
  PertRing.lift
    (fun α ↦ ∑ m ∈ Finset.Icc 1 k, ∑ f : Fin m → Fin n,
      c m α f • ∏ j : Fin m, PertRing.lam (f j))
    (fun g ↦ PertRing.prod_eq_zero_of_aug_eq_zero fun i ↦ by
      rw [map_sum]; refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [map_sum]; exact Finset.sum_eq_zero fun f _ ↦ by
        rw [map_smul, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm1⟩) (by simp),
          smul_zero])

@[simp]
theorem pertEndoOfCoeffs_lam (n k : ℕ) (K : Type*) [CommRing K]
    (c : ∀ m : ℕ, Fin n → (Fin m → Fin n) → K) (α : Fin n) :
    pertEndoOfCoeffs n k K c (PertRing.lam α) =
      ∑ m ∈ Finset.Icc 1 k, ∑ f : Fin m → Fin n,
        c m α f • ∏ j : Fin m, PertRing.lam (f j) :=
  PertRing.lift_lam _ _ α

@[simp]
theorem aug_comp_pertEndoOfCoeffs (n k : ℕ) (K : Type*) [CommRing K]
    (c : ∀ m : ℕ, Fin n → (Fin m → Fin n) → K) :
    PertRing.aug.comp (pertEndoOfCoeffs n k K c) = PertRing.aug := by
  ext α; rw [AlgHom.comp_apply, pertEndoOfCoeffs_lam, PertRing.aug_lam, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [map_sum]; exact Finset.sum_eq_zero fun f _ ↦ by
    rw [map_smul, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm1⟩) (by simp), smul_zero]

private theorem card_fiber_tupleCounts {n : ℕ} :
    ∀ (m : ℕ) (d : Fin n →₀ ℕ), d.sum (fun _ e ↦ e) = m →
      (∏ γ : Fin n, (d γ).factorial) *
        Fintype.card { f : Fin m → Fin n // tupleCounts f = d } = m.factorial
  | 0, d, hd => by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
    have hd0 : ∀ γ : Fin n, d γ = 0 := fun γ ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ γ)).trans_eq hd)
    have hprod : (∏ γ : Fin n, (d γ).factorial) = 1 :=
      Finset.prod_eq_one fun γ _ ↦ by simp [hd0 γ]
    have hcard : Fintype.card { f : Fin 0 → Fin n // tupleCounts f = d } = 1 :=
      Fintype.card_eq_one_iff.mpr
        ⟨⟨Fin.elim0, Finsupp.ext fun γ ↦ by simp [tupleCounts, hd0 γ]⟩,
          fun f ↦ Subtype.ext (funext fun j ↦ j.elim0)⟩
    rw [hprod, hcard, mul_one, Nat.factorial_zero]
  | m + 1, d, hd => by
    classical
    let S := { f : Fin (m + 1) → Fin n // tupleCounts f = d }
    let Fiber : Fin n → Type _ :=
      fun α ↦ { f : Fin (m + 1) → Fin n // tupleCounts f = d ∧ f 0 = α }
    let eSig : S ≃ Σ α : Fin n, Fiber α :=
      { toFun := fun f ↦ ⟨f.1 0, ⟨f.1, f.2, rfl⟩⟩
        invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨α, ⟨f, hf, h0⟩⟩ ↦ by subst h0; rfl }
    have hcard_sig : Fintype.card S = ∑ α : Fin n, Fintype.card (Fiber α) := by
      rw [Fintype.card_congr eSig, Fintype.card_sigma]
    have hterm : ∀ α : Fin n,
        (∏ γ : Fin n, (d γ).factorial) * Fintype.card (Fiber α) = d α * m.factorial := by
      intro α
      by_cases hα : d α = 0
      · have hemp : IsEmpty (Fiber α) := ⟨fun ⟨f, hfd, hf0⟩ ↦ by
          have h1 : 1 ≤ tupleCounts f α := by
            rw [tupleCounts_apply]
            exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hf0⟩⟩
          rw [hfd, hα] at h1; omega⟩
        rw [Fintype.card_eq_zero, mul_zero, hα, zero_mul]
      · let d' : Fin n →₀ ℕ := d - Finsupp.single α 1
        have hd_eq : d = d' + Finsupp.single α 1 := by
          ext γ; simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hγα
          · subst hγα; have := Nat.pos_of_ne_zero hα; omega
          · omega
        have hsum_d' : d'.sum (fun _ e ↦ e) = m := by
          have hsum := congrArg (fun x : Fin n →₀ ℕ ↦ x.sum (fun _ e ↦ e)) hd_eq
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index (by simp)] at hsum
          omega
        have hcons : ∀ g : Fin m → Fin n,
            tupleCounts (Fin.cons α g) = tupleCounts g + Finsupp.single α 1 := fun g ↦ by
          rw [tupleCounts, Fin.sum_univ_succ, Fin.cons_zero]
          simp_rw [Fin.cons_succ]; rw [← tupleCounts, add_comm]
        let eFib : Fiber α ≃ { g : Fin m → Fin n // tupleCounts g = d' } :=
          { toFun := fun ⟨f, hfd, hf0⟩ ↦ ⟨Fin.tail f, by
              have hc : Fin.cons α (Fin.tail f) = f := by
                have h := Fin.cons_self_tail f; rwa [hf0] at h
              exact add_right_cancel ((hcons (Fin.tail f)).symm.trans (by rw [hc, hfd, hd_eq]))⟩
            invFun := fun ⟨g, hgd'⟩ ↦ ⟨Fin.cons α g, by rw [hcons, hgd', ← hd_eq], by simp⟩
            left_inv := fun ⟨f, _, hf0⟩ ↦ Subtype.ext (by
              have h := Fin.cons_self_tail f; rwa [hf0] at h)
            right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by ext j; simp) }
        have hih := card_fiber_tupleCounts m d' hsum_d'
        have hprod_eq : (∏ γ : Fin n, (d γ).factorial) = d α * ∏ γ : Fin n, (d' γ).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
          have hd'α : d' α = d α - 1 := by simp [d']
          rw [show (d α).factorial = d α * (d' α).factorial from
            hd'α.symm ▸ (Nat.mul_factorial_pred hα).symm, mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun γ hγ ↦ by
            simp [d', (Finset.mem_erase.mp hγ).1.symm]
        rw [Fintype.card_congr eFib, hprod_eq, mul_assoc, hih]
    rw [hcard_sig, Finset.mul_sum, Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.sum_mul,
      ← Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl), hd, Nat.factorial_succ]

/-- Completeness of `pertEndoOfCoeffs` over any commutative $\mathbb{Q}$-algebra `K`, with
symmetric coefficients $c_m^\alpha(f \circ \sigma) = c_m^\alpha(f)$. -/
theorem exists_pertEndoOfCoeffs_eq {n k : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (g : PertRing n k K →ₐ[K] PertRing n k K) (hg : PertRing.aug.comp g = PertRing.aug) :
    ∃ c : ∀ m : ℕ, Fin n → (Fin m → Fin n) → K,
      (∀ m α f (σ : Equiv.Perm (Fin m)), c m α (f ∘ ⇑σ) = c m α f) ∧
        pertEndoOfCoeffs n k K c = g := by
  classical
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  let c : ∀ m : ℕ, Fin n → (Fin m → Fin n) → K := fun m α f ↦
    algebraMap ℚ K (((∏ γ : Fin n, (tupleCounts f γ).factorial : ℕ) : ℚ) / (m.factorial : ℚ)) *
      PertRing.coeff (tupleCounts f) (g (PertRing.lam α))
  refine ⟨c, fun m α f σ ↦ ?_, PertRing.algHom_ext fun α ↦ ?_⟩
  · simp [c, tupleCounts_comp_perm]
  · rw [pertEndoOfCoeffs_lam]
    have hinner : ∀ m ∈ Finset.Icc 1 k,
        (∑ f : Fin m → Fin n, c m α f • ∏ j : Fin m, (PertRing.lam (f j) : PertRing n k K)) =
          ∑ b ∈ Finset.univ.filter (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦
            b.1.sum (fun _ e ↦ e) = m),
            PertRing.coeff b.1 (g (PertRing.lam α)) • PertRing.basis n k K b := by
      intro m hm
      have hm_le : m ≤ k := (Finset.mem_Icc.mp hm).2
      let S := Finset.univ.filter (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦
        b.1.sum (fun _ e ↦ e) = m)
      have hfib : (∑ f : Fin m → Fin n,
          c m α f • ∏ j : Fin m, (PertRing.lam (f j) : PertRing n k K)) =
          ∑ b ∈ S, ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin n ↦ tupleCounts f = b.1),
            c m α f • ∏ j : Fin m, (PertRing.lam (f j) : PertRing n k K) := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr (Finset.ext fun f ↦ ?_) fun _ _ ↦ rfl
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, S]
          exact ⟨⟨tupleCounts f, (sum_tupleCounts f).symm ▸ hm_le⟩, sum_tupleCounts f, rfl⟩
        · intro b₁ _ b₂ _ hne
          exact Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦
            hne (Subtype.ext ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2))
      rw [hfib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_sum : b.1.sum (fun _ e ↦ e) = m := (Finset.mem_filter.mp hb).2
      have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin m → Fin n ↦ tupleCounts f = b.1),
          c m α f • ∏ j : Fin m, (PertRing.lam (f j) : PertRing n k K) =
            (algebraMap ℚ K
              (((∏ γ : Fin n, (b.1 γ).factorial : ℕ) : ℚ) / (m.factorial : ℚ)) *
              PertRing.coeff b.1 (g (PertRing.lam α))) • PertRing.basis n k K b := by
        intro f hf
        have hfb : tupleCounts f = b.1 := (Finset.mem_filter.mp hf).2
        rw [PertRing.basis_eq_prod_lam, ← prod_pow_tupleCounts, hfb]; simp [c, hfb]
      have hcard : (Finset.univ.filter (fun f : Fin m → Fin n ↦ tupleCounts f = b.1)).card =
          Fintype.card { f : Fin m → Fin n // tupleCounts f = b.1 } :=
        (Fintype.card_subtype _).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard,
        ← Nat.cast_smul_eq_nsmul K, smul_smul, ← mul_assoc]
      have hrat : ((Fintype.card { f : Fin m → Fin n // tupleCounts f = b.1 } : ℕ) : K) *
          algebraMap ℚ K (((∏ γ : Fin n, (b.1 γ).factorial : ℕ) : ℚ) / (m.factorial : ℚ)) = 1 := by
        have hnat := card_fiber_tupleCounts m b.1 hb_sum
        have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hq : ((Fintype.card { f : Fin m → Fin n // tupleCounts f = b.1 } : ℕ) : ℚ) *
            (((∏ γ : Fin n, (b.1 γ).factorial : ℕ) : ℚ) / (m.factorial : ℚ)) = 1 := by
          rw [← mul_div_assoc, ← Nat.cast_mul, mul_comm, hnat, div_self hm_ne]
        rw [← map_natCast (algebraMap ℚ K), ← map_mul, hq, map_one]
      rw [hrat, one_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
    · have hpart : (Finset.Icc 1 k).biUnion (fun m ↦
          Finset.univ.filter (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦
            b.1.sum (fun _ e ↦ e) = m)) =
          Finset.univ.filter (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦
            1 ≤ b.1.sum (fun _ e ↦ e)) := by
        ext b
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨m, ⟨hm1, _⟩, hbm⟩ ↦ hbm ▸ hm1, fun hb1 ↦ ⟨_, ⟨hb1, b.2⟩, rfl⟩⟩
      rw [hpart]
      have hsum_all := (PertRing.basis n k K).sum_repr (g (PertRing.lam α))
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦ 1 ≤ b.1.sum (fun _ e ↦ e))]
        at hsum_all
      have hzero_deg0 : (∑ b ∈ Finset.univ.filter
          (fun b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k } ↦ ¬ 1 ≤ b.1.sum (fun _ e ↦ e)),
          (PertRing.basis n k K).repr (g (PertRing.lam α)) b • PertRing.basis n k K b) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have hdeg0 : b.1.sum (fun _ e ↦ e) = 0 := by have := (Finset.mem_filter.mp hb).2; omega
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg0
          have hb0 : b.1 = 0 := Finsupp.ext fun γ ↦ Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ γ)).trans_eq hdeg0)
          have hc0 : (PertRing.basis n k K).repr (g (PertRing.lam α)) b = 0 := by
            rw [← PertRing.coeff_eq_basis_repr b, hb0, ← PertRing.aug_eq_coeff_zero,
              ← AlgHom.comp_apply, hg, PertRing.aug_lam]
          rw [hc0, zero_smul]
      rw [hzero_deg0, add_zero] at hsum_all
      exact (Finset.sum_congr rfl fun b _ ↦ by rw [PertRing.coeff_eq_basis_repr b]).trans hsum_all
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
        hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)

/-! ### Section 3: Coordinate Differentiation, $g_0$-Derivation Leibniz Law & Beta Field -/

/-- Derivative at `t = 0` of a curve `u : K → E` in a finite-dimensional $K$-module `E`,
computed componentwise in a finite $K$-basis `B`. -/
def linearDerivAtZero {K E ι : Type*} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
    (B : Module.Basis ι K E) [Finite ι] (u : K → E) : E :=
  let := Fintype.ofFinite ι
  ∑ i : ι, deriv (fun t ↦ B.repr (u t) i) 0 • B i

/-- Differentiability at `0` of coordinate curves of a finite linear combination. -/
theorem differentiableAt_basis_repr_sum {K E ι κ : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] (B : Module.Basis ι K E) (s : Finset κ)
    {a : κ → K → K} (ha : ∀ j ∈ s, DifferentiableAt K (a j) 0) (v : κ → E) (i : ι) :
    DifferentiableAt K (fun t ↦ B.repr (∑ j ∈ s, a j t • v j) i) 0 := by
  have hfun : (fun t ↦ B.repr (∑ j ∈ s, a j t • v j) i) =
      fun t ↦ ∑ j ∈ s, a j t * B.repr (v j) i := funext fun t ↦ by simp [map_sum]
  rw [hfun]; exact DifferentiableAt.fun_sum fun j hj ↦ (ha j hj).mul_const _

@[simp]
theorem linearDerivAtZero_const {K E ι : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] (B : Module.Basis ι K E) [Finite ι] (v : E) :
    linearDerivAtZero B (fun _ ↦ v) = 0 := by
  let := Fintype.ofFinite ι; simp [linearDerivAtZero]

/-- Additivity of `linearDerivAtZero`. -/
theorem linearDerivAtZero_add {K E ι : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] (B : Module.Basis ι K E) [Finite ι] {u v : K → E}
    (hu : ∀ i, DifferentiableAt K (fun t ↦ B.repr (u t) i) 0)
    (hv : ∀ i, DifferentiableAt K (fun t ↦ B.repr (v t) i) 0) :
    linearDerivAtZero B (fun t ↦ u t + v t) = linearDerivAtZero B u + linearDerivAtZero B v := by
  let := Fintype.ofFinite ι
  simp only [linearDerivAtZero, map_add, Finsupp.add_apply, deriv_fun_add (hu _) (hv _), add_smul,
    Finset.sum_add_distrib]

/-- Scalar-curve rule for `linearDerivAtZero`. -/
theorem linearDerivAtZero_smul_const {K E ι : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] (B : Module.Basis ι K E) [Finite ι] {a : K → K}
    (ha : DifferentiableAt K a 0) (v : E) :
    linearDerivAtZero B (fun t ↦ a t • v) = deriv a 0 • v := by
  let := Fintype.ofFinite ι; dsimp only [linearDerivAtZero]
  have hcoord : ∀ i : ι, (fun t ↦ B.repr (a t • v) i) = fun t ↦ a t * B.repr v i :=
    fun i ↦ funext fun t ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hderiv : ∀ i : ι, deriv (fun t ↦ B.repr (a t • v) i) 0 = deriv a 0 * B.repr v i :=
    fun i ↦ by rw [hcoord i, deriv_mul_const ha _]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hderiv i, mul_smul], ← Finset.smul_sum, B.sum_repr]

/-- Constant-scalar homogeneity of `linearDerivAtZero`. -/
theorem linearDerivAtZero_const_smul {K E ι : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] (B : Module.Basis ι K E) [Finite ι] (c : K) {u : K → E}
    (hu : ∀ i, DifferentiableAt K (fun t ↦ B.repr (u t) i) 0) :
    linearDerivAtZero B (fun t ↦ c • u t) = c • linearDerivAtZero B u := by
  let := Fintype.ofFinite ι; dsimp only [linearDerivAtZero]
  have hcoord : ∀ i : ι, (fun t ↦ B.repr (c • u t) i) = fun t ↦ c * B.repr (u t) i :=
    fun i ↦ funext fun t ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hderiv : ∀ i : ι,
      deriv (fun t ↦ B.repr (c • u t) i) 0 = c * deriv (fun t ↦ B.repr (u t) i) 0 :=
    fun i ↦ by rw [hcoord i, deriv_const_mul c (hu i)]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hderiv i, mul_smul], ← Finset.smul_sum]

/-- Finite-sum rule for `linearDerivAtZero`. -/
theorem linearDerivAtZero_sum {K E ι κ : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] (B : Module.Basis ι K E) [Finite ι] (s : Finset κ)
    {u : κ → K → E} (hu : ∀ j ∈ s, ∀ i, DifferentiableAt K (fun t ↦ B.repr (u j t) i) 0) :
    linearDerivAtZero B (fun t ↦ ∑ j ∈ s, u j t) = ∑ j ∈ s, linearDerivAtZero B (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [linearDerivAtZero_add B (hu a (Finset.mem_insert_self a s)) fun i ↦ by
      have hfun : (fun t ↦ B.repr (∑ x ∈ s, u x t) i) = fun t ↦ ∑ x ∈ s, B.repr (u x t) i :=
        funext fun t ↦ by simp [map_sum]
      rw [hfun]; exact DifferentiableAt.fun_sum fun j hj ↦ hu j (Finset.mem_insert_of_mem hj) i,
      ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))]

/-- Linear-combination rule for `linearDerivAtZero`. -/
theorem linearDerivAtZero_sum_smul {K E ι κ : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] (B : Module.Basis ι K E) [Finite ι] (s : Finset κ)
    {a : κ → K → K} (ha : ∀ j ∈ s, DifferentiableAt K (a j) 0) (v : κ → E) :
    linearDerivAtZero B (fun t ↦ ∑ j ∈ s, a j t • v j) = ∑ j ∈ s, deriv (a j) 0 • v j := by
  rw [linearDerivAtZero_sum B s fun j hj i ↦ by
    have hfun : (fun t ↦ B.repr (a j t • v j) i) = fun t ↦ a j t * B.repr (v j) i :=
      funext fun t ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hfun]; exact (ha j hj).mul_const _]
  exact Finset.sum_congr rfl fun j hj ↦ linearDerivAtZero_smul_const B (ha j hj) (v j)

/-- Commutation of `linearDerivAtZero` with $K$-linear maps. -/
theorem linearDerivAtZero_comp_linearMap {K E F ι κ : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (B_E : Module.Basis ι K E) (B_F : Module.Basis κ K F) [Finite ι] [Finite κ]
    (L : E →ₗ[K] F) {u : K → E} (hu : ∀ i, DifferentiableAt K (fun t ↦ B_E.repr (u t) i) 0) :
    linearDerivAtZero B_F (fun t ↦ L (u t)) = L (linearDerivAtZero B_E u) := by
  let := Fintype.ofFinite ι; let := Fintype.ofFinite κ
  have hrep : ∀ t : K, L (u t) = ∑ i : ι, B_E.repr (u t) i • L (B_E i) := fun t ↦ by
    conv_lhs => rw [← B_E.sum_repr (u t), map_sum]
    simp_rw [map_smul]
  simp_rw [hrep]
  rw [linearDerivAtZero_sum_smul B_F Finset.univ (fun i _ ↦ hu i) (fun i ↦ L (B_E i)),
    linearDerivAtZero, map_sum]
  simp_rw [map_smul]

/-- Agreement of `deriv u 0` with `linearDerivAtZero B u` in any normed space over `K`. -/
theorem deriv_eq_linearDerivAtZero {K E ι : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] (B : Module.Basis ι K E) [Finite ι]
    {u : K → E} (hu : ∀ i, DifferentiableAt K (fun t ↦ B.repr (u t) i) 0) :
    deriv u 0 = linearDerivAtZero B u := by
  let := Fintype.ofFinite ι
  have hsum : (fun t ↦ ∑ i : ι, B.repr (u t) i • B i) = u := funext fun t ↦ B.sum_repr (u t)
  have hderiv : HasDerivAt (fun t ↦ ∑ i : ι, B.repr (u t) i • B i)
      (∑ i : ι, deriv (fun t ↦ B.repr (u t) i) 0 • B i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (hu i).hasDerivAt.smul_const (B i)
  rw [hsum] at hderiv; exact hderiv.deriv

/-- Derivative at `t = 0` of a 1-parameter family of algebra endomorphisms `g : K → (A →ₐ[K] A)`
evaluated at `x : A`. -/
def algHomDerivAtZero {K A ι : Type*} [NontriviallyNormedField K] [CommRing A] [Algebra K A]
    (B : Module.Basis ι K A) [Finite ι] (g : K → (A →ₐ[K] A)) (x : A) : A :=
  linearDerivAtZero B (fun t ↦ g t x)

@[simp]
theorem algHomDerivAtZero_one {K A ι : Type*} [NontriviallyNormedField K] [CommRing A]
    [Algebra K A] (B : Module.Basis ι K A) [Finite ι] (g : K → (A →ₐ[K] A)) :
    algHomDerivAtZero B g 1 = 0 := by
  simp [algHomDerivAtZero]

/-- General $g_0$-derivation Leibniz law for `algHomDerivAtZero`. -/
theorem algHomDerivAtZero_mul {K A ι : Type*} [NontriviallyNormedField K] [CommRing A]
    [Algebra K A] (B : Module.Basis ι K A) [Finite ι] (g : K → (A →ₐ[K] A))
    (hdiff : ∀ x i, DifferentiableAt K (fun t ↦ B.repr (g t x) i) 0) (x y : A) :
    algHomDerivAtZero B g (x * y) =
      algHomDerivAtZero B g x * g 0 y + g 0 x * algHomDerivAtZero B g y := by
  let := Fintype.ofFinite ι
  have hexp : ∀ t : K, g t (x * y) = ∑ i : ι, ∑ j : ι,
      (B.repr (g t x) i * B.repr (g t y) j) • (B i * B j) := fun t ↦ by
    rw [map_mul]
    conv_lhs => arg 1; rw [← B.sum_repr (g t x)]
    conv_lhs => arg 2; rw [← B.sum_repr (g t y)]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_mul_smul_comm _ _ _ _
  dsimp only [algHomDerivAtZero]; simp_rw [hexp]
  rw [linearDerivAtZero_sum B Finset.univ fun i _ k ↦ by
    have hfun : (fun t ↦ B.repr (∑ j : ι, (B.repr (g t x) i * B.repr (g t y) j) • (B i * B j)) k) =
        fun t ↦ ∑ j : ι, (B.repr (g t x) i * B.repr (g t y) j) * B.repr (B i * B j) k :=
      funext fun t ↦ by simp [map_sum]
    rw [hfun]; exact DifferentiableAt.fun_sum fun j _ ↦ ((hdiff x i).mul (hdiff y j)).mul_const _]
  have hinner : ∀ i : ι,
      linearDerivAtZero B (fun t ↦ ∑ j : ι, (B.repr (g t x) i * B.repr (g t y) j) • (B i * B j)) =
        ∑ j : ι, (deriv (fun t ↦ B.repr (g t x) i) 0 * B.repr (g 0 y) j +
          B.repr (g 0 x) i * deriv (fun t ↦ B.repr (g t y) j) 0) • (B i * B j) := fun i ↦ by
    let a : ι → K → K := fun j t ↦ B.repr (g t x) i * B.repr (g t y) j
    change linearDerivAtZero B (fun t ↦ ∑ j : ι, a j t • (B i * B j)) = _
    rw [linearDerivAtZero_sum_smul B Finset.univ (a := a)
      (fun j _ ↦ (hdiff x i).mul (hdiff y j)) (fun j ↦ B i * B j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_fun_mul (hdiff x i) (hdiff y j)]
  simp_rw [hinner, add_smul, Finset.sum_add_distrib]
  congr 1
  · dsimp only [linearDerivAtZero]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => arg 2; rw [← B.sum_repr (g 0 y)]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (smul_mul_smul_comm _ _ _ _).symm
  · dsimp only [linearDerivAtZero]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => arg 1; rw [← B.sum_repr (g 0 x)]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (smul_mul_smul_comm _ _ _ _).symm

/-- When `g 0 = AlgHom.id K A`, `algHomDerivAtZero B g` is a $K$-derivation `A → A`. -/
def derivationOfAlgHomFamily {K A ι : Type*} [NontriviallyNormedField K] [CommRing A]
    [Algebra K A] (B : Module.Basis ι K A) [Finite ι] (g : K → (A →ₐ[K] A))
    (hg0 : g 0 = AlgHom.id K A) (hdiff : ∀ x i, DifferentiableAt K (fun t ↦ B.repr (g t x) i) 0) :
    Derivation K A A where
  toFun x := algHomDerivAtZero B g x
  map_add' x y := by
    simp only [algHomDerivAtZero, map_add]; exact linearDerivAtZero_add B (hdiff x) (hdiff y)
  map_smul' c x := by
    simp only [algHomDerivAtZero, map_smul]; exact linearDerivAtZero_const_smul B c (hdiff x)
  map_one_eq_zero' := algHomDerivAtZero_one B g
  leibniz' x y := by
    change algHomDerivAtZero B g (x * y) =
      x • algHomDerivAtZero B g y + y • algHomDerivAtZero B g x
    rw [algHomDerivAtZero_mul B g hdiff x y, hg0, AlgHom.id_apply, AlgHom.id_apply,
      Algebra.smul_def, Algebra.smul_def]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm (algHomDerivAtZero B g x) y, add_comm]

/-- The perturbative $\beta_g$-field associated to a 1-parameter family of endomorphisms
`g : K → (PertRing n k K →ₐ[K] PertRing n k K)` satisfying $g_0 = \mathrm{id}$. -/
def betaField {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0) :
    Derivation K (PertRing n k K) (PertRing n k K) :=
  derivationOfAlgHomFamily (PertRing.basis n k K) g hg0
    (fun x b ↦ by simpa only [← PertRing.coeff_eq_basis_repr b] using hdiff x b.1)

/-- Evaluation of `betaField` as `linearDerivAtZero` along `PertRing.basis`. -/
theorem betaField_eq_linearDerivAtZero {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (x : PertRing n k K) :
    betaField g hg0 hdiff x = linearDerivAtZero (PertRing.basis n k K) (fun t ↦ g t x) :=
  rfl

/-- Basis expansion of `betaField g hg0 hdiff x`. -/
theorem betaField_apply {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (x : PertRing n k K) :
    betaField g hg0 hdiff x =
      let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
      ∑ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
        deriv (fun t ↦ PertRing.coeff b.1 (g t x)) 0 • PertRing.basis n k K b := by
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  dsimp only [betaField, derivationOfAlgHomFamily, algHomDerivAtZero, linearDerivAtZero]
  exact Fintype.sum_congr _ _ fun b ↦ by simp_rw [← PertRing.coeff_eq_basis_repr b]

/-- Differentiability of coefficients on all elements of $\mathrm{Pert}_{n,k}(\lambda)$ follows
from differentiability on the generators $\lambda^\alpha$. -/
theorem differentiableAt_coeff_algHom {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hlam : ∀ α d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t (PertRing.lam α))) 0) :
    ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0 := by
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  intro x
  have hx_mem : x ∈ Algebra.adjoin K (Set.range (PertRing.lam : Fin n → PertRing n k K)) :=
    (PertRing.adjoin_range_lam_eq_top n k K).symm ▸ trivial
  refine Algebra.adjoin_induction (hx := hx_mem) ?_ ?_ ?_ ?_
  · rintro _ ⟨α, rfl⟩ d; exact hlam α d
  · intro r d; simp only [AlgHom.commutes]; exact differentiableAt_const _
  · intro a b _ _ ha hb d; simp only [map_add, PertRing.coeff_add]; exact (ha d).add (hb d)
  · intro a b _ _ ha hb d
    have hexp : ∀ t : K, PertRing.coeff d (g t (a * b)) =
        ∑ b₁ : { d' : Fin n →₀ ℕ // d'.sum (fun _ e ↦ e) ≤ k },
          ∑ b₂ : { d' : Fin n →₀ ℕ // d'.sum (fun _ e ↦ e) ≤ k },
            (PertRing.coeff b₁.1 (g t a) * PertRing.coeff b₂.1 (g t b)) *
              PertRing.coeff d (PertRing.basis n k K b₁ * PertRing.basis n k K b₂) := fun t ↦ by
      rw [map_mul]
      conv_lhs => arg 2; arg 1; rw [← (PertRing.basis n k K).sum_repr (g t a)]
      conv_lhs => arg 2; arg 2; rw [← (PertRing.basis n k K).sum_repr (g t b)]
      rw [Finset.sum_mul, PertRing.coeff_sum]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.mul_sum, PertRing.coeff_sum]
      exact Finset.sum_congr rfl fun b₂ _ ↦ by
        rw [smul_mul_smul_comm, PertRing.coeff_smul, PertRing.coeff_eq_basis_repr b₁,
          PertRing.coeff_eq_basis_repr b₂]
    simp_rw [hexp]
    exact DifferentiableAt.fun_sum fun b₁ _ ↦ DifferentiableAt.fun_sum fun b₂ _ ↦
      ((ha b₁.1).mul (hb b₂.1)).mul_const _

/-- Differentiability of coefficients for `pertEndoOfCoeffs` with differentiable coefficient
functions. -/
theorem differentiableAt_coeff_pertEndoOfCoeffs {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (c : ∀ m : ℕ, Fin n → (Fin m → Fin n) → K → K)
    (hc : ∀ m α f, DifferentiableAt K (c m α f) 0) :
    ∀ x d, DifferentiableAt K
      (fun t ↦ PertRing.coeff d (pertEndoOfCoeffs n k K (fun m α f ↦ c m α f t) x)) 0 := by
  refine differentiableAt_coeff_algHom _ fun α d ↦ ?_
  simp only [pertEndoOfCoeffs_lam, PertRing.coeff_sum, PertRing.coeff_smul]
  exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun f _ ↦
    (hc m α f).mul_const _

/-- Explicit formula for the $\beta_g$-field on generators $\lambda^\alpha$. -/
theorem betaField_pertEndoOfCoeffs_lam {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (c : ∀ m : ℕ, Fin n → (Fin m → Fin n) → K → K)
    (hg0 : pertEndoOfCoeffs n k K (fun m α f ↦ c m α f 0) = AlgHom.id K (PertRing n k K))
    (hc : ∀ m α f, DifferentiableAt K (c m α f) 0) (α : Fin n) :
    betaField (fun t ↦ pertEndoOfCoeffs n k K (fun m β f ↦ c m β f t)) hg0
        (differentiableAt_coeff_pertEndoOfCoeffs c hc) (PertRing.lam α) =
      ∑ m ∈ Finset.Icc 1 k, ∑ f : Fin m → Fin n,
        deriv (c m α f) 0 • ∏ j : Fin m, PertRing.lam (f j) := by
  change linearDerivAtZero (PertRing.basis n k K)
    (fun t ↦ pertEndoOfCoeffs n k K (fun m β f ↦ c m β f t) (PertRing.lam α)) = _
  simp_rw [pertEndoOfCoeffs_lam]
  rw [linearDerivAtZero_sum (PertRing.basis n k K) (Finset.Icc 1 k)
    fun m _ b ↦ differentiableAt_basis_repr_sum (PertRing.basis n k K) Finset.univ
      (fun f _ ↦ hc m α f) (fun f ↦ ∏ j : Fin m, PertRing.lam (f j)) b]
  exact Finset.sum_congr rfl fun m _ ↦ linearDerivAtZero_sum_smul (PertRing.basis n k K)
    Finset.univ (fun f _ ↦ hc m α f) (fun f ↦ ∏ j : Fin m, PertRing.lam (f j))

/-- Invariant-subvariety obstruction (pointwise form): if `g t x = x` for all `t`, then
`betaField g hg0 hdiff x = 0`. -/
theorem betaField_eq_zero_of_fixed {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    {x : PertRing n k K} (hfix : ∀ t : K, g t x = x) :
    betaField g hg0 hdiff x = 0 := by
  rw [betaField_apply]; exact Finset.sum_eq_zero fun b _ ↦ by simp [hfix]

/-- Invariant-subvariety obstruction (chart form): if `g t = id` for all `t`, then
`betaField g hg0 hdiff = 0`. -/
theorem betaField_eq_zero_of_eq_id {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (hid : ∀ t : K, g t = AlgHom.id K (PertRing n k K)) :
    betaField g hg0 hdiff = 0 := by
  ext x; exact betaField_eq_zero_of_fixed g hg0 hdiff (fun t ↦ by rw [hid t, AlgHom.id_apply])

/-- Contrapositive of the invariant-subvariety obstruction: a nonzero `betaField` implies that the
family `g t` is nontrivial. -/
theorem exists_ne_id_of_betaField_ne_zero {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (hne : betaField g hg0 hdiff ≠ 0) :
    ∃ t : K, g t ≠ AlgHom.id K (PertRing n k K) := by
  by_contra hall; push Not at hall; exact hne (betaField_eq_zero_of_eq_id g hg0 hdiff hall)

/-- Tangency to invariant subvarieties: if an ideal `I` of $\mathrm{Pert}_{n,k}(\lambda)$ is
$g_t$-invariant for all `t`, then `betaField g hg0 hdiff` preserves `I`. -/
theorem betaField_mem_ideal_of_invariant {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (I : Ideal (PertRing n k K)) (hI : ∀ t : K, ∀ y ∈ I, g t y ∈ I)
    {x : PertRing n k K} (hx : x ∈ I) :
    betaField g hg0 hdiff x ∈ I := by
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }
  by_contra hnot
  let ISub : Submodule K (PertRing n k K) := I.restrictScalars K
  let q : (PertRing n k K) ⧸ ISub := ISub.mkQ (betaField g hg0 hdiff x)
  have hq_ne : q ≠ 0 := fun h ↦ hnot ((Submodule.Quotient.mk_eq_zero ISub).mp h)
  let Bq := Module.Basis.ofVectorSpace K ((PertRing n k K) ⧸ ISub)
  obtain ⟨j, hj⟩ : ∃ j, Bq.repr q j ≠ 0 := by
    by_contra h0; push Not at h0; exact hq_ne (Bq.ext_elem fun j ↦ by simpa using h0 j)
  let φ : PertRing n k K →ₗ[K] K := (Bq.coord j).comp ISub.mkQ
  have hφ_I : ∀ y ∈ I, φ y = 0 := fun y hy ↦ by
    simp [φ, ISub, (Submodule.Quotient.mk_eq_zero ISub).mpr hy]
  have hφ_beta : φ (betaField g hg0 hdiff x) = ∑ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
        deriv (fun t ↦ PertRing.coeff b.1 (g t x)) 0 * φ (PertRing.basis n k K b) := by
    rw [betaField_apply, map_sum]
    exact Fintype.sum_congr _ _ fun b ↦ by rw [map_smul, smul_eq_mul]
  have hφ_zero : (∑ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
      deriv (fun t ↦ PertRing.coeff b.1 (g t x)) 0 * φ (PertRing.basis n k K b)) = 0 := by
    have hsum_fn : (∑ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
        deriv (fun t ↦ PertRing.coeff b.1 (g t x)) 0 * φ (PertRing.basis n k K b)) =
        deriv (fun t ↦ ∑ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
          PertRing.coeff b.1 (g t x) * φ (PertRing.basis n k K b)) 0 := by
      rw [deriv_fun_sum (fun b _ ↦ (hdiff x b.1).mul_const _)]
      exact Finset.sum_congr rfl fun b _ ↦ (deriv_mul_const (hdiff x b.1) _).symm
    have hgt : (fun t ↦ ∑ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
        PertRing.coeff b.1 (g t x) * φ (PertRing.basis n k K b)) = fun _ ↦ 0 := funext fun t ↦ by
      have hexp : φ (g t x) = ∑ b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k },
          PertRing.coeff b.1 (g t x) * φ (PertRing.basis n k K b) := by
        conv_lhs => rw [← (PertRing.basis n k K).sum_repr (g t x), map_sum]
        exact Fintype.sum_congr _ _ fun b ↦ by
          rw [map_smul, smul_eq_mul, PertRing.coeff_eq_basis_repr b]
      rw [← hexp, hφ_I (g t x) (hI t x hx)]
    rw [hsum_fn, hgt, deriv_const]
  exact hj (hφ_beta.trans hφ_zero)

/-- Transfer of a coordinate-ring endomorphism $\Phi : A \to_K A$ along a surjective perturbative
chart homomorphism $\varphi : A \twoheadrightarrow_K \mathrm{Pert}_{n,k}(\lambda)$ preserving
$\mathrm{Ker}(\varphi)$. -/
def pertChartTransfer {n k : ℕ} {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] PertRing n k K) (hsurj : Function.Surjective φ)
    (Φ : A →ₐ[K] A) (hker : ∀ a : A, φ a = 0 → φ (Φ a) = 0) :
    PertRing n k K →ₐ[K] PertRing n k K where
  toFun x := φ (Φ (hsurj x).choose)
  map_one' := by
    have h1 : φ ((hsurj 1).choose - 1) = 0 := by simp [(hsurj 1).choose_spec]
    have h2 := hker _ h1
    rw [map_sub, map_sub, map_one, map_one, sub_eq_zero] at h2; exact h2
  map_mul' x y := by
    have hm : φ ((hsurj (x * y)).choose - (hsurj x).choose * (hsurj y).choose) = 0 := by
      rw [map_sub, map_mul, (hsurj (x * y)).choose_spec, (hsurj x).choose_spec,
        (hsurj y).choose_spec, sub_self]
    have h2 := hker _ hm
    rw [map_sub, map_sub, map_mul, map_mul, sub_eq_zero] at h2; exact h2
  map_zero' := by
    have h0 : φ (hsurj 0).choose = 0 := (hsurj 0).choose_spec
    exact hker _ h0
  map_add' x y := by
    have ha : φ ((hsurj (x + y)).choose - ((hsurj x).choose + (hsurj y).choose)) = 0 := by
      rw [map_sub, map_add, (hsurj (x + y)).choose_spec, (hsurj x).choose_spec,
        (hsurj y).choose_spec, sub_self]
    have h2 := hker _ ha
    rw [map_sub, map_sub, map_add, map_add, sub_eq_zero] at h2; exact h2
  commutes' r := by
    have hc : φ ((hsurj (algebraMap K (PertRing n k K) r)).choose - algebraMap K A r) = 0 := by
      rw [map_sub, (hsurj _).choose_spec, AlgHom.commutes, sub_self]
    have h2 := hker _ hc
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at h2; exact h2

@[simp]
theorem pertChartTransfer_comp {n k : ℕ} {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] PertRing n k K) (hsurj : Function.Surjective φ)
    (Φ : A →ₐ[K] A) (hker : ∀ a : A, φ a = 0 → φ (Φ a) = 0) :
    (pertChartTransfer φ hsurj Φ hker).comp φ = φ.comp Φ := by
  ext a
  change φ (Φ (hsurj (φ a)).choose) = φ (Φ a)
  have h0 : φ ((hsurj (φ a)).choose - a) = 0 := by rw [map_sub, (hsurj (φ a)).choose_spec, sub_self]
  have h2 := hker _ h0
  rwa [map_sub, map_sub, sub_eq_zero] at h2

/-- Variety-level invariant-subvariety obstruction: if a family $\Phi_t : A \to_K A$ of regular
endomorphisms intertwines a surjective perturbative chart $\varphi : A \twoheadrightarrow_K
\mathrm{Pert}_{n,k}(\lambda)$ via $g_t \circ \varphi = \varphi \circ \Phi_t$, then a nonzero
`betaField g hg0 hdiff` obstructs the existence of any subvariety ideal $J \subseteq A$ pointwise
fixed by $\Phi_t$ through which the chart $\varphi$ factors. -/
theorem no_pointwise_invariant_subvariety_of_betaField_ne_zero {n k : ℕ} {K A : Type*}
    [NontriviallyNormedField K] [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] PertRing n k K) (hsurj : Function.Surjective φ)
    (Φ : K → (A →ₐ[K] A)) (g : K → (PertRing n k K →ₐ[K] PertRing n k K))
    (hintertwine : ∀ t : K, (g t).comp φ = φ.comp (Φ t))
    (hg0 : g 0 = AlgHom.id K (PertRing n k K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (hne : betaField g hg0 hdiff ≠ 0) :
    ¬ ∃ J : Ideal A, (∀ y ∈ J, φ y = 0) ∧ ∀ (t : K) (a : A), Φ t a - a ∈ J := by
  rintro ⟨J, hφJ, hfixJ⟩
  refine hne (betaField_eq_zero_of_eq_id g hg0 hdiff fun t ↦ AlgHom.ext fun x ↦ ?_)
  obtain ⟨a, rfl⟩ := hsurj x
  have h1 : g t (φ a) = φ (Φ t a) := AlgHom.congr_fun (hintertwine t) a
  have h2 : φ (Φ t a - a) = 0 := hφJ _ (hfixJ t a)
  rw [map_sub, sub_eq_zero] at h2
  rw [h1, h2, AlgHom.id_apply]

end Papers.arxiv_2504_12479
