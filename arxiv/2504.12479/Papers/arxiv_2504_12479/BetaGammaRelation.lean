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

public import Papers.arxiv_2504_12479.GammaStructure
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.AlgebraTower

/-!
# Universal Beta-Gamma Relation (`arXiv:2504.12479v1`)

This module formalizes the second half of Section 3.2 of Maksim Gritskov and Andrey Losev,
*Perturbations vs. Deformations* (`arXiv:2504.12479v1`): the degree-$(k+1)$ perturbation
endomorphisms $g_t$ on $\mathrm{Pert}_{n,k+1}(\mu)$ preserving the canonical projection
$\pi : \mathrm{Pert}_{n,k+1}(\mu) \twoheadrightarrow \mathrm{Pert}_{n,k}(\lambda)$, the free
$\mathrm{Pert}_{n,k}(\lambda)$-basis $(f_\alpha)$ of $T_\pi$, the explicit formulas for
$\gamma_g(f_\alpha)$ and $\beta_g(\mu^\alpha)$, formal partial differentiation on
$\mathrm{Pert}_{n,k+1}(\mu)$, and the universal relation
$\gamma_g(f_\alpha) = \sum_\beta \pi(\partial_\alpha \beta_g(\mu^\beta)) f_\beta$.

## Main declarations

- **Higher-degree endomorphisms & tangent basis**: `pertHigherEndo`, `pertHigherEndo_lam`,
  `pertHigherEndo_zero`, `proj_comp_pertHigherEndo`, `tangentBasisVec`, `tangentBasis`,
  `tangentBasis_apply_lam`, `tangentBasis_repr_apply`.
- **Main Section 3.2 calculation**: `differentiableAt_coeff_pertHigherEndo`,
  `differentiableAt_tangent_of_coeff`, `differentiableAt_tangent_pertHigherEndo`,
  `gammaStructure_pertHigherEndo`, `betaField_pertHigherEndo_lam`.
- **Universal $\beta$-$\gamma$ relation**: `formalPartialDeriv`, `formalPartialDeriv_lam`,
  `proj_formalPartialDeriv_leibniz`, `tangentBasis_snd_eq_proj_formalPartialDeriv`,
  `universal_beta_gamma_relation`, `universal_beta_gamma_matrix`,
  `universal_beta_gamma_pertHigherEndo`, `exists_nontrivial_beta_gamma_witness`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 3.2 (lines 238–251),
  including eq. (240) (`pertHigherEndo`), eq. (244) (`gammaStructure_pertHigherEndo`), and
  eq. (248) (`betaField_pertHigherEndo_lam`).

## Formalization Notes

- None (builds on `TangentToFigure` from `GammaStructure`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2504_12479

private theorem finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private def tupleCounts {n m : ℕ} (f : Fin m → Fin n) : Fin n →₀ ℕ :=
  ∑ j : Fin m, Finsupp.single (f j) 1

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

/-! ### Section 1: Higher-Degree Perturbation Endomorphisms & Tangent Basis -/

/-- Degree-$(k+1)$ perturbation endomorphism of $\mathrm{Pert}_{n,k+1}(\mu)$. -/
def pertHigherEndo {n k : ℕ} {K : Type*} [CommRing K] (u : Fin n → (Fin (k + 1) → Fin n) → K) :
    PertRing n (k + 1) K →ₐ[K] PertRing n (k + 1) K :=
  PertRing.lift
    (fun α ↦ PertRing.lam α + ∑ f : Fin (k + 1) → Fin n,
      u α f • ∏ j : Fin (k + 1), PertRing.lam (f j))
    (fun g ↦ PertRing.prod_eq_zero_of_aug_eq_zero fun i ↦ by
      rw [map_add, PertRing.aug_lam, zero_add, map_sum]
      exact Finset.sum_eq_zero fun f _ ↦ by
        rw [map_smul, map_prod, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) (by simp),
          smul_zero])

@[simp]
theorem pertHigherEndo_lam {n k : ℕ} {K : Type*} [CommRing K]
    (u : Fin n → (Fin (k + 1) → Fin n) → K) (α : Fin n) :
    pertHigherEndo u (PertRing.lam α) =
      PertRing.lam α + ∑ f : Fin (k + 1) → Fin n,
        u α f • ∏ j : Fin (k + 1), PertRing.lam (f j) :=
  PertRing.lift_lam _ _ α

@[simp]
theorem pertHigherEndo_zero {n k : ℕ} {K : Type*} [CommRing K] :
    pertHigherEndo (0 : Fin n → (Fin (k + 1) → Fin n) → K) =
      AlgHom.id K (PertRing n (k + 1) K) := by
  ext α; simp

/-- Every `pertHigherEndo u` preserves the canonical projection
$\pi : \mathrm{Pert}_{n,k+1}(\mu) \twoheadrightarrow \mathrm{Pert}_{n,k}(\lambda)$. -/
theorem proj_comp_pertHigherEndo {n k : ℕ} {K : Type*} [CommRing K]
    (u : Fin n → (Fin (k + 1) → Fin n) → K) :
    (PertRing.proj (n := n) (K := K) (Nat.le_succ k)).comp (pertHigherEndo u) =
      PertRing.proj (Nat.le_succ k) := by
  ext α
  rw [AlgHom.comp_apply, pertHigherEndo_lam, map_add, map_sum]
  have hzero : (∑ f : Fin (k + 1) → Fin n,
      PertRing.proj (Nat.le_succ k) (u α f • ∏ j : Fin (k + 1),
        (PertRing.lam (f j) : PertRing n (k + 1) K))) = 0 :=
    Finset.sum_eq_zero fun f _ ↦ by
      rw [map_smul, map_prod]; simp_rw [PertRing.proj_lam]
      rw [PertRing.prod_lam_eq_zero f, smul_zero]
  rw [hzero, add_zero]

private theorem dualNumber_snd_prod {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι)
    (z : ι → DualNumber R) :
    (∏ i ∈ s, z i).snd =
      ∑ i ∈ s, (∏ j ∈ s.erase i, (z j).fst) * (z i).snd := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, DualNumber.snd_mul, ih, Finset.mul_sum, Finset.sum_insert ha]
    have hfst : (∏ j ∈ s, z j).fst = ∏ j ∈ s, (z j).fst := by
      change (TrivSqZeroExt.fstHom R R R (∏ j ∈ s, z j)) = _; rw [map_prod]; rfl
    rw [hfst, Finset.erase_insert ha, mul_comm (z a).snd, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hi),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc]

/-- The $\alpha$-th standard tangent vector $f_\alpha \in T_\pi$. -/
def tangentBasisVec (n k : ℕ) (K : Type*) [CommRing K] (α : Fin n) :
    TangentToFigure K (PertRing n (k + 1) K) (PertRing n k K)
      (PertRing.proj (Nat.le_succ k)) :=
  let v : Fin n → DualNumber (PertRing n k K) := fun β ↦
    TrivSqZeroExt.inl (PertRing.lam β) + TrivSqZeroExt.inr (if α = β then 1 else 0)
  have hv : ∀ g : Fin (k + 2) → Fin n, (∏ i : Fin (k + 2), v (g i)) = 0 := fun g ↦ by
    ext
    · have hfst : (∏ i : Fin (k + 2), v (g i)).fst =
          ∏ i : Fin (k + 2), (PertRing.lam (g i) : PertRing n k K) := by
        change (TrivSqZeroExt.fstHom (PertRing n k K) (PertRing n k K) (PertRing n k K)
          (∏ i : Fin (k + 2), v (g i))) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [v]
        rw [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero]
      rw [hfst, PertRing.prod_lam_eq_zero_of_le (by omega) g, TrivSqZeroExt.fst_zero]
    · rw [dualNumber_snd_prod, TrivSqZeroExt.snd_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      let s := (Finset.univ : Finset (Fin (k + 2))).erase i
      have hcard : s.card = k + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
      let e : Fin (k + 1) ≃ s := (Equiv.cast (congrArg Fin hcard.symm)).trans s.equivFin.symm
      have hprod : (∏ j ∈ s, (v (g j)).fst) = 0 := by
        have hfst : (∏ j ∈ s, (v (g j)).fst) =
            ∏ m : Fin (k + 1), (PertRing.lam (g (e m).1) : PertRing n k K) := by
          rw [← Finset.prod_coe_sort s (fun j ↦ (v (g j)).fst)]
          exact (Fintype.prod_equiv e
            (fun m : Fin (k + 1) ↦ (PertRing.lam (g (e m).1) : PertRing n k K))
            (fun j : s ↦ (v (g j.1)).fst) fun m ↦ by
              dsimp only [v]
              rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
                add_zero]).symm
        rw [hfst, PertRing.prod_lam_eq_zero]
      change (∏ j ∈ s, (v (g j)).fst) * (v (g i)).snd = 0
      rw [hprod, zero_mul]
  ⟨PertRing.lift v hv, RingHom.ext fun a ↦ by
    change (TrivSqZeroExt.fstHom (PertRing n k K) (PertRing n k K) (PertRing n k K)
      (PertRing.lift v hv a)) = PertRing.proj (Nat.le_succ k) a
    have hcomp : ((TrivSqZeroExt.fstHom K (PertRing n k K) (PertRing n k K)).comp
        (PertRing.lift v hv)) = PertRing.proj (Nat.le_succ k) := by
      ext β; dsimp only [AlgHom.comp_apply]
      rw [TrivSqZeroExt.fstHom_apply, PertRing.lift_lam]; dsimp only [v]
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        PertRing.proj_lam]
    exact AlgHom.congr_fun hcomp a⟩

private theorem sum_tangentBasisVec_snd {n k : ℕ} {K : Type*} [CommRing K]
    (s : Finset (Fin n)) (c : Fin n → PertRing n k K) (x : PertRing n (k + 1) K) :
    ((∑ α ∈ s, c α • tangentBasisVec n k K α).toAlgHom x).snd =
      ∑ α ∈ s, c α * ((tangentBasisVec n k K α).toAlgHom x).snd := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TangentToFigure.add_snd,
      TangentToFigure.smul_snd, ih]

/-- Canonical free $\mathrm{Pert}_{n,k}(\lambda)$-basis $(f_\alpha)_{\alpha \in \mathrm{Fin}\, n}$
of $T_\pi$ sending $\mu^\beta \mapsto \lambda^\beta + \delta_{\alpha\beta}\varepsilon$. -/
def tangentBasis (n k : ℕ) (K : Type*) [CommRing K] : Module.Basis (Fin n) (PertRing n k K)
      (TangentToFigure K (PertRing n (k + 1) K) (PertRing n k K)
        (PertRing.proj (Nat.le_succ k))) :=
  Module.Basis.ofEquivFun
    { toFun := fun q α ↦ (q.toAlgHom (PertRing.lam α)).snd
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl
      invFun := fun c ↦ ∑ α : Fin n, c α • tangentBasisVec n k K α
      left_inv := fun q ↦ by
        refine TangentToFigure.ext_snd fun x ↦ ?_
        have hx_mem : x ∈ Algebra.adjoin K
            (Set.range (PertRing.lam : Fin n → PertRing n (k + 1) K)) :=
          (PertRing.adjoin_range_lam_eq_top n (k + 1) K).symm ▸ trivial
        refine Algebra.adjoin_induction (hx := hx_mem) ?_ ?_ ?_ ?_
        · rintro _ ⟨β, rfl⟩
          rw [sum_tangentBasisVec_snd]
          have hvec : ∀ α : Fin n, ((tangentBasisVec n k K α).toAlgHom (PertRing.lam β)).snd =
              if α = β then 1 else 0 := fun α ↦ by
            dsimp only [tangentBasisVec]
            rw [PertRing.lift_lam, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.snd_inr, zero_add]
          simp_rw [hvec]; simp
        · intro r
          have h0 : (algebraMap K (PertRing n (k + 1) K) r) = r • (1 : PertRing n (k + 1) K) :=
            Algebra.algebraMap_eq_smul_one r
          rw [h0]; simp
        · intro a b _ _ ha hb; simp only [map_add, TrivSqZeroExt.snd_add, ha, hb]
        · intro a b _ _ ha hb
          simp only [map_mul, DualNumber.snd_mul, TangentToFigure.fst_apply, ha, hb]
      right_inv := fun c ↦ funext fun β ↦ by
        change ((∑ α : Fin n, c α • tangentBasisVec n k K α).toAlgHom (PertRing.lam β)).snd = c β
        rw [sum_tangentBasisVec_snd]
        have hvec : ∀ α : Fin n, ((tangentBasisVec n k K α).toAlgHom (PertRing.lam β)).snd =
            if α = β then 1 else 0 := fun α ↦ by
          dsimp only [tangentBasisVec]
          rw [PertRing.lift_lam, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add]
        simp_rw [hvec]; simp }

@[simp]
theorem tangentBasis_apply_lam {n k : ℕ} {K : Type*} [CommRing K] (α β : Fin n) :
    (tangentBasis n k K α).toAlgHom (PertRing.lam β) =
      TrivSqZeroExt.inl (PertRing.lam β) + TrivSqZeroExt.inr (if α = β then 1 else 0) := by
  have hcoe : tangentBasis n k K α = tangentBasisVec n k K α := by
    rw [tangentBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk]
    dsimp only
    rw [Finset.sum_eq_single α]
    · simp
    · intro γ _ hγ; simp [hγ]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  rw [hcoe]; dsimp only [tangentBasisVec]; exact PertRing.lift_lam _ _ β

@[simp]
theorem tangentBasis_repr_apply {n k : ℕ} {K : Type*} [CommRing K]
    (q : TangentToFigure K (PertRing n (k + 1) K) (PertRing n k K)
      (PertRing.proj (Nat.le_succ k)))
    (α : Fin n) :
    (tangentBasis n k K).repr q α = (q.toAlgHom (PertRing.lam α)).snd :=
  rfl

/-! ### Section 2: Main Section 3.2 Example & Universal $\beta$-$\gamma$ Relation -/

/-- Differentiability of tangent-vector coordinates along a coefficient-differentiable family
of endomorphisms of $\mathrm{Pert}_{n,k+1}(\mu)$. -/
theorem differentiableAt_tangent_of_coeff {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n (k + 1) K →ₐ[K] PertRing n (k + 1) K))
    (hg : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0) :
    ∀ (q : TangentToFigure K (PertRing n (k + 1) K) (PertRing n k K)
      (PertRing.proj (Nat.le_succ k))) (a : PertRing n (k + 1) K)
      (b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }),
      DifferentiableAt K
        (fun t ↦ (PertRing.basis n k K).repr ((q.toAlgHom (g t a)).snd) b) 0 := by
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 }
  intro q a b
  have hexp : (fun t ↦ (PertRing.basis n k K).repr ((q.toAlgHom (g t a)).snd) b) =
      fun t ↦ ∑ c : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 },
        PertRing.coeff c.1 (g t a) *
          (PertRing.basis n k K).repr ((q.toAlgHom (PertRing.basis n (k + 1) K c)).snd) b :=
    funext fun t ↦ by
      have hgt := (PertRing.basis n (k + 1) K).sum_repr (g t a)
      conv_lhs => rw [← hgt]
      simp only [map_sum, map_smul, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul,
        finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul, PertRing.coeff_eq_basis_repr]
  rw [hexp]; exact DifferentiableAt.fun_sum fun c _ ↦ (hg a c.1).mul_const _

/-- Coefficient-wise differentiability at $t = 0$ for `pertHigherEndo (u t)`. -/
theorem differentiableAt_coeff_pertHigherEndo {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (u : K → Fin n → (Fin (k + 1) → Fin n) → K)
    (hu : ∀ β f, DifferentiableAt K (fun t ↦ u t β f) 0) :
    ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (pertHigherEndo (u t) x)) 0 :=
  differentiableAt_coeff_algHom _ fun β d ↦ by
    simp only [pertHigherEndo_lam, PertRing.coeff_add, PertRing.coeff_sum, PertRing.coeff_smul]
    exact DifferentiableAt.const_add _ (DifferentiableAt.fun_sum fun f _ ↦ (hu β f).mul_const _)

/-- Differentiability of tangent-vector coordinates along `fun t ↦ pertHigherEndo (u t)`. -/
theorem differentiableAt_tangent_pertHigherEndo {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (u : K → Fin n → (Fin (k + 1) → Fin n) → K)
    (hu : ∀ β f, DifferentiableAt K (fun t ↦ u t β f) 0) :
    ∀ (q : TangentToFigure K (PertRing n (k + 1) K) (PertRing n k K)
      (PertRing.proj (Nat.le_succ k))) (a : PertRing n (k + 1) K)
      (b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k }),
      DifferentiableAt K
        (fun t ↦ (PertRing.basis n k K).repr ((q.toAlgHom (pertHigherEndo (u t) a)).snd) b) 0 :=
  differentiableAt_tangent_of_coeff _ (differentiableAt_coeff_pertHigherEndo u hu)

private def permZeroTo {k : ℕ} (i : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.insertNth i (0 : Fin (k + 1)) (fun m : Fin k ↦ m.succ)
  invFun := Fin.cons i (fun m : Fin k ↦ i.succAbove m)
  left_inv j := by induction j using Fin.succAboveCases i <;> simp
  right_inv j := by cases j using Fin.cases <;> simp

private theorem cons_comp_permZeroTo {n k : ℕ} (i : Fin (k + 1)) (α : Fin n) (h : Fin k → Fin n) :
    Fin.cons α h ∘ ⇑(permZeroTo i) = i.insertNth α h := by
  ext j; induction j using Fin.succAboveCases i <;> simp [permZeroTo]

private theorem sum_symm_insert_eq {n k : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (w : (Fin (k + 1) → Fin n) → K)
    (hw : ∀ f (σ : Equiv.Perm (Fin (k + 1))), w (f ∘ ⇑σ) = w f)
    (g : Fin n → R) (α : Fin n) :
    (∑ f : Fin (k + 1) → Fin n, w f • ∑ i : Fin (k + 1),
      (if α = f i then (1 : K) else 0) • ∏ j ∈ Finset.univ.erase i, g (f j)) =
      ((k + 1 : ℕ) : K) • ∑ h : Fin k → Fin n,
        w (Fin.cons α h) • ∏ m : Fin k, g (h m) := by
  classical
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (k + 1), (∑ f : Fin (k + 1) → Fin n,
        w f • ((if α = f i then (1 : K) else 0) • ∏ j ∈ Finset.univ.erase i, g (f j))) =
        ∑ h : Fin k → Fin n, w (Fin.cons α h) • ∏ m : Fin k, g (h m) := by
    intro i
    have hfilter : (∑ f : Fin (k + 1) → Fin n,
        w f • ((if α = f i then (1 : K) else 0) • ∏ j ∈ Finset.univ.erase i, g (f j))) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin n ↦ f i = α),
          w f • ∏ j ∈ Finset.univ.erase i, g (f j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun f : Fin (k + 1) → Fin n ↦ f i = α)]
      have h0 : (∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin n ↦ ¬ f i = α),
          w f • ((if α = f i then (1 : K) else 0) • ∏ j ∈ Finset.univ.erase i, g (f j))) = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by simp [Ne.symm (Finset.mem_filter.mp hf).2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun f hf ↦ by simp [(Finset.mem_filter.mp hf).2.symm]
    rw [hfilter]
    refine Finset.sum_bij' (fun f _ ↦ i.removeNth f) (fun h _ ↦ i.insertNth α h)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun f hf ↦ Fin.insertNth_eq_iff.mpr ⟨(Finset.mem_filter.mp hf).2.symm, rfl⟩)
      (fun h _ ↦ by ext m; simp)
      (fun f hf ↦ ?_)
    have hins : i.insertNth α (i.removeNth f) = f :=
      Fin.insertNth_eq_iff.mpr ⟨(Finset.mem_filter.mp hf).2.symm, rfl⟩
    have hw_eq : w f = w (Fin.cons α (i.removeNth f)) := by
      conv_lhs => rw [← hins]
      rw [← cons_comp_permZeroTo i α (i.removeNth f), hw]
    have hprod_eq : (∏ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i, g (f j)) =
        ∏ m : Fin k, g (i.removeNth f m) := by
      rw [Fin.univ_succAbove k i]; simp; rfl
    rw [hw_eq, hprod_eq]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul K, Finset.smul_sum]

/-- Action of the $\gamma_g$-structure on the tangent basis $f_\alpha$. -/
theorem gammaStructure_pertHigherEndo {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (u : K → Fin n → (Fin (k + 1) → Fin n) → K)
    (hsymm : ∀ t β f (σ : Equiv.Perm (Fin (k + 1))), u t β (f ∘ ⇑σ) = u t β f)
    (hdiff : ∀ β f, DifferentiableAt K (fun t ↦ u t β f) 0) (α : Fin n) :
    gammaStructure (PertRing.basis n k K) (PertRing.proj (Nat.le_succ k))
        (fun t ↦ pertHigherEndo (u t)) (fun t ↦ proj_comp_pertHigherEndo (u t))
        (differentiableAt_tangent_pertHigherEndo u hdiff) (tangentBasis n k K α) =
      ((k + 1 : ℕ) : PertRing n k K) • ∑ β : Fin n, ∑ f : Fin k → Fin n,
        (deriv (fun t ↦ u t β (Fin.cons α f)) 0 •
          ∏ j : Fin k, (PertRing.lam (f j) : PertRing n k K)) •
          tangentBasis n k K β := by
  refine TangentToFigure.ext_snd fun x ↦ ?_
  have hsnd_sum : ∀ (s : Finset (Fin n)) (c : Fin n → PertRing n k K),
      ((∑ β ∈ s, c β • tangentBasis n k K β).toAlgHom x).snd =
        ∑ β ∈ s, c β * ((tangentBasis n k K β).toAlgHom x).snd := fun s c ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TangentToFigure.add_snd,
        TangentToFigure.smul_snd, ih]
  simp_rw [← Finset.sum_smul]
  rw [TangentToFigure.smul_snd, hsnd_sum Finset.univ]
  have hx_mem : x ∈ Algebra.adjoin K (Set.range (PertRing.lam : Fin n → PertRing n (k + 1) K)) :=
    (PertRing.adjoin_range_lam_eq_top n (k + 1) K).symm ▸ trivial
  refine Algebra.adjoin_induction (hx := hx_mem) ?_ ?_ ?_ ?_
  · rintro _ ⟨β, rfl⟩
    rw [gammaStructure_apply_snd]
    have hvec : ∀ γ : Fin n, ((tangentBasis n k K γ).toAlgHom (PertRing.lam β)).snd =
        if γ = β then (1 : PertRing n k K) else 0 := fun γ ↦ by
      simp only [tangentBasis_apply_lam, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add]
    simp_rw [hvec]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcurve : (fun t ↦ ((tangentBasis n k K α).toAlgHom
        (pertHigherEndo (u t) (PertRing.lam β))).snd) =
        fun t ↦ (if α = β then (1 : PertRing n k K) else 0) +
          ∑ f : Fin (k + 1) → Fin n, u t β f •
            ∑ i : Fin (k + 1), (if α = f i then (1 : K) else 0) •
              ∏ j ∈ Finset.univ.erase i, (PertRing.lam (f j) : PertRing n k K) :=
      funext fun t ↦ by
        simp only [pertHigherEndo_lam, map_add, tangentBasis_apply_lam, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, map_sum, TrivSqZeroExt.snd_sum,
          map_smul, TrivSqZeroExt.snd_smul]
        congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_; congr 1
        rw [map_prod, dualNumber_snd_prod]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfst_prod : (∏ j ∈ Finset.univ.erase i,
            ((tangentBasis n k K α).toAlgHom (PertRing.lam (f j))).fst) =
            ∏ j ∈ Finset.univ.erase i, (PertRing.lam (f j) : PertRing n k K) :=
          Finset.prod_congr rfl fun j _ ↦ by
            simp only [tangentBasis_apply_lam, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero]
        have hsnd_i : ((tangentBasis n k K α).toAlgHom (PertRing.lam (f i))).snd =
            if α = f i then (1 : PertRing n k K) else 0 := by
          simp only [tangentBasis_apply_lam, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_add]
        rw [hfst_prod, hsnd_i, mul_comm]; split_ifs <;> simp
    rw [hcurve, linearDerivAtZero_add (PertRing.basis n k K)
      (fun _ ↦ differentiableAt_const _)
      (differentiableAt_basis_repr_sum (PertRing.basis n k K) Finset.univ
        (fun f _ ↦ hdiff β f) _),
      linearDerivAtZero_const, zero_add,
      linearDerivAtZero_sum_smul (PertRing.basis n k K) Finset.univ (fun f _ ↦ hdiff β f)]
    have hsymm_deriv : ∀ f (σ : Equiv.Perm (Fin (k + 1))),
        deriv (fun t ↦ u t β (f ∘ ⇑σ)) 0 = deriv (fun t ↦ u t β f) 0 := fun f σ ↦ by
      simp_rw [hsymm _ β f σ]
    rw [sum_symm_insert_eq (fun f ↦ deriv (fun t ↦ u t β f) 0) hsymm_deriv
      (fun γ ↦ (PertRing.lam γ : PertRing n k K)) α, Algebra.smul_def, map_natCast]
  · intro r
    have hr : (algebraMap K (PertRing n (k + 1) K) r) = r • (1 : PertRing n (k + 1) K) :=
      Algebra.algebraMap_eq_smul_one r
    rw [hr]; simp
  · intro a b _ _ ha hb
    simp only [map_add, TrivSqZeroExt.snd_add, ha, hb, mul_add, Finset.sum_add_distrib]
  · intro a b _ _ ha hb
    simp only [map_mul, DualNumber.snd_mul, TangentToFigure.fst_apply, ha, hb]
    rw [mul_left_comm (PertRing.proj (Nat.le_succ k) a), mul_assoc, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by ring

/-- Explicit formula for the $\beta_g$-field on $\mathrm{Pert}_{n,k+1}(\mu)$. -/
theorem betaField_pertHigherEndo_lam {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (u : K → Fin n → (Fin (k + 1) → Fin n) → K)
    (hu0 : u 0 = 0) (hdiff : ∀ β f, DifferentiableAt K (fun t ↦ u t β f) 0) (α : Fin n) :
    have hg0 : pertHigherEndo (u 0) = AlgHom.id K (PertRing n (k + 1) K) := by
      rw [hu0, pertHigherEndo_zero]
    have hdiff_all : ∀ x d,
        DifferentiableAt K (fun t ↦ PertRing.coeff d (pertHigherEndo (u t) x)) 0 :=
      differentiableAt_coeff_pertHigherEndo u hdiff
    betaField (fun t ↦ pertHigherEndo (u t)) hg0 hdiff_all (PertRing.lam α) =
      ∑ f : Fin (k + 1) → Fin n,
        deriv (fun t ↦ u t α f) 0 • ∏ j : Fin (k + 1), PertRing.lam (f j) := by
  intro hg0 hdiff_all
  rw [betaField_eq_linearDerivAtZero]
  simp_rw [pertHigherEndo_lam]
  rw [linearDerivAtZero_add (PertRing.basis n (k + 1) K)
    (fun _ ↦ differentiableAt_const _)
    (differentiableAt_basis_repr_sum (PertRing.basis n (k + 1) K) Finset.univ
      (fun f _ ↦ hdiff α f) _),
    linearDerivAtZero_const, zero_add]
  exact linearDerivAtZero_sum_smul (PertRing.basis n (k + 1) K) Finset.univ
    (fun f _ ↦ hdiff α f) (fun f ↦ ∏ j : Fin (k + 1), PertRing.lam (f j))

/-- Formal partial derivative $\frac{\partial}{\partial \mu^\alpha}$ on
$\mathrm{Pert}_{n,k+1}(\mu)$ as a $K$-linear endomorphism. -/
def formalPartialDeriv (n k : ℕ) (K : Type*) [CommRing K] (α : Fin n) :
    PertRing n (k + 1) K →ₗ[K] PertRing n (k + 1) K :=
  (PertRing.basis n (k + 1) K).constr K fun b ↦
    (b.1 α : K) • ∏ γ : Fin n,
      (PertRing.lam γ : PertRing n (k + 1) K) ^ ((b.1 - Finsupp.single α 1 : Fin n →₀ ℕ) γ)

private theorem formalPartialDeriv_basis {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n)
    (b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 }) :
    formalPartialDeriv n k K α (PertRing.basis n (k + 1) K b) =
      (b.1 α : K) • ∏ γ : Fin n,
        (PertRing.lam γ : PertRing n (k + 1) K) ^ ((b.1 - Finsupp.single α 1 : Fin n →₀ ℕ) γ) :=
  Module.Basis.constr_basis _ K _ b

@[simp]
theorem formalPartialDeriv_lam {n k : ℕ} {K : Type*} [CommRing K] (α β : Fin n) :
    formalPartialDeriv n k K α (PertRing.lam β : PertRing n (k + 1) K) =
      if α = β then 1 else 0 := by
  let b : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 } := ⟨Finsupp.single β 1, by simp⟩
  have hb : PertRing.basis n (k + 1) K b = PertRing.lam β := by
    rw [PertRing.basis_eq_prod_lam, Finset.prod_eq_single β]
    · simp [b]
    · intro γ _ hγ; simp [b, hγ.symm]
    · intro hmem; exact absurd (Finset.mem_univ β) hmem
  rw [← hb, formalPartialDeriv_basis]
  by_cases hαβ : α = β
  · subst hαβ; simp [b]
  · simp [b, hαβ]

private theorem lam_mul_prod_pow {n m : ℕ} {K : Type*} [CommRing K]
    (β : Fin n) (u v : Fin n →₀ ℕ) (huv : ∀ γ : Fin n, v γ = u γ + if γ = β then 1 else 0) :
    (PertRing.lam β : PertRing n m K) * ∏ γ : Fin n, (PertRing.lam γ : PertRing n m K) ^ u γ =
      ∏ γ : Fin n, (PertRing.lam γ : PertRing n m K) ^ v γ := by
  classical
  have hite : (PertRing.lam β : PertRing n m K) =
      ∏ γ : Fin n, if γ = β then PertRing.lam γ else 1 := by simp [Finset.prod_ite_eq']
  rw [hite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  rw [huv γ]
  by_cases hγβ : γ = β <;> simp [hγβ, pow_add, mul_comm]

private theorem proj_formalPartialDeriv_mul_lam {n k : ℕ} {K : Type*} [CommRing K]
    (α β : Fin n) (x : PertRing n (k + 1) K) :
    PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α (x * PertRing.lam β)) =
      PertRing.proj (Nat.le_succ k) x *
        PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α (PertRing.lam β)) +
      PertRing.proj (Nat.le_succ k) (PertRing.lam β) *
        PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α x) := by
  let := Fintype.ofFinite { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 }
  conv_lhs => rw [← (PertRing.basis n (k + 1) K).sum_repr x]
  conv_rhs => rw [← (PertRing.basis n (k + 1) K).sum_repr x]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  by_cases hdeg : b.1.sum (fun _ e ↦ e) ≤ k
  · have hdeg' : (b.1 + Finsupp.single β 1).sum (fun _ e ↦ e) ≤ k + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index (by simp)]; omega
    let b' : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 } :=
      ⟨b.1 + Finsupp.single β 1, hdeg'⟩
    have hmul : PertRing.basis n (k + 1) K b * PertRing.lam β =
        PertRing.basis n (k + 1) K b' := by
      rw [PertRing.basis_eq_prod_lam, PertRing.basis_eq_prod_lam, mul_comm]
      exact lam_mul_prod_pow (m := k + 1) β b.1 b'.1 fun γ ↦ by
        simp [b', Finsupp.single_apply, eq_comm]
    rw [hmul, formalPartialDeriv_basis, formalPartialDeriv_basis, formalPartialDeriv_lam]
    simp only [map_smul, map_prod, map_pow, PertRing.proj_lam, PertRing.basis_eq_prod_lam]
    by_cases hαβ : α = β
    · subst hαβ
      have hb'α : b'.1 α = b.1 α + 1 := by simp [b']
      have hb'sub : ∀ γ : Fin n, (b'.1 - Finsupp.single α 1 : Fin n →₀ ℕ) γ = b.1 γ := fun γ ↦ by
        simp [b']
      simp_rw [hb'α, hb'sub, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      simp only [↓reduceIte, map_one, mul_one]; rw [add_comm]; congr 1
      by_cases hbα : b.1 α = 0
      · simp [hbα]
      · rw [mul_smul_comm]; congr 1
        exact (lam_mul_prod_pow (m := k) α (b.1 - Finsupp.single α 1) b.1 fun γ ↦ by
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hγα : γ = α
          · subst hγα; have := Nat.pos_of_ne_zero hbα; simp; omega
          · simp [hγα, Ne.symm hγα]).symm
    · have hb'α : b'.1 α = b.1 α := by simp [b', hαβ]
      rw [hb'α]; simp only [hαβ, ↓reduceIte, map_zero, mul_zero, zero_add]; rw [mul_smul_comm]
      by_cases hbα : b.1 α = 0
      · simp [hbα]
      · congr 1
        exact (lam_mul_prod_pow (m := k) β (b.1 - Finsupp.single α 1) (b'.1 - Finsupp.single α 1)
          fun γ ↦ by
            dsimp only [b']
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            by_cases hγα : γ = α <;> by_cases hγβ : γ = β
            · subst hγα; exact absurd hγβ hαβ
            · subst hγα; simp [hγβ, Ne.symm hγβ]
            · subst hγβ; simp [Ne.symm hγα]
            · simp [Ne.symm hγα, hγβ, Ne.symm hγβ]).symm
  · have hdeg1 : b.1.sum (fun _ e ↦ e) = k + 1 := by have := b.2; omega
    obtain ⟨f, hf⟩ := exists_tuple_of_sum_eq (k + 1) b.1 hdeg1
    have hmul0 : PertRing.basis n (k + 1) K b * PertRing.lam β = 0 := by
      rw [PertRing.basis_eq_prod_lam, ← hf, prod_pow_tupleCounts]
      let f' : Fin (k + 2) → Fin n := Fin.cons β f
      have hcons : (∏ j : Fin (k + 1), (PertRing.lam (f j) : PertRing n (k + 1) K)) *
          PertRing.lam β = ∏ j : Fin (k + 2), PertRing.lam (f' j) := by
        symm; rw [Fin.prod_univ_succ, mul_comm]; rfl
      rw [hcons, PertRing.prod_lam_eq_zero]
    have hpb0 : PertRing.proj (Nat.le_succ k) (PertRing.basis n (k + 1) K b) = 0 := by
      rw [PertRing.basis_eq_prod_lam, map_prod]; simp_rw [map_pow, PertRing.proj_lam]
      rw [← hf, prod_pow_tupleCounts, PertRing.prod_lam_eq_zero]
    rw [hmul0, map_zero, map_zero, hpb0, zero_mul, zero_add, formalPartialDeriv_basis,
      map_smul, map_prod, PertRing.proj_lam, mul_smul_comm]
    simp_rw [map_pow, PertRing.proj_lam]
    by_cases hbα : b.1 α = 0
    · simp [hbα]
    · let d' : Fin n →₀ ℕ := b.1 - Finsupp.single α 1 + Finsupp.single β 1
      have hsum_d' : d'.sum (fun _ e ↦ e) = k + 1 := by
        have h1 : (b.1 - Finsupp.single α 1 + Finsupp.single α 1 : Fin n →₀ ℕ) = b.1 := by
          ext γ; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hγα
          · subst hγα; have := Nat.pos_of_ne_zero hbα; omega
          · omega
        have hs1 := congrArg (fun z : Fin n →₀ ℕ ↦ z.sum (fun _ e ↦ e)) h1
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index (by simp), hdeg1] at hs1
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index (by simp)]
        omega
      obtain ⟨f', hf'⟩ := exists_tuple_of_sum_eq (k + 1) d' hsum_d'
      have hprod0 : (PertRing.lam β : PertRing n k K) *
          ∏ γ : Fin n, (PertRing.lam γ : PertRing n k K) ^
            ((b.1 - Finsupp.single α 1 : Fin n →₀ ℕ) γ) = 0 := by
        rw [lam_mul_prod_pow (m := k) β (b.1 - Finsupp.single α 1) d'
          (fun γ ↦ by simp [d', Finsupp.single_apply, eq_comm]),
          ← hf', prod_pow_tupleCounts, PertRing.prod_lam_eq_zero]
      rw [hprod0, smul_zero]

/-- Leibniz rule for `formalPartialDeriv` composed with $\pi : \mathrm{Pert}_{n,k+1}(\mu)
\twoheadrightarrow \mathrm{Pert}_{n,k}(\lambda)$. -/
theorem proj_formalPartialDeriv_leibniz {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n)
    (x y : PertRing n (k + 1) K) :
    PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α (x * y)) =
      PertRing.proj (Nat.le_succ k) x *
        PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α y) +
      PertRing.proj (Nat.le_succ k) y *
        PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α x) := by
  have hy_mem : y ∈ Algebra.adjoin K (Set.range (PertRing.lam : Fin n → PertRing n (k + 1) K)) :=
    (PertRing.adjoin_range_lam_eq_top n (k + 1) K).symm ▸ trivial
  induction hy_mem using Algebra.adjoin_induction generalizing x with
  | mem _ h => rcases h with ⟨β, rfl⟩; exact proj_formalPartialDeriv_mul_lam α β x
  | algebraMap r =>
    have h1 : formalPartialDeriv n k K α (1 : PertRing n (k + 1) K) = 0 := by
      let b0 : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 } := ⟨0, by simp⟩
      have hb1 : (1 : PertRing n (k + 1) K) = PertRing.basis n (k + 1) K b0 := by
        rw [PertRing.basis_eq_prod_lam]; simp [b0]
      rw [hb1, formalPartialDeriv_basis]; simp [b0]
    have hmap : formalPartialDeriv n k K α (algebraMap K (PertRing n (k + 1) K) r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    rw [mul_comm x (algebraMap K (PertRing n (k + 1) K) r), ← Algebra.smul_def, map_smul,
      map_smul, hmap, map_zero, mul_zero, zero_add, AlgHom.commutes, ← Algebra.smul_def]
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    rw [mul_add, map_add, map_add, ih₁ x, ih₂ x, map_add, map_add, map_add]; ring
  | mul y₁ y₂ _ _ ih₁ ih₂ =>
    rw [← mul_assoc, ih₂ (x * y₁), ih₁ x, ih₂ y₁, map_mul, map_mul]; ring

private def projPartialDerivDerivation (n k : ℕ) (K : Type*) [CommRing K] (α : Fin n) :
    FigureDerivation (PertRing.proj (n := n) (K := K) (Nat.le_succ k)) where
  toDerivation :=
    { toFun := fun x ↦ ⟨PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α x)⟩
      map_add' := fun _ _ ↦ FigureTarget.ext (by simp)
      map_smul' := fun _ _ ↦ FigureTarget.ext (by rw [FigureTarget.val_smul_base]; simp)
      map_one_eq_zero' := FigureTarget.ext (by
        change PertRing.proj (Nat.le_succ k)
          (formalPartialDeriv n k K α (1 : PertRing n (k + 1) K)) = 0
        let b0 : { d : Fin n →₀ ℕ // d.sum (fun _ e ↦ e) ≤ k + 1 } := ⟨0, by simp⟩
        have hb1 : (1 : PertRing n (k + 1) K) = PertRing.basis n (k + 1) K b0 := by
          rw [PertRing.basis_eq_prod_lam]; simp [b0]
        rw [hb1, formalPartialDeriv_basis]; simp [b0])
      leibniz' := fun x y ↦ FigureTarget.ext (proj_formalPartialDeriv_leibniz α x y) }

/-- Fundamental identity relating the tangent basis $f_\alpha \in T_\pi$ to formal partial
differentiation. -/
theorem tangentBasis_snd_eq_proj_formalPartialDeriv {n k : ℕ} {K : Type*} [CommRing K]
    (α : Fin n) (x : PertRing n (k + 1) K) :
    ((tangentBasis n k K α).toAlgHom x).snd =
      PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α x) := by
  have heq : tangentToFigureEquivDerivation (PertRing.proj (Nat.le_succ k))
      (tangentBasis n k K α) = projPartialDerivDerivation n k K α := by
    refine FigureDerivation.ext (Derivation.ext_of_adjoin_eq_top
      (Set.range (PertRing.lam : Fin n → PertRing n (k + 1) K))
      (PertRing.adjoin_range_lam_eq_top n (k + 1) K) ?_)
    rintro _ ⟨β, rfl⟩
    refine FigureTarget.ext ?_
    change ((tangentBasis n k K α).toAlgHom (PertRing.lam β)).snd =
      PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α (PertRing.lam β))
    simp only [tangentBasis_apply_lam, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, formalPartialDeriv_lam]
    split_ifs <;> simp
  exact congrArg (fun D ↦ (D.toDerivation x).val) heq

/-- Universal $\beta_g$-$\gamma_g$ relation:
$$\gamma_g(f_\alpha) = \sum_{\beta=1}^n \pi\!\left(\frac{\partial \beta_g(\mu^\beta)}
{\partial \mu^\alpha}\right) f_\beta.$$ -/
theorem universal_beta_gamma_relation {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n (k + 1) K →ₐ[K] PertRing n (k + 1) K))
    (hg : ∀ t, (PertRing.proj (n := n) (K := K) (Nat.le_succ k)).comp (g t) =
      PertRing.proj (Nat.le_succ k))
    (hg0 : g 0 = AlgHom.id K (PertRing n (k + 1) K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (α : Fin n) :
    gammaStructure (PertRing.basis n k K) (PertRing.proj (Nat.le_succ k)) g hg
        (differentiableAt_tangent_of_coeff g hdiff) (tangentBasis n k K α) =
      ∑ β : Fin n,
        PertRing.proj (Nat.le_succ k)
          (formalPartialDeriv n k K α (betaField g hg0 hdiff (PertRing.lam β))) •
          tangentBasis n k K β := by
  let π := PertRing.proj (n := n) (K := K) (Nat.le_succ k)
  let γg := gammaStructure (PertRing.basis n k K) π g hg
    (differentiableAt_tangent_of_coeff g hdiff)
  conv_lhs => rw [← (tangentBasis n k K).sum_repr (γg (tangentBasis n k K α))]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  rw [tangentBasis_repr_apply, gammaStructure_apply_snd]
  let L : PertRing n (k + 1) K →ₗ[K] PertRing n k K :=
    π.toLinearMap.comp (formalPartialDeriv n k K α)
  have hcurve : (fun t ↦ ((tangentBasis n k K α).toAlgHom (g t (PertRing.lam β))).snd) =
      fun t ↦ L (g t (PertRing.lam β)) := funext fun t ↦
    tangentBasis_snd_eq_proj_formalPartialDeriv α (g t (PertRing.lam β))
  rw [hcurve, linearDerivAtZero_comp_linearMap (PertRing.basis n (k + 1) K)
    (PertRing.basis n k K) L fun b ↦ by
      simpa only [← PertRing.coeff_eq_basis_repr b] using hdiff (PertRing.lam β) b.1,
    ← betaField_eq_linearDerivAtZero g hg0 hdiff]
  rfl

/-- Matrix form of the universal $\beta_g$-$\gamma_g$ relation in the basis
`tangentBasis n k K`. -/
theorem universal_beta_gamma_matrix {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (g : K → (PertRing n (k + 1) K →ₐ[K] PertRing n (k + 1) K))
    (hg : ∀ t, (PertRing.proj (n := n) (K := K) (Nat.le_succ k)).comp (g t) =
      PertRing.proj (Nat.le_succ k))
    (hg0 : g 0 = AlgHom.id K (PertRing n (k + 1) K))
    (hdiff : ∀ x d, DifferentiableAt K (fun t ↦ PertRing.coeff d (g t x)) 0)
    (α β : Fin n) :
    LinearMap.toMatrix (tangentBasis n k K) (tangentBasis n k K)
        (gammaStructure (PertRing.basis n k K) (PertRing.proj (Nat.le_succ k)) g hg
          (differentiableAt_tangent_of_coeff g hdiff)) β α =
      PertRing.proj (Nat.le_succ k)
        (formalPartialDeriv n k K α (betaField g hg0 hdiff (PertRing.lam β))) := by
  rw [LinearMap.toMatrix_apply, universal_beta_gamma_relation g hg hg0 hdiff α,
    map_sum, finsupp_sum_apply, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    simp [hβ']
  · intro hmem; exact absurd (Finset.mem_univ β) hmem

/-- Specialization of the universal $\beta_g$-$\gamma_g$ relation to `pertHigherEndo (u t)`. -/
theorem universal_beta_gamma_pertHigherEndo {n k : ℕ} {K : Type*} [NontriviallyNormedField K]
    (u : K → Fin n → (Fin (k + 1) → Fin n) → K)
    (hu0 : u 0 = 0) (hdiff : ∀ β f, DifferentiableAt K (fun t ↦ u t β f) 0) (α : Fin n) :
    have hg0 : pertHigherEndo (u 0) = AlgHom.id K (PertRing n (k + 1) K) := by
      rw [hu0, pertHigherEndo_zero]
    have hdiff_all : ∀ x d,
        DifferentiableAt K (fun t ↦ PertRing.coeff d (pertHigherEndo (u t) x)) 0 :=
      differentiableAt_coeff_pertHigherEndo u hdiff
    gammaStructure (PertRing.basis n k K) (PertRing.proj (Nat.le_succ k))
        (fun t ↦ pertHigherEndo (u t)) (fun t ↦ proj_comp_pertHigherEndo (u t))
        (differentiableAt_tangent_pertHigherEndo u hdiff) (tangentBasis n k K α) =
      ∑ β : Fin n,
        PertRing.proj (Nat.le_succ k) (formalPartialDeriv n k K α
          (betaField (fun t ↦ pertHigherEndo (u t)) hg0 hdiff_all (PertRing.lam β))) •
          tangentBasis n k K β := by
  intro hg0 hdiff_all
  exact universal_beta_gamma_relation (fun t ↦ pertHigherEndo (u t))
    (fun t ↦ proj_comp_pertHigherEndo (u t)) hg0 hdiff_all α

/-- Concrete non-vacuous Section 3 witness over $\mathbb{R}$ ($n = 2, k = 1$): for
$u_t(\beta, f) = t$ when $\beta = 0$ and $0$ otherwise, both $\beta_g$ and $\gamma_g$ are nonzero
and satisfy the universal relation on $\mathrm{Pert}_{2,2}(\mu)$. -/
theorem exists_nontrivial_beta_gamma_witness :
    let u : ℝ → Fin 2 → (Fin 2 → Fin 2) → ℝ := fun t β _ ↦ if β = 0 then t else 0
    have hu0 : u 0 = 0 := by ext β f; simp [u]
    have hdiff : ∀ β f, DifferentiableAt ℝ (fun t ↦ u t β f) 0 := fun β _ ↦ by
      by_cases h : β = 0 <;> simp [u, h, differentiableAt_const]
    have hg0 : pertHigherEndo (u 0) = AlgHom.id ℝ (PertRing 2 2 ℝ) := by
      rw [hu0, pertHigherEndo_zero]
    have hdiff_all : ∀ x d,
        DifferentiableAt ℝ (fun t ↦ PertRing.coeff d (pertHigherEndo (u t) x)) 0 :=
      differentiableAt_coeff_pertHigherEndo u hdiff
    betaField (fun t ↦ pertHigherEndo (u t)) hg0 hdiff_all ≠ 0 ∧
      gammaStructure (PertRing.basis 2 1 ℝ) (PertRing.proj (Nat.le_succ 1))
          (fun t ↦ pertHigherEndo (u t)) (fun t ↦ proj_comp_pertHigherEndo (u t))
          (differentiableAt_tangent_pertHigherEndo u hdiff) (tangentBasis 2 1 ℝ 0) ≠ 0 := by
  let u : ℝ → Fin 2 → (Fin 2 → Fin 2) → ℝ := fun t β _ ↦ if β = 0 then t else 0
  have hu0 : u 0 = 0 := by ext β f; simp [u]
  have hdiff : ∀ β f, DifferentiableAt ℝ (fun t ↦ u t β f) 0 := fun β _ ↦ by
    by_cases h : β = 0 <;> simp [u, h, differentiableAt_const]
  have hsymm : ∀ t β f (σ : Equiv.Perm (Fin 2)), u t β (f ∘ ⇑σ) = u t β f := fun _ _ _ _ ↦ rfl
  refine ⟨fun hbeta ↦ ?_, fun hgamma ↦ ?_⟩
  · have hval := DFunLike.congr_fun hbeta (PertRing.lam 0)
    rw [betaField_pertHigherEndo_lam u hu0 hdiff 0, zero_apply] at hval
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    have hsum4 : ∑ f : Fin 2 → Fin 2,
        deriv (fun t ↦ u t 0 f) 0 • ∏ j : Fin 2, (PertRing.lam (f j) : PertRing 2 2 ℝ) =
        (PertRing.lam 0 : PertRing 2 2 ℝ) ^ 2 +
          (2 : ℝ) • ((PertRing.lam 0 : PertRing 2 2 ℝ) * PertRing.lam 1) +
          (PertRing.lam 1 : PertRing 2 2 ℝ) ^ 2 := by
      let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
        { toFun := fun p i ↦ if i = 0 then p.1 else p.2
          invFun := fun f ↦ (f 0, f 1)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have hderiv : ∀ f : Fin 2 → Fin 2, deriv (fun t ↦ u t 0 f) 0 = 1 := fun _ ↦ by simp [u]
      simp_rw [hderiv, one_smul, Fin.prod_univ_two]
      simp only [e, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [two_smul, mul_comm (PertRing.lam 1)]
      ring
    rw [hsum4] at hval
    let b₀ : { d : Fin 2 →₀ ℕ // d.sum (fun _ e ↦ e) ≤ 2 } :=
      ⟨d₀, by simp [d₀, Finsupp.sum_single_index]⟩
    let b₀₁ : { d : Fin 2 →₀ ℕ // d.sum (fun _ e ↦ e) ≤ 2 } :=
      ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]⟩
    let b₁ : { d : Fin 2 →₀ ℕ // d.sum (fun _ e ↦ e) ≤ 2 } :=
      ⟨Finsupp.single 1 2, by simp [Finsupp.sum_single_index]⟩
    have hb₀ : PertRing.basis 2 2 ℝ b₀ = (PertRing.lam 0 : PertRing 2 2 ℝ) ^ 2 := by
      rw [PertRing.basis_eq_prod_lam, Fin.prod_univ_two]; simp [b₀, d₀]
    have hb₀₁ : PertRing.basis 2 2 ℝ b₀₁ =
        (PertRing.lam 0 : PertRing 2 2 ℝ) * PertRing.lam 1 := by
      rw [PertRing.basis_eq_prod_lam, Fin.prod_univ_two]; simp [b₀₁]
    have hb₁ : PertRing.basis 2 2 ℝ b₁ = (PertRing.lam 1 : PertRing 2 2 ℝ) ^ 2 := by
      rw [PertRing.basis_eq_prod_lam, Fin.prod_univ_two]; simp [b₁]
    have hcoeff := congrArg (PertRing.coeff d₀) hval
    rw [PertRing.coeff_add, PertRing.coeff_add, PertRing.coeff_smul, PertRing.coeff_zero,
      ← hb₀, ← hb₀₁, ← hb₁] at hcoeff
    have hne01 : d₀ ≠ b₀₁.1 := fun h ↦ by
      have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
      simp [d₀, b₀₁] at this
    have hne1 : d₀ ≠ b₁.1 := fun h ↦ by
      have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
      simp [d₀, b₁] at this
    have hc0 : PertRing.coeff d₀ (PertRing.basis 2 2 ℝ b₀) = 1 :=
      PertRing.coeff_basis_self b₀
    rw [hc0, PertRing.coeff_basis_ne hne01, PertRing.coeff_basis_ne hne1] at hcoeff
    norm_num at hcoeff
  · rw [gammaStructure_pertHigherEndo u hsymm hdiff 0] at hgamma
    have hrep := congrArg (fun q ↦ (tangentBasis 2 1 ℝ).repr q 0) hgamma
    simp only [map_smul, map_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul,
      finsupp_sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, Algebra.smul_def] at hrep
    rw [Fin.sum_univ_two] at hrep
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero] at hrep
    have hcoeff := congrArg (PertRing.coeff (Finsupp.single 1 1)) hrep
    rw [PertRing.coeff_zero] at hcoeff
    have hderiv : ∀ f : Fin 1 → Fin 2, deriv (fun t ↦ u t 0 (Fin.cons 0 f)) 0 = 1 :=
      fun _ ↦ by simp [u]
    have hlhs : ((1 + 1 : ℕ) : PertRing 2 1 ℝ) *
        ∑ f : Fin 1 → Fin 2,
          (algebraMap ℝ (PertRing 2 1 ℝ)) (deriv (fun t ↦ u t 0 (Fin.cons 0 f)) 0) *
            ∏ j : Fin 1, (PertRing.lam (f j) : PertRing 2 1 ℝ) =
        (2 : ℝ) • ((PertRing.lam 0 : PertRing 2 1 ℝ) + PertRing.lam 1) := by
      simp_rw [hderiv, map_one, one_mul, Fin.prod_univ_one]
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
        (fun f ↦ (PertRing.lam (f 0) : PertRing 2 1 ℝ)) (fun a ↦ PertRing.lam a) (fun _ ↦ rfl)]
      rw [Fin.sum_univ_two, Algebra.smul_def, map_ofNat]
      norm_num
    rw [hlhs] at hcoeff
    simp only [PertRing.coeff_smul, PertRing.coeff_add, PertRing.coeff_lam, le_refl, and_true]
      at hcoeff
    have h01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h; simp at this
    simp [h01] at hcoeff

end Papers.arxiv_2504_12479
