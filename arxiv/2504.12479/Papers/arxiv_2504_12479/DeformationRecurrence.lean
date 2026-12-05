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

public import Papers.arxiv_2504_12479.ChartsAndTangent
public import Papers.arxiv_2504_12479.PolyTaylor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix B: Deformational Recurrence Relations (`arXiv:2504.12479v1`)

This module formalizes Appendix B of Maksim Gritskov and Andrey Losev, *Perturbations vs.
Deformations* (`arXiv:2504.12479v1`): the contrast between solution lifting along
$\mathrm{Def}_{n,k}(\epsilon) \hookrightarrow \mathrm{Def}_{n,k+1}(\epsilon)$ and its failure over
$\mathrm{Pert}_{n,k}(\lambda)$, the step-by-step and multi-step telescopic decomposition of
elements of $\mathrm{Def}_{n,k}(\epsilon)$, the recurrence equations for $F(p) = 0$ and the
formal tangent space $T_r X$, the invertibility of $\langle \partial F(r), \partial F(r) \rangle$,
and both soundness and completeness of the Appendix B tangent recurrence theorem.

## Main declarations

- **Ring chains, grading & solution lifting**: `DefRing.one_notMem_iSup_Icc_gradeSubmodule`,
  `DefRing.aug_comp_incl`, `DefRing.aug_comp_inclLE`, `VarietySolution.mapDefIncl`,
  `PointedVarietySolution.mapDefIncl`, `not_exists_pertRing_section`, `exists_pertSol_no_lift`.
- **Stepwise & telescopic decomposition in $\mathrm{Def}_{n,k}(\epsilon)$**:
  `DefRing.lastConst`, `DefRing.lastCoeff`, `DefRing.decomp_succ`,
  `DefRing.decomp_succ_unique`, `DefRing.decomp_succ_eq_zero_iff`, `DefRing.retractLE`,
  `DefRing.stepCoeff`, `DefRing.partial_telescopic_decomp`, `DefRing.telescopic_decomp`.
- **Recurrence for solutions $F(p) = 0$**: `aeval_add_eq_linear_taylor`,
  `aeval_decomp_succ_eq`, `aeval_decomp_succ_eq_zero_iff`, `aeval_telescopic_eq`,
  `aeval_telescopic_eq_zero_iff`.
- **Appendix B Theorem (tangent space recurrence & unit norm)**: `tangentSubmoduleAlg`,
  `mem_tangentSubmoduleAlg_iff`, `dotProd_polyGradAlg_add`,
  `dotProd_tangent_decomp_succ_eq_zero_iff`, `normSqGradInv`, `mul_normSqGradInv_eq_one`,
  `isUnit_dotProd_polyGradAlg_self`, `recurrenceTangent`,
  `recurrenceTangent_mem_tangentSubmoduleAlg`,
  `exists_recurrenceTangent_eq_of_mem_tangentSubmoduleAlg`,
  `literal_appendixB_sum_fails_for_two_equations`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Appendix A eq. (303) (line
  303) and Appendix B (lines 340–397), including eqs. (345), (349), (355), (357), (361), (365),
  Appendix B Theorem (lines 370–380; cf. `\label{exp}` at line 373) eqs. (374), (378), (385),
  (390), and invertibility eq. (394).

## Formalization Notes

- Appendix A, eq. (303) (`main.tex` line 303) writes the grading decomposition of
  $\mathrm{Def}_{n,k}(\epsilon)$ as $\bigoplus_{m=1}^k \mathrm{Def}_{n,k}^{(m)}(\epsilon)$,
  omitting the $m = 0$ scalar summand (`DefRing.one_notMem_iSup_Icc_gradeSubmodule`); the full
  direct-sum decomposition includes $m = 0$ (`DefRing.instGradeDecomposition`).
- Appendix B, Theorem (lines 370–380; cf. `\label{exp}` at line 373), eqs. (378) and (390)
  (`main.tex` lines 378 & 390) write the tangent recurrence for a single polynomial $F$ with an
  explicit sum $\sum_{B=1}^M$ over $M$ equations, which multiplies the projection term by $M$ when
  $M \ge 2$ (`literal_appendixB_sum_fails_for_two_equations`). `recurrenceTangent` uses the sharp
  single-copy projection coefficient (which matches eqs. (378) and (390) when $M = 1$ and satisfies
  both soundness and completeness for general $F$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_12479

/-! ### Section 1: Solution Lifting Along `DefRing.incl` vs Failure Over `PertRing` -/

/-- Counterexample showing that the positive-degree direct sum $\bigoplus_{m=1}^k
\mathrm{Def}_{n,k}^{(m)}(\epsilon)$ omits the identity element
$1 \in \mathrm{Def}_{n,k}(\epsilon)$ over any nontrivial commutative ring $K$. -/
theorem DefRing.one_notMem_iSup_Icc_gradeSubmodule (n k : ℕ) (K : Type*) [CommRing K]
    [Nontrivial K] :
    (1 : DefRing n k K) ∉ ⨆ m ∈ Finset.Icc 1 k, DefRing.gradeSubmodule n k m K := by
  let S : Submodule K (DefRing n k K) :=
    { carrier := { x | DefRing.coeff (fun _ ↦ none) x = 0 }
      zero_mem' := by
        simpa using DefRing.coeff_smul (fun _ ↦ none) (0 : K) (0 : DefRing n k K)
      add_mem' := fun {x y} hx hy ↦ by
        change DefRing.coeff (fun _ ↦ none) (x + y) = 0
        rw [DefRing.coeff_add, hx, hy, add_zero]
      smul_mem' := fun c {x} hx ↦ by
        change DefRing.coeff (fun _ ↦ none) (c • x) = 0
        rw [DefRing.coeff_smul, hx, mul_zero] }
  have hle : (⨆ m ∈ Finset.Icc 1 k, DefRing.gradeSubmodule n k m K) ≤ S :=
    iSup_le fun m ↦ iSup_le fun hm x hx ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hsc0 : DefRing.supportCount (fun _ : Fin k ↦ (none : Option (Fin n))) = 0 := by
        change (Finset.univ.filter fun _ : Fin k ↦ (none : Option (Fin n)).isSome).card = 0
        simp
      exact (DefRing.mem_gradeSubmodule_iff x).mp hx (fun _ ↦ none) (by omega)
  intro h1
  have h0 : DefRing.coeff (fun _ : Fin k ↦ (none : Option (Fin n))) (1 : DefRing n k K) = 0 :=
    hle h1
  simp at h0

@[simp]
theorem DefRing.aug_comp_incl (n k : ℕ) (K : Type*) [CommRing K] :
    (DefRing.aug (n := n) (k := k + 1) (K := K)).comp (DefRing.incl k) = DefRing.aug := by
  ext i α; simp

@[simp]
theorem DefRing.aug_comp_inclLE {n m k : ℕ} (K : Type*) [CommRing K] (h : m ≤ k) :
    (DefRing.aug (n := n) (k := k) (K := K)).comp (DefRing.inclLE h) = DefRing.aug := by
  ext i α; simp

/-- Lift an unpointed solution over $\mathrm{Def}_{n,k}(\epsilon)$ to a solution over
$\mathrm{Def}_{n,k+1}(\epsilon)$ via `DefRing.incl k`. -/
def VarietySolution.mapDefIncl {K : Type*} [CommRing K] {n k N M : ℕ}
    {F : Fin M → MvPolynomial (Fin N) K} (p : VarietySolution (DefRing n k K) F) :
    VarietySolution (DefRing n (k + 1) K) F where
  val a := DefRing.incl k (p.val a)
  vanishes A := by
    rw [← MvPolynomial.comp_aeval_apply, p.vanishes A, map_zero]

/-- Lift a pointed solution over $\mathrm{Def}_{n,k}(\epsilon)$ to a pointed solution over
$\mathrm{Def}_{n,k+1}(\epsilon)$ via `DefRing.incl k`. -/
def PointedVarietySolution.mapDefIncl {K : Type*} [CommRing K] {n k N M : ℕ}
    {F : Fin M → MvPolynomial (Fin N) K} {xStar : Fin N → K}
    (p : PointedVarietySolution (DefRing n k K) DefRing.aug F xStar) :
    PointedVarietySolution (DefRing n (k + 1) K) DefRing.aug F xStar where
  val a := DefRing.incl k (p.val a)
  vanishes A := by
    rw [← MvPolynomial.comp_aeval_apply, p.vanishes A, map_zero]
  atBase a := by
    rw [← AlgHom.comp_apply, DefRing.aug_comp_incl, p.atBase a]

private theorem exists_tuple_sum_pow_support {σ K : Type*} [CommRing K] (P : MvPolynomial σ K) :
    ∀ (m : ℕ) (d : σ →₀ ℕ), d ∈ (P ^ m).support →
      ∃ g : Fin m → σ →₀ ℕ, (∀ j : Fin m, g j ∈ P.support) ∧ d = ∑ j : Fin m, g j
  | 0, d, hd => by
    rw [pow_zero] at hd
    have h1 : (1 : MvPolynomial σ K) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hd
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
  | m + 1, d, hd => by
    classical
    rw [pow_succ] at hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (P ^ m) P hd)
    obtain ⟨g, hg_mem, rfl⟩ := exists_tuple_sum_pow_support P m d₁ hd₁
    refine ⟨Fin.snoc g d₂, fun j ↦ ?_, by rw [Fin.sum_univ_castSucc]; simp⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> [simpa using hd₂; simpa using hg_mem i]

private theorem finsupp_sum_finset_sum {ι α : Type*} (s : Finset ι) (g : ι → α →₀ ℕ) :
    (∑ j ∈ s, g j).sum (fun _ e ↦ e) = ∑ j ∈ s, (g j).sum (fun _ e ↦ e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih]

private theorem coeff_pow_single_of_zero_notMem {n : ℕ} {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin n) K) (h0 : P.coeff 0 = 0) (α : Fin n) :
    ∀ m : ℕ, (P ^ m).coeff (Finsupp.single α m) = (P.coeff (Finsupp.single α 1)) ^ m
  | 0 => by simp
  | m + 1 => by
    classical
    rw [pow_succ, pow_succ, MvPolynomial.coeff_mul]
    have hsingle : (Finsupp.single α m, Finsupp.single α 1) ∈
        Finset.antidiagonal (Finsupp.single α (m + 1)) := by
      rw [Finset.mem_antidiagonal, ← Finsupp.single_add]
    rw [Finset.sum_eq_single (Finsupp.single α m, Finsupp.single α 1) _
      (fun h ↦ absurd hsingle h)]
    · rw [coeff_pow_single_of_zero_notMem P h0 α m]
    · rintro ⟨u, v⟩ huv hne
      simp only [Finset.mem_antidiagonal] at huv
      by_cases hv : v ∈ P.support
      · have hv_ne : v ≠ 0 := fun h ↦ by subst h; exact MvPolynomial.mem_support_iff.mp hv h0
        obtain ⟨β, hβ⟩ := Finsupp.ne_iff.mp hv_ne
        have huv_β := congrArg (fun d : Fin n →₀ ℕ ↦ d β) huv
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at huv_β
        have hβα : β = α := by
          by_contra hne'
          rw [ite_eq_right_iff.mpr (fun h : α = β ↦ absurd h.symm hne')] at huv_β
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hβ
          omega
        subst hβα
        have huv_sum := congrArg (fun d : Fin n →₀ ℕ ↦ d.sum (fun _ e ↦ e)) huv
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index (by simp)] at huv_sum
        by_cases hu : u ∈ (P ^ m).support
        · have hu_sum : m ≤ u.sum (fun _ e ↦ e) := by
            obtain ⟨g, hg, rfl⟩ := exists_tuple_sum_pow_support P m u hu
            rw [finsupp_sum_finset_sum Finset.univ g]
            have hge1 : ∀ j : Fin m, 1 ≤ (g j).sum (fun _ e ↦ e) := fun j ↦ by
              have hgj0 : g j ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp (hg j) (h ▸ h0)
              obtain ⟨γ, hγ⟩ := Finsupp.ne_iff.mp hgj0
              exact (Nat.pos_of_ne_zero hγ).trans_le
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hγ))
            simpa using Finset.card_nsmul_le_sum Finset.univ
              (fun j ↦ (g j).sum (fun _ e ↦ e)) 1 (fun j _ ↦ hge1 j)
          have hvu : 1 ≤ v.sum (fun _ e ↦ e) := by
            have hvpos : 1 ≤ v β := Nat.pos_of_ne_zero hβ
            exact hvpos.trans
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hβ))
          have hv_sum : v.sum (fun _ e ↦ e) = 1 := by omega
          have hv_eq : v = Finsupp.single β 1 := by
            ext γ
            by_cases hγβ : γ = β
            · subst hγβ
              have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ γ)).trans_eq
                ((Finsupp.sum_fintype v (fun _ e ↦ e) (fun _ ↦ rfl)).symm.trans hv_sum)
              simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hβ ⊢
              omega
            · have hβγ : β ≠ γ := fun h ↦ hγβ h.symm
              have huv_γ := congrArg (fun d : Fin n →₀ ℕ ↦ d γ) huv
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
                ite_eq_right_iff.mpr (fun h : β = γ ↦ absurd h hβγ)] at huv_γ
              simp only [Finsupp.single_apply,
                ite_eq_right_iff.mpr (fun h : β = γ ↦ absurd h hβγ)]
              omega
          have hu_eq : u = Finsupp.single β m := by
            ext γ
            have huv_γ := congrArg (fun d : Fin n →₀ ℕ ↦ d γ) huv
            rw [hv_eq] at huv_γ
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at huv_γ
            by_cases hβγ : β = γ
            · subst hβγ; simp at huv_γ ⊢; omega
            · simp [hβγ] at huv_γ ⊢; omega
          exact absurd (Prod.ext hu_eq hv_eq) hne
        · rw [MvPolynomial.notMem_support_iff.mp hu, zero_mul]
      · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]

/-- Non-existence of a $K$-algebra section $\mathrm{Pert}_{n,k}(\lambda) \to_K
\mathrm{Pert}_{n,k+1}(\lambda)$ of the truncation projection for $n \ge 1, k \ge 1$ over any
nontrivial commutative ring. -/
theorem not_exists_pertRing_section {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ ∃ ι : PertRing n k K →ₐ[K] PertRing n (k + 1) K,
      (PertRing.proj (Nat.le_succ k)).comp ι = AlgHom.id K (PertRing n k K) := by
  rintro ⟨ι, hsec⟩
  let α₀ : Fin n := ⟨0, hn⟩
  obtain ⟨P, hP⟩ := Ideal.Quotient.mkₐ_surjective K (pertIdeal n (k + 1) K) (ι (PertRing.lam α₀))
  change PertRing.mk P = ι (PertRing.lam α₀) at hP
  have hproj : (PertRing.mk P : PertRing n k K) = PertRing.lam α₀ := by
    have hcomp : (PertRing.proj (Nat.le_succ k) (n := n) (K := K)).comp PertRing.mk =
        PertRing.mk := by
      ext α; simp
    calc (PertRing.mk P : PertRing n k K)
        = PertRing.proj (Nat.le_succ k) (PertRing.mk P) :=
          (AlgHom.congr_fun hcomp P).symm
      _ = PertRing.proj (Nat.le_succ k) (ι (PertRing.lam α₀)) := by rw [hP]
      _ = ((PertRing.proj (Nat.le_succ k)).comp ι) (PertRing.lam α₀) := rfl
      _ = PertRing.lam α₀ := by rw [hsec, AlgHom.id_apply]
  have h0 : P.coeff 0 = 0 := by
    have h := congrArg (PertRing.coeff 0) hproj
    rw [PertRing.coeff_mk, PertRing.coeff_lam] at h
    have h0le : (0 : Fin n →₀ ℕ).sum (fun _ e ↦ e) ≤ k := by simp
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single α₀ 1 := fun heq ↦ by
      have := congrArg (fun d : Fin n →₀ ℕ ↦ d α₀) heq; simp at this
    simpa [h0le, hne] using h
  have h1 : P.coeff (Finsupp.single α₀ 1) = 1 := by
    have h := congrArg (PertRing.coeff (Finsupp.single α₀ 1)) hproj
    rw [PertRing.coeff_mk, PertRing.coeff_lam] at h
    simpa [hk] using h
  have hpow0 : (PertRing.mk (P ^ (k + 1)) : PertRing n (k + 1) K) = 0 := by
    rw [map_pow, hP, ← map_pow, PertRing.pow_lam_eq_zero, map_zero]
  have hcoeff := congrArg (PertRing.coeff (Finsupp.single α₀ (k + 1))) hpow0
  rw [PertRing.coeff_mk, coeff_pow_single_of_zero_notMem P h0 α₀ (k + 1), h1, one_pow] at hcoeff
  have hkle : (Finsupp.single α₀ (k + 1) : Fin n →₀ ℕ).sum (fun _ e ↦ e) ≤ k + 1 := by
    rw [Finsupp.sum_single_index (by simp)]
  have hz : PertRing.coeff (Finsupp.single α₀ (k + 1)) (0 : PertRing n (k + 1) K) = 0 := by
    simpa using PertRing.coeff_smul (Finsupp.single α₀ (k + 1)) (0 : K) (0 : PertRing n (k + 1) K)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkle h), hz] at hcoeff
  exact one_ne_zero hcoeff

/-- Concrete obstruction to lifting perturbative solutions: over $\mathrm{Pert}_{1,1}(K)$,
$p(\lambda) = \lambda^0$ solves $(x^0)^2 = 0$, whereas no solution $q$ over
$\mathrm{Pert}_{1,2}(K)$ projects to $p$ under `PertRing.proj (Nat.le_succ 1)`. -/
theorem exists_pertSol_no_lift (K : Type*) [CommRing K] [Nontrivial K] :
    let F : Fin 1 → MvPolynomial (Fin 1) K := fun _ ↦ MvPolynomial.X 0 ^ 2
    ∃ p : PointedVarietySolution (PertRing 1 1 K) PertRing.aug F 0,
      ¬ ∃ q : PointedVarietySolution (PertRing 1 2 K) PertRing.aug F 0,
        ∀ a : Fin 1, PertRing.proj (Nat.le_succ 1) (q.val a) = p.val a := by
  refine ⟨⟨fun _ ↦ PertRing.lam 0, fun _ ↦ ?_, fun _ ↦ by simp⟩, ?_⟩
  · rw [map_pow, MvPolynomial.aeval_X]
    exact PertRing.pow_lam_eq_zero (n := 1) (k := 1) (K := K) 0
  · rintro ⟨q, hq⟩
    obtain ⟨P, hP⟩ := Ideal.Quotient.mkₐ_surjective K (pertIdeal 1 2 K) (q.val 0)
    change PertRing.mk P = q.val 0 at hP
    have hproj : (PertRing.mk P : PertRing 1 1 K) = PertRing.lam 0 := by
      have hq0 := hq 0
      change PertRing.proj (Nat.le_succ 1) (q.val 0) = PertRing.lam 0 at hq0
      rw [← hP] at hq0
      have hcomp : (PertRing.proj (Nat.le_succ 1) (n := 1) (K := K)).comp PertRing.mk =
          PertRing.mk := by
        ext α; simp
      rwa [← AlgHom.comp_apply, hcomp] at hq0
    have h0 : P.coeff 0 = 0 := by
      have h := congrArg (PertRing.coeff 0) hproj
      rw [PertRing.coeff_mk, PertRing.coeff_lam] at h
      have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun heq ↦ by
        have := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) heq; simp at this
      simpa [hne] using h
    have h1 : P.coeff (Finsupp.single 0 1) = 1 := by
      have h := congrArg (PertRing.coeff (Finsupp.single 0 1)) hproj
      rw [PertRing.coeff_mk, PertRing.coeff_lam] at h
      simpa using h
    have hq0 : (PertRing.mk (P ^ 2) : PertRing 1 2 K) = 0 := by
      have hv : MvPolynomial.aeval q.val (MvPolynomial.X 0 ^ 2) = 0 := q.vanishes 0
      rw [map_pow, MvPolynomial.aeval_X, ← hP, ← map_pow] at hv
      exact hv
    have hcoeff := congrArg (PertRing.coeff (Finsupp.single 0 2)) hq0
    rw [PertRing.coeff_mk, coeff_pow_single_of_zero_notMem P h0 0 2, h1, one_pow] at hcoeff
    have h2le : (Finsupp.single (0 : Fin 1) 2).sum (fun _ e ↦ e) ≤ 2 := by
      rw [Finsupp.sum_single_index (by simp)]
    have hz : PertRing.coeff (Finsupp.single 0 2) (0 : PertRing 1 2 K) = 0 := by
      simpa using PertRing.coeff_smul (Finsupp.single 0 2) (0 : K) (0 : PertRing 1 2 K)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2le h), hz] at hcoeff
    exact one_ne_zero hcoeff

/-! ### Section 2: Step-by-Step and Telescopic Decomposition of `DefRing` -/

private def defInit {n k : ℕ} (f : Fin (k + 1) → Option (Fin n)) : Fin k → Option (Fin n) :=
  fun i ↦ f i.castSucc

private theorem snoc_defInit_none {n k : ℕ} (f : Fin (k + 1) → Option (Fin n))
    (hf : f (Fin.last k) = none) : Fin.snoc (defInit f) none = f := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [hf]
  · simp [defInit]

private theorem snoc_defInit_some {n k : ℕ} (f : Fin (k + 1) → Option (Fin n)) (α : Fin n)
    (hf : f (Fin.last k) = some α) : Fin.snoc (defInit f) (some α) = f := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [hf]
  · simp [defInit]

private theorem incl_basis {n k : ℕ} {K : Type*} [CommRing K] (g : Fin k → Option (Fin n)) :
    DefRing.incl k (DefRing.basis n k K g) = DefRing.basis n (k + 1) K (Fin.snoc g none) := by
  rw [DefRing.basis_apply, DefRing.basis_apply, map_prod, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Option.elim_none, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc]; cases g i <;> simp

private theorem incl_basis_mul_eps_last {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (α : Fin n) :
    DefRing.incl k (DefRing.basis n k K g) * DefRing.eps (Fin.last k) α =
      DefRing.basis n (k + 1) K (Fin.snoc g (some α)) := by
  rw [DefRing.basis_apply, DefRing.basis_apply, map_prod, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Option.elim_some]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc]; cases g i <;> simp

private theorem defRing_coeff_zero {n k : ℕ} {K : Type*} [CommRing K]
    (f : Fin k → Option (Fin n)) : DefRing.coeff f (0 : DefRing n k K) = 0 := by
  simpa using DefRing.coeff_smul f (0 : K) 0

private theorem defRing_coeff_sum {n k : ℕ} {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : Fin k → Option (Fin n)) (x : ι → DefRing n k K) :
    DefRing.coeff f (∑ j ∈ s, x j) = ∑ j ∈ s, DefRing.coeff f (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [defRing_coeff_zero]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, DefRing.coeff_add, ih]

private theorem defRing_coeff_eq_basis_repr {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (x : DefRing n k K) :
    (DefRing.basis n k K).repr x g = DefRing.coeff g x := by
  conv_rhs => rw [← (DefRing.basis n k K).sum_repr x]
  rw [defRing_coeff_sum, Finset.sum_eq_single g]
  · rw [DefRing.coeff_smul, DefRing.coeff_basis_self, mul_one]
  · intro h _ hhg
    rw [DefRing.coeff_smul, DefRing.coeff_basis_ne (fun heq ↦ hhg heq.symm), mul_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

private theorem coeff_snoc_none_incl {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (x : DefRing n k K) :
    DefRing.coeff (Fin.snoc g none) (DefRing.incl k x) = DefRing.coeff g x := by
  conv_lhs => rw [← (DefRing.basis n k K).sum_repr x, map_sum]
  rw [defRing_coeff_sum, Finset.sum_eq_single g]
  · rw [map_smul, DefRing.coeff_smul, incl_basis, DefRing.coeff_basis_self, mul_one]
    exact defRing_coeff_eq_basis_repr g x
  · intro h _ hhg
    rw [map_smul, DefRing.coeff_smul, incl_basis, DefRing.coeff_basis_ne, mul_zero]
    intro heq
    exact hhg (funext fun i ↦ by simpa using (congrArg (· i.castSucc) heq).symm)
  · intro hg; exact absurd (Finset.mem_univ g) hg

private theorem coeff_snoc_some_incl {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (α : Fin n) (x : DefRing n k K) :
    DefRing.coeff (Fin.snoc g (some α)) (DefRing.incl k x) = 0 := by
  conv_lhs => rw [← (DefRing.basis n k K).sum_repr x, map_sum]
  rw [defRing_coeff_sum]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  rw [map_smul, DefRing.coeff_smul, incl_basis, DefRing.coeff_basis_ne, mul_zero]
  intro heq
  have hlast := congrArg (fun f : Fin (k + 1) → Option (Fin n) ↦ f (Fin.last k)) heq
  simp at hlast

private theorem coeff_snoc_none_incl_mul_eps {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (β : Fin n) (x : DefRing n k K) :
    DefRing.coeff (Fin.snoc g none) (DefRing.incl k x * DefRing.eps (Fin.last k) β) = 0 := by
  conv_lhs => rw [← (DefRing.basis n k K).sum_repr x, map_sum, Finset.sum_mul]
  rw [defRing_coeff_sum]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  have hsmul : ((DefRing.basis n k K).repr x h • DefRing.incl k (DefRing.basis n k K h)) *
      DefRing.eps (Fin.last k) β =
      (DefRing.basis n k K).repr x h •
        (DefRing.incl k (DefRing.basis n k K h) * DefRing.eps (Fin.last k) β) := by
    rw [smul_mul_assoc]
  rw [map_smul, hsmul, DefRing.coeff_smul, incl_basis_mul_eps_last,
    DefRing.coeff_basis_ne, mul_zero]
  intro heq
  have hlast := congrArg (fun f : Fin (k + 1) → Option (Fin n) ↦ f (Fin.last k)) heq
  simp at hlast

private theorem coeff_snoc_some_incl_mul_eps {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (α β : Fin n) (x : DefRing n k K) :
    DefRing.coeff (Fin.snoc g (some α)) (DefRing.incl k x * DefRing.eps (Fin.last k) β) =
      if α = β then DefRing.coeff g x else 0 := by
  conv_lhs => rw [← (DefRing.basis n k K).sum_repr x, map_sum, Finset.sum_mul]
  rw [defRing_coeff_sum]
  have hterm : ∀ h : Fin k → Option (Fin n),
      DefRing.coeff (Fin.snoc g (some α))
        (((DefRing.basis n k K).repr x h • DefRing.incl k (DefRing.basis n k K h)) *
          DefRing.eps (Fin.last k) β) =
      if h = g ∧ α = β then (DefRing.basis n k K).repr x g else 0 := fun h ↦ by
    rw [smul_mul_assoc, DefRing.coeff_smul, incl_basis_mul_eps_last]
    by_cases hαβ : α = β
    · subst hαβ
      by_cases hhg : h = g
      · subst hhg; simp
      · have hne : (Fin.snoc g (some α) : Fin (k + 1) → Option (Fin n)) ≠
            Fin.snoc h (some α) := fun heq ↦ hhg <| funext fun i ↦ by
          have hi := congrArg (· i.castSucc) heq
          simpa using hi.symm
        rw [DefRing.coeff_basis_ne hne, mul_zero]
        simp [hhg]
    · have hne : (Fin.snoc g (some α) : Fin (k + 1) → Option (Fin n)) ≠
          Fin.snoc h (some β) := fun heq ↦ hαβ <| Option.some.inj <| by
        have hl := congrArg (· (Fin.last k)) heq
        simpa using hl
      rw [DefRing.coeff_basis_ne hne, mul_zero]
      simp [hαβ]
  simp_rw [map_smul, hterm]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact defRing_coeff_eq_basis_repr g x
  · simp [hαβ]

/-- Leading $\epsilon_k$-independent component $r \in \mathrm{Def}_{n,k}(\epsilon)$ in the step
decomposition $p = r + t_\alpha \epsilon_k^\alpha$. -/
def DefRing.lastConst {n k : ℕ} {K : Type*} [CommRing K]
    (p : DefRing n (k + 1) K) : DefRing n k K :=
  DefRing.retract k p

/-- Coefficient $t_\alpha \in \mathrm{Def}_{n,k}(\epsilon)$ of $\epsilon_k^\alpha$ in the step
decomposition $p = r + t_\alpha \epsilon_k^\alpha$. -/
def DefRing.lastCoeff {n k : ℕ} {K : Type*} [CommRing K] (α : Fin n)
    (p : DefRing n (k + 1) K) : DefRing n k K :=
  ∑ g : Fin k → Option (Fin n),
    DefRing.coeff (Fin.snoc g (some α)) p • DefRing.basis n k K g

private theorem coeff_lastConst {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (p : DefRing n (k + 1) K) :
    DefRing.coeff g (DefRing.lastConst p) = DefRing.coeff (Fin.snoc g none) p := by
  dsimp only [DefRing.lastConst]
  conv_lhs => rw [← (DefRing.basis n (k + 1) K).sum_repr p, map_sum]
  rw [defRing_coeff_sum, Finset.sum_eq_single (Fin.snoc g none)]
  · have hret : DefRing.retract k (DefRing.basis n (k + 1) K (Fin.snoc g none)) =
        DefRing.basis n k K g := by
      rw [← incl_basis]; exact AlgHom.congr_fun (DefRing.retract_comp_incl k) _
    rw [map_smul, DefRing.coeff_smul, hret, DefRing.coeff_basis_self, mul_one]
    exact defRing_coeff_eq_basis_repr (Fin.snoc g none) p
  · intro f _ hfg
    rw [map_smul, DefRing.coeff_smul]
    rcases hf : f (Fin.last k) with _ | α
    · have hret : DefRing.retract k (DefRing.basis n (k + 1) K f) =
          DefRing.basis n k K (defInit f) := by
        conv_lhs => rw [← snoc_defInit_none f hf, ← incl_basis]
        exact AlgHom.congr_fun (DefRing.retract_comp_incl k) (DefRing.basis n k K (defInit f))
      rw [hret, DefRing.coeff_basis_ne, mul_zero]
      intro heq; exact hfg (by rw [← snoc_defInit_none f hf, heq])
    · have hret : DefRing.retract k (DefRing.basis n (k + 1) K f) = 0 := by
        rw [← snoc_defInit_some f α hf, ← incl_basis_mul_eps_last, map_mul,
          DefRing.retract_eps_last, mul_zero]
      rw [hret, defRing_coeff_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem coeff_lastCoeff {n k : ℕ} {K : Type*} [CommRing K]
    (g : Fin k → Option (Fin n)) (α : Fin n) (p : DefRing n (k + 1) K) :
    DefRing.coeff g (DefRing.lastCoeff α p) = DefRing.coeff (Fin.snoc g (some α)) p := by
  dsimp only [DefRing.lastCoeff]
  rw [defRing_coeff_sum, Finset.sum_eq_single g]
  · rw [DefRing.coeff_smul, DefRing.coeff_basis_self, mul_one]
  · intro h _ hhg; rw [DefRing.coeff_smul, DefRing.coeff_basis_ne hhg.symm, mul_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Canonical step decomposition of `p : DefRing n (k + 1) K` over `DefRing n k K`. -/
theorem DefRing.decomp_succ {n k : ℕ} {K : Type*} [CommRing K] (p : DefRing n (k + 1) K) :
    p = DefRing.incl k (DefRing.lastConst p) +
      ∑ α : Fin n, DefRing.incl k (DefRing.lastCoeff α p) * DefRing.eps (Fin.last k) α := by
  apply DefRing.ext_coeff; intro f
  rw [DefRing.coeff_add, defRing_coeff_sum]
  rcases hf : f (Fin.last k) with _ | α
  · rw [← snoc_defInit_none f hf, coeff_snoc_none_incl, coeff_lastConst]
    have hzero : (∑ β : Fin n, DefRing.coeff (Fin.snoc (defInit f) none)
        (DefRing.incl k (DefRing.lastCoeff β p) * DefRing.eps (Fin.last k) β)) = 0 :=
      Finset.sum_eq_zero fun β _ ↦
        coeff_snoc_none_incl_mul_eps (defInit f) β (DefRing.lastCoeff β p)
    rw [hzero, add_zero]
  · rw [← snoc_defInit_some f α hf, coeff_snoc_some_incl, zero_add]
    simp_rw [coeff_snoc_some_incl_mul_eps, coeff_lastCoeff]
    simp

private theorem lastConst_incl_add_sum {n k : ℕ} {K : Type*} [CommRing K]
    (r : DefRing n k K) (t : Fin n → DefRing n k K) :
    DefRing.lastConst
      (DefRing.incl k r + ∑ α : Fin n, DefRing.incl k (t α) * DefRing.eps (Fin.last k) α) =
      r := by
  apply DefRing.ext_coeff; intro g
  rw [coeff_lastConst, DefRing.coeff_add, defRing_coeff_sum, coeff_snoc_none_incl]
  have hzero : (∑ β : Fin n, DefRing.coeff (Fin.snoc g none)
      (DefRing.incl k (t β) * DefRing.eps (Fin.last k) β)) = 0 :=
    Finset.sum_eq_zero fun β _ ↦ coeff_snoc_none_incl_mul_eps g β (t β)
  rw [hzero, add_zero]

private theorem lastCoeff_incl_add_sum {n k : ℕ} {K : Type*} [CommRing K]
    (r : DefRing n k K) (t : Fin n → DefRing n k K) (α : Fin n) :
    DefRing.lastCoeff α
      (DefRing.incl k r + ∑ β : Fin n, DefRing.incl k (t β) * DefRing.eps (Fin.last k) β) =
      t α := by
  apply DefRing.ext_coeff; intro g
  rw [coeff_lastCoeff, DefRing.coeff_add, defRing_coeff_sum, coeff_snoc_some_incl, zero_add]
  simp_rw [coeff_snoc_some_incl_mul_eps]
  simp

/-- Uniqueness of the step decomposition $p = r + t_\alpha \epsilon_k^\alpha$ in
$\mathrm{Def}_{n,k+1}(\epsilon)$. -/
theorem DefRing.decomp_succ_unique {n k : ℕ} {K : Type*} [CommRing K]
    {r₁ r₂ : DefRing n k K} {t₁ t₂ : Fin n → DefRing n k K}
    (h : DefRing.incl k r₁ + ∑ α : Fin n, DefRing.incl k (t₁ α) * DefRing.eps (Fin.last k) α =
      DefRing.incl k r₂ + ∑ α : Fin n, DefRing.incl k (t₂ α) * DefRing.eps (Fin.last k) α) :
    r₁ = r₂ ∧ t₁ = t₂ := by
  refine ⟨?_, funext fun α ↦ ?_⟩
  · simpa [lastConst_incl_add_sum] using congrArg DefRing.lastConst h
  · simpa [lastCoeff_incl_add_sum] using congrArg (DefRing.lastCoeff α) h

/-- Vanishing criterion for the step decomposition $r + t_\alpha \epsilon_k^\alpha$ in
$\mathrm{Def}_{n,k+1}(\epsilon)$. -/
theorem DefRing.decomp_succ_eq_zero_iff {n k : ℕ} {K : Type*} [CommRing K]
    (r : DefRing n k K) (t : Fin n → DefRing n k K) :
    DefRing.incl k r + ∑ α : Fin n, DefRing.incl k (t α) * DefRing.eps (Fin.last k) α = 0 ↔
      r = 0 ∧ ∀ α : Fin n, t α = 0 := by
  constructor
  · intro h
    have hz : (0 : DefRing n (k + 1) K) =
        DefRing.incl k (0 : DefRing n k K) +
          ∑ α : Fin n, DefRing.incl k (0 : DefRing n k K) * DefRing.eps (Fin.last k) α := by
      simp
    obtain ⟨hr, ht⟩ := DefRing.decomp_succ_unique (h.trans hz)
    exact ⟨hr, fun α ↦ congrFun ht α⟩
  · rintro ⟨rfl, ht⟩; simp [ht]

@[simp]
theorem DefRing.aug_lastConst {n k : ℕ} {K : Type*} [CommRing K] (p : DefRing n (k + 1) K) :
    DefRing.aug (DefRing.lastConst p) = DefRing.aug p := by
  have h := congrArg DefRing.aug (DefRing.decomp_succ p)
  rw [map_add, map_sum, ← AlgHom.comp_apply, DefRing.aug_comp_incl] at h
  have hzero : (∑ α : Fin n,
      DefRing.aug (DefRing.incl k (DefRing.lastCoeff α p) * DefRing.eps (Fin.last k) α)) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by simp
  rw [hzero, add_zero] at h
  exact h.symm

/-- Canonical truncation homomorphism $\mathrm{Def}_{n,k}(\epsilon) \twoheadrightarrow_K
\mathrm{Def}_{n,m}(\epsilon)$ killing $\epsilon_j^\alpha$ for $j \ge m$ ($m \le k$). -/
def DefRing.retractLE {n m k : ℕ} {K : Type*} [CommRing K] (_h : m ≤ k) :
    DefRing n k K →ₐ[K] DefRing n m K :=
  DefRing.lift (fun j α ↦ if hj : j.1 < m then DefRing.eps ⟨j.1, hj⟩ α else 0)
    fun j α β ↦ by
      split_ifs with hj
      · exact DefRing.eps_mul_eps ⟨j.1, hj⟩ α β
      · exact mul_zero 0

@[simp]
theorem DefRing.retractLE_eps_of_lt {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k)
    {j : Fin k} (hj : j.1 < m) (α : Fin n) :
    DefRing.retractLE h (DefRing.eps j α : DefRing n k K) = DefRing.eps ⟨j.1, hj⟩ α := by
  rw [DefRing.retractLE, DefRing.lift_eps, dite_eq_left hj]

@[simp]
theorem DefRing.retractLE_eps_of_le {n m k : ℕ} {K : Type*} [CommRing K] (h : m ≤ k)
    {j : Fin k} (hj : m ≤ j.1) (α : Fin n) :
    DefRing.retractLE h (DefRing.eps j α : DefRing n k K) = 0 := by
  rw [DefRing.retractLE, DefRing.lift_eps, dite_eq_right (Nat.not_lt.mpr hj)]

@[simp]
theorem DefRing.retractLE_refl (n k : ℕ) (K : Type*) [CommRing K] :
    DefRing.retractLE (n := n) (K := K) (le_refl k) = AlgHom.id K (DefRing n k K) := by
  ext j α; simp [j.2]

@[simp]
theorem DefRing.inclLE_refl (n k : ℕ) (K : Type*) [CommRing K] :
    DefRing.inclLE (n := n) (K := K) (le_refl k) = AlgHom.id K (DefRing n k K) := by
  ext j α; simp

@[simp]
theorem DefRing.aug_comp_retractLE {n m k : ℕ} (K : Type*) [CommRing K] (h : m ≤ k) :
    (DefRing.aug (n := n) (k := m) (K := K)).comp (DefRing.retractLE h) = DefRing.aug := by
  ext j α
  by_cases hj : j.1 < m
  · simp [hj]
  · simp [Nat.le_of_not_lt hj]

theorem DefRing.retract_comp_retractLE {n m k : ℕ} {K : Type*} [CommRing K]
    (hm : m + 1 ≤ k) :
    (DefRing.retract (n := n) m (K := K)).comp (DefRing.retractLE hm) =
      DefRing.retractLE (Nat.le_of_succ_le hm) := by
  ext j α
  by_cases hj : j.1 < m + 1
  · rw [AlgHom.comp_apply, DefRing.retractLE_eps_of_lt hm hj]
    by_cases hj' : j.1 < m
    · have hcast : (⟨j.1, hj⟩ : Fin (m + 1)) = (⟨j.1, hj'⟩ : Fin m).castSucc := rfl
      rw [hcast, DefRing.retract_eps_castSucc, DefRing.retractLE_eps_of_lt _ hj']
    · have hjeq : j.1 = m := by omega
      have hlast : (⟨j.1, hj⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hjeq
      rw [hlast, DefRing.retract_eps_last,
        DefRing.retractLE_eps_of_le _ (Nat.le_of_eq hjeq.symm)]
  · have hjge1 : m + 1 ≤ j.1 := Nat.le_of_not_lt hj
    have hjge : m ≤ j.1 := Nat.le_trans (Nat.le_succ m) hjge1
    rw [AlgHom.comp_apply, DefRing.retractLE_eps_of_le hm hjge1, map_zero,
      DefRing.retractLE_eps_of_le _ hjge]

theorem DefRing.retractLE_comp_retractLE {n i m k : ℕ} {K : Type*} [CommRing K]
    (him : i ≤ m) (hmk : m ≤ k) :
    (DefRing.retractLE (n := n) (K := K) him).comp (DefRing.retractLE hmk) =
      DefRing.retractLE (Nat.le_trans him hmk) := by
  ext j α
  by_cases hji : j.1 < i
  · have hjm : j.1 < m := Nat.lt_of_lt_of_le hji him
    rw [AlgHom.comp_apply, DefRing.retractLE_eps_of_lt hmk hjm,
      DefRing.retractLE_eps_of_lt him hji, DefRing.retractLE_eps_of_lt _ hji]
  · have hij : i ≤ j.1 := Nat.le_of_not_lt hji
    rw [DefRing.retractLE_eps_of_le _ hij, AlgHom.comp_apply]
    by_cases hjm : j.1 < m
    · rw [DefRing.retractLE_eps_of_lt hmk hjm, DefRing.retractLE_eps_of_le him hij]
    · rw [DefRing.retractLE_eps_of_le hmk (Nat.le_of_not_lt hjm), map_zero]

theorem DefRing.inclLE_comp_incl {n m k : ℕ} {K : Type*} [CommRing K] (hm : m + 1 ≤ k) :
    (DefRing.inclLE (n := n) (K := K) hm).comp (DefRing.incl m) =
      DefRing.inclLE (Nat.le_of_succ_le hm) := by
  ext j α; simp

theorem DefRing.inclLE_zero_retractLE {n k : ℕ} {K : Type*} [CommRing K] (p : DefRing n k K) :
    DefRing.inclLE (Nat.zero_le k) (DefRing.retractLE (Nat.zero_le k) p) =
      algebraMap K (DefRing n k K) (DefRing.aug p) := by
  have hcomp : (DefRing.inclLE (n := n) (K := K) (Nat.zero_le k)).comp
      (DefRing.retractLE (Nat.zero_le k)) =
      (Algebra.ofId K (DefRing n k K)).comp DefRing.aug := by
    ext j α
    change DefRing.inclLE (Nat.zero_le k) (DefRing.retractLE (Nat.zero_le k) (DefRing.eps j α)) =
      algebraMap K (DefRing n k K) (DefRing.aug (DefRing.eps j α))
    simp
  exact AlgHom.congr_fun hcomp p

/-- The step-$m$ deformational coefficient $p_{m+1,\alpha} \in \mathrm{Def}_{n,m}(\epsilon)$
multiplying $\epsilon_m^\alpha$ in the telescopic expansion of `p : DefRing n k K`. -/
def DefRing.stepCoeff {n k : ℕ} {K : Type*} [CommRing K] (p : DefRing n k K)
    (m : Fin k) (α : Fin n) : DefRing n m.1 K :=
  DefRing.lastCoeff α (DefRing.retractLE m.2 p)

/-- Partial-sum telescopic decomposition up to step $i \le k$ in
$\mathrm{Def}_{n,k}(\epsilon)$. -/
theorem DefRing.partial_telescopic_decomp {n k : ℕ} {K : Type*} [CommRing K]
    (p : DefRing n k K) : ∀ (i : ℕ) (hi : i ≤ k),
    DefRing.inclLE hi (DefRing.retractLE hi p) =
      algebraMap K (DefRing n k K) (DefRing.aug p) +
        ∑ m : Fin i, ∑ α : Fin n,
          DefRing.inclLE (Nat.le_of_lt (Nat.lt_of_lt_of_le m.2 hi))
            (DefRing.stepCoeff p (Fin.castLE hi m) α) *
            DefRing.eps (Fin.castLE hi m) α
  | 0, hi => by
    have h0 : hi = Nat.zero_le k := Subsingleton.elim hi _
    subst h0
    rw [DefRing.inclLE_zero_retractLE p]
    simp
  | i + 1, hi => by
    have hi' : i ≤ k := Nat.le_of_succ_le hi
    have hdecomp := DefRing.decomp_succ (DefRing.retractLE hi p)
    have hlast : DefRing.lastConst (DefRing.retractLE hi p) = DefRing.retractLE hi' p :=
      AlgHom.congr_fun (DefRing.retract_comp_retractLE hi) p
    rw [hlast] at hdecomp
    have hincl := congrArg (DefRing.inclLE hi) hdecomp
    rw [map_add, map_sum,
      show DefRing.inclLE hi (DefRing.incl i (DefRing.retractLE hi' p)) =
        DefRing.inclLE hi' (DefRing.retractLE hi' p) from
        AlgHom.congr_fun (DefRing.inclLE_comp_incl hi) (DefRing.retractLE hi' p)] at hincl
    have hsum : (∑ α : Fin n, DefRing.inclLE hi
        (DefRing.incl i (DefRing.lastCoeff α (DefRing.retractLE hi p)) *
          DefRing.eps (Fin.last i) α)) =
        ∑ α : Fin n,
          DefRing.inclLE (Nat.le_of_lt (Nat.lt_of_lt_of_le (Fin.last i).2 hi))
            (DefRing.stepCoeff p (Fin.castLE hi (Fin.last i)) α) *
            DefRing.eps (Fin.castLE hi (Fin.last i)) α := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_mul, ← AlgHom.comp_apply, DefRing.inclLE_comp_incl hi, DefRing.inclLE_eps]
      rfl
    rw [hincl, hsum, DefRing.partial_telescopic_decomp p i hi', add_assoc,
      Fin.sum_univ_castSucc]
    rfl

/-- Multi-step telescopic decomposition of `p : DefRing n k K` into its scalar term and
successive deformational layers. -/
theorem DefRing.telescopic_decomp {n k : ℕ} {K : Type*} [CommRing K] (p : DefRing n k K) :
    p = algebraMap K (DefRing n k K) (DefRing.aug p) +
      ∑ m : Fin k, ∑ α : Fin n,
        DefRing.inclLE (Nat.le_of_lt m.2) (DefRing.stepCoeff p m α) * DefRing.eps m α := by
  simpa using DefRing.partial_telescopic_decomp p k (le_refl k)

/-! ### Section 3: Recurrence Equations for Solutions $F(p) = 0$ -/

/-- Exact first-order Taylor expansion $F(r + \Delta x) = F(r) + \langle \partial F(r), \Delta x
\rangle$ over any commutative $K$-algebra $R$ when all pairwise products $\Delta x^a \Delta x^b$
vanish. -/
theorem aeval_add_eq_linear_taylor {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r dx : Fin N → R) (hdx : ∀ a b : Fin N, dx a * dx b = 0) :
    MvPolynomial.aeval (fun a ↦ r a + dx a) F =
      MvPolynomial.aeval r F + dotProd (polyGradAlg F r) dx := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [dotProd_def, polyGradAlg_apply]
  | add P Q hP hQ =>
    have hgrad : dotProd (polyGradAlg (P + Q) r) dx =
        dotProd (polyGradAlg P r) dx + dotProd (polyGradAlg Q r) dx := by
      simp [dotProd_def, polyGradAlg_apply, add_mul, Finset.sum_add_distrib]
    rw [map_add, hP, hQ, map_add, hgrad]; ring
  | mul_X P j hP =>
    have hvanish : dotProd (polyGradAlg P r) dx * dx j = 0 := by
      rw [dotProd_def, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, hdx i j, mul_zero]
    have hmulX : dotProd (polyGradAlg (P * MvPolynomial.X j) r) dx =
        dotProd (polyGradAlg P r) dx * r j + MvPolynomial.aeval r P * dx j := by
      classical
      simp only [dotProd_def, polyGradAlg_apply, MvPolynomial.pderiv_mul, map_add, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, map_one,
        map_zero]
      have hsplit : (∑ i : Fin N,
          (if j = i then
              MvPolynomial.aeval r (MvPolynomial.pderiv i P) * r j + MvPolynomial.aeval r P * 1
            else
              MvPolynomial.aeval r (MvPolynomial.pderiv i P) * r j + MvPolynomial.aeval r P * 0) *
            dx i) =
          (∑ i : Fin N, MvPolynomial.aeval r (MvPolynomial.pderiv i P) * dx i * r j) +
            ∑ i : Fin N, if j = i then MvPolynomial.aeval r P * dx i else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hsplit, ← Finset.sum_mul, Finset.sum_ite_eq]; simp
    rw [map_mul, MvPolynomial.aeval_X, hP, map_mul, MvPolynomial.aeval_X, hmulX]
    linear_combination hvanish

private theorem step_eps_mul_eq_zero {N n k : ℕ} {K : Type*} [CommRing K]
    (t₁ t₂ : Fin n → Fin N → DefRing n k K) (a b : Fin N) :
    (∑ α : Fin n, DefRing.incl k (t₁ α a) * DefRing.eps (Fin.last k) α) *
      (∑ β : Fin n, DefRing.incl k (t₂ β b) * DefRing.eps (Fin.last k) β) = 0 := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
    rw [show (DefRing.incl k (t₁ α a) * DefRing.eps (Fin.last k) α) *
        (DefRing.incl k (t₂ β b) * DefRing.eps (Fin.last k) β) =
      (DefRing.incl k (t₁ α a) * DefRing.incl k (t₂ β b)) *
        (DefRing.eps (Fin.last k) α * DefRing.eps (Fin.last k) β) by ring,
      DefRing.eps_mul_eps, mul_zero]

private theorem dotProd_incl_sum_eps {N n k : ℕ} {K : Type*} [CommRing K]
    (u : Fin N → DefRing n k K) (t : Fin n → Fin N → DefRing n k K) :
    dotProd (fun a ↦ DefRing.incl k (u a))
      (fun a ↦ ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α) =
      ∑ α : Fin n, DefRing.incl k (dotProd u (t α)) * DefRing.eps (Fin.last k) α := by
  simp only [dotProd_def, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private theorem polyGradAlg_incl {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K) (i : Fin N) :
    polyGradAlg F (fun a ↦ DefRing.incl k (r a)) i = DefRing.incl k (polyGradAlg F r i) :=
  (MvPolynomial.comp_aeval_apply r (DefRing.incl k) (MvPolynomial.pderiv i F)).symm

/-- Step-by-step evaluation of a polynomial $F$ on a decomposed element
$p = \mathrm{incl}_k(r) + \sum_\alpha \mathrm{incl}_k(t_\alpha) \epsilon_k^\alpha \in
\mathrm{Def}_{n,k+1}(\epsilon)$. -/
theorem aeval_decomp_succ_eq {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (t : Fin n → Fin N → DefRing n k K) :
    MvPolynomial.aeval
      (fun a ↦ DefRing.incl k (r a) +
        ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α) F =
      DefRing.incl k (MvPolynomial.aeval r F) +
        ∑ α : Fin n,
          DefRing.incl k (dotProd (polyGradAlg F r) (t α)) * DefRing.eps (Fin.last k) α := by
  rw [aeval_add_eq_linear_taylor F _ _ (step_eps_mul_eq_zero t t)]
  have hcomp : MvPolynomial.aeval (fun a ↦ DefRing.incl k (r a)) F =
      DefRing.incl k (MvPolynomial.aeval r F) :=
    (MvPolynomial.comp_aeval_apply r (DefRing.incl k) F).symm
  rw [hcomp, show polyGradAlg F (fun a ↦ DefRing.incl k (r a)) =
    fun i ↦ DefRing.incl k (polyGradAlg F r i) from funext (polyGradAlg_incl F r),
    dotProd_incl_sum_eps]

/-- One-step recurrence equivalence for $F(p) = 0$ over $\mathrm{Def}_{n,k+1}(\epsilon)$:
$\mathrm{incl}_k(r) + \sum_\alpha \mathrm{incl}_k(t_\alpha)\epsilon_k^\alpha$ solves $F = 0$ if
and only if $r$ solves $F = 0$ over $\mathrm{Def}_{n,k}(\epsilon)$ and each $t_\alpha$ satisfies
$\langle \partial F(r), t_\alpha \rangle = 0$. -/
theorem aeval_decomp_succ_eq_zero_iff {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (t : Fin n → Fin N → DefRing n k K) :
    MvPolynomial.aeval
      (fun a ↦ DefRing.incl k (r a) +
        ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α) F = 0 ↔
      MvPolynomial.aeval r F = 0 ∧
        ∀ α : Fin n, dotProd (polyGradAlg F r) (t α) = 0 := by
  rw [aeval_decomp_succ_eq, DefRing.decomp_succ_eq_zero_iff]

private theorem lastConst_eq_retractLE {n k : ℕ} {K : Type*} [CommRing K]
    (x : DefRing n (k + 1) K) :
    DefRing.lastConst x = DefRing.retractLE (Nat.le_succ k) x := by
  dsimp only [DefRing.lastConst]
  have h := AlgHom.congr_fun
    (DefRing.retract_comp_retractLE (n := n) (K := K) (le_refl (k + 1))) x
  simpa [DefRing.retractLE_refl] using h

private theorem lastCoeff_eq_stepCoeff_last {n k : ℕ} {K : Type*} [CommRing K]
    (α : Fin n) (x : DefRing n (k + 1) K) :
    DefRing.lastCoeff α x = DefRing.stepCoeff x (Fin.last k) α := by
  dsimp only [DefRing.stepCoeff]
  have h : DefRing.retractLE (Fin.last k).2 x = x := by
    have hrefl : (Fin.last k).2 = le_refl (k + 1) := Subsingleton.elim _ _
    rw [hrefl, DefRing.retractLE_refl]; rfl
  rw [h]

/-- Telescopic equation for $F(p)$ over $\mathrm{Def}_{n,k}(\epsilon)$. -/
theorem aeval_telescopic_eq {N n : ℕ} {K : Type*} [CommRing K] :
    ∀ {k : ℕ} (F : MvPolynomial (Fin N) K) (p : Fin N → DefRing n k K),
      MvPolynomial.aeval p F =
        algebraMap K (DefRing n k K) (MvPolynomial.eval (fun a ↦ DefRing.aug (p a)) F) +
          ∑ m : Fin k, ∑ α : Fin n,
            DefRing.inclLE (Nat.le_of_lt m.2)
              (dotProd (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.2) (p a)))
                (fun a ↦ DefRing.stepCoeff (p a) m α)) *
              DefRing.eps m α
  | 0, F, p => by
    have hp : p = fun a ↦ algebraMap K (DefRing n 0 K) (DefRing.aug (p a)) := funext fun a ↦ by
      have h0 := DefRing.inclLE_zero_retractLE (p a)
      simpa using h0
    rw [hp, aeval_comp_algebraMap]
    simp
  | k + 1, F, p => by
    let r : Fin N → DefRing n k K := fun a ↦ DefRing.lastConst (p a)
    let t : Fin n → Fin N → DefRing n k K := fun α a ↦ DefRing.lastCoeff α (p a)
    have hp : p = fun a ↦ DefRing.incl k (r a) +
        ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α :=
      funext fun a ↦ DefRing.decomp_succ (p a)
    have haug : (fun a ↦ DefRing.aug (r a)) = fun a ↦ DefRing.aug (p a) :=
      funext fun a ↦ DefRing.aug_lastConst (p a)
    have hcast : ∀ (m : Fin k) (α : Fin n),
        DefRing.incl (n := n) k
          (DefRing.inclLE (Nat.le_of_lt m.2)
            (dotProd (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.2) (r a)))
              (fun a ↦ DefRing.stepCoeff (r a) m α)) *
            DefRing.eps m α) =
          DefRing.inclLE (Nat.le_of_lt m.castSucc.2)
            (dotProd
              (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.castSucc.2) (p a)))
              (fun a ↦ DefRing.stepCoeff (p a) m.castSucc α)) *
            DefRing.eps m.castSucc α := fun m α ↦ by
      have hcomp : (DefRing.incl (n := n) k (K := K)).comp (DefRing.inclLE (Nat.le_of_lt m.2)) =
          DefRing.inclLE (Nat.le_of_lt m.castSucc.2) := by
        ext j β; simp
      have hr_ret : (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.2) (r a)) =
          fun a ↦ DefRing.retractLE (Nat.le_of_lt m.castSucc.2) (p a) := funext fun a ↦ by
        dsimp only [r]
        rw [lastConst_eq_retractLE]
        exact AlgHom.congr_fun
          (DefRing.retractLE_comp_retractLE (n := n) (K := K)
            (Nat.le_of_lt m.2) (Nat.le_succ k)) (p a)
      have hr_step : (fun a ↦ DefRing.stepCoeff (r a) m α) =
          fun a ↦ DefRing.stepCoeff (p a) m.castSucc α := funext fun a ↦ by
        dsimp only [DefRing.stepCoeff, r]
        rw [lastConst_eq_retractLE]
        exact congrArg (DefRing.lastCoeff α)
          (AlgHom.congr_fun
            (DefRing.retractLE_comp_retractLE (n := n) (K := K) m.2 (Nat.le_succ k)) (p a))
      rw [map_mul, DefRing.incl_eps, ← AlgHom.comp_apply, hcomp, hr_ret, hr_step]
    have hlast : (∑ α : Fin n, DefRing.incl k (dotProd (polyGradAlg F r) (t α)) *
        DefRing.eps (Fin.last k) α) =
        ∑ α : Fin n,
          DefRing.inclLE (Nat.le_of_lt (Fin.last k).2)
            (dotProd
              (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt (Fin.last k).2) (p a)))
              (fun a ↦ DefRing.stepCoeff (p a) (Fin.last k) α)) *
            DefRing.eps (Fin.last k) α := by
      have hr_eq : r = fun a ↦ DefRing.retractLE (Nat.le_of_lt (Fin.last k).2) (p a) :=
        funext fun a ↦ lastConst_eq_retractLE (p a)
      have ht_eq : ∀ α : Fin n, t α = fun a ↦ DefRing.stepCoeff (p a) (Fin.last k) α :=
        fun α ↦ funext fun a ↦ lastCoeff_eq_stepCoeff_last α (p a)
      have hincl_eq : DefRing.incl (n := n) k (K := K) =
          DefRing.inclLE (Nat.le_of_lt (Fin.last k).2) := by
        ext j β; simp; rfl
      simp_rw [← hr_eq, ← ht_eq, hincl_eq]
    conv_lhs => rw [hp]
    rw [aeval_decomp_succ_eq F r t, aeval_telescopic_eq F r, haug, map_add,
      AlgHom.commutes, map_sum]
    simp_rw [map_sum, hcast]
    rw [hlast, add_assoc, Fin.sum_univ_castSucc]

/-- Multi-step recurrence characterization of solutions $F(p) = 0$ over
$\mathrm{Def}_{n,k}(\epsilon)$. -/
theorem aeval_telescopic_eq_zero_iff {N n : ℕ} {K : Type*} [CommRing K] :
    ∀ {k : ℕ} (F : MvPolynomial (Fin N) K) (p : Fin N → DefRing n k K),
      MvPolynomial.aeval p F = 0 ↔
        MvPolynomial.eval (fun a ↦ DefRing.aug (p a)) F = 0 ∧
          ∀ (m : Fin k) (α : Fin n),
            dotProd (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.2) (p a)))
              (fun a ↦ DefRing.stepCoeff (p a) m α) = 0
  | 0, F, p => by
    have hp : p = fun a ↦ algebraMap K (DefRing n 0 K) (DefRing.aug (p a)) := funext fun a ↦ by
      have h0 := DefRing.inclLE_zero_retractLE (p a)
      simpa using h0
    conv_lhs => rw [hp, aeval_comp_algebraMap]
    refine ⟨fun h ↦ ⟨?_, fun m ↦ m.elim0⟩, fun ⟨h, _⟩ ↦ by rw [h, map_zero]⟩
    have haug := congrArg DefRing.aug h
    simpa using haug
  | k + 1, F, p => by
    let r : Fin N → DefRing n k K := fun a ↦ DefRing.lastConst (p a)
    let t : Fin n → Fin N → DefRing n k K := fun α a ↦ DefRing.lastCoeff α (p a)
    have hp : p = fun a ↦ DefRing.incl k (r a) +
        ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α :=
      funext fun a ↦ DefRing.decomp_succ (p a)
    have haug : (fun a ↦ DefRing.aug (r a)) = fun a ↦ DefRing.aug (p a) :=
      funext fun a ↦ DefRing.aug_lastConst (p a)
    have hstep : ∀ (m : Fin k) (α : Fin n),
        dotProd (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.2) (r a)))
          (fun a ↦ DefRing.stepCoeff (r a) m α) =
        dotProd (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.castSucc.2) (p a)))
          (fun a ↦ DefRing.stepCoeff (p a) m.castSucc α) := fun m α ↦ by
      have hr_ret : (fun a ↦ DefRing.retractLE (Nat.le_of_lt m.2) (r a)) =
          fun a ↦ DefRing.retractLE (Nat.le_of_lt m.castSucc.2) (p a) := funext fun a ↦ by
        dsimp only [r]
        rw [lastConst_eq_retractLE]
        exact AlgHom.congr_fun
          (DefRing.retractLE_comp_retractLE (n := n) (K := K)
            (Nat.le_of_lt m.2) (Nat.le_succ k)) (p a)
      have hr_step : (fun a ↦ DefRing.stepCoeff (r a) m α) =
          fun a ↦ DefRing.stepCoeff (p a) m.castSucc α := funext fun a ↦ by
        dsimp only [DefRing.stepCoeff, r]
        rw [lastConst_eq_retractLE]
        exact congrArg (DefRing.lastCoeff α)
          (AlgHom.congr_fun
            (DefRing.retractLE_comp_retractLE (n := n) (K := K) m.2 (Nat.le_succ k)) (p a))
      rw [hr_ret, hr_step]
    have hlast : (∀ α : Fin n, dotProd (polyGradAlg F r) (t α) = 0) ↔
        ∀ α : Fin n,
          dotProd
            (polyGradAlg F (fun a ↦ DefRing.retractLE (Nat.le_of_lt (Fin.last k).2) (p a)))
            (fun a ↦ DefRing.stepCoeff (p a) (Fin.last k) α) = 0 := by
      have hr_eq : r = fun a ↦ DefRing.retractLE (Nat.le_of_lt (Fin.last k).2) (p a) :=
        funext fun a ↦ lastConst_eq_retractLE (p a)
      have ht_eq : ∀ α : Fin n, t α = fun a ↦ DefRing.stepCoeff (p a) (Fin.last k) α :=
        fun α ↦ funext fun a ↦ lastCoeff_eq_stepCoeff_last α (p a)
      simp_rw [← hr_eq, ← ht_eq]
    conv_lhs => rw [hp]
    rw [aeval_decomp_succ_eq_zero_iff F r t, aeval_telescopic_eq_zero_iff F r, haug, hlast]
    simp_rw [hstep, Fin.forall_fin_succ']
    tauto

/-! ### Section 4: Appendix B Theorem on Tangent Space Recurrence & Unit Norm -/

/-- Formal tangent submodule $T_r X = \{ v \in R^N \mid \langle \partial F(r), v \rangle = 0 \}$
over a commutative $K$-algebra $R$. -/
def tangentSubmoduleAlg {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r : Fin N → R) : Submodule R (Fin N → R) where
  carrier := { v : Fin N → R | dotProd (polyGradAlg F r) v = 0 }
  zero_mem' := dotProd_zero_right _
  add_mem' {u v} hu hv := by
    change dotProd (polyGradAlg F r) (u + v) = 0
    rw [dotProd_add_right, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change dotProd (polyGradAlg F r) (c • v) = 0
    rw [dotProd_smul_right, hv, mul_zero]

@[simp]
theorem mem_tangentSubmoduleAlg_iff {N : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (F : MvPolynomial (Fin N) K) (r v : Fin N → R) :
    v ∈ tangentSubmoduleAlg F r ↔ dotProd (polyGradAlg F r) v = 0 :=
  Iff.rfl

/-- Linearization of $\langle \partial F(r + \Delta x), q \rangle$ when all pairwise products
$\Delta x^a \Delta x^b = 0$. -/
theorem dotProd_polyGradAlg_add {N : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (F : MvPolynomial (Fin N) K) (r dx q : Fin N → R) (hdx : ∀ a b : Fin N, dx a * dx b = 0) :
    dotProd (polyGradAlg F (fun a ↦ r a + dx a)) q =
      dotProd (polyGradAlg F r) q + polyHessAlg F r dx q := by
  have hgrad : ∀ i : Fin N,
      polyGradAlg F (fun a ↦ r a + dx a) i =
        polyGradAlg F r i + dotProd (polyGradAlg (MvPolynomial.pderiv i F) r) dx := fun i ↦
    aeval_add_eq_linear_taylor (MvPolynomial.pderiv i F) r dx hdx
  rw [dotProd_def]
  simp_rw [hgrad, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [polyHessAlg_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProd_def, polyGradAlg_apply]
  rw [Finset.sum_mul]

private theorem polyHessAlg_incl {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r v₁ v₂ : Fin N → DefRing n k K) :
    polyHessAlg F (fun a ↦ DefRing.incl k (r a)) (fun a ↦ DefRing.incl k (v₁ a))
        (fun a ↦ DefRing.incl k (v₂ a)) =
      DefRing.incl k (polyHessAlg F r v₁ v₂) := by
  simp only [polyHessAlg_def, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  congr 2
  exact (MvPolynomial.comp_aeval_apply r (DefRing.incl k)
    (MvPolynomial.pderiv i₁ (MvPolynomial.pderiv i₂ F))).symm

private theorem dotProd_incl {N n k : ℕ} {K : Type*} [CommRing K]
    (u v : Fin N → DefRing n k K) :
    dotProd (fun a ↦ DefRing.incl k (u a)) (fun a ↦ DefRing.incl k (v a)) =
      DefRing.incl k (dotProd u v) := by
  simp only [dotProd_def, map_sum, map_mul]

/-- Step expansion of the tangency condition $\langle \partial F(p), q \rangle$ for
$p = \mathrm{incl}_k(r) + \sum_\alpha \mathrm{incl}_k(t_\alpha)\epsilon_k^\alpha$ and
$q = \mathrm{incl}_k(s) + \sum_\alpha \mathrm{incl}_k(v_\alpha)\epsilon_k^\alpha$. -/
theorem dotProd_tangent_decomp_succ_eq {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (t : Fin n → Fin N → DefRing n k K) (s : Fin N → DefRing n k K)
    (v : Fin n → Fin N → DefRing n k K) :
    dotProd
      (polyGradAlg F (fun a ↦ DefRing.incl k (r a) +
        ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α))
      (fun a ↦ DefRing.incl k (s a) +
        ∑ α : Fin n, DefRing.incl k (v α a) * DefRing.eps (Fin.last k) α) =
      DefRing.incl k (dotProd (polyGradAlg F r) s) +
        ∑ α : Fin n,
          DefRing.incl k (dotProd (polyGradAlg F r) (v α) + polyHessAlg F r s (t α)) *
            DefRing.eps (Fin.last k) α := by
  let ir : Fin N → DefRing n (k + 1) K := fun a ↦ DefRing.incl k (r a)
  let dx : Fin N → DefRing n (k + 1) K :=
    fun a ↦ ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α
  let is : Fin N → DefRing n (k + 1) K := fun a ↦ DefRing.incl k (s a)
  let dq : Fin N → DefRing n (k + 1) K :=
    fun a ↦ ∑ α : Fin n, DefRing.incl k (v α a) * DefRing.eps (Fin.last k) α
  change dotProd (polyGradAlg F (fun a ↦ ir a + dx a)) (fun a ↦ is a + dq a) = _
  rw [dotProd_polyGradAlg_add F ir dx (fun a ↦ is a + dq a) (step_eps_mul_eq_zero t t)]
  have h1 : dotProd (polyGradAlg F ir) (fun a ↦ is a + dq a) =
      DefRing.incl k (dotProd (polyGradAlg F r) s) +
        ∑ α : Fin n,
          DefRing.incl k (dotProd (polyGradAlg F r) (v α)) * DefRing.eps (Fin.last k) α := by
    have hpi : (fun a ↦ is a + dq a) = is + dq := rfl
    rw [hpi, dotProd_add_right,
      show polyGradAlg F ir = fun i ↦ DefRing.incl k (polyGradAlg F r i) from
        funext (polyGradAlg_incl F r),
      dotProd_incl, dotProd_incl_sum_eps]
  have h2 : polyHessAlg F ir dx (fun a ↦ is a + dq a) =
      ∑ α : Fin n, DefRing.incl k (polyHessAlg F r s (t α)) * DefRing.eps (Fin.last k) α := by
    have hpi : (fun a ↦ is a + dq a) = is + dq := rfl
    have hdq0 : polyHessAlg F ir dx dq = 0 := by
      rw [polyHessAlg_def]
      exact Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
        rw [mul_assoc, step_eps_mul_eq_zero t v i₁ i₂, mul_zero]
    have hdx_sum : dx =
        ∑ α : Fin n, (fun a ↦ DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α) := by
      ext a
      exact (Finset.sum_apply a Finset.univ
        (fun α a ↦ DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α)).symm
    rw [hpi, polyHessAlg_add_right, hdq0, add_zero, hdx_sum, polyHessAlg_sum_left]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hsmul : (fun a ↦ DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α) =
        (DefRing.eps (Fin.last k) α : DefRing n (k + 1) K) •
          (fun a ↦ DefRing.incl k (t α a)) := by
      ext a; simp [mul_comm]
    rw [hsmul, polyHessAlg_smul_left, polyHessAlg_incl, polyHessAlg_symm F r (t α) s, mul_comm]
  rw [h1, h2]
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  abel

/-- One-step characterization of membership in the formal tangent space $T_p X$ over
$\mathrm{Def}_{n,k+1}(\epsilon)$. -/
theorem dotProd_tangent_decomp_succ_eq_zero_iff {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (t : Fin n → Fin N → DefRing n k K) (s : Fin N → DefRing n k K)
    (v : Fin n → Fin N → DefRing n k K) :
    (fun a ↦ DefRing.incl k (s a) +
      ∑ α : Fin n, DefRing.incl k (v α a) * DefRing.eps (Fin.last k) α) ∈
      tangentSubmoduleAlg F (fun a ↦ DefRing.incl k (r a) +
        ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α) ↔
      s ∈ tangentSubmoduleAlg F r ∧
        ∀ α : Fin n, dotProd (polyGradAlg F r) (v α) + polyHessAlg F r s (t α) = 0 := by
  rw [mem_tangentSubmoduleAlg_iff, dotProd_tangent_decomp_succ_eq,
    DefRing.decomp_succ_eq_zero_iff]
  rfl

/-- Explicit polynomial inverse $\langle \partial F(r), \partial F(r) \rangle^{-1} =
\sum_{j=0}^k (1 - \langle \partial F(r), \partial F(r) \rangle)^j$ in
$\mathrm{Def}_{n,k}(\epsilon)$ when
$\langle \partial F(\mathrm{aug}\, r), \partial F(\mathrm{aug}\, r) \rangle = 1$. -/
def normSqGradInv {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K) : DefRing n k K :=
  ∑ j ∈ Finset.range (k + 1), (1 - dotProd (polyGradAlg F r) (polyGradAlg F r)) ^ j

@[simp]
theorem aug_dotProd_polyGradAlg {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K) :
    DefRing.aug (dotProd (polyGradAlg F r) (polyGradAlg F r)) =
      dotProd (polyGrad F (fun a ↦ DefRing.aug (r a)))
        (polyGrad F (fun a ↦ DefRing.aug (r a))) := by
  simp only [dotProd_def, polyGradAlg_apply, polyGrad_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : ∀ P : MvPolynomial (Fin N) K,
      DefRing.aug (MvPolynomial.aeval r P) = MvPolynomial.eval (fun a ↦ DefRing.aug (r a)) P :=
    fun P ↦ MvPolynomial.comp_aeval_apply r DefRing.aug P
  rw [hcomp]

/-- Inverse identity $\langle \partial F(r), \partial F(r) \rangle \cdot
\mathrm{normSqGradInv}\, F\, r = 1$ in $\mathrm{Def}_{n,k}(\epsilon)$. -/
theorem mul_normSqGradInv_eq_one {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (hgrad : dotProd (polyGrad F (fun a ↦ DefRing.aug (r a)))
      (polyGrad F (fun a ↦ DefRing.aug (r a))) = 1) :
    dotProd (polyGradAlg F r) (polyGradAlg F r) * normSqGradInv F r = 1 := by
  let w : DefRing n k K := 1 - dotProd (polyGradAlg F r) (polyGradAlg F r)
  have hw_aug : DefRing.aug w = 0 := by simp [w, hgrad]
  have hw_pow : w ^ (k + 1) = 0 := DefRing.pow_eq_zero_of_aug_eq_zero hw_aug
  have hgeom := geom_sum_mul_neg w (k + 1)
  rw [hw_pow, sub_zero, mul_comm] at hgeom
  have h1w : 1 - w = dotProd (polyGradAlg F r) (polyGradAlg F r) := by simp [w]
  rwa [h1w] at hgeom

/-- Invertibility of $\langle \partial F(r), \partial F(r) \rangle$ in
$\mathrm{Def}_{n,k}(\epsilon)^\times$ whenever
$\langle \partial F(\mathrm{aug}\, r), \partial F(\mathrm{aug}\, r) \rangle = 1$. -/
theorem isUnit_dotProd_polyGradAlg_self {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (hgrad : dotProd (polyGrad F (fun a ↦ DefRing.aug (r a)))
      (polyGrad F (fun a ↦ DefRing.aug (r a))) = 1) :
    IsUnit (dotProd (polyGradAlg F r) (polyGradAlg F r)) :=
  IsUnit.of_mul_eq_one (normSqGradInv F r) (mul_normSqGradInv_eq_one F r hgrad)

theorem normSqGradInv_eq_unit_inv {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (hgrad : dotProd (polyGrad F (fun a ↦ DefRing.aug (r a)))
      (polyGrad F (fun a ↦ DefRing.aug (r a))) = 1) :
    normSqGradInv F r = ↑((isUnit_dotProd_polyGradAlg_self F r hgrad).unit⁻¹) := by
  apply (isUnit_dotProd_polyGradAlg_self F r hgrad).mul_left_cancel
  rw [mul_normSqGradInv_eq_one F r hgrad, IsUnit.mul_val_inv]

/-- Single-equation deformational tangent recurrence formula:
$$q = s - \epsilon_k^\alpha \frac{\partial^2 F(r)(s, t_\alpha)}
{\langle \partial F(r), \partial F(r) \rangle} \partial F(r) + \epsilon_k^\alpha u_\alpha.$$ -/
def recurrenceTangent {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (t : Fin n → Fin N → DefRing n k K) (s : Fin N → DefRing n k K)
    (u : Fin n → Fin N → DefRing n k K) (a : Fin N) : DefRing n (k + 1) K :=
  DefRing.incl k (s a) +
    ∑ α : Fin n,
      DefRing.incl k
        (-polyHessAlg F r s (t α) * normSqGradInv F r * polyGradAlg F r a + u α a) *
        DefRing.eps (Fin.last k) α

theorem recurrenceTangent_eq_sub_add {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (t : Fin n → Fin N → DefRing n k K) (s : Fin N → DefRing n k K)
    (u : Fin n → Fin N → DefRing n k K) (a : Fin N) :
    recurrenceTangent F r t s u a =
      DefRing.incl k (s a) -
        ∑ α : Fin n,
          DefRing.incl k (polyHessAlg F r s (t α) * normSqGradInv F r * polyGradAlg F r a) *
            DefRing.eps (Fin.last k) α +
        ∑ α : Fin n, DefRing.incl k (u α a) * DefRing.eps (Fin.last k) α := by
  simp only [recurrenceTangent, map_add, map_neg, neg_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  abel

/-- Soundness of the deformational tangent recurrence: for any $s, u_\alpha \in T_r X$, the
vector `recurrenceTangent F r t s u` lies in $T_p X$ for
$p = \mathrm{incl}_k(r) + \sum_\alpha \mathrm{incl}_k(t_\alpha)\epsilon_k^\alpha$. -/
theorem recurrenceTangent_mem_tangentSubmoduleAlg {N n k : ℕ} {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (hgrad : dotProd (polyGrad F (fun a ↦ DefRing.aug (r a)))
      (polyGrad F (fun a ↦ DefRing.aug (r a))) = 1)
    (t : Fin n → Fin N → DefRing n k K)
    (s : tangentSubmoduleAlg F r) (u : Fin n → tangentSubmoduleAlg F r) :
    recurrenceTangent F r t s.1 (fun α ↦ (u α).1) ∈
      tangentSubmoduleAlg F (fun a ↦ DefRing.incl k (r a) +
        ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α) := by
  change (fun a ↦ DefRing.incl k (s.1 a) + ∑ α : Fin n,
      DefRing.incl k (-polyHessAlg F r s.1 (t α) * normSqGradInv F r * polyGradAlg F r a +
        (u α).1 a) * DefRing.eps (Fin.last k) α) ∈
    tangentSubmoduleAlg F (fun a ↦ DefRing.incl k (r a) +
      ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α)
  rw [dotProd_tangent_decomp_succ_eq_zero_iff]
  refine ⟨s.2, fun α ↦ ?_⟩
  let v : Fin N → DefRing n k K :=
    fun a ↦ -polyHessAlg F r s.1 (t α) * normSqGradInv F r * polyGradAlg F r a + (u α).1 a
  have hv_eq : v = (-polyHessAlg F r s.1 (t α) * normSqGradInv F r) • polyGradAlg F r +
      (u α).1 := by
    ext a; simp [v, smul_eq_mul]
  have hnorm : dotProd (polyGradAlg F r) (polyGradAlg F r) * normSqGradInv F r = 1 :=
    mul_normSqGradInv_eq_one F r hgrad
  have huα : dotProd (polyGradAlg F r) (u α).1 = 0 := (u α).2
  change dotProd (polyGradAlg F r) v + polyHessAlg F r s.1 (t α) = 0
  rw [hv_eq, dotProd_add_right, dotProd_smul_right, huα, add_zero]
  linear_combination -polyHessAlg F r s.1 (t α) * hnorm

/-- Completeness of the deformational tangent recurrence: every tangent vector $q \in T_p X$ at
$p = \mathrm{incl}_k(r) + \sum_\alpha \mathrm{incl}_k(t_\alpha)\epsilon_k^\alpha$ has the form
`recurrenceTangent F r t s.1 (fun α ↦ (u α).1)` for some $s, u_\alpha \in T_r X$. -/
theorem exists_recurrenceTangent_eq_of_mem_tangentSubmoduleAlg {N n k : ℕ} {K : Type*}
    [CommRing K] (F : MvPolynomial (Fin N) K) (r : Fin N → DefRing n k K)
    (hgrad : dotProd (polyGrad F (fun a ↦ DefRing.aug (r a)))
      (polyGrad F (fun a ↦ DefRing.aug (r a))) = 1)
    (t : Fin n → Fin N → DefRing n k K)
    (q : tangentSubmoduleAlg F (fun a ↦ DefRing.incl k (r a) +
      ∑ α : Fin n, DefRing.incl k (t α a) * DefRing.eps (Fin.last k) α)) :
    ∃ (s : tangentSubmoduleAlg F r) (u : Fin n → tangentSubmoduleAlg F r),
      q.1 = recurrenceTangent F r t s.1 (fun α ↦ (u α).1) := by
  let s₀ : Fin N → DefRing n k K := fun a ↦ DefRing.lastConst (q.1 a)
  let v₀ : Fin n → Fin N → DefRing n k K := fun α a ↦ DefRing.lastCoeff α (q.1 a)
  have hq_decomp : q.1 = fun a ↦ DefRing.incl k (s₀ a) +
      ∑ α : Fin n, DefRing.incl k (v₀ α a) * DefRing.eps (Fin.last k) α :=
    funext fun a ↦ DefRing.decomp_succ (q.1 a)
  have hq_mem := q.2
  rw [hq_decomp, dotProd_tangent_decomp_succ_eq_zero_iff] at hq_mem
  rcases hq_mem with ⟨hs₀, hv₀⟩
  have hnorm : dotProd (polyGradAlg F r) (polyGradAlg F r) * normSqGradInv F r = 1 :=
    mul_normSqGradInv_eq_one F r hgrad
  let u₀ : Fin n → Fin N → DefRing n k K := fun α a ↦
    v₀ α a + polyHessAlg F r s₀ (t α) * normSqGradInv F r * polyGradAlg F r a
  have hu₀_mem : ∀ α : Fin n, u₀ α ∈ tangentSubmoduleAlg F r := fun α ↦ by
    rw [mem_tangentSubmoduleAlg_iff]
    have hu_eq : u₀ α = v₀ α +
        (polyHessAlg F r s₀ (t α) * normSqGradInv F r) • polyGradAlg F r := by
      ext a; simp [u₀, smul_eq_mul]
    rw [hu_eq, dotProd_add_right, dotProd_smul_right]
    linear_combination hv₀ α + polyHessAlg F r s₀ (t α) * hnorm
  refine ⟨⟨s₀, hs₀⟩, fun α ↦ ⟨u₀ α, hu₀_mem α⟩, ?_⟩
  ext a
  have hv_eq' : ∀ α : Fin n,
      -polyHessAlg F r s₀ (t α) * normSqGradInv F r * polyGradAlg F r a + u₀ α a =
        v₀ α a := fun α ↦ by dsimp only [u₀]; ring
  rw [hq_decomp]
  dsimp only [recurrenceTangent]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hv_eq' α]

/-- Concrete 2-equation counterexample ($N = 3, M = 2, n = 1$) over any characteristic-zero
commutative ring $K$ (including $\mathbb{R}$ and $\mathbb{C}$) to multiplying the single-equation
tangent projection term by an extra factor $\sum_{B=1}^M$: for $F_0(x) = x_0$,
$F_1(x) = x_1 - x_2^2$, base point $x_\star = (0, 0, 0)$, and pointed solution
$p(\epsilon_0) = (0, 0, \epsilon_0)$ of both $F_0(p) = 0$ and $F_1(p) = 0$ with
$\langle \partial F_A(x_\star), \partial F_B(x_\star) \rangle = \delta_{AB}$, the tangent vector
$s = (0, 0, 1) \in T_{x_\star} X_{F_1}$ satisfies `recurrenceTangent (F 1) r t s 0 ∈
tangentSubmoduleAlg (F 1) p` whereas multiplying the projection term by $M = 2$ fails to lie in
`tangentSubmoduleAlg (F 1) p`. -/
theorem literal_appendixB_sum_fails_for_two_equations (K : Type*) [CommRing K] [CharZero K] :
    let F : Fin 2 → MvPolynomial (Fin 3) K := fun A ↦ match A with
      | 0 => MvPolynomial.X 0
      | 1 => MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2
    let xStar : Fin 3 → K := ![0, 0, 0]
    let r : Fin 3 → DefRing 1 0 K := fun a ↦ algebraMap K (DefRing 1 0 K) (xStar a)
    let t : Fin 1 → Fin 3 → DefRing 1 0 K := fun _ ↦ ![0, 0, 1]
    let p : Fin 3 → DefRing 1 1 K := fun a ↦
      DefRing.incl 0 (r a) + ∑ α : Fin 1, DefRing.incl 0 (t α a) * DefRing.eps (Fin.last 0) α
    let s : Fin 3 → DefRing 1 0 K := ![0, 0, 1]
    let qSharp := recurrenceTangent (F 1) r t s 0
    let qLiteral : Fin 3 → DefRing 1 1 K := fun a ↦
      DefRing.incl 0 (s a) -
        ∑ α : Fin 1, ∑ _B : Fin 2,
          DefRing.incl 0
            (polyHessAlg (F 1) r s (t α) * normSqGradInv (F 1) r * polyGradAlg (F 1) r a) *
            DefRing.eps (Fin.last 0) α
    (∀ A : Fin 2, MvPolynomial.aeval p (F A) = 0) ∧
      (∀ A B : Fin 2,
        dotProd (polyGrad (F A) xStar) (polyGrad (F B) xStar) = if A = B then 1 else 0) ∧
      (∀ A : Fin 2, s ∈ tangentSubmoduleAlg (F A) r) ∧
      (∀ A : Fin 2, qSharp ∈ tangentSubmoduleAlg (F A) p) ∧
      qLiteral ∉ tangentSubmoduleAlg (F 1) p := by
  let F : Fin 2 → MvPolynomial (Fin 3) K := fun A ↦ match A with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2
  let xStar : Fin 3 → K := ![0, 0, 0]
  let r : Fin 3 → DefRing 1 0 K := fun a ↦ algebraMap K (DefRing 1 0 K) (xStar a)
  let t : Fin 1 → Fin 3 → DefRing 1 0 K := fun _ ↦ ![0, 0, 1]
  let p : Fin 3 → DefRing 1 1 K := fun a ↦
    DefRing.incl 0 (r a) + ∑ α : Fin 1, DefRing.incl 0 (t α a) * DefRing.eps (Fin.last 0) α
  let s : Fin 3 → DefRing 1 0 K := ![0, 0, 1]
  let qSharp := recurrenceTangent (F 1) r t s 0
  let qLiteral : Fin 3 → DefRing 1 1 K := fun a ↦
    DefRing.incl 0 (s a) -
      ∑ α : Fin 1, ∑ _B : Fin 2,
        DefRing.incl 0
          (polyHessAlg (F 1) r s (t α) * normSqGradInv (F 1) r * polyGradAlg (F 1) r a) *
          DefRing.eps (Fin.last 0) α
  have hgrad1 : polyGrad (F 1) xStar = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [polyGrad_apply, F, xStar, MvPolynomial.pderiv_X]
  have hgrad1_dot : dotProd (polyGrad (F 1) (fun a ↦ DefRing.aug (r a)))
      (polyGrad (F 1) (fun a ↦ DefRing.aug (r a))) = 1 := by
    have haug : (fun a ↦ DefRing.aug (r a)) = xStar := funext fun a ↦ by simp [r]
    rw [haug, hgrad1]; simp [dotProd_def, Fin.sum_univ_three]
  have hs_mem : s ∈ tangentSubmoduleAlg (F 1) r := by
    rw [mem_tangentSubmoduleAlg_iff]
    have hr_grad : polyGradAlg (F 1) r =
        fun a ↦ algebraMap K (DefRing 1 0 K) (polyGrad (F 1) xStar a) :=
      funext (polyGradAlg_algebraMap (F 1) xStar)
    rw [hr_grad, hgrad1]
    simp [dotProd_def, s, Fin.sum_univ_three]
  refine ⟨fun A ↦ ?_, fun A B ↦ ?_, fun A ↦ ?_, fun A ↦ ?_, ?_⟩
  · fin_cases A
    · simp
    · simp [sq]
  · fin_cases A <;> fin_cases B <;>
      simp [dotProd_def, Fin.sum_univ_three, polyGrad_apply, MvPolynomial.pderiv_X]
  · fin_cases A
    · rw [mem_tangentSubmoduleAlg_iff, dotProd_def, Fin.sum_univ_three]
      simp [polyGradAlg_apply, MvPolynomial.pderiv_X]
    · exact hs_mem
  · fin_cases A
    · rw [mem_tangentSubmoduleAlg_iff, dotProd_def, Fin.sum_univ_three]
      have hgrad0 : polyGradAlg (F 0) p = ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [polyGradAlg_apply, F, MvPolynomial.pderiv_X]
      have hr10 : polyGradAlg (F 1) r 0 = 0 := by
        have hr_grad : polyGradAlg (F 1) r =
            fun a ↦ algebraMap K (DefRing 1 0 K) (polyGrad (F 1) xStar a) :=
          funext (polyGradAlg_algebraMap (F 1) xStar)
        rw [hr_grad, hgrad1]; simp
      have hq0 : qSharp 0 = 0 := by simp [qSharp, recurrenceTangent, s, hr10]
      change polyGradAlg (F 0) p 0 * qSharp 0 +
          polyGradAlg (F 0) p 1 * qSharp 1 +
          polyGradAlg (F 0) p 2 * qSharp 2 = 0
      rw [hgrad0, hq0]
      simp
    · exact recurrenceTangent_mem_tangentSubmoduleAlg (F 1) r hgrad1_dot t ⟨s, hs_mem⟩ 0
  · rw [mem_tangentSubmoduleAlg_iff]
    have hp_grad : polyGradAlg (F 1) p = ![0, 1, (-2 : K) • DefRing.eps 0 0] := by
      ext i
      fin_cases i
      · simp [polyGradAlg_apply, F, MvPolynomial.pderiv_X]
      · simp [polyGradAlg_apply, F, MvPolynomial.pderiv_X]
      · simp [polyGradAlg_apply, F, MvPolynomial.pderiv_X, p, r, t, xStar, Algebra.smul_def,
          map_ofNat]
    have hhess_val : polyHessAlg (F 1) r s (t 0) = (-2 : DefRing 1 0 K) := by
      simp [polyHessAlg_def, F, Fin.sum_univ_three, s, t, r, xStar, MvPolynomial.pderiv_X]
    have hnorm_val : normSqGradInv (F 1) r = 1 := by
      have hdd : dotProd (polyGradAlg (F 1) r) (polyGradAlg (F 1) r) = 1 := by
        have hr_grad : polyGradAlg (F 1) r =
            fun a ↦ algebraMap K (DefRing 1 0 K) (polyGrad (F 1) xStar a) :=
          funext (polyGradAlg_algebraMap (F 1) xStar)
        rw [hr_grad, hgrad1]
        simp [dotProd_def, Fin.sum_univ_three]
      simp [normSqGradInv, hdd]
    have hr_grad_1 : polyGradAlg (F 1) r 1 = 1 := by
      have hr_grad : polyGradAlg (F 1) r =
          fun a ↦ algebraMap K (DefRing 1 0 K) (polyGrad (F 1) xStar a) :=
        funext (polyGradAlg_algebraMap (F 1) xStar)
      rw [hr_grad, hgrad1]; simp
    have hq0 : qLiteral 0 = 0 := by
      have hr_grad_0 : polyGradAlg (F 1) r 0 = 0 := by
        have hr_grad : polyGradAlg (F 1) r =
            fun a ↦ algebraMap K (DefRing 1 0 K) (polyGrad (F 1) xStar a) :=
          funext (polyGradAlg_algebraMap (F 1) xStar)
        rw [hr_grad, hgrad1]; simp
      simp [qLiteral, s, hr_grad_0]
    have hq1 : qLiteral 1 = (4 : K) • DefRing.eps 0 0 := by
      simp only [qLiteral, s, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, hhess_val, hnorm_val, hr_grad_1,
        mul_one, map_neg, map_ofNat, Fin.last_zero]
      change (0 : DefRing 1 1 K) - (2 : ℕ) • (-2 * DefRing.eps 0 0) = (4 : K) • DefRing.eps 0 0
      simp only [Algebra.smul_def, map_ofNat]
      ring
    have hq2 : qLiteral 2 = 1 := by
      have hr_grad_2 : polyGradAlg (F 1) r 2 = 0 := by
        have hr_grad : polyGradAlg (F 1) r =
            fun a ↦ algebraMap K (DefRing 1 0 K) (polyGrad (F 1) xStar a) :=
          funext (polyGradAlg_algebraMap (F 1) xStar)
        rw [hr_grad, hgrad1]; simp
      simp [qLiteral, s, hr_grad_2]
    intro hzero
    change dotProd (polyGradAlg (F 1) p) qLiteral = 0 at hzero
    rw [hp_grad, dotProd_def, Fin.sum_univ_three, hq0, hq1, hq2] at hzero
    simp only [Fin.isValue, Matrix.cons_val_zero, mul_zero, zero_add,
      Matrix.cons_val_one, Matrix.head_cons, one_mul, Matrix.cons_val_two, Matrix.tail_cons,
      mul_one] at hzero
    have hcoeff := congrArg (DefRing.coeff (Function.update (fun _ : Fin 1 ↦ none) 0 (some 0)))
      hzero
    rw [DefRing.coeff_add, DefRing.coeff_smul, DefRing.coeff_smul, DefRing.coeff_eps,
      ite_eq_left rfl, defRing_coeff_zero] at hcoeff
    norm_num at hcoeff

end Papers.arxiv_2504_12479
