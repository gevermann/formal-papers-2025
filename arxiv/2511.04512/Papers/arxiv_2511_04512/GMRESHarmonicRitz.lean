module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Pierre Marchand, Axel
   Modave, Timothée Raynaud, "Preconditioning of GMRES for Helmholtz problems with quasimodes",
   arXiv:2511.04512 (v1), https://arxiv.org/abs/2511.04512v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HarmonicRitz

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# GMRES Convergence and Harmonic Ritz Values (`arXiv:2511.04512v1`, Section 2)

Formalizes Section 2 of Dolean--Marchand--Modave--Raynaud (`arXiv:2511.04512v1`) on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), bridging directly to the canonical
Krylov/GMRES and harmonic Ritz infrastructure in `PaperLib`:

1. Linear system `A u = b`, Krylov subspace `krylovSubspace`, residual `gmresResidual`, and
   affine Krylov minimal-residual optimality `gmresIterate_eq_isLeast` (`eq:linsys`, `eq:gmres`).
2. Residual-polynomial minimization `minResidual_eq_isLeast` over `residualPolySet`
   (`eq:minResidual`) and uniqueness prior to Krylov breakdown.
3. Harmonic Ritz values `harmonicRitzValues`, nonvanishing (`zero_notMem_harmonicRitzValues`),
   and exact root count under strict residual decrease
   (`card_harmonicRitzValues_eq_of_gmresResidual_ne`, `def:harmonicRitzValues`).
4. Chebyshev minimax attainment `exists_min_eval_residualPolySet` and the local harmonic Ritz
   GMRES convergence bounds `thm_harmonicRitzValues_general`, `thm_harmonicRitzValues_simple`, and
   `thm_harmonicRitzValues_simple_attained` (`thm:harmonicRitzValues`).
5. Quantitative and uniform near-eigenvalue filter stability `abs_harmonicRitzFilter_sub_one_le`
   and `exists_delta_harmonicRitzFilter_sub_one_lt` (`main.tex`, lines 144--145).
6. Concrete non-normal contraction witness and counterexamples for the three source discrepancies in
   `thm:harmonicRitzValues` (`erratum_repeated_eigenvalues_fin_nine`,
   `erratum_pole_disjointness_fin_four`, `erratum_stagnation_degree_zero_fin_three`).
-/

public section

open Polynomial

namespace Papers.arxiv_2511_04512

open scoped InnerProductSpace ComplexOrder Matrix

/-! ### 1. Linear system, Krylov subspace, and GMRES optimality (`eq:linsys`, `eq:gmres`) -/

section KrylovGMRES
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The order-$l$ Krylov subspace $\mathcal{K}_l(A, r_0) = \mathrm{span}\{r_0, A r_0, \dots,
A^{l-1} r_0\}$ (`main.tex`, line 106). -/
noncomputable def krylovSubspace (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I) (l : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ I) :=
  Module.End.krylovSubspace A.toEuclideanLin r₀ l

/-- Definitional expansion of `krylovSubspace`. -/
theorem krylovSubspace_def (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I) (l : ℕ) :
    krylovSubspace A r₀ l = Module.End.krylovSubspace A.toEuclideanLin r₀ l := by rfl

/-- Span characterization of `krylovSubspace` matching `main.tex` line 106:
$\mathcal{K}_l(A, r_0) = \mathrm{span}\{A^j r_0 \mid j < l\}$. -/
theorem krylovSubspace_eq_span_pow (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I) (l : ℕ) :
    krylovSubspace A r₀ l =
      Submodule.span ℂ {v | ∃ j < l, v = (A.toEuclideanLin ^ j) r₀} := by
  rw [krylovSubspace_def, Module.End.krylovSubspace_def]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, eq_comm]

/-- The $k$-th GMRES residual $r_k = b - A x_k$ (`main.tex`, line 110). -/
noncomputable def gmresResidual (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I) (k : ℕ) :
    EuclideanSpace ℂ I :=
  Matrix.gmresResidual A b x₀ k

/-- Definitional expansion of `gmresResidual`. -/
theorem gmresResidual_def (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I) (k : ℕ) :
    gmresResidual A b x₀ k = Matrix.gmresResidual A b x₀ k := by rfl

/-- The `0`-th GMRES residual equals the initial residual $r_0 = b - A x_0$. -/
@[simp, grind =] theorem gmresResidual_zero (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I) :
    gmresResidual A b x₀ 0 = b - A.toEuclideanLin x₀ :=
  Matrix.gmresResidual_zero A b x₀

/-- Equation `(2)` (`eq:gmres`): for nonsingular $A$, the $l$-th GMRES iterate $x_l$ lies in
$x_0 + \mathcal{K}_l(A, r_0)$ and attains the minimum residual norm $\|b - A x\|_2$ over
$x \in x_0 + \mathcal{K}_l(A, r_0)$. -/
theorem gmresIterate_eq_isLeast {A : Matrix I I ℂ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℂ I) (l : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    A.gmresIterate b x₀ l - x₀ ∈ krylovSubspace A r₀ l ∧
      IsLeast {t : ℝ | ∃ x : EuclideanSpace ℂ I,
          x - x₀ ∈ krylovSubspace A r₀ l ∧ t = ‖b - A.toEuclideanLin x‖}
        ‖gmresResidual A b x₀ l‖ := by
  intro r₀
  refine ⟨?_, ?_⟩
  · rw [krylovSubspace_def]
    exact Matrix.gmresIterate_sub_mem_krylovSubspace hA b x₀ l
  · rw [gmresResidual_def, Matrix.gmresResidual_def]
    simpa only [krylovSubspace_def] using Matrix.isLeast_norm_sub_gmresIterate hA b x₀ l

/-! ### 2. Polynomial minimization (`eq:minResidual`) -/

/-- The set $\mathcal{P}_l^1 = \{q \in \mathbb{C}[X] \mid \deg q \le l,\; q(0) = 1\}$ of
normalized degree-at-most-$l$ residual polynomials (`main.tex`, line 120). -/
def residualPolySet (l : ℕ) : Set ℂ[X] := Polynomial.residualPolySet ℂ l

/-- Definitional expansion of `residualPolySet`. -/
theorem residualPolySet_def (l : ℕ) :
    residualPolySet l = Polynomial.residualPolySet ℂ l := by rfl

/-- Membership characterization for `residualPolySet`. -/
@[simp, grind =] theorem mem_residualPolySet_iff {l : ℕ} {q : ℂ[X]} :
    q ∈ residualPolySet l ↔ q ∈ Polynomial.degreeLE ℂ l ∧ q.eval 0 = 1 :=
  Polynomial.mem_residualPolySet_iff

/-- Equation `(3)` (`eq:minResidual`): $\|r_l\|_2$ is the attained minimum of
$\|q(A) r_0\|_2$ over $q \in \mathcal{P}_l^1$, attained by a residual polynomial
$p_l \in \mathcal{P}_l^1$ satisfying $p_l(A) r_0 = r_l$ (unique when $l \le m(A, r_0)$). -/
theorem minResidual_eq_isLeast {A : Matrix I I ℂ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℂ I) (l : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast {t : ℝ | ∃ q ∈ residualPolySet l, t = ‖(aeval A.toEuclideanLin q) r₀‖}
        ‖gmresResidual A b x₀ l‖ ∧
      ∃ p_l ∈ residualPolySet l,
        A.IsGmresResidualPoly b x₀ l p_l ∧
          (aeval A.toEuclideanLin p_l) r₀ = gmresResidual A b x₀ l ∧
          (l ≤ A.krylovBreakdownIdx r₀ →
            ∀ q, A.IsGmresResidualPoly b x₀ l q → q = p_l) := by
  intro r₀
  have hleast := Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ l
  have hset : {t : ℝ | ∃ q ∈ residualPolySet l, t = ‖(aeval A.toEuclideanLin q) r₀‖} =
      (fun p : ℂ[X] ↦ ‖(aeval A.toEuclideanLin p) r₀‖) '' Polynomial.residualPolySet ℂ l := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_image, residualPolySet_def, eq_comm]
  obtain ⟨p_l, hp_l⟩ := Matrix.exists_isGmresResidualPoly hA b x₀ l
  have hp_mem : p_l ∈ residualPolySet l := by
    rw [residualPolySet_def]
    exact (Matrix.isGmresResidualPoly_iff.mp hp_l).1
  refine ⟨?_, p_l, hp_mem, hp_l, ?_, fun hl q hq ↦ ?_⟩
  · rw [hset, gmresResidual_def, Matrix.gmresResidual_def]
    exact hleast
  · rw [gmresResidual_def]
    exact (Matrix.isGmresResidualPoly_iff.mp hp_l).2
  · exact (hp_l.unique_of_le_krylovBreakdownIdx hA hl hq).symm

/-! ### 3. Harmonic Ritz values (`def:harmonicRitzValues`) -/

/-- The multiset of harmonic Ritz values of a complex polynomial $p \in \mathbb{C}[X]$, defined as
the roots of $p$ counted with algebraic multiplicity (`def:harmonicRitzValues`). -/
noncomputable def harmonicRitzValues (p : ℂ[X]) : Multiset ℂ :=
  Matrix.harmonicRitzValues p

/-- Definitional expansion of `harmonicRitzValues`. -/
theorem harmonicRitzValues_def (p : ℂ[X]) :
    harmonicRitzValues p = Matrix.harmonicRitzValues p := by rfl

/-- Membership characterization for `harmonicRitzValues`. -/
@[simp, grind =] theorem mem_harmonicRitzValues_iff {p : ℂ[X]} {ν : ℂ} :
    ν ∈ harmonicRitzValues p ↔ ν ∈ p.roots :=
  Matrix.mem_harmonicRitzValues_iff

/-- Zero is never a harmonic Ritz value of a normalized polynomial $p$ with $p(0) = 1$. -/
theorem zero_notMem_harmonicRitzValues {p : ℂ[X]} (hp : p.eval 0 = 1) :
    (0 : ℂ) ∉ harmonicRitzValues p :=
  Matrix.zero_notMem_harmonicRitzValues hp

/-- When $1 \le l$ and GMRES advances at step $l$ ($r_l \ne r_{l-1}$), any step-$l$ GMRES
residual polynomial $p_l$ has degree $l$ and precisely $l$ harmonic Ritz values (with
multiplicity). -/
theorem card_harmonicRitzValues_eq_of_gmresResidual_ne {A : Matrix I I ℂ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℂ I} {l : ℕ} (hl : 1 ≤ l) {p_l : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p_l)
    (hne : gmresResidual A b x₀ l ≠ gmresResidual A b x₀ (l - 1)) :
    p_l.natDegree = l ∧ (harmonicRitzValues p_l).card = l := by
  have hne' : A.gmresResidual b x₀ l ≠ A.gmresResidual b x₀ (l - 1) := by
    simpa only [gmresResidual_def] using hne
  have hdeg : p_l.natDegree = l := hp.natDegree_eq_of_gmresResidual_ne hA hl hne'
  have hcard : (harmonicRitzValues p_l).card = l := by
    rw [harmonicRitzValues_def, Matrix.harmonicRitzValues_def,
      ← (IsAlgClosed.splits p_l).natDegree_eq_card_roots, hdeg]
  exact ⟨hdeg, hcard⟩

end KrylovGMRES

/-! ### 4. Chebyshev minimax attainment and `thm:harmonicRitzValues` -/

section MinimaxAttainment

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {m : ℕ}
    (s : Finset (Fin m)) (f : Fin m → α → ℂ) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma continuous_finset_sup' {α : Type*} [TopologicalSpace α]
    {S : Finset ℂ} (hS : S.Nonempty) (f : ℂ → α → ℝ) (hf : ∀ z ∈ S, Continuous (f z)) :
    Continuous (fun x ↦ S.sup' hS (fun z ↦ f z x)) := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_singleton_self a)
    · have h_eq : (fun x ↦ (insert a s).sup' hS (fun z ↦ f z x)) =
          fun x ↦ max (f a x) (s.sup' hs (fun z ↦ f z x)) := by
        ext x; exact Finset.sup'_insert hs (fun z ↦ f z x)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs fun z hz ↦ hf z (Finset.mem_insert_of_mem hz))

private noncomputable def tailPoly {m : ℕ} (c : Fin m → ℂ) : ℂ[X] :=
  ∑ j : Fin m, C (c j) * X ^ ((j : ℕ) + 1)

private noncomputable def polyOfCoeffs {m : ℕ} (c : Fin m → ℂ) : ℂ[X] :=
  1 + tailPoly c

private lemma tailPoly_eval {m : ℕ} (c : Fin m → ℂ) (z : ℂ) :
    (tailPoly c).eval z = ∑ j : Fin m, c j * z ^ ((j : ℕ) + 1) := by
  rw [tailPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]

private lemma tailPoly_eval_zero {m : ℕ} (c : Fin m → ℂ) : (tailPoly c).eval 0 = 0 := by
  rw [tailPoly_eval]; simp

private lemma tailPoly_natDegree_le {m : ℕ} (c : Fin m → ℂ) : (tailPoly c).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans j.isLt)

private lemma polyOfCoeffs_mem {m : ℕ} (c : Fin m → ℂ) :
    polyOfCoeffs c ∈ residualPolySet m := by
  rw [mem_residualPolySet_iff, Polynomial.mem_degreeLE]
  refine ⟨degree_le_of_natDegree_le ((natDegree_add_le 1 (tailPoly c)).trans ?_), ?_⟩
  · simpa using tailPoly_natDegree_le c
  · simp [polyOfCoeffs, tailPoly_eval_zero]

private lemma exists_coeffs_of_mem_residualPolySet {m : ℕ} {q : ℂ[X]}
    (hq : q ∈ residualPolySet m) : ∃ c : Fin m → ℂ, q = polyOfCoeffs c := by
  obtain ⟨hq_deg, hq0⟩ := mem_residualPolySet_iff.mp hq
  have hnat : q.natDegree ≤ m := natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq_deg)
  refine ⟨fun j ↦ q.coeff ((j : ℕ) + 1), ?_⟩
  have hsum := Polynomial.as_sum_range' q (m + 1) (Nat.lt_succ_of_le hnat)
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range] at hsum
  have hc0 : q.coeff 0 = 1 := by rwa [coeff_zero_eq_eval_zero]
  rw [hc0, add_comm] at hsum
  simpa only [polyOfCoeffs, tailPoly, Polynomial.C_mul_X_pow_eq_monomial, monomial_zero_left,
    map_one] using hsum

private lemma tailPoly_smul {m : ℕ} (a : ℂ) (c : Fin m → ℂ) :
    tailPoly (a • c) = C a * tailPoly c := by
  simp only [tailPoly, Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, Finset.mul_sum]

private lemma tailPoly_eq_zero_imp {m : ℕ} {S : Finset ℂ} (hS0 : (0 : ℂ) ∉ S)
    (hmS : m < S.card) {c : Fin m → ℂ} (hzero : ∀ z ∈ S, (tailPoly c).eval z = 0) :
    c = 0 := by
  have h_ins : ∀ z ∈ insert (0 : ℂ) S, (tailPoly c).eval z = 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact tailPoly_eval_zero c
    · exact hzero z hzS
  have hcard : (tailPoly c).natDegree < (insert (0 : ℂ) S).card := by
    rw [Finset.card_insert_of_notMem hS0]
    exact (tailPoly_natDegree_le c).trans_lt (Nat.lt_succ_of_lt hmS)
  have hp0 : tailPoly c = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (tailPoly c) (insert 0 S) h_ins hcard
  ext j
  have hcoeff := congr_arg (Polynomial.lcoeff ℂ ((j : ℕ) + 1)) hp0
  simp only [tailPoly, map_sum, map_zero, Polynomial.lcoeff_apply, coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro k _ hkj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (Nat.succ_inj.mp h)).symm hkj]
  · intro hj'; exact (hj' (Finset.mem_univ j)).elim

/-- Chebyshev-type polynomial minimax attainment over $\mathcal{P}_m^1$: for any nonempty finite
set $S \subset \mathbb{C}$ and $m \in \mathbb{N}$, there exists $q_* \in \mathcal{P}_m^1$
attaining the minimum of $\max_{z \in S} |q(z)|$ over $q \in \mathcal{P}_m^1$. -/
theorem exists_min_eval_residualPolySet {S : Finset ℂ} (hS : S.Nonempty) (m : ℕ) :
    ∃ q_star ∈ residualPolySet m,
      IsLeast ((fun q : ℂ[X] ↦ sSup ((fun z : ℂ ↦ ‖q.eval z‖) '' (S : Set ℂ))) ''
          residualPolySet m)
        (sSup ((fun z : ℂ ↦ ‖q_star.eval z‖) '' (S : Set ℂ))) := by
  let obj : ℂ[X] → ℝ := fun q ↦ sSup ((fun z : ℂ ↦ ‖q.eval z‖) '' (S : Set ℂ))
  change ∃ q_star ∈ residualPolySet m, IsLeast (obj '' residualPolySet m) (obj q_star)
  have hobj_eq : ∀ q : ℂ[X], obj q = S.sup' hS (fun z ↦ ‖q.eval z‖) :=
    fun q ↦ (S.sup'_eq_csSup_image hS (fun z ↦ ‖q.eval z‖)).symm
  have hobj_nn : ∀ q : ℂ[X], 0 ≤ obj q := fun q ↦ by
    obtain ⟨z₀, hz₀⟩ := hS
    rw [hobj_eq]
    exact (norm_nonneg _).trans (Finset.le_sup' (fun z ↦ ‖q.eval z‖) hz₀)
  by_cases h0 : (0 : ℂ) ∈ S
  · refine ⟨1, ?_, ⟨⟨1, ?_, rfl⟩, ?_⟩⟩
    · rw [residualPolySet_def]; exact Polynomial.one_mem_residualPolySet m
    · rw [residualPolySet_def]; exact Polynomial.one_mem_residualPolySet m
    · rintro _ ⟨q, hq, rfl⟩
      have h1 : obj 1 = 1 := by
        rw [hobj_eq]
        exact le_antisymm (Finset.sup'_le hS _ fun z _ ↦ by simp)
          (le_trans (by simp) (Finset.le_sup' (fun z : ℂ ↦ ‖(1 : ℂ[X]).eval z‖) h0))
      rw [h1, hobj_eq]
      have hq0 : q.eval 0 = 1 := (mem_residualPolySet_iff.mp hq).2
      exact le_trans (by simp [hq0]) (Finset.le_sup' (fun z ↦ ‖q.eval z‖) h0)
  · by_cases hSm : S.card ≤ m
    · let q_star : ℂ[X] := ∏ μ ∈ S, (1 - C μ⁻¹ * X)
      have hdeg : q_star.natDegree ≤ m := by
        refine (Polynomial.natDegree_prod_le S _).trans ?_
        have h1 : ∑ _μ ∈ S, (1 - C _μ⁻¹ * X).natDegree ≤ S.card • 1 := by
          refine Finset.sum_le_card_nsmul S _ 1 fun μ _ ↦ ?_
          exact (natDegree_sub_le _ _).trans
            (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
        simp only [smul_eq_mul, mul_one] at h1
        exact h1.trans hSm
      have hq_star : q_star ∈ residualPolySet m := by
        rw [mem_residualPolySet_iff, Polynomial.mem_degreeLE]
        exact ⟨degree_le_of_natDegree_le hdeg, by simp [q_star, eval_prod]⟩
      have hobj0 : obj q_star = 0 := by
        rw [hobj_eq]
        refine le_antisymm (Finset.sup'_le hS _ fun z hz ↦ ?_) ?_
        · have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
          have hq0 : q_star.eval z = 0 := by
            rw [eval_prod]
            refine Finset.prod_eq_zero hz ?_
            simp [inv_mul_cancel₀ hz0]
          simp [hq0]
        · rw [← hobj_eq]; exact hobj_nn q_star
      refine ⟨q_star, hq_star, ⟨⟨q_star, hq_star, rfl⟩, ?_⟩⟩
      rintro _ ⟨q, _, rfl⟩
      rw [hobj0]; exact hobj_nn q
    · have hmS : m < S.card := Nat.lt_of_not_le hSm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hq1 : ∀ q ∈ residualPolySet 0, q = 1 := fun q hq ↦ by
          obtain ⟨hd, h0'⟩ := mem_residualPolySet_iff.mp hq
          have hn : q.natDegree = 0 := Nat.le_zero.mp (natDegree_le_of_degree_le
            (Polynomial.mem_degreeLE.mp hd))
          rw [Polynomial.eq_C_of_natDegree_eq_zero hn, coeff_zero_eq_eval_zero, h0', C_1]
        refine ⟨1, ?_, ⟨⟨1, ?_, rfl⟩, ?_⟩⟩
        · rw [residualPolySet_def]; exact Polynomial.one_mem_residualPolySet 0
        · rw [residualPolySet_def]; exact Polynomial.one_mem_residualPolySet 0
        · rintro _ ⟨q, hq, rfl⟩; rw [hq1 q hq]
      · let N : (Fin m → ℂ) → ℝ := fun c ↦ S.sup' hS (fun z ↦ ‖(tailPoly c).eval z‖)
        let F : (Fin m → ℂ) → ℝ := fun c ↦ S.sup' hS (fun z ↦ ‖(polyOfCoeffs c).eval z‖)
        have hN_cont : Continuous N := by
          refine continuous_finset_sup' hS _ fun z _ ↦ ?_
          have hcont : Continuous (fun c : Fin m → ℂ ↦ (tailPoly c).eval z) := by
            simp_rw [tailPoly_eval]
            exact continuous_sum_fin Finset.univ
              (fun (j : Fin m) (c : Fin m → ℂ) ↦ c j * z ^ ((j : ℕ) + 1))
              fun j ↦ (continuous_apply j).mul continuous_const
          exact hcont.norm
        have hF_cont : Continuous F := by
          refine continuous_finset_sup' hS _ fun z _ ↦ ?_
          have hcont : Continuous (fun c : Fin m → ℂ ↦ (polyOfCoeffs c).eval z) := by
            simp_rw [polyOfCoeffs, eval_add, eval_one, tailPoly_eval]
            exact continuous_const.add (continuous_sum_fin Finset.univ
              (fun (j : Fin m) (c : Fin m → ℂ) ↦ c j * z ^ ((j : ℕ) + 1))
              fun j ↦ (continuous_apply j).mul continuous_const)
          exact hcont.norm
        let e₀ : Fin m → ℂ := fun _ ↦ 1
        have he₀_norm : ‖e₀‖ = 1 := by
          simp only [Pi.norm_def, e₀, nnNorm_one, NNReal.coe_eq_one]
          refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) ?_
          exact Finset.le_sup (f := fun _ : Fin m ↦ (1 : NNReal)) (Finset.mem_univ ⟨0, hm_pos⟩)
        have hsphere_ne : (Metric.sphere (0 : Fin m → ℂ) 1).Nonempty :=
          ⟨e₀, by simp [he₀_norm]⟩
        obtain ⟨c₁, hc₁_mem, hc₁_min⟩ :=
          (isCompact_sphere (0 : Fin m → ℂ) 1).exists_isMinOn hsphere_ne hN_cont.continuousOn
        let δ : ℝ := N c₁
        have hc₁_ne : c₁ ≠ 0 := fun h ↦ by
          have := mem_sphere_zero_iff_norm.mp hc₁_mem
          rw [h, norm_zero] at this
          exact zero_ne_one this
        have hδ_pos : 0 < δ := by
          by_contra! hle
          have hzero : ∀ z ∈ S, (tailPoly c₁).eval z = 0 := fun z hz ↦ by
            have hnz : ‖(tailPoly c₁).eval z‖ ≤ N c₁ :=
              Finset.le_sup' (fun w ↦ ‖(tailPoly c₁).eval w‖) hz
            exact norm_eq_zero.mp (le_antisymm (hnz.trans hle) (norm_nonneg _))
          exact hc₁_ne (tailPoly_eq_zero_imp h0 hmS hzero)
        have hN_smul : ∀ (a : ℂ) (c : Fin m → ℂ), N (a • c) = ‖a‖ * N c := fun a c ↦ by
          have h_eval : ∀ z : ℂ, ‖(tailPoly (a • c)).eval z‖ = ‖a‖ * ‖(tailPoly c).eval z‖ :=
            fun z ↦ by rw [tailPoly_smul, eval_mul, eval_C, norm_mul]
          simp_rw [N, h_eval]
          refine le_antisymm
            (Finset.sup'_le hS _ fun z hz ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun w ↦ ‖(tailPoly c).eval w‖) hz) (norm_nonneg _)) ?_
          rcases eq_or_ne a 0 with rfl | ha
          · rw [norm_zero, zero_mul]
            exact Finset.le_sup'_of_le _ hS.choose_spec (by simp)
          · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
            rw [← le_div_iff₀' ha_pos]
            refine Finset.sup'_le hS _ fun z hz ↦ (le_div_iff₀' ha_pos).mpr ?_
            exact Finset.le_sup' (fun w ↦ ‖a‖ * ‖(tailPoly c).eval w‖) hz
        have hN_lb : ∀ c : Fin m → ℂ, δ * ‖c‖ ≤ N c := fun c ↦ by
          rcases eq_or_ne c 0 with rfl | hc
          · simp only [norm_zero, mul_zero]
            obtain ⟨z₀, hz₀⟩ := hS
            exact (norm_nonneg _).trans (Finset.le_sup' (fun z ↦ ‖(tailPoly 0).eval z‖) hz₀)
          · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
            let u : Fin m → ℂ := ((‖c‖ : ℂ)⁻¹) • c
            have hu_mem : u ∈ Metric.sphere (0 : Fin m → ℂ) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hcn, inv_mul_cancel₀ hcn.ne']
            have hmin : δ ≤ N u := hc₁_min hu_mem
            have hNu : N u = ‖c‖⁻¹ * N c := by
              rw [hN_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcn]
            rw [hNu] at hmin
            exact (mul_le_mul_of_nonneg_right hmin hcn.le).trans_eq (by field_simp [hcn.ne'])
        have hNF : ∀ c : Fin m → ℂ, N c ≤ F c + 1 := fun c ↦ by
          refine Finset.sup'_le hS _ fun z hz ↦ ?_
          have htri : ‖(tailPoly c).eval z‖ ≤ ‖(polyOfCoeffs c).eval z‖ + 1 := by
            have heq : (tailPoly c).eval z = (polyOfCoeffs c).eval z - 1 := by
              simp [polyOfCoeffs]
            rw [heq]
            simpa using norm_sub_le ((polyOfCoeffs c).eval z) 1
          exact htri.trans (add_le_add (Finset.le_sup' (fun w ↦ ‖(polyOfCoeffs c).eval w‖) hz)
            le_rfl)
        let R : ℝ := 2 / δ
        have hR_pos : 0 < R := div_pos (by norm_num) hδ_pos
        have hB_ne : (Metric.closedBall (0 : Fin m → ℂ) R).Nonempty :=
          ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
        obtain ⟨c_star, hc_star_mem, hc_star_min⟩ :=
          (isCompact_closedBall (0 : Fin m → ℂ) R).exists_isMinOn hB_ne hF_cont.continuousOn
        have hF0 : F 0 = 1 := by
          have hp0 : polyOfCoeffs (0 : Fin m → ℂ) = 1 := by simp [polyOfCoeffs, tailPoly]
          simp_rw [F, hp0, eval_one, norm_one]
          exact le_antisymm (Finset.sup'_le hS _ fun _ _ ↦ le_rfl)
            (Finset.le_sup' (fun _ ↦ (1 : ℝ)) hS.choose_spec)
        have hF_star_le : ∀ c : Fin m → ℂ, F c_star ≤ F c := fun c ↦ by
          by_cases hc : c ∈ Metric.closedBall (0 : Fin m → ℂ) R
          · exact hc_star_min hc
          · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hc
            have h1 : F c_star ≤ 1 := hF0 ▸ hc_star_min (Metric.mem_closedBall_self hR_pos.le)
            have h2 : 2 < δ * ‖c‖ := by rw [← div_lt_iff₀' hδ_pos]; exact hc
            have h3 : 1 < F c := by linarith [hN_lb c, hNF c]
            exact h1.trans h3.le
        refine ⟨polyOfCoeffs c_star, polyOfCoeffs_mem c_star,
          ⟨⟨polyOfCoeffs c_star, polyOfCoeffs_mem c_star, rfl⟩, ?_⟩⟩
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨c, rfl⟩ := exists_coeffs_of_mem_residualPolySet hq
        rw [hobj_eq, hobj_eq]
        exact hF_star_le c

end MinimaxAttainment

section HarmonicRitzTheorem

/-- The harmonic Ritz filter rational function
$s_\Lambda^N(z) = \prod_{\mu \in \Lambda} (1 - z / \mu) / \prod_{\nu \in N} (1 - z / \nu)$
(`main.tex`, line 135). -/
noncomputable def harmonicRitzFilter (Λ : Finset ℂ) (N : Multiset ℂ) (z : ℂ) : ℂ :=
  Matrix.harmonicRitzFilter Λ N z

/-- Definitional expansion of `harmonicRitzFilter`. -/
theorem harmonicRitzFilter_def (Λ : Finset ℂ) (N : Multiset ℂ) (z : ℂ) :
    harmonicRitzFilter Λ N z = Matrix.harmonicRitzFilter Λ N z := by rfl

/-- Normalization at zero: $s_\Lambda^N(0) = 1$. -/
@[simp, grind =] theorem harmonicRitzFilter_zero (Λ : Finset ℂ) (N : Multiset ℂ) :
    harmonicRitzFilter Λ N 0 = 1 :=
  Matrix.harmonicRitzFilter_zero Λ N

variable {I : Type*} [Fintype I]

/-- Eigenvector condition number $\kappa(\hat{v}, v) = \|\hat{v}\|_2 \|v\|_2$
(`main.tex`, line 141). -/
noncomputable def eigenvectorCond (vHat v : EuclideanSpace ℂ I) : ℝ :=
  Matrix.eigenvectorCond vHat v

/-- Definitional expansion of `eigenvectorCond`. -/
theorem eigenvectorCond_def (vHat v : EuclideanSpace ℂ I) :
    eigenvectorCond vHat v = Matrix.eigenvectorCond vHat v := by rfl

variable [DecidableEq I]

/-- Biorthogonal eigenbasis `(lam, v, vHat)` for $A$: $A v_i = \lambda_i v_i$,
$A^* \hat{v}_i = \overline{\lambda_i} \hat{v}_i$, and
$\langle \hat{v}_i, v_j \rangle = \delta_{i j}$ (`main.tex`, lines 129, 141). -/
def IsBiorthogonalEigenbasis (A : Matrix I I ℂ) (lam : I → ℂ)
    (v vHat : I → EuclideanSpace ℂ I) : Prop :=
  Matrix.IsBiorthogonalEigenbasis A lam v vHat

/-- Definitional expansion of `IsBiorthogonalEigenbasis`. -/
theorem isBiorthogonalEigenbasis_def (A : Matrix I I ℂ) (lam : I → ℂ)
    (v vHat : I → EuclideanSpace ℂ I) :
    IsBiorthogonalEigenbasis A lam v vHat ↔ Matrix.IsBiorthogonalEigenbasis A lam v vHat := by
  rfl

/-- Characterization of `IsBiorthogonalEigenbasis`. -/
@[simp, grind =] theorem isBiorthogonalEigenbasis_iff {A : Matrix I I ℂ} {lam : I → ℂ}
    {v vHat : I → EuclideanSpace ℂ I} :
    IsBiorthogonalEigenbasis A lam v vHat ↔ Matrix.IsBiorthogonalEigenbasis A lam v vHat := by
  rfl

/-- Theorem `thm:harmonicRitzValues` (general diagonalizable form): local harmonic Ritz GMRES
convergence bound summing $\kappa(\hat{v}_i, v_i)$ over eigenbasis indices $i$ with
$\lambda_i \notin \Lambda$. Valid even with repeated eigenvalues when $r_l \ne 0$ and
`N_J` is disjoint from $\sigma(A) \setminus \Lambda$. -/
theorem thm_harmonicRitzValues_general {A : Matrix I I ℂ} (hA : IsUnit A)
    {lam : I → ℂ} {v vHat : I → EuclideanSpace ℂ I}
    (hB : IsBiorthogonalEigenbasis A lam v vHat) {b x₀ : EuclideanSpace ℂ I} {l : ℕ} {p : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p) (hrl : gmresResidual A b x₀ l ≠ 0)
    {J : ℕ} {N_J : Multiset ℂ}
    (hNJ_le : N_J ≤ harmonicRitzValues p) (hNJ_card : N_J.card = J)
    {Λ : Finset ℂ} (hΛ0 : (0 : ℂ) ∉ Λ) (hΛ_card : Λ.card ≤ J)
    (hdisj : ∀ i : I, lam i ∉ Λ → ∀ ν ∈ N_J, lam i ≠ ν)
    (hcset : (Finset.univ.filter fun i : I ↦ lam i ∉ Λ).Nonempty) (m : ℕ) :
    let cset := Finset.univ.filter fun i : I ↦ lam i ∉ Λ
    ‖gmresResidual A b x₀ (l + m)‖ / ‖gmresResidual A b x₀ l‖ ≤
      (∑ i ∈ cset, eigenvectorCond (vHat i) (v i)) *
        sSup ((fun i : I ↦ ‖harmonicRitzFilter Λ N_J (lam i)‖) '' (cset : Set I)) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun i : I ↦ ‖q.eval (lam i)‖) '' (cset : Set I))) ''
          residualPolySet m) := by
  simpa only [gmresResidual_def, harmonicRitzValues_def, eigenvectorCond_def,
    harmonicRitzFilter_def, residualPolySet_def] using
    Matrix.div_norm_gmresResidual_add_le_harmonicRitz hA (isBiorthogonalEigenbasis_iff.mp hB) hp
      (by simpa only [gmresResidual_def] using hrl)
      (by simpa only [harmonicRitzValues_def] using hNJ_le) hNJ_card hΛ0 hΛ_card hdisj hcset m

/-- Theorem `thm:harmonicRitzValues` (simple-spectrum form, `main.tex` lines 129--142):
specialization over $\Lambda_J^c = \sigma(A) \setminus \Lambda_J$ when $\lambda$ is injective. -/
theorem thm_harmonicRitzValues_simple {A : Matrix I I ℂ} (hA : IsUnit A)
    {lam : I → ℂ} {v vHat : I → EuclideanSpace ℂ I}
    (hB : IsBiorthogonalEigenbasis A lam v vHat) (hlam : Function.Injective lam)
    {b x₀ : EuclideanSpace ℂ I} {l : ℕ} {p : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p) (hrl : gmresResidual A b x₀ l ≠ 0)
    {J : ℕ} {N_J : Multiset ℂ}
    (hNJ_le : N_J ≤ harmonicRitzValues p) (hNJ_card : N_J.card = J)
    {Λ : Finset ℂ} (hΛ_sub : Λ ⊆ Finset.univ.image lam) (hΛ_card : Λ.card = J)
    (hdisj : ∀ μ ∈ (Finset.univ.image lam) \ Λ, ∀ ν ∈ N_J, μ ≠ ν)
    (hcΛ : ((Finset.univ.image lam) \ Λ).Nonempty) (m : ℕ) :
    let cΛ := (Finset.univ.image lam) \ Λ
    ‖gmresResidual A b x₀ (l + m)‖ / ‖gmresResidual A b x₀ l‖ ≤
      (∑ μ ∈ cΛ, if h : ∃ i : I, lam i = μ then
          eigenvectorCond (vHat h.choose) (v h.choose) else 0) *
        sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ N_J μ‖) '' (cΛ : Set ℂ)) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
          residualPolySet m) := by
  simpa only [gmresResidual_def, harmonicRitzValues_def, eigenvectorCond_def,
    harmonicRitzFilter_def, residualPolySet_def] using
    Matrix.div_norm_gmresResidual_add_le_harmonicRitz_of_injective hA
      (isBiorthogonalEigenbasis_iff.mp hB) hlam hp
      (by simpa only [gmresResidual_def] using hrl)
      (by simpa only [harmonicRitzValues_def] using hNJ_le) hNJ_card hΛ_sub hΛ_card hdisj hcΛ m

/-- Attained-minimax form of `thm_harmonicRitzValues_simple`: replaces the infimum over
$\mathcal{P}_m^1$ with an explicit minimizing polynomial $q_m \in \mathcal{P}_m^1$ guaranteed by
`exists_min_eval_residualPolySet`. -/
theorem thm_harmonicRitzValues_simple_attained {A : Matrix I I ℂ} (hA : IsUnit A)
    {lam : I → ℂ} {v vHat : I → EuclideanSpace ℂ I}
    (hB : IsBiorthogonalEigenbasis A lam v vHat) (hlam : Function.Injective lam)
    {b x₀ : EuclideanSpace ℂ I} {l : ℕ} {p : ℂ[X]}
    (hp : A.IsGmresResidualPoly b x₀ l p) (hrl : gmresResidual A b x₀ l ≠ 0)
    {J : ℕ} {N_J : Multiset ℂ}
    (hNJ_le : N_J ≤ harmonicRitzValues p) (hNJ_card : N_J.card = J)
    {Λ : Finset ℂ} (hΛ_sub : Λ ⊆ Finset.univ.image lam) (hΛ_card : Λ.card = J)
    (hdisj : ∀ μ ∈ (Finset.univ.image lam) \ Λ, ∀ ν ∈ N_J, μ ≠ ν)
    (hcΛ : ((Finset.univ.image lam) \ Λ).Nonempty) (m : ℕ) :
    let cΛ := (Finset.univ.image lam) \ Λ
    ∃ q_m ∈ residualPolySet m,
      IsLeast ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
          residualPolySet m)
        (sSup ((fun μ : ℂ ↦ ‖q_m.eval μ‖) '' (cΛ : Set ℂ))) ∧
      ‖gmresResidual A b x₀ (l + m)‖ / ‖gmresResidual A b x₀ l‖ ≤
        (∑ μ ∈ cΛ, if h : ∃ i : I, lam i = μ then
            eigenvectorCond (vHat h.choose) (v h.choose) else 0) *
          sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ N_J μ‖) '' (cΛ : Set ℂ)) *
          sSup ((fun μ : ℂ ↦ ‖q_m.eval μ‖) '' (cΛ : Set ℂ)) := by
  intro cΛ
  obtain ⟨q_m, hqm, hleast⟩ := exists_min_eval_residualPolySet hcΛ m
  have hbound := thm_harmonicRitzValues_simple hA hB hlam hp hrl hNJ_le hNJ_card hΛ_sub hΛ_card
    hdisj hcΛ m
  dsimp only at hbound
  have hinf : sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
        residualPolySet m) = sSup ((fun μ : ℂ ↦ ‖q_m.eval μ‖) '' (cΛ : Set ℂ)) :=
    hleast.csInf_eq
  rw [hinf] at hbound
  exact ⟨q_m, hqm, hleast, hbound⟩

end HarmonicRitzTheorem

/-! ### 5. Near-eigenvalue harmonic Ritz filter stability (`main.tex`, lines 144--145) -/

section FilterStability

private lemma harmonicRitzFilter_eq_prod_of_inj {J : ℕ} {lam ν : Fin J → ℂ}
    (hlam : Function.Injective lam) (z : ℂ) :
    harmonicRitzFilter (Finset.univ.image lam) (Multiset.ofList (List.ofFn ν)) z =
      ∏ j : Fin J, ((1 - z / lam j) / (1 - z / ν j)) := by
  rw [harmonicRitzFilter_def, Matrix.harmonicRitzFilter_def,
    Finset.prod_image (fun a _ b _ h ↦ hlam h)]
  have hden : ((Multiset.ofList (List.ofFn ν)).map fun w ↦ 1 - z / w).prod =
      ∏ j : Fin J, (1 - z / ν j) := by
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  rw [hden, Finset.prod_div_distrib]

/-- Single-factor estimate for the harmonic Ritz filter: when `lam₀ ≠ 0`, `ν₀ ≠ 0`, and
`η ≤ ‖1 - z / ν₀‖` (`0 < η`),
`‖(1 - z / lam₀) / (1 - z / ν₀) - 1‖ ≤ (‖z‖ * ‖ν₀ - lam₀‖) / (η * ‖lam₀‖ * ‖ν₀‖)`. -/
theorem norm_harmonicRitzFilter_factor_sub_one_le {lam₀ ν₀ z : ℂ} (hlam : lam₀ ≠ 0) (hν : ν₀ ≠ 0)
    {η : ℝ} (hη : 0 < η) (hsep : η ≤ ‖1 - z / ν₀‖) :
    ‖(1 - z / lam₀) / (1 - z / ν₀) - 1‖ ≤ (‖z‖ * ‖ν₀ - lam₀‖) / (η * ‖lam₀‖ * ‖ν₀‖) := by
  have hden : 1 - z / ν₀ ≠ 0 := norm_pos_iff.mp (hη.trans_le hsep)
  have hsub : (1 - z / lam₀) / (1 - z / ν₀) - 1 =
      ((1 - z / lam₀) - (1 - z / ν₀)) / (1 - z / ν₀) := div_sub_one hden
  have hnum : (1 - z / lam₀) - (1 - z / ν₀) = (z * (lam₀ - ν₀)) / (lam₀ * ν₀) := by
    field_simp [hlam, hν]; ring
  have hfac : (1 - z / lam₀) / (1 - z / ν₀) - 1 =
      (z * (lam₀ - ν₀)) / ((1 - z / ν₀) * lam₀ * ν₀) := by
    rw [hsub, hnum, div_div, mul_comm (lam₀ * ν₀), mul_assoc]
  rw [hfac, norm_div, norm_mul, norm_mul, norm_mul, norm_sub_rev]
  exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_pos (mul_pos hη (norm_pos_iff.mpr hlam)) (norm_pos_iff.mpr hν))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsep (norm_nonneg _)) (norm_nonneg _))

private lemma norm_prod_fin_sub_one_le :
    ∀ {n : ℕ} (f : Fin n → ℂ) {ε : ℝ}, 0 ≤ ε → (∀ j, ‖f j - 1‖ ≤ ε) →
      ‖(∏ j : Fin n, f j) - 1‖ ≤ (1 + ε) ^ n - 1
  | 0, _, _, _, _ => by simp
  | n + 1, f, ε, hε, hf => by
    rw [Fin.prod_univ_succ]
    let P := ∏ j : Fin n, f j.succ
    have ih := norm_prod_fin_sub_one_le (fun j : Fin n ↦ f j.succ) hε fun j ↦ hf j.succ
    have hid : f 0 * P - 1 = (f 0 - 1) * (P - 1) + (f 0 - 1) + (P - 1) := by ring
    calc ‖f 0 * P - 1‖
        ≤ ‖(f 0 - 1) * (P - 1) + (f 0 - 1)‖ + ‖P - 1‖ := hid ▸ norm_add_le _ _
      _ ≤ ‖f 0 - 1‖ * ‖P - 1‖ + ‖f 0 - 1‖ + ‖P - 1‖ := by
          linarith [norm_add_le ((f 0 - 1) * (P - 1)) (f 0 - 1), norm_mul (f 0 - 1) (P - 1)]
      _ ≤ ε * ((1 + ε) ^ n - 1) + ε + ((1 + ε) ^ n - 1) := by
          have hmul : ‖f 0 - 1‖ * ‖P - 1‖ ≤ ε * ((1 + ε) ^ n - 1) :=
            mul_le_mul (hf 0) ih (norm_nonneg _) hε
          linarith [hf 0]
      _ = (1 + ε) ^ (n + 1) - 1 := by ring

/-- Quantitative near-eigenvalue stability of `harmonicRitzFilter` (`main.tex`, lines 144--145):
if all $J$ harmonic Ritz values in $N_J$ lie within $\delta$ of $\Lambda_J$, with $\Lambda_J$
and $N_J$ bounded away from $0$, and $|1 - z / \nu_j| \ge \eta > 0$, then every factor error is
at most `‖z‖ * δ / (η * ‖lam j‖ * ‖ν j‖)` and
`|s_J^l(z) - 1| ≤ (1 + ‖z‖ * δ / (η * r_min * r_ν))^J - 1`. -/
theorem abs_harmonicRitzFilter_sub_one_le {J : ℕ} {lam ν : Fin J → ℂ}
    (hlam_inj : Function.Injective lam) {r_min r_ν δ η : ℝ}
    (hr_min : 0 < r_min) (hr_ν : 0 < r_ν) (hδ_nn : 0 ≤ δ) (hη : 0 < η)
    (hlam_lb : ∀ j, r_min ≤ ‖lam j‖) (hν_lb : ∀ j, r_ν ≤ ‖ν j‖)
    (hδ : ∀ j, ‖ν j - lam j‖ ≤ δ) (z : ℂ) (hz_sep : ∀ j, η ≤ ‖1 - z / ν j‖) :
    (∀ j, ‖(1 - z / lam j) / (1 - z / ν j) - 1‖ ≤ (‖z‖ * δ) / (η * ‖lam j‖ * ‖ν j‖)) ∧
      ‖harmonicRitzFilter (Finset.univ.image lam) (Multiset.ofList (List.ofFn ν)) z - 1‖ ≤
        (1 + (‖z‖ * δ) / (η * r_min * r_ν)) ^ J - 1 := by
  have hfac : ∀ j, ‖(1 - z / lam j) / (1 - z / ν j) - 1‖ ≤
      (‖z‖ * δ) / (η * ‖lam j‖ * ‖ν j‖) := fun j ↦ by
    have hlam0 : lam j ≠ 0 := norm_pos_iff.mp (hr_min.trans_le (hlam_lb j))
    have hν0 : ν j ≠ 0 := norm_pos_iff.mp (hr_ν.trans_le (hν_lb j))
    exact (norm_harmonicRitzFilter_factor_sub_one_le hlam0 hν0 hη (hz_sep j)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ j) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hη.le (norm_nonneg _)) (norm_nonneg _)))
  refine ⟨hfac, ?_⟩
  rw [harmonicRitzFilter_eq_prod_of_inj hlam_inj]
  have hε_nn : 0 ≤ (‖z‖ * δ) / (η * r_min * r_ν) := by positivity
  refine norm_prod_fin_sub_one_le _ hε_nn fun j ↦ (hfac j).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg z) hδ_nn)
    (mul_pos (mul_pos hη hr_min) hr_ν)
    (mul_le_mul (mul_le_mul_of_nonneg_left (hlam_lb j) hη.le) (hν_lb j)
      hr_ν.le (mul_nonneg hη.le (norm_nonneg _)))

private lemma pow_sub_one_le_three_pow_mul :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ 1 → (1 + t) ^ n - 1 ≤ (3 : ℝ) ^ n * t
  | 0, _, ht0, _ => by simpa using ht0
  | n + 1, t, ht0, ht1 => by
    have ih := pow_sub_one_le_three_pow_mul n ht0 ht1
    have h1pow : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hmul : (1 + t) * ((1 + t) ^ n - 1) ≤ 2 * ((3 : ℝ) ^ n * t) :=
      mul_le_mul (by linarith) ih (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by linarith)
    calc (1 + t) ^ (n + 1) - 1
        = (1 + t) * ((1 + t) ^ n - 1) + t := by ring
      _ ≤ 2 * ((3 : ℝ) ^ n * t) + (3 : ℝ) ^ n * t := by nlinarith
      _ = (3 : ℝ) ^ (n + 1) * t := by ring

/-- Uniform $\varepsilon$-$\delta$ near-eigenvalue stability (`main.tex`, lines 144--145): as the
harmonic Ritz values $N_J$ approach the target eigenvalues $\Lambda_J$,
$\|s_J^l(z) - 1\| < \varepsilon$ uniformly on bounded sets $\{z : \|z\| \le R\}$ separated from
$\Lambda_J$ by $|1 - z / \lambda_j| \ge \eta$. -/
theorem exists_delta_harmonicRitzFilter_sub_one_lt {J : ℕ} {lam : Fin J → ℂ}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ j, lam j ≠ 0) {R η ε : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ν : Fin J → ℂ), (∀ j, ‖ν j - lam j‖ ≤ δ) →
      ∀ z : ℂ, ‖z‖ ≤ R → (∀ j, η ≤ ‖1 - z / lam j‖) →
        ‖harmonicRitzFilter (Finset.univ.image lam) (Multiset.ofList (List.ofFn ν)) z - 1‖ <
          ε := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ⟨1, one_pos, fun ν _ z _ _ ↦ ?_⟩
    rw [harmonicRitzFilter_eq_prod_of_inj hlam_inj]
    simpa using hε
  · have huniv : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    let r_min : ℝ := Finset.univ.inf' huniv (fun j ↦ ‖lam j‖)
    have hlam_lb : ∀ j : Fin J, r_min ≤ ‖lam j‖ :=
      fun j ↦ Finset.inf'_le (fun k ↦ ‖lam k‖) (Finset.mem_univ j)
    have hr_min : 0 < r_min := (Finset.lt_inf'_iff huniv).mpr
      fun j _ ↦ norm_pos_iff.mpr (hlam_ne j)
    let r_ν : ℝ := r_min / 2
    let η_ν : ℝ := η / 2
    let K : ℝ := (R + 1) / (η_ν * r_min * r_ν)
    have hr_ν : 0 < r_ν := half_pos hr_min
    have hη_ν : 0 < η_ν := half_pos hη
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := min (r_min / 2)
      (min ((η * r_min * r_ν) / (2 * (R + 1))) (min (1 / K) (ε / (2 * K * (3 : ℝ) ^ J))))
    have hδ_pos : 0 < δ := by
      refine lt_min (half_pos hr_min) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
    refine ⟨δ, hδ_pos, fun ν hν z hzR hz_sep ↦ ?_⟩
    have hν_lb : ∀ j : Fin J, r_ν ≤ ‖ν j‖ := fun j ↦ by
      have h1 : ‖lam j‖ ≤ ‖ν j‖ + ‖ν j - lam j‖ := by
        calc ‖lam j‖ = ‖ν j + (lam j - ν j)‖ := by ring_nf
          _ ≤ ‖ν j‖ + ‖lam j - ν j‖ := norm_add_le _ _
          _ = ‖ν j‖ + ‖ν j - lam j‖ := by rw [norm_sub_rev]
      have h2 : δ ≤ r_min / 2 := min_le_left _ _
      dsimp only [r_ν]
      linarith [hlam_lb j, hν j]
    have hsep_ν : ∀ j : Fin J, η_ν ≤ ‖1 - z / ν j‖ := fun j ↦ by
      have hlam0 : lam j ≠ 0 := hlam_ne j
      have hν0 : ν j ≠ 0 := norm_pos_iff.mp (hr_ν.trans_le (hν_lb j))
      have hdiff_eq : (1 - z / lam j) - (1 - z / ν j) = z * (lam j - ν j) / (lam j * ν j) := by
        field_simp [hlam0, hν0]; ring
      have hδ1 : δ ≤ (η * r_min * r_ν) / (2 * (R + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hdiff_le : ‖(1 - z / lam j) - (1 - z / ν j)‖ ≤ η / 2 := by
        rw [hdiff_eq, norm_div, norm_mul, norm_mul, norm_sub_rev]
        calc (‖z‖ * ‖ν j - lam j‖) / (‖lam j‖ * ‖ν j‖)
            ≤ ((R + 1) * δ) / (r_min * r_ν) :=
              div_le_div₀ (by positivity)
                (mul_le_mul (by linarith) (hν j) (norm_nonneg _) (by positivity))
                (mul_pos hr_min hr_ν) (mul_le_mul (hlam_lb j) (hν_lb j) hr_ν.le (norm_nonneg _))
          _ ≤ ((R + 1) * ((η * r_min * r_ν) / (2 * (R + 1)))) / (r_min * r_ν) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by positivity))
                (mul_pos hr_min hr_ν).le
          _ = η / 2 := by field_simp [hr_min.ne', hr_ν.ne', (by positivity : (R + 1) ≠ 0)]
      have htri : ‖1 - z / lam j‖ ≤ ‖1 - z / ν j‖ + ‖(1 - z / lam j) - (1 - z / ν j)‖ := by
        simpa using norm_add_le (1 - z / ν j) ((1 - z / lam j) - (1 - z / ν j))
      dsimp only [η_ν]
      linarith [hz_sep j]
    have hmain := (abs_harmonicRitzFilter_sub_one_le hlam_inj hr_min hr_ν hδ_pos.le hη_ν
      hlam_lb hν_lb hν z hsep_ν).2
    let t : ℝ := (‖z‖ * δ) / (η_ν * r_min * r_ν)
    have ht0 : 0 ≤ t := by positivity
    have ht_le_Kδ : t ≤ K * δ := by
      rw [show K * δ = ((R + 1) * δ) / (η_ν * r_min * r_ν) by simp only [K]; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le)
        (by positivity)
    have hδ2 : δ ≤ 1 / K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht1 : t ≤ 1 := ht_le_Kδ.trans ((mul_le_mul_of_nonneg_left hδ2 hK_pos.le).trans_eq
      (mul_one_div_cancel hK_pos.ne'))
    have hδ3 : δ ≤ ε / (2 * K * (3 : ℝ) ^ J) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpow := pow_sub_one_le_three_pow_mul J ht0 ht1
    have hlt : (3 : ℝ) ^ J * t < ε := by
      have h1 : (3 : ℝ) ^ J * t ≤ (3 : ℝ) ^ J * (K * δ) :=
        mul_le_mul_of_nonneg_left ht_le_Kδ (by positivity)
      have h2 : (3 : ℝ) ^ J * (K * δ) ≤ ε / 2 := by
        calc (3 : ℝ) ^ J * (K * δ)
            ≤ (3 : ℝ) ^ J * (K * (ε / (2 * K * (3 : ℝ) ^ J))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ3 hK_pos.le) (by positivity)
          _ = ε / 2 := by
              have h3p : (3 : ℝ) ^ J ≠ 0 := by positivity
              field_simp [hK_pos.ne', h3p]
      linarith
    exact hmain.trans_lt (hpow.trans_lt hlt)

end FilterStability

/-! ### 6. Active local contraction witness and source discrepancy counterexamples -/

section Witnesses

/-- Active non-normal diagonalizable `Fin 3` witness realizing `thm:harmonicRitzValues` with
exact step-`1` harmonic Ritz value `725 / 21` and strict contraction `< 1`. -/
theorem exists_harmonicRitz_local_bound_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (b : EuclideanSpace ℂ (Fin 3)),
      IsUnit A ∧ Aᴴ * A ≠ A * Aᴴ ∧ (∃ V : Matrix (Fin 3) (Fin 3) ℂ, IsUnit V ∧
        A = V * Matrix.diagonal ![1, 2, 20] * V⁻¹) ∧ 1 ≤ A.krylovBreakdownIdx b ∧
        A.IsGmresResidualPoly b 0 1 (1 - C (21 / 725 : ℂ) * X) ∧
        (1 - C (21 / 725 : ℂ) * X).natDegree = 1 ∧
        harmonicRitzValues (1 - C (21 / 725 : ℂ) * X) = {725 / 21} ∧
        gmresResidual A b 0 1 ≠ 0 ∧ gmresResidual A b 0 2 ≠ 0 ∧
        0 < ‖gmresResidual A b 0 2‖ / ‖gmresResidual A b 0 1‖ ∧
        ‖gmresResidual A b 0 2‖ / ‖gmresResidual A b 0 1‖ ≤
          (1 + Real.sqrt 2) * (2755 / 2816) * (1 / 3) ∧
        (1 + Real.sqrt 2) * (2755 / 2816) * (1 / 3) < 1 := by
  simpa only [harmonicRitzValues_def, gmresResidual_def] using
    Matrix.exists_harmonicRitz_local_bound_fin_three

/-- Source erratum 1 (`thm:harmonicRitzValues`, `main.tex` lines 129--142): for a diagonalizable
`9 × 9` matrix with repeated eigenvalues, summing $\kappa$ over distinct eigenvalues in
$\Lambda_J^c$ rather than eigenbasis indices underestimates `‖r_{l+m}‖ / ‖r_l‖`. -/
theorem erratum_repeated_eigenvalues_fin_nine :
    let lam : Fin 9 → ℂ := ![38, 38, 39, 39, 41, 41, 42, 42, 40]
    let A : Matrix (Fin 9) (Fin 9) ℂ :=
      Matrix.diagonal lam + Matrix.single 3 1 (-1000) + Matrix.single 7 5 (-1000)
    let b : EuclideanSpace ℂ (Fin 9) := EuclideanSpace.single 1 1 + EuclideanSpace.single 5 1
    let Λ : Finset ℂ := {40}; let p₁ : ℂ[X] := 1 - C (79 / 2003125 : ℂ) * X
    let ν₁ : ℂ := 2003125 / 79; let cΛ := (Finset.univ.image lam) \ Λ
    IsUnit A ∧ (∃ V : Matrix (Fin 9) (Fin 9) ℂ, IsUnit V ∧ A = V * Matrix.diagonal lam * V⁻¹) ∧
      1 ≤ A.krylovBreakdownIdx b ∧ A.IsGmresResidualPoly b 0 1 p₁ ∧ p₁.natDegree = 1 ∧
      harmonicRitzValues p₁ = {ν₁} ∧ (∀ i : Fin 9, lam i ≠ ν₁) ∧ gmresResidual A b 0 1 ≠ 0 ∧
      (∀ k ∈ ({0, 2, 4, 6} : Finset (Fin 9)), let e := EuclideanSpace.single k (1 : ℂ)
        A.toEuclideanLin e = lam k • e ∧ Aᴴ.toEuclideanLin e = star (lam k) • e ∧
        ⟪e, e⟫_ℂ = 1 ∧ eigenvectorCond e e = 1) ∧
      (cΛ.card : ℝ) * sSup ((fun μ : ℂ ↦ ‖harmonicRitzFilter Λ {ν₁} μ‖) '' (cΛ : Set ℂ)) *
        sInf ((fun q : ℂ[X] ↦ sSup ((fun μ : ℂ ↦ ‖q.eval μ‖) '' (cΛ : Set ℂ))) ''
          residualPolySet 1) <
        ‖gmresResidual A b 0 2‖ / ‖gmresResidual A b 0 1‖ := by
  simpa only [harmonicRitzValues_def, gmresResidual_def, eigenvectorCond_def,
    harmonicRitzFilter_def, residualPolySet_def] using
    Matrix.exists_harmonicRitz_repeated_eigenvalue_sharpness_fin_nine

/-- Source erratum 2 (`thm:harmonicRitzValues`, `main.tex` lines 129--142): an arbitrary subset
of harmonic Ritz values $N_J$ need not be disjoint from $\Lambda_J^c = \sigma(A) \setminus
\Lambda_J$, witnessed on a `4 × 4` diagonal SPD matrix with
`2 ∈ harmonicRitzValues p₁ ∩ (σ(A) \ {1})`. -/
theorem erratum_pole_disjointness_fin_four :
    let lam : Fin 4 → ℂ := ![1, 2, 3, 6]
    let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal lam
    let b : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![6, 1, 2, 1]
    let p₁ : ℂ[X] := 1 - C (1 / 2 : ℂ) * X
    A.PosDef ∧ IsUnit A ∧ 1 ≤ A.krylovBreakdownIdx b ∧ A.IsGmresResidualPoly b 0 1 p₁ ∧
      p₁.natDegree = 1 ∧ harmonicRitzValues p₁ = {2} ∧ (2 : ℂ) ∈ Set.range lam ∧
      (2 : ℂ) ∈ (Finset.univ.image lam) \ ({1} : Finset ℂ) := by
  simpa only [harmonicRitzValues_def] using
    Matrix.exists_harmonicRitzValue_mem_spectrum_diag_fin_four

/-- Source erratum 3 (`def:harmonicRitzValues` & `thm:harmonicRitzValues`): GMRES stagnation
(`r₁ = r₀`) on a `3 × 3` unitary permutation matrix gives `p₁ = 1` of degree `0 < 1` with empty
harmonic Ritz multiset `harmonicRitzValues p₁ = 0`. -/
theorem erratum_stagnation_degree_zero_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (b : EuclideanSpace ℂ (Fin 3)),
      A ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ IsUnit A ∧ 1 ≤ A.krylovBreakdownIdx b ∧
        gmresResidual A b 0 1 = gmresResidual A b 0 0 ∧ ‖gmresResidual A b 0 1‖ = 1 ∧
        A.IsGmresResidualPoly b 0 1 1 ∧ (1 : ℂ[X]).natDegree < 1 ∧
        harmonicRitzValues (1 : ℂ[X]) = 0 := by
  simpa only [gmresResidual_def, harmonicRitzValues_def] using
    Matrix.exists_gmresResidual_stagnation_unitary_fin_three

end Witnesses

end Papers.arxiv_2511_04512
