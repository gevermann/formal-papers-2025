module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Balada Gaggioli, Didier Henrion,
   Milan Korda, "Global optimization of low-rank polynomials", arXiv:2512.08394,
   https://arxiv.org/abs/2512.08394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08394.Defs

import Mathlib.Topology.Algebra.Polynomial

/-!
# Archimedean Lifting and Convergence of the LRPOP Hierarchy

This module formalizes Section 3.3 (`Convergence`) of *Global optimization of low-rank
polynomials* (`arXiv:2512.08394`, lines 453–528):

1. **Proposition 3.1 (`\label{prop1}`, `isArchimedean_lifted_of_isArchimedean`)**: if the original
   basic closed semialgebraic set `K = popFeasible g` satisfies the Archimedean condition in
   `ℝ[x_1, …, x_n]`, then the lifted quadratic module plus equality ideal
   `𝒬(g) + ℐ(h)` in `ℝ[x_1, …, x_n, t_{1,1}, …, t_{r,n}]` is also Archimedean: there exists
   `R' > 0` such that `R' - ‖x‖^2 - ‖t‖^2 ∈ 𝒬(g) + ℐ(h)`.
2. **Corollary 3.1.1 (`ambient_clique_norm_bound_of_isArchimedean`,
   `isCliqueArchimedean_lifted_augmented`, and `not_isCliqueArchimedean_unaugmented_example`)**:
   - Ambient clique-norm bound: for every subset `S ⊆ LiftedVar r n`, `R' - ∑ v ∈ S, X v ^ 2 ∈
     𝒬(g) + ℐ(h)` in the ambient lifted polynomial ring.
   - Clique-augmented Archimedean property: augmenting each clique `I a` with valid implied
     variable bounds `B_v^2 - X v^2 ≥ 0` from Proposition 3.1 ensures every clique quadratic
     module is Archimedean.
   - Counterexample to unaugmented clique Archimedeanness: for `r = 1, n = 2` on `[-1, 1]^2`
     with `f_{1,0} = f_{1,1} = 1` and the 2-clique decomposition `{x_0, t_{1,0}, t_{1,1}}`,
     `{x_1, t_{1,0}, t_{1,1}}`, the original set `K` is Archimedean, yet the unaugmented clique
     quadratic module on the second clique is not Archimedean.
3. **Theorem 3.2 (`tendsto_lrSOSVal`, `tendsto_lrMomentVal`)**: under a correlative sparsity
   decomposition `(T, I)` of `LiftedVar r n`, Archimedeanness of the clique quadratic modules, and
   nonemptiness of `popFeasible g`, both `λ^{LR}_k` and `p^{LR}_k` converge to the global minimum
   `popOptVal (cpPoly r n fFactors) g` as `k → ∞`.

## Main declarations

- `Papers.«arxiv-2512.08394».liftedCombinedGens`,
  `Papers.«arxiv-2512.08394».isArchimedean_lifted_of_isArchimedean`,
  `Papers.«arxiv-2512.08394».exists_archimedean_decomp_lifted`.
- `Papers.«arxiv-2512.08394».ambient_clique_norm_bound_of_isArchimedean`,
  `Papers.«arxiv-2512.08394».exists_liftedVar_bound_of_isArchimedean`,
  `Papers.«arxiv-2512.08394».isCliqueArchimedean_lifted_augmented`,
  `Papers.«arxiv-2512.08394».not_isCliqueArchimedean_unaugmented_example`.
- `Papers.«arxiv-2512.08394».tendsto_lrSOSVal`,
  `Papers.«arxiv-2512.08394».tendsto_lrMomentVal`,
  `Papers.«arxiv-2512.08394».exists_isLRSOSFeasible_of_lt_popOptVal`.

## Source correspondence

Corresponds to `Full_draft.tex` (`arXiv:2512.08394`):
- Proposition 3.1 (`\label{prop1}`, `lines 457–492`): `liftedCombinedGens`,
  `isArchimedean_lifted_of_isArchimedean`, `exists_archimedean_decomp_lifted`.
- Corollary 3.1.1 (`Full_draft.tex:494`, `lines 494–509`):
  `ambient_clique_norm_bound_of_isArchimedean`, `exists_liftedVar_bound_of_isArchimedean`,
  `isCliqueArchimedean_lifted_augmented`, `not_isCliqueArchimedean_unaugmented_example`.
- Theorem 3.2 (`lines 511–527`): `tendsto_lrSOSVal`, `tendsto_lrMomentVal`,
  `exists_isLRSOSFeasible_of_lt_popOptVal`.

## Formalization notes

See `Papers/arxiv-2512.08394/README.md` (section `Formalization Notes`) for the statement
analysis of Corollary 3.1.1 (`Full_draft.tex:494`): the proof establishes
`R' - ‖z_{I_a}‖^2 ∈ 𝒬(g) + ℐ(h)` in the ambient lifted ring (`line 505`), whereas the
unaugmented clique-restricted quadratic module `𝒬_a` requires implied clique variable bounds to
be Archimedean (`not_isCliqueArchimedean_unaugmented_example`).
-/

@[expose] public section

open Filter MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2512_08394

/-! ### Proposition 3.1: Archimedean Property of the Lifted Quadratic Module + Ideal -/

section ArchimedeanLifting

/-- Combined set of lifted inequality generators `liftXPoly (g j)` and signed recursive lifting
equality generators `± lrLiftEq fFactors l i` in `MvPolynomial (LiftedVar r n) ℝ`. -/
noncomputable def liftedCombinedGens {r n m : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (LiftedVar r n) ℝ) :=
  Set.range (fun j : Fin m ↦ liftXPoly (g j)) ∪
    Set.range (fun p : Fin r × Fin n ↦ lrLiftEq fFactors p.1 p.2) ∪
    Set.range (fun p : Fin r × Fin n ↦ -lrLiftEq fFactors p.1 p.2)

private lemma liftXPoly_mem_quadraticModuleClosure {r n m : ℕ}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {q : MvPolynomial (Fin n) ℝ}
    (hq : q ∈ AddSubmonoid.quadraticModuleClosure (Set.range g)) :
    liftXPoly (r := r) q ∈ AddSubmonoid.quadraticModuleClosure (liftedCombinedGens fFactors g) := by
  let M := AddSubmonoid.quadraticModuleClosure (liftedCombinedGens fFactors g)
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  rw [AddSubmonoid.quadraticModuleClosure_def] at hq
  induction hq using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, _, ⟨j, rfl⟩, rfl⟩
    · rw [map_pow]
      exact hM.sq_mem _
    · rw [map_mul, map_pow]
      refine hM.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ ?_)
      exact Or.inl (Or.inl ⟨j, rfl⟩)
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    rw [map_add]
    exact add_mem ih1 ih2

private noncomputable def prefixFactorProd {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ Finset.univ.filter (· ≤ i), univarLift j (fFactors l j)

private lemma eval_prefixFactorProd {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (i : Fin n) (x : Fin n → ℝ) :
    eval x (prefixFactorProd fFactors l i) =
      ∏ j ∈ Finset.univ.filter (· ≤ i), (fFactors l j).eval (x j) := by
  simp [prefixFactorProd, map_prod]

private lemma prefixFactorProd_zero {r n : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (hi : 0 < n) :
    prefixFactorProd fFactors l ⟨0, hi⟩ = univarLift ⟨0, hi⟩ (fFactors l ⟨0, hi⟩) := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨0, hi⟩) = {⟨0, hi⟩} := by
    ext j
    have hj := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.le_def]
    omega
  simp [prefixFactorProd, hfilt]

private lemma prefixFactorProd_succ {r n k : ℕ} (fFactors : Fin r → Fin n → Polynomial ℝ)
    (l : Fin r) (hi : k + 1 < n) :
    prefixFactorProd fFactors l ⟨k + 1, hi⟩ =
      univarLift ⟨k + 1, hi⟩ (fFactors l ⟨k + 1, hi⟩) *
        prefixFactorProd fFactors l ⟨k, Nat.lt_of_succ_lt hi⟩ := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k + 1, hi⟩) =
      insert ⟨k + 1, hi⟩ (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hi⟩) := by
    ext j
    have hj := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_def]
    omega
  have hnotMem : (⟨k + 1, hi⟩ : Fin n) ∉
      Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨k, Nat.lt_of_succ_lt hi⟩ := by
    simp
  simp [prefixFactorProd, hfilt, Finset.prod_insert hnotMem]

private lemma tVar_sub_prefixFactorProd_mem_span {r n : ℕ}
    (fFactors : Fin r → Fin n → Polynomial ℝ) (l : Fin r) (i : Fin n) :
    X (tVar l i) - liftXPoly (prefixFactorProd fFactors l i) ∈
      Ideal.span (Set.range fun p : Fin r × Fin n ↦ lrLiftEq fFactors p.1 p.2) := by
  rcases i with ⟨k, hi⟩
  induction k with
  | zero =>
    rw [prefixFactorProd_zero, liftXPoly_def, univarLift_def]
    have hmap : MvPolynomial.rename xVar (Polynomial.aeval (X ⟨0, hi⟩) (fFactors l ⟨0, hi⟩)) =
        univarLift (xVar (r := r) ⟨0, hi⟩) (fFactors l ⟨0, hi⟩) := by
      induction (fFactors l ⟨0, hi⟩) using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq, univarLift_def]
      | monomial m c => simp [univarLift_def, Polynomial.aeval_monomial, MvPolynomial.rename_X]
    rw [hmap]
    exact Ideal.subset_span ⟨(l, ⟨0, hi⟩), rfl⟩
  | succ k ih =>
    have ihk := ih (Nat.lt_of_succ_lt hi)
    rw [prefixFactorProd_succ, map_mul, liftXPoly_def, univarLift_def]
    have hmap :
        MvPolynomial.rename xVar (Polynomial.aeval (X ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩)) =
          univarLift (xVar (r := r) ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩) := by
      induction (fFactors l ⟨k + 1, hi⟩) using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq, univarLift_def]
      | monomial m c => simp [univarLift_def, Polynomial.aeval_monomial, MvPolynomial.rename_X]
    rw [hmap]
    let f_next := univarLift (xVar (r := r) ⟨k + 1, hi⟩) (fFactors l ⟨k + 1, hi⟩)
    have hdecomp :
        X (tVar l ⟨k + 1, hi⟩) -
          f_next * MvPolynomial.rename xVar
            (prefixFactorProd fFactors l ⟨k, Nat.lt_of_succ_lt hi⟩) =
        lrLiftEq fFactors l ⟨k + 1, hi⟩ +
          f_next * (X (tVar l ⟨k, Nat.lt_of_succ_lt hi⟩) -
            MvPolynomial.rename xVar
              (prefixFactorProd fFactors l ⟨k, Nat.lt_of_succ_lt hi⟩)) := by
      dsimp only [f_next]
      rw [lrLiftEq_succ]
      ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.subset_span ⟨(l, ⟨k + 1, hi⟩), rfl⟩)
      (Ideal.mul_mem_left _ f_next ihk)

private lemma exists_bound_prefixFactorProd {r n m : ℕ}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    (l : Fin r) (i : Fin n) :
    ∃ B : ℝ, 0 < B ∧
      C (B ^ 2) - prefixFactorProd fFactors l i ^ 2 ∈
        AddSubmonoid.quadraticModuleClosure (Set.range g) := by
  have hcomp : IsCompact (popFeasible g) := isCompact_popFeasible hArch
  have hcont : Continuous (fun x : Fin n → ℝ ↦ |eval x (prefixFactorProd fFactors l i)|) := by
    simp_rw [eval_prefixFactorProd]
    fun_prop
  obtain ⟨M, hM⟩ := (hcomp.image hcont).bddAbove
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by
    have h0 := le_max_right M 0
    linarith
  refine ⟨B, hB_pos, MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch ?_⟩
  intro x hx
  rw [basicClosedSet_quadraticModuleClosure, ← popFeasible_def] at hx
  have hleM : |eval x (prefixFactorProd fFactors l i)| ≤ M := hM ⟨x, hx, rfl⟩
  have hltB : |eval x (prefixFactorProd fFactors l i)| < B := by
    have h0 := le_max_left M 0
    linarith
  have hsq : eval x (prefixFactorProd fFactors l i) ^ 2 < B ^ 2 := by
    nlinarith [sq_abs (eval x (prefixFactorProd fFactors l i)),
      abs_nonneg (eval x (prefixFactorProd fFactors l i))]
  simp [sub_pos, hsq]

private lemma ideal_span_subset_quadraticModuleClosure_union_neg {σ H : Type*}
    (g : Set (MvPolynomial σ ℝ)) (h : H → MvPolynomial σ ℝ) {p : MvPolynomial σ ℝ}
    (hp : p ∈ Ideal.span (Set.range h)) :
    p ∈ AddSubmonoid.quadraticModuleClosure (g ∪ Set.range h ∪ Set.range (fun e ↦ -h e)) := by
  classical
  let M := AddSubmonoid.quadraticModuleClosure (g ∪ Set.range h ∪ Set.range (fun e ↦ -h e))
  have hqm : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  have hmul : ∀ (a : MvPolynomial σ ℝ) (e : H), a * h e ∈ M := fun a e ↦ by
    have hid : (C (2⁻¹ : ℝ) * (a + 1)) ^ 2 * h e +
        (C (2⁻¹ : ℝ) * (a - 1)) ^ 2 * (-h e) = a * h e := by
      have hsq : (C (2⁻¹ : ℝ) : MvPolynomial σ ℝ) ^ 2 = C (4⁻¹ : ℝ) := by
        rw [← map_pow]
        norm_num
      have hC4 : (C (4⁻¹ : ℝ) : MvPolynomial σ ℝ) * 4 = 1 := by
        rw [← map_ofNat C 4, ← map_mul]
        norm_num
      calc _ = C (4⁻¹ : ℝ) * ((a + 1) ^ 2 - (a - 1) ^ 2) * h e := by
              rw [mul_pow, mul_pow, hsq]
              ring
        _ = (C (4⁻¹ : ℝ) * 4) * (a * h e) := by ring
        _ = a * h e := by rw [hC4, one_mul]
    exact hid ▸ add_mem
      (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (Or.inl (Or.inr ⟨e, rfl⟩))))
      (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ (Or.inr ⟨e, rfl⟩)))
  have hall : ∀ a : MvPolynomial σ ℝ, a * p ∈ M := by
    refine Submodule.span_induction (p := fun y _ ↦ ∀ a : MvPolynomial σ ℝ, a * y ∈ M)
      ?_ (fun a ↦ by simp)
      (fun u v _ _ ihu ihv a ↦ by
        rw [mul_add]
        exact add_mem (ihu a) (ihv a))
      (fun c u _ ihu a ↦ by
        rw [smul_eq_mul, ← mul_assoc]
        exact ihu (a * c)) hp
    rintro _ ⟨e, rfl⟩ a
    exact hmul a e
  simpa using hall 1

/-- **Proposition 3.1 (`\label{prop1}`)**: if the original constraint family `g` generates an
Archimedean quadratic module in `MvPolynomial (Fin n) ℝ`, then `liftedCombinedGens fFactors g`
generates an Archimedean quadratic module in `MvPolynomial (LiftedVar r n) ℝ`. -/
theorem isArchimedean_lifted_of_isArchimedean {r n m : ℕ}
    (fFactors : Fin r → Fin n → Polynomial ℝ) {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule) :
    (AddSubmonoid.quadraticModuleClosure
      (liftedCombinedGens fFactors g)).IsArchimedeanQuadraticModule := by
  let M := AddSubmonoid.quadraticModuleClosure (liftedCombinedGens fFactors g)
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq]
  refine ⟨hM, fun v ↦ ?_⟩
  rcases v with i | ⟨l, i⟩
  · obtain ⟨N, hN⟩ :=
      (AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mp hArch).2 i
    refine ⟨N, ?_⟩
    simpa [liftXPoly_def] using
      liftXPoly_mem_quadraticModuleClosure (r := r) (fFactors := fFactors) hN
  · obtain ⟨B, _, hB⟩ := exists_bound_prefixFactorProd (fFactors := fFactors) hArch l i
    obtain ⟨N, hBN⟩ := exists_nat_ge (B ^ 2)
    have hdiff_nat : C ((N : ℝ) - B ^ 2) ∈ M := by
      have hid : (C ((N : ℝ) - B ^ 2) : MvPolynomial (LiftedVar r n) ℝ) =
          (C (Real.sqrt ((N : ℝ) - B ^ 2))) ^ 2 := by
        rw [← map_pow, Real.sq_sqrt (sub_nonneg.mpr hBN)]
      rw [hid]
      exact hM.sq_mem _
    have hP_bound : C (B ^ 2) - liftXPoly (r := r) (prefixFactorProd fFactors l i) ^ 2 ∈ M := by
      have hl := liftXPoly_mem_quadraticModuleClosure (r := r) (fFactors := fFactors) hB
      simpa [map_sub, map_pow] using hl
    have hid_sq :
        liftXPoly (r := r) (prefixFactorProd fFactors l i) ^ 2 - X (tVar l i) ^ 2 =
          (-(liftXPoly (r := r) (prefixFactorProd fFactors l i) + X (tVar l i))) *
            (X (tVar l i) - liftXPoly (r := r) (prefixFactorProd fFactors l i)) := by
      ring
    have hT_diff :
        liftXPoly (r := r) (prefixFactorProd fFactors l i) ^ 2 - X (tVar l i) ^ 2 ∈ M := by
      rw [hid_sq]
      exact ideal_span_subset_quadraticModuleClosure_union_neg _ _
        (Ideal.mul_mem_left _ _ (tVar_sub_prefixFactorProd_mem_span fFactors l i))
    have hsum :
        (N : MvPolynomial (LiftedVar r n) ℝ) - X (tVar l i) ^ 2 =
          C ((N : ℝ) - B ^ 2) +
            (C (B ^ 2) - liftXPoly (r := r) (prefixFactorProd fFactors l i) ^ 2) +
            (liftXPoly (r := r) (prefixFactorProd fFactors l i) ^ 2 - X (tVar l i) ^ 2) := by
      simp only [map_sub, map_natCast]
      ring
    refine ⟨N, ?_⟩
    rw [hsum]
    exact add_mem (add_mem hdiff_nat hP_bound) hT_diff

/-- Explicit `𝒬(g) + ℐ(h)` decomposition of `C R' - ∑ v, X v ^ 2` in Proposition 3.1. -/
theorem exists_archimedean_decomp_lifted {r n m : ℕ}
    (fFactors : Fin r → Fin n → Polynomial ℝ) {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule) :
    ∃ (R' : ℝ) (q : MvPolynomial (LiftedVar r n) ℝ)
      (τ : (Fin r × Fin n) →₀ MvPolynomial (LiftedVar r n) ℝ),
      0 < R' ∧
      q ∈ AddSubmonoid.quadraticModuleClosure
        (Set.range fun j : Fin m ↦ liftXPoly (r := r) (g j)) ∧
      C R' - ∑ v : LiftedVar r n, X v ^ 2 =
        q + ∑ e ∈ τ.support, τ e * lrLiftEq fFactors e.1 e.2 := by
  have hArch' := isArchimedean_lifted_of_isArchimedean fFactors hArch
  obtain ⟨N, hN⟩ :=
    (AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mp hArch').2
  have hmem : C ((N : ℝ) + 1) - ∑ v : LiftedVar r n, X v ^ 2 ∈
      AddSubmonoid.quadraticModuleClosure (liftedCombinedGens fFactors g) := by
    have h1 : (1 : MvPolynomial (LiftedVar r n) ℝ) ∈
        AddSubmonoid.quadraticModuleClosure (liftedCombinedGens fFactors g) :=
      (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).one_mem
    have heq : C ((N : ℝ) + 1) - ∑ v : LiftedVar r n, X v ^ 2 =
        1 + ((N : MvPolynomial (LiftedVar r n) ℝ) - ∑ v : LiftedVar r n, X v ^ 2) := by
      simp only [map_add, map_natCast, map_one]
      ring
    rw [heq]
    exact add_mem h1 hN
  obtain ⟨q, hq, τ, hdecomp⟩ :=
    (mem_quadraticModuleClosure_union_neg_iff
      (fun j : Fin m ↦ liftXPoly (r := r) (g j))
      (fun p : Fin r × Fin n ↦ lrLiftEq fFactors p.1 p.2)
      (C ((N : ℝ) + 1) - ∑ v : LiftedVar r n, X v ^ 2)).mp hmem
  exact ⟨(N : ℝ) + 1, q, τ, by positivity, hq, hdecomp⟩

end ArchimedeanLifting

/-! ### Corollary 3.1.1: Ambient Clique Norm Bound and Unaugmented Counterexample -/

section CorollaryAndCounterexample

/-- **Corollary 3.1.1 (`Full_draft.tex:494`, ambient clique-norm containment at line 505)**: for
any subset of variables `S : Finset (LiftedVar r n)`, `C R' - ∑ v ∈ S, X v ^ 2` belongs to the
ambient quadratic module plus equality ideal `𝒬(g) + ℐ(h)`. -/
theorem ambient_clique_norm_bound_of_isArchimedean {r n m : ℕ}
    (fFactors : Fin r → Fin n → Polynomial ℝ) {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule) :
    ∃ R' : ℝ, 0 < R' ∧ ∀ S : Finset (LiftedVar r n),
      C R' - ∑ v ∈ S, X v ^ 2 ∈
        AddSubmonoid.quadraticModuleClosure (liftedCombinedGens fFactors g) := by
  let M := AddSubmonoid.quadraticModuleClosure (liftedCombinedGens fFactors g)
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  have hArch' := isArchimedean_lifted_of_isArchimedean fFactors hArch
  obtain ⟨N, hN⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mp hArch').2
  refine ⟨(N : ℝ) + 1, by positivity, fun S ↦ ?_⟩
  have h1 : (1 : MvPolynomial (LiftedVar r n) ℝ) ∈ M := hM.one_mem
  have hcompl : ∑ v ∈ Finset.univ \ S, (X v : MvPolynomial (LiftedVar r n) ℝ) ^ 2 ∈ M :=
    sum_mem fun v _ ↦ hM.sq_mem (X v)
  have hsplit : ∑ v : LiftedVar r n, (X v : MvPolynomial (LiftedVar r n) ℝ) ^ 2 =
      (∑ v ∈ S, (X v : MvPolynomial (LiftedVar r n) ℝ) ^ 2) +
        ∑ v ∈ Finset.univ \ S, (X v : MvPolynomial (LiftedVar r n) ℝ) ^ 2 := by
    have hs := Finset.sum_sdiff
      (f := fun v : LiftedVar r n ↦ (X v : MvPolynomial (LiftedVar r n) ℝ) ^ 2)
      (Finset.subset_univ S)
    rw [← hs, add_comm]
  have heq : C ((N : ℝ) + 1) - ∑ v ∈ S, X v ^ 2 =
      1 + ((N : MvPolynomial (LiftedVar r n) ℝ) - ∑ v : LiftedVar r n, X v ^ 2) +
        ∑ v ∈ Finset.univ \ S, X v ^ 2 := by
    rw [hsplit]
    simp only [map_add, map_natCast, map_one]
    ring
  rw [heq]
  exact add_mem (add_mem h1 hN) hcompl

/-- **Counterexample to unaugmented clique Archimedeanness in Corollary 3.1.1
(`Full_draft.tex:494`)**:
For `r = 1, n = 2`, constant univariate factors `f_{0,0} = f_{0,1} = 1`, and unit-box constraints
`g_0(x_0) = 1 - x_0^2`, `g_1(x_1) = 1 - x_1^2`, the original set `K` is Archimedean, and the
2-clique tree decomposition `I 0 = {x_0, t_{0,0}, t_{0,1}}`, `I 1 = {x_1, t_{0,0}, t_{0,1}}`
contains every constraint in a single clique (`g_0, h_{0,0}` in `I 0` and `g_1, h_{0,1}` in `I 1`),
yet the unaugmented clique quadratic module on `I 1` generated solely by `{g_1, ±h_{0,1}}` is
*not* Archimedean because `t_{0,0}` is unconstrained inside clique `1` alone. -/
theorem not_isCliqueArchimedean_unaugmented_example :
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![1 - X 0 ^ 2, 1 - X 1 ^ 2]
    let I1 : Finset (LiftedVar 1 2) := {xVar 1, tVar 0 0, tVar 0 1}
    let x1 : I1 := ⟨xVar 1, by simp [I1]⟩
    let t00 : I1 := ⟨tVar 0 0, by simp [I1]⟩
    let t01 : I1 := ⟨tVar 0 1, by simp [I1]⟩
    let g1_clique : MvPolynomial I1 ℝ := 1 - X x1 ^ 2
    let h01_clique : MvPolynomial I1 ℝ := X t01 - X t00 * 1
    (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule ∧
      ¬ (AddSubmonoid.quadraticModuleClosure ({g1_clique, h01_clique, -h01_clique} :
        Set (MvPolynomial I1 ℝ))).IsArchimedeanQuadraticModule := by
  intro g I1 x1 t00 t01 g1_clique h01_clique
  refine ⟨isArchimedeanQuadraticModule_unitBox_fin2.1, fun hArch1 ↦ ?_⟩
  obtain ⟨N, hN⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mp hArch1).2 t00
  let y : I1 → ℝ := fun v ↦ if v = x1 then 0 else (N : ℝ) + 1
  have hne1 : t01 ≠ x1 := fun h ↦ absurd (congrArg Subtype.val h) (by simp [t01, x1])
  have hne0 : t00 ≠ x1 := fun h ↦ absurd (congrArg Subtype.val h) (by simp [t00, x1])
  have hy_mem : y ∈ basicClosedSet
      (AddSubmonoid.quadraticModuleClosure ({g1_clique, h01_clique, -h01_clique} :
        Set (MvPolynomial I1 ℝ)) : Set (MvPolynomial I1 ℝ)) := by
    rw [basicClosedSet_quadraticModuleClosure]
    rintro p (rfl | rfl | rfl)
    · simp [g1_clique, y]
    · simp [h01_clique, y, hne1, hne0]
    · simp [h01_clique, y, hne1, hne0]
  have heval := hy_mem _ hN
  simp only [map_sub, map_natCast, map_pow, eval_X, y, hne0, ↓reduceIte, sub_nonneg] at heval
  nlinarith

/-- **Valid implied variable bounds from Proposition 3.1**: when `g` generates an Archimedean
quadratic module on `Fin n`, there exists `R' > 0` such that `0 ≤ R' - z v ^ 2` for every
lifted feasible point `z ∈ liftedFeasible fFactors g` and every variable `v : LiftedVar r n`. -/
theorem exists_liftedVar_bound_of_isArchimedean {r n m : ℕ}
    (fFactors : Fin r → Fin n → Polynomial ℝ) {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule) :
    ∃ R' : ℝ, 0 < R' ∧ ∀ z ∈ liftedFeasible fFactors g, ∀ v : LiftedVar r n,
      0 ≤ eval z (C R' - X v ^ 2) := by
  obtain ⟨R', hR'_pos, hR'⟩ := ambient_clique_norm_bound_of_isArchimedean fFactors hArch
  refine ⟨R', hR'_pos, fun z hz v ↦ ?_⟩
  have hmem := hR' {v}
  have heval : eval z (C R' - ∑ w ∈ ({v} : Finset (LiftedVar r n)), X w ^ 2) ≥ 0 := by
    have hsub := basicClosedSet_quadraticModuleClosure (liftedCombinedGens fFactors g)
    have hz_in : z ∈ basicClosedSet (liftedCombinedGens fFactors g) := by
      rw [mem_basicClosedSet_iff]
      rintro p ((⟨j, rfl⟩ | ⟨⟨l, i⟩, rfl⟩) | ⟨⟨l, i⟩, rfl⟩)
      · rw [eval_liftXPoly]
        exact (mem_popFeasible_iff.mp (mem_liftedFeasible_iff.mp hz).1) j
      · have heq := hz.2 l i
        linarith
      · have heq := hz.2 l i
        simp [heq]
    rw [← hsub] at hz_in
    exact hz_in _ hmem
  simpa using heval

/-- **Repaired Corollary 3.1.1 (`Full_draft.tex:494`, clique Archimedeanness with implied variable
bounds)**:
if each clique `I a` includes implied quadratic variable bounds `C (B a v ^ 2) - X v ^ 2` (for
instance with `B a v = Real.sqrt R'` from `exists_liftedVar_bound_of_isArchimedean`), then every
clique's inequality quadratic module `𝒬(g_a)` (and hence its inequality-plus-equality quadratic
module) is Archimedean. -/
theorem isCliqueArchimedean_lifted_augmented {r n : ℕ} {ι : Type*}
    {I : ι → Finset (LiftedVar r n)} {J : ι → Type*}
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ)
    (hbounds : ∀ (a : ι) (v : I a), ∃ B : ℝ,
      C (B ^ 2) - X v ^ 2 ∈ AddSubmonoid.quadraticModuleClosure (Set.range (g_a a))) :
    IsCliqueArchimedean g_a := by
  intro a
  let M := AddSubmonoid.quadraticModuleClosure (Set.range (g_a a))
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq]
  refine ⟨hM, fun v ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbounds a v
  obtain ⟨N, hBN⟩ := exists_nat_ge (B ^ 2)
  have hdiff : C ((N : ℝ) - B ^ 2) ∈ M := by
    have hid : (C ((N : ℝ) - B ^ 2) : MvPolynomial (I a) ℝ) =
        (C (Real.sqrt ((N : ℝ) - B ^ 2))) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt (sub_nonneg.mpr hBN)]
    rw [hid]
    exact hM.sq_mem _
  have hsum : (N : MvPolynomial (I a) ℝ) - X v ^ 2 =
      C ((N : ℝ) - B ^ 2) + (C (B ^ 2) - X v ^ 2) := by
    simp only [map_sub, map_natCast]
    ring
  refine ⟨N, ?_⟩
  rw [hsum]
  exact add_mem hdiff hB

end CorollaryAndCounterexample

/-! ### Theorem 3.2: Asymptotic Convergence of the LRPOP Hierarchy -/

section LRPOPConvergence

private lemma nonempty_and_sparseEqOptVal_eq {r n m : ℕ} {ι : Type*} [Fintype ι]
    {I : ι → Finset (LiftedVar r n)} {J H : ι → Type*}
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hf_rep : ∑ a, cliqueLift I a (f_a a) = lrLiftedObj r n)
    (hfeas_eq : sparseEqFeasible I g_a h_a = liftedFeasible fFactors g)
    (hne : (popFeasible g).Nonempty) :
    (sparseEqFeasible I g_a h_a).Nonempty ∧
      sparseEqOptVal I g_a h_a f_a = popOptVal (cpPoly r n fFactors) g := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [hfeas_eq]
    exact ⟨liftPoint fFactors x₀, liftPoint_mem_liftedFeasible fFactors hx₀⟩
  · rw [← liftedOptVal_eq_popOptVal fFactors g, sparseEqOptVal_def, liftedOptVal_def, hf_rep,
      hfeas_eq]
    congr 1
    ext
    simp [eq_comm]

/-- **Theorem 3.2 (LRPOP Dual Convergence)**: over a correlative sparsity decomposition `(T, I)`
of `LiftedVar r n`, if each clique's inequality-and-equality quadratic module is Archimedean,
`popFeasible g` is nonempty, and `(f_a, g_a, h_a)` faithfully decomposes `(lrLiftedObj r n,
liftedFeasible fFactors g)`, then `lrSOSVal k I g_a h_a f_a` converges to the global minimum
`popOptVal (cpPoly r n fFactors) g` as `k → ∞`. -/
theorem tendsto_lrSOSVal {r n m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset (LiftedVar r n)}
    (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g_a a) ∪ Set.range (h_a a) ∪
      Set.range (fun e ↦ -h_a a e))).IsArchimedeanQuadraticModule)
    (hf_rep : ∑ a, cliqueLift I a (f_a a) = lrLiftedObj r n)
    (hfeas_eq : sparseEqFeasible I g_a h_a = liftedFeasible fFactors g)
    (hne : (popFeasible g).Nonempty) :
    Tendsto (fun k : ℕ ↦ lrSOSVal k I g_a h_a f_a) atTop
      (nhds (popOptVal (cpPoly r n fFactors) g)) := by
  obtain ⟨hne_sp, hopt_eq⟩ := nonempty_and_sparseEqOptVal_eq g_a h_a f_a hf_rep hfeas_eq hne
  rw [← hopt_eq]
  exact tendsto_sparseEqSOSVal hDecomp g_a h_a hArch hne_sp f_a

/-- **Theorem 3.2 (LRPOP Primal Convergence)**: under the same hypotheses, the LRPOP moment
relaxation values `lrMomentVal k I g_a h_a f_a` converge to `popOptVal (cpPoly r n fFactors) g`
as `k → ∞`. -/
theorem tendsto_lrMomentVal {r n m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset (LiftedVar r n)}
    (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Finite (J a)] [∀ a, Finite (H a)]
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g_a a) ∪ Set.range (h_a a) ∪
      Set.range (fun e ↦ -h_a a e))).IsArchimedeanQuadraticModule)
    (hf_rep : ∑ a, cliqueLift I a (f_a a) = lrLiftedObj r n)
    (hfeas_eq : sparseEqFeasible I g_a h_a = liftedFeasible fFactors g)
    (hne : (popFeasible g).Nonempty) :
    Tendsto (fun k : ℕ ↦ lrMomentVal k I g_a h_a f_a) atTop
      (nhds (popOptVal (cpPoly r n fFactors) g)) := by
  obtain ⟨hne_sp, hopt_eq⟩ := nonempty_and_sparseEqOptVal_eq g_a h_a f_a hf_rep hfeas_eq hne
  rw [← hopt_eq]
  exact tendsto_sparseEqMomentVal hDecomp g_a h_a hArch hne_sp f_a

/-- **Existence of LRPOP Dual SOS Certificates (`Full_draft.tex:511`)**: under the hypotheses of
Theorem 3.2, every strict lower bound `lam < popOptVal (cpPoly r n fFactors) g` is certified by
`IsLRSOSFeasible k I g_a h_a f_a lam` for all sufficiently large relaxation orders `k ≥ k₀`. -/
theorem exists_isLRSOSFeasible_of_lt_popOptVal {r n m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset (LiftedVar r n)}
    (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    {fFactors : Fin r → Fin n → Polynomial ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (g_a : ∀ a, J a → MvPolynomial (I a) ℝ) (h_a : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g_a a) ∪ Set.range (h_a a) ∪
      Set.range (fun e ↦ -h_a a e))).IsArchimedeanQuadraticModule)
    (hf_rep : ∑ a, cliqueLift I a (f_a a) = lrLiftedObj r n)
    (hfeas_eq : sparseEqFeasible I g_a h_a = liftedFeasible fFactors g)
    (hne : (popFeasible g).Nonempty) {lam : ℝ}
    (hlam : lam < popOptVal (cpPoly r n fFactors) g) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsLRSOSFeasible k I g_a h_a f_a lam := by
  obtain ⟨hne_sp, hopt_eq⟩ := nonempty_and_sparseEqOptVal_eq g_a h_a f_a hf_rep hfeas_eq hne
  rw [← hopt_eq] at hlam
  exact exists_isSparseEqSOSFeasible_of_lt_sparseEqOptVal hDecomp g_a h_a hArch hne_sp f_a hlam

end LRPOPConvergence

end Papers.arxiv_2512_08394
