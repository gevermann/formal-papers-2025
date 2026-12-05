module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00156.EmbeddingExamples
public import Papers.arxiv_2501_00156.TorsionFreeSpecialisation

import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Root Count Monotonicity and Lemma 2.8 Counterexample

Formalization of Section 2.2, Lemma 2.8 (`\label{lem:degree}`) of Oliver Daisey, Yue Ren, and
Yuvraj Singh, *Embedding polynomial systems into vertically parametrised families: A case study on
ODEbase* (`arXiv:2501.00156v1`).

## Main declarations

- **Column-restriction and support-inclusion monotonicity (Lemma 2.8 repair)**:
  - `genericDim_verticalIdeal_castSucc_le_zero`: dropping the last vertical parameter preserves
    non-positivity of generic dimension whenever the incidence quotient is a domain into which
    `K[a]` injects.
  - `genericRootCount_verticalIdeal_castSucc_le`: dropping the last vertical parameter does not
    increase the generic root count under the same incidence-domain hypothesis.
  - `genericRootCount_verticalIdeal_castAdd_le`: inductively dropping the last `d` vertical
    parameters does not increase the generic root count whenever each intermediate incidence
    quotient is a domain into which its parameter ring injects.
  - `genericRootCount_verticalIdeal_castAdd_le_of_closedFiber`: closed-fibre criterion invoking
    dominance from `VerticalDimension`.
  - `genericRootCount_minimalVerticalIdeal_le_of_dropLast`: specialising to minimal vertical
    ideals when `F` is obtained from a complete intersection `G` by dropping a single column.
  - `genericRootCount_minimalVerticalIdeal_le_of_support_subset`: sharp arbitrary-support
    monotonicity for minimal vertical ideals whenever `systemSupport F ⊆ systemSupport G`,
    coefficients agree on `systemSupport F`, and `F` generates a complete intersection.
- **Counterexample to unmodified support inclusion (Lemma 2.8 erratum)**:
  - `counterexSupp`, `counterexSysF`, `counterexSysG`: two generating sets of
    `⟨x₁ - 1, x₂ - 1⟩ ⊆ K[x₁±, x₂±]` over any field `K` with `2 ≠ 0`.
  - `counterex_support_subset`: `Supp(F i) ⊆ Supp(G i)` for all `i : Fin 2`.
  - `span_range_counterexSysF_eq`, `span_range_counterexSysG_eq`,
    `isCompleteIntersection_counterex`: both `F` and `G` generate the same codimension-`2`
    complete intersection `⟨x₁ - 1, x₂ - 1⟩`.
  - `genericRootCount_minimalVerticalIdeal_counterexSysF`,
    `genericRootCount_minimalVerticalIdeal_counterexSysG`, `lemma_degree_counterexample`:
    `ℓ_{I_F, K(a)} = 2 > 1 = ℓ_{I_G, K(a)}`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 2.2, Lemma 2.8 (`\label{lem:degree}`):
  `genericDim_verticalIdeal_castSucc_le_zero`, `genericRootCount_verticalIdeal_castSucc_le`,
  `genericRootCount_verticalIdeal_castAdd_le`,
  `genericRootCount_verticalIdeal_castAdd_le_of_closedFiber`,
  `genericRootCount_minimalVerticalIdeal_le_of_dropLast`,
  `genericRootCount_minimalVerticalIdeal_le_of_support_subset`,
  `lemma_degree_counterexample`.
-/

public section

namespace Papers.arxiv_2501_00156

open AddMonoidAlgebra Finset Polynomial TensorProduct

/-! ### Single-column and multi-column drop monotonicity -/

section Monotonicity

/-- Dropping the last vertical parameter preserves non-positivity of generic dimension whenever
the parametrised quotient `K[a][x±] ⧸ verticalIdeal S c` is an integral domain into which `K[a]`
injects. -/
theorem genericDim_verticalIdeal_castSucc_le_zero {k m n : ℕ} {K : Type*} [Field K]
    (S : Fin (m + 1) → Fin n → ℤ) (c : Matrix (Fin k) (Fin (m + 1)) K)
    [IsDomain (ParamLaurent (m + 1) n K ⧸ verticalIdeal S c)]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin (m + 1)) K)
      (ParamLaurent (m + 1) n K ⧸ verticalIdeal S c)))
    (hdim : genericDim (verticalIdeal S c) ≤ 0) :
    genericDim (verticalIdeal (S ∘ Fin.castSucc) (c.submatrix id Fin.castSucc)) ≤ 0 := by
  let L := FractionRing (MvPolynomial (Fin m) K)
  let A := Polynomial L
  let KA := FractionRing A
  let I := verticalIdeal S c
  let I' := verticalIdeal (S ∘ Fin.castSucc) (c.submatrix id Fin.castSucc)
  let J := I.map (mapToPolyFrac K m n).toRingHom
  let M := MvLaurent n A ⧸ J
  have htor : NoZeroSMulDivisors A M := noZeroSMulDivisors_quotient_mapToPolyFrac I hinj
  have hfin_JKA : FiniteDimensional KA _ := (finiteDimensional_and_finrank_fracPoly_quot I hdim).1
  have hfin_tens : FiniteDimensional KA (KA ⊗[A] M) :=
    Module.Finite.equiv (tensorFracLaurEquiv J).symm
  have hfin_special : FiniteDimensional L
      (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule A M))) :=
    @finiteDimensional_quotient_span_X_of_fractionRing L M _ _ _ _ _ htor hfin_tens
  let eqv₀ : (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule A M))) ≃ₗ[L]
      (GenericLaurent m n K ⧸ idealGenericSpecialize I') :=
    (quotSpanXLaurEquiv J).trans
      ((Submodule.quotEquivOfEq _ _ (map_evalZero_verticalIdeal S c)).restrictScalars L)
  have hfin_quot : FiniteDimensional L (GenericLaurent m n K ⧸ idealGenericSpecialize I') :=
    Module.Finite.equiv eqv₀
  have hft : Algebra.FiniteType L (GenericLaurent m n K) := MvLaurent.finiteType L n
  have hft_quot : Algebra.FiniteType L (GenericLaurent m n K ⧸ idealGenericSpecialize I') :=
    Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ L (idealGenericSpecialize I')) Ideal.Quotient.mk_surjective
  have hle' : Ring.KrullDimLE 0 (GenericLaurent m n K ⧸ idealGenericSpecialize I') :=
    (_root_.Module.finite_iff_krullDimLE_zero L _).mp hfin_quot
  rw [genericDim_def]
  exact Ring.krullDimLE_iff.mp hle'

/-- Dropping the last vertical parameter does not increase the generic root count whenever the
parametrised quotient `K[a][x±] ⧸ verticalIdeal S c` is an integral domain into which `K[a]`
injects. -/
theorem genericRootCount_verticalIdeal_castSucc_le {k m n : ℕ} {K : Type*} [Field K]
    (S : Fin (m + 1) → Fin n → ℤ) (c : Matrix (Fin k) (Fin (m + 1)) K)
    [IsDomain (ParamLaurent (m + 1) n K ⧸ verticalIdeal S c)]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin (m + 1)) K)
      (ParamLaurent (m + 1) n K ⧸ verticalIdeal S c))) :
    genericRootCount (verticalIdeal (S ∘ Fin.castSucc) (c.submatrix id Fin.castSucc)) ≤
      genericRootCount (verticalIdeal S c) := by
  rcases le_or_gt (genericDim (verticalIdeal S c)) 0 with hdim | hpos
  · have hdim' :
        genericDim (verticalIdeal (S ∘ Fin.castSucc) (c.submatrix id Fin.castSucc)) ≤ 0 :=
      genericDim_verticalIdeal_castSucc_le_zero S c hinj hdim
    rw [genericRootCount_eq_finrank_of_dim_le_zero hdim',
      genericRootCount_eq_finrank_of_dim_le_zero hdim]
    norm_cast
    let L := FractionRing (MvPolynomial (Fin m) K)
    let A := Polynomial L
    let KA := FractionRing A
    let I := verticalIdeal S c
    let I' := verticalIdeal (S ∘ Fin.castSucc) (c.submatrix id Fin.castSucc)
    let J := I.map (mapToPolyFrac K m n).toRingHom
    let M := MvLaurent n A ⧸ J
    have htor : NoZeroSMulDivisors A M := noZeroSMulDivisors_quotient_mapToPolyFrac I hinj
    obtain ⟨hfin_KA, hfinrank_KA_K₁⟩ := finiteDimensional_and_finrank_fracPoly_quot I hdim
    have hfin_tens : FiniteDimensional KA (KA ⊗[A] M) :=
      Module.Finite.equiv (tensorFracLaurEquiv J).symm
    let eqv₀ : (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule A M))) ≃ₗ[L]
        (GenericLaurent m n K ⧸ idealGenericSpecialize I') :=
      (quotSpanXLaurEquiv J).trans
        ((Submodule.quotEquivOfEq _ _ (map_evalZero_verticalIdeal S c)).restrictScalars L)
    have h1 : Module.finrank L (GenericLaurent m n K ⧸ idealGenericSpecialize I') =
        Module.finrank L
          (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule A M))) :=
      eqv₀.symm.finrank_eq
    have h2 : Module.finrank L
          (M ⧸ (Ideal.span {(Polynomial.X : Polynomial L)} • (⊤ : Submodule A M))) ≤
        Module.finrank KA (KA ⊗[A] M) :=
      @finrank_quotient_span_X_le_finrank_fractionRing L M _ _ _ _ _ htor hfin_tens
    have h3 : Module.finrank KA (KA ⊗[A] M) = Module.finrank KA _ :=
      (tensorFracLaurEquiv J).finrank_eq
    exact h1.le.trans (h2.trans (h3.trans hfinrank_KA_K₁).le)
  · rw [genericRootCount_eq_top_of_dim_pos hpos]
    exact le_top

/-- Dropping the last `d` vertical parameters inductively does not increase the generic root count
whenever each intermediate column-restricted vertical ideal has a domain incidence quotient into
which its parameter ring injects. -/
theorem genericRootCount_verticalIdeal_castAdd_le {k m n : ℕ} {K : Type*} [Field K] :
    ∀ (d : ℕ) (S : Fin (m + d) → Fin n → ℤ) (c : Matrix (Fin k) (Fin (m + d)) K),
      (∀ t : Fin d,
        let f : Fin (m + t.val + 1) → Fin (m + d) := fun j ↦ ⟨j.val, by omega⟩
        IsDomain (ParamLaurent (m + t.val + 1) n K ⧸ verticalIdeal (S ∘ f) (c.submatrix id f)) ∧
        Function.Injective (algebraMap (MvPolynomial (Fin (m + t.val + 1)) K)
          (ParamLaurent (m + t.val + 1) n K ⧸ verticalIdeal (S ∘ f) (c.submatrix id f)))) →
      genericRootCount (verticalIdeal (S ∘ Fin.castAdd d) (c.submatrix id (Fin.castAdd d))) ≤
        genericRootCount (verticalIdeal S c)
  | 0, S, c, _ => by
    have hS : S ∘ Fin.castAdd 0 = S := funext fun _ ↦ rfl
    have hc : c.submatrix id (Fin.castAdd 0) = c := Matrix.ext fun _ _ ↦ rfl
    rw [hS, hc]
  | d + 1, S, c, h => by
    have hlast := h (Fin.last d)
    dsimp only [Fin.val_last] at hlast
    have hS_last : S ∘ (fun j : Fin (m + d + 1) ↦ (⟨j.val, by omega⟩ : Fin (m + (d + 1)))) = S :=
      funext fun j ↦ congrArg S (Fin.ext rfl)
    have hc_last : c.submatrix id
        (fun j : Fin (m + d + 1) ↦ (⟨j.val, by omega⟩ : Fin (m + (d + 1)))) = c :=
      Matrix.ext fun i j ↦ congrArg (c i) (Fin.ext rfl)
    rw [hS_last, hc_last] at hlast
    have _ : IsDomain (ParamLaurent (m + d + 1) n K ⧸ verticalIdeal S c) := hlast.1
    have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (m + d + 1)) K)
        (ParamLaurent (m + d + 1) n K ⧸ verticalIdeal S c)) := hlast.2
    have hstep := genericRootCount_verticalIdeal_castSucc_le S c hinj
    have hprev := genericRootCount_verticalIdeal_castAdd_le d (S ∘ Fin.castSucc)
      (c.submatrix id Fin.castSucc) fun t ↦ by
        have ht := h t.castSucc
        dsimp only [Fin.val_castSucc] at ht
        have hSt : (S ∘ Fin.castSucc) ∘ (fun j : Fin (m + t.val + 1) ↦
              (⟨j.val, by omega⟩ : Fin (m + d))) =
            S ∘ (fun j : Fin (m + t.val + 1) ↦
              (⟨j.val, by omega⟩ : Fin (m + (d + 1)))) :=
          funext fun j ↦ congrArg S (Fin.ext rfl)
        have hct : (c.submatrix id Fin.castSucc).submatrix id
              (fun j : Fin (m + t.val + 1) ↦ (⟨j.val, by omega⟩ : Fin (m + d))) =
            c.submatrix id (fun j : Fin (m + t.val + 1) ↦
              (⟨j.val, by omega⟩ : Fin (m + (d + 1)))) :=
          Matrix.ext fun i j ↦ congrArg (c i) (Fin.ext rfl)
        rw [← hSt, ← hct] at ht
        exact ht
    have hcompS : (S ∘ Fin.castSucc) ∘ Fin.castAdd d = S ∘ Fin.castAdd (d + 1) :=
      funext fun _ ↦ rfl
    have hcompC : (c.submatrix id Fin.castSucc).submatrix id (Fin.castAdd d) =
        c.submatrix id (Fin.castAdd (d + 1)) := Matrix.ext fun _ _ ↦ rfl
    rw [hcompS, hcompC] at hprev
    exact hprev.trans hstep

/-- Vertical column-restriction monotonicity via closed fibres: whenever every intermediate prefix
system from `m` to `m + d` has `K`-linearly independent rows and a proper closed specialisation of
Krull dimension at most `n - r`, restricting from `m + d` columns to the first `m` columns does not
increase the generic root count. -/
theorem genericRootCount_verticalIdeal_castAdd_le_of_closedFiber {r m d n : ℕ} {K : Type*}
    [Field K] (hrn : r ≤ n) (S : Fin (m + d) → Fin n → ℤ) (c : Matrix (Fin r) (Fin (m + d)) K)
    (hfib : ∀ t : Fin d,
      let f : Fin (m + t.val + 1) → Fin (m + d) := fun j ↦ ⟨j.val, by omega⟩
      LinearIndependent K (c.submatrix id f) ∧
        ∃ P : Fin (m + t.val + 1) → K,
          idealSpecializeAt (verticalIdeal (S ∘ f) (c.submatrix id f)) P ≠ ⊤ ∧
          ringKrullDim (MvLaurent n K ⧸
            idealSpecializeAt (verticalIdeal (S ∘ f) (c.submatrix id f)) P) ≤
              ((n - r : ℕ) : WithBot ℕ∞)) :
    genericRootCount (verticalIdeal (S ∘ Fin.castAdd d) (c.submatrix id (Fin.castAdd d))) ≤
      genericRootCount (verticalIdeal S c) := by
  refine genericRootCount_verticalIdeal_castAdd_le d S c fun t ↦ ?_
  obtain ⟨hli, P, hne, hdim⟩ := hfib t
  exact ⟨isDomain_quotient_verticalIdeal_of_linearIndependent hli,
    algebraMap_mvPolynomial_quotient_verticalIdeal_injective_of_specializeAt hrn hli P hne hdim⟩

/-- Single-column restriction monotonicity for minimal vertical ideals: if `G : Fin r → MvLaurent
n K` generates a complete intersection of codimension `r` over a field `K`,
`S : Fin (m + 1) → Fin n → ℤ` injectively enumerates `systemSupport G` with `S ∘ Fin.castSucc`
enumerating `systemSupport F`, and `F` agrees with `G` on the first `m` columns (i.e., `F` is
obtained by zeroing out the `(m + 1)`-st column of `G`), then
`genericRootCount (minimalVerticalIdeal F) ≤ genericRootCount (minimalVerticalIdeal G)`. -/
theorem genericRootCount_minimalVerticalIdeal_le_of_dropLast {r m n : ℕ} {K : Type*} [Field K]
    {F G : Fin r → MvLaurent n K} {S : Fin (m + 1) → Fin n → ℤ}
    (hS_inj : Function.Injective S)
    (hS_G : Set.range S = (systemSupport G : Set (Fin n → ℤ)))
    (hS_F : Set.range (S ∘ Fin.castSucc) = (systemSupport F : Set (Fin n → ℤ)))
    (hcoeff : ∀ (i : Fin r) (j : Fin m), (F i).coeff (S j.castSucc) = (G i).coeff (S j.castSucc))
    (hCI_G : IsCompleteIntersection r (Ideal.span (Set.range G))) :
    genericRootCount (minimalVerticalIdeal F) ≤ genericRootCount (minimalVerticalIdeal G) := by
  have hG_exp : ∀ i, G i = ∑ j, MvLaurent.monomial (S j) (macaulayMatrix S G i j) := by
    intro i
    have hexp := minimalSupport_expansion G i
    let eS : Fin (m + 1) ≃ systemSupport G :=
      Equiv.ofBijective (fun j ↦ ⟨S j, Finset.mem_coe.mp (hS_G ▸ ⟨j, rfl⟩)⟩)
        ⟨fun j₁ j₂ h ↦ hS_inj (congrArg Subtype.val h), fun ⟨α, hα⟩ ↦ by
          rcases (hS_G.symm ▸ hα : α ∈ Set.range S) with ⟨j, hj⟩
          exact ⟨j, Subtype.ext hj⟩⟩
    let eMin : Fin (systemSupport G).card ≃ systemSupport G :=
      Equiv.ofBijective (fun j ↦ ⟨minimalSupportEnum G j, minimalSupportEnum_mem G j⟩)
        ⟨fun j₁ j₂ h ↦ minimalSupportEnum_injective G (congrArg Subtype.val h), fun ⟨α, hα⟩ ↦ by
          rcases ((range_minimalSupportEnum G).symm ▸ hα : α ∈ Set.range (minimalSupportEnum G))
            with ⟨j, hj⟩
          exact ⟨j, Subtype.ext hj⟩⟩
    rw [hexp]
    refine Fintype.sum_equiv (eMin.trans eS.symm) _ _ fun j ↦ ?_
    have harg : S ((eMin.trans eS.symm) j) = minimalSupportEnum G j :=
      congrArg Subtype.val (eS.apply_symm_apply (eMin j))
    rw [macaulayMatrix_apply, harg]; rfl
  have _ : IsDomain (ParamLaurent (m + 1) n K ⧸ verticalIdeal S (macaulayMatrix S G)) :=
    isDomain_quotient_verticalIdeal hG_exp hCI_G
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (m + 1)) K)
      (ParamLaurent (m + 1) n K ⧸ verticalIdeal S (macaulayMatrix S G))) :=
    algebraMap_mvPolynomial_quotient_verticalIdeal_injective hG_exp hCI_G
  have hM_eq : (macaulayMatrix S G).submatrix id Fin.castSucc =
      macaulayMatrix (S ∘ Fin.castSucc) F := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, macaulayMatrix_apply, Function.comp_apply]
    exact (hcoeff i j).symm
  rw [genericRootCount_minimalVerticalIdeal_eq_verticalIdeal F (S ∘ Fin.castSucc)
      (hS_inj.comp (Fin.castSucc_injective m)) hS_F,
    genericRootCount_minimalVerticalIdeal_eq_verticalIdeal G S hS_inj hS_G, ← hM_eq]
  exact genericRootCount_verticalIdeal_castSucc_le S (macaulayMatrix S G) hinj

/-- Support-inclusion monotonicity for minimal vertical ideals when shared coefficients agree:
if `F, G : Fin r → MvLaurent n K` satisfy `systemSupport F ⊆ systemSupport G`,
`(F i).coeff α = (G i).coeff α` for every `α ∈ systemSupport F`, and `F` generates a complete
intersection of codimension `r`, then
`genericRootCount (minimalVerticalIdeal F) ≤ genericRootCount (minimalVerticalIdeal G)`. -/
theorem genericRootCount_minimalVerticalIdeal_le_of_support_subset
    {r n : ℕ} {K : Type*} [Field K] {F G : Fin r → MvLaurent n K}
    (hsub : systemSupport F ⊆ systemSupport G)
    (hcoeff : ∀ (i : Fin r) (α : Fin n → ℤ), α ∈ systemSupport F →
      (F i).coeff α = (G i).coeff α)
    (hCI_F : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    genericRootCount (minimalVerticalIdeal F) ≤ genericRootCount (minimalVerticalIdeal G) := by
  classical
  let m := (systemSupport F).card
  let diff := systemSupport G \ systemSupport F
  let d := diff.card
  let S : Fin (m + d) → Fin n → ℤ := fun j ↦
    if h : j.val < m then minimalSupportEnum F ⟨j.val, h⟩
    else (diff.equivFin.symm ⟨j.val - m, by omega⟩).1
  have hS_cast : S ∘ Fin.castAdd d = minimalSupportEnum F := by
    funext j
    simp only [Function.comp_apply, S, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]
  have hS_inj : Function.Injective S := by
    intro j₁ j₂ h
    by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
    · simp only [S, h1, h2, ↓reduceDIte] at h
      have hfin := minimalSupportEnum_injective F h
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfin)
    · simp only [S, h1, h2, ↓reduceDIte] at h
      have hm1 : minimalSupportEnum F ⟨j₁.val, h1⟩ ∈ systemSupport F :=
        minimalSupportEnum_mem F ⟨j₁.val, h1⟩
      have hm2 : (diff.equivFin.symm ⟨j₂.val - m, by omega⟩).1 ∈ diff :=
        (diff.equivFin.symm ⟨j₂.val - m, by omega⟩).2
      rw [← h] at hm2
      exact False.elim ((Finset.mem_sdiff.mp hm2).2 hm1)
    · simp only [S, h1, h2, ↓reduceDIte] at h
      have hm1 : (diff.equivFin.symm ⟨j₁.val - m, by omega⟩).1 ∈ diff :=
        (diff.equivFin.symm ⟨j₁.val - m, by omega⟩).2
      have hm2 : minimalSupportEnum F ⟨j₂.val, h2⟩ ∈ systemSupport F :=
        minimalSupportEnum_mem F ⟨j₂.val, h2⟩
      rw [h] at hm1
      exact False.elim ((Finset.mem_sdiff.mp hm1).2 hm2)
    · simp only [S, h1, h2, ↓reduceDIte] at h
      have hfin := diff.equivFin.symm.injective (Subtype.ext h)
      have hval : j₁.val - m = j₂.val - m := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hS_G : Set.range S = (systemSupport G : Set (Fin n → ℤ)) := by
    ext α
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < m
      · simp only [S, hj, ↓reduceDIte]
        exact Finset.mem_coe.mpr (hsub (minimalSupportEnum_mem F ⟨j.val, hj⟩))
      · simp only [S, hj, ↓reduceDIte]
        exact Finset.mem_coe.mpr
          (Finset.mem_sdiff.mp (diff.equivFin.symm ⟨j.val - m, by omega⟩).2).1
    · intro hα
      have hαG : α ∈ systemSupport G := Finset.mem_coe.mp hα
      by_cases hαF : α ∈ systemSupport F
      · have hmem : α ∈ Set.range (minimalSupportEnum F) :=
          (range_minimalSupportEnum F).symm ▸ Finset.mem_coe.mpr hαF
        rcases hmem with ⟨k, hk⟩
        refine ⟨Fin.castAdd d k, ?_⟩
        rw [← Function.comp_apply (f := S), hS_cast]
        exact hk
      · have hαD : α ∈ diff := Finset.mem_sdiff.mpr ⟨hαG, hαF⟩
        let k := diff.equivFin ⟨α, hαD⟩
        refine ⟨Fin.natAdd m k, ?_⟩
        have hnot : ¬ (Fin.natAdd m k).val < m := by simp
        simp only [S, hnot, ↓reduceDIte]
        have hsub_val : (⟨(Fin.natAdd m k).val - m, by omega⟩ : Fin d) = k :=
          Fin.ext (by simp)
        rw [hsub_val]
        simp [k]
  let c : Matrix (Fin r) (Fin (m + d)) K := macaulayMatrix S G
  have hc_cast : c.submatrix id (Fin.castAdd d) = macaulayMatrix (minimalSupportEnum F) F := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, c, macaulayMatrix_apply]
    have hSj : S (Fin.castAdd d j) = minimalSupportEnum F j := congrFun hS_cast j
    rw [hSj]
    exact (hcoeff i (minimalSupportEnum F j) (minimalSupportEnum_mem F j)).symm
  have hli_F : LinearIndependent K (macaulayMatrix (minimalSupportEnum F) F) :=
    matrix_rows_linearIndependent_of_isCompleteIntersection
      (fun i ↦ by simpa [macaulayMatrix_apply] using minimalSupport_expansion F i) hCI_F
  have hM_F : macaulayMatrix (minimalSupportEnum F) F =
      Matrix.of fun i j ↦ (F i).coeff (minimalSupportEnum F j) := by
    ext i j; simp [macaulayMatrix_apply]
  obtain ⟨hrn, hne, hdim, -⟩ := (isCompleteIntersection_iff r _).mp hCI_F
  rw [genericRootCount_minimalVerticalIdeal_eq_verticalIdeal G S hS_inj hS_G,
    minimalVerticalIdeal_eq_verticalIdeal F, ← hM_F, ← hc_cast, ← hS_cast]
  refine genericRootCount_verticalIdeal_castAdd_le_of_closedFiber hrn S c fun t ↦ ?_
  let f : Fin (m + t.val + 1) → Fin (m + d) := fun j ↦ ⟨j.val, by omega⟩
  refine ⟨?_, ?_⟩
  · let proj : (Fin (m + t.val + 1) → K) →ₗ[K] (Fin m → K) :=
      { toFun := fun v j ↦ v ⟨j.val, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp : proj ∘ (fun i ↦ (c.submatrix id f) i) =
        fun i ↦ macaulayMatrix (minimalSupportEnum F) F i := by
      funext i j
      change c i (f ⟨j.val, by omega⟩) = macaulayMatrix (minimalSupportEnum F) F i j
      have hf_eq : f ⟨j.val, by omega⟩ = Fin.castAdd d j := Fin.ext rfl
      rw [hf_eq]
      exact congrFun (congrFun hc_cast i) j
    exact LinearIndependent.of_comp proj (hcomp ▸ hli_F)
  · let P : Fin (m + t.val + 1) → K := fun j ↦ if j.val < m then 1 else 0
    have hspec : idealSpecializeAt (verticalIdeal (S ∘ f) (c.submatrix id f)) P =
        Ideal.span (Set.range F) := by
      rw [verticalIdeal_def, idealSpecializeAt_span_range]
      congr 1; ext q
      refine exists_congr fun i ↦ ?_
      have hsys : systemSpecializeAt (verticalSystem (S ∘ f) (c.submatrix id f)) P i = F i := by
        rw [specializeAt_verticalSystem]
        dsimp only
        have hsum : (∑ j : Fin (m + t.val + 1),
              AddMonoidAlgebra.single ((S ∘ f) j) ((c.submatrix id f) i j * P j)) =
            ∑ j : Fin m, AddMonoidAlgebra.single (minimalSupportEnum F j)
              ((F i).coeff (minimalSupportEnum F j)) := by
          let emb : Fin m ↪ Fin (m + t.val + 1) :=
            ⟨fun j ↦ ⟨j.val, by omega⟩,
              fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m + t.val + 1) → ℕ) h)⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun j _ hj ↦ by
            have hnot : ¬ j.val < m := fun hlt ↦
              hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [P, hnot])]
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlt : (emb j).val < m := j.isLt
          have hf_eq : f (emb j) = Fin.castAdd d j := Fin.ext rfl
          have hSj : S (Fin.castAdd d j) = minimalSupportEnum F j := congrFun hS_cast j
          have hcij : c i (Fin.castAdd d j) = (F i).coeff (minimalSupportEnum F j) := by
            simpa [macaulayMatrix_apply] using congrFun (congrFun hc_cast i) j
          simp only [Function.comp_apply, Matrix.submatrix_apply, id_eq, P, hlt, ↓reduceIte,
            mul_one, hf_eq, hSj, hcij]
        have hF := minimalSupport_expansion F i
        simp only [MvLaurent.monomial_def, Matrix.of_apply] at hF
        exact hsum.trans hF.symm
      rw [hsys]
    exact ⟨P, hspec ▸ hne, le_of_eq (hspec ▸ hdim)⟩

end Monotonicity

/-! ### Counterexample to unmodified support inclusion -/

section Counterexample

/-- Support exponents `x₁², x₁ x₂, x₂, x₁, 1` for the support-inclusion counterexample. -/
def counterexSupp : Fin 5 → Fin 2 → ℤ
  | 0 => ![2, 0]
  | 1 => ![1, 1]
  | 2 => ![0, 1]
  | 3 => ![1, 0]
  | 4 => ![0, 0]

@[simp] theorem counterexSupp_zero : counterexSupp 0 = ![2, 0] := by rfl
@[simp] theorem counterexSupp_one : counterexSupp 1 = ![1, 1] := by rfl
@[simp] theorem counterexSupp_two : counterexSupp 2 = ![0, 1] := by rfl
@[simp] theorem counterexSupp_three : counterexSupp 3 = ![1, 0] := by rfl
@[simp] theorem counterexSupp_four : counterexSupp 4 = ![0, 0] := by rfl

/-- `counterexSupp` is injective. -/
theorem injective_counterexSupp : Function.Injective counterexSupp := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [counterexSupp]

/-- First system `F = {x₁² + x₁ x₂ + x₂ - 3, x₁ + x₂ - 2}` of the support-inclusion
counterexample. -/
noncomputable def counterexSysF (K : Type*) [CommRing K] : Fin 2 → MvLaurent 2 K
  | 0 => MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![1, 1] 1 +
      MvLaurent.monomial ![0, 1] 1 + MvLaurent.monomial ![0, 0] (-3)
  | 1 => MvLaurent.monomial ![1, 0] 1 + MvLaurent.monomial ![0, 1] 1 +
      MvLaurent.monomial ![0, 0] (-2)

@[simp]
theorem counterexSysF_zero (K : Type*) [CommRing K] :
    counterexSysF K 0 = MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![1, 1] 1 +
      MvLaurent.monomial ![0, 1] 1 + MvLaurent.monomial ![0, 0] (-3) := by rfl

@[simp]
theorem counterexSysF_one (K : Type*) [CommRing K] :
    counterexSysF K 1 = MvLaurent.monomial ![1, 0] 1 + MvLaurent.monomial ![0, 1] 1 +
      MvLaurent.monomial ![0, 0] (-2) := by rfl

/-- Second system `G = {x₁² + x₁ x₂ + x₂ - 3, x₁² + x₁ x₂ + x₁ + x₂ - 4}` of the
support-inclusion counterexample. Both `F` and `G` generate `⟨x₁ - 1, x₂ - 1⟩` and satisfy
`Supp(F i) ⊆ Supp(G i)` for all `i`, yet `ℓ_{I_F, K(a)} = 2 > 1 = ℓ_{I_G, K(a)}`. -/
noncomputable def counterexSysG (K : Type*) [CommRing K] : Fin 2 → MvLaurent 2 K
  | 0 => MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![1, 1] 1 +
      MvLaurent.monomial ![0, 1] 1 + MvLaurent.monomial ![0, 0] (-3)
  | 1 => MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![1, 1] 1 +
      MvLaurent.monomial ![1, 0] 1 + MvLaurent.monomial ![0, 1] 1 +
      MvLaurent.monomial ![0, 0] (-4)

@[simp]
theorem counterexSysG_zero (K : Type*) [CommRing K] :
    counterexSysG K 0 = MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![1, 1] 1 +
      MvLaurent.monomial ![0, 1] 1 + MvLaurent.monomial ![0, 0] (-3) := by rfl

@[simp]
theorem counterexSysG_one (K : Type*) [CommRing K] :
    counterexSysG K 1 = MvLaurent.monomial ![2, 0] 1 + MvLaurent.monomial ![1, 1] 1 +
      MvLaurent.monomial ![1, 0] 1 + MvLaurent.monomial ![0, 1] 1 +
      MvLaurent.monomial ![0, 0] (-4) := by rfl

/-- Over any field `K` with `2 ≠ 0`, `counterexSysF K` and `counterexSysG K` satisfy entrywise
support inclusion `Supp(F i) ⊆ Supp(G i)` for every `i : Fin 2`. -/
theorem counterex_support_subset {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (i : Fin 2) :
    (counterexSysF K i).coeff.support ⊆ (counterexSysG K i).coeff.support := by
  fin_cases i
  · exact Finset.Subset.rfl
  · intro α hα
    rw [Finsupp.mem_support_iff] at hα ⊢
    change (counterexSysF K 1).coeff α ≠ 0 at hα
    change (counterexSysG K 1).coeff α ≠ 0
    simp only [counterexSysF_one, counterexSysG_one, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvLaurent.coeff_monomial] at hα ⊢
    by_cases h10 : (![1, 0] : Fin 2 → ℤ) = α
    · subst h10; simp
    by_cases h01 : (![0, 1] : Fin 2 → ℤ) = α
    · subst h01; simp
    by_cases h00 : (![0, 0] : Fin 2 → ℤ) = α
    · subst h00
      have h4 : (-4 : K) ≠ 0 := by
        have : (-4 : K) = -(2 * 2) := by ring
        rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
      simpa using h4
    simp [h10, h01, h00] at hα

/-- Over any commutative ring `K`, `⟨counterexSysF K⟩ = ⟨x₁ - 1, x₂ - 1⟩`. -/
theorem span_range_counterexSysF_eq (K : Type*) [CommRing K] :
    Ideal.span (Set.range (counterexSysF K)) =
      Ideal.span {MvLaurent.X 0 - 1, MvLaurent.X 1 - 1} := by
  have hf0 : counterexSysF K 0 =
      (MvLaurent.X 0 + MvLaurent.X 1 + 1) * (MvLaurent.X 0 - 1) +
        2 * (MvLaurent.X 1 - 1) := by
    simp only [counterexSysF_zero, monomial_fin2_20, monomial_fin2_11, monomial_fin2_01,
      monomial_fin2_00, map_one, one_mul, map_neg, map_ofNat]; ring
  have hf1 : counterexSysF K 1 = (MvLaurent.X 0 - 1) + (MvLaurent.X 1 - 1) := by
    simp only [counterexSysF_one, monomial_fin2_10, monomial_fin2_01, monomial_fin2_00,
      map_one, one_mul, map_neg, map_ofNat]; ring
  have hx0 : MvLaurent.X 0 - 1 =
      counterexSysF K 0 - (MvLaurent.X 0 + 1) * counterexSysF K 1 := by
    rw [hf0, hf1]; ring
  have hx1 : MvLaurent.X 1 - 1 = counterexSysF K 1 - (MvLaurent.X 0 - 1) := by
    rw [hf1]; ring
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · change counterexSysF K 0 ∈ _; rw [hf0]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · change counterexSysF K 1 ∈ _; rw [hf1]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]; rintro f (rfl | rfl)
    · rw [hx0]
      exact Ideal.sub_mem _ (Ideal.subset_span ⟨0, rfl⟩)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    · rw [hx1, hx0]
      exact Ideal.sub_mem _ (Ideal.subset_span ⟨1, rfl⟩)
        (Ideal.sub_mem _ (Ideal.subset_span ⟨0, rfl⟩)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))

/-- Over any field `K` with `2 ≠ 0`, `⟨counterexSysG K⟩ = ⟨x₁ - 1, x₂ - 1⟩`. -/
theorem span_range_counterexSysG_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Ideal.span (Set.range (counterexSysG K)) =
      Ideal.span {MvLaurent.X 0 - 1, MvLaurent.X 1 - 1} := by
  have hg0 : counterexSysG K 0 =
      (MvLaurent.X 0 + MvLaurent.X 1 + 1) * (MvLaurent.X 0 - 1) +
        2 * (MvLaurent.X 1 - 1) := by
    simp only [counterexSysG_zero, monomial_fin2_20, monomial_fin2_11, monomial_fin2_01,
      monomial_fin2_00, map_one, one_mul, map_neg, map_ofNat]; ring
  have hg1 : counterexSysG K 1 =
      (MvLaurent.X 0 + MvLaurent.X 1 + 2) * (MvLaurent.X 0 - 1) +
        2 * (MvLaurent.X 1 - 1) := by
    simp only [counterexSysG_one, monomial_fin2_20, monomial_fin2_11, monomial_fin2_10,
      monomial_fin2_01, monomial_fin2_00, map_one, one_mul, map_neg, map_ofNat]; ring
  have hx0 : MvLaurent.X 0 - 1 = counterexSysG K 1 - counterexSysG K 0 := by
    rw [hg0, hg1]; ring
  have h2x1 : (2 : MvLaurent 2 K) * (MvLaurent.X 1 - 1) =
      counterexSysG K 0 - (MvLaurent.X 0 + MvLaurent.X 1 + 1) * (MvLaurent.X 0 - 1) := by
    rw [hg0]; ring
  have hx1 : MvLaurent.X 1 - 1 =
      algebraMap K (MvLaurent 2 K) (2 : K)⁻¹ *
        (counterexSysG K 0 - (MvLaurent.X 0 + MvLaurent.X 1 + 1) *
          (counterexSysG K 1 - counterexSysG K 0)) := by
    have h2inv : algebraMap K (MvLaurent 2 K) (2 : K)⁻¹ * (2 : MvLaurent 2 K) = 1 := by
      rw [← map_ofNat (algebraMap K (MvLaurent 2 K)) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
    rw [← hx0, ← h2x1, ← mul_assoc, h2inv, one_mul]
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · change counterexSysG K 0 ∈ _; rw [hg0]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · change counterexSysG K 1 ∈ _; rw [hg1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]; rintro f (rfl | rfl)
    · rw [hx0]
      exact Ideal.sub_mem _ (Ideal.subset_span ⟨1, rfl⟩) (Ideal.subset_span ⟨0, rfl⟩)
    · rw [hx1]
      exact Ideal.mul_mem_left _ _
        (Ideal.sub_mem _ (Ideal.subset_span ⟨0, rfl⟩)
          (Ideal.mul_mem_left _ _
            (Ideal.sub_mem _ (Ideal.subset_span ⟨1, rfl⟩) (Ideal.subset_span ⟨0, rfl⟩))))

/-- Over any field `K` with `2 ≠ 0`, `counterexSysF K` and `counterexSysG K` generate the same
codimension-`2` complete intersection ideal `⟨x₁ - 1, x₂ - 1⟩`. -/
theorem isCompleteIntersection_counterex {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Ideal.span (Set.range (counterexSysF K)) = Ideal.span (Set.range (counterexSysG K)) ∧
      IsCompleteIntersection 2 (Ideal.span (Set.range (counterexSysF K))) := by
  have hFG : Ideal.span (Set.range (counterexSysF K)) = Ideal.span (Set.range (counterexSysG K)) :=
    (span_range_counterexSysF_eq K).trans (span_range_counterexSysG_eq h2).symm
  obtain ⟨hfin, hfr⟩ := finrank_mvLaurent2_eq_one_of_linear
    (Ideal.span (Set.range (counterexSysF K))) 1 1 one_ne_zero one_ne_zero
    (by rw [span_range_counterexSysF_eq K, map_one])
  have ⟨hne, hdim⟩ := ringKrullDim_eq_zero_of_finiteDimensional_of_finrank_pos
    (I := Ideal.span (Set.range (counterexSysF K))) (by omega)
  exact ⟨hFG, (isCompleteIntersection_iff 2 _).mpr
    ⟨le_rfl, hne, by simpa using hdim, ⟨counterexSysF K, rfl⟩⟩⟩

private lemma range_counterexSupp_eq_F {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Set.range counterexSupp = (systemSupport (counterexSysF K) : Set (Fin 2 → ℤ)) := by
  ext α; simp only [Set.mem_range, Finset.mem_coe, mem_systemSupport, Finsupp.mem_support_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · subst hj; fin_cases j
    · exact ⟨0, by simp [counterexSysF_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [counterexSysF_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [counterexSysF_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by simp [counterexSysF_one, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by
        simp only [counterexSysF_one, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvLaurent.coeff_monomial]
        have h10 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
        have h01 : (![0, 1] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
        simpa [h10, h01] using neg_ne_zero.mpr h2⟩
  · fin_cases i
    · change ((counterexSysF K 0).coeff) α ≠ 0 at hi
      simp only [counterexSysF_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h0 : (![2, 0] : Fin 2 → ℤ) = α; · exact ⟨0, by simp [h0]⟩
      by_cases h1 : (![1, 1] : Fin 2 → ℤ) = α; · exact ⟨1, by simp [h1]⟩
      by_cases h2' : (![0, 1] : Fin 2 → ℤ) = α; · exact ⟨2, by simp [h2']⟩
      by_cases h4 : (![0, 0] : Fin 2 → ℤ) = α; · exact ⟨4, by simp [h4]⟩
      simp [h0, h1, h2', h4] at hi
    · change ((counterexSysF K 1).coeff) α ≠ 0 at hi
      simp only [counterexSysF_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h3 : (![1, 0] : Fin 2 → ℤ) = α; · exact ⟨3, by simp [h3]⟩
      by_cases h2' : (![0, 1] : Fin 2 → ℤ) = α; · exact ⟨2, by simp [h2']⟩
      by_cases h4 : (![0, 0] : Fin 2 → ℤ) = α; · exact ⟨4, by simp [h4]⟩
      simp [h3, h2', h4] at hi

private lemma range_counterexSupp_eq_G {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Set.range counterexSupp = (systemSupport (counterexSysG K) : Set (Fin 2 → ℤ)) := by
  ext α; simp only [Set.mem_range, Finset.mem_coe, mem_systemSupport, Finsupp.mem_support_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · subst hj; fin_cases j
    · exact ⟨0, by simp [counterexSysG_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [counterexSysG_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [counterexSysG_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by simp [counterexSysG_one, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by
        simp only [counterexSysG_one, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvLaurent.coeff_monomial]
        have h20 : (![2, 0] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
        have h11 : (![1, 1] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
        have h10 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
        have h01 : (![0, 1] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
        have h4 : (-4 : K) ≠ 0 := by
          have : (-4 : K) = -(2 * 2) := by ring
          rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
        simpa [h20, h11, h10, h01] using h4⟩
  · fin_cases i
    · change ((counterexSysG K 0).coeff) α ≠ 0 at hi
      simp only [counterexSysG_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h0 : (![2, 0] : Fin 2 → ℤ) = α; · exact ⟨0, by simp [h0]⟩
      by_cases h1 : (![1, 1] : Fin 2 → ℤ) = α; · exact ⟨1, by simp [h1]⟩
      by_cases h2' : (![0, 1] : Fin 2 → ℤ) = α; · exact ⟨2, by simp [h2']⟩
      by_cases h4 : (![0, 0] : Fin 2 → ℤ) = α; · exact ⟨4, by simp [h4]⟩
      simp [h0, h1, h2', h4] at hi
    · change ((counterexSysG K 1).coeff) α ≠ 0 at hi
      simp only [counterexSysG_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h0 : (![2, 0] : Fin 2 → ℤ) = α; · exact ⟨0, by simp [h0]⟩
      by_cases h1 : (![1, 1] : Fin 2 → ℤ) = α; · exact ⟨1, by simp [h1]⟩
      by_cases h3 : (![1, 0] : Fin 2 → ℤ) = α; · exact ⟨3, by simp [h3]⟩
      by_cases h2' : (![0, 1] : Fin 2 → ℤ) = α; · exact ⟨2, by simp [h2']⟩
      by_cases h4 : (![0, 0] : Fin 2 → ℤ) = α; · exact ⟨4, by simp [h4]⟩
      simp [h0, h1, h3, h2', h4] at hi

/-- Over any field `K` with `2 ≠ 0`, the minimal vertical family of `counterexSysF K` has generic
root count `2`. -/
theorem genericRootCount_minimalVerticalIdeal_counterexSysF {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    genericRootCount (minimalVerticalIdeal (counterexSysF K)) = 2 := by
  rw [genericRootCount_minimalVerticalIdeal_eq_verticalIdeal (counterexSysF K) counterexSupp
    injective_counterexSupp (range_counterexSupp_eq_F h2)]
  let cF := macaulayMatrix counterexSupp (counterexSysF K)
  let Ka := FractionRing (MvPolynomial (Fin 5) K)
  let a : Fin 5 → Ka := fun j ↦ algebraMap (MvPolynomial (Fin 5) K) Ka (MvPolynomial.X j)
  let J : Ideal (MvLaurent 2 Ka) := idealGenericSpecialize (verticalIdeal counterexSupp cF)
  let f₀ : MvLaurent 2 Ka := algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
    algebraMap Ka _ (a 1) * MvLaurent.X 0 * MvLaurent.X 1 +
    algebraMap Ka _ (a 2) * MvLaurent.X 1 + algebraMap Ka _ (-3 * a 4)
  let f₁ : MvLaurent 2 Ka := algebraMap Ka _ (a 3) * MvLaurent.X 0 +
    algebraMap Ka _ (a 2) * MvLaurent.X 1 + algebraMap Ka _ (-2 * a 4)
  have hgen0 : genericSpecialize (verticalSystem counterexSupp cF 0) = f₀ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_five]
    have hc0 : cF 0 0 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc1 : cF 0 1 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc2 : cF 0 2 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc3 : cF 0 3 = 0 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc4 : cF 0 4 = -3 := by simp [cF, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, hc4, counterexSupp_zero, counterexSupp_one, counterexSupp_two,
      counterexSupp_three, counterexSupp_four, map_one, one_mul, map_zero, zero_mul,
      MvLaurent.monomial_zero, add_zero, monomial_fin2_20, monomial_fin2_11, monomial_fin2_01,
      monomial_fin2_00]
    dsimp only [f₀, a]; simp only [map_mul, map_neg, map_ofNat]; ring
  have hgen1 : genericSpecialize (verticalSystem counterexSupp cF 1) = f₁ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_five]
    have hc0 : cF 1 0 = 0 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc1 : cF 1 1 = 0 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc2 : cF 1 2 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc3 : cF 1 3 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc4 : cF 1 4 = -2 := by simp [cF, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, hc4, counterexSupp_zero, counterexSupp_one, counterexSupp_two,
      counterexSupp_three, counterexSupp_four, map_one, one_mul, map_zero, zero_mul,
      MvLaurent.monomial_zero, zero_add, monomial_fin2_10, monomial_fin2_01, monomial_fin2_00]
    dsimp only [f₁, a]; simp only [map_mul, map_neg, map_ofNat]; ring
  have hJ_span : J = Ideal.span {f₀, f₁} := by
    change idealGenericSpecialize (verticalIdeal counterexSupp cF) = _
    rw [verticalIdeal_def, idealGenericSpecialize_span, ← Set.range_comp, range_fin_two]
    dsimp only [Function.comp_apply]; rw [hgen0, hgen1]
  have ha2 : a 2 ≠ 0 :=
    algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero (MvPolynomial.X 2) (fun _ ↦ 1) (by simp)
  let D : Ka := a 0 * a 2 - a 1 * a 3
  have hD_ne : D ≠ 0 := by
    have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3)
      (![1, 0, 1, 0, 0] : Fin 5 → K) (by simp)
    simpa [D, a, map_sub, map_mul] using h1
  let c₀ : Ka := 2 * a 4 / a 2
  let c₁ : Ka := -a 3 / a 2
  let α : Ka := (2 * a 1 * a 4 - a 2 * a 3) / D
  let β : Ka := -a 2 * a 4 / D
  have hβ_ne : β ≠ 0 := by
    have ha4 : a 4 ≠ 0 :=
      algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero (MvPolynomial.X 4) (fun _ ↦ 1) (by simp)
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha2) ha4) hD_ne
  have hN_ne : c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β ≠ 0 := by
    have hN_mul : (c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β) * (a 2 ^ 2 * D) =
        a 4 * (4 * a 0 * a 2 * a 4 - 3 * a 2 * a 3 ^ 2) := by
      have hsub : (c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β) * (a 2 ^ 2 * D) =
          (c₀ * a 2) ^ 2 * D - (c₀ * a 2) * (c₁ * a 2) * (α * D) +
            (c₁ * a 2) ^ 2 * (β * D) := by ring
      rw [hsub, div_mul_cancel₀ _ ha2, div_mul_cancel₀ _ ha2, div_mul_cancel₀ _ hD_ne,
        div_mul_cancel₀ _ hD_ne]
      dsimp only [D]; ring
    intro h0; rw [h0, zero_mul] at hN_mul
    have hnum_ne : a 4 * (4 * a 0 * a 2 * a 4 - 3 * a 2 * a 3 ^ 2) ≠ 0 := by
      have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
        (MvPolynomial.X 4 * (4 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 -
          3 * MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2))
        (![1, 0, 1, 0, 1] : Fin 5 → K) (by
          simp only [map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val]
          have h4 : (4 : K) ≠ 0 := by
            have : (4 : K) = 2 * 2 := by ring
            rw [this]; exact mul_ne_zero h2 h2
          simpa using h4)
      simpa [a, map_mul, map_sub, map_pow, map_ofNat] using h1
    exact hnum_ne hN_mul.symm
  let h₁ : MvLaurent 2 Ka :=
    MvLaurent.X 0 ^ 2 + algebraMap Ka _ α * MvLaurent.X 0 + algebraMap Ka _ β
  let h₂ : MvLaurent 2 Ka :=
    MvLaurent.X 1 - algebraMap Ka _ c₁ * MvLaurent.X 0 - algebraMap Ka _ c₀
  have hh₂_eq : h₂ = algebraMap Ka _ (a 2)⁻¹ * f₁ := by
    have hc1 : (a 2)⁻¹ * a 3 = -c₁ := by dsimp only [c₁]; field_simp [ha2]
    have hc0 : (a 2)⁻¹ * (-2 * a 4) = -c₀ := by dsimp only [c₀]; field_simp [ha2]
    dsimp only [h₂, f₁]
    calc MvLaurent.X 1 - algebraMap Ka _ c₁ * MvLaurent.X 0 - algebraMap Ka _ c₀
        = algebraMap Ka _ ((a 2)⁻¹ * a 2) * MvLaurent.X 1 +
          algebraMap Ka _ ((a 2)⁻¹ * a 3) * MvLaurent.X 0 +
          algebraMap Ka _ ((a 2)⁻¹ * (-2 * a 4)) := by
          rw [inv_mul_cancel₀ ha2, hc1, hc0, map_one, one_mul, map_neg, map_neg]; ring
      _ = _ := by simp only [map_mul]; ring
  have hf₁_eq : f₁ = algebraMap Ka _ (a 2) * h₂ := by
    rw [hh₂_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha2, map_one, one_mul]
  have hDh₁ : algebraMap Ka _ D * h₁ =
      algebraMap Ka _ (a 2) * f₀ -
        (algebraMap Ka _ (a 1) * MvLaurent.X 0 + algebraMap Ka _ (a 2)) * f₁ := by
    dsimp only [h₁, f₀, f₁]
    have hDα : D * α = 2 * a 1 * a 4 - a 2 * a 3 := mul_div_cancel₀ _ hD_ne
    have hDβ : D * β = -a 2 * a 4 := mul_div_cancel₀ _ hD_ne
    calc algebraMap Ka _ D *
          (MvLaurent.X 0 ^ 2 + algebraMap Ka _ α * MvLaurent.X 0 + algebraMap Ka _ β)
        = algebraMap Ka _ (a 0 * a 2 - a 1 * a 3) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (D * α) * MvLaurent.X 0 + algebraMap Ka _ (D * β) := by
          simp only [map_mul]; ring
      _ = _ := by
          rw [hDα, hDβ]
          simp only [map_sub, map_mul, map_neg, map_ofNat]; ring
  have hh₁_eq : h₁ = algebraMap Ka _ D⁻¹ *
      (algebraMap Ka _ (a 2) * f₀ -
        (algebraMap Ka _ (a 1) * MvLaurent.X 0 + algebraMap Ka _ (a 2)) * f₁) := by
    rw [← hDh₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul]
  have hf₀_eq : f₀ = algebraMap Ka _ (a 2)⁻¹ *
      (algebraMap Ka _ D * h₁ +
        (algebraMap Ka _ (a 1) * MvLaurent.X 0 + algebraMap Ka _ (a 2)) * f₁) := by
    rw [hDh₁, sub_add_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha2, map_one, one_mul]
  have hJ_eq : J = Ideal.span {h₁, h₂} := by
    rw [hJ_span]; apply le_antisymm <;> rw [Ideal.span_le]
    · have hm1 : h₁ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      have hm2 : h₂ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      have hmf₁ : f₁ ∈ Ideal.span {h₁, h₂} := by
        rw [hf₁_eq]; exact Ideal.mul_mem_left _ _ hm2
      rintro g (rfl | rfl)
      · rw [hf₀_eq]
        exact Ideal.mul_mem_left _ _
          (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm1) (Ideal.mul_mem_left _ _ hmf₁))
      · exact hmf₁
    · have hf0m : f₀ ∈ Ideal.span {f₀, f₁} := Ideal.subset_span (by simp)
      have hf1m : f₁ ∈ Ideal.span {f₀, f₁} := Ideal.subset_span (by simp)
      rintro g (rfl | rfl)
      · rw [hh₁_eq]
        exact Ideal.mul_mem_left _ _
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hf0m) (Ideal.mul_mem_left _ _ hf1m))
      · rw [hh₂_eq]; exact Ideal.mul_mem_left _ _ hf1m
  obtain ⟨hfin, hfr⟩ := finrank_mvLaurent2_eq_two_of_quad_linear J α β c₀ c₁ hβ_ne hN_ne hJ_eq
  rw [genericRootCount_eq_finrank_of_finiteDimensional, hfr]; rfl

/-- Over any field `K` with `2 ≠ 0`, the minimal vertical family of `counterexSysG K` has generic
root count `1`. -/
theorem genericRootCount_minimalVerticalIdeal_counterexSysG {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    genericRootCount (minimalVerticalIdeal (counterexSysG K)) = 1 := by
  rw [genericRootCount_minimalVerticalIdeal_eq_verticalIdeal (counterexSysG K) counterexSupp
    injective_counterexSupp (range_counterexSupp_eq_G h2)]
  let cG := macaulayMatrix counterexSupp (counterexSysG K)
  let Ka := FractionRing (MvPolynomial (Fin 5) K)
  let a : Fin 5 → Ka := fun j ↦ algebraMap (MvPolynomial (Fin 5) K) Ka (MvPolynomial.X j)
  let J : Ideal (MvLaurent 2 Ka) := idealGenericSpecialize (verticalIdeal counterexSupp cG)
  let g₀ : MvLaurent 2 Ka := algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
    algebraMap Ka _ (a 1) * MvLaurent.X 0 * MvLaurent.X 1 +
    algebraMap Ka _ (a 2) * MvLaurent.X 1 + algebraMap Ka _ (-3 * a 4)
  let g₁ : MvLaurent 2 Ka := algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
    algebraMap Ka _ (a 1) * MvLaurent.X 0 * MvLaurent.X 1 +
    algebraMap Ka _ (a 3) * MvLaurent.X 0 +
    algebraMap Ka _ (a 2) * MvLaurent.X 1 + algebraMap Ka _ (-4 * a 4)
  have hgen0 : genericSpecialize (verticalSystem counterexSupp cG 0) = g₀ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_five]
    have hc0 : cG 0 0 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc1 : cG 0 1 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc2 : cG 0 2 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc3 : cG 0 3 = 0 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc4 : cG 0 4 = -3 := by simp [cG, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, hc4, counterexSupp_zero, counterexSupp_one, counterexSupp_two,
      counterexSupp_three, counterexSupp_four, map_one, one_mul, map_zero, zero_mul,
      MvLaurent.monomial_zero, add_zero, monomial_fin2_20, monomial_fin2_11, monomial_fin2_01,
      monomial_fin2_00]
    dsimp only [g₀, a]; simp only [map_mul, map_neg, map_ofNat]; ring
  have hgen1 : genericSpecialize (verticalSystem counterexSupp cG 1) = g₁ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_five]
    have hc0 : cG 1 0 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc1 : cG 1 1 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc2 : cG 1 2 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc3 : cG 1 3 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc4 : cG 1 4 = -4 := by simp [cG, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, hc4, counterexSupp_zero, counterexSupp_one, counterexSupp_two,
      counterexSupp_three, counterexSupp_four, map_one, one_mul, monomial_fin2_20,
      monomial_fin2_11, monomial_fin2_10, monomial_fin2_01, monomial_fin2_00]
    dsimp only [g₁, a]; simp only [map_mul, map_neg, map_ofNat]; ring
  have hJ_span : J = Ideal.span {g₀, g₁} := by
    change idealGenericSpecialize (verticalIdeal counterexSupp cG) = _
    rw [verticalIdeal_def, idealGenericSpecialize_span, ← Set.range_comp, range_fin_two]
    dsimp only [Function.comp_apply]; rw [hgen0, hgen1]
  have ha3 : a 3 ≠ 0 :=
    algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero (MvPolynomial.X 3) (fun _ ↦ 1) (by simp)
  have ha4 : a 4 ≠ 0 :=
    algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero (MvPolynomial.X 4) (fun _ ↦ 1) (by simp)
  let c₁ : Ka := a 4 / a 3
  let denom : Ka := a 1 * c₁ + a 2
  have hdenom_ne : denom ≠ 0 := by
    have hmul : denom * a 3 = a 1 * a 4 + a 2 * a 3 := by dsimp only [denom, c₁]; field_simp [ha3]
    intro h0; rw [h0, zero_mul] at hmul
    have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
      (MvPolynomial.X 1 * MvPolynomial.X 4 + MvPolynomial.X 2 * MvPolynomial.X 3)
      (![0, 1, 0, 0, 1] : Fin 5 → K) (by simp)
    exact (by simpa [a, map_add, map_mul] using h1 : a 1 * a 4 + a 2 * a 3 ≠ 0) hmul.symm
  let c₂ : Ka := (3 * a 4 - a 0 * c₁ ^ 2) / denom
  have hc₁_ne : c₁ ≠ 0 := div_ne_zero ha4 ha3
  have hc₂_ne : c₂ ≠ 0 := by
    have hnum_mul : (3 * a 4 - a 0 * c₁ ^ 2) * a 3 ^ 2 =
        a 4 * (3 * a 3 ^ 2 - a 0 * a 4) := by dsimp only [c₁]; field_simp [ha3]
    have hnum_ne : 3 * a 4 - a 0 * c₁ ^ 2 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hnum_mul
      have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
        (MvPolynomial.X 4 * (3 * MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 4))
        (![1, 0, 0, 0, 1] : Fin 5 → K) (by simp)
      exact (by simpa [a, map_mul, map_sub, map_pow, map_ofNat] using h1 :
        a 4 * (3 * a 3 ^ 2 - a 0 * a 4) ≠ 0) hnum_mul.symm
    exact div_ne_zero hnum_ne hdenom_ne
  let h₁ : MvLaurent 2 Ka := MvLaurent.X 0 - algebraMap Ka _ c₁
  let h₂ : MvLaurent 2 Ka := MvLaurent.X 1 - algebraMap Ka _ c₂
  have hh₁_eq : h₁ = algebraMap Ka _ (a 3)⁻¹ * (g₁ - g₀) := by
    have h34 : (a 3)⁻¹ * a 4 = c₁ := by dsimp only [c₁]; ring
    dsimp only [h₁, g₀, g₁]
    calc MvLaurent.X 0 - algebraMap Ka _ c₁
        = algebraMap Ka _ ((a 3)⁻¹ * a 3) * MvLaurent.X 0 - algebraMap Ka _ ((a 3)⁻¹ * a 4) := by
          rw [inv_mul_cancel₀ ha3, h34, map_one, one_mul]
      _ = _ := by simp only [map_mul, map_neg, map_ofNat]; ring
  have hg₀_eq : g₀ = (algebraMap Ka _ (a 0) * (MvLaurent.X 0 + algebraMap Ka _ c₁) +
        algebraMap Ka _ (a 1) * MvLaurent.X 1) * h₁ +
      algebraMap Ka _ denom * h₂ := by
    have hconst : a 0 * c₁ ^ 2 + denom * c₂ = 3 * a 4 := by
      dsimp only [c₂]; rw [mul_div_cancel₀ _ hdenom_ne]; ring
    dsimp only [g₀, h₁, h₂]
    calc algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (a 1) * MvLaurent.X 0 * MvLaurent.X 1 +
          algebraMap Ka _ (a 2) * MvLaurent.X 1 + algebraMap Ka _ (-3 * a 4)
        = algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (a 1) * MvLaurent.X 0 * MvLaurent.X 1 +
          algebraMap Ka _ (a 2) * MvLaurent.X 1 -
          algebraMap Ka _ (a 0 * c₁ ^ 2 + denom * c₂) := by
          rw [hconst, show (-3 : Ka) * a 4 = -(3 * a 4) by ring, map_neg, sub_eq_add_neg]
      _ = _ := by
          dsimp only [denom]; simp only [map_add, map_mul, map_pow]; ring
  have hh₂_eq : h₂ = algebraMap Ka _ denom⁻¹ *
      (g₀ - (algebraMap Ka _ (a 0) * (MvLaurent.X 0 + algebraMap Ka _ c₁) +
        algebraMap Ka _ (a 1) * MvLaurent.X 1) * h₁) := by
    rw [hg₀_eq, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdenom_ne,
      map_one, one_mul]
  have hg₁_eq : g₁ = g₀ + algebraMap Ka _ (a 3) * h₁ := by
    have h3c : a 3 * c₁ = a 4 := mul_div_cancel₀ _ ha3
    dsimp only [g₀, g₁, h₁]
    calc algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (a 1) * MvLaurent.X 0 * MvLaurent.X 1 +
          algebraMap Ka _ (a 3) * MvLaurent.X 0 +
          algebraMap Ka _ (a 2) * MvLaurent.X 1 + algebraMap Ka _ (-4 * a 4)
        = algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (a 1) * MvLaurent.X 0 * MvLaurent.X 1 +
          algebraMap Ka _ (a 2) * MvLaurent.X 1 + algebraMap Ka _ (-3 * a 4) +
          algebraMap Ka _ (a 3) * MvLaurent.X 0 - algebraMap Ka _ (a 3 * c₁) := by
          rw [h3c]; simp only [map_mul, map_neg, map_ofNat]; ring
      _ = _ := by simp only [map_mul]; ring
  have hJ_eq : J = Ideal.span {h₁, h₂} := by
    rw [hJ_span]; apply le_antisymm <;> rw [Ideal.span_le]
    · have hm1 : h₁ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      have hm2 : h₂ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      have hmg₀ : g₀ ∈ Ideal.span {h₁, h₂} := by
        rw [hg₀_eq]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm1) (Ideal.mul_mem_left _ _ hm2)
      rintro g (rfl | rfl)
      · exact hmg₀
      · rw [hg₁_eq]; exact Ideal.add_mem _ hmg₀ (Ideal.mul_mem_left _ _ hm1)
    · have hg0m : g₀ ∈ Ideal.span {g₀, g₁} := Ideal.subset_span (by simp)
      have hg1m : g₁ ∈ Ideal.span {g₀, g₁} := Ideal.subset_span (by simp)
      have hh1m : h₁ ∈ Ideal.span {g₀, g₁} := by
        rw [hh₁_eq]; exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hg1m hg0m)
      rintro g (rfl | rfl)
      · exact hh1m
      · rw [hh₂_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hg0m (Ideal.mul_mem_left _ _ hh1m))
  obtain ⟨hfin, hfr⟩ := finrank_mvLaurent2_eq_one_of_linear J c₁ c₂ hc₁_ne hc₂_ne hJ_eq
  rw [genericRootCount_eq_finrank_of_finiteDimensional, hfr]; rfl

/-- Counterexample to entrywise support-inclusion monotonicity for minimal vertical ideals:
over any field `K` with `2 ≠ 0`, `counterexSysF K` and `counterexSysG K` both generate the same
codimension-`2` complete intersection ideal `I = ⟨x₁ - 1, x₂ - 1⟩` in `K[x₁±, x₂±]` and satisfy
`Supp(F i) ⊆ Supp(G i)` for every `i : Fin 2`, yet
`genericRootCount (minimalVerticalIdeal (counterexSysF K)) = 2 > 1 =
 genericRootCount (minimalVerticalIdeal (counterexSysG K))`. -/
theorem lemma_degree_counterexample {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Ideal.span (Set.range (counterexSysF K)) = Ideal.span (Set.range (counterexSysG K)) ∧
    IsCompleteIntersection 2 (Ideal.span (Set.range (counterexSysF K))) ∧
    (∀ i : Fin 2, (counterexSysF K i).coeff.support ⊆ (counterexSysG K i).coeff.support) ∧
    genericRootCount (minimalVerticalIdeal (counterexSysF K)) = 2 ∧
    genericRootCount (minimalVerticalIdeal (counterexSysG K)) = 1 ∧
    ¬ (genericRootCount (minimalVerticalIdeal (counterexSysF K)) ≤
        genericRootCount (minimalVerticalIdeal (counterexSysG K))) := by
  obtain ⟨hFG, hCI⟩ := isCompleteIntersection_counterex h2
  have hF := genericRootCount_minimalVerticalIdeal_counterexSysF h2
  have hG := genericRootCount_minimalVerticalIdeal_counterexSysG h2
  refine ⟨hFG, hCI, counterex_support_subset h2, hF, hG, ?_⟩
  rw [hF, hG]; decide

end Counterexample

end Papers.arxiv_2501_00156
