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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2501_00156.MacaulayMatrix
public import Papers.arxiv_2501_00156.VerticalDimension

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 2.6, Complete-Intersection Minor Positivity, and Laurent Quotient Dimension Tools

Formalization of the complete-intersection Macaulay minor positivity note in Definition 3.1,
reusable two-variable Laurent quotient `finrank` tools, and the full root-count comparison of
Example 2.6 from Oliver Daisey, Yue Ren, and Yuvraj Singh, *Embedding polynomial systems into
vertically parametrised families: A case study on ODEbase* (`arXiv:2501.00156v1`).

## Main declarations

- **Complete-intersection Macaulay minor positivity**:
  `numNontrivialMinors_macaulayMatrix_pos_of_isCompleteIntersection`,
  `numMinors_macaulayMatrix_pos_of_isCompleteIntersection`,
  `numNontrivialMinors_macaulayMatrix_minimalSupport_pos_of_isCompleteIntersection`,
  `numMinors_macaulayMatrix_minimalSupport_pos_of_isCompleteIntersection`.
- **Minimal vertical ideal reindexing**:
  `genericDim_minimalVerticalIdeal_eq_verticalIdeal`,
  `genericRootCount_minimalVerticalIdeal_eq_verticalIdeal`.
- **Two-variable Laurent `finrank` and root-count helpers**:
  `idealRootCount_eq_finrank_of_finiteDimensional`,
  `genericRootCount_eq_finrank_of_finiteDimensional`,
  `ringKrullDim_eq_zero_of_finiteDimensional_of_finrank_pos`,
  `submodule_eq_top_of_mul_X_XInv_closed`, `finiteDimensional_and_finrank_le_of_span_eq_top`,
  `evalUnits`, `finrank_ge_of_surjective_evalUnits`, `finrank_adjoinRoot_quadratic`,
  `finrank_mvLaurent2_eq_one_of_linear`, `finrank_mvLaurent2_eq_two_of_quad_linear`,
  `finrank_mvLaurent2_eq_four_of_biquad`.
- **Example 2.6**: `span_range_embeddingSysF_eq_span_range_embeddingSysG`,
  `span_range_embeddingSysF_eq`, `isCompleteIntersection_embeddingSysF`,
  `idealRootCount_embeddingSysF`, `genericRootCount_minimalVerticalIdeal_embeddingSysF`,
  `genericRootCount_minimalVerticalIdeal_embeddingSysG`, `embeddingExample_rootCounts`,
  `embeddingExample_complex`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 2.2, Example 2.6 (`\label{ex:embedding}`):
  `span_range_embeddingSysF_eq_span_range_embeddingSysG`, `idealRootCount_embeddingSysF`,
  `genericRootCount_minimalVerticalIdeal_embeddingSysF`,
  `genericRootCount_minimalVerticalIdeal_embeddingSysG`, `embeddingExample_rootCounts`,
  `embeddingExample_complex`.
- Section 3.1, Definition 3.1 (`\label{def:featuresAndScores}`, note
  $M(F) \neq 0 \neq M^{\mathrm{nt}}(F)$):
  `numNontrivialMinors_macaulayMatrix_pos_of_isCompleteIntersection`,
  `numMinors_macaulayMatrix_pos_of_isCompleteIntersection`,
  `numNontrivialMinors_macaulayMatrix_minimalSupport_pos_of_isCompleteIntersection`.
-/

public section

namespace Papers.arxiv_2501_00156

open AddMonoidAlgebra Finset

/-! ### Complete-intersection Macaulay minor positivity -/

section MacaulayPositivity

/-- If `F : Fin r → MvLaurent n K` generates a complete intersection ideal of codimension `r`
and expands along `S : Fin m → Fin n → ℤ`, then `macaulayMatrix S F` has at least one
nontrivial `r × r` minor. -/
theorem numNontrivialMinors_macaulayMatrix_pos_of_isCompleteIntersection
    {r m n : ℕ} {K : Type*} [Field K] {F : Fin r → MvLaurent n K} {S : Fin m → Fin n → ℤ}
    (hF : ∀ i, F i = ∑ j, MvLaurent.monomial (S j) ((F i).coeff (S j)))
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    0 < numNontrivialMinors (macaulayMatrix S F) := by
  have hF' : ∀ i, F i = ∑ j, MvLaurent.monomial (S j) (macaulayMatrix S F i j) :=
    fun i ↦ by simpa [macaulayMatrix_apply] using hF i
  exact numNontrivialMinors_pos_of_linearIndependent (macaulayMatrix S F)
    (matrix_rows_linearIndependent_of_isCompleteIntersection (c := macaulayMatrix S F) hF' hCI)

/-- If `F : Fin r → MvLaurent n K` generates a complete intersection ideal of codimension `r`
and expands along `S : Fin m → Fin n → ℤ`, then `macaulayMatrix S F` has at least one `r × r`
minor. -/
theorem numMinors_macaulayMatrix_pos_of_isCompleteIntersection
    {r m n : ℕ} {K : Type*} [Field K] {F : Fin r → MvLaurent n K} {S : Fin m → Fin n → ℤ}
    (hF : ∀ i, F i = ∑ j, MvLaurent.monomial (S j) ((F i).coeff (S j)))
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    0 < numMinors (macaulayMatrix S F) :=
  lt_of_lt_of_le (numNontrivialMinors_macaulayMatrix_pos_of_isCompleteIntersection hF hCI)
    (numNontrivialMinors_le_numMinors (macaulayMatrix S F))

/-- Any complete-intersection generating set `F : Fin r → MvLaurent n K` has at least one
nontrivial `r × r` minor in its minimal-support Macaulay matrix. -/
theorem numNontrivialMinors_macaulayMatrix_minimalSupport_pos_of_isCompleteIntersection
    {r n : ℕ} {K : Type*} [Field K] {F : Fin r → MvLaurent n K}
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    0 < numNontrivialMinors (macaulayMatrix (minimalSupportEnum F) F) :=
  numNontrivialMinors_macaulayMatrix_pos_of_isCompleteIntersection
    (fun i ↦ by simpa [Matrix.of_apply] using minimalSupport_expansion F i) hCI

/-- Any complete-intersection generating set `F : Fin r → MvLaurent n K` has at least one
`r × r` minor in its minimal-support Macaulay matrix. -/
theorem numMinors_macaulayMatrix_minimalSupport_pos_of_isCompleteIntersection
    {r n : ℕ} {K : Type*} [Field K] {F : Fin r → MvLaurent n K}
    (hCI : IsCompleteIntersection r (Ideal.span (Set.range F))) :
    0 < numMinors (macaulayMatrix (minimalSupportEnum F) F) :=
  lt_of_lt_of_le
    (numNontrivialMinors_macaulayMatrix_minimalSupport_pos_of_isCompleteIntersection hCI)
    (numNontrivialMinors_le_numMinors _)

end MacaulayPositivity

/-! ### Minimal vertical ideal reindexing -/

section Reindex

private noncomputable def supportEquiv {k m n : ℕ} {K : Type*} [CommSemiring K]
    (F : Fin k → MvLaurent n K) (S : Fin m → Fin n → ℤ) (hS_inj : Function.Injective S)
    (hS_range : Set.range S = (systemSupport F : Set (Fin n → ℤ))) :
    Fin m ≃ systemSupport F :=
  Equiv.ofBijective (fun j ↦ ⟨S j, Finset.mem_coe.mp (hS_range ▸ ⟨j, rfl⟩)⟩)
    ⟨fun j₁ j₂ h ↦ hS_inj (congrArg Subtype.val h), fun ⟨α, hα⟩ ↦ by
      rcases (hS_range.symm ▸ hα : α ∈ Set.range S) with ⟨j, hj⟩
      exact ⟨j, Subtype.ext hj⟩⟩

/-- Generic Krull dimension of `minimalVerticalIdeal F` equals that of
`verticalIdeal S (macaulayMatrix S F)` for any injective enumeration `S` of `systemSupport F`. -/
theorem genericDim_minimalVerticalIdeal_eq_verticalIdeal {k m n : ℕ} {K : Type*} [CommRing K]
    (F : Fin k → MvLaurent n K) (S : Fin m → Fin n → ℤ) (hS_inj : Function.Injective S)
    (hS_range : Set.range S = (systemSupport F : Set (Fin n → ℤ))) :
    genericDim (minimalVerticalIdeal F) =
      genericDim (verticalIdeal S (macaulayMatrix S F)) := by
  let eS := supportEquiv F S hS_inj hS_range
  have hm : m = (systemSupport F).card := by
    simpa [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr eS
  subst hm
  let eMin := supportEquiv F (minimalSupportEnum F) (minimalSupportEnum_injective F)
    (range_minimalSupportEnum F)
  let e : Equiv.Perm (Fin (systemSupport F).card) := eMin.trans eS.symm
  have hS_eq : minimalSupportEnum F ∘ e.symm = S :=
    funext fun j ↦ congrArg Subtype.val (eMin.apply_symm_apply (eS j))
  have hM_eq : (Matrix.of fun r j ↦
      (Matrix.of fun i' j' ↦ (F i').coeff (minimalSupportEnum F j')) r (e.symm j)) =
      macaulayMatrix S F := by
    ext r j; simp only [Matrix.of_apply, macaulayMatrix_apply]
    exact congrArg (fun α ↦ (F r).coeff α) (congrFun hS_eq j)
  rw [minimalVerticalIdeal_eq_verticalIdeal,
    ← genericDim_verticalIdeal_perm (minimalSupportEnum F)
      (Matrix.of fun i' j' ↦ (F i').coeff (minimalSupportEnum F j')) e, hS_eq, hM_eq]

/-- Generic root count of `minimalVerticalIdeal F` equals that of
`verticalIdeal S (macaulayMatrix S F)` for any injective enumeration `S` of `systemSupport F`. -/
theorem genericRootCount_minimalVerticalIdeal_eq_verticalIdeal
    {k m n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (F : Fin k → MvLaurent n K) (S : Fin m → Fin n → ℤ) (hS_inj : Function.Injective S)
    (hS_range : Set.range S = (systemSupport F : Set (Fin n → ℤ))) :
    genericRootCount (minimalVerticalIdeal F) =
      genericRootCount (verticalIdeal S (macaulayMatrix S F)) := by
  let eS := supportEquiv F S hS_inj hS_range
  have hm : m = (systemSupport F).card := by
    simpa [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr eS
  subst hm
  let eMin := supportEquiv F (minimalSupportEnum F) (minimalSupportEnum_injective F)
    (range_minimalSupportEnum F)
  let e : Equiv.Perm (Fin (systemSupport F).card) := eMin.trans eS.symm
  have hS_eq : minimalSupportEnum F ∘ e.symm = S :=
    funext fun j ↦ congrArg Subtype.val (eMin.apply_symm_apply (eS j))
  have hM_eq : (Matrix.of fun r j ↦
      (Matrix.of fun i' j' ↦ (F i').coeff (minimalSupportEnum F j')) r (e.symm j)) =
      macaulayMatrix S F := by
    ext r j; simp only [Matrix.of_apply, macaulayMatrix_apply]
    exact congrArg (fun α ↦ (F r).coeff α) (congrFun hS_eq j)
  rw [minimalVerticalIdeal_eq_verticalIdeal,
    ← genericRootCount_verticalIdeal_perm (minimalSupportEnum F)
      (Matrix.of fun i' j' ↦ (F i').coeff (minimalSupportEnum F j')) e, hS_eq, hM_eq]

end Reindex

/-! ### Reusable `finrank` and Laurent-quotient tools -/

section LaurentFinrankHelpers

/-- When `K[x^±] ⧸ I` is finite-dimensional over `K`, `idealRootCount I` equals its `finrank`. -/
theorem idealRootCount_eq_finrank_of_finiteDimensional {n : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvLaurent n K)} [FiniteDimensional K (MvLaurent n K ⧸ I)] :
    idealRootCount I = (Module.finrank K (MvLaurent n K ⧸ I) : ℕ∞) := by
  have _ : Algebra.FiniteType K (MvLaurent n K) := MvLaurent.finiteType K n
  have _ : Algebra.FiniteType K (MvLaurent n K ⧸ I) := inferInstance
  have hle : Ring.KrullDimLE 0 (MvLaurent n K ⧸ I) :=
    (_root_.Module.finite_iff_krullDimLE_zero K (MvLaurent n K ⧸ I)).mp inferInstance
  exact idealRootCount_eq_finrank_of_dim_le_zero (Ring.krullDimLE_iff.mp hle)

/-- When `K(a)[x^±] ⧸ I_{K(a)}` is finite-dimensional over `K(a)`, `genericRootCount I` equals
its `finrank`. -/
theorem genericRootCount_eq_finrank_of_finiteDimensional {m n : ℕ} {K : Type*}
    [CommRing K] [IsDomain K] {I : Ideal (ParamLaurent m n K)}
    [FiniteDimensional (FractionRing (MvPolynomial (Fin m) K))
      (GenericLaurent m n K ⧸ idealGenericSpecialize I)] :
    genericRootCount I =
      (Module.finrank (FractionRing (MvPolynomial (Fin m) K))
        (GenericLaurent m n K ⧸ idealGenericSpecialize I) : ℕ∞) := by
  let Ka := FractionRing (MvPolynomial (Fin m) K)
  have _ : Algebra.FiniteType Ka (GenericLaurent m n K) := MvLaurent.finiteType Ka n
  have _ : Algebra.FiniteType Ka (GenericLaurent m n K ⧸ idealGenericSpecialize I) :=
    inferInstance
  have hle : Ring.KrullDimLE 0 (GenericLaurent m n K ⧸ idealGenericSpecialize I) :=
    (_root_.Module.finite_iff_krullDimLE_zero Ka
      (GenericLaurent m n K ⧸ idealGenericSpecialize I)).mp inferInstance
  exact genericRootCount_eq_finrank_of_dim_le_zero
    (by rw [genericDim_def]; exact Ring.krullDimLE_iff.mp hle)

/-- A finite-dimensional quotient `MvLaurent n K ⧸ I` of positive `finrank` has proper ideal `I`
and Krull dimension `0`. -/
theorem ringKrullDim_eq_zero_of_finiteDimensional_of_finrank_pos {n : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvLaurent n K)} [FiniteDimensional K (MvLaurent n K ⧸ I)]
    (hpos : 0 < Module.finrank K (MvLaurent n K ⧸ I)) :
    I ≠ ⊤ ∧ ringKrullDim (MvLaurent n K ⧸ I) = 0 := by
  have hnt : Nontrivial (MvLaurent n K ⧸ I) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank K (MvLaurent n K ⧸ I) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have _ : Algebra.FiniteType K (MvLaurent n K) := MvLaurent.finiteType K n
  have _ : Algebra.FiniteType K (MvLaurent n K ⧸ I) := inferInstance
  have hle : ringKrullDim (MvLaurent n K ⧸ I) ≤ 0 :=
    Ring.krullDimLE_iff.mp
      ((_root_.Module.finite_iff_krullDimLE_zero K (MvLaurent n K ⧸ I)).mp inferInstance)
  exact ⟨Ideal.Quotient.nontrivial_iff.mp hnt, le_antisymm hle ringKrullDim_nonneg_of_nontrivial⟩

/-- Any `L`-submodule `V` of `MvLaurent 2 L ⧸ J` containing `1` and closed under multiplication
by the images of `X 0, X 1, XInv 0, XInv 1` equals `⊤`. -/
theorem submodule_eq_top_of_mul_X_XInv_closed {L : Type*} [Field L]
    (J : Ideal (MvLaurent 2 L)) (V : Submodule L (MvLaurent 2 L ⧸ J))
    (h1 : (1 : MvLaurent 2 L ⧸ J) ∈ V)
    (hX : ∀ i : Fin 2, ∀ y ∈ V, Ideal.Quotient.mk J (MvLaurent.X i) * y ∈ V)
    (hXInv : ∀ i : Fin 2, ∀ y ∈ V, Ideal.Quotient.mk J (MvLaurent.XInv i) * y ∈ V) :
    V = ⊤ := by
  have hpow : ∀ (i : Fin 2) (z : ℤ) (y : MvLaurent 2 L ⧸ J), y ∈ V →
      Ideal.Quotient.mk J (MvLaurent.monomial (Pi.single i z) 1) * y ∈ V := fun i z ↦ by
    refine Int.induction_on z (fun y hy ↦ by
        rw [Pi.single_zero i, MvLaurent.monomial_zero_one, map_one, one_mul]; exact hy)
      (fun n ih y hy ↦ ?_) (fun n ih y hy ↦ ?_)
    · have heq : MvLaurent.monomial (Pi.single i ((n : ℤ) + 1)) (1 : L) =
          MvLaurent.X i * MvLaurent.monomial (Pi.single i (n : ℤ)) 1 := by
        rw [MvLaurent.X_def, ← MvLaurent.monomial_def, MvLaurent.monomial_mul_monomial,
          one_mul, ← Pi.single_add, add_comm]
      rw [heq, map_mul, mul_assoc]; exact hX i _ (ih y hy)
    · have heq : MvLaurent.monomial (Pi.single i (-(n : ℤ) - 1)) (1 : L) =
          MvLaurent.XInv i * MvLaurent.monomial (Pi.single i (-(n : ℤ))) 1 := by
        rw [MvLaurent.XInv_def, ← MvLaurent.monomial_def, MvLaurent.monomial_mul_monomial,
          one_mul, ← Pi.single_add]
        congr 1; ext j; by_cases hj : j = i <;> simp [hj]; omega
      rw [heq, map_mul, mul_assoc]; exact hXInv i _ (ih y hy)
  have hmon : ∀ α : Fin 2 → ℤ, Ideal.Quotient.mk J (MvLaurent.monomial α 1) ∈ V := fun α ↦ by
    have hα : α = Pi.single 0 (α 0) + Pi.single 1 (α 1) := by ext i; fin_cases i <;> simp
    have hmul : MvLaurent.monomial α (1 : L) =
        MvLaurent.monomial (Pi.single 0 (α 0)) 1 * MvLaurent.monomial (Pi.single 1 (α 1)) 1 := by
      rw [MvLaurent.monomial_mul_monomial, one_mul, ← hα]
    have hstep1 := hpow 1 (α 1) 1 h1; rw [mul_one] at hstep1
    rw [hmul, map_mul]; exact hpow 0 (α 0) _ hstep1
  have hall : ∀ f : MvLaurent 2 L, Ideal.Quotient.mk J f ∈ V := fun f ↦ by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact V.zero_mem
    | add f₁ f₂ hf₁ hf₂ => rw [map_add]; exact V.add_mem hf₁ hf₂
    | single α r =>
      have hsmul : AddMonoidAlgebra.single α r = r • MvLaurent.monomial α (1 : L) := by
        rw [MvLaurent.smul_monomial, mul_one, MvLaurent.monomial_def]
      rw [hsmul]; change Ideal.Quotient.mkₐ L J (r • MvLaurent.monomial α 1) ∈ V
      rw [map_smul]; exact V.smul_mem r (hmon α)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; exact hall f

/-- If `z * b k ∈ span L (range b)` for all `k`, then `span L (range b)` is closed under left
multiplication by `z`. -/
theorem mul_mem_span_range_of_mul_mem {d : ℕ} {L R : Type*} [Field L] [CommRing R] [Algebra L R]
    (b : Fin d → R) (z : R) (hz : ∀ k : Fin d, z * b k ∈ Submodule.span L (Set.range b)) :
    ∀ y ∈ Submodule.span L (Set.range b), z * y ∈ Submodule.span L (Set.range b) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨k, rfl⟩; exact hz k
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- If `Submodule.span L (Set.range b) = ⊤` for `b : Fin d → M`, then `M` is finite-dimensional
over `L` with `Module.finrank L M ≤ d`. -/
theorem finiteDimensional_and_finrank_le_of_span_eq_top {d : ℕ} {L M : Type*} [Field L]
    [AddCommGroup M] [Module L M] (b : Fin d → M) (hspan : Submodule.span L (Set.range b) = ⊤) :
    FiniteDimensional L M ∧ Module.finrank L M ≤ d := by
  have hsurj : Function.Surjective (Fintype.linearCombination L b) :=
    LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination, hspan])
  exact ⟨Module.Finite.of_surjective _ hsurj,
    by simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hsurj⟩

/-- Evaluation `MvLaurent n L →ₐ[L] A` into any commutative `L`-algebra `A` at a tuple of units
`x : Fin n → Aˣ`. -/
noncomputable def evalUnits {n : ℕ} {L A : Type*} [CommRing L] [CommRing A] [Algebra L A]
    (x : Fin n → Aˣ) : MvLaurent n L →ₐ[L] A :=
  AddMonoidAlgebra.lift L A (Fin n → ℤ)
    { toFun := fun α ↦ ∏ i : Fin n, ((x i ^ α.toAdd i : Aˣ) : A)
      map_one' := by simp
      map_mul' := fun α β ↦ by simp [toAdd_mul, zpow_add, Finset.prod_mul_distrib] }

@[simp]
theorem evalUnits_monomial {n : ℕ} {L A : Type*} [CommRing L] [CommRing A] [Algebra L A]
    (x : Fin n → Aˣ) (α : Fin n → ℤ) (r : L) :
    evalUnits x (MvLaurent.monomial α r) =
      algebraMap L A r * ∏ i : Fin n, ((x i ^ α i : Aˣ) : A) := by
  simp [evalUnits, MvLaurent.monomial_def, AddMonoidAlgebra.lift_single, Algebra.smul_def]

@[simp]
theorem evalUnits_X {n : ℕ} {L A : Type*} [CommRing L] [CommRing A] [Algebra L A]
    (x : Fin n → Aˣ) (i : Fin n) : evalUnits (L := L) x (MvLaurent.X i) = (x i : A) := by
  rw [MvLaurent.X_def, ← MvLaurent.monomial_def, evalUnits_monomial, map_one, one_mul,
    Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem evalUnits_XInv {n : ℕ} {L A : Type*} [CommRing L] [CommRing A] [Algebra L A]
    (x : Fin n → Aˣ) (i : Fin n) :
    evalUnits (L := L) x (MvLaurent.XInv i) = (((x i)⁻¹ : Aˣ) : A) := by
  rw [MvLaurent.XInv_def, ← MvLaurent.monomial_def, evalUnits_monomial, map_one, one_mul,
    Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- A surjective `evalUnits x` vanishing on `J` yields the lower bound
`Module.finrank L A ≤ Module.finrank L (MvLaurent n L ⧸ J)`. -/
theorem finrank_ge_of_surjective_evalUnits {n : ℕ} {L A : Type*} [Field L] [CommRing A]
    [Algebra L A] {J : Ideal (MvLaurent n L)} [FiniteDimensional L (MvLaurent n L ⧸ J)]
    (x : Fin n → Aˣ) (hJ : ∀ f ∈ J, evalUnits x f = 0)
    (hsurj : Function.Surjective (evalUnits (L := L) x)) :
    Module.finrank L A ≤ Module.finrank L (MvLaurent n L ⧸ J) := by
  let φ : MvLaurent n L ⧸ J →ₐ[L] A := Ideal.Quotient.liftₐ J (evalUnits x) hJ
  exact LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap) fun a ↦ by
    rcases hsurj a with ⟨f, rfl⟩; exact ⟨Ideal.Quotient.mk J f, rfl⟩

/-- An `L`-algebra homomorphism into `AdjoinRoot p` whose range contains `AdjoinRoot.root p` is
surjective. -/
theorem surjective_algHom_adjoinRoot_of_root_mem_range {L R : Type*} [Field L] [CommRing R]
    [Algebra L R] {p : Polynomial L} (φ : R →ₐ[L] AdjoinRoot p)
    (hroot : AdjoinRoot.root p ∈ Set.range φ) : Function.Surjective φ := by
  rcases hroot with ⟨r, hr⟩
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    exact ⟨Polynomial.aeval r q, by rw [← Polynomial.aeval_algHom_apply, hr, AdjoinRoot.aeval_eq]⟩

private lemma monic_and_natDegree_quadratic {L : Type*} [CommRing L] [Nontrivial L] (α β : L) :
    (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β).Monic ∧
    (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree = 2 := by
  have hdeg : (Polynomial.C α * Polynomial.X + Polynomial.C β).degree <
      (Polynomial.X ^ 2 : Polynomial L).degree := by
    calc (Polynomial.C α * Polynomial.X + Polynomial.C β).degree
        ≤ max (Polynomial.C α * Polynomial.X).degree (Polynomial.C β).degree :=
          Polynomial.degree_add_le _ _
      _ < 2 := max_lt_iff.mpr ⟨lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
          (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le
            (le_of_eq Polynomial.degree_X)) (by decide)),
          lt_of_le_of_lt Polynomial.degree_C_le (by decide)⟩
      _ = _ := (Polynomial.degree_X_pow 2).symm
  rw [add_assoc]
  exact ⟨(Polynomial.monic_X_pow 2).add_of_left hdeg, by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]⟩

/-- Over a field `L`, `AdjoinRoot (X^2 + C α * X + C β)` has `L`-vector-space dimension `2`. -/
theorem finrank_adjoinRoot_quadratic {L : Type*} [Field L] (α β : L) :
    Module.finrank L
      (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β)) = 2 := by
  obtain ⟨hmonic, hdeg⟩ := monic_and_natDegree_quadratic α β
  simpa [AdjoinRoot.powerBasis'_dim, hdeg] using (AdjoinRoot.powerBasis' hmonic).finrank

/-- If `p : MvPolynomial (Fin m) K` does not vanish at `v : Fin m → K`, its image in
`FractionRing (MvPolynomial (Fin m) K)` is nonzero. -/
theorem algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero {m : ℕ} {K : Type*} [Field K]
    (p : MvPolynomial (Fin m) K) (v : Fin m → K) (hv : MvPolynomial.eval v p ≠ 0) :
    algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) p ≠ 0 := fun h ↦
  hv (by
    have hp : p = 0 := IsFractionRing.injective (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) (by simpa using h)
    simp [hp])

/-- Expressing `MvLaurent.monomial ![a, b] r` in `MvLaurent 2 R` via `X 0 ^ a * X 1 ^ b`. -/
theorem monomial_fin2_natCast {R : Type*} [CommRing R] (a b : ℕ) (r : R) :
    MvLaurent.monomial ![(a : ℤ), (b : ℤ)] r =
      algebraMap R (MvLaurent 2 R) r * MvLaurent.X 0 ^ a * MvLaurent.X 1 ^ b := by
  have hpow : ∀ (i : Fin 2) (k : ℕ),
      (MvLaurent.X i : MvLaurent 2 R) ^ k = MvLaurent.monomial (Pi.single i (k : ℤ)) 1 := by
    intro i k; induction k with
    | zero => simp [Pi.single_zero]
    | succ k ih =>
      rw [pow_succ, ih, MvLaurent.X_def, ← MvLaurent.monomial_def,
        MvLaurent.monomial_mul_monomial, one_mul, ← Pi.single_add, Nat.cast_succ]
  rw [hpow 0 a, hpow 1 b, MvLaurent.algebraMap_eq_monomial_zero,
    MvLaurent.monomial_mul_monomial, MvLaurent.monomial_mul_monomial, mul_one, mul_one]
  congr 1; ext i; fin_cases i <;> simp

theorem monomial_fin2_00 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![0, 0] r = algebraMap R (MvLaurent 2 R) r := by
  simpa using monomial_fin2_natCast 0 0 r

theorem monomial_fin2_10 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![1, 0] r = algebraMap R (MvLaurent 2 R) r * MvLaurent.X 0 := by
  simpa using monomial_fin2_natCast 1 0 r

theorem monomial_fin2_01 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![0, 1] r = algebraMap R (MvLaurent 2 R) r * MvLaurent.X 1 := by
  simpa using monomial_fin2_natCast 0 1 r

theorem monomial_fin2_20 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![2, 0] r = algebraMap R (MvLaurent 2 R) r * MvLaurent.X 0 ^ 2 := by
  simpa using monomial_fin2_natCast 2 0 r

theorem monomial_fin2_02 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![0, 2] r = algebraMap R (MvLaurent 2 R) r * MvLaurent.X 1 ^ 2 := by
  simpa using monomial_fin2_natCast 0 2 r

theorem monomial_fin2_11 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![1, 1] r =
      algebraMap R (MvLaurent 2 R) r * MvLaurent.X 0 * MvLaurent.X 1 := by
  simpa using monomial_fin2_natCast 1 1 r

theorem monomial_fin2_21 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![2, 1] r =
      algebraMap R (MvLaurent 2 R) r * MvLaurent.X 0 ^ 2 * MvLaurent.X 1 := by
  simpa using monomial_fin2_natCast 2 1 r

theorem monomial_fin2_03 {R : Type*} [CommRing R] (r : R) :
    MvLaurent.monomial ![0, 3] r = algebraMap R (MvLaurent 2 R) r * MvLaurent.X 1 ^ 3 := by
  simpa using monomial_fin2_natCast 0 3 r

/-- Expansion of `genericSpecialize (verticalSystem S c i)` as a sum of Laurent monomials. -/
theorem genericSpecialize_verticalSystem {k m n : ℕ} {K : Type*} [CommRing K]
    (S : Fin m → Fin n → ℤ) (c : Matrix (Fin k) (Fin m) K) (i : Fin k) :
    genericSpecialize (verticalSystem S c i) =
      ∑ j : Fin m, MvLaurent.monomial (S j)
        (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
          (MvPolynomial.C (c i j) * MvPolynomial.X j)) := by
  rw [verticalSystem_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [genericSpecialize_single, MvLaurent.monomial_def]

/-- Quotienting `MvLaurent n L` by an ideal maps `algebraMap L _ c` to `c • 1`. -/
theorem mk_algebraMap_eq_smul_one {n : ℕ} {L : Type*} [CommRing L]
    (J : Ideal (MvLaurent n L)) (c : L) :
    Ideal.Quotient.mk J (algebraMap L (MvLaurent n L) c) = c • (1 : MvLaurent n L ⧸ J) := by
  rw [Algebra.smul_def (r := c) (x := (1 : MvLaurent n L ⧸ J)), mul_one]; rfl

theorem range_fin_two {α : Type*} (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩

end LaurentFinrankHelpers

/-! ### Generic quotient dimension templates for 2-variable Laurent ideals -/

section QuotientTemplates

private noncomputable def adjoinRootQuadUnits {L : Type*} [Field L] (α β c₀ c₁ : L)
    (hβ : β ≠ 0) (hN : c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β ≠ 0) :
    (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β))ˣ ×
    (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β))ˣ := by
  let p : Polynomial L := Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β
  let N : L := c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β
  let r : AdjoinRoot p := AdjoinRoot.root p
  have hr2 : r ^ 2 = -(algebraMap L (AdjoinRoot p) α * r + algebraMap L (AdjoinRoot p) β) := by
    have hp := AdjoinRoot.eval₂_root p
    exact eq_neg_of_add_eq_zero_left (by
      simpa [p, r, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X, add_assoc] using hp)
  have hr_inv : r * (algebraMap L (AdjoinRoot p) (-β⁻¹) *
      (r + algebraMap L (AdjoinRoot p) α)) = 1 := by
    have h1 : r * (algebraMap L (AdjoinRoot p) (-β⁻¹) * (r + algebraMap L (AdjoinRoot p) α)) =
        algebraMap L (AdjoinRoot p) (-β⁻¹) * (r ^ 2 + algebraMap L (AdjoinRoot p) α * r) := by ring
    have h2 : -(algebraMap L (AdjoinRoot p) α * r + algebraMap L (AdjoinRoot p) β) +
        algebraMap L (AdjoinRoot p) α * r = -(algebraMap L (AdjoinRoot p) β) := by ring
    have h3 : -β⁻¹ * β = -1 := by field_simp [hβ]
    rw [h1, hr2, h2, mul_neg, ← map_mul, h3, map_neg, map_one, neg_neg]
  let w : AdjoinRoot p := algebraMap L (AdjoinRoot p) c₀ + algebraMap L (AdjoinRoot p) c₁ * r
  let wInv : AdjoinRoot p := algebraMap L (AdjoinRoot p) N⁻¹ *
    (algebraMap L (AdjoinRoot p) (c₀ - c₁ * α) - algebraMap L (AdjoinRoot p) c₁ * r)
  have hw_inv : w * wInv = 1 := by
    have h1 : w * (algebraMap L (AdjoinRoot p) (c₀ - c₁ * α) -
        algebraMap L (AdjoinRoot p) c₁ * r) = algebraMap L (AdjoinRoot p) N := by
      dsimp only [w]
      have hexp : (algebraMap L (AdjoinRoot p) c₀ + algebraMap L (AdjoinRoot p) c₁ * r) *
            (algebraMap L (AdjoinRoot p) (c₀ - c₁ * α) - algebraMap L (AdjoinRoot p) c₁ * r) =
          algebraMap L (AdjoinRoot p) c₀ * algebraMap L (AdjoinRoot p) (c₀ - c₁ * α) -
            algebraMap L (AdjoinRoot p) c₁ * algebraMap L (AdjoinRoot p) c₁ *
              (r ^ 2 + algebraMap L (AdjoinRoot p) α * r) := by rw [map_sub, map_mul]; ring
      have h2 : -(algebraMap L (AdjoinRoot p) α * r + algebraMap L (AdjoinRoot p) β) +
          algebraMap L (AdjoinRoot p) α * r = -(algebraMap L (AdjoinRoot p) β) := by ring
      rw [hexp, hr2, h2, mul_neg, sub_neg_eq_add]
      dsimp only [N]; simp only [map_add, map_sub, map_mul, map_pow]; ring
    dsimp only [wInv]; rw [mul_left_comm, h1, ← map_mul, inv_mul_cancel₀ hN, map_one]
  exact (⟨r, _, hr_inv, (mul_comm _ _).trans hr_inv⟩,
    ⟨w, wInv, hw_inv, (mul_comm _ _).trans hw_inv⟩)

private lemma adjoinRootQuadUnits_fst_val {L : Type*} [Field L] (α β c₀ c₁ : L)
    (hβ : β ≠ 0) (hN : c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β ≠ 0) :
    ((adjoinRootQuadUnits α β c₀ c₁ hβ hN).1 :
      AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β)) =
      AdjoinRoot.root _ := rfl

private lemma adjoinRootQuadUnits_snd_val {L : Type*} [Field L] (α β c₀ c₁ : L)
    (hβ : β ≠ 0) (hN : c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β ≠ 0) :
    ((adjoinRootQuadUnits α β c₀ c₁ hβ hN).2 :
      AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β)) =
      algebraMap L _ c₀ + algebraMap L _ c₁ * AdjoinRoot.root _ := rfl

private lemma inv_of_mul_eq_one_in_quotient {R : Type*} [CommRing R] {x x' y : R}
    (hxy : x * y = 1) (hx'y : x' * y = 1) : x = x' := by
  calc x = x * (y * x') := by rw [mul_comm y, hx'y, mul_one]
    _ = (x * y) * x' := (mul_assoc x y x').symm
    _ = x' := by rw [hxy, one_mul]

/-- If `J = ⟨x₁ - c₁, x₂ - c₂⟩` in `MvLaurent 2 L` with `c₁ ≠ 0` and `c₂ ≠ 0`, then
`MvLaurent 2 L ⧸ J` is finite-dimensional of `finrank` `1`. -/
theorem finrank_mvLaurent2_eq_one_of_linear {L : Type*} [Field L]
    (J : Ideal (MvLaurent 2 L)) (c₁ c₂ : L) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hJ : J = Ideal.span
      {MvLaurent.X 0 - algebraMap L (MvLaurent 2 L) c₁,
       MvLaurent.X 1 - algebraMap L (MvLaurent 2 L) c₂}) :
    FiniteDimensional L (MvLaurent 2 L ⧸ J) ∧ Module.finrank L (MvLaurent 2 L ⧸ J) = 1 := by
  let q := Ideal.Quotient.mk J
  let u := q (MvLaurent.X 0); let v := q (MvLaurent.X 1)
  have hu : u = c₁ • (1 : MvLaurent 2 L ⧸ J) := by
    have h0 : q (MvLaurent.X 0 - algebraMap L (MvLaurent 2 L) c₁) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hJ ▸ Ideal.subset_span (Set.mem_insert _ _))
    rwa [map_sub, mk_algebraMap_eq_smul_one, sub_eq_zero] at h0
  have hv : v = c₂ • (1 : MvLaurent 2 L ⧸ J) := by
    have h0 : q (MvLaurent.X 1 - algebraMap L (MvLaurent 2 L) c₂) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr
        (hJ ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rwa [map_sub, mk_algebraMap_eq_smul_one, sub_eq_zero] at h0
  have huInv : q (MvLaurent.XInv 0) = c₁⁻¹ • (1 : MvLaurent 2 L ⧸ J) :=
    inv_of_mul_eq_one_in_quotient (by rw [← map_mul, MvLaurent.XInv_mul_X, map_one])
      (by change c₁⁻¹ • (1 : MvLaurent 2 L ⧸ J) * u = 1
          rw [hu, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc₁, one_smul])
  have hvInv : q (MvLaurent.XInv 1) = c₂⁻¹ • (1 : MvLaurent 2 L ⧸ J) :=
    inv_of_mul_eq_one_in_quotient (by rw [← map_mul, MvLaurent.XInv_mul_X, map_one])
      (by change c₂⁻¹ • (1 : MvLaurent 2 L ⧸ J) * v = 1
          rw [hv, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc₂, one_smul])
  let b : Fin 1 → MvLaurent 2 L ⧸ J := ![1]
  let V := Submodule.span L (Set.range b)
  have hspan : V = ⊤ := submodule_eq_top_of_mul_X_XInv_closed J V
    (Submodule.subset_span ⟨0, rfl⟩)
    (fun i y hy ↦ by
      fin_cases i <;> [change u * y ∈ V; change v * y ∈ V] <;>
        simp only [hu, hv, smul_mul_assoc, one_mul] <;> exact V.smul_mem _ hy)
    (fun i y hy ↦ by
      fin_cases i <;> [change q (MvLaurent.XInv 0) * y ∈ V; change q (MvLaurent.XInv 1) * y ∈ V] <;>
        simp only [huInv, hvInv, smul_mul_assoc, one_mul] <;> exact V.smul_mem _ hy)
  obtain ⟨hfin, hle⟩ := finiteDimensional_and_finrank_le_of_span_eq_top b hspan
  let pts : Fin 2 → Lˣ := ![Units.mk0 c₁ hc₁, Units.mk0 c₂ hc₂]
  have hJ_ker : ∀ f ∈ J, evalUnits (L := L) pts f = 0 := fun f hf ↦ by
    refine (Ideal.span_le (I := RingHom.ker (evalUnits (L := L) pts).toRingHom)).mpr ?_ (hJ ▸ hf)
    rintro g (rfl | rfl) <;> change evalUnits (L := L) pts _ = 0 <;>
      simp [pts, MvLaurent.algebraMap_eq_monomial_zero]
  have hge : 1 ≤ Module.finrank L (MvLaurent 2 L ⧸ J) := by
    have := finrank_ge_of_surjective_evalUnits pts hJ_ker
      (fun r ↦ ⟨algebraMap L (MvLaurent 2 L) r, by simp [MvLaurent.algebraMap_eq_monomial_zero]⟩)
    rwa [Module.finrank_self] at this
  exact ⟨hfin, le_antisymm hle hge⟩

/-- If `J = ⟨x₁² + α x₁ + β, x₂ - c₁ x₁ - c₀⟩` in `MvLaurent 2 L` with `β ≠ 0` and
`c₀² - c₀ c₁ α + c₁² β ≠ 0`, then `MvLaurent 2 L ⧸ J` is finite-dimensional of `finrank` `2`. -/
theorem finrank_mvLaurent2_eq_two_of_quad_linear {L : Type*} [Field L]
    (J : Ideal (MvLaurent 2 L)) (α β c₀ c₁ : L)
    (hβ : β ≠ 0) (hN : c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β ≠ 0)
    (hJ : J = Ideal.span
      {MvLaurent.X 0 ^ 2 + algebraMap L (MvLaurent 2 L) α * MvLaurent.X 0 +
        algebraMap L (MvLaurent 2 L) β,
       MvLaurent.X 1 - algebraMap L (MvLaurent 2 L) c₁ * MvLaurent.X 0 -
        algebraMap L (MvLaurent 2 L) c₀}) :
    FiniteDimensional L (MvLaurent 2 L ⧸ J) ∧ Module.finrank L (MvLaurent 2 L ⧸ J) = 2 := by
  let N : L := c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β
  let q := Ideal.Quotient.mk J
  let u := q (MvLaurent.X 0); let v := q (MvLaurent.X 1)
  have hu2 : u ^ 2 = (-α) • u + (-β) • (1 : MvLaurent 2 L ⧸ J) := by
    have h0 : q (MvLaurent.X 0 ^ 2 + algebraMap L (MvLaurent 2 L) α * MvLaurent.X 0 +
        algebraMap L (MvLaurent 2 L) β) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hJ ▸ Ideal.subset_span (Set.mem_insert _ _))
    rw [map_add, map_add, map_pow, map_mul, mk_algebraMap_eq_smul_one,
      mk_algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_assoc] at h0
    have := eq_neg_of_add_eq_zero_left h0; rwa [neg_add, ← neg_smul, ← neg_smul] at this
  have hv : v = c₁ • u + c₀ • (1 : MvLaurent 2 L ⧸ J) := by
    have h0 : q (MvLaurent.X 1 - algebraMap L (MvLaurent 2 L) c₁ * MvLaurent.X 0 -
        algebraMap L (MvLaurent 2 L) c₀) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr
        (hJ ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [map_sub, map_sub, map_mul, mk_algebraMap_eq_smul_one, mk_algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, sub_sub] at h0
    exact sub_eq_zero.mp h0
  have huInv : q (MvLaurent.XInv 0) = (-β⁻¹) • u + (-β⁻¹ * α) • (1 : MvLaurent 2 L ⧸ J) :=
    inv_of_mul_eq_one_in_quotient (by rw [← map_mul, MvLaurent.XInv_mul_X, map_one]) (by
      rw [add_mul, smul_mul_assoc, ← sq, hu2, smul_mul_assoc, one_mul, smul_add, smul_smul,
        smul_smul, add_right_comm, ← add_smul]
      have h1 : -β⁻¹ * -α + -β⁻¹ * α = 0 := by ring
      have h2 : -β⁻¹ * -β = 1 := by field_simp [hβ]
      rw [h1, zero_smul, zero_add, h2, one_smul])
  have hvInv : q (MvLaurent.XInv 1) =
      (-N⁻¹ * c₁) • u + (N⁻¹ * (c₀ - c₁ * α)) • (1 : MvLaurent 2 L ⧸ J) :=
    inv_of_mul_eq_one_in_quotient (by rw [← map_mul, MvLaurent.XInv_mul_X, map_one]) (by
      have hv' : ((-c₁) • u + (c₀ - c₁ * α) • (1 : MvLaurent 2 L ⧸ J)) * v =
          N • (1 : MvLaurent 2 L ⧸ J) := by
        rw [hv, add_mul, mul_add, mul_add]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq, hu2, smul_add, smul_smul]
        have hstep : ((c₁ * (-c₁ * -α)) • u + (c₁ * (-c₁ * -β)) • (1 : MvLaurent 2 L ⧸ J) +
            (c₀ * -c₁) • u) + ((c₁ * (c₀ - c₁ * α)) • u +
            (c₀ * (c₀ - c₁ * α)) • (1 : MvLaurent 2 L ⧸ J)) =
            (c₁ * (-c₁ * -α) + c₀ * -c₁ + c₁ * (c₀ - c₁ * α)) • u +
            (c₁ * (-c₁ * -β) + c₀ * (c₀ - c₁ * α)) • (1 : MvLaurent 2 L ⧸ J) := by
          simp only [add_smul]; abel
        have hcu : c₁ * (-c₁ * -α) + c₀ * -c₁ + c₁ * (c₀ - c₁ * α) = 0 := by ring
        have hc1 : c₁ * (-c₁ * -β) + c₀ * (c₀ - c₁ * α) = N := by dsimp only [N]; ring
        rw [hstep, hcu, hc1, zero_smul, zero_add]
      have hfact : ((-N⁻¹ * c₁) • u + (N⁻¹ * (c₀ - c₁ * α)) • 1) * v =
          N⁻¹ • (((-c₁) • u + (c₀ - c₁ * α) • 1) * v) := by
        rw [← smul_mul_assoc, smul_add, smul_smul, smul_smul]; congr 2; ring
      rw [hfact, hv', smul_smul, inv_mul_cancel₀ hN, one_smul])
  let b : Fin 2 → MvLaurent 2 L ⧸ J := ![1, u]
  let V := Submodule.span L (Set.range b)
  have hb0 : (1 : MvLaurent 2 L ⧸ J) ∈ V := Submodule.subset_span ⟨0, rfl⟩
  have hb1 : u ∈ V := Submodule.subset_span ⟨1, rfl⟩
  have hmul_u : ∀ y ∈ V, u * y ∈ V := mul_mem_span_range_of_mul_mem b u fun k ↦ by
    fin_cases k
    · change u * 1 ∈ V; rw [mul_one]; exact hb1
    · change u * u ∈ V; rw [← sq, hu2]; exact V.add_mem (V.smul_mem _ hb1) (V.smul_mem _ hb0)
  have hspan : V = ⊤ := submodule_eq_top_of_mul_X_XInv_closed J V hb0
    (fun i y hy ↦ by
      fin_cases i
      · exact hmul_u y hy
      · change v * y ∈ V; rw [hv, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        exact V.add_mem (V.smul_mem _ (hmul_u y hy)) (V.smul_mem _ hy))
    (fun i y hy ↦ by
      fin_cases i
      · change q (MvLaurent.XInv 0) * y ∈ V
        rw [huInv, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        exact V.add_mem (V.smul_mem _ (hmul_u y hy)) (V.smul_mem _ hy)
      · change q (MvLaurent.XInv 1) * y ∈ V
        rw [hvInv, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        exact V.add_mem (V.smul_mem _ (hmul_u y hy)) (V.smul_mem _ hy))
  obtain ⟨hfin, hle⟩ := finiteDimensional_and_finrank_le_of_span_eq_top b hspan
  let p : Polynomial L := Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β
  let rwU := adjoinRootQuadUnits α β c₀ c₁ hβ hN
  let pts : Fin 2 → (AdjoinRoot p)ˣ := ![rwU.1, rwU.2]
  have hr2 : (AdjoinRoot.root p) ^ 2 + algebraMap L (AdjoinRoot p) α * AdjoinRoot.root p +
      algebraMap L (AdjoinRoot p) β = 0 := by
    simpa [p, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] using AdjoinRoot.eval₂_root p
  have hJ_ker : ∀ f ∈ J, evalUnits (L := L) pts f = 0 := fun f hf ↦ by
    refine (Ideal.span_le (I := RingHom.ker (evalUnits (L := L) pts).toRingHom)).mpr ?_ (hJ ▸ hf)
    rintro g (rfl | rfl)
    · change evalUnits (L := L) pts _ = 0
      simp only [map_add, map_mul, map_pow, AlgHom.commutes, evalUnits_X, pts,
        Matrix.cons_val_zero, rwU, adjoinRootQuadUnits_fst_val]
      exact hr2
    · change evalUnits (L := L) pts _ = 0
      simp only [map_sub, map_mul, AlgHom.commutes, evalUnits_X, pts, Matrix.cons_val_zero,
        Matrix.cons_val_one, rwU, adjoinRootQuadUnits_fst_val, adjoinRootQuadUnits_snd_val]
      ring
  have hsurj : Function.Surjective (evalUnits (L := L) pts) :=
    surjective_algHom_adjoinRoot_of_root_mem_range (evalUnits (L := L) pts)
      ⟨MvLaurent.X 0, by simp only [evalUnits_X, pts, Matrix.cons_val_zero, rwU,
        adjoinRootQuadUnits_fst_val]; rfl⟩
  have hge : 2 ≤ Module.finrank L (MvLaurent 2 L ⧸ J) := by
    have := finrank_ge_of_surjective_evalUnits pts hJ_ker hsurj
    rwa [finrank_adjoinRoot_quadratic α β] at this
  exact ⟨hfin, le_antisymm hle hge⟩

/-- If `J = ⟨x₁ - c, x₂² - w⟩` in `MvLaurent 2 L` with `c ≠ 0` and `w ≠ 0`, then
`MvLaurent 2 L ⧸ J` is finite-dimensional of `finrank` `2`. -/
theorem finrank_mvLaurent2_eq_two_of_linear_quad {L : Type*} [Field L]
    (J : Ideal (MvLaurent 2 L)) (c w : L) (hc : c ≠ 0) (hw : w ≠ 0)
    (hJ : J = Ideal.span
      {MvLaurent.X 0 - algebraMap L (MvLaurent 2 L) c,
       MvLaurent.X 1 ^ 2 - algebraMap L (MvLaurent 2 L) w}) :
    FiniteDimensional L (MvLaurent 2 L ⧸ J) ∧ Module.finrank L (MvLaurent 2 L ⧸ J) = 2 := by
  let swapAdd : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun v i ↦ v (Equiv.swap (0 : Fin 2) 1 i)
      invFun := fun v i ↦ v (Equiv.swap (0 : Fin 2) 1 i)
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  let sw : MvLaurent 2 L ≃ₐ[L] MvLaurent 2 L := AddMonoidAlgebra.domCongr L L swapAdd
  have hsw_X0 : sw (MvLaurent.X 0) = MvLaurent.X 1 := by
    rw [MvLaurent.X_def, MvLaurent.X_def]; simp only [sw, AddMonoidAlgebra.domCongr_single]
    congr 1; ext i; fin_cases i <;> rfl
  have hsw_X1 : sw (MvLaurent.X 1) = MvLaurent.X 0 := by
    rw [MvLaurent.X_def, MvLaurent.X_def]; simp only [sw, AddMonoidAlgebra.domCongr_single]
    congr 1; ext i; fin_cases i <;> rfl
  let J' : Ideal (MvLaurent 2 L) := J.map sw.toRingHom
  have hJ' : J' = Ideal.span
      {MvLaurent.X 0 ^ 2 + algebraMap L (MvLaurent 2 L) 0 * MvLaurent.X 0 +
        algebraMap L (MvLaurent 2 L) (-w),
       MvLaurent.X 1 - algebraMap L (MvLaurent 2 L) 0 * MvLaurent.X 0 -
        algebraMap L (MvLaurent 2 L) c} := by
    dsimp only [J']; rw [hJ, Ideal.map_span, Set.image_pair, Set.pair_comm]; congr 1
    refine congrArg₂ Set.insert ?_ (congrArg Set.singleton ?_)
    · change sw (MvLaurent.X 1 ^ 2 - algebraMap L _ w) = _
      rw [map_sub, map_pow, hsw_X1, AlgEquiv.commutes, map_zero, zero_mul, add_zero, map_neg,
        sub_eq_add_neg]
    · change sw (MvLaurent.X 0 - algebraMap L _ c) = _
      rw [map_sub, hsw_X0, AlgEquiv.commutes, map_zero, zero_mul, sub_zero]
  obtain ⟨_, hfr'⟩ := finrank_mvLaurent2_eq_two_of_quad_linear J' 0 (-w) c 0
    (neg_ne_zero.mpr hw) (by simpa using pow_ne_zero 2 hc) hJ'
  let qEquiv : (MvLaurent 2 L ⧸ J) ≃ₐ[L] (MvLaurent 2 L ⧸ J') := Ideal.quotientEquivAlg J J' sw rfl
  exact ⟨Module.Finite.equiv qEquiv.symm.toLinearEquiv, qEquiv.toLinearEquiv.finrank_eq.trans hfr'⟩

/-- If `J = ⟨x₁² + α x₁ + β, x₂² - c₁ x₁ - c₀⟩` in `MvLaurent 2 L` with `β ≠ 0` and
`c₀² - c₀ c₁ α + c₁² β ≠ 0`, then `MvLaurent 2 L ⧸ J` is finite-dimensional of `finrank` `4`. -/
theorem finrank_mvLaurent2_eq_four_of_biquad {L : Type*} [Field L]
    (J : Ideal (MvLaurent 2 L)) (α β c₀ c₁ : L)
    (hβ : β ≠ 0) (hN : c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β ≠ 0)
    (hJ : J = Ideal.span
      {MvLaurent.X 0 ^ 2 + algebraMap L (MvLaurent 2 L) α * MvLaurent.X 0 +
        algebraMap L (MvLaurent 2 L) β,
       MvLaurent.X 1 ^ 2 - algebraMap L (MvLaurent 2 L) c₁ * MvLaurent.X 0 -
        algebraMap L (MvLaurent 2 L) c₀}) :
    FiniteDimensional L (MvLaurent 2 L ⧸ J) ∧ Module.finrank L (MvLaurent 2 L ⧸ J) = 4 := by
  let N : L := c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β
  let q := Ideal.Quotient.mk J
  let u := q (MvLaurent.X 0); let v := q (MvLaurent.X 1)
  have hu2 : u ^ 2 = (-α) • u + (-β) • (1 : MvLaurent 2 L ⧸ J) := by
    have h0 : q (MvLaurent.X 0 ^ 2 + algebraMap L (MvLaurent 2 L) α * MvLaurent.X 0 +
        algebraMap L (MvLaurent 2 L) β) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hJ ▸ Ideal.subset_span (Set.mem_insert _ _))
    rw [map_add, map_add, map_pow, map_mul, mk_algebraMap_eq_smul_one,
      mk_algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_assoc] at h0
    have := eq_neg_of_add_eq_zero_left h0; rwa [neg_add, ← neg_smul, ← neg_smul] at this
  have hv2 : v ^ 2 = c₁ • u + c₀ • (1 : MvLaurent 2 L ⧸ J) := by
    have h0 : q (MvLaurent.X 1 ^ 2 - algebraMap L (MvLaurent 2 L) c₁ * MvLaurent.X 0 -
        algebraMap L (MvLaurent 2 L) c₀) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr
        (hJ ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [map_sub, map_sub, map_pow, map_mul, mk_algebraMap_eq_smul_one, mk_algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, sub_sub] at h0
    exact sub_eq_zero.mp h0
  have huInv : q (MvLaurent.XInv 0) = (-β⁻¹) • u + (-β⁻¹ * α) • (1 : MvLaurent 2 L ⧸ J) :=
    inv_of_mul_eq_one_in_quotient (by rw [← map_mul, MvLaurent.XInv_mul_X, map_one]) (by
      rw [add_mul, smul_mul_assoc, ← sq, hu2, smul_mul_assoc, one_mul, smul_add, smul_smul,
        smul_smul, add_right_comm, ← add_smul]
      have h1 : -β⁻¹ * -α + -β⁻¹ * α = 0 := by ring
      have h2 : -β⁻¹ * -β = 1 := by field_simp [hβ]
      rw [h1, zero_smul, zero_add, h2, one_smul])
  have hvInv : q (MvLaurent.XInv 1) =
      (N⁻¹ * (c₀ - c₁ * α)) • v + (-N⁻¹ * c₁) • (u * v) :=
    inv_of_mul_eq_one_in_quotient (by rw [← map_mul, MvLaurent.XInv_mul_X, map_one]) (by
      have hv2' : ((c₀ - c₁ * α) • (1 : MvLaurent 2 L ⧸ J) + (-c₁) • u) * v ^ 2 =
          N • (1 : MvLaurent 2 L ⧸ J) := by
        rw [hv2, add_mul, mul_add, mul_add]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq, hu2, smul_add, smul_smul]
        have hstep : (c₁ * (c₀ - c₁ * α)) • u + (c₀ * (c₀ - c₁ * α)) • (1 : MvLaurent 2 L ⧸ J) +
            ((c₁ * (-c₁ * -α)) • u + (c₁ * (-c₁ * -β)) • (1 : MvLaurent 2 L ⧸ J) +
              (c₀ * -c₁) • u) =
            (c₁ * (c₀ - c₁ * α) + c₁ * (-c₁ * -α) + c₀ * -c₁) • u +
            (c₀ * (c₀ - c₁ * α) + c₁ * (-c₁ * -β)) • (1 : MvLaurent 2 L ⧸ J) := by
          simp only [add_smul]; abel
        have hcu : c₁ * (c₀ - c₁ * α) + c₁ * (-c₁ * -α) + c₀ * -c₁ = 0 := by ring
        have hc1 : c₀ * (c₀ - c₁ * α) + c₁ * (-c₁ * -β) = N := by dsimp only [N]; ring
        rw [hstep, hcu, hc1, zero_smul, zero_add]
      have hfact : ((N⁻¹ * (c₀ - c₁ * α)) • v + (-N⁻¹ * c₁) • (u * v)) * v =
          N⁻¹ • (((c₀ - c₁ * α) • 1 + (-c₁) • u) * v ^ 2) := by
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, ← sq, add_mul,
          smul_mul_assoc, smul_mul_assoc, one_mul, smul_add, smul_smul, smul_smul]
        congr 2; ring
      rw [hfact, hv2', smul_smul, inv_mul_cancel₀ hN, one_smul])
  let bas : Fin 4 → MvLaurent 2 L ⧸ J := ![1, u, v, u * v]
  let V := Submodule.span L (Set.range bas)
  have h0V : (1 : MvLaurent 2 L ⧸ J) ∈ V := Submodule.subset_span ⟨0, rfl⟩
  have h1V : u ∈ V := Submodule.subset_span ⟨1, rfl⟩
  have h2V : v ∈ V := Submodule.subset_span ⟨2, rfl⟩
  have h3V : u * v ∈ V := Submodule.subset_span ⟨3, rfl⟩
  have hmul_u : ∀ y ∈ V, u * y ∈ V := mul_mem_span_range_of_mul_mem bas u fun k ↦ by
    fin_cases k
    · change u * 1 ∈ V; rw [mul_one]; exact h1V
    · change u * u ∈ V; rw [← sq, hu2]; exact V.add_mem (V.smul_mem _ h1V) (V.smul_mem _ h0V)
    · exact h3V
    · change u * (u * v) ∈ V
      rw [← mul_assoc, ← sq, hu2, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
      exact V.add_mem (V.smul_mem _ h3V) (V.smul_mem _ h2V)
  have hmul_v : ∀ y ∈ V, v * y ∈ V := mul_mem_span_range_of_mul_mem bas v fun k ↦ by
    fin_cases k
    · change v * 1 ∈ V; rw [mul_one]; exact h2V
    · change v * u ∈ V; rw [mul_comm]; exact h3V
    · change v * v ∈ V; rw [← sq, hv2]; exact V.add_mem (V.smul_mem _ h1V) (V.smul_mem _ h0V)
    · change v * (u * v) ∈ V
      have hvu : v * (u * v) = u * v ^ 2 := by ring
      rw [hvu, hv2, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← sq, hu2]
      exact V.add_mem (V.smul_mem _ (V.add_mem (V.smul_mem _ h1V) (V.smul_mem _ h0V)))
        (V.smul_mem _ h1V)
  have hspan : V = ⊤ := submodule_eq_top_of_mul_X_XInv_closed J V h0V
    (fun i y hy ↦ by
      fin_cases i
      · exact hmul_u y hy
      · exact hmul_v y hy)
    (fun i y hy ↦ by
      fin_cases i
      · change q (MvLaurent.XInv 0) * y ∈ V
        rw [huInv, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        exact V.add_mem (V.smul_mem _ (hmul_u y hy)) (V.smul_mem _ hy)
      · change q (MvLaurent.XInv 1) * y ∈ V
        rw [hvInv, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
        exact V.add_mem (V.smul_mem _ (hmul_v y hy)) (V.smul_mem _ (hmul_u _ (hmul_v y hy))))
  obtain ⟨hfin, hle⟩ := finiteDimensional_and_finrank_le_of_span_eq_top bas hspan
  let p : Polynomial L := Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C β
  let rwU := adjoinRootQuadUnits α β c₀ c₁ hβ hN
  have _ : Nontrivial (AdjoinRoot p) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank L (AdjoinRoot p) = 0 := Module.finrank_zero_of_subsingleton
    have h2 : Module.finrank L (AdjoinRoot p) = 2 := finrank_adjoinRoot_quadratic α β; omega
  obtain ⟨hq_monic, hq_deg⟩ := monic_and_natDegree_quadratic (0 : AdjoinRoot p) (-rwU.2.1)
  let qPoly : Polynomial (AdjoinRoot p) :=
    Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (-rwU.2.1)
  let Q := AdjoinRoot qPoly
  let inl : AdjoinRoot p →ₐ[L] Q := { toRingHom := AdjoinRoot.of qPoly, commutes' := fun _ ↦ rfl }
  let y : Q := AdjoinRoot.root qPoly
  have hy2 : y ^ 2 = inl rwU.2.1 := sub_eq_zero.mp (by
    have hq0 := AdjoinRoot.eval₂_root qPoly
    change AdjoinRoot.root qPoly ^ 2 - AdjoinRoot.of qPoly rwU.2.1 = 0
    simpa [qPoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_add_neg] using hq0)
  let yQ : Qˣ := ⟨y, inl rwU.2.inv * y,
    by rw [mul_comm y, mul_assoc, ← sq, hy2, ← map_mul, rwU.2.inv_val, map_one],
    by rw [mul_assoc, ← sq, hy2, ← map_mul, rwU.2.inv_val, map_one]⟩
  let pts : Fin 2 → Qˣ := ![rwU.1.map inl.toMonoidHom, yQ]
  have hr2 : (AdjoinRoot.root p) ^ 2 + algebraMap L (AdjoinRoot p) α * AdjoinRoot.root p +
      algebraMap L (AdjoinRoot p) β = 0 := by
    simpa [p, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] using AdjoinRoot.eval₂_root p
  have hJ_ker : ∀ f ∈ J, evalUnits (L := L) pts f = 0 := fun f hf ↦ by
    refine (Ideal.span_le (I := RingHom.ker (evalUnits (L := L) pts).toRingHom)).mpr ?_ (hJ ▸ hf)
    rintro g (rfl | rfl)
    · change evalUnits (L := L) pts _ = 0
      simp only [map_add, map_mul, map_pow, AlgHom.commutes, evalUnits_X, pts,
        Matrix.cons_val_zero, Units.coe_map, rwU, adjoinRootQuadUnits_fst_val]
      change (inl (AdjoinRoot.root p)) ^ 2 +
        inl (algebraMap L (AdjoinRoot p) α) * inl (AdjoinRoot.root p) +
        inl (algebraMap L (AdjoinRoot p) β) = 0
      rw [← map_pow, ← map_mul, ← map_add, ← map_add, hr2, map_zero]
    · change evalUnits (L := L) pts _ = 0
      simp only [map_sub, map_mul, map_pow, AlgHom.commutes, evalUnits_X, pts,
        Matrix.cons_val_zero, Matrix.cons_val_one, Units.coe_map, yQ, hy2, rwU,
        adjoinRootQuadUnits_fst_val, adjoinRootQuadUnits_snd_val]
      change inl _ - inl (algebraMap L (AdjoinRoot p) c₁) * inl (AdjoinRoot.root p) -
        inl (algebraMap L (AdjoinRoot p) c₀) = 0
      rw [← map_mul, ← map_sub, ← map_sub, show algebraMap L _ c₀ + algebraMap L _ c₁ *
        AdjoinRoot.root p - algebraMap L _ c₁ * AdjoinRoot.root p - algebraMap L _ c₀ = 0 by ring,
        map_zero]
  have hsurj : Function.Surjective (evalUnits (L := L) pts) := by
    have hA_hit : ∀ a : AdjoinRoot p, ∃ f : MvLaurent 2 L, evalUnits (L := L) pts f = inl a := by
      intro a; induction a using AdjoinRoot.induction_on with
      | ih f0 =>
        refine ⟨Polynomial.aeval (MvLaurent.X 0) f0, ?_⟩
        have hx0 : evalUnits (L := L) pts (MvLaurent.X 0) = inl (AdjoinRoot.root p) := by
          simp only [evalUnits_X, pts, Matrix.cons_val_zero, Units.coe_map,
            rwU, adjoinRootQuadUnits_fst_val]; rfl
        rw [← Polynomial.aeval_algHom_apply, hx0,
          Polynomial.aeval_algHom_apply inl _ f0, AdjoinRoot.aeval_eq]
    intro z; induction z using AdjoinRoot.induction_on with
    | ih g =>
      refine Polynomial.induction_on' g
        (fun g₁ g₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ ⟨f₁ + f₂, by rw [map_add, map_add, hf₁, hf₂]⟩)
        fun k a ↦ ?_
      obtain ⟨fa, hfa⟩ := hA_hit a
      exact ⟨fa * MvLaurent.X 1 ^ k, by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hfa, evalUnits_X,
          map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl⟩
  obtain ⟨hp_monic, hp_deg⟩ := monic_and_natDegree_quadratic α β
  let pbP : PowerBasis L (AdjoinRoot p) := AdjoinRoot.powerBasis' hp_monic
  let pbQ : PowerBasis (AdjoinRoot p) Q := AdjoinRoot.powerBasis' hq_monic
  have hQ_finrank : Module.finrank L Q = 4 := by
    rw [Module.finrank_eq_card_basis (pbP.basis.smulTower pbQ.basis), Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    have hdimP : pbP.dim = 2 := by rw [AdjoinRoot.powerBasis'_dim]; exact hp_deg
    have hdimQ : pbQ.dim = 2 := by rw [AdjoinRoot.powerBasis'_dim]; exact hq_deg
    rw [hdimP, hdimQ]
  have hge : 4 ≤ Module.finrank L (MvLaurent 2 L ⧸ J) := by
    have := finrank_ge_of_surjective_evalUnits pts hJ_ker hsurj; rwa [hQ_finrank] at this
  exact ⟨hfin, le_antisymm hle hge⟩

end QuotientTemplates

/-! ### Example 2.6 (`\label{ex:embedding}`) -/

section EmbeddingExample

/-- `embeddingSysF K` and `embeddingSysG K` generate the same Laurent ideal over any commutative
ring `K`. -/
theorem span_range_embeddingSysF_eq_span_range_embeddingSysG (K : Type*) [CommRing K] :
    Ideal.span (Set.range (embeddingSysF K)) = Ideal.span (Set.range (embeddingSysG K)) := by
  have h0 : embeddingSysG K 0 = embeddingSysF K 0 := by rw [embeddingSysG_zero, embeddingSysF_zero]
  have h1 : embeddingSysG K 1 = MvLaurent.X 1 * embeddingSysF K 1 := by
    simp only [embeddingSysG_one, embeddingSysF_one, monomial_fin2_20, monomial_fin2_02,
      monomial_fin2_00, monomial_fin2_21, monomial_fin2_03, monomial_fin2_01, map_one, one_mul]
    ring
  have h1' : embeddingSysF K 1 = MvLaurent.XInv 1 * embeddingSysG K 1 := by
    rw [h1, ← mul_assoc, MvLaurent.XInv_mul_X, one_mul]
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Ideal.subset_span ⟨0, h0⟩
    · change embeddingSysF K 1 ∈ _; rw [h1']
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Ideal.subset_span ⟨0, h0.symm⟩
    · change embeddingSysG K 1 ∈ _; rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)

/-- Explicit simplified generating set `{x₁ - 1, x₂² + 2}` of `⟨embeddingSysF K⟩`. -/
theorem span_range_embeddingSysF_eq (K : Type*) [CommRing K] :
    Ideal.span (Set.range (embeddingSysF K)) =
      Ideal.span {MvLaurent.X 0 - 1, MvLaurent.X 1 ^ 2 + MvLaurent.monomial 0 2} := by
  have h2 : MvLaurent.monomial (0 : Fin 2 → ℤ) (2 : K) = 2 := by
    rw [← MvLaurent.algebraMap_eq_monomial_zero, map_ofNat]
  have hF0 : embeddingSysF K 0 = (MvLaurent.X 0 + 2) * (MvLaurent.X 0 - 1) +
      (MvLaurent.X 1 ^ 2 + MvLaurent.monomial 0 2) := by
    simp only [embeddingSysF_zero, monomial_fin2_20, monomial_fin2_02, monomial_fin2_10,
      map_one, one_mul, h2]; ring
  have hF1 : embeddingSysF K 1 = (MvLaurent.X 0 + 1) * (MvLaurent.X 0 - 1) +
      (MvLaurent.X 1 ^ 2 + MvLaurent.monomial 0 2) := by
    simp only [embeddingSysF_one, monomial_fin2_20, monomial_fin2_02, monomial_fin2_00,
      map_one, one_mul, h2]; ring
  have hX0 : MvLaurent.X 0 - 1 = embeddingSysF K 0 - embeddingSysF K 1 := by
    simp only [embeddingSysF_zero, embeddingSysF_one, monomial_fin2_20, monomial_fin2_02,
      monomial_fin2_10, monomial_fin2_00, map_one, one_mul]; ring
  have hX1 : MvLaurent.X 1 ^ 2 + MvLaurent.monomial 0 2 =
      embeddingSysF K 1 - (MvLaurent.X 0 + 1) * (embeddingSysF K 0 - embeddingSysF K 1) := by
    rw [← hX0, hF1]; ring
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · change embeddingSysF K 0 ∈ _; rw [hF0]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
    · change embeddingSysF K 1 ∈ _; rw [hF1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]; rintro f (rfl | rfl)
    · rw [hX0]; exact Ideal.sub_mem _ (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
    · rw [hX1]; exact Ideal.sub_mem _ (Ideal.subset_span ⟨1, rfl⟩)
        (Ideal.mul_mem_left _ _
          (Ideal.sub_mem _ (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)))

private lemma finrank_embeddingSysF {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    FiniteDimensional K (MvLaurent 2 K ⧸ Ideal.span (Set.range (embeddingSysF K))) ∧
    Module.finrank K (MvLaurent 2 K ⧸ Ideal.span (Set.range (embeddingSysF K))) = 2 := by
  refine finrank_mvLaurent2_eq_two_of_linear_quad _ 1 (-2) one_ne_zero (neg_ne_zero.mpr h2) ?_
  rw [span_range_embeddingSysF_eq K, map_one, map_neg, MvLaurent.algebraMap_eq_monomial_zero,
    sub_neg_eq_add]

/-- Over any field `K` with `2 ≠ 0`, `⟨embeddingSysF K⟩` is a complete intersection of
codimension `2`. -/
theorem isCompleteIntersection_embeddingSysF {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsCompleteIntersection 2 (Ideal.span (Set.range (embeddingSysF K))) := by
  obtain ⟨hfin, hfr⟩ := finrank_embeddingSysF h2
  have ⟨hne, hdim⟩ := ringKrullDim_eq_zero_of_finiteDimensional_of_finrank_pos
    (I := Ideal.span (Set.range (embeddingSysF K))) (by omega)
  exact (isCompleteIntersection_iff 2 _).mpr
    ⟨le_rfl, hne, by simpa using hdim, ⟨embeddingSysF K, rfl⟩⟩

/-- Over any field `K` with `2 ≠ 0`, the ideal root count `idealRootCount ⟨embeddingSysF K⟩`
equals `2`. -/
theorem idealRootCount_embeddingSysF {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    idealRootCount (Ideal.span (Set.range (embeddingSysF K))) = 2 := by
  obtain ⟨hfin, hfr⟩ := finrank_embeddingSysF h2
  rw [idealRootCount_eq_finrank_of_finiteDimensional, hfr]; rfl

private lemma range_embeddingSuppF_eq (K : Type*) [Field K] :
    Set.range embeddingSuppF = (systemSupport (embeddingSysF K) : Set (Fin 2 → ℤ)) := by
  ext α; simp only [Set.mem_range, Finset.mem_coe, mem_systemSupport, Finsupp.mem_support_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · subst hj; fin_cases j
    · exact ⟨0, by simp [embeddingSysF_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [embeddingSysF_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [embeddingSysF_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by simp [embeddingSysF_one, AddMonoidAlgebra.coeff_add]⟩
  · fin_cases i
    · change ((embeddingSysF K 0).coeff) α ≠ 0 at hi
      simp only [embeddingSysF_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h0 : (![2, 0] : Fin 2 → ℤ) = α; · exact ⟨0, by simp [h0]⟩
      by_cases h1 : (![0, 2] : Fin 2 → ℤ) = α; · exact ⟨1, by simp [h1]⟩
      by_cases h2 : (![1, 0] : Fin 2 → ℤ) = α; · exact ⟨2, by simp [h2]⟩
      simp [h0, h1, h2] at hi
    · change ((embeddingSysF K 1).coeff) α ≠ 0 at hi
      simp only [embeddingSysF_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h0 : (![2, 0] : Fin 2 → ℤ) = α; · exact ⟨0, by simp [h0]⟩
      by_cases h1 : (![0, 2] : Fin 2 → ℤ) = α; · exact ⟨1, by simp [h1]⟩
      by_cases h3 : (![0, 0] : Fin 2 → ℤ) = α; · exact ⟨3, by simp [h3]⟩
      simp [h0, h1, h3] at hi

private lemma range_embeddingSuppG_eq (K : Type*) [Field K] :
    Set.range embeddingSuppG = (systemSupport (embeddingSysG K) : Set (Fin 2 → ℤ)) := by
  ext α; simp only [Set.mem_range, Finset.mem_coe, mem_systemSupport, Finsupp.mem_support_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · subst hj; fin_cases j
    · exact ⟨0, by simp [embeddingSysG_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [embeddingSysG_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨0, by simp [embeddingSysG_zero, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by simp [embeddingSysG_one, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by simp [embeddingSysG_one, AddMonoidAlgebra.coeff_add]⟩
    · exact ⟨1, by simp [embeddingSysG_one, AddMonoidAlgebra.coeff_add]⟩
  · fin_cases i
    · change ((embeddingSysG K 0).coeff) α ≠ 0 at hi
      simp only [embeddingSysG_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h0 : (![2, 0] : Fin 2 → ℤ) = α; · exact ⟨0, by simp [h0]⟩
      by_cases h1 : (![0, 2] : Fin 2 → ℤ) = α; · exact ⟨1, by simp [h1]⟩
      by_cases h2 : (![1, 0] : Fin 2 → ℤ) = α; · exact ⟨2, by simp [h2]⟩
      simp [h0, h1, h2] at hi
    · change ((embeddingSysG K 1).coeff) α ≠ 0 at hi
      simp only [embeddingSysG_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvLaurent.coeff_monomial] at hi
      by_cases h3 : (![2, 1] : Fin 2 → ℤ) = α; · exact ⟨3, by simp [h3]⟩
      by_cases h4 : (![0, 3] : Fin 2 → ℤ) = α; · exact ⟨4, by simp [h4]⟩
      by_cases h5 : (![0, 1] : Fin 2 → ℤ) = α; · exact ⟨5, by simp [h5]⟩
      simp [h3, h4, h5] at hi

/-- Over any field `K`, the minimal vertical family of `embeddingSysF K` has generic root count
`2`. -/
theorem genericRootCount_minimalVerticalIdeal_embeddingSysF (K : Type*) [Field K] :
    genericRootCount (minimalVerticalIdeal (embeddingSysF K)) = 2 := by
  rw [genericRootCount_minimalVerticalIdeal_eq_verticalIdeal (embeddingSysF K) embeddingSuppF
    injective_embeddingSuppF (range_embeddingSuppF_eq K)]
  let cF := macaulayMatrix embeddingSuppF (embeddingSysF K)
  let Ka := FractionRing (MvPolynomial (Fin 4) K)
  let a : Fin 4 → Ka := fun j ↦ algebraMap (MvPolynomial (Fin 4) K) Ka (MvPolynomial.X j)
  let J : Ideal (MvLaurent 2 Ka) := idealGenericSpecialize (verticalIdeal embeddingSuppF cF)
  have ha_ne : ∀ j : Fin 4, a j ≠ 0 := fun j ↦
    algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero (MvPolynomial.X j) (fun _ ↦ 1) (by simp)
  have ha1 := ha_ne 1; have ha2 := ha_ne 2; have ha3 := ha_ne 3
  let f₀ : MvLaurent 2 Ka := algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
    algebraMap Ka _ (a 1) * MvLaurent.X 1 ^ 2 + algebraMap Ka _ (a 2) * MvLaurent.X 0
  let f₁ : MvLaurent 2 Ka := algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
    algebraMap Ka _ (a 1) * MvLaurent.X 1 ^ 2 + algebraMap Ka _ (a 3)
  have hgen0 : genericSpecialize (verticalSystem embeddingSuppF cF 0) = f₀ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_four]
    have hc0 : cF 0 0 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc1 : cF 0 1 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc2 : cF 0 2 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc3 : cF 0 3 = 0 := by simp [cF, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, embeddingSuppF_zero, embeddingSuppF_one, embeddingSuppF_two,
      embeddingSuppF_three, map_one, one_mul, map_zero, zero_mul, MvLaurent.monomial_zero,
      add_zero, monomial_fin2_20, monomial_fin2_02, monomial_fin2_10]; rfl
  have hgen1 : genericSpecialize (verticalSystem embeddingSuppF cF 1) = f₁ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_four]
    have hc0 : cF 1 0 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc1 : cF 1 1 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc2 : cF 1 2 = 0 := by simp [cF, AddMonoidAlgebra.coeff_add]
    have hc3 : cF 1 3 = 1 := by simp [cF, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, embeddingSuppF_zero, embeddingSuppF_one, embeddingSuppF_two,
      embeddingSuppF_three, map_one, one_mul, map_zero, zero_mul, MvLaurent.monomial_zero,
      add_zero, monomial_fin2_20, monomial_fin2_02, monomial_fin2_00]; rfl
  have hJ_span : J = Ideal.span {f₀, f₁} := by
    change idealGenericSpecialize (verticalIdeal embeddingSuppF cF) = _
    rw [verticalIdeal_def, idealGenericSpecialize_span, ← Set.range_comp, range_fin_two]
    dsimp only [Function.comp_apply]; rw [hgen0, hgen1]
  let c : Ka := a 3 / a 2
  let w : Ka := -(a 3 * (a 0 * a 3 + a 2 ^ 2)) / (a 1 * a 2 ^ 2)
  have hw_num_ne : a 3 * (a 0 * a 3 + a 2 ^ 2) ≠ 0 := by
    have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
      (MvPolynomial.X 3 * (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 2 ^ 2))
      (![0, 1, 1, 1] : Fin 4 → K) (by simp)
    simpa [a, map_mul, map_add, map_pow] using h1
  have hw_ne : w ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hw_num_ne) (mul_ne_zero ha1 (pow_ne_zero 2 ha2))
  let h₁ : MvLaurent 2 Ka := MvLaurent.X 0 - algebraMap Ka _ c
  let h₂ : MvLaurent 2 Ka := MvLaurent.X 1 ^ 2 - algebraMap Ka _ w
  have hh₁_eq : h₁ = algebraMap Ka _ (a 2)⁻¹ * (f₀ - f₁) := by
    have ha2c : (a 2)⁻¹ * a 2 = 1 := inv_mul_cancel₀ ha2
    have ha3c : (a 2)⁻¹ * a 3 = c := by dsimp only [c]; ring
    dsimp only [h₁, f₀, f₁]
    calc MvLaurent.X 0 - algebraMap Ka (MvLaurent 2 Ka) c
        = algebraMap Ka _ ((a 2)⁻¹ * a 2) * MvLaurent.X 0 - algebraMap Ka _ ((a 2)⁻¹ * a 3) := by
          rw [ha2c, ha3c, map_one, one_mul]
      _ = _ := by simp only [map_mul]; ring
  have hh₂_eq : h₂ = algebraMap Ka _ (a 1)⁻¹ *
      (f₁ - algebraMap Ka _ (a 0) * (MvLaurent.X 0 + algebraMap Ka _ c) * h₁) := by
    have h1a : (a 1)⁻¹ * a 1 = 1 := inv_mul_cancel₀ ha1
    have hwa : (a 1)⁻¹ * (a 0 * c ^ 2 + a 3) = -w := by dsimp only [w, c]; field_simp [ha1, ha2]
    dsimp only [h₂, h₁, f₁]
    calc MvLaurent.X 1 ^ 2 - algebraMap Ka (MvLaurent 2 Ka) w
        = algebraMap Ka _ ((a 1)⁻¹ * a 1) * MvLaurent.X 1 ^ 2 +
          algebraMap Ka _ ((a 1)⁻¹ * (a 0 * c ^ 2 + a 3)) := by
          rw [h1a, hwa, map_one, one_mul, map_neg, sub_eq_add_neg]
      _ = _ := by simp only [map_add, map_mul, map_pow]; ring
  have hf₁_eq : f₁ = algebraMap Ka _ (a 0) * (MvLaurent.X 0 + algebraMap Ka _ c) * h₁ +
      algebraMap Ka _ (a 1) * h₂ := by
    have hcoeff : a 0 * c ^ 2 + a 1 * w = -a 3 := by
      dsimp only [w, c]; field_simp [ha1, ha2]; ring
    dsimp only [f₁, h₁, h₂]
    calc algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (a 1) * MvLaurent.X 1 ^ 2 + algebraMap Ka _ (a 3)
        = algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 + algebraMap Ka _ (a 1) * MvLaurent.X 1 ^ 2 -
          algebraMap Ka _ (a 0 * c ^ 2 + a 1 * w) := by rw [hcoeff, map_neg, sub_neg_eq_add]
      _ = _ := by simp only [map_add, map_mul, map_pow]; ring
  have hf₀_eq : f₀ = f₁ + algebraMap Ka _ (a 2) * h₁ := by
    have h2c : a 2 * c = a 3 := mul_div_cancel₀ _ ha2
    dsimp only [f₀, f₁, h₁]
    calc algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (a 1) * MvLaurent.X 1 ^ 2 + algebraMap Ka _ (a 2) * MvLaurent.X 0
        = algebraMap Ka _ (a 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Ka _ (a 1) * MvLaurent.X 1 ^ 2 + algebraMap Ka _ (a 2 * c) +
          algebraMap Ka _ (a 2) * (MvLaurent.X 0 - algebraMap Ka _ c) := by
          simp only [map_mul]; ring
      _ = _ := by rw [h2c]
  have hJ_eq : J = Ideal.span {h₁, h₂} := by
    rw [hJ_span]; apply le_antisymm <;> rw [Ideal.span_le]
    · have hm1 : h₁ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      have hm2 : h₂ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      have hmf₁ : f₁ ∈ Ideal.span {h₁, h₂} := by
        rw [hf₁_eq]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm1)
          (Ideal.mul_mem_left _ _ hm2)
      rintro g (rfl | rfl)
      · rw [hf₀_eq]; exact Ideal.add_mem _ hmf₁ (Ideal.mul_mem_left _ _ hm1)
      · exact hmf₁
    · have hf0m : f₀ ∈ Ideal.span {f₀, f₁} := Ideal.subset_span (by simp)
      have hf1m : f₁ ∈ Ideal.span {f₀, f₁} := Ideal.subset_span (by simp)
      have hh1m : h₁ ∈ Ideal.span {f₀, f₁} := by
        rw [hh₁_eq]; exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hf0m hf1m)
      rintro g (rfl | rfl)
      · exact hh1m
      · rw [hh₂_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hf1m (Ideal.mul_mem_left _ _ hh1m))
  obtain ⟨hfin, hfr⟩ := finrank_mvLaurent2_eq_two_of_linear_quad J c w
    (div_ne_zero ha3 ha2) hw_ne hJ_eq
  rw [genericRootCount_eq_finrank_of_finiteDimensional, hfr]; rfl

/-- Over any field `K`, the minimal vertical family of `embeddingSysG K` has generic root count
`4`. -/
theorem genericRootCount_minimalVerticalIdeal_embeddingSysG (K : Type*) [Field K] :
    genericRootCount (minimalVerticalIdeal (embeddingSysG K)) = 4 := by
  rw [genericRootCount_minimalVerticalIdeal_eq_verticalIdeal (embeddingSysG K) embeddingSuppG
    injective_embeddingSuppG (range_embeddingSuppG_eq K)]
  let cG := macaulayMatrix embeddingSuppG (embeddingSysG K)
  let Kb := FractionRing (MvPolynomial (Fin 6) K)
  let b : Fin 6 → Kb := fun j ↦ algebraMap (MvPolynomial (Fin 6) K) Kb (MvPolynomial.X j)
  let J : Ideal (MvLaurent 2 Kb) := idealGenericSpecialize (verticalIdeal embeddingSuppG cG)
  let g₀ : MvLaurent 2 Kb := algebraMap Kb _ (b 0) * MvLaurent.X 0 ^ 2 +
    algebraMap Kb _ (b 1) * MvLaurent.X 1 ^ 2 + algebraMap Kb _ (b 2) * MvLaurent.X 0
  let g₁ : MvLaurent 2 Kb := algebraMap Kb _ (b 3) * MvLaurent.X 0 ^ 2 * MvLaurent.X 1 +
    algebraMap Kb _ (b 4) * MvLaurent.X 1 ^ 3 + algebraMap Kb _ (b 5) * MvLaurent.X 1
  have hgen0 : genericSpecialize (verticalSystem embeddingSuppG cG 0) = g₀ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_six]
    have hc0 : cG 0 0 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc1 : cG 0 1 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc2 : cG 0 2 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc3 : cG 0 3 = 0 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc4 : cG 0 4 = 0 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc5 : cG 0 5 = 0 := by simp [cG, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, embeddingSuppG_zero, embeddingSuppG_one,
      embeddingSuppG_two, embeddingSuppG_three, embeddingSuppG_four, embeddingSuppG_five,
      map_one, one_mul, map_zero, zero_mul, MvLaurent.monomial_zero, add_zero,
      monomial_fin2_20, monomial_fin2_02, monomial_fin2_10]; rfl
  have hgen1 : genericSpecialize (verticalSystem embeddingSuppG cG 1) = g₁ := by
    rw [genericSpecialize_verticalSystem, Fin.sum_univ_six]
    have hc0 : cG 1 0 = 0 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc1 : cG 1 1 = 0 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc2 : cG 1 2 = 0 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc3 : cG 1 3 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc4 : cG 1 4 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    have hc5 : cG 1 5 = 1 := by simp [cG, AddMonoidAlgebra.coeff_add]
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, embeddingSuppG_zero, embeddingSuppG_one,
      embeddingSuppG_two, embeddingSuppG_three, embeddingSuppG_four, embeddingSuppG_five,
      map_one, one_mul, map_zero, zero_mul, MvLaurent.monomial_zero, zero_add,
      monomial_fin2_21, monomial_fin2_03, monomial_fin2_01]; rfl
  have hJ_span : J = Ideal.span {g₀, g₁} := by
    change idealGenericSpecialize (verticalIdeal embeddingSuppG cG) = _
    rw [verticalIdeal_def, idealGenericSpecialize_span, ← Set.range_comp, range_fin_two]
    dsimp only [Function.comp_apply]; rw [hgen0, hgen1]
  let g₁' : MvLaurent 2 Kb := algebraMap Kb _ (b 3) * MvLaurent.X 0 ^ 2 +
    algebraMap Kb _ (b 4) * MvLaurent.X 1 ^ 2 + algebraMap Kb _ (b 5)
  have hg₁_mul : g₁ = MvLaurent.X 1 * g₁' := by dsimp only [g₁, g₁']; ring
  have hg₁'_mul : g₁' = MvLaurent.XInv 1 * g₁ := by
    rw [hg₁_mul, ← mul_assoc, MvLaurent.XInv_mul_X, one_mul]
  let D : Kb := b 0 * b 4 - b 1 * b 3
  have hD_ne : D ≠ 0 := by
    have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
      (MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3)
      (![1, 0, 0, 0, 1, 0] : Fin 6 → K) (by simp)
    simpa [D, b, map_sub, map_mul] using h1
  let α : Kb := b 2 * b 4 / D; let β : Kb := -(b 1 * b 5) / D
  let c₀ : Kb := -(b 0 * b 5) / D; let c₁ : Kb := b 2 * b 3 / D
  have hβ_ne : β ≠ 0 := by
    have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
      (MvPolynomial.X 1 * MvPolynomial.X 5) (![0, 1, 0, 0, 0, 1] : Fin 6 → K) (by simp)
    rw [map_mul] at h1; exact div_ne_zero (neg_ne_zero.mpr h1) hD_ne
  have hN_ne : c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β ≠ 0 := by
    have hN_mul : (c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β) * D ^ 3 =
        b 5 * (b 0 ^ 2 * b 5 + b 2 ^ 2 * b 3) * D := by
      have hexp : (c₀ ^ 2 - c₀ * c₁ * α + c₁ ^ 2 * β) * D ^ 3 =
          (c₀ * D) ^ 2 * D - (c₀ * D) * (c₁ * D) * (α * D) + (c₁ * D) ^ 2 * (β * D) := by ring
      rw [hexp, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne,
        div_mul_cancel₀ _ hD_ne]; dsimp only [D]; ring
    intro h0; rw [h0, zero_mul] at hN_mul
    have hnum_ne : b 5 * (b 0 ^ 2 * b 5 + b 2 ^ 2 * b 3) ≠ 0 := by
      have h1 := algebraMap_mvPolynomial_ne_zero_of_eval_ne_zero
        (MvPolynomial.X 5 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 5 +
          MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3)) (![1, 0, 0, 0, 0, 1] : Fin 6 → K) (by simp)
      simpa [b, map_mul, map_add, map_pow] using h1
    exact mul_ne_zero hnum_ne hD_ne hN_mul.symm
  let h₁ : MvLaurent 2 Kb :=
    MvLaurent.X 0 ^ 2 + algebraMap Kb _ α * MvLaurent.X 0 + algebraMap Kb _ β
  let h₂ : MvLaurent 2 Kb :=
    MvLaurent.X 1 ^ 2 - algebraMap Kb _ c₁ * MvLaurent.X 0 - algebraMap Kb _ c₀
  have hDh₁ : algebraMap Kb _ D * h₁ =
      algebraMap Kb _ (b 4) * g₀ - algebraMap Kb _ (b 1) * g₁' := by
    dsimp only [h₁, g₀, g₁']
    calc algebraMap Kb _ D *
          (MvLaurent.X 0 ^ 2 + algebraMap Kb _ α * MvLaurent.X 0 + algebraMap Kb _ β)
        = algebraMap Kb _ (b 0 * b 4 - b 1 * b 3) * MvLaurent.X 0 ^ 2 +
          algebraMap Kb _ (D * α) * MvLaurent.X 0 + algebraMap Kb _ (D * β) := by
          simp only [map_mul]; ring
      _ = _ := by
        rw [mul_div_cancel₀ _ hD_ne, mul_div_cancel₀ _ hD_ne]
        simp only [map_sub, map_neg, map_mul]; ring
  have hDh₂ : algebraMap Kb _ D * h₂ =
      algebraMap Kb _ (b 0) * g₁' - algebraMap Kb _ (b 3) * g₀ := by
    dsimp only [h₂, g₀, g₁']
    calc algebraMap Kb _ D *
          (MvLaurent.X 1 ^ 2 - algebraMap Kb _ c₁ * MvLaurent.X 0 - algebraMap Kb _ c₀)
        = algebraMap Kb _ (b 0 * b 4 - b 1 * b 3) * MvLaurent.X 1 ^ 2 -
          algebraMap Kb _ (D * c₁) * MvLaurent.X 0 - algebraMap Kb _ (D * c₀) := by
          simp only [map_mul]; ring
      _ = _ := by
        rw [mul_div_cancel₀ _ hD_ne, mul_div_cancel₀ _ hD_ne]
        simp only [map_sub, map_neg, map_mul]; ring
  have hh₁_eq : h₁ = algebraMap Kb _ D⁻¹ *
      (algebraMap Kb _ (b 4) * g₀ - algebraMap Kb _ (b 1) * g₁') := by
    rw [← hDh₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul]
  have hh₂_eq : h₂ = algebraMap Kb _ D⁻¹ *
      (algebraMap Kb _ (b 0) * g₁' - algebraMap Kb _ (b 3) * g₀) := by
    rw [← hDh₂, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul]
  have hg₀_eq : g₀ = algebraMap Kb _ (b 0) * h₁ + algebraMap Kb _ (b 1) * h₂ := by
    have hc1 : b 0 * α - b 1 * c₁ = b 2 := mul_right_cancel₀ hD_ne <| by
      calc (b 0 * α - b 1 * c₁) * D = b 0 * (α * D) - b 1 * (c₁ * D) := by ring
        _ = b 2 * D := by rw [div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]; dsimp [D]; ring
    have hc0 : b 0 * β - b 1 * c₀ = 0 := mul_right_cancel₀ hD_ne <| by
      calc (b 0 * β - b 1 * c₀) * D = b 0 * (β * D) - b 1 * (c₀ * D) := by ring
        _ = 0 * D := by rw [div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]; ring
    dsimp only [g₀, h₁, h₂]
    calc algebraMap Kb _ (b 0) * MvLaurent.X 0 ^ 2 +
          algebraMap Kb _ (b 1) * MvLaurent.X 1 ^ 2 + algebraMap Kb _ (b 2) * MvLaurent.X 0
        = algebraMap Kb _ (b 0) * MvLaurent.X 0 ^ 2 + algebraMap Kb _ (b 1) * MvLaurent.X 1 ^ 2 +
          algebraMap Kb _ (b 0 * α - b 1 * c₁) * MvLaurent.X 0 +
          algebraMap Kb _ (b 0 * β - b 1 * c₀) := by rw [hc1, hc0, map_zero, add_zero]
      _ = _ := by simp only [map_sub, map_mul]; ring
  have hg₁'_eq : g₁' = algebraMap Kb _ (b 3) * h₁ + algebraMap Kb _ (b 4) * h₂ := by
    have hc1 : b 3 * α - b 4 * c₁ = 0 := mul_right_cancel₀ hD_ne <| by
      calc (b 3 * α - b 4 * c₁) * D = b 3 * (α * D) - b 4 * (c₁ * D) := by ring
        _ = 0 * D := by rw [div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]; ring
    have hc0 : b 3 * β - b 4 * c₀ = b 5 := mul_right_cancel₀ hD_ne <| by
      calc (b 3 * β - b 4 * c₀) * D = b 3 * (β * D) - b 4 * (c₀ * D) := by ring
        _ = b 5 * D := by rw [div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]; dsimp [D]; ring
    dsimp only [g₁', h₁, h₂]
    calc algebraMap Kb _ (b 3) * MvLaurent.X 0 ^ 2 +
          algebraMap Kb _ (b 4) * MvLaurent.X 1 ^ 2 + algebraMap Kb _ (b 5)
        = algebraMap Kb _ (b 3) * MvLaurent.X 0 ^ 2 + algebraMap Kb _ (b 4) * MvLaurent.X 1 ^ 2 +
          algebraMap Kb _ (b 3 * α - b 4 * c₁) * MvLaurent.X 0 +
          algebraMap Kb _ (b 3 * β - b 4 * c₀) := by rw [hc1, hc0, map_zero, zero_mul, add_zero]
      _ = _ := by simp only [map_sub, map_mul]; ring
  have hJ_eq : J = Ideal.span {h₁, h₂} := by
    rw [hJ_span]; apply le_antisymm <;> rw [Ideal.span_le]
    · have hm1 : h₁ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      have hm2 : h₂ ∈ Ideal.span {h₁, h₂} := Ideal.subset_span (by simp)
      rintro g (rfl | rfl)
      · rw [hg₀_eq]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm1)
          (Ideal.mul_mem_left _ _ hm2)
      · rw [hg₁_mul, hg₁'_eq]; exact Ideal.mul_mem_left _ _
          (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm1) (Ideal.mul_mem_left _ _ hm2))
    · have hg0m : g₀ ∈ Ideal.span {g₀, g₁} := Ideal.subset_span (by simp)
      have hg1'm : g₁' ∈ Ideal.span {g₀, g₁} := by
        rw [hg₁'_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      rintro g (rfl | rfl)
      · rw [hh₁_eq]; exact Ideal.mul_mem_left _ _
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg0m) (Ideal.mul_mem_left _ _ hg1'm))
      · rw [hh₂_eq]; exact Ideal.mul_mem_left _ _
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg1'm) (Ideal.mul_mem_left _ _ hg0m))
  obtain ⟨hfin, hfr⟩ := finrank_mvLaurent2_eq_four_of_biquad J α β c₀ c₁ hβ_ne hN_ne hJ_eq
  rw [genericRootCount_eq_finrank_of_finiteDimensional, hfr]; rfl

/-- Over any field `K` with `2 ≠ 0`, `embeddingSysF K` and `embeddingSysG K` generate the same
complete intersection ideal of root count `2`, while their minimal vertical families have generic
root counts `2 < 4` (with `genericDim = 0` and `genericDegree = 2` for `embeddingSysF K`). -/
theorem embeddingExample_rootCounts {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Ideal.span (Set.range (embeddingSysF K)) = Ideal.span (Set.range (embeddingSysG K)) ∧
    idealRootCount (Ideal.span (Set.range (embeddingSysF K))) = 2 ∧
    genericRootCount (minimalVerticalIdeal (embeddingSysF K)) = 2 ∧
    genericRootCount (minimalVerticalIdeal (embeddingSysG K)) = 4 ∧
    genericRootCount (minimalVerticalIdeal (embeddingSysF K)) <
      genericRootCount (minimalVerticalIdeal (embeddingSysG K)) ∧
    genericDim (minimalVerticalIdeal (embeddingSysF K)) = 0 ∧
    genericDegree (minimalVerticalIdeal (embeddingSysF K)) = 2 := by
  have hF := genericRootCount_minimalVerticalIdeal_embeddingSysF K
  have hG := genericRootCount_minimalVerticalIdeal_embeddingSysG K
  have hdim : genericDim (minimalVerticalIdeal (embeddingSysF K)) = 0 := by
    simpa using genericDim_minimalVerticalIdeal_eq (isCompleteIntersection_embeddingSysF h2)
  have hdeg : genericDegree (minimalVerticalIdeal (embeddingSysF K)) = 2 := by
    rw [genericDegree_eq_genericRootCount_of_genericDim_eq_zero hdim, hF]
  refine ⟨span_range_embeddingSysF_eq_span_range_embeddingSysG K,
    idealRootCount_embeddingSysF h2, hF, hG, ?_, hdim, hdeg⟩
  rw [hF, hG]; decide

/-- Comparison of root counts, generic dimension, and generic degree for `embeddingSysF ℂ` and
`embeddingSysG ℂ` over `ℂ`. -/
theorem embeddingExample_complex :
    Ideal.span (Set.range (embeddingSysF ℂ)) = Ideal.span (Set.range (embeddingSysG ℂ)) ∧
    idealRootCount (Ideal.span (Set.range (embeddingSysF ℂ))) = 2 ∧
    genericRootCount (minimalVerticalIdeal (embeddingSysF ℂ)) = 2 ∧
    genericRootCount (minimalVerticalIdeal (embeddingSysG ℂ)) = 4 ∧
    genericRootCount (minimalVerticalIdeal (embeddingSysF ℂ)) <
      genericRootCount (minimalVerticalIdeal (embeddingSysG ℂ)) ∧
    genericDim (minimalVerticalIdeal (embeddingSysF ℂ)) = 0 ∧
    genericDegree (minimalVerticalIdeal (embeddingSysF ℂ)) = 2 :=
  embeddingExample_rootCounts (by norm_num : (2 : ℂ) ≠ 0)

end EmbeddingExample

end Papers.arxiv_2501_00156
