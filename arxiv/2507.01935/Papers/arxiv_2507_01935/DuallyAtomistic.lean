module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.FrattiniTheory
public import Papers.arxiv_2507_01935.AlmostAbelian

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dually Atomistic Evolution Algebras

Formalization of the main classification theorems of Section 5 (`rem_dually_atomistic_nec`,
`prop:dually_tk`, and `th:aa_dually`) of Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini
theory for evolution algebras*, `arXiv:2507.01935v1`, together with the sharp abelian-case
clarification, counterexample, and unconditional non-vacuity witnesses over `ℚ`. All results are
proved under standard Lean axioms.

## Main declarations

- **Necessary conditions (`rem_dually_atomistic_nec`)**: for a finite-dimensional dually atomistic
  evolution algebra `A`, `bnil(A) = ann(A)`, and if `snil(A)²` is an ideal then
  `snil(A) = Asoc₁(A)`.
- **Model algebras `ℰ_2(1, -1)` and `ℰ_{n,1}`**: `isDuallyAtomistic_tk2`, `isAlmostAbelian_tk2`,
  `isAlmostBasicAbelian_en1`, `isAlmostAbelian_en1`, `en1_not_equiv_en1_of_ne`.
- **Abelian counterexample to the literal statements**:
  `prop_dually_tk_th_aa_dually_abelian_counterexample`.
- **Repaired Proposition `prop:dually_tk`**: `prop_dually_tk` (non-abelian form) and
  `prop_dually_tk_full` (full characterization including abelian algebras).
- **Repaired Theorem `th:aa_dually`**: `th_aa_dually` (non-abelian form) and `th_aa_dually_full`
  (full trichotomy).
- **Unconditional joint-hypothesis witnesses over `ℚ`**: `nonvacuity_tk2_rat`,
  `nonvacuity_en1_rat`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  - Remark (L738–740): `rem_dually_atomistic_nec`.
  -  (L819–831): `isDuallyAtomistic_tk2`,
    `prop_dually_tk_th_aa_dually_abelian_counterexample`, `prop_dually_tk`, `prop_dually_tk_full`.
  -  (L744–750, L832–834): `isAlmostAbelian_tk2`, `isAlmostAbelian_en1`,
    `en1_not_equiv_en1_of_ne`, `th_aa_dually`, `th_aa_dually_full`.

## Formalization Notes

- Section 5 (`frattini_evolution.tex:737`) notes upfront that abelian evolution algebras are
  dually atomistic, and the literal statements of Proposition `prop:dually_tk` (L819–821) and
  Theorem `th:aa_dually` (L744–750) omit the non-abelian hypothesis on the
  `supp(snil(E)) = supp(E)` branch. Because every abelian evolution algebra satisfies
  `snil(E) = E` (hence `supp(snil(E)) = supp(E)`) and is dually atomistic,
  `prop_dually_tk_th_aa_dually_abelian_counterexample` exhibits
  `OfMatrix (0 : Matrix (Fin 2) (Fin 2) K)` as a counterexample to the literal statements, while
  `prop_dually_tk`, `prop_dually_tk_full`, `th_aa_dually`, and `th_aa_dually_full` establish the
  sharp repaired equivalences and classifications.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Auxiliary lemmas and Remark L738 (`rem_dually_atomistic_nec`) -/

section NecessaryConditions

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma isPhiFree_of_isDuallyAtomistic (hd : IsDuallyAtomistic K A) : IsPhiFree K A := by
  by_cases hnt : Nontrivial A
  · exact @IsDuallyAtomistic.isPhiFree _ _ _ _ _ _ _ hnt hd
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact IsAbelian.isPhiFree ((isAbelian_iff_mul_eq_zero K A).mpr fun _ _ ↦ Subsingleton.elim _ _)

private lemma isDuallyAtomistic_of_surjective {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (f : A →ₙₐ[K] B) (hf : Function.Surjective f)
    (hd : IsDuallyAtomistic K A) : IsDuallyAtomistic K B := by
  let g : (A ⧸ Ideal.ker f) →ₙₐ[K] B := (Ideal.ker f).liftQ f le_rfl
  have hg_bij : Function.Bijective g := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := (Ideal.ker f).mkQ_surjective q₁
      obtain ⟨x₂, rfl⟩ := (Ideal.ker f).mkQ_surjective q₂
      have hfx : f x₁ = f x₂ := by
        simpa only [g, Ideal.liftQ_mkQ] using hq
      have hdiff : x₁ - x₂ ∈ Ideal.ker f := by
        rw [Ideal.mem_ker, map_sub, hfx, sub_self]
      have h0 : (Ideal.ker f).mkQ (x₁ - x₂) = 0 := Ideal.mkQ_eq_zero_iff.mpr hdiff
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    · obtain ⟨a, rfl⟩ := hf b
      exact ⟨(Ideal.ker f).mkQ a, Ideal.liftQ_mkQ (Ideal.ker f) f le_rfl a⟩
  let e : (A ⧸ Ideal.ker f) ≃ₙₐ[K] B :=
    { Equiv.ofBijective g hg_bij with
      map_mul' := g.map_mul'
      map_add' := g.map_add'
      map_smul' := g.map_smul' }
  exact (isDuallyAtomistic_congr e).mp (hd.quotient (Ideal.ker f))

/-- Necessary conditions for a finite-dimensional dually atomistic evolution algebra `A`:
since `A` is `φ`-free, `bnil(A) = ann(A)`, and if `snil(A)²` is a two-sided ideal then
`snil(A) = Asoc₁(A)`. -/
theorem rem_dually_atomistic_nec [FiniteDimensional K A] (hEvo : IsEvolutionAlgebra K A)
    (hd : IsDuallyAtomistic K A) :
    basicNilradical K A = annihilatorIdeal K A ∧
      (IsTwoSidedIdealSubmodule K
          (mulSubmodule K (supersolvableNilradical K A).toSubmodule
            (supersolvableNilradical K A).toSubmodule) →
        supersolvableNilradical K A = oneDimAbelianSocle K A) :=
  th_phi_free1 hEvo (isPhiFree_of_isDuallyAtomistic hd)

end NecessaryConditions

/-! ### 2. Properties of the model algebras `ℰ_2(1, -1)` and `ℰ_{n,1}` -/

section ModelAlgebras

variable {K : Type*} [Field K]

private lemma tk2_mul_apply (x y : OfMatrix (tk2Matrix K)) (j : Fin 2) :
    (x * y) j = x 0 * y 0 - x 1 * y 1 := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_two]
  simp only [tk2Matrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul]
  ring

private lemma tk2Zero_mul_apply {n : ℕ} (hn : 2 ≤ n) (x y : OfMatrix (tk2ZeroMatrix n K))
    (j : Fin n) :
    (x * y) j = if j.val < 2 then
      x ⟨0, by omega⟩ * y ⟨0, by omega⟩ - x ⟨1, by omega⟩ * y ⟨1, by omega⟩ else 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z0, z1] at this; omega
  rw [ofMatrix_mul_apply]
  have hsum : (∑ i : Fin n, tk2ZeroMatrix n K i j * (x i * y i)) =
      ∑ i ∈ ({z0, z1} : Finset (Fin n)), tk2ZeroMatrix n K i j * (x i * y i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hi1 : i.val ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
    simp [tk2ZeroMatrix_apply, tk2ZeroLam_apply, hi0, hi1]
  rw [hsum, Finset.sum_pair h01]
  split_ifs with hj
  · simp [z0, z1, tk2ZeroMatrix_apply, tk2ZeroLam_apply, hj]; ring
  · simp [tk2ZeroMatrix_apply, hj]

private lemma tk2ZeroMatrix_two_eq_tk2Matrix : tk2ZeroMatrix 2 K = tk2Matrix K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tk2ZeroMatrix_apply, tk2ZeroLam_apply, tk2Matrix_apply]

/-- Over any field `K` with `2 ≠ 0`, `ℰ_2(1, -1)` is dually atomistic: its maximal subalgebras
include `ker (x ↦ x 0 - x 1)` and `ker (x ↦ x 0 + x 1)`, whose intersection is `⊥`. -/
theorem isDuallyAtomistic_tk2 (h2 : (2 : K) ≠ 0) :
    IsDuallyAtomistic K (OfMatrix (tk2Matrix K)) := by
  let B := OfMatrix (tk2Matrix K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2Matrix K)
  let e₀ : B := stdBasis (tk2Matrix K) 0
  let φ₁ : B →ₗ[K] K :=
    { toFun := fun x ↦ x 0 - x 1
      map_add' := fun x y ↦ by
        dsimp only [B]; rw [ofMatrix_add_apply, ofMatrix_add_apply]; ring
      map_smul' := fun r x ↦ by
        dsimp only [B, RingHom.id_apply]
        rw [ofMatrix_smul_apply, ofMatrix_smul_apply, smul_eq_mul]; ring }
  let φ₂ : B →ₗ[K] K :=
    { toFun := fun x ↦ x 0 + x 1
      map_add' := fun x y ↦ by
        dsimp only [B]; rw [ofMatrix_add_apply, ofMatrix_add_apply]; ring
      map_smul' := fun r x ↦ by
        dsimp only [B, RingHom.id_apply]
        rw [ofMatrix_smul_apply, ofMatrix_smul_apply, smul_eq_mul]; ring }
  let M₁ : NonUnitalSubalgebra K B := kerSubalg φ₁ fun x y _ _ ↦ by
    change (x * y) 0 - (x * y) 1 = 0
    rw [tk2_mul_apply, tk2_mul_apply, sub_self]
  let M₂ : NonUnitalSubalgebra K B := kerSubalg φ₂ fun x y hx hy ↦ by
    have hx' : x 1 = -x 0 := eq_neg_of_add_eq_zero_right hx
    have hy' : y 1 = -y 0 := eq_neg_of_add_eq_zero_right hy
    change (x * y) 0 + (x * y) 1 = 0
    rw [tk2_mul_apply, tk2_mul_apply, hx', hy']
    ring
  have hM₁ : IsMaximalSubalgebra M₁ := isMaximalSubalgebra_of_codim_one (by
    rw [toSubmodule_kerSubalg]
    exact codim_ker_eq_one_of_surjective φ₁ fun c ↦ ⟨c • e₀, by
      change (c • e₀) 0 - (c • e₀) 1 = c
      rw [ofMatrix_smul_apply, ofMatrix_smul_apply]
      simp [e₀, stdBasis_apply]⟩)
  have hM₂ : IsMaximalSubalgebra M₂ := isMaximalSubalgebra_of_codim_one (by
    rw [toSubmodule_kerSubalg]
    exact codim_ker_eq_one_of_surjective φ₂ fun c ↦ ⟨c • e₀, by
      change (c • e₀) 0 + (c • e₀) 1 = c
      rw [ofMatrix_smul_apply, ofMatrix_smul_apply]
      simp [e₀, stdBasis_apply]⟩)
  have hdimB : Module.finrank K B = 2 := by rw [finrank_ofMatrix, Fintype.card_fin]
  rw [isDuallyAtomistic_def]
  intro U hU
  have hUlt : Module.finrank K U.toSubmodule < 2 := by
    have hlt := Submodule.finrank_lt (s := U.toSubmodule) fun htop ↦
      hU (NonUnitalSubalgebra.toSubmodule_injective htop)
    have hdimB' : Module.finrank K (OfMatrix (tk2Matrix K)) = 2 := hdimB
    omega
  rcases (show Module.finrank K U.toSubmodule = 0 ∨ Module.finrank K U.toSubmodule = 1 by omega)
      with h0 | h1
  · refine ⟨{M₁, M₂}, by rintro M (rfl | rfl) <;> assumption, ?_⟩
    have hUbot : U = ⊥ := NonUnitalSubalgebra.toSubmodule_injective
      (by rw [NonUnitalAlgebra.toSubmodule_bot]; exact Submodule.finrank_eq_zero.mp h0)
    rw [hUbot]
    refine le_antisymm bot_le fun x hx ↦ ?_
    have hx₁ : x 0 - x 1 = 0 := (mem_kerSubalg_iff ..).mp (sInf_le (Set.mem_insert M₁ _) hx)
    have hx₂ : x 0 + x 1 = 0 :=
      (mem_kerSubalg_iff ..).mp (sInf_le (Set.mem_insert_of_mem _ (Set.mem_singleton M₂)) hx)
    have h2x0 : 2 * x 0 = 0 := by
      calc 2 * x 0 = (x 0 - x 1) + (x 0 + x 1) := by ring
        _ = 0 := by rw [hx₁, hx₂, add_zero]
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h2x0).resolve_left h2
    have hx1 : x 1 = 0 := by rw [hx0, zero_add] at hx₂; exact hx₂
    rw [NonUnitalAlgebra.mem_bot]
    funext i
    rw [ofMatrix_zero_apply]
    fin_cases i <;> assumption
  · have hcod : Module.finrank K (B ⧸ U.toSubmodule) = 1 := by
      have hsum := Submodule.finrank_quotient_add_finrank U.toSubmodule
      change Module.finrank K (B ⧸ U.toSubmodule) + Module.finrank K U.toSubmodule =
        Module.finrank K B at hsum
      rw [hdimB, h1] at hsum; omega
    exact ⟨{U}, fun M hM ↦ by
      rw [Set.mem_singleton_iff.mp hM]; exact isMaximalSubalgebra_of_codim_one hcod, by simp⟩

/-- Over any field `K`, `ℰ_2(1, -1)` is almost abelian, with codimension-one abelian ideal
`ℰ_2(1, -1)² = ker (x ↦ x 0 - x 1)`. -/
theorem isAlmostAbelian_tk2 : IsAlmostAbelian K (OfMatrix (tk2Matrix K)) := by
  let B := OfMatrix (tk2Matrix K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2Matrix K)
  have hnonab : ¬ IsAbelian K B := by
    rw [isAbelian_iff_mul_eq_zero]
    intro h
    have h0 := congrFun (h (stdBasis (tk2Matrix K) 0) (stdBasis (tk2Matrix K) 0)) 0
    rw [tk2_mul_apply, ofMatrix_zero_apply] at h0
    simp [stdBasis_apply] at h0
  let φ : B →ₗ[K] K :=
    { toFun := fun x ↦ x 0 - x 1
      map_add' := fun x y ↦ by
        dsimp only [B]; rw [ofMatrix_add_apply, ofMatrix_add_apply]; ring
      map_smul' := fun r x ↦ by
        dsimp only [B, RingHom.id_apply]
        rw [ofMatrix_smul_apply, ofMatrix_smul_apply, smul_eq_mul]; ring }
  let I : Ideal K B := Ideal.ofMulMem (LinearMap.ker φ)
    (fun a _ _ ↦ by
      change (a * _) 0 - (a * _) 1 = 0
      rw [tk2_mul_apply, tk2_mul_apply, sub_self])
    (fun _ _ a ↦ by
      change (_ * a) 0 - (_ * a) 1 = 0
      rw [tk2_mul_apply, tk2_mul_apply, sub_self])
  have hIab : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := fun x hx y hy ↦ by
    have hx' : x 0 = x 1 := sub_eq_zero.mp hx
    have hy' : y 0 = y 1 := sub_eq_zero.mp hy
    funext j
    rw [tk2_mul_apply, ofMatrix_zero_apply, hx', hy', sub_self]
  have hcod : Module.finrank K (B ⧸ I.toSubmodule) = 1 := by
    rw [Ideal.toSubmodule_ofMulMem]
    exact codim_ker_eq_one_of_surjective φ fun c ↦ ⟨c • stdBasis (tk2Matrix K) 0, by
      change (c • stdBasis (tk2Matrix K) 0) 0 - (c • stdBasis (tk2Matrix K) 0) 1 = c
      rw [ofMatrix_smul_apply, ofMatrix_smul_apply]
      simp [stdBasis_apply]⟩
  exact ⟨hnonab, I, hIab, hcod⟩

/-- For `1 ≤ n`, `ℰ_{n,1}` is almost basic abelian with respect to its standard natural basis. -/
theorem isAlmostBasicAbelian_en1 {n : ℕ} (hn : 1 ≤ n) :
    IsAlmostBasicAbelian (stdBasis (en1Matrix n K)) := by
  classical
  let B := OfMatrix (en1Matrix n K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (en1Matrix n K)
  let b := stdBasis (en1Matrix n K)
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis (en1Matrix n K)
  rw [isAlmostBasicAbelian_iff_codim_annihilator_eq_one b hb, toSubmodule_annihilatorIdeal,
    annihilator_eq_span_mul_self_eq_zero K B b hb, codim_span_basis_filter b]
  let z0 : Fin n := ⟨0, hn⟩
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ ¬ b i * b i = 0) = {z0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      apply hne
      funext j
      rw [stdBasis_mul_self, ofMatrix_zero_apply, en1Matrix_apply]
      simp [hi0]
    · rintro rfl h0
      have h := congrFun h0 z0
      rw [stdBasis_mul_self, ofMatrix_zero_apply, en1Matrix_apply] at h
      simp [z0] at h
  rw [hfilt, Finset.card_singleton]

/-- For `1 ≤ n`, `ℰ_{n,1}` is almost abelian. -/
theorem isAlmostAbelian_en1 {n : ℕ} (hn : 1 ≤ n) :
    IsAlmostAbelian K (OfMatrix (en1Matrix n K)) :=
  (isAlmostBasicAbelian_en1 hn).isAlmostAbelian

/-- For `m ≠ n`, `ℰ_{m,1}` and `ℰ_{n,1}` are non-isomorphic (they have distinct dimensions). -/
theorem en1_not_equiv_en1_of_ne {m n : ℕ} (hne : m ≠ n) :
    ¬ Nonempty (OfMatrix (en1Matrix m K) ≃ₙₐ[K] OfMatrix (en1Matrix n K)) := by
  rintro ⟨e⟩
  apply hne
  have h := (toLinearEquiv e).finrank_eq
  rwa [finrank_ofMatrix, finrank_ofMatrix, Fintype.card_fin, Fintype.card_fin] at h

end ModelAlgebras

/-! ### 3. Counterexample to the literal statements of `prop:dually_tk` and `th:aa_dually` -/

section Counterexample

/-- Counterexample to the literal (unrestricted) statements of Proposition `prop:dually_tk` and
Theorem `th:aa_dually`: over any field `K`, the 2-dimensional abelian evolution algebra
`OfMatrix (0 : Matrix (Fin 2) (Fin 2) K)` is finite-dimensional, satisfies
`supp(snil(A)) = supp(A)`, and is dually atomistic, yet is not isomorphic to `ℰ_2(1, -1)` or to
`ℰ_{n,1}` for any `n : ℕ`. -/
theorem prop_dually_tk_th_aa_dually_abelian_counterexample (K : Type*) [Field K] :
    let A := OfMatrix (0 : Matrix (Fin 2) (Fin 2) K)
    let b := stdBasis (0 : Matrix (Fin 2) (Fin 2) K)
    FiniteDimensional K A ∧ IsNaturalBasis b ∧
      submoduleSupport b (supersolvableNilradical K A).toSubmodule =
        submoduleSupport b (⊤ : Submodule K A) ∧
      IsDuallyAtomistic K A ∧
      ¬ Nonempty (A ≃ₙₐ[K] OfMatrix (tk2Matrix K)) ∧
      ∀ n : ℕ, ¬ Nonempty (A ≃ₙₐ[K] OfMatrix (en1Matrix n K)) := by
  intro A b
  have hfd : FiniteDimensional K A := finiteDimensional_ofMatrix (0 : Matrix (Fin 2) (Fin 2) K)
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis _
  have hab : IsAbelian K A := (isAbelian_iff_mul_eq_zero K A).mpr fun x y ↦ funext fun j ↦ by
    rw [ofMatrix_mul_apply, ofMatrix_zero_apply]
    simp
  have hsupp : submoduleSupport b (supersolvableNilradical K A).toSubmodule =
      submoduleSupport b (⊤ : Submodule K A) := by
    rw [supersolvableNilradical_eq_top_of_isAbelian hab, Ideal.toSubmodule_top]
  have hd : IsDuallyAtomistic K A := hab.isDuallyAtomistic
  have hnot_tk2 : ¬ Nonempty (A ≃ₙₐ[K] OfMatrix (tk2Matrix K)) := by
    rintro ⟨e⟩
    exact isAlmostAbelian_tk2.1 ((isAbelian_congr e).mp hab)
  have hnot_en1 : ∀ n : ℕ, ¬ Nonempty (A ≃ₙₐ[K] OfMatrix (en1Matrix n K)) := by
    intro n
    rintro ⟨e⟩
    rcases n with _ | n
    · have h := (toLinearEquiv e).finrank_eq
      rw [finrank_ofMatrix, finrank_ofMatrix, Fintype.card_fin, Fintype.card_fin] at h
      omega
    · exact (isAlmostAbelian_en1 (Nat.succ_pos n)).1 ((isAbelian_congr e).mp hab)
  exact ⟨hfd, hb, hsupp, hd, hnot_tk2, hnot_en1⟩

end Counterexample

/-! ### 4. Repaired Proposition `prop:dually_tk` (`frattini_evolution.tex:819-831`) -/

section PropDuallyTk

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma equiv_tk2Zero_of_fin1_prod_ann [FiniteDimensional K A] :
    let d := Module.finrank K (annihilatorIdeal K A)
    Nonempty (((Fin 1 → OfMatrix (tk2Matrix K)) × annihilatorIdeal K A) ≃ₙₐ[K]
      OfMatrix (tk2ZeroMatrix (2 + d) K)) := by
  intro d
  let B := OfMatrix (tk2Matrix K)
  let Z := annihilatorIdeal K A
  have : FiniteDimensional K Z := inferInstanceAs (FiniteDimensional K Z.toSubmodule)
  let c : Module.Basis (Fin d) K Z := Module.finBasisOfFinrankEq K Z rfl
  let toF : (Fin 1 → B) × Z → OfMatrix (tk2ZeroMatrix (2 + d) K) := fun p j ↦
    if h0 : j.val = 0 then p.1 0 0
    else if h1 : j.val = 1 then p.1 0 1
    else c.repr p.2 ⟨j.val - 2, by omega⟩
  let invF : OfMatrix (tk2ZeroMatrix (2 + d) K) → (Fin 1 → B) × Z := fun w ↦
    (fun _ i ↦ if i.val = 0 then w ⟨0, by omega⟩ else w ⟨1, by omega⟩,
     ∑ k : Fin d, w ⟨k.val + 2, by omega⟩ • c k)
  have hto0 : ∀ p, toF p ⟨0, by omega⟩ = p.1 0 0 := fun _ ↦ rfl
  have hto1 : ∀ p, toF p ⟨1, by omega⟩ = p.1 0 1 := fun _ ↦ rfl
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun ⟨f, z⟩ ↦ by
      refine Prod.ext (funext fun r ↦ funext fun i ↦ ?_) ?_
      · fin_cases r
        fin_cases i
        · exact hto0 (f, z)
        · exact hto1 (f, z)
      · dsimp only [invF]
        have hterm : ∀ k : Fin d, toF (f, z) ⟨k.val + 2, by omega⟩ = c.repr z k := fun k ↦ by
          dsimp only [toF]
          have h0 : k.val + 2 ≠ 0 := by omega
          have h1 : k.val + 2 ≠ 1 := by omega
          simp only [h0, ↓reduceDIte, h1]
          rfl
        simp_rw [hterm]
        exact c.sum_repr z
    right_inv := fun w ↦ funext fun j ↦ by
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj, hto0]
        rfl
      · by_cases h1 : j.val = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [hj, hto1]
          rfl
        · dsimp only [toF, invF]
          simp only [h0, ↓reduceDIte, h1]
          let k₀ : Fin d := ⟨j.val - 2, by omega⟩
          change (c.repr (∑ k : Fin d, w ⟨k.val + 2, by omega⟩ • c k)) k₀ = w j
          rw [map_sum, Finset.sum_apply', Finset.sum_eq_single k₀]
          · simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
            congr 1
            exact Fin.ext (by dsimp only [k₀]; omega)
          · intro k _ hk
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              Module.Basis.repr_self, Finsupp.single_eq_of_ne' hk, mul_zero]
          · intro h; exact absurd (Finset.mem_univ k₀) h
    map_add' := fun p q ↦ funext fun j ↦ by
      rw [ofMatrix_add_apply]
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj, hto0, hto0, hto0]
        exact ofMatrix_add_apply _ (p.1 0) (q.1 0) 0
      · by_cases h1 : j.val = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [hj, hto1, hto1, hto1]
          exact ofMatrix_add_apply _ (p.1 0) (q.1 0) 1
        · dsimp only [toF]
          simp only [h0, ↓reduceDIte, h1]
          change c.repr (p.2 + q.2) _ = _
          rw [map_add, Finsupp.add_apply]
    map_smul' := fun r p ↦ funext fun j ↦ by
      rw [ofMatrix_smul_apply]
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj, hto0, hto0]
        exact ofMatrix_smul_apply _ r (p.1 0) 0
      · by_cases h1 : j.val = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [hj, hto1, hto1]
          exact ofMatrix_smul_apply _ r (p.1 0) 1
        · dsimp only [toF]
          simp only [h0, ↓reduceDIte, h1]
          change c.repr (r • p.2) _ = _
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    map_mul' := fun p q ↦ funext fun j ↦ by
      rw [tk2Zero_mul_apply (by omega : 2 ≤ 2 + d), hto0, hto0, hto1, hto1]
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hj, hto0]
        simp only [Nat.ofNat_pos, ↓reduceIte]
        exact tk2_mul_apply (p.1 0) (q.1 0) 0
      · by_cases h1 : j.val = 1
        · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [hj, hto1]
          simp only [Nat.one_lt_ofNat, ↓reduceIte]
          exact tk2_mul_apply (p.1 0) (q.1 0) 1
        · have hlt : ¬ j.val < 2 := by omega
          simp only [hlt, ↓reduceIte]
          dsimp only [toF]
          simp only [h0, ↓reduceDIte, h1]
          change c.repr (p.2 * q.2) _ = 0
          have hmul0 : p.2 * q.2 = 0 :=
            Subtype.ext ((mem_annihilatorIdeal_iff K A).mp p.2.2 q.2.1).1
          rw [hmul0, map_zero, Finsupp.zero_apply]
  }⟩

/-- Repaired Proposition `prop:dually_tk`: for a finite-dimensional non-abelian evolution algebra
`A` over a field `K` with `2 ≠ 0` and natural basis `b` satisfying `supp(snil(A)) = supp(A)`,
`A` is dually atomistic if and only if `A ≃ₙₐ[K] ℰ_2(1, -1)`. -/
theorem prop_dually_tk [FiniteDimensional K A] (h2 : (2 : K) ≠ 0) {ι : Type*} [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hsupp : submoduleSupport b (supersolvableNilradical K A).toSubmodule =
      submoduleSupport b (⊤ : Submodule K A))
    (hnonab : ¬ IsAbelian K A) :
    IsDuallyAtomistic K A ↔ Nonempty (A ≃ₙₐ[K] OfMatrix (tk2Matrix K)) := by
  constructor
  · intro hd
    have hphi : IsPhiFree K A := isPhiFree_of_isDuallyAtomistic hd
    obtain ⟨Ksub, m, _, hcompl, heK⟩ := ((th_equiv_frat h2 b hb hsupp).out 1 3).mp hphi
    obtain ⟨e⟩ := equiv_pi_tk2_prod_ann_of_split hcompl heK
    let B := OfMatrix (tk2Matrix K)
    let Z := annihilatorIdeal K A
    have hdP : IsDuallyAtomistic K ((Fin m → B) × Z) := (isDuallyAtomistic_congr e).mp hd
    rcases m with _ | m
    · exfalso
      apply hnonab
      refine (isAbelian_congr e).mpr ((isAbelian_iff_mul_eq_zero K _).mpr fun x y ↦ ?_)
      refine Prod.ext (funext fun i ↦ i.elim0) ?_
      exact Subtype.ext ((mem_annihilatorIdeal_iff K A).mp x.2.2 y.2.1).1
    · rcases m with _ | m
      · have : FiniteDimensional K Z := inferInstanceAs (FiniteDimensional K Z.toSubmodule)
        by_cases hd0 : Module.finrank K Z.toSubmodule = 0
        · have hZbot : Z.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hd0
          have hz0 : ∀ z : Z, z = 0 := fun z ↦
            Subtype.ext ((Submodule.mem_bot K).mp (hZbot ▸ z.2))
          let e₁ : ((Fin 1 → B) × Z) ≃ₙₐ[K] B :=
            { toFun := fun p ↦ p.1 0
              invFun := fun x ↦ (fun _ ↦ x, 0)
              left_inv := fun ⟨f, z⟩ ↦
                Prod.ext (funext fun i ↦ by fin_cases i; rfl) (hz0 z).symm
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
          exact ⟨e.trans e₁⟩
        · exfalso
          obtain ⟨e₂⟩ := equiv_tk2Zero_of_fin1_prod_ann (K := K) (A := A)
          have hd₂ : IsDuallyAtomistic K (OfMatrix (tk2ZeroMatrix (2 + Module.finrank K Z) K)) :=
            (isDuallyAtomistic_congr e₂).mp hdP
          have hfinZ : Module.finrank K Z = Module.finrank K Z.toSubmodule := rfl
          exact not_isDuallyAtomistic_tk2Zero_of_three_le h2 (by omega) hd₂
      · exfalso
        let π : ((Fin (m + 2) → B) × Z) →ₙₐ[K] (B × B) :=
          { toFun := fun p ↦ (p.1 ⟨0, by omega⟩, p.1 ⟨1, by omega⟩)
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        have hπ_surj : Function.Surjective π := fun ⟨b₀, b₁⟩ ↦
          ⟨(fun i ↦ if i.val = 0 then b₀ else b₁, 0), Prod.ext (by simp [π]) (by simp [π])⟩
        exact not_isDuallyAtomistic_tk2_prod (isDuallyAtomistic_of_surjective π hπ_surj hdP)
  · rintro ⟨e⟩
    exact (isDuallyAtomistic_congr e).mpr (isDuallyAtomistic_tk2 h2)

/-- Full form of Proposition `prop:dually_tk` without the non-abelian hypothesis: under
`supp(snil(A)) = supp(A)` and `2 ≠ 0`, `A` is dually atomistic iff it is abelian or isomorphic to
`ℰ_2(1, -1)`. -/
theorem prop_dually_tk_full [FiniteDimensional K A] (h2 : (2 : K) ≠ 0) {ι : Type*} [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hsupp : submoduleSupport b (supersolvableNilradical K A).toSubmodule =
      submoduleSupport b (⊤ : Submodule K A)) :
    IsDuallyAtomistic K A ↔ IsAbelian K A ∨ Nonempty (A ≃ₙₐ[K] OfMatrix (tk2Matrix K)) := by
  by_cases hab : IsAbelian K A
  · exact ⟨fun _ ↦ Or.inl hab, fun _ ↦ hab.isDuallyAtomistic⟩
  · simp only [hab, false_or]
    exact prop_dually_tk h2 b hb hsupp hab

end PropDuallyTk

/-! ### 5. Repaired Theorem `th:aa_dually` (`frattini_evolution.tex:744-750, 832-834`) -/

section ThAaDually

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Repaired Theorem `th:aa_dually`: a finite-dimensional dually atomistic evolution algebra `A`
over a field `K` with `2 ≠ 0` that is either almost abelian, or non-abelian with
`supp(snil(A)) = supp(A)`, is isomorphic to `ℰ_2(1, -1)` or to `ℰ_{n,1}` for some `1 ≤ n`. -/
theorem th_aa_dually [FiniteDimensional K A] (h2 : (2 : K) ≠ 0) {ι : Type*} [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcase : IsAlmostAbelian K A ∨
      (¬ IsAbelian K A ∧
        submoduleSupport b (supersolvableNilradical K A).toSubmodule =
          submoduleSupport b (⊤ : Submodule K A)))
    (hd : IsDuallyAtomistic K A) :
    Nonempty (A ≃ₙₐ[K] OfMatrix (tk2Matrix K)) ∨
      ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃ₙₐ[K] OfMatrix (en1Matrix n K)) := by
  rcases hcase with haa | ⟨hnonab, hsupp⟩
  · rcases prop_char_aa b hb haa with hbasic | hnilp | ⟨hT, hcod⟩
    · exact Or.inr ⟨Module.finrank K A, prop_dually_of_isDuallyAtomistic rfl b hb hbasic hd⟩
    · exfalso
      apply haa.1
      have hnt : Nontrivial A := by
        by_contra hnot
        have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnot
        exact haa.1 ((isAbelian_iff_mul_eq_zero K A).mpr fun _ _ ↦ Subsingleton.elim _ _)
      have hFbot : (frattiniSubalgebra K A).toSubmodule = ⊥ := by
        rw [hd.frattiniSubalgebra_eq_bot hnt, NonUnitalAlgebra.toSubmodule_bot]
      rw [frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent hnilp] at hFbot
      exact (isAbelian_iff K A).mpr hFbot
    · obtain ⟨n, hn2, ⟨e⟩⟩ := ((th_nilrad_abelian hT h2).out 1 2).mp hcod
      have hd' : IsDuallyAtomistic K (OfMatrix (tk2ZeroMatrix n K)) :=
        (isDuallyAtomistic_congr e).mp hd
      by_cases hn3 : 3 ≤ n
      · exact absurd hd' (not_isDuallyAtomistic_tk2Zero_of_three_le h2 hn3)
      · have hn_eq : n = 2 := by omega
        subst hn_eq
        exact Or.inl ⟨e.trans (equiv_ofMatrix_eq tk2ZeroMatrix_two_eq_tk2Matrix)⟩
  · exact Or.inl ((prop_dually_tk h2 b hb hsupp hnonab).mp hd)

/-- Unconditional trichotomy form of Theorem `th:aa_dually` without the non-abelian hypothesis on
the `supp(snil(A)) = supp(A)` branch. -/
theorem th_aa_dually_full [FiniteDimensional K A] (h2 : (2 : K) ≠ 0) {ι : Type*} [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcase : IsAlmostAbelian K A ∨
      submoduleSupport b (supersolvableNilradical K A).toSubmodule =
        submoduleSupport b (⊤ : Submodule K A))
    (hd : IsDuallyAtomistic K A) :
    IsAbelian K A ∨ Nonempty (A ≃ₙₐ[K] OfMatrix (tk2Matrix K)) ∨
      ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃ₙₐ[K] OfMatrix (en1Matrix n K)) := by
  by_cases hab : IsAbelian K A
  · exact Or.inl hab
  · exact Or.inr (th_aa_dually h2 b hb (hcase.imp_right fun hsupp ↦ ⟨hab, hsupp⟩) hd)

end ThAaDually

/-! ### 6. Unconditional non-degenerate joint-hypothesis witnesses over `ℚ` -/

section NonVacuityWitnesses

/-- Unconditional joint-hypothesis witness over `ℚ`: `ℰ_2(1, -1)` is finite-dimensional, has
natural standard basis, belongs to `𝒯_ℚ`, is supersolvable, almost abelian, non-abelian,
`φ`-free, dually atomistic, and satisfies `supp(snil(A)) = supp(A)`. -/
theorem nonvacuity_tk2_rat :
    let A := OfMatrix (tk2Matrix ℚ)
    let b := stdBasis (tk2Matrix ℚ)
    FiniteDimensional ℚ A ∧ IsNaturalBasis b ∧ IsFamilyT ℚ A ∧
      IsSupersolvable ℚ A ∧ IsAlmostAbelian ℚ A ∧ ¬ IsAbelian ℚ A ∧
      IsPhiFree ℚ A ∧ IsDuallyAtomistic ℚ A ∧
      submoduleSupport b (supersolvableNilradical ℚ A).toSubmodule =
        submoduleSupport b (⊤ : Submodule ℚ A) := by
  intro A b
  have hfd : FiniteDimensional ℚ A := finiteDimensional_ofMatrix (tk2Matrix ℚ)
  have hb : IsNaturalBasis b := isNaturalBasis_stdBasis (tk2Matrix ℚ)
  have hT : IsFamilyT ℚ A := isFamilyT_ofMatrix_tk2Matrix
  have hss : IsSupersolvable ℚ A := hT.isSupersolvable
  have haa : IsAlmostAbelian ℚ A := isAlmostAbelian_tk2
  have hnonab : ¬ IsAbelian ℚ A := haa.1
  have hd : IsDuallyAtomistic ℚ A := isDuallyAtomistic_tk2 two_ne_zero
  have hphi : IsPhiFree ℚ A := isPhiFree_of_isDuallyAtomistic hd
  have hsupp : submoduleSupport b (supersolvableNilradical ℚ A).toSubmodule =
      submoduleSupport b (⊤ : Submodule ℚ A) := by
    let u : A := b 0 + b 1
    have hu_sq : u ∈ squareIdeal ℚ A := by
      have heq : b 0 * b 0 = u := by
        funext j
        rw [tk2_mul_apply]
        dsimp only [u]
        rw [ofMatrix_add_apply]
        fin_cases j <;> simp [b, stdBasis_apply]
      exact heq ▸ mem_squareIdeal_iff.mpr (mul_mem_squareSubmodule (b 0) (b 0))
    have hsq_ab : ∀ x ∈ squareIdeal ℚ A, ∀ y ∈ squareIdeal ℚ A, x * y = 0 := by
      have hcoord : ∀ x ∈ squareIdeal ℚ A, x 0 = x 1 := fun x hx ↦ by
        have hmem : x ∈ squareSubmodule ℚ A := mem_squareIdeal_iff.mp hx
        refine Submodule.span_induction (p := fun z _ ↦ z 0 = z 1) ?_
          (by rw [ofMatrix_zero_apply, ofMatrix_zero_apply])
          (fun p q _ _ hp hq ↦ by rw [ofMatrix_add_apply, ofMatrix_add_apply, hp, hq])
          (fun r p _ hp ↦ by rw [ofMatrix_smul_apply, ofMatrix_smul_apply, hp]) hmem
        rintro _ ⟨p, _, q, _, rfl⟩
        rw [tk2_mul_apply, tk2_mul_apply]
      intro x hx y hy
      funext j
      rw [tk2_mul_apply, ofMatrix_zero_apply, hcoord x hx, hcoord y hy, sub_self]
    have hsq_le : squareIdeal ℚ A ≤ supersolvableNilradical ℚ A :=
      le_trans (le_sSup ⟨hsq_ab, by rw [squareIdeal_def]; exact ((isFamilyT_iff ℚ A).mp hT).2.2.2⟩ :
          squareIdeal ℚ A ≤ oneDimAbelianSocle ℚ A)
        oneDimAbelianSocle_le_supersolvableNilradical
    ext i
    simp only [mem_submoduleSupport_iff]
    refine ⟨fun ⟨x, _, hxi⟩ ↦ ⟨x, Submodule.mem_top, hxi⟩, fun _ ↦ ⟨u, hsq_le hu_sq, ?_⟩⟩
    rw [mem_support_iff]
    dsimp only [u]
    rw [map_add, Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    fin_cases i <;> simp
  exact ⟨hfd, hb, hT, hss, haa, hnonab, hphi, hd, hsupp⟩

/-- Unconditional joint-hypothesis witness over `ℚ`: `ℰ_{2,1}` is finite-dimensional, has natural
standard basis, is almost basic abelian, almost abelian, non-abelian, and dually atomistic. -/
theorem nonvacuity_en1_rat :
    let A := OfMatrix (en1Matrix 2 ℚ)
    let b := stdBasis (en1Matrix 2 ℚ)
    FiniteDimensional ℚ A ∧ IsNaturalBasis b ∧ IsAlmostBasicAbelian b ∧
      IsAlmostAbelian ℚ A ∧ ¬ IsAbelian ℚ A ∧ IsDuallyAtomistic ℚ A := by
  intro A b
  have hbasic : IsAlmostBasicAbelian b := isAlmostBasicAbelian_en1 (by omega)
  exact ⟨finiteDimensional_ofMatrix (en1Matrix 2 ℚ), isNaturalBasis_stdBasis (en1Matrix 2 ℚ),
    hbasic, hbasic.isAlmostAbelian, hbasic.isAlmostAbelian.1, isDuallyAtomistic_en1 (by omega)⟩

end NonVacuityWitnesses

end Papers.arxiv_2507_01935
