module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Nauryzbaev, Ivan Shestakov, Ualbai
   Umirbaev, "Chein Automorphisms of Free Metabelian Anticommutative Algebras",
   arXiv:2512.11688, https://arxiv.org/abs/2512.11688v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.DegLex
public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.Metabelian
public import Mathlib.Algebra.Field.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Umirbaev Representation and Fox Derivatives for Free Metabelian Anticommutative Algebras

Formalization of Section 2 of Ruslan Nauryzbaev, Ivan Shestakov, and Ualbai Umirbaev,
*"Chein Automorphisms of Free Metabelian Anticommutative Algebras"* (`arXiv:2512.11688v1`).

## Main declarations

- **Canonical carriers**: `MetabelianAnticommAlg`, `gen`, `commutatorIdeal`,
  `EnvelopingAssocAlg`, and right module action `rightAct` of `EnvelopingAssocAlg K n` on
  `MetabelianAnticommAlg K n`.
- **Left-normed metabelian monomials (`eq. (a4)`)**: `LeftNormedIndex`, `leftNormedMonomial`,
  `leftNormedMonomial_mem_commutatorIdeal`, and `span_leftNormedMonomial_eq_commutatorIdeal`.
- **Umirbaev's semidirect algebra $Y \oplus T$**: `SemidirectYT` with its `NonUnitalNonAssocRing`,
  `Module K`, `IsScalarTower`, `SMulCommClass`, `isAnticommutativeMul_semidirectYT`, and
  `isMetabelianAlg_semidirectYT` structures, together with the canonical homomorphism
  `umirbaevRep` and its evaluation `umirbaevRep_leftNormedMonomial`.
- **Lemma 1**: `lemma1_leftNormed_linearIndependent` (linear independence of
  left-normed monomials via degree-lexicographic leading terms), `lemma1_leftNormed_basis`
  (the induced `Module.Basis` of `commutatorIdeal K n`), and `lemma1_umirbaevRep_injective`
  (faithfulness of `umirbaevRep K n`).
- **Fox derivatives and Lemma 2**: `foxDeriv`,
  `foxGrad`, `foxDeriv_gen`, `foxDeriv_mul_right`, `mem_commutatorIdeal_iff_y_eq_zero`,
  `lemma2_only_if`, `lemma2_if`, `lemma2_iff`, and `last_foxDeriv_eq`.

## Axioms

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open PaperLib

namespace Papers.arxiv_2512_11688

/-! ### 1. Canonical Carriers and Basic Identities -/

section Carriers

/-- The free metabelian anticommutative algebra $A$ on `n` generators over a field `K`. -/
abbrev MetabelianAnticommAlg (K : Type*) (n : ℕ) [Field K] : Type _ :=
  FreeMetabelianAnticommAlgebra K (Fin n)

/-- The `i`-th canonical generator $x_i$ of `MetabelianAnticommAlg K n`. -/
@[expose] noncomputable def gen (K : Type*) {n : ℕ} [Field K] (i : Fin n) :
    MetabelianAnticommAlg K n :=
  FreeMetabelianAnticommAlgebra.of K i

/-- Definitional unfolding of `gen`. -/
theorem gen_def (K : Type*) {n : ℕ} [Field K] (i : Fin n) :
    gen K i = FreeMetabelianAnticommAlgebra.of K i := rfl

@[grind =]
theorem gen_mul_self (K : Type*) {n : ℕ} [Field K] (i : Fin n) :
    gen K i * gen K i = 0 :=
  FreeMetabelianAnticommAlgebra.mul_self K (gen K i)

theorem gen_mul_swap (K : Type*) {n : ℕ} [Field K] (i j : Fin n) :
    gen K i * gen K j = -(gen K j * gen K i) :=
  FreeMetabelianAnticommAlgebra.mul_swap K (gen K i) (gen K j)

theorem gen_ne_zero (K : Type*) {n : ℕ} [Field K] (i : Fin n) :
    gen K i ≠ 0 :=
  FreeMetabelianAnticommAlgebra.of_ne_zero K i

theorem gen_mul_gen_ne_zero (K : Type*) {n : ℕ} [Field K] {i j : Fin n} (hij : i ≠ j) :
    gen K i * gen K j ≠ 0 :=
  FreeMetabelianAnticommAlgebra.of_mul_of_ne_zero K hij

/-- The commutator square ideal $A^2 = AA$ of `MetabelianAnticommAlg K n`. -/
@[expose] noncomputable def commutatorIdeal (K : Type*) (n : ℕ) [Field K] :
    NonAssocIdeal K (MetabelianAnticommAlg K n) :=
  NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) 2

/-- Definitional unfolding of `commutatorIdeal`. -/
theorem commutatorIdeal_def (K : Type*) (n : ℕ) [Field K] :
    commutatorIdeal K n = NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) 2 := rfl

/-- Every product `a * b` in `MetabelianAnticommAlg K n` lies in `commutatorIdeal K n`. -/
theorem mul_mem_commutatorIdeal {K : Type*} {n : ℕ} [Field K]
    (a b : MetabelianAnticommAlg K n) :
    a * b ∈ commutatorIdeal K n :=
  NonAssocAlg.mul_mem_powIdeal (le_refl 1) (le_refl 1) (by simp) (by simp)

/-- Every product of two elements of `commutatorIdeal K n` vanishes by the metabelian identity
`(x * y) * (z * w) = 0`. -/
theorem mul_eq_zero_of_mem_commutatorIdeal {K : Type*} {n : ℕ} [Field K]
    {a b : MetabelianAnticommAlg K n}
    (ha : a ∈ commutatorIdeal K n) (hb : b ∈ commutatorIdeal K n) :
    a * b = 0 := by
  have hsub : (commutatorIdeal K n).toSubmodule =
      NonAssocAlg.mulSubmodule K (⊤ : Submodule K (MetabelianAnticommAlg K n)) ⊤ :=
    NonAssocAlg.powSubmodule_two K (MetabelianAnticommAlg K n)
  have ha' : a ∈ NonAssocAlg.mulSubmodule K
      (⊤ : Submodule K (MetabelianAnticommAlg K n)) ⊤ := by
    rw [← hsub]; exact ha
  have hb' : b ∈ NonAssocAlg.mulSubmodule K
      (⊤ : Submodule K (MetabelianAnticommAlg K n)) ⊤ := by
    rw [← hsub]; exact hb
  refine Submodule.span_induction (p := fun x _ ↦ x * b = 0) ?_ (zero_mul b)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul, hx, hy, add_zero])
    (fun r _ _ hx ↦ by rw [smul_mul_assoc, hx, smul_zero]) ha'
  rintro _ ⟨x, -, y, -, rfl⟩
  refine Submodule.span_induction (p := fun z _ ↦ (x * y) * z = 0) ?_ (mul_zero _)
    (fun _ _ _ _ hz hw ↦ by rw [mul_add, hz, hw, add_zero])
    (fun r _ _ hz ↦ by rw [mul_smul_comm, hz, smul_zero]) hb'
  rintro _ ⟨z, -, w, -, rfl⟩
  exact FreeMetabelianAnticommAlgebra.mul_mul_eq_zero K x y z w

/-- The universal multiplicative enveloping algebra $U = K\langle z_1, \dots, z_n \rangle$ of
$Y = A / A^2$ in the variety of anticommutative algebras, where $z_i = R_{y_i}$ corresponds to
`FreeAlgebra.ι K i`. -/
abbrev EnvelopingAssocAlg (K : Type*) (n : ℕ) [Field K] : Type _ :=
  FreeAlgebra K (Fin n)

/-- Right multiplication action of $U = K\langle z_1, \dots, z_n \rangle$ on
`MetabelianAnticommAlg K n` sending $z_k = \text{FreeAlgebra.ι } K\, k$ to right multiplication
by `gen K k`. -/
@[expose] noncomputable def rightAct {K : Type*} {n : ℕ} [Field K]
    (m : MetabelianAnticommAlg K n) (u : EnvelopingAssocAlg K n) :
    MetabelianAnticommAlg K n :=
  (MulOpposite.unop
    (FreeAlgebra.lift K (fun k : Fin n ↦ MulOpposite.op (LinearMap.mulRight K (gen K k))) u)) m

/-- Definitional unfolding of `rightAct`. -/
theorem rightAct_def {K : Type*} {n : ℕ} [Field K]
    (m : MetabelianAnticommAlg K n) (u : EnvelopingAssocAlg K n) :
    rightAct m u =
      (MulOpposite.unop
        (FreeAlgebra.lift K
          (fun k : Fin n ↦ MulOpposite.op (LinearMap.mulRight K (gen K k))) u)) m := rfl

@[simp, grind =]
theorem rightAct_one {K : Type*} {n : ℕ} [Field K] (m : MetabelianAnticommAlg K n) :
    rightAct m 1 = m := by
  simp [rightAct]

@[simp, grind =]
theorem rightAct_ι {K : Type*} {n : ℕ} [Field K]
    (m : MetabelianAnticommAlg K n) (k : Fin n) :
    rightAct m (FreeAlgebra.ι K k) = m * gen K k := by
  simp [rightAct]

@[simp, grind =]
theorem rightAct_mul {K : Type*} {n : ℕ} [Field K]
    (m : MetabelianAnticommAlg K n) (u v : EnvelopingAssocAlg K n) :
    rightAct m (u * v) = rightAct (rightAct m u) v := by
  simp [rightAct, mul_apply_eq_comp]

@[simp, grind =]
theorem rightAct_add_right {K : Type*} {n : ℕ} [Field K]
    (m : MetabelianAnticommAlg K n) (u v : EnvelopingAssocAlg K n) :
    rightAct m (u + v) = rightAct m u + rightAct m v := by
  simp [rightAct]

@[simp, grind =]
theorem rightAct_smul_right {K : Type*} {n : ℕ} [Field K]
    (m : MetabelianAnticommAlg K n) (c : K) (u : EnvelopingAssocAlg K n) :
    rightAct m (c • u) = c • rightAct m u := by
  simp [rightAct]

@[simp, grind =]
theorem rightAct_zero_left {K : Type*} {n : ℕ} [Field K] (u : EnvelopingAssocAlg K n) :
    rightAct (0 : MetabelianAnticommAlg K n) u = 0 := by
  simp [rightAct]

@[simp, grind =]
theorem rightAct_add_left {K : Type*} {n : ℕ} [Field K]
    (m₁ m₂ : MetabelianAnticommAlg K n) (u : EnvelopingAssocAlg K n) :
    rightAct (m₁ + m₂) u = rightAct m₁ u + rightAct m₂ u := by
  simp [rightAct]

@[simp, grind =]
theorem rightAct_smul_left {K : Type*} {n : ℕ} [Field K]
    (c : K) (m : MetabelianAnticommAlg K n) (u : EnvelopingAssocAlg K n) :
    rightAct (c • m) u = c • rightAct m u := by
  simp [rightAct]

/-- `commutatorIdeal K n` is invariant under `rightAct`. -/
theorem rightAct_mem_commutatorIdeal {K : Type*} {n : ℕ} [Field K]
    {m : MetabelianAnticommAlg K n} (hm : m ∈ commutatorIdeal K n)
    (u : EnvelopingAssocAlg K n) :
    rightAct m u ∈ commutatorIdeal K n := by
  induction u using FreeAlgebra.induction generalizing m with
  | grade0 c =>
    rw [Algebra.algebraMap_eq_smul_one, rightAct_smul_right, rightAct_one]
    exact SMulMemClass.smul_mem c hm
  | grade1 k =>
    rw [rightAct_ι]
    exact (commutatorIdeal K n).mul_mem_right (gen K k) hm
  | add u v ihu ihv =>
    rw [rightAct_add_right]
    exact add_mem (ihu hm) (ihv hm)
  | mul u v ihu ihv =>
    rw [rightAct_mul]
    exact ihv (ihu hm)

/-- Structural induction on `FreeMetabelianAnticommAlgebra K X` over `0`, generators, addition,
scalar multiplication, and multiplication. -/
private lemma metabelian_induction {K X : Type*} [Field K]
    {P : FreeMetabelianAnticommAlgebra K X → Prop}
    (h0 : P 0)
    (hof : ∀ x : X, P (FreeMetabelianAnticommAlgebra.of K x))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : K) a, P a → P (c • a))
    (hmul : ∀ a b, P a → P b → P (a * b))
    (a : FreeMetabelianAnticommAlgebra K X) : P a := by
  obtain ⟨b, rfl⟩ := FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm_surjective K a
  obtain ⟨p, rfl⟩ := FreeAnticommAlgebra.mk_surjective K b
  refine MonoidAlgebra.induction_linear p
    (by simpa only [map_zero] using h0)
    (fun p₁ p₂ h₁ h₂ ↦ by simpa only [map_add] using hadd _ _ h₁ h₂)
    (fun w c ↦ ?_)
  have hsingle : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : K) := by
    simp [MonoidAlgebra.smul_single]
  rw [hsingle, map_smul, map_smul]
  clear hsingle
  refine hsmul c _ ?_
  change P (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K (FreeAnticommAlgebra.word K w))
  induction w with
  | ih1 x => exact hof x
  | ih2 u v ihu ihv =>
    rw [FreeAnticommAlgebra.word_mul, map_mul]
    exact hmul _ _ ihu ihv

end Carriers

/-! ### 2. Left-Normed Metabelian Monomials (`eq. (a4)`) -/

section LeftNormedMonomials

/-- Index triple `(i, j, tail)` with `j < i` parameterizing a left-normed metabelian monomial
$(((x_i x_j) x_{k_1}) \cdots) x_{k_s}$ (`eq. (a4)`). -/
@[ext]
structure LeftNormedIndex (n : ℕ) where
  /-- Outer left generator index `i`. -/
  i : Fin n
  /-- Inner right generator index `j`. -/
  j : Fin n
  /-- Strict ordering constraint `j < i`. -/
  hj : j < i
  /-- Right-associated generator tail `[k₁, ..., kₛ]`. -/
  tail : List (Fin n)

/-- Left-normed metabelian monomial `(((x_i * x_j) * x_{k₁}) * ...) * x_{kₛ}` (`eq. (a4)`). -/
@[expose] noncomputable def leftNormedMonomial (K : Type*) {n : ℕ} [Field K]
    (idx : LeftNormedIndex n) : MetabelianAnticommAlg K n :=
  idx.tail.foldl (fun acc k ↦ acc * gen K k) (gen K idx.i * gen K idx.j)

/-- Definitional unfolding of `leftNormedMonomial`. -/
theorem leftNormedMonomial_def (K : Type*) {n : ℕ} [Field K] (idx : LeftNormedIndex n) :
    leftNormedMonomial K idx =
      idx.tail.foldl (fun acc k ↦ acc * gen K k) (gen K idx.i * gen K idx.j) := rfl

@[simp, grind =]
theorem leftNormedMonomial_nil (K : Type*) {n : ℕ} [Field K]
    (i j : Fin n) (hj : j < i) :
    leftNormedMonomial K ⟨i, j, hj, []⟩ = gen K i * gen K j := rfl

@[simp, grind =]
theorem leftNormedMonomial_append_singleton (K : Type*) {n : ℕ} [Field K]
    (idx : LeftNormedIndex n) (k : Fin n) :
    leftNormedMonomial K ⟨idx.i, idx.j, idx.hj, idx.tail ++ [k]⟩ =
      leftNormedMonomial K idx * gen K k := by
  simp [leftNormedMonomial, List.foldl_append]

/-- Every left-normed metabelian monomial lies in `commutatorIdeal K n`. -/
theorem leftNormedMonomial_mem_commutatorIdeal {K : Type*} {n : ℕ} [Field K]
    (idx : LeftNormedIndex n) :
    leftNormedMonomial K idx ∈ commutatorIdeal K n := by
  have hfold : ∀ (l : List (Fin n)) (m : MetabelianAnticommAlg K n),
      m ∈ commutatorIdeal K n →
      l.foldl (fun acc k ↦ acc * gen K k) m ∈ commutatorIdeal K n := by
    intro l
    induction l with
    | nil => intro m hm; exact hm
    | cons k ks ih =>
      intro m hm
      exact ih (m * gen K k) ((commutatorIdeal K n).mul_mem_right (gen K k) hm)
  exact hfold idx.tail (gen K idx.i * gen K idx.j)
    (mul_mem_commutatorIdeal (gen K idx.i) (gen K idx.j))

/-- The left-normed metabelian monomials (`eq. (a4)`) span `commutatorIdeal K n` as a
`K`-submodule. -/
theorem span_leftNormedMonomial_eq_commutatorIdeal (K : Type*) (n : ℕ) [Field K] :
    Submodule.span K (Set.range (leftNormedMonomial K (n := n))) =
      (commutatorIdeal K n).toSubmodule := by
  let S : Submodule K (MetabelianAnticommAlg K n) :=
    Submodule.span K (Set.range (leftNormedMonomial K (n := n)))
  have hle : S ≤ (commutatorIdeal K n).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    exact leftNormedMonomial_mem_commutatorIdeal idx
  have hmul_gen_right : ∀ m ∈ S, ∀ k : Fin n, m * gen K k ∈ S := by
    intro m hm k
    refine Submodule.span_induction (p := fun x _ ↦ x * gen K k ∈ S) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
      (fun r _ _ hx ↦ by rw [smul_mul_assoc]; exact SMulMemClass.smul_mem r hx) hm
    rintro _ ⟨idx, rfl⟩
    rw [← leftNormedMonomial_append_singleton]
    exact Submodule.subset_span ⟨⟨idx.i, idx.j, idx.hj, idx.tail ++ [k]⟩, rfl⟩
  have hmul_gen_left : ∀ m ∈ S, ∀ k : Fin n, gen K k * m ∈ S := by
    intro m hm k
    rw [FreeMetabelianAnticommAlgebra.mul_swap K (gen K k) m]
    exact neg_mem (hmul_gen_right m hm k)
  have hgen_mul_gen : ∀ i j : Fin n, gen K i * gen K j ∈ S := by
    intro i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [← leftNormedMonomial_nil K i j hji]
      exact Submodule.subset_span ⟨⟨i, j, hji, []⟩, rfl⟩
    · rw [gen_mul_self]; exact zero_mem S
    · rw [gen_mul_swap K i j, ← leftNormedMonomial_nil K j i hij]
      exact neg_mem (Submodule.subset_span ⟨⟨j, i, hij, []⟩, rfl⟩)
  have hdecomp : ∀ a : MetabelianAnticommAlg K n,
      ∃ (c : Fin n → K) (s : MetabelianAnticommAlg K n),
        s ∈ S ∧ a = (∑ i : Fin n, c i • gen K i) + s := by
    refine metabelian_induction
      (P := fun a ↦ ∃ (c : Fin n → K) (s : MetabelianAnticommAlg K n),
        s ∈ S ∧ a = (∑ i : Fin n, c i • gen K i) + s)
      ⟨0, 0, zero_mem S, by simp⟩
      (fun i ↦ ⟨Pi.single i 1, 0, zero_mem S, by simp [gen_def]⟩)
      (fun _ _ ⟨ca, sa, hsa, ha⟩ ⟨cb, sb, hsb, hb⟩ ↦
        ⟨ca + cb, sa + sb, add_mem hsa hsb, by
          rw [ha, hb, ← add_add_add_comm, ← Finset.sum_add_distrib]
          refine congrArg (· + (sa + sb)) (Finset.sum_congr rfl fun i _ ↦ ?_)
          simp [add_smul]⟩)
      (fun r _ ⟨ca, sa, hsa, ha⟩ ↦
        ⟨r • ca, r • sa, SMulMemClass.smul_mem r hsa, by
          rw [ha, smul_add, Finset.smul_sum]
          refine congrArg (· + r • sa) (Finset.sum_congr rfl fun i _ ↦ ?_)
          simp [smul_smul]⟩)
      (fun a b ⟨ca, sa, hsa, ha⟩ ⟨cb, sb, hsb, hb⟩ ↦ ?_)
    refine ⟨0, a * b, ?_, by simp⟩
    rw [ha, hb, add_mul, mul_add, mul_add]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [Finset.sum_mul]
      refine sum_mem fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_mem fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm]
      exact SMulMemClass.smul_mem (ca i) (SMulMemClass.smul_mem (cb j) (hgen_mul_gen i j))
    · rw [Finset.sum_mul]
      refine sum_mem fun i _ ↦ ?_
      rw [smul_mul_assoc]
      exact SMulMemClass.smul_mem (ca i) (hmul_gen_left sb hsb i)
    · rw [Finset.mul_sum]
      refine sum_mem fun j _ ↦ ?_
      rw [mul_smul_comm]
      exact SMulMemClass.smul_mem (cb j) (hmul_gen_right sa hsa j)
    · rw [mul_eq_zero_of_mem_commutatorIdeal (hle hsa) (hle hsb)]
      exact zero_mem S
  have hall_mul : ∀ a b : MetabelianAnticommAlg K n, a * b ∈ S := by
    intro a b
    obtain ⟨ca, sa, hsa, ha⟩ := hdecomp a
    obtain ⟨cb, sb, hsb, hb⟩ := hdecomp b
    rw [ha, hb, add_mul, mul_add, mul_add]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [Finset.sum_mul]
      refine sum_mem fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_mem fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm]
      exact SMulMemClass.smul_mem (ca i) (SMulMemClass.smul_mem (cb j) (hgen_mul_gen i j))
    · rw [Finset.sum_mul]
      refine sum_mem fun i _ ↦ ?_
      rw [smul_mul_assoc]
      exact SMulMemClass.smul_mem (ca i) (hmul_gen_left sb hsb i)
    · rw [Finset.mul_sum]
      refine sum_mem fun j _ ↦ ?_
      rw [mul_smul_comm]
      exact SMulMemClass.smul_mem (cb j) (hmul_gen_right sa hsa j)
    · rw [mul_eq_zero_of_mem_commutatorIdeal (hle hsa) (hle hsb)]
      exact zero_mem S
  refine le_antisymm hle ?_
  have hsub : (commutatorIdeal K n).toSubmodule =
      NonAssocAlg.mulSubmodule K (⊤ : Submodule K (MetabelianAnticommAlg K n)) ⊤ :=
    NonAssocAlg.powSubmodule_two K (MetabelianAnticommAlg K n)
  rw [hsub, NonAssocAlg.mulSubmodule_le_iff]
  exact fun a _ b _ ↦ hall_mul a b

end LeftNormedMonomials

/-! ### 3. Umirbaev's Semidirect Algebra $Y \oplus T$ -/

section UmirbaevAlgebra

/-- Umirbaev's semidirect metabelian anticommutative algebra $Y \oplus T$, where $Y \cong K^n$
has trivial multiplication and $T \cong U^n$ is a free right $U$-module of rank `n`. -/
@[ext]
structure SemidirectYT (K : Type*) (n : ℕ) [Field K] where
  /-- Coordinate vector in $Y = A / A^2$. -/
  y : Fin n → K
  /-- Coordinate vector in the free right $U$-module $T = U^n$. -/
  t : Fin n → EnvelopingAssocAlg K n

section SemidirectInstances
variable {K : Type*} {n : ℕ} [Field K]

instance instZeroSemidirectYT : Zero (SemidirectYT K n) := ⟨⟨0, 0⟩⟩
instance instAddSemidirectYT : Add (SemidirectYT K n) :=
  ⟨fun a b ↦ ⟨a.y + b.y, a.t + b.t⟩⟩
instance instNegSemidirectYT : Neg (SemidirectYT K n) :=
  ⟨fun a ↦ ⟨-a.y, -a.t⟩⟩
instance instSubSemidirectYT : Sub (SemidirectYT K n) :=
  ⟨fun a b ↦ ⟨a.y - b.y, a.t - b.t⟩⟩
instance instSMulNatSemidirectYT : SMul ℕ (SemidirectYT K n) :=
  ⟨fun c a ↦ ⟨c • a.y, c • a.t⟩⟩
instance instSMulIntSemidirectYT : SMul ℤ (SemidirectYT K n) :=
  ⟨fun c a ↦ ⟨c • a.y, c • a.t⟩⟩
instance instSMulFieldSemidirectYT : SMul K (SemidirectYT K n) :=
  ⟨fun c a ↦ ⟨c • a.y, c • a.t⟩⟩

@[simp, grind =] theorem SemidirectYT.zero_y : (0 : SemidirectYT K n).y = 0 := rfl
@[simp, grind =] theorem SemidirectYT.zero_t : (0 : SemidirectYT K n).t = 0 := rfl
@[simp, grind =] theorem SemidirectYT.add_y (a b : SemidirectYT K n) :
    (a + b).y = a.y + b.y := rfl
@[simp, grind =] theorem SemidirectYT.add_t (a b : SemidirectYT K n) :
    (a + b).t = a.t + b.t := rfl
@[simp, grind =] theorem SemidirectYT.neg_y (a : SemidirectYT K n) : (-a).y = -a.y := rfl
@[simp, grind =] theorem SemidirectYT.neg_t (a : SemidirectYT K n) : (-a).t = -a.t := rfl
@[simp, grind =] theorem SemidirectYT.sub_y (a b : SemidirectYT K n) :
    (a - b).y = a.y - b.y := rfl
@[simp, grind =] theorem SemidirectYT.sub_t (a b : SemidirectYT K n) :
    (a - b).t = a.t - b.t := rfl
@[simp, grind =] theorem SemidirectYT.smul_nat_y (c : ℕ) (a : SemidirectYT K n) :
    (c • a).y = c • a.y := rfl
@[simp, grind =] theorem SemidirectYT.smul_nat_t (c : ℕ) (a : SemidirectYT K n) :
    (c • a).t = c • a.t := rfl
@[simp, grind =] theorem SemidirectYT.smul_int_y (c : ℤ) (a : SemidirectYT K n) :
    (c • a).y = c • a.y := rfl
@[simp, grind =] theorem SemidirectYT.smul_int_t (c : ℤ) (a : SemidirectYT K n) :
    (c • a).t = c • a.t := rfl
@[simp, grind =] theorem SemidirectYT.smul_y (c : K) (a : SemidirectYT K n) :
    (c • a).y = c • a.y := rfl
@[simp, grind =] theorem SemidirectYT.smul_t (c : K) (a : SemidirectYT K n) :
    (c • a).t = c • a.t := rfl

/-- Multiplication on $Y \oplus T$: `(a₁ + m₁)(a₂ + m₂) = m₁ R_{a₂} - m₂ R_{a₁}`. -/
noncomputable instance instMulSemidirectYT : Mul (SemidirectYT K n) where
  mul a₁ a₂ :=
    { y := 0
      t := fun i ↦
        a₁.t i * (∑ j : Fin n, a₂.y j • FreeAlgebra.ι K j) -
          a₂.t i * (∑ j : Fin n, a₁.y j • FreeAlgebra.ι K j) }

@[simp, grind =]
theorem SemidirectYT.mul_y (a₁ a₂ : SemidirectYT K n) : (a₁ * a₂).y = 0 := rfl

@[simp, grind =]
theorem SemidirectYT.mul_t (a₁ a₂ : SemidirectYT K n) (i : Fin n) :
    (a₁ * a₂).t i =
      a₁.t i * (∑ j : Fin n, a₂.y j • FreeAlgebra.ι K j) -
        a₂.t i * (∑ j : Fin n, a₁.y j • FreeAlgebra.ι K j) := rfl

noncomputable instance instNonUnitalNonAssocRingSemidirectYT :
    NonUnitalNonAssocRing (SemidirectYT K n) where
  add_assoc a b c := SemidirectYT.ext (add_assoc a.y b.y c.y) (add_assoc a.t b.t c.t)
  zero_add a := SemidirectYT.ext (zero_add a.y) (zero_add a.t)
  add_zero a := SemidirectYT.ext (add_zero a.y) (add_zero a.t)
  nsmul := (· • ·)
  nsmul_zero a := SemidirectYT.ext (zero_nsmul a.y) (zero_nsmul a.t)
  nsmul_succ k a := SemidirectYT.ext (succ_nsmul a.y k) (succ_nsmul a.t k)
  zsmul := (· • ·)
  zsmul_zero' a := SemidirectYT.ext (zero_zsmul a.y) (zero_zsmul a.t)
  zsmul_succ' k a := SemidirectYT.ext
    (by simp [Nat.cast_succ, add_smul]) (by simp [Nat.cast_succ, add_smul])
  zsmul_neg' k a := SemidirectYT.ext
    (by simpa using negSucc_zsmul a.y k) (by simpa using negSucc_zsmul a.t k)
  neg_add_cancel a := SemidirectYT.ext (neg_add_cancel a.y) (neg_add_cancel a.t)
  add_comm a b := SemidirectYT.ext (add_comm a.y b.y) (add_comm a.t b.t)
  sub_eq_add_neg a b := SemidirectYT.ext (sub_eq_add_neg a.y b.y) (sub_eq_add_neg a.t b.t)
  left_distrib a b c := by
    refine SemidirectYT.ext (by simp) (funext fun i ↦ ?_)
    simp only [SemidirectYT.mul_t, SemidirectYT.add_y, SemidirectYT.add_t, Pi.add_apply,
      add_smul, Finset.sum_add_distrib, mul_add, add_mul]
    abel
  right_distrib a b c := by
    refine SemidirectYT.ext (by simp) (funext fun i ↦ ?_)
    simp only [SemidirectYT.mul_t, SemidirectYT.add_y, SemidirectYT.add_t, Pi.add_apply,
      add_smul, Finset.sum_add_distrib, mul_add, add_mul]
    abel
  zero_mul a := by
    refine SemidirectYT.ext (by simp) (funext fun i ↦ by simp)
  mul_zero a := by
    refine SemidirectYT.ext (by simp) (funext fun i ↦ by simp)

instance instModuleSemidirectYT : Module K (SemidirectYT K n) where
  one_smul a := SemidirectYT.ext (one_smul K a.y) (one_smul K a.t)
  mul_smul c d a := SemidirectYT.ext (mul_smul c d a.y) (mul_smul c d a.t)
  smul_zero c := SemidirectYT.ext (smul_zero c) (smul_zero c)
  smul_add c a b := SemidirectYT.ext (smul_add c a.y b.y) (smul_add c a.t b.t)
  add_smul c d a := SemidirectYT.ext (add_smul c d a.y) (add_smul c d a.t)
  zero_smul a := SemidirectYT.ext (zero_smul K a.y) (zero_smul K a.t)

instance instIsScalarTowerSemidirectYT :
    IsScalarTower K (SemidirectYT K n) (SemidirectYT K n) where
  smul_assoc c a b := by
    change (c • a) * b = c • (a * b)
    refine SemidirectYT.ext (by simp) (funext fun i ↦ ?_)
    simp only [SemidirectYT.mul_t, SemidirectYT.smul_y, SemidirectYT.smul_t, Pi.smul_apply,
      smul_assoc, ← Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_sub]

instance instSMulCommClassSemidirectYT :
    SMulCommClass K (SemidirectYT K n) (SemidirectYT K n) where
  smul_comm c a b := by
    change c • (a * b) = a * (c • b)
    refine SemidirectYT.ext (by simp) (funext fun i ↦ ?_)
    simp only [SemidirectYT.mul_t, SemidirectYT.smul_y, SemidirectYT.smul_t, Pi.smul_apply,
      smul_assoc, ← Finset.smul_sum, mul_smul_comm, smul_mul_assoc, smul_sub]

end SemidirectInstances

/-- `SemidirectYT K n` has anticommutative multiplication (`a * a = 0`). -/
theorem isAnticommutativeMul_semidirectYT (K : Type*) (n : ℕ) [Field K] :
    NonAssocAlg.IsAnticommutativeMul (SemidirectYT K n) := fun a ↦ by
  refine SemidirectYT.ext (by simp) (funext fun i ↦ by simp)

/-- `SemidirectYT K n` is a metabelian algebra (`(a * b) * (c * d) = 0`). -/
theorem isMetabelianAlg_semidirectYT (K : Type*) (n : ℕ) [Field K] :
    NonAssocAlg.IsMetabelianAlg (SemidirectYT K n) := fun a b c d ↦ by
  refine SemidirectYT.ext (by simp) (funext fun i ↦ by simp)

/-- Umirbaev's representation homomorphism $\rho : A \to Y \oplus T$ sending
$x_i \mapsto y_i + t_i$. -/
@[expose] noncomputable def umirbaevRep (K : Type*) (n : ℕ) [Field K] :
    MetabelianAnticommAlg K n →ₙₐ[K] SemidirectYT K n :=
  FreeMetabelianAnticommAlgebra.lift K
    (isAnticommutativeMul_semidirectYT K n)
    (isMetabelianAlg_semidirectYT K n)
    (fun i ↦ (⟨Pi.single i 1, Pi.single i 1⟩ : SemidirectYT K n))

/-- Definitional unfolding of `umirbaevRep`. -/
theorem umirbaevRep_def (K : Type*) (n : ℕ) [Field K] :
    umirbaevRep K n =
      FreeMetabelianAnticommAlgebra.lift K
        (isAnticommutativeMul_semidirectYT K n)
        (isMetabelianAlg_semidirectYT K n)
        (fun i ↦ (⟨Pi.single i 1, Pi.single i 1⟩ : SemidirectYT K n)) := rfl

@[simp, grind =]
theorem umirbaevRep_gen (K : Type*) {n : ℕ} [Field K] (i : Fin n) :
    umirbaevRep K n (gen K i) = (⟨Pi.single i 1, Pi.single i 1⟩ : SemidirectYT K n) :=
  FreeMetabelianAnticommAlgebra.lift_of_apply K
    (isAnticommutativeMul_semidirectYT K n)
    (isMetabelianAlg_semidirectYT K n) _ i

private lemma sum_pi_single_smul_iota {K : Type*} {n : ℕ} [Field K] (i : Fin n) :
    (∑ j : Fin n, (Pi.single i (1 : K) : Fin n → K) j • FreeAlgebra.ι K j) =
      FreeAlgebra.ι K i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluation of `umirbaevRep` on a quadratic generator product `gen K i * gen K j`. -/
theorem umirbaevRep_gen_mul_gen (K : Type*) {n : ℕ} [Field K] (i j : Fin n) :
    umirbaevRep K n (gen K i * gen K j) =
      ⟨0, fun r ↦
        (if r = i then FreeAlgebra.ι K j else 0) -
          (if r = j then FreeAlgebra.ι K i else 0)⟩ := by
  rw [map_mul, umirbaevRep_gen, umirbaevRep_gen]
  refine SemidirectYT.ext rfl (funext fun r ↦ ?_)
  simp only [SemidirectYT.mul_t]
  rw [sum_pi_single_smul_iota, sum_pi_single_smul_iota]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul]

/-- Evaluation of `umirbaevRep` on `gen K i * gen K j` when `i ≠ j`. -/
theorem umirbaevRep_gen_mul_gen_of_ne (K : Type*) {n : ℕ} [Field K] {i j : Fin n} (hij : i ≠ j) :
    umirbaevRep K n (gen K i * gen K j) =
      ⟨0, fun r ↦
        if r = i then FreeAlgebra.ι K j
        else if r = j then -FreeAlgebra.ι K i
        else 0⟩ := by
  rw [umirbaevRep_gen_mul_gen]
  refine SemidirectYT.ext rfl (funext fun r ↦ ?_)
  by_cases hri : r = i
  · subst hri
    simp [hij]
  · by_cases hrj : r = j
    · subst hrj
      simp [hri]
    · simp [hri, hrj]

/-- Explicit value of `umirbaevRep` on every left-normed metabelian monomial (`eq. (a4)`). -/
theorem umirbaevRep_leftNormedMonomial (K : Type*) {n : ℕ} [Field K]
    (idx : LeftNormedIndex n) :
    umirbaevRep K n (leftNormedMonomial K idx) =
      ⟨0, fun r ↦
        (if r = idx.i then FreeAlgebra.ι K idx.j
         else if r = idx.j then -FreeAlgebra.ι K idx.i
         else 0) * (idx.tail.map (FreeAlgebra.ι K)).prod⟩ := by
  have hfold : ∀ (l : List (Fin n)) (m : MetabelianAnticommAlg K n),
      (umirbaevRep K n m).y = 0 →
      umirbaevRep K n (l.foldl (fun acc k ↦ acc * gen K k) m) =
        ⟨0, fun r ↦ (umirbaevRep K n m).t r * (l.map (FreeAlgebra.ι K)).prod⟩ := by
    intro l
    induction l with
    | nil =>
      intro m hm
      exact SemidirectYT.ext hm (funext fun r ↦ by simp)
    | cons k ks ih =>
      intro m hm
      have hm' : (umirbaevRep K n (m * gen K k)).y = 0 := by
        simp [map_mul]
      rw [List.foldl_cons, ih (m * gen K k) hm']
      refine SemidirectYT.ext rfl (funext fun r ↦ ?_)
      simp [map_mul, umirbaevRep_gen, hm, mul_assoc]
  have hne : idx.i ≠ idx.j := ne_of_gt idx.hj
  rw [leftNormedMonomial_def, hfold idx.tail (gen K idx.i * gen K idx.j)
    (by simp [umirbaevRep_gen_mul_gen]), umirbaevRep_gen_mul_gen_of_ne K hne]

end UmirbaevAlgebra

/-! ### 4. Lemma 1: Basis of $A^2$ and Faithfulness of $\rho$ -/

section Lemma1

/-- Degree-lexicographic monomial index `(deg, r, w)` for the basis $t_r z_{i_1} \cdots z_{i_k}$
of $T = U^n$. -/
private abbrev MonomialBasisIdx (n : ℕ) : Type :=
  ℕ ×ₗ (Fin n ×ₗ FreeMonoid.DegLex (Fin n))

private def toMonomialBasisIdx (n : ℕ) (r : Fin n) (w : FreeMonoid (Fin n)) :
    MonomialBasisIdx n :=
  toLex (w.toList.length, toLex (r, FreeMonoid.toDegLex w))

private lemma toMonomialBasisIdx_injective (n : ℕ) :
    Function.Injective (Function.uncurry (toMonomialBasisIdx n)) := by
  rintro ⟨r₁, w₁⟩ ⟨r₂, w₂⟩ h
  simp only [Function.uncurry, toMonomialBasisIdx, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq] at h
  rcases h with ⟨_, hr, hw⟩
  obtain rfl : r₁ = r₂ := hr
  obtain rfl : w₁ = w₂ := FreeMonoid.toDegLex.injective hw
  rfl

private noncomputable def semidirectToFinsupp (K : Type*) (n : ℕ) [Field K] :
    SemidirectYT K n →ₗ[K] (MonomialBasisIdx n →₀ K) where
  toFun a :=
    ∑ r : Fin n,
      Finsupp.mapDomain (toMonomialBasisIdx n r)
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (a.t r)).coeff
  map_add' a b := by
    simp only [SemidirectYT.add_t, Pi.add_apply, map_add, MonoidAlgebra.coeff_add,
      Finsupp.mapDomain_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [SemidirectYT.smul_t, Pi.smul_apply, map_smul, MonoidAlgebra.coeff_smul,
      Finsupp.mapDomain_smul, Finset.smul_sum, RingHom.id_apply]

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma semidirectToFinsupp_apply_toMonomialBasisIdx {K : Type*} {n : ℕ} [Field K]
    (a : SemidirectYT K n) (r : Fin n) (w : FreeMonoid (Fin n)) :
    semidirectToFinsupp K n a (toMonomialBasisIdx n r w) = FreeAlgebra.wordCoeff (a.t r) w := by
  classical
  simp only [semidirectToFinsupp, LinearMap.coe_mk, AddHom.coe_mk, finset_sum_finsupp_apply]
  rw [Finset.sum_eq_single r]
  · have hinj : Function.Injective (toMonomialBasisIdx n r) := fun w₁ w₂ h ↦
      (Prod.mk.inj (toMonomialBasisIdx_injective n (a₁ := (r, w₁)) (a₂ := (r, w₂)) h)).2
    rw [Finsupp.mapDomain_apply_of_injective hinj _ w, FreeAlgebra.wordCoeff_def]
  · intro r' _ hr'
    refine Finsupp.mapDomain_of_notMem_range (f := toMonomialBasisIdx n r')
      (a := toMonomialBasisIdx n r w) _ ?_
    rintro ⟨w', hw'⟩
    exact hr' (Prod.mk.inj (toMonomialBasisIdx_injective n (a₁ := (r', w')) (a₂ := (r, w)) hw')).1
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private lemma semidirectToFinsupp_eq_zero_of_not_mem_range {K : Type*} {n : ℕ} [Field K]
    (a : SemidirectYT K n) (b : MonomialBasisIdx n)
    (hb : b ∉ Set.range (Function.uncurry (toMonomialBasisIdx n))) :
    semidirectToFinsupp K n a b = 0 := by
  classical
  simp only [semidirectToFinsupp, LinearMap.coe_mk, AddHom.coe_mk, finset_sum_finsupp_apply]
  refine Finset.sum_eq_zero fun r _ ↦
    Finsupp.mapDomain_of_notMem_range (f := toMonomialBasisIdx n r) (a := b) _ ?_
  rintro ⟨w, rfl⟩
  exact hb ⟨(r, w), rfl⟩

/-- Linear independence of the images `umirbaevRep K n (leftNormedMonomial K idx)` in
`SemidirectYT K n`. -/
private lemma umirbaevRep_leftNormed_linearIndependent (K : Type*) (n : ℕ) [Field K] :
    LinearIndependent K (fun idx : LeftNormedIndex n ↦
      umirbaevRep K n (leftNormedMonomial K idx)) := by
  let lead : LeftNormedIndex n → MonomialBasisIdx n := fun idx ↦
    toMonomialBasisIdx n idx.i (FreeMonoid.of idx.j * FreeMonoid.ofList idx.tail)
  have hli : LinearIndependent K (fun idx : LeftNormedIndex n ↦
      semidirectToFinsupp K n (umirbaevRep K n (leftNormedMonomial K idx))) := by
    refine Finsupp.linearIndependent_of_leading_one (lead := lead) ?_ ?_ ?_
    · intro idx
      rw [semidirectToFinsupp_apply_toMonomialBasisIdx, umirbaevRep_leftNormedMonomial]
      simp only [↓reduceIte]
      have hprod : FreeAlgebra.ι K idx.j * (idx.tail.map (FreeAlgebra.ι K)).prod =
          ((idx.j :: idx.tail).map (FreeAlgebra.ι K)).prod := rfl
      rw [hprod, FreeAlgebra.wordCoeff_list_prod_map_ι]
      simp
    · intro idx b hlt
      by_cases hb : b ∈ Set.range (Function.uncurry (toMonomialBasisIdx n))
      · rcases hb with ⟨⟨r, w⟩, hb_eq⟩
        subst hb_eq
        dsimp only [Function.uncurry] at hlt ⊢
        rw [semidirectToFinsupp_apply_toMonomialBasisIdx, umirbaevRep_leftNormedMonomial]
        dsimp only
        split_ifs with hri hrj
        · subst hri
          have hprod : FreeAlgebra.ι K idx.j * (idx.tail.map (FreeAlgebra.ι K)).prod =
              ((idx.j :: idx.tail).map (FreeAlgebra.ι K)).prod := rfl
          rw [hprod, FreeAlgebra.wordCoeff_list_prod_map_ι]
          split_ifs with hw
          · have hw_eq : w = FreeMonoid.of idx.j * FreeMonoid.ofList idx.tail :=
              FreeMonoid.ext (by simpa using hw)
            subst hw_eq
            exact absurd hlt (lt_irrefl _)
          · rfl
        · subst hrj
          have hprod : -FreeAlgebra.ι K idx.i * (idx.tail.map (FreeAlgebra.ι K)).prod =
              -((idx.i :: idx.tail).map (FreeAlgebra.ι K)).prod := by
            rw [neg_mul]; rfl
          rw [hprod, ← neg_one_smul K, FreeAlgebra.wordCoeff_smul,
            FreeAlgebra.wordCoeff_list_prod_map_ι]
          split_ifs with hw
          · exfalso
            have hlen : w.toList.length =
                (FreeMonoid.of idx.j * FreeMonoid.ofList idx.tail).toList.length := by
              simp [hw]
            have hlt_lex : toMonomialBasisIdx n idx.j w < lead idx := by
              dsimp only [toMonomialBasisIdx, lead]
              rw [Prod.Lex.lt_iff]
              refine Or.inr ⟨hlen, ?_⟩
              rw [Prod.Lex.lt_iff]
              exact Or.inl idx.hj
            exact lt_asymm hlt hlt_lex
          · simp
        · simp
      · exact semidirectToFinsupp_eq_zero_of_not_mem_range _ b hb
    · intro idx₁ idx₂ h
      have hp := Prod.mk.inj (toMonomialBasisIdx_injective n h)
      have hlist := congrArg FreeMonoid.toList hp.2
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.singleton_append, List.cons.injEq] at hlist
      exact LeftNormedIndex.ext hp.1 hlist.1 hlist.2
  exact LinearIndependent.of_comp (semidirectToFinsupp K n) hli

/-- **Lemma 1 (linear independence)**: the left-normed metabelian monomials (`eq. (a4)`) are
`K`-linearly independent in `MetabelianAnticommAlg K n`. -/
theorem lemma1_leftNormed_linearIndependent (K : Type*) (n : ℕ) [Field K] :
    LinearIndependent K (leftNormedMonomial K (n := n)) := by
  let repL : MetabelianAnticommAlg K n →ₗ[K] SemidirectYT K n :=
    { toFun := umirbaevRep K n
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact LinearIndependent.of_comp repL (umirbaevRep_leftNormed_linearIndependent K n)

/-- **Lemma 1 (part 2)**: the left-normed metabelian monomials (`eq. (a4)`) form a `K`-basis of
`commutatorIdeal K n`. -/
noncomputable def lemma1_leftNormed_basis (K : Type*) (n : ℕ) [Field K] :
    Module.Basis (LeftNormedIndex n) K (commutatorIdeal K n) :=
  (Module.Basis.span (lemma1_leftNormed_linearIndependent K n)).map
    (LinearEquiv.ofEq _ _ (span_leftNormedMonomial_eq_commutatorIdeal K n))

@[simp, grind =]
theorem lemma1_leftNormed_basis_apply (K : Type*) {n : ℕ} [Field K]
    (idx : LeftNormedIndex n) :
    (lemma1_leftNormed_basis K n idx : MetabelianAnticommAlg K n) =
      leftNormedMonomial K idx := by
  simp [lemma1_leftNormed_basis]

private lemma exists_gen_sum_add_mem_commutatorIdeal {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) :
    ∃ (c : Fin n → K) (g : MetabelianAnticommAlg K n),
      g ∈ commutatorIdeal K n ∧ a = (∑ i : Fin n, c i • gen K i) + g := by
  refine metabelian_induction
    (P := fun a ↦ ∃ (c : Fin n → K) (g : MetabelianAnticommAlg K n),
      g ∈ commutatorIdeal K n ∧ a = (∑ i : Fin n, c i • gen K i) + g)
    ⟨0, 0, zero_mem _, by simp⟩
    (fun i ↦ ⟨Pi.single i 1, 0, zero_mem _, by simp [gen_def]⟩)
    (fun a b ⟨ca, ga, hga, ha⟩ ⟨cb, gb, hgb, hb⟩ ↦
      ⟨ca + cb, ga + gb, add_mem hga hgb, by
        rw [ha, hb, ← add_add_add_comm, ← Finset.sum_add_distrib]
        refine congrArg (· + (ga + gb)) (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp [add_smul]⟩)
    (fun r a ⟨ca, ga, hga, ha⟩ ↦
      ⟨r • ca, r • ga, SMulMemClass.smul_mem r hga, by
        rw [ha, smul_add, Finset.smul_sum]
        refine congrArg (· + r • ga) (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp [smul_smul]⟩)
    (fun a b _ _ ↦ ⟨0, a * b, mul_mem_commutatorIdeal a b, by simp⟩) a

/-- Characterization of membership in `commutatorIdeal K n` by vanishing of the `Y`-component
under `umirbaevRep K n`. -/
theorem mem_commutatorIdeal_iff_y_eq_zero {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) :
    a ∈ commutatorIdeal K n ↔ (umirbaevRep K n a).y = 0 := by
  have hy_zero_of_mem : ∀ {x : MetabelianAnticommAlg K n},
      x ∈ commutatorIdeal K n → (umirbaevRep K n x).y = 0 := by
    intro x hx
    have hmem : x ∈ Submodule.span K (Set.range (leftNormedMonomial K (n := n))) := by
      rw [span_leftNormedMonomial_eq_commutatorIdeal]; exact hx
    refine Submodule.span_induction (p := fun z _ ↦ (umirbaevRep K n z).y = 0) ?_ (by simp)
      (fun _ _ _ _ hz hw ↦ by simp [hz, hw])
      (fun r _ _ hz ↦ by simp [hz]) hmem
    rintro _ ⟨idx, rfl⟩
    simp [umirbaevRep_leftNormedMonomial]
  refine ⟨hy_zero_of_mem, fun hy ↦ ?_⟩
  obtain ⟨c, g, hg, rfl⟩ := exists_gen_sum_add_mem_commutatorIdeal a
  have hgy : (umirbaevRep K n g).y = 0 := hy_zero_of_mem hg
  have hc : c = 0 := by
    ext i
    have hi := congrFun hy i
    simp only [map_add, map_sum, map_smul, SemidirectYT.add_y,
      Pi.add_apply, Pi.zero_apply, hgy, add_zero] at hi
    have hsum_y : ∀ (s : Finset (Fin n)) (f : Fin n → SemidirectYT K n),
        (∑ x ∈ s, f x).y i = ∑ x ∈ s, (f x).y i := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SemidirectYT.add_y, Pi.add_apply, ih]
    rw [hsum_y] at hi
    rw [Finset.sum_eq_single i] at hi
    · simp only [umirbaevRep_gen, SemidirectYT.smul_y, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one] at hi
      exact hi
    · intro j _ hji
      simp only [umirbaevRep_gen, SemidirectYT.smul_y, Pi.smul_apply,
        Pi.single_eq_of_ne hji.symm, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  subst hc
  simpa using hg

/-- **Lemma 1 (part 1)**: Umirbaev's representation $\rho : A \to Y \oplus T$ is injective. -/
theorem lemma1_umirbaevRep_injective (K : Type*) (n : ℕ) [Field K] :
    Function.Injective (umirbaevRep K n) := by
  let repL : MetabelianAnticommAlg K n →ₗ[K] SemidirectYT K n :=
    { toFun := umirbaevRep K n
      map_add' := map_add _
      map_smul' := map_smul _ }
  change Function.Injective repL
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hy : (umirbaevRep K n a).y = 0 := by
    change (repL a).y = 0
    rw [ha]
    rfl
  have ha_mem : a ∈ commutatorIdeal K n := (mem_commutatorIdeal_iff_y_eq_zero a).mpr hy
  let g : commutatorIdeal K n := ⟨a, ha_mem⟩
  let b := lemma1_leftNormed_basis K n
  have hg_repr : g = ∑ idx ∈ (b.repr g).support, b.repr g idx • b idx := by
    conv_lhs => rw [← b.linearCombination_repr g]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have ha_repr : a = ∑ idx ∈ (b.repr g).support, b.repr g idx • leftNormedMonomial K idx := by
    have hcoe := congrArg Subtype.val hg_repr
    simpa [g, b] using hcoe
  have hrep_zero :
      ∑ idx ∈ (b.repr g).support,
        b.repr g idx • umirbaevRep K n (leftNormedMonomial K idx) = 0 := by
    have h1 := congrArg (umirbaevRep K n) ha_repr
    rw [map_sum] at h1
    simp only [map_smul] at h1
    exact h1.symm.trans ha
  have hlin := linearIndependent_iff'.mp (umirbaevRep_leftNormed_linearIndependent K n)
    (b.repr g).support (b.repr g) hrep_zero
  rw [ha_repr]
  exact Finset.sum_eq_zero fun idx hidx ↦ by rw [hlin idx hidx, zero_smul]

/-- Every left-normed metabelian monomial is nonzero over any field `K`. -/
theorem leftNormedMonomial_ne_zero (K : Type*) {n : ℕ} [Field K]
    (idx : LeftNormedIndex n) :
    leftNormedMonomial K idx ≠ 0 :=
  (lemma1_leftNormed_linearIndependent K n).ne_zero idx

/-- For rank `n ≥ 3`, `MetabelianAnticommAlg K n` is non-associative:
`(x₂ * x₁) * x₀ ≠ x₂ * (x₁ * x₀)`. -/
theorem not_associative_rankThree (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    ∃ a b c : MetabelianAnticommAlg K n, (a * b) * c ≠ a * (b * c) := by
  classical
  let i₂ : Fin n := ⟨2, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨gen K i₂, gen K i₁, gen K i₀, fun heq ↦ ?_⟩
  let idx₁ : LeftNormedIndex n := ⟨i₂, i₁, Nat.one_lt_two, [i₀]⟩
  let idx₂ : LeftNormedIndex n := ⟨i₁, i₀, Nat.zero_lt_one, [i₂]⟩
  have h1 : (gen K i₂ * gen K i₁) * gen K i₀ = leftNormedMonomial K idx₁ := rfl
  have h2 : gen K i₂ * (gen K i₁ * gen K i₀) = -leftNormedMonomial K idx₂ := by
    rw [FreeMetabelianAnticommAlgebra.mul_swap K (gen K i₂) (gen K i₁ * gen K i₀)]
    rfl
  rw [h1, h2] at heq
  have hsum_zero : leftNormedMonomial K idx₁ + leftNormedMonomial K idx₂ = 0 :=
    add_eq_zero_iff_eq_neg.mpr heq
  have hne : idx₁ ≠ idx₂ := by
    intro hidx
    have hi := congrArg (fun idx : LeftNormedIndex n ↦ (idx.i : ℕ)) hidx
    simp [idx₁, idx₂, i₂, i₁] at hi
  have hlin := linearIndependent_iff'.mp (lemma1_leftNormed_linearIndependent K n)
    ({idx₁, idx₂} : Finset (LeftNormedIndex n)) (fun _ ↦ (1 : K))
    (by
      rw [Finset.sum_pair hne, one_smul, one_smul]
      exact hsum_zero)
    idx₁ (Finset.mem_insert_self idx₁ {idx₂})
  exact one_ne_zero hlin

end Lemma1

/-! ### 5. Fox Derivatives and Lemma 2 -/

section FoxDerivatives

/-- The `i`-th Fox derivative $\frac{\partial a}{\partial x_i} \in U$ of an element
$a \in A$, defined as the `i`-th $T$-coordinate of `umirbaevRep K n a`. -/
@[expose] noncomputable def foxDeriv {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) (i : Fin n) : EnvelopingAssocAlg K n :=
  (umirbaevRep K n a).t i

/-- Definitional unfolding of `foxDeriv`. -/
theorem foxDeriv_def {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv a i = (umirbaevRep K n a).t i := rfl

/-- The Fox gradient column vector $\partial(a) = (\frac{\partial a}{\partial x_1}, \dots,
\frac{\partial a}{\partial x_n})^t \in U^n$. -/
@[expose] noncomputable def foxGrad {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) : Fin n → EnvelopingAssocAlg K n :=
  (umirbaevRep K n a).t

/-- Definitional unfolding of `foxGrad`. -/
theorem foxGrad_def {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) :
    foxGrad a = (umirbaevRep K n a).t := rfl

@[simp, grind =]
theorem foxGrad_apply {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) (i : Fin n) :
    foxGrad a i = foxDeriv a i := by
  rw [foxGrad_def, foxDeriv_def]

@[simp, grind =]
theorem foxDeriv_zero {K : Type*} {n : ℕ} [Field K] (i : Fin n) :
    foxDeriv (0 : MetabelianAnticommAlg K n) i = 0 := by
  simp [foxDeriv]

@[simp, grind =]
theorem foxDeriv_add {K : Type*} {n : ℕ} [Field K]
    (a b : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (a + b) i = foxDeriv a i + foxDeriv b i := by
  simp [foxDeriv]

@[simp, grind =]
theorem foxDeriv_neg {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (-a) i = -foxDeriv a i := by
  simp [foxDeriv]

@[simp, grind =]
theorem foxDeriv_sub {K : Type*} {n : ℕ} [Field K]
    (a b : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (a - b) i = foxDeriv a i - foxDeriv b i := by
  simp [foxDeriv]

@[simp, grind =]
theorem foxDeriv_smul {K : Type*} {n : ℕ} [Field K]
    (c : K) (a : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (c • a) i = c • foxDeriv a i := by
  simp [foxDeriv]

@[simp, grind =]
theorem foxDeriv_sum {K : Type*} {n : ℕ} [Field K] {ι : Type*}
    (s : Finset ι) (f : ι → MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (∑ k ∈ s, f k) i = ∑ k ∈ s, foxDeriv (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, foxDeriv_add, ih]

/-- Fox derivative of a generator: $\frac{\partial x_j}{\partial x_i} = \delta_{ij}$. -/
@[simp, grind =]
theorem foxDeriv_gen {K : Type*} {n : ℕ} [Field K] (i j : Fin n) :
    foxDeriv (gen K j) i = if i = j then 1 else 0 := by
  simp [foxDeriv, umirbaevRep_gen, Pi.single_apply]

@[simp, grind =]
theorem foxDeriv_gen_mul_gen {K : Type*} {n : ℕ} [Field K] (s k i : Fin n) :
    foxDeriv (gen K s * gen K k) i =
      (if i = s then FreeAlgebra.ι K k else 0) -
        (if i = k then FreeAlgebra.ι K s else 0) := by
  simp [foxDeriv, umirbaevRep_gen_mul_gen]

theorem foxDeriv_gen_mul_gen_of_ne {K : Type*} {n : ℕ} [Field K] {s k : Fin n}
    (hsk : s ≠ k) (i : Fin n) :
    foxDeriv (gen K s * gen K k) i =
      if i = s then FreeAlgebra.ι K k else if i = k then -FreeAlgebra.ι K s else 0 := by
  simp [foxDeriv, umirbaevRep_gen_mul_gen_of_ne K hsk]

/-- Product rule for Fox derivatives in `MetabelianAnticommAlg K n`. -/
theorem foxDeriv_mul {K : Type*} {n : ℕ} [Field K]
    (a b : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (a * b) i =
      foxDeriv a i * (∑ j : Fin n, ((umirbaevRep K n b).y j : K) • FreeAlgebra.ι K j) -
        foxDeriv b i * (∑ j : Fin n, ((umirbaevRep K n a).y j : K) • FreeAlgebra.ι K j) := by
  simp [foxDeriv, map_mul]

/-- Right multiplication rule on $A^2$: for $g \in A^2$ and $b \in A$,
$\frac{\partial (gb)}{\partial x_i} = \frac{\partial g}{\partial x_i} R_{\tilde{b}}$. -/
theorem foxDeriv_mul_right {K : Type*} {n : ℕ} [Field K]
    (g : MetabelianAnticommAlg K n) (hg : g ∈ commutatorIdeal K n)
    (b : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (g * b) i =
      foxDeriv g i * (∑ j : Fin n, ((umirbaevRep K n b).y j : K) • FreeAlgebra.ι K j) := by
  have hy : (umirbaevRep K n g).y = 0 := (mem_commutatorIdeal_iff_y_eq_zero g).mp hg
  simp [foxDeriv_mul, hy]

/-- Fox derivatives commute with the right $U$-action on $A^2$:
$\frac{\partial (m \cdot u)}{\partial x_i} = \frac{\partial m}{\partial x_i} u$ for $m \in A^2$. -/
theorem foxDeriv_rightAct {K : Type*} {n : ℕ} [Field K]
    {m : MetabelianAnticommAlg K n} (hm : m ∈ commutatorIdeal K n)
    (u : EnvelopingAssocAlg K n) (i : Fin n) :
    foxDeriv (rightAct m u) i = foxDeriv m i * u := by
  induction u using FreeAlgebra.induction generalizing m with
  | grade0 c =>
    rw [Algebra.algebraMap_eq_smul_one, rightAct_smul_right, rightAct_one, foxDeriv_smul,
      mul_smul_comm, mul_one]
  | grade1 k =>
    rw [rightAct_ι, foxDeriv_mul_right m hm (gen K k) i, umirbaevRep_gen,
      sum_pi_single_smul_iota]
  | add u v ihu ihv =>
    rw [rightAct_add_right, foxDeriv_add, ihu hm, ihv hm, mul_add]
  | mul u v ihu ihv =>
    rw [rightAct_mul, ihv (rightAct_mem_commutatorIdeal hm u), ihu hm, mul_assoc]

/-- **Lemma 2 (`\label{l2}`, part 1)**: if $g \in A^2$, then its Fox derivatives $r_i =
\frac{\partial g}{\partial x_i}$ admit a skew-symmetric matrix $(w_j^{(i)})_{1 \le i,j \le n}$
with zero diagonal such that $r_i = \sum_{j=1}^n z_j w_j^{(i)}$ (`eq. (f8)`). -/
theorem lemma2_only_if {K : Type*} {n : ℕ} [Field K]
    {g : MetabelianAnticommAlg K n} (hg : g ∈ commutatorIdeal K n) :
    ∃ w : Fin n → Fin n → EnvelopingAssocAlg K n,
      (∀ i j, w j i = -w i j) ∧
      (∀ i, w i i = 0) ∧
      ∀ i, foxDeriv g i = ∑ j : Fin n, FreeAlgebra.ι K j * w j i := by
  have hmem : g ∈ Submodule.span K (Set.range (leftNormedMonomial K (n := n))) := by
    rw [span_leftNormedMonomial_eq_commutatorIdeal]; exact hg
  refine Submodule.span_induction
    (p := fun x _ ↦
      ∃ w : Fin n → Fin n → EnvelopingAssocAlg K n,
        (∀ i j, w j i = -w i j) ∧
        (∀ i, w i i = 0) ∧
        ∀ i, foxDeriv x i = ∑ j : Fin n, FreeAlgebra.ι K j * w j i)
    ?_
    ⟨fun _ _ ↦ 0, fun _ _ ↦ by simp, fun _ ↦ rfl, fun _ ↦ by simp⟩
    (fun _ _ _ _ ⟨w₁, hs₁, hd₁, hr₁⟩ ⟨w₂, hs₂, hd₂, hr₂⟩ ↦
      ⟨fun i j ↦ w₁ i j + w₂ i j,
       fun i j ↦ by dsimp only; rw [hs₁, hs₂]; abel,
       fun i ↦ by dsimp only; simp [hd₁, hd₂],
       fun i ↦ by simp only [foxDeriv_add, hr₁, hr₂, mul_add, Finset.sum_add_distrib]⟩)
    (fun c _ _ ⟨w₁, hs₁, hd₁, hr₁⟩ ↦
      ⟨fun i j ↦ c • w₁ i j,
       fun i j ↦ by dsimp only; rw [hs₁, smul_neg],
       fun i ↦ by dsimp only; simp [hd₁],
       fun i ↦ by simp only [foxDeriv_smul, hr₁, mul_smul_comm, Finset.smul_sum]⟩) hmem
  rintro _ ⟨⟨s, k, hks, tail⟩, rfl⟩
  let u : EnvelopingAssocAlg K n := (tail.map (FreeAlgebra.ι K)).prod
  have hne : k ≠ s := ne_of_lt hks
  refine ⟨fun a b ↦ if a = k ∧ b = s then u else if a = s ∧ b = k then -u else 0, ?_, ?_, ?_⟩
  · intro a b
    by_cases hak : a = k <;> by_cases hbs : b = s <;>
      by_cases has : a = s <;> by_cases hbk : b = k <;>
      simp_all [hne.symm]
  · intro a
    by_cases hak : a = k <;> by_cases has : a = s <;> simp_all
  · intro i
    have hfox : foxDeriv (leftNormedMonomial K ⟨s, k, hks, tail⟩) i =
        (if i = s then FreeAlgebra.ι K k else if i = k then -FreeAlgebra.ι K s else 0) * u := by
      simp [foxDeriv, umirbaevRep_leftNormedMonomial, u]
    rw [hfox]
    by_cases his : i = s
    · subst his
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        split_ifs with h1 h2
        · exact absurd h1.1 hjk
        · exact absurd h2.2 hne.symm
        · exact mul_zero _
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · by_cases hik : i = k
      · subst hik
        simp only [his, ↓reduceIte]
        rw [Finset.sum_eq_single s]
        · simp [neg_mul]
        · intro j _ hjs
          split_ifs with h1 h2
          · exact h1.2.elim
          · exact absurd h2.1 hjs
          · exact mul_zero _
        · intro hs
          exact absurd (Finset.mem_univ s) hs
      · simp only [his, hik, ↓reduceIte, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h1 h2
        · exact h1.2.elim
        · exact h2.2.elim
        · exact mul_zero _

/-- **Lemma 2 (`\label{l2}`, part 2)**: if $(r_1, \dots, r_n)^t \in U^n$ satisfies the
skew-symmetric factor condition (`eq. (f8)`), then $r = \partial(g)$ for some $g \in A^2$,
explicitly realized by $g = \sum_{1 \le j < i \le n} (x_i x_j) w_j^{(i)}$. -/
theorem lemma2_if {K : Type*} {n : ℕ} [Field K]
    (r : Fin n → EnvelopingAssocAlg K n)
    (hr : ∃ w : Fin n → Fin n → EnvelopingAssocAlg K n,
      (∀ i j, w j i = -w i j) ∧
      (∀ i, w i i = 0) ∧
      ∀ i, r i = ∑ j : Fin n, FreeAlgebra.ι K j * w j i) :
    ∃ g ∈ commutatorIdeal K n, foxGrad g = r := by
  obtain ⟨w, hskew, hdiag, hreq⟩ := hr
  let g : MetabelianAnticommAlg K n :=
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
      rightAct (gen K i * gen K j) (w j i)
  refine ⟨g, ?_, ?_⟩
  · refine Submodule.sum_mem (commutatorIdeal K n).toSubmodule fun i _ ↦
      Submodule.sum_mem (commutatorIdeal K n).toSubmodule fun j _ ↦ ?_
    exact rightAct_mem_commutatorIdeal (mul_mem_commutatorIdeal (gen K i) (gen K j)) (w j i)
  · funext idx
    rw [foxGrad_apply, hreq idx]
    simp only [g, foxDeriv_sum]
    have hterm : ∀ i j : Fin n, j < i →
        foxDeriv (rightAct (gen K i * gen K j) (w j i)) idx =
          (if idx = i then FreeAlgebra.ι K j * w j i else 0) +
            (if idx = j then -(FreeAlgebra.ι K i * w j i) else 0) := by
      intro i j hji
      rw [foxDeriv_rightAct (mul_mem_commutatorIdeal (gen K i) (gen K j)) (w j i) idx,
        foxDeriv_gen_mul_gen_of_ne (ne_of_gt hji)]
      by_cases hi : idx = i
      · subst hi
        have hne : idx ≠ j := ne_of_gt hji
        simp [hne]
      · by_cases hj : idx = j
        · subst hj
          simp [hi, neg_mul]
        · simp [hi, hj]
    have hsplit :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          foxDeriv (rightAct (gen K i * gen K j) (w j i)) idx) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if idx = i then FreeAlgebra.ι K j * w j i else 0) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if idx = j then -(FreeAlgebra.ι K i * w j i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact hterm i j (Finset.mem_filter.mp hj).2
    rw [hsplit]
    have hfirst :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if idx = i then FreeAlgebra.ι K j * w j i else 0) =
        ∑ j ∈ Finset.univ.filter (· < idx), FreeAlgebra.ι K j * w j idx := by
      rw [Finset.sum_eq_single idx]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro hnot
        exact absurd (Finset.mem_univ idx) hnot
    have hsecond :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
          if idx = j then -(FreeAlgebra.ι K i * w j i) else 0) =
        ∑ j ∈ Finset.univ.filter (idx < ·), FreeAlgebra.ι K j * w j idx := by
      have hswap :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i),
            if idx = j then -(FreeAlgebra.ι K i * w j i) else 0) =
          ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (j < ·),
            if idx = j then -(FreeAlgebra.ι K i * w j i) else 0 := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.sum_eq_single idx]
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hskew j idx, mul_neg, neg_neg]
      · intro j _ hj
        simp [hj.symm]
      · intro hnot
        exact absurd (Finset.mem_univ idx) hnot
    rw [hfirst, hsecond]
    have hpart :
        (∑ j ∈ Finset.univ.filter (· < idx), FreeAlgebra.ι K j * w j idx) +
          (∑ j ∈ Finset.univ.filter (idx < ·), FreeAlgebra.ι K j * w j idx) =
        ∑ j ∈ Finset.univ.filter (· ≠ idx), FreeAlgebra.ι K j * w j idx := by
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
      · rw [Finset.disjoint_filter]
        intro j _ h1 h2
        exact lt_asymm h1 h2
    rw [hpart, ← Finset.add_sum_erase Finset.univ
      (fun j : Fin n ↦ FreeAlgebra.ι K j * w j idx) (Finset.mem_univ idx),
      hdiag idx, mul_zero, zero_add]
    congr 1
    ext j
    simp [Finset.mem_erase, Finset.mem_filter]

/-- **Lemma 2**: characterization of the image $\partial(A^2) \subseteq U^n$
by the skew-symmetric factorization condition (`eq. (f8)`). -/
theorem lemma2_iff {K : Type*} {n : ℕ} [Field K]
    (r : Fin n → EnvelopingAssocAlg K n) :
    (∃ g ∈ commutatorIdeal K n, foxGrad g = r) ↔
      ∃ w : Fin n → Fin n → EnvelopingAssocAlg K n,
        (∀ i j, w j i = -w i j) ∧
        (∀ i, w i i = 0) ∧
        ∀ i, r i = ∑ j : Fin n, FreeAlgebra.ι K j * w j i := by
  refine ⟨?_, lemma2_if r⟩
  rintro ⟨g, hg, rfl⟩
  obtain ⟨w, hskew, hdiag, hderiv⟩ := lemma2_only_if hg
  exact ⟨w, hskew, hdiag, fun i ↦ (foxGrad_apply g i).trans (hderiv i)⟩

/-- **Equation (`\ref{f9}`)**: for rank $n = m + 1$ and $g \in A^2$, the last Fox derivative
$\frac{\partial g}{\partial x_n}$ is uniquely determined by the preceding entries via
$r_n = \sum_{j=1}^{n-1} (-z_j w_n^{(j)})$. -/
theorem last_foxDeriv_eq {K : Type*} {m : ℕ} [Field K]
    {g : MetabelianAnticommAlg K (m + 1)} (hg : g ∈ commutatorIdeal K (m + 1)) :
    ∃ w : Fin (m + 1) → Fin (m + 1) → EnvelopingAssocAlg K (m + 1),
      (∀ i j, w j i = -w i j) ∧
      (∀ i, w i i = 0) ∧
      (∀ i, foxDeriv g i = ∑ j : Fin (m + 1), FreeAlgebra.ι K j * w j i) ∧
      foxDeriv g (Fin.last m) =
        ∑ j : Fin m, -(FreeAlgebra.ι K (Fin.castSucc j) * w (Fin.last m) (Fin.castSucc j)) := by
  obtain ⟨w, hskew, hdiag, hderiv⟩ := lemma2_only_if hg
  refine ⟨w, hskew, hdiag, hderiv, ?_⟩
  rw [hderiv (Fin.last m), Fin.sum_univ_castSucc, hdiag (Fin.last m), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hskew (Fin.last m) (Fin.castSucc j), mul_neg]

private lemma wordCoeff_ι_mul_self {K X : Type*} [CommSemiring K]
    (x : X) (u : FreeAlgebra K X) (v : FreeMonoid X) :
    FreeAlgebra.wordCoeff (FreeAlgebra.ι K x * u) (FreeMonoid.of x * v) =
      FreeAlgebra.wordCoeff u v := by
  classical
  have hx : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι K x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : K) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  have hcancel : ∀ {b : FreeMonoid X}, FreeMonoid.of x * b = FreeMonoid.of x * v → b = v := by
    intro b h
    have hlist := congrArg FreeMonoid.toList h
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq] at hlist
    exact FreeMonoid.ext hlist.2
  rw [FreeAlgebra.wordCoeff_def, map_mul FreeAlgebra.equivMonoidAlgebraFreeMonoid, hx,
    MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    Finsupp.sum, FreeAlgebra.wordCoeff_def]
  by_cases hv : v ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid u).coeff.support
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hbv
      have hne : FreeMonoid.of x * b ≠ FreeMonoid.of x * v := fun h ↦ hbv (hcancel h)
      simp [hne]
    · intro hnot; exact absurd hv hnot
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hv).symm
    · intro b hb
      have hbv : b ≠ v := fun h ↦ hv (h ▸ hb)
      have hne : FreeMonoid.of x * b ≠ FreeMonoid.of x * v := fun h ↦ hbv (hcancel h)
      simp [hne]

private lemma wordCoeff_ι_mul_eq_zero_of_ne {K X : Type*} [CommSemiring K]
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) (u : FreeAlgebra K X) (v : FreeMonoid X) :
    FreeAlgebra.wordCoeff (FreeAlgebra.ι K x₂ * u) (FreeMonoid.of x₁ * v) = 0 := by
  classical
  by_contra h0
  obtain ⟨a, b, hab, hab_ne⟩ := FreeAlgebra.exists_mul_eq_of_wordCoeff_mul_ne_zero h0
  have ha_ne : FreeAlgebra.wordCoeff (FreeAlgebra.ι K x₂) a ≠ 0 := left_ne_zero_of_mul hab_ne
  rw [FreeAlgebra.wordCoeff_ι] at ha_ne
  have ha_eq : a.toList = [x₂] := by by_contra h; simp [h] at ha_ne
  have hlist := congrArg FreeMonoid.toList hab
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, ha_eq, FreeMonoid.toList_of] at hlist
  simp only [List.singleton_append, List.cons.injEq] at hlist
  exact hne hlist.1.symm

private lemma wordCoeff_finset_sum {K X ι : Type*} [CommSemiring K]
    (s : Finset ι) (f : ι → FreeAlgebra K X) (w : FreeMonoid X) :
    FreeAlgebra.wordCoeff (∑ k ∈ s, f k) w = ∑ k ∈ s, FreeAlgebra.wordCoeff (f k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FreeAlgebra.wordCoeff_add, ih]

/-- Uniqueness of the last Fox derivative (`\ref{f9}`): two elements of `commutatorIdeal K (m + 1)`
with identical first `m` Fox derivatives have equal `(m + 1)`-st Fox derivative. -/
theorem last_foxDeriv_unique {K : Type*} {m : ℕ} [Field K]
    {g₁ g₂ : MetabelianAnticommAlg K (m + 1)}
    (hg₁ : g₁ ∈ commutatorIdeal K (m + 1))
    (hg₂ : g₂ ∈ commutatorIdeal K (m + 1))
    (hprev : ∀ j : Fin m, foxDeriv g₁ (Fin.castSucc j) = foxDeriv g₂ (Fin.castSucc j)) :
    foxDeriv g₁ (Fin.last m) = foxDeriv g₂ (Fin.last m) := by
  let g : MetabelianAnticommAlg K (m + 1) := g₁ - g₂
  have hg : g ∈ commutatorIdeal K (m + 1) := sub_mem hg₁ hg₂
  have hprev0 : ∀ j : Fin m, foxDeriv g (Fin.castSucc j) = 0 := fun j ↦ by
    simp [g, hprev j]
  obtain ⟨w, _, _, hderiv, hlast⟩ := last_foxDeriv_eq hg
  have hw_last : ∀ j : Fin m, w (Fin.last m) (Fin.castSucc j) = 0 := by
    intro j
    have hsum : ∑ k : Fin (m + 1), FreeAlgebra.ι K k * w k (Fin.castSucc j) = 0 :=
      (hderiv (Fin.castSucc j)).symm.trans (hprev0 j)
    apply FreeAlgebra.ext
    intro v
    have h0 := congrArg (fun p ↦ FreeAlgebra.wordCoeff p (FreeMonoid.of (Fin.last m) * v)) hsum
    rw [wordCoeff_finset_sum, FreeAlgebra.wordCoeff_zero,
      Finset.sum_eq_single (Fin.last m)] at h0
    · rw [wordCoeff_ι_mul_self] at h0
      exact h0.trans (FreeAlgebra.wordCoeff_zero v).symm
    · intro k _ hk
      exact wordCoeff_ι_mul_eq_zero_of_ne hk.symm _ v
    · intro hnot
      exact absurd (Finset.mem_univ (Fin.last m)) hnot
  have hglast : foxDeriv g (Fin.last m) = 0 := by
    rw [hlast]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hw_last j]
  exact sub_eq_zero.mp (by simpa [g] using hglast)

/-- Non-vacuity witness for the Fox calculus on `commutatorIdeal K n`: for `3 ≤ n`, the
left-normed monomial `(x₂ * x₁) * x₀` is a nonzero element of `commutatorIdeal K n` whose
`0`-th Fox derivative vanishes. -/
theorem representations_nonvacuous_witness (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    ∃ g ∈ commutatorIdeal K n, g ≠ 0 ∧ foxDeriv g ⟨0, by omega⟩ = 0 := by
  let idx : LeftNormedIndex n :=
    ⟨⟨2, by omega⟩, ⟨1, by omega⟩, Nat.one_lt_two, [⟨0, by omega⟩]⟩
  refine ⟨(gen K ⟨2, by omega⟩ * gen K ⟨1, by omega⟩) * gen K ⟨0, by omega⟩, ?_, ?_, ?_⟩
  · exact leftNormedMonomial_mem_commutatorIdeal idx
  · exact leftNormedMonomial_ne_zero K idx
  · change foxDeriv (leftNormedMonomial K idx) ⟨0, by omega⟩ = 0
    rw [foxDeriv_def, umirbaevRep_leftNormedMonomial]
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [idx, h02, h01]

end FoxDerivatives

end Papers.arxiv_2512_11688

end
