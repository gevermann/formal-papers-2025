module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Circulant Matrix Action and Key Exchange Protocol

This module formalizes the semigroup action problem, the commutative subsemiring and subring
of circulant matrices, the exponentiation action of circulant matrices over `ℕ` on tuples of
pair-wise commuting elements, the polynomial subsemiring `C_R[A]` generated over the center of a
semiring together with polynomial evaluation `centerPolyEval`, and the Diffie–Hellman-style key
exchange protocol.

## Main declarations

- `Papers.«arxiv-2505.00664».SemigroupActionProblem`: the semigroup action problem.
- `Papers.«arxiv-2505.00664».circulantSubsemiring`: circulant `n × n` matrices over a semiring.
- `Papers.«arxiv-2505.00664».circulantSubring`: circulant `n × n` matrices over a ring.
- `Papers.«arxiv-2505.00664».circulantExpAction`: exponentiation action of `Circ_n(ℕ)`.
- `Papers.«arxiv-2505.00664».circulantExpAction_mul_mat`: general associativity over `Mat_n(ℕ)`.
- `Papers.«arxiv-2505.00664».centerPolySubsemiring`: the commutative subsemiring `C_R[A]`.
- `Papers.«arxiv-2505.00664».centerPolyEval`: evaluation of a polynomial over `C_R` at a matrix.
- `Papers.«arxiv-2505.00664».KeyExchangePublicParams`: public parameters for the protocol.
- `Papers.«arxiv-2505.00664».shared_key_agreement`: equality of Alice's and Bob's shared keys.
- `Papers.«arxiv-2505.00664».keyRecovery_computes_shared_key`: key recovery yields shared key.

## Source correspondence

- Problem 1 (`Circulant_key_exchange_revised.tex`, line 56): `SemigroupActionProblem`,
  `IsSemigroupAction`.
- Definition 2 (`Circulant_key_exchange_revised.tex`, line 110): `Semigroup`, `CommSemigroup`,
  `Monoid`.
- Definition 3 (`Circulant_key_exchange_revised.tex`, line 116): `IsCirculant` and
  `Matrix.circulant`.
- Theorem 4 (`Circulant_key_exchange_revised.tex`, line 132): `circulantSubsemiring`,
  `circulantSubring`, `instCommSemiringCirculantSubsemiring`, `instCommRingCirculantSubring`.
- Theorem 5 (`Circulant_key_exchange_revised.tex`, line 138): `circulantExpAction`,
  `circulantExpAction_mul`, `circulantSubmonoidMulAction`.
- Remark 6 (`Circulant_key_exchange_revised.tex`, line 164): `circulantExpAction_mul_mat`.
- Definition 10 (`Circulant_key_exchange_revised.tex`, line 199): `centerPolySubsemiring`,
  `centerPolyEval`, `centerPolyEval_mem_centerPolySubsemiring`.
- Lemma 11 (`Circulant_key_exchange_revised.tex`, line 203):
  `instCommSemiringCenterPolySubsemiring`, `centerPolyEval_commute`.
- Protocol 13 (`Circulant_key_exchange_revised.tex`, line 219): `KeyExchangePublicParams`,
  `publicKey`, `shared_key_agreement`.
- Problem 14 (`Circulant_key_exchange_revised.tex`, line 237): `CirculantActionProblem`.
- Problem 15 (`Circulant_key_exchange_revised.tex`, line 243): `CirculantKeyRecoveryProblem`,
  `keyRecovery_reduces_actionProblem`, `keyRecovery_computes_shared_key`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators Matrix

section SemigroupActionProblem

/-- An associative left action `φ : G → S → S` of a semigroup `G` on a set `S`. -/
def IsSemigroupAction {G S : Type*} [Semigroup G] (φ : G → S → S) : Prop :=
  ∀ g h : G, ∀ s : S, φ (g * h) s = φ g (φ h s)

/-- The **Semigroup Action Problem**: given a set `G`, an action `φ : G → S → S`,
and elements `x, y : S`, determine whether there exists `g : G` such that `φ g x = y`. -/
def SemigroupActionProblem {G S : Type*} (φ : G → S → S) (x y : S) : Prop :=
  ∃ g : G, φ g x = y

end SemigroupActionProblem

section CirculantSubsemiring

/-- A matrix `M : Matrix (Fin n) (Fin n) R` is **circulant** if it equals `Matrix.circulant c`
for some generating vector `c : Fin n → R`. -/
def IsCirculant {R : Type*} (n : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ c : Fin n → R, M = Matrix.circulant c

@[simp]
lemma isCirculant_circulant {R : Type*} {n : ℕ} (c : Fin n → R) :
    IsCirculant n (Matrix.circulant c) :=
  ⟨c, rfl⟩

/-- The subsemiring `Circ_n(R)` of `n × n` circulant matrices over a semiring `R`. -/
def circulantSubsemiring (R : Type*) [Semiring R] (n : ℕ) :
    Subsemiring (Matrix (Fin n) (Fin n) R) where
  carrier := { M | IsCirculant n M }
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨Matrix.circulant a *ᵥ b, Matrix.Fin.circulant_mul a b⟩
  one_mem' := ⟨fun i ↦ ite (i.1 = 0) 1 0, (Matrix.Fin.circulant_ite R n).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (Matrix.circulant_add a b).symm⟩
  zero_mem' := ⟨0, (Matrix.circulant_zero R (Fin n)).symm⟩

@[simp]
lemma mem_circulantSubsemiring_iff {R : Type*} [Semiring R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ circulantSubsemiring R n ↔ IsCirculant n M :=
  Iff.rfl

lemma circulant_mem_circulantSubsemiring {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R) :
    Matrix.circulant c ∈ circulantSubsemiring R n :=
  ⟨c, rfl⟩

/-- When `R` is a commutative semiring, `Circ_n(R)` is a commutative semiring. -/
instance instCommSemiringCirculantSubsemiring (R : Type*) [CommSemiring R] (n : ℕ) :
    CommSemiring (circulantSubsemiring R n) where
  mul_comm := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext (Matrix.Fin.circulant_mul_comm a b)

lemma circulantSubsemiring_mul_comm {R : Type*} [CommSemiring R] {n : ℕ}
    (A B : circulantSubsemiring R n) :
    A * B = B * A :=
  mul_comm A B

/-- The subring `Circ_n(R)` of `n × n` circulant matrices over a ring `R`. -/
def circulantSubring (R : Type*) [Ring R] (n : ℕ) :
    Subring (Matrix (Fin n) (Fin n) R) where
  __ := circulantSubsemiring R n
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, (Matrix.circulant_neg a).symm⟩

@[simp]
lemma mem_circulantSubring_iff {R : Type*} [Ring R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ circulantSubring R n ↔ IsCirculant n M :=
  Iff.rfl

/-- When `R` is a commutative ring, `Circ_n(R)` is a commutative ring. -/
instance instCommRingCirculantSubring (R : Type*) [CommRing R] (n : ℕ) :
    CommRing (circulantSubring R n) where
  mul_comm := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext (Matrix.Fin.circulant_mul_comm a b)

end CirculantSubsemiring

section CirculantExpAction

/-- A subset `T` of a magma `S` is **pairwise commuting** if `a * b = b * a` for all `a, b ∈ T`. -/
def CommutingSet {S : Type*} [Mul S] (T : Set S) : Prop :=
  ∀ ⦃a⦄, a ∈ T → ∀ ⦃b⦄, b ∈ T → a * b = b * a

/-- Exponentiation action of an `n × n` natural-number matrix `C` on an `n`-tuple `v : Fin n → S`:
component `i` is the ordered product `∏ j : Fin n, v j ^ C i j` (matching `∏_j v_j^{c_{i-j}}`
for circulant `C`). -/
def circulantExpAction {S : Type*} [Monoid S] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) (v : Fin n → S) : Fin n → S :=
  fun i ↦ ((List.finRange n).map fun j ↦ v j ^ C i j).prod

@[simp]
lemma circulantExpAction_apply {S : Type*} [Monoid S] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) (v : Fin n → S) (i : Fin n) :
    circulantExpAction C v i = ((List.finRange n).map fun j ↦ v j ^ C i j).prod :=
  rfl

private lemma list_prod_single_one_aux {S : Type*} [Monoid S] {α : Type*}
    (l : List α) (f : α → S) (i : α) (hnodup : l.Nodup) (hmem : i ∈ l)
    (hf : ∀ j : α, j ≠ i → f j = 1) :
    (l.map f).prod = f i := by
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hil
    · have hl1 : ∀ x ∈ l, f x = 1 := by
        intro x hx
        have hne : x ≠ i := by
          rintro rfl
          exact (List.nodup_cons.mp hnodup).1 hx
        exact hf x hne
      rw [List.prod_eq_one
        (by intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hl1 x hx), mul_one]
    · have ha1 : f a = 1 := by
        refine hf a ?_
        rintro rfl
        exact (List.nodup_cons.mp hnodup).1 hil
      rw [ha1, one_mul, ih (List.nodup_cons.mp hnodup).2 hil]

lemma circulantExpAction_one {S : Type*} [Monoid S] {n : ℕ} (v : Fin n → S) :
    circulantExpAction (1 : Matrix (Fin n) (Fin n) ℕ) v = v := by
  ext i
  rw [circulantExpAction_apply,
    list_prod_single_one_aux (List.finRange n) _ i (List.nodup_finRange n) (List.mem_finRange i)]
  · simp
  · intro j hji
    simp [hji.symm]

private lemma closure_commute {S : Type*} [Monoid S] {T : Set S} (hT : CommutingSet T)
    {a b : S} (ha : a ∈ Submonoid.closure T) (hb : b ∈ Submonoid.closure T) :
    a * b = b * a := by
  induction ha using Submonoid.closure_induction generalizing b with
  | mem x hx =>
    induction hb using Submonoid.closure_induction with
    | mem y hy => exact hT hx hy
    | one => simp
    | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  | one => simp
  | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂ hb, ← mul_assoc, ih₁ hb, mul_assoc]

private lemma list_prod_finRange_eq_finset_prod {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ j : Fin n, f j := by
  rw [← List.prod_toFinset f (List.nodup_finRange n)]
  simp

private lemma finset_prod_pow_eq_pow_sum {M : Type*} [CommMonoid M] {ι : Type*}
    (s : Finset ι) (a : M) (f : ι → ℕ) :
    (∏ i ∈ s, a ^ f i) = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_add]

/-- Associativity of `circulantExpAction` for arbitrary matrices `A, B : Matrix (Fin n) (Fin n) ℕ`:
when `v` has pairwise commuting entries, `A • (B • v) = (A * B) • v`. -/
theorem circulantExpAction_mul_mat {S : Type*} [Monoid S] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℕ) {v : Fin n → S}
    (hv : CommutingSet (Set.range v)) :
    circulantExpAction A (circulantExpAction B v) = circulantExpAction (A * B) v := by
  let M := Submonoid.closure (Set.range v)
  let : CommMonoid M :=
    { mul_comm := fun a b ↦ Subtype.ext (closure_commute hv a.2 b.2) }
  let w : Fin n → M := fun j ↦ ⟨v j, Submonoid.subset_closure ⟨j, rfl⟩⟩
  have hcoe_list : ∀ l : List M, (l.map Subtype.val).prod = (l.prod : M).1 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.map_cons, List.prod_cons]
  have hval : ∀ (C : Matrix (Fin n) (Fin n) ℕ) (u : Fin n → M) (i : Fin n),
      circulantExpAction C (fun j ↦ (u j).1) i = (∏ j : Fin n, u j ^ C i j : M).1 := by
    intro C u i
    rw [circulantExpAction_apply, ← list_prod_finRange_eq_finset_prod, ← hcoe_list]
    simp [List.map_map, Function.comp_def]
  let uB : Fin n → M := fun l ↦
    ⟨circulantExpAction B v l, by
      rw [hval B w l]
      exact (∏ j : Fin n, w j ^ B l j).2⟩
  have huB : ∀ l : Fin n, uB l = ∏ j : Fin n, w j ^ B l j :=
    fun l ↦ Subtype.ext (hval B w l)
  ext i
  calc
    circulantExpAction A (circulantExpAction B v) i
        = circulantExpAction A (fun l ↦ (uB l).1) i := rfl
    _ = (∏ l : Fin n, uB l ^ A i l : M).1 := hval A uB i
    _ = (∏ l : Fin n, (∏ j : Fin n, w j ^ B l j) ^ A i l : M).1 := by
          congr 1
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [huB l]
    _ = (∏ j : Fin n, w j ^ (A * B) i j : M).1 := by
          congr 1
          have h1 : (∏ l : Fin n, (∏ j : Fin n, w j ^ B l j) ^ A i l) =
              ∏ l : Fin n, ∏ j : Fin n, w j ^ (A i l * B l j) := by
            refine Finset.prod_congr rfl fun l _ ↦ ?_
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← pow_mul, Nat.mul_comm]
          rw [h1, Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, finset_prod_pow_eq_pow_sum]
    _ = circulantExpAction (A * B) v i := (hval (A * B) w i).symm

/-- Associativity of the circulant exponentiation action: when `A, B ∈ Circ_n(ℕ)` and `v` has
pairwise commuting entries, `A • (B • v) = (A * B) • v`. -/
theorem circulantExpAction_mul {S : Type*} [Monoid S] {n : ℕ}
    (A B : circulantSubsemiring ℕ n) {v : Fin n → S} (hv : CommutingSet (Set.range v)) :
    circulantExpAction A.1 (circulantExpAction B.1 v) = circulantExpAction (A * B).1 v :=
  circulantExpAction_mul_mat A.1 B.1 hv

/-- A submonoid `T` of `S` whose carrier is pairwise commuting gives a `MulAction` of
`circulantSubsemiring ℕ n` on `Fin n → T`. -/
@[instance_reducible]
def circulantSubmonoidMulAction {S : Type*} [Monoid S] (T : Submonoid S)
    (hT : CommutingSet (T : Set S)) (n : ℕ) :
    MulAction (circulantSubsemiring ℕ n) (Fin n → T) where
  smul A v := fun i ↦
    ⟨circulantExpAction A.1 (fun j ↦ (v j).1) i,
      T.list_prod_mem fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
        exact T.pow_mem (v j).2 _⟩
  one_smul v := by
    ext i
    exact congrFun (circulantExpAction_one (fun j ↦ (v j).1)) i
  mul_smul A B v := by
    ext i
    have hv : CommutingSet (Set.range (fun j ↦ (v j).1)) := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      exact hT (v j₁).2 (v j₂).2
    exact (congrFun (circulantExpAction_mul A B hv) i).symm

end CirculantExpAction

section CenterPolynomials

/-- The subsemiring `C_R[A]` of `Matrix (Fin n) (Fin n) R` generated by `A` and scalar
matrices from the center `Subsemiring.center R`. -/
def centerPolySubsemiring (R : Type*) [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    Subsemiring (Matrix (Fin n) (Fin n) R) :=
  Subsemiring.closure
    (insert A (Set.range fun c : Subsemiring.center R ↦ Matrix.scalar (Fin n) c.1))

private lemma scalar_center_comm {R : Type*} [Semiring R] {n : ℕ}
    (c : Subsemiring.center R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.scalar (Fin n) c.1 * M = M * Matrix.scalar (Fin n) c.1 := by
  ext i j
  simp only [Matrix.scalar_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  simp [Subsemiring.mem_center_iff.mp c.2 (M i j)]

private lemma centerPoly_generator_comm {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {x y : Matrix (Fin n) (Fin n) R}
    (hx : x ∈ insert A (Set.range fun c : Subsemiring.center R ↦ Matrix.scalar (Fin n) c.1))
    (hy : y ∈ insert A (Set.range fun c : Subsemiring.center R ↦ Matrix.scalar (Fin n) c.1)) :
    x * y = y * x := by
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨c₁, rfl⟩
  · rcases Set.mem_insert_iff.mp hy with rfl | ⟨c₂, rfl⟩
    · rfl
    · exact (scalar_center_comm c₂ x).symm
  · exact scalar_center_comm c₁ y

lemma centerPoly_commute {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {x y : Matrix (Fin n) (Fin n) R}
    (hx : x ∈ centerPolySubsemiring R A) (hy : y ∈ centerPolySubsemiring R A) :
    x * y = y * x := by
  induction hx using Subsemiring.closure_induction generalizing y with
  | mem u hu =>
    induction hy using Subsemiring.closure_induction with
    | mem v hv => exact centerPoly_generator_comm A hu hv
    | zero => simp
    | one => simp
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | mul v₁ v₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  | zero => simp
  | one => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁ hy, ih₂ hy]
  | mul u₁ u₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂ hy, ← mul_assoc, ih₁ hy, mul_assoc]

/-- `C_R[A]` is a commutative subsemiring of `Matrix (Fin n) (Fin n) R`. -/
instance instCommSemiringCenterPolySubsemiring (R : Type*) [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    CommSemiring (centerPolySubsemiring R A) where
  mul_comm x y := Subtype.ext (centerPoly_commute A x.2 y.2)

lemma centerPolySubsemiring_commutingSet (R : Type*) [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    CommutingSet (centerPolySubsemiring R A : Set (Matrix (Fin n) (Fin n) R)) :=
  fun _ ha _ hb ↦ centerPoly_commute A ha hb

lemma self_mem_centerPolySubsemiring (R : Type*) [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A ∈ centerPolySubsemiring R A :=
  Subsemiring.subset_closure (Set.mem_insert_iff.mpr (Or.inl rfl))

lemma pow_mem_centerPolySubsemiring (R : Type*) [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    A ^ k ∈ centerPolySubsemiring R A :=
  (centerPolySubsemiring R A).pow_mem (self_mem_centerPolySubsemiring R A) k

lemma scalar_center_mem_centerPolySubsemiring (R : Type*) [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (c : Subsemiring.center R) :
    Matrix.scalar (Fin n) c.1 ∈ centerPolySubsemiring R A :=
  Subsemiring.subset_closure (Set.mem_insert_iff.mpr (Or.inr ⟨c, rfl⟩))

/-- Evaluation of a polynomial `p` over the center `Subsemiring.center R` at a matrix
`M : Matrix (Fin m) (Fin m) R`. -/
noncomputable def centerPolyEval {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p : Polynomial (Subsemiring.center R)) :
    Matrix (Fin m) (Fin m) R :=
  p.eval₂ ((Matrix.scalar (Fin m)).comp (Subsemiring.center R).subtype) M

lemma centerPolyEval_eq_sum {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p : Polynomial (Subsemiring.center R)) :
    centerPolyEval M p =
      ∑ t ∈ p.support, Matrix.scalar (Fin m) (p.coeff t).1 * M ^ t := by
  rw [centerPolyEval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

lemma centerPolyEval_eq_sum_range {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p : Polynomial (Subsemiring.center R))
    {h : ℕ} (hp : p.natDegree ≤ h) :
    centerPolyEval M p =
      ∑ t ∈ Finset.range (h + 1), Matrix.scalar (Fin m) (p.coeff t).1 * M ^ t := by
  rw [centerPolyEval, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp) M]
  rfl

lemma centerPolyEval_mem_centerPolySubsemiring {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p : Polynomial (Subsemiring.center R)) :
    centerPolyEval M p ∈ centerPolySubsemiring R M := by
  rw [centerPolyEval_eq_sum]
  refine Subsemiring.sum_mem _ fun t _ ↦ ?_
  exact (centerPolySubsemiring R M).mul_mem
    (scalar_center_mem_centerPolySubsemiring R M (p.coeff t))
    (pow_mem_centerPolySubsemiring R M t)

lemma centerPolyEval_commute {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p q : Polynomial (Subsemiring.center R)) :
    centerPolyEval M p * centerPolyEval M q = centerPolyEval M q * centerPolyEval M p :=
  centerPoly_commute M
    (centerPolyEval_mem_centerPolySubsemiring M p)
    (centerPolyEval_mem_centerPolySubsemiring M q)

end CenterPolynomials

section KeyExchangeProtocol

/-- Public parameters of the circulant matrix key exchange protocol over a semiring `R`:
a base matrix `M : Matrix (Fin m) (Fin m) R` and a public `n`-tuple `v` of elements in `C_R[M]`. -/
structure KeyExchangePublicParams (R : Type*) [Semiring R] (m n : ℕ) where
  /-- Public base matrix `M ∈ Mat_m(R)`. -/
  M : Matrix (Fin m) (Fin m) R
  /-- Public vector `v ∈ C_R[M]^n`. -/
  v : Fin n → centerPolySubsemiring R M

/-- Public key `pk = A • v` generated from a private circulant matrix `A ∈ Circ_n(ℕ)`. -/
def publicKey {R : Type*} [Semiring R] {m n : ℕ}
    (params : KeyExchangePublicParams R m n) (A : circulantSubsemiring ℕ n) :
    Fin n → centerPolySubsemiring R params.M :=
  let _ := circulantSubmonoidMulAction (centerPolySubsemiring R params.M).toSubmonoid
    (centerPolySubsemiring_commutingSet R params.M) n
  A • params.v

/-- **Correctness of the Key Exchange Protocol**: for any two private circulant matrices
`A, B ∈ Circ_n(ℕ)`, Alice's shared key `A • (B • v)` equals `(A * B) • v = (B * A) • v`
and matches Bob's shared key `B • (A • v)`. -/
theorem shared_key_agreement {R : Type*} [Semiring R] {m n : ℕ}
    (params : KeyExchangePublicParams R m n) (A B : circulantSubsemiring ℕ n) :
    let _ := circulantSubmonoidMulAction (centerPolySubsemiring R params.M).toSubmonoid
      (centerPolySubsemiring_commutingSet R params.M) n
    A • publicKey params B = B • publicKey params A := by
  let _ := circulantSubmonoidMulAction (centerPolySubsemiring R params.M).toSubmonoid
    (centerPolySubsemiring_commutingSet R params.M) n
  change A • (B • params.v) = B • (A • params.v)
  rw [← mul_smul, ← mul_smul, circulantSubsemiring_mul_comm]

/-- **Computational Circulant Action Problem**: given public parameters `(M, v)` and public keys
`pk₁ = A • v` and `pk₂ = B • v`, compute the shared key `(A * B) • v`. -/
def CirculantActionProblem {R : Type*} [Semiring R] {m n : ℕ}
    (params : KeyExchangePublicParams R m n)
    (pk₁ pk₂ shared : Fin n → centerPolySubsemiring R params.M) : Prop :=
  ∃ A B : circulantSubsemiring ℕ n,
    publicKey params A = pk₁ ∧
    publicKey params B = pk₂ ∧
    let _ := circulantSubmonoidMulAction (centerPolySubsemiring R params.M).toSubmonoid
      (centerPolySubsemiring_commutingSet R params.M) n
    (A * B) • params.v = shared

/-- **Circulant Key-Recovery Problem**: given public parameters `(M, v)` and a public key `pk`,
find `C ∈ Circ_n(ℕ)` such that `C • v = pk`. -/
def CirculantKeyRecoveryProblem {R : Type*} [Semiring R] {m n : ℕ}
    (params : KeyExchangePublicParams R m n)
    (pk : Fin n → centerPolySubsemiring R params.M) : Prop :=
  ∃ C : circulantSubsemiring ℕ n, publicKey params C = pk

/-- Solving the key-recovery problem for `pk₁` together with knowledge of `pk₂ = B • v`
solves the computational circulant action problem. -/
theorem keyRecovery_reduces_actionProblem {R : Type*} [Semiring R] {m n : ℕ}
    (params : KeyExchangePublicParams R m n)
    (B : circulantSubsemiring ℕ n)
    (pk₁ : Fin n → centerPolySubsemiring R params.M)
    (hrec : CirculantKeyRecoveryProblem params pk₁) :
    ∃ shared, CirculantActionProblem params pk₁ (publicKey params B) shared := by
  rcases hrec with ⟨C, hC⟩
  let _ := circulantSubmonoidMulAction (centerPolySubsemiring R params.M).toSubmonoid
    (centerPolySubsemiring_commutingSet R params.M) n
  exact ⟨(C * B) • params.v, C, B, hC, rfl, rfl⟩

/-- If `C ∈ Circ_n(ℕ)` recovers Alice's public key `publicKey params A`, then acting by `C` on
Bob's public key `publicKey params B` yields the shared secret `(A * B) • params.v`. -/
theorem keyRecovery_computes_shared_key {R : Type*} [Semiring R] {m n : ℕ}
    (params : KeyExchangePublicParams R m n) (A B C : circulantSubsemiring ℕ n)
    (hC : publicKey params C = publicKey params A) :
    let _ := circulantSubmonoidMulAction (centerPolySubsemiring R params.M).toSubmonoid
      (centerPolySubsemiring_commutingSet R params.M) n
    C • publicKey params B = (A * B) • params.v := by
  let _ := circulantSubmonoidMulAction (centerPolySubsemiring R params.M).toSubmonoid
    (centerPolySubsemiring_commutingSet R params.M) n
  calc
    C • publicKey params B = B • publicKey params C := shared_key_agreement params C B
    _ = B • publicKey params A := by rw [hC]
    _ = B • (A • params.v) := rfl
    _ = (B * A) • params.v := (mul_smul B A params.v).symm
    _ = (A * B) • params.v := by rw [circulantSubsemiring_mul_comm]

end KeyExchangeProtocol

end Papers.arxiv_2505_00664
