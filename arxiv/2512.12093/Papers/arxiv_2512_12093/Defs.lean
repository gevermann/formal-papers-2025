module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$", arXiv:2512.12093 (v1),
   https://arxiv.org/abs/2512.12093. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Block-Type Witt Algebra $B(q)$: Carrier, Grading, and Lie Algebra Structure

Core definitions, $\mathbb{Z}^2$-grading, `DirectSum.Decomposition`, `LieRing` / `LieAlgebra R`
structure, and adjoint `L(0, 0)` identities for the Block-type Witt algebra $B(q)$ over a
commutative ring $R$ with parameter $q \in R$.

## Main declarations

- `Papers.arxiv_2512_12093.BlockWitt`: carrier $\mathbb{Z}^2 \to_0 R$ with basis `L`,
  $\mathbb{Z}^2$-grading `grading`, `DirectSum.Decomposition`, `LieRing`, `LieAlgebra R`, and
  adjoint `L(0, 0)` identities (`lie_L_zero_zero`, `not_lie_L_zero_zero_paper_formula`).
- `Papers.arxiv_2512_12093.blockWitt_nonvacuous`: standing-hypothesis non-vacuity witness
  showing `BlockWitt ℂ q` is a nontrivial Lie `ℂ`-algebra for every `q : ℂ`.

## Source correspondence

- `main.tex` (`arXiv:2512.12093v1`):
  - Section 3: `BlockWitt`, `BlockWitt.L`, `BlockWitt.grading`,
    `BlockWitt.instLieAlgebra`, `BlockWitt.lie_L_L`.

## Formalization Notes

- Section 3 (`main.tex:230`): $[L(m,i), L(0,0)] = -m q\, L(m,i)$ (`BlockWitt.lie_L_zero_zero`),
  refuting the printed formula $-m(i+q) L(m,i)$ (`BlockWitt.not_lie_L_zero_zero_paper_formula`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12093

/-! ### 1. Carrier `BlockWitt` and $\mathbb{Z}^2$-Module Structure -/

/-- Element of the Block-type Witt algebra $B(q)$ over $R$ with parameter $q \in R$, represented by
its finitely supported coordinate function $\mathbb{Z} \times \mathbb{Z} \to_0 R$ in the
homogeneous basis $L(m, i)$. -/
@[ext]
structure BlockWitt (R : Type*) [Zero R] (q : R) where
  /-- Coordinate function recording the coefficients along the homogeneous basis $L(m, i)$. -/
  coeff : ℤ × ℤ →₀ R

namespace BlockWitt

section CarrierAndModule

/-- Canonical equivalence between `BlockWitt R q` and `ℤ × ℤ →₀ R`. -/
def toFinsuppEquiv (R : Type*) [Zero R] (q : R) : BlockWitt R q ≃ (ℤ × ℤ →₀ R) where
  toFun x := x.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `toFinsuppEquiv`. -/
theorem toFinsuppEquiv_def (R : Type*) [Zero R] (q : R) :
    toFinsuppEquiv R q =
      { toFun := coeff, invFun := fun f ↦ ⟨f⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =] theorem toFinsuppEquiv_apply {R : Type*} [Zero R] {q : R} (x : BlockWitt R q) :
    toFinsuppEquiv R q x = x.coeff := rfl

@[simp, grind =] theorem toFinsuppEquiv_symm_apply {R : Type*} [Zero R] {q : R}
    (f : ℤ × ℤ →₀ R) : (toFinsuppEquiv R q).symm f = ⟨f⟩ := rfl

/-- Zero element of `BlockWitt R q`. -/
instance instZero {R : Type*} [Zero R] {q : R} : Zero (BlockWitt R q) := ⟨⟨0⟩⟩

/-- Default element of `BlockWitt R q`. -/
instance instInhabited {R : Type*} [Zero R] {q : R} : Inhabited (BlockWitt R q) := ⟨0⟩

/-- Coordinatewise addition on `BlockWitt R q`. -/
noncomputable instance instAdd {R : Type*} [AddZeroClass R] {q : R} : Add (BlockWitt R q) :=
  ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

/-- Coordinatewise negation on `BlockWitt R q`. -/
noncomputable instance instNeg {R : Type*} [SubNegZeroMonoid R] {q : R} : Neg (BlockWitt R q) :=
  ⟨fun x ↦ ⟨-x.coeff⟩⟩

/-- Coordinatewise subtraction on `BlockWitt R q`. -/
noncomputable instance instSub {R : Type*} [SubNegZeroMonoid R] {q : R} : Sub (BlockWitt R q) :=
  ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

/-- Coordinatewise scalar multiplication on `BlockWitt R q`. -/
noncomputable instance instSMul {S R : Type*} [Zero R] [SMulZeroClass S R] {q : R} :
    SMul S (BlockWitt R q) := ⟨fun s x ↦ ⟨s • x.coeff⟩⟩

@[simp, grind =] theorem zero_coeff {R : Type*} [Zero R] {q : R} :
    (0 : BlockWitt R q).coeff = 0 := rfl

@[simp, grind =] theorem add_coeff {R : Type*} [AddZeroClass R] {q : R} (x y : BlockWitt R q) :
    (x + y).coeff = x.coeff + y.coeff := rfl

@[simp, grind =] theorem neg_coeff {R : Type*} [SubNegZeroMonoid R] {q : R} (x : BlockWitt R q) :
    (-x).coeff = -x.coeff := rfl

@[simp, grind =] theorem sub_coeff {R : Type*} [SubNegZeroMonoid R] {q : R} (x y : BlockWitt R q) :
    (x - y).coeff = x.coeff - y.coeff := rfl

@[simp, grind =] theorem smul_coeff {S R : Type*} [Zero R] [SMulZeroClass S R] {q : R} (s : S)
    (x : BlockWitt R q) : (s • x).coeff = s • x.coeff := rfl

/-- Additive commutative monoid structure on `BlockWitt R q`. -/
noncomputable instance instAddCommMonoid {R : Type*} [AddCommMonoid R] {q : R} :
    AddCommMonoid (BlockWitt R q) :=
  (toFinsuppEquiv R q).injective.addCommMonoid coeff rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `BlockWitt R q`. -/
noncomputable instance instAddCommGroup {R : Type*} [AddCommGroup R] {q : R} :
    AddCommGroup (BlockWitt R q) :=
  (toFinsuppEquiv R q).injective.addCommGroup coeff rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `S`-module structure on `BlockWitt R q` induced by `Module S R`. -/
noncomputable instance instModule {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    {q : R} : Module S (BlockWitt R q) :=
  Function.Injective.module S ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ (toFinsuppEquiv R q).injective
    (fun _ _ ↦ rfl)

/-- Nontriviality of `BlockWitt R q` whenever `R` is nontrivial. -/
instance instNontrivial {R : Type*} [Zero R] [Nontrivial R] {q : R} :
    Nontrivial (BlockWitt R q) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨Finsupp.single (0, 0) a⟩, ⟨Finsupp.single (0, 0) b⟩, fun h ↦
    hab <| by simpa using congrArg (fun x : BlockWitt R q ↦ x.coeff (0, 0)) h⟩

/-- Canonical `R`-linear equivalence between `BlockWitt R q` and `ℤ × ℤ →₀ R`. -/
def toFinsuppLinearEquiv (R : Type*) [Semiring R] (q : R) :
    BlockWitt R q ≃ₗ[R] (ℤ × ℤ →₀ R) :=
  { toFinsuppEquiv R q with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `toFinsuppLinearEquiv`. -/
theorem toFinsuppLinearEquiv_def (R : Type*) [Semiring R] (q : R) :
    toFinsuppLinearEquiv R q =
      { toEquiv := toFinsuppEquiv R q, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem toFinsuppLinearEquiv_apply {R : Type*} [Semiring R] {q : R}
    (x : BlockWitt R q) : toFinsuppLinearEquiv R q x = x.coeff := rfl

@[simp, grind =] theorem toFinsuppLinearEquiv_symm_apply {R : Type*} [Semiring R] {q : R}
    (f : ℤ × ℤ →₀ R) : (toFinsuppLinearEquiv R q).symm f = ⟨f⟩ := rfl

end CarrierAndModule

/-! ### 2. Basis Generators, Universal Property, and Grading -/

section GeneratorsAndExt

/-- Homogeneous basis generator $L(m, i)$ of `BlockWitt R q` at degree $(m, i) \in \mathbb{Z}^2$. -/
noncomputable def L (R : Type*) [Semiring R] (q : R) (m i : ℤ) : BlockWitt R q :=
  ⟨Finsupp.single (m, i) 1⟩

/-- Definitional unfolding of `BlockWitt.L`. -/
theorem L_def (R : Type*) [Semiring R] (q : R) (m i : ℤ) :
    L R q m i = ⟨Finsupp.single (m, i) 1⟩ := rfl

@[simp, grind =] theorem coeff_L {R : Type*} [Semiring R] {q : R} (m i : ℤ) :
    (L R q m i).coeff = Finsupp.single (m, i) 1 := rfl

@[simp, grind =] theorem smul_L_eq_smul_L_iff {R : Type*} [Semiring R] {q : R} {c₁ c₂ : R}
    {m i : ℤ} : c₁ • L R q m i = c₂ • L R q m i ↔ c₁ = c₂ :=
  ⟨fun h ↦ by simpa using congrArg (fun x : BlockWitt R q ↦ x.coeff (m, i)) h, fun h ↦ h ▸ rfl⟩

/-- Every generator `L R q m i` is nonzero over a nontrivial semiring `R`. -/
theorem L_ne_zero {R : Type*} [Semiring R] [Nontrivial R] {q : R} (m i : ℤ) :
    L R q m i ≠ 0 := fun h ↦ by simpa using congrArg (fun x : BlockWitt R q ↦ x.coeff (m, i)) h

/-- The uncurried generator map `(m, i) ↦ L R q m i` is injective over a nontrivial semiring `R`. -/
theorem L_injective {R : Type*} [Semiring R] [Nontrivial R] {q : R} :
    Function.Injective (Function.uncurry (L R q)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Finsupp.single_left_injective one_ne_zero (congrArg coeff h)

/-- Canonical finite-support expansion of `x : BlockWitt R q` in the basis `L R q m i`. -/
theorem eq_sum_L {R : Type*} [Semiring R] {q : R} (x : BlockWitt R q) :
    x = x.coeff.sum fun p c ↦ c • L R q p.1 p.2 := by
  apply BlockWitt.ext
  change x.coeff = (toFinsuppLinearEquiv R q) (x.coeff.sum fun p c ↦ c • L R q p.1 p.2)
  rw [Finsupp.sum, map_sum]
  conv_lhs => rw [← Finsupp.sum_single x.coeff]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Universal `R`-linear map out of `BlockWitt R q` determined by its values on `L R q m i`. -/
noncomputable def liftL {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {q : R}
    (F : ℤ → ℤ → M) : BlockWitt R q →ₗ[R] M :=
  (Finsupp.lift M R (ℤ × ℤ) fun p ↦ F p.1 p.2).comp (toFinsuppLinearEquiv R q).toLinearMap

/-- Definitional unfolding of `BlockWitt.liftL`. -/
theorem liftL_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {q : R}
    (F : ℤ → ℤ → M) : liftL (q := q) F =
      (Finsupp.lift M R (ℤ × ℤ) fun p ↦ F p.1 p.2).comp (toFinsuppLinearEquiv R q).toLinearMap :=
  rfl

@[simp, grind =] theorem liftL_L {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {q : R}
    (F : ℤ → ℤ → M) (m i : ℤ) : liftL (q := q) F (L R q m i) = F m i := by simp [liftL_def]

/-- Two `R`-linear maps out of `BlockWitt R q` agree iff they agree on all `L R q m i`. -/
theorem linearMap_ext_L {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {q : R}
    {φ ψ : BlockWitt R q →ₗ[R] M} (h : ∀ m i : ℤ, φ (L R q m i) = ψ (L R q m i)) : φ = ψ := by
  ext x
  conv_lhs => rw [eq_sum_L x]
  conv_rhs => rw [eq_sum_L x]
  simp only [Finsupp.sum, map_sum, map_smul, h]

/-- Two `R`-bilinear maps out of `BlockWitt R q` agree iff they agree on all generator pairs. -/
theorem bilinearMap_ext_L {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : R}
    {φ ψ : BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] M}
    (h : ∀ m i n j : ℤ, φ (L R q m i) (L R q n j) = ψ (L R q m i) (L R q n j)) : φ = ψ :=
  linearMap_ext_L fun m i ↦ linearMap_ext_L (h m i)

end GeneratorsAndExt

section Grading

/-- Homogeneous $\mathbb{Z} \times \mathbb{Z}$-grading on `BlockWitt R q`, whose degree-`d`
component consists of elements supported within `{d}`. -/
def grading (R : Type*) [Semiring R] (q : R) : ℤ × ℤ → Submodule R (BlockWitt R q) := fun d ↦
  { carrier := {x : BlockWitt R q | ∀ p : ℤ × ℤ, p ≠ d → x.coeff p = 0}
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun ha hb p hp ↦ by simp [ha p hp, hb p hp]
    smul_mem' := fun _ _ hx p hp ↦ by simp [hx p hp] }

/-- Definitional unfolding of `BlockWitt.grading`. -/
theorem grading_def (R : Type*) [Semiring R] (q : R) (d : ℤ × ℤ) :
    grading R q d =
      { carrier := {x : BlockWitt R q | ∀ p : ℤ × ℤ, p ≠ d → x.coeff p = 0},
        zero_mem' := fun _ _ ↦ rfl, add_mem' := fun ha hb p hp ↦ by simp [ha p hp, hb p hp],
        smul_mem' := fun _ _ hx p hp ↦ by simp [hx p hp] } := rfl

@[simp, grind =] theorem mem_grading_iff {R : Type*} [Semiring R] {q : R} {d : ℤ × ℤ}
    {x : BlockWitt R q} : x ∈ grading R q d ↔ ∀ p : ℤ × ℤ, p ≠ d → x.coeff p = 0 := by
  rw [grading_def]; rfl

/-- Each generator `L R q m i` belongs to `grading R q (m, i)`. -/
theorem L_mem_grading {R : Type*} [Semiring R] {q : R} (m i : ℤ) :
    L R q m i ∈ grading R q (m, i) := by
  rw [mem_grading_iff]; exact fun _ hp ↦ Finsupp.single_eq_of_ne' hp.symm

/-- Any element in `grading R q (m, i)` equals `x.coeff (m, i) • L R q m i`. -/
theorem eq_coeff_smul_L_of_mem_grading {R : Type*} [Semiring R] {q : R} {m i : ℤ}
    {x : BlockWitt R q} (hx : x ∈ grading R q (m, i)) : x = x.coeff (m, i) • L R q m i := by
  rw [mem_grading_iff] at hx
  ext p; rcases eq_or_ne p (m, i) with rfl | hp
  · simp
  · simp [hx p hp, Finsupp.single_eq_of_ne' hp.symm]

/-- An element belongs to `grading R q (m, i)` iff it is an `R`-scalar multiple of `L R q m i`. -/
theorem eq_smul_L_of_mem_grading {R : Type*} [Semiring R] {q : R} {m i : ℤ}
    {x : BlockWitt R q} : x ∈ grading R q (m, i) ↔ ∃ c : R, x = c • L R q m i :=
  ⟨fun hx ↦ ⟨x.coeff (m, i), eq_coeff_smul_L_of_mem_grading hx⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ Submodule.smul_mem _ c (L_mem_grading m i)⟩

/-- Every homogeneous component `grading R q (m, i)` is the `R`-span of `L R q m i`. -/
theorem grading_eq_span_L {R : Type*} [Semiring R] (q : R) (m i : ℤ) :
    grading R q (m, i) = Submodule.span R {L R q m i} := by
  ext x; rw [eq_smul_L_of_mem_grading, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Internal direct-sum decomposition of `BlockWitt R q` into `grading R q`. -/
noncomputable instance instDecompositionGrading (R : Type*) [Semiring R] (q : R) :
    DirectSum.Decomposition (grading R q) :=
  DirectSum.Decomposition.ofLinearMap (grading R q)
    (liftL (q := q) fun m i ↦
      DirectSum.lof R (ℤ × ℤ) (fun d ↦ ↥(grading R q d)) (m, i) ⟨L R q m i, L_mem_grading m i⟩)
    (linearMap_ext_L fun _ _ ↦ by simp)
    (DirectSum.linearMap_ext R fun ⟨m, i⟩ ↦ LinearMap.ext fun x ↦ by
      have hx : x = x.1.coeff (m, i) • ⟨L R q m i, L_mem_grading m i⟩ :=
        Subtype.ext (eq_coeff_smul_L_of_mem_grading x.2)
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [SetLike.mk_smul_mk, LinearMap.coe_comp, Function.comp_apply,
        DirectSum.coeLinearMap_lof, map_smul, liftL_L, LinearMap.id_comp]
      rw [← map_smul]; rfl)

end Grading

/-! ### 3. Lie Algebra Structure on `BlockWitt R q` -/

section LieStructure

/-- Bilinear Lie bracket map on `BlockWitt R q` sending `(L(m, i), L(n, j))` to
`((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • L(m + n, i + j)`. -/
noncomputable def bracketMap (R : Type*) [CommRing R] (q : R) :
    BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q :=
  liftL fun m i ↦ liftL fun n j ↦
    ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • L R q (m + n) (i + j)

/-- Definitional unfolding of `BlockWitt.bracketMap`. -/
theorem bracketMap_def (R : Type*) [CommRing R] (q : R) :
    bracketMap R q = liftL fun m i ↦ liftL fun n j ↦
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • L R q (m + n) (i + j) := rfl

private lemma bracketMap_L_L {R : Type*} [CommRing R] (q : R) (m i n j : ℤ) :
    bracketMap R q (L R q m i) (L R q n j) =
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • L R q (m + n) (i + j) := by
  simp [bracketMap_def]

private lemma finset_sum_skew_self {α M : Type*} [AddCommGroup M] (s : Finset α)
    (f : α → α → M) (hdiag : ∀ a : α, f a a = 0) (hskew : ∀ a b : α, f a b + f b a = 0) :
    (∑ a ∈ s, ∑ b ∈ s, f a b) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, hdiag a, zero_add, ih, add_zero]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun b _ ↦ hskew a b

/-- `BlockWitt.bracketMap R q` is alternating over any commutative ring `R`. -/
theorem bracketMap_self {R : Type*} [CommRing R] (q : R) (x : BlockWitt R q) :
    bracketMap R q x x = 0 := by
  conv_lhs => rw [eq_sum_L x]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum]
  refine finset_sum_skew_self x.coeff.support
    (fun p₁ p₂ ↦ x.coeff p₁ • x.coeff p₂ • bracketMap R q (L R q p₂.1 p₂.2) (L R q p₁.1 p₁.2))
    ?_ ?_
  · intro ⟨m, i⟩; dsimp only; rw [bracketMap_L_L, sub_self, zero_smul, smul_zero, smul_zero]
  · intro ⟨m, i⟩ ⟨n, j⟩; dsimp only
    rw [bracketMap_L_L, bracketMap_L_L, smul_smul, smul_smul, smul_smul, smul_smul,
      show n + m = m + n by abel, show j + i = i + j by abel, ← add_smul]
    have h0 : x.coeff (m, i) * x.coeff (n, j) * ((m : R) * ((j : R) + q) - (n : R) * ((i : R) + q))
        + x.coeff (n, j) * x.coeff (m, i) * ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) =
        0 := by ring
    rw [h0, zero_smul]

private noncomputable def jacobiatorMap (R : Type*) [CommRing R] (q : R) :
    BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦ bracketMap R q x (bracketMap R q y z) -
          bracketMap R q (bracketMap R q x y) z - bracketMap R q y (bracketMap R q x z)
        map_add' := fun _ _ ↦ by simp only [map_add]; abel
        map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply, smul_sub] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_sub])

/-- `BlockWitt.bracketMap R q` satisfies the Leibniz Jacobi identity over any commutative ring. -/
theorem bracketMap_leibniz {R : Type*} [CommRing R] (q : R) (x y z : BlockWitt R q) :
    bracketMap R q x (bracketMap R q y z) =
      bracketMap R q (bracketMap R q x y) z + bracketMap R q y (bracketMap R q x z) := by
  have hj : jacobiatorMap R q = 0 :=
    linearMap_ext_L fun m i ↦ bilinearMap_ext_L fun n j p l ↦ by
      simp only [jacobiatorMap, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.zero_apply, bracketMap_L_L, map_smul, LinearMap.smul_apply, smul_smul,
        show m + (n + p) = m + n + p by abel, show i + (j + l) = i + j + l by abel,
        show n + (m + p) = m + n + p by abel, show j + (i + l) = i + j + l by abel, ← sub_smul]
      rw [show (((p : R) * ((j : R) + q) - (n : R) * ((l : R) + q)) *
            (((n + p : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + l : ℤ) : R) + q)) -
          ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) *
            ((p : R) * (((i + j : ℤ) : R) + q) - ((m + n : ℤ) : R) * ((l : R) + q)) -
          ((p : R) * ((i : R) + q) - (m : R) * ((l : R) + q)) *
            (((m + p : ℤ) : R) * ((j : R) + q) - (n : R) * (((i + l : ℤ) : R) + q))) = 0
        by push_cast; ring, zero_smul]
  have hval := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hj x) y) z
  simp only [jacobiatorMap, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply] at hval
  exact eq_of_sub_eq_zero (by rw [← hval]; abel)

/-- Lie bracket operation on `BlockWitt R q` induced by `BlockWitt.bracketMap`. -/
noncomputable instance instBracket {R : Type*} [CommRing R] {q : R} :
    Bracket (BlockWitt R q) (BlockWitt R q) := ⟨fun x y ↦ bracketMap R q x y⟩

@[simp, grind =] theorem bracketMap_apply {R : Type*} [CommRing R] {q : R}
    (x y : BlockWitt R q) : bracketMap R q x y = ⁅x, y⁆ := rfl

/-- Lie ring structure on `BlockWitt R q` over any commutative ring `R`. -/
noncomputable instance instLieRing {R : Type*} [CommRing R] {q : R} :
    LieRing (BlockWitt R q) where
  add_lie _ _ _ := by simp only [← bracketMap_apply, map_add, LinearMap.add_apply]
  lie_add _ _ _ := by simp only [← bracketMap_apply, map_add]
  lie_self := bracketMap_self q
  leibniz_lie := bracketMap_leibniz q

/-- Lie `R`-algebra structure on `BlockWitt R q` over any commutative ring `R`. -/
noncomputable instance instLieAlgebra {R : Type*} [CommRing R] {q : R} :
    LieAlgebra R (BlockWitt R q) where
  lie_smul _ _ _ := by simp only [← bracketMap_apply, map_smul]

/-- Defining Lie bracket: `⁅L(m, i), L(n, j)⁆ = (n(i + q) - m(j + q)) • L(m + n, i + j)`. -/
@[simp, grind =] theorem lie_L_L {R : Type*} [CommRing R] {q : R} (m i n j : ℤ) :
    ⁅L R q m i, L R q n j⁆ =
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • L R q (m + n) (i + j) :=
  bracketMap_L_L q m i n j

/-- Adjoint action of `L(0, 0)` on the right: `⁅L(m, i), L(0, 0)⁆ = -((m : R) * q) • L(m, i)`. -/
theorem lie_L_zero_zero {R : Type*} [CommRing R] {q : R} (m i : ℤ) :
    ⁅L R q m i, L R q 0 0⁆ = -((m : R) * q) • L R q m i := by
  rw [lie_L_L, add_zero, add_zero, Int.cast_zero, zero_mul, zero_add, zero_sub]

/-- Adjoint action of `L(0, 0)` on the left: `⁅L(0, 0), L(m, i)⁆ = ((m : R) * q) • L(m, i)`. -/
theorem lie_zero_zero_L {R : Type*} [CommRing R] {q : R} (m i : ℤ) :
    ⁅L R q 0 0, L R q m i⁆ = ((m : R) * q) • L R q m i := by
  rw [lie_L_L, zero_add, zero_add, Int.cast_zero, zero_mul, zero_add, sub_zero]

/-- Disproof of the source formula at `main.tex:230`: over `ℂ` at `q = 0, m = 1, i = 1`,
`⁅L(1, 1), L(0, 0)⁆ = 0 ≠ -(1 * (1 + 0)) • L(1, 1)`. -/
theorem not_lie_L_zero_zero_paper_formula :
    ¬ ∀ (q : ℂ) (m i : ℤ),
      ⁅L ℂ q m i, L ℂ q 0 0⁆ = -((m : ℂ) * ((i : ℂ) + q)) • L ℂ q m i := by
  intro h; have h1 := h 0 1 1; rw [lie_L_zero_zero] at h1; simp [L_ne_zero] at h1

/-- Generators along the vertical axis `m = 0` commute: `⁅L(0, i), L(0, j)⁆ = 0`. -/
@[grind =] theorem lie_L_zero_L_zero {R : Type*} [CommRing R] {q : R} (i j : ℤ) :
    ⁅L R q 0 i, L R q 0 j⁆ = 0 := by simp

/-- When `q = (r : R)` for `r : ℤ`, the generator `L(0, -r)` is central on the left. -/
theorem lie_L_zero_neg_int_left {R : Type*} [CommRing R] (r : ℤ) (x : BlockWitt R (r : R)) :
    ⁅L R (r : R) 0 (-r), x⁆ = 0 := by
  let h0 : BlockWitt R (r : R) →ₗ[R] BlockWitt R (r : R) :=
    { toFun := fun y ↦ ⁅L R (r : R) 0 (-r), y⁆
      map_add' := fun _ _ ↦ lie_add _ _ _
      map_smul' := fun _ _ ↦ lie_smul _ _ _ }
  exact DFunLike.congr_fun
    (linearMap_ext_L (φ := h0) (ψ := 0) fun _ _ ↦ by simp [h0, lie_L_L]) x

/-- When `q = (r : R)` for `r : ℤ`, the generator `L(0, -r)` is central on the right. -/
theorem lie_L_zero_neg_int_right {R : Type*} [CommRing R] (r : ℤ) (x : BlockWitt R (r : R)) :
    ⁅x, L R (r : R) 0 (-r)⁆ = 0 := by rw [← lie_skew, lie_L_zero_neg_int_left, neg_zero]

/-- Compatibility of the Lie bracket on `BlockWitt R q` with `BlockWitt.grading`. -/
theorem lie_mem_grading {R : Type*} [CommRing R] {q : R} {d₁ d₂ : ℤ × ℤ}
    {x y : BlockWitt R q} (hx : x ∈ grading R q d₁) (hy : y ∈ grading R q d₂) :
    ⁅x, y⁆ ∈ grading R q (d₁ + d₂) := by
  rcases d₁ with ⟨m, i⟩; rcases d₂ with ⟨n, j⟩
  obtain ⟨c₁, rfl⟩ := eq_smul_L_of_mem_grading.mp hx
  obtain ⟨c₂, rfl⟩ := eq_smul_L_of_mem_grading.mp hy
  rw [smul_lie, lie_smul, lie_L_L]
  exact Submodule.smul_mem _ c₁
    (Submodule.smul_mem _ c₂ (Submodule.smul_mem _ _ (L_mem_grading (m + n) (i + j))))

end LieStructure

end BlockWitt

/-! ### 4. Standing-Hypothesis Non-Vacuity Witness -/

/-- Standing-hypothesis non-vacuity for `BlockWitt`: for every `q : ℂ`, `BlockWitt ℂ q` is a
nontrivial Lie `ℂ`-algebra graded by `ℤ × ℤ` (`DirectSum.Decomposition`), and its basis elements
generate nonzero brackets. -/
theorem blockWitt_nonvacuous (q : ℂ) :
    Nontrivial (BlockWitt ℂ q) ∧
      ∃ x y : BlockWitt ℂ q, ⁅x, y⁆ ≠ 0 := by
  refine ⟨inferInstance, BlockWitt.L ℂ q 1 0, BlockWitt.L ℂ q 1 1, ?_⟩
  rw [BlockWitt.lie_L_L]
  have hc : ((1 : ℤ) : ℂ) * (((0 : ℤ) : ℂ) + q) - ((1 : ℤ) : ℂ) * (((1 : ℤ) : ℂ) + q) = -1 := by
    push_cast; ring
  rw [hc, neg_one_smul, neg_ne_zero]
  exact BlockWitt.L_ne_zero (1 + 1) (0 + 1)

end Papers.arxiv_2512_12093
