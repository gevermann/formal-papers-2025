module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Stratified Algebra",
   arXiv:2505.18863 (v1), https://arxiv.org/abs/2505.18863. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Abel

/-!
# Axioms and Hierarchy of Stratified Algebras

This module formalizes Section 1 of Stanislav Semenov, *Stratified Algebra* (`arXiv:2505.18863v1`):
disjoint decompositions into nonempty strata, the four structural axioms `(SA1)`–`(SA4)`,
left-associated products, the Layered Permutation Symmetry operator `lps`, the equivalence between
`(SA3)` and vanishing of `lps` under `(SA2)`, the hierarchy of weak/symmetric/fully stratified
algebras, and stratum-stable versus stratum-breaking propagation dynamics.

## Main declarations

* `Stratification`: a partition of an ambient carrier `X` into pairwise disjoint nonempty strata
  `V α` indexed by `α : Λ`.
* `leftAssoc`: left-associated iterated product `((b * a₁) * a₂) * ⋯ * aₘ` implemented via
  `List.foldl`.
* `lps`: the Layered Permutation Symmetry operator `lps mul a b c = (a * b) * c - (a * c) * b`.
* `SatisfiesSA1`, `SatisfiesSA2`, `SatisfiesSA3`, `SatisfiesSA4`: the four axioms of stratified
  algebras.
* `sa3_iff_lps_eq_zero`: equivalence between `(SA3)` (invariance under all permutations
  `Equiv.Perm (Fin m)`) and vanishing of `lps` across distinct strata in the presence of `(SA2)`.
* `IsWeakStratifiedAlgebra`, `IsSymmetricStratifiedAlgebra`, `IsFullyStratifiedAlgebra`:
  the three-level hierarchy of stratified algebras.
* `IsStratumStable`, `IsStratumBreaking`, `IsStratumStableSubalgebra`: stratum-stability,
  stratum-breaking propagation, and closed subalgebras.

## Source correspondence

* Section 1 (Definition: Stratified Algebra): `Stratification`, `leftAssoc`, `SatisfiesSA1`,
  `SatisfiesSA2`, `SatisfiesSA3`, `lps`, `sa3_iff_lps_eq_zero`, `SatisfiesSA4`.
* Section 1 (Hierarchies of Stratified Algebras): `IsWeakStratifiedAlgebra`,
  `IsSymmetricStratifiedAlgebra`, `IsFullyStratifiedAlgebra`.
* Section 1 (Stratum-Stability vs. Stratum-Breaking): `IsStratumStable`, `IsStratumBreaking`,
  `IsStratumStableSubalgebra`, `stratumBreaking_pair`, `stratumStable_extension`,
  `stratumBreaking_foreign`.
-/

@[expose] public section

namespace Papers.arxiv_2505_18863

/-! ### Disjoint Decomposition into Strata -/

/-- A stratification of a carrier `X` indexed by `Λ` is a family of nonempty, pairwise disjoint
subsets `V α` covering `X`. -/
@[ext]
structure Stratification (Λ : Type*) (X : Type*) where
  /-- The stratum indexed by `α : Λ`. -/
  V : Λ → Set X
  /-- Every stratum is nonempty. -/
  nonempty : ∀ α : Λ, (V α).Nonempty
  /-- Distinct strata are pairwise disjoint. -/
  pairwiseDisjoint : ∀ ⦃α β : Λ⦄, α ≠ β → Disjoint (V α) (V β)
  /-- The strata cover the entire ambient space `X`. -/
  cover : (⋃ α : Λ, V α) = Set.univ

namespace Stratification

variable {Λ X : Type*} (S : Stratification Λ X)

/-- Every element of `X` lies in at least one stratum. -/
theorem exists_mem (x : X) : ∃ α : Λ, x ∈ S.V α := by
  have hx : x ∈ (⋃ α : Λ, S.V α) := by simp [S.cover]
  exact Set.mem_iUnion.mp hx

/-- Strata membership is unique: if `x ∈ S.V α` and `x ∈ S.V β`, then `α = β`. -/
theorem eq_of_mem {x : X} {α β : Λ} (hα : x ∈ S.V α) (hβ : x ∈ S.V β) : α = β := by
  by_contra hne
  exact Set.disjoint_left.mp (S.pairwiseDisjoint hne) hα hβ

/-- Every element `x : X` has a unique stratum index. -/
theorem existsUnique_mem (x : X) : ∃! α : Λ, x ∈ S.V α := by
  obtain ⟨α, hα⟩ := S.exists_mem x
  exact ⟨α, hα, fun β hβ ↦ S.eq_of_mem hβ hα⟩

end Stratification

/-! ### Left-Associated Products and the Layered Permutation Symmetry Operator -/

/-- The left-associated product `((b * a₁) * a₂) * ⋯ * aₘ` of a base element `b` acted on from
the right by a list `as` of elements under binary operation `mul`. -/
def leftAssoc {X : Type*} (mul : X → X → X) (b : X) (as : List X) : X :=
  as.foldl mul b

theorem leftAssoc_def {X : Type*} (mul : X → X → X) (b : X) (as : List X) :
    leftAssoc mul b as = as.foldl mul b :=
  rfl

@[simp]
theorem leftAssoc_nil {X : Type*} (mul : X → X → X) (b : X) :
    leftAssoc mul b [] = b :=
  rfl

@[simp]
theorem leftAssoc_cons {X : Type*} (mul : X → X → X) (b a : X) (as : List X) :
    leftAssoc mul b (a :: as) = leftAssoc mul (mul b a) as :=
  rfl

@[simp]
theorem leftAssoc_append {X : Type*} (mul : X → X → X) (b : X) (as bs : List X) :
    leftAssoc mul b (as ++ bs) = leftAssoc mul (leftAssoc mul b as) bs :=
  List.foldl_append

/-- The Layered Permutation Symmetry operator
`\mathrm{LPS}(a, b, c) := (a * b) * c - (a * c) * b`. -/
def lps {X : Type*} [Sub X] (mul : X → X → X) (a b c : X) : X :=
  mul (mul a b) c - mul (mul a c) b

theorem lps_def {X : Type*} [Sub X] (mul : X → X → X) (a b c : X) :
    lps mul a b c = mul (mul a b) c - mul (mul a c) b :=
  rfl

@[simp]
theorem lps_eq_zero_iff {X : Type*} [AddGroup X] (mul : X → X → X) (a b c : X) :
    lps mul a b c = 0 ↔ mul (mul a b) c = mul (mul a c) b :=
  sub_eq_zero

/-! ### Axioms (SA1)–(SA4) of Stratified Algebras -/

/-- **(SA1) Local Algebraic Structure**: every stratum `S.V α` is closed under `mul`, and the
restricted operation on `S.V α` is commutative and associative. -/
def SatisfiesSA1 {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X) : Prop :=
  ∀ α : Λ,
    (∀ a ∈ S.V α, ∀ b ∈ S.V α, mul a b ∈ S.V α) ∧
    (∀ a ∈ S.V α, ∀ b ∈ S.V α, mul a b = mul b a) ∧
    (∀ a ∈ S.V α, ∀ b ∈ S.V α, ∀ c ∈ S.V α, mul (mul a b) c = mul a (mul b c))

/-- **(SA2) Cross-Layer Asymmetry**: for `a ∈ S.V α` and `b ∈ S.V β` with `α ≠ β`, the product
`mul a b` lies in a new stratum outside `S.V α ∪ S.V β`, `mul a b ≠ mul b a`, and `mul` fails
associativity across strata. -/
def SatisfiesSA2 {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X) : Prop :=
  ∀ {α β : Λ}, α ≠ β → ∀ a ∈ S.V α, ∀ b ∈ S.V β,
    mul a b ∉ S.V α ∪ S.V β ∧
    (∃ γ : Λ, γ ≠ α ∧ γ ≠ β ∧ mul a b ∈ S.V γ) ∧
    mul a b ≠ mul b a ∧
    (∃ δ : Λ, ∃ c ∈ S.V δ, mul (mul a b) c ≠ mul a (mul b c))

/-- **(SA3) Layered Permutation Symmetry**: for `b ∈ S.V β` and any finite sequence
`a : Fin m → X` in `S.V α` (`α ≠ β`), the left-associated product `b * a₁ * ⋯ * aₘ` is
invariant under every permutation `σ : Equiv.Perm (Fin m)`. -/
def SatisfiesSA3 {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X) : Prop :=
  ∀ {α β : Λ}, α ≠ β → ∀ b ∈ S.V β, ∀ (m : ℕ) (a : Fin m → X),
    (∀ i : Fin m, a i ∈ S.V α) → ∀ σ : Equiv.Perm (Fin m),
      leftAssoc mul b (List.ofFn a) = leftAssoc mul b (List.ofFn (a ∘ σ))

/-- **(SA4) Stratum-Bracketing Sensitivity**: for `b ∈ S.V β` and `a : Fin m → X` in `S.V α`
(`α ≠ β`) with `1 ≤ l < m - 1` (splitting `a` into `l` elements `a₀, …, a_{l-1}` on the left and
`m - l` elements `a_l, …, a_{m-1}` on the right), splitting the product at `l` differs from the
fully left-associated product and projects into a third stratum `S.V γ` (`γ ≠ α, β`). -/
def SatisfiesSA4 {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X) : Prop :=
  ∀ {α β : Λ}, α ≠ β → ∀ b ∈ S.V β, ∀ (m l : ℕ) (a : Fin m → X),
    (∀ i : Fin m, a i ∈ S.V α) → 1 ≤ l → l < m - 1 →
      ∃ hl1 : l < m,
        let leftPart := leftAssoc mul b (List.ofFn fun i : Fin l ↦
          a ⟨i.1, Nat.lt_trans i.isLt hl1⟩)
        let rightTail := List.ofFn fun i : Fin (m - (l + 1)) ↦
          a ⟨l + 1 + i.1, by omega⟩
        let rightPart := leftAssoc mul (a ⟨l, hl1⟩) rightTail
        let bracketed := mul leftPart rightPart
        bracketed ≠ leftAssoc mul b (List.ofFn a) ∧
        ∃ γ : Λ, γ ≠ α ∧ γ ≠ β ∧ bracketed ∈ S.V γ

/-! ### Equivalence Between `(SA3)` and Vanishing of `lps` -/

/-- Under `(SA2)`, acting repeatedly on `b ∈ S.V β` (`β ≠ α`) by elements of `S.V α` keeps the
iterated product strictly outside `S.V α`. -/
theorem leftAssoc_not_mem_of_sa2 {Λ X : Type*} {S : Stratification Λ X} {mul : X → X → X}
    (hsa2 : SatisfiesSA2 S mul) {α β : Λ} (hαβ : α ≠ β) {b : X} (hb : b ∈ S.V β)
    {as : List X} (has : ∀ x ∈ as, x ∈ S.V α) :
    ∃ γ : Λ, γ ≠ α ∧ leftAssoc mul b as ∈ S.V γ := by
  induction as generalizing β b with
  | nil =>
      exact ⟨β, hαβ.symm, hb⟩
  | cons a rest ih =>
      have ha : a ∈ S.V α := has a (List.mem_cons_self ..)
      obtain ⟨_, ⟨γ₂, _, hγ₂α, hba'⟩, _, _⟩ := hsa2 hαβ.symm b hb a ha
      exact ih hγ₂α.symm hba' (fun x hx ↦ has x (List.mem_cons_of_mem a hx))

/-- Under `(SA2)` and local swap symmetry `(x * y) * z = (x * z) * y` for `x ∉ S.V α` and
`y, z ∈ S.V α`, `leftAssoc mul b as` is invariant under list permutations `List.Perm`. -/
theorem leftAssoc_perm_of_swap {Λ X : Type*} {S : Stratification Λ X} {mul : X → X → X}
    (hsa2 : SatisfiesSA2 S mul)
    (hswap : ∀ {α γ : Λ}, α ≠ γ → ∀ x ∈ S.V γ, ∀ y ∈ S.V α, ∀ z ∈ S.V α,
      mul (mul x y) z = mul (mul x z) y)
    {α β : Λ} (hαβ : α ≠ β) {b : X} (hb : b ∈ S.V β)
    {as bs : List X} (hperm : as.Perm bs) (has : ∀ x ∈ as, x ∈ S.V α) :
    leftAssoc mul b as = leftAssoc mul b bs := by
  induction hperm generalizing β b with
  | nil => rfl
  | cons x hperm' ih =>
      have hx : x ∈ S.V α := has x (List.mem_cons_self ..)
      obtain ⟨_, ⟨γ, _, hγα, hbx⟩, _, _⟩ := hsa2 hαβ.symm b hb x hx
      exact ih hγα.symm hbx (fun y hy ↦ has y (List.mem_cons_of_mem x hy))
  | swap x y l =>
      have hy : y ∈ S.V α := has y (List.mem_cons_self ..)
      have hx : x ∈ S.V α := has x (List.mem_cons_of_mem y (List.mem_cons_self ..))
      simp only [leftAssoc_cons]
      rw [hswap hαβ b hb y hy x hx]
  | trans h₁ h₂ ih₁ ih₂ =>
      have hbs : ∀ x ∈ _, x ∈ S.V α := fun x hx ↦ has x (h₁.mem_iff.mpr hx)
      exact (ih₁ hαβ hb has).trans (ih₂ hαβ hb hbs)

/-- **Proposition (Section 1)**: In an additive group carrier `X` satisfying `(SA2)`, axiom `(SA3)`
holds if and only if `\mathrm{LPS}(a, b, c) = 0` for all `a ∈ S.V α`, `b, c ∈ S.V β` with
`α ≠ β`. -/
theorem sa3_iff_lps_eq_zero {Λ X : Type*} [AddGroup X]
    {S : Stratification Λ X} {mul : X → X → X} (hsa2 : SatisfiesSA2 S mul) :
    SatisfiesSA3 S mul ↔
      ∀ {α β : Λ}, α ≠ β → ∀ a ∈ S.V α, ∀ b ∈ S.V β, ∀ c ∈ S.V β,
        lps mul a b c = 0 := by
  constructor
  · intro hsa3 α β hαβ a ha b hb c hc
    rw [lps_eq_zero_iff]
    let f : Fin 2 → X := ![b, c]
    have hf : ∀ i : Fin 2, f i ∈ S.V β := by
      intro i
      fin_cases i <;> assumption
    have hperm := hsa3 hαβ.symm a ha 2 f hf (Equiv.swap 0 1)
    simpa [f, leftAssoc] using hperm
  · intro hlps α β hαβ b hb m a ha σ
    have hswap : ∀ {α' γ' : Λ}, α' ≠ γ' → ∀ x ∈ S.V γ', ∀ y ∈ S.V α', ∀ z ∈ S.V α',
        mul (mul x y) z = mul (mul x z) y := by
      intro α' γ' hαγ x hx y hy z hz
      exact (lps_eq_zero_iff mul x y z).mp (hlps hαγ.symm x hx y hy z hz)
    have hlistPerm : (List.ofFn a).Perm (List.ofFn (a ∘ σ)) := by
      simpa [Function.comp_def] using (Equiv.Perm.ofFn_comp_perm σ a).symm
    exact leftAssoc_perm_of_swap hsa2 hswap hαβ hb hlistPerm (by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      exact ha i)

/-! ### Hierarchies of Stratified Algebras -/

/-- A *weak stratified algebra* satisfies `(SA1)` and `(SA2)`. -/
def IsWeakStratifiedAlgebra {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X) : Prop :=
  SatisfiesSA1 S mul ∧ SatisfiesSA2 S mul

/-- A *symmetric stratified algebra* satisfies `(SA1)`, `(SA2)`, and `(SA3)`. -/
def IsSymmetricStratifiedAlgebra {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X) : Prop :=
  SatisfiesSA1 S mul ∧ SatisfiesSA2 S mul ∧ SatisfiesSA3 S mul

/-- A *fully stratified algebra* satisfies `(SA1)`, `(SA2)`, `(SA3)`, and `(SA4)`. -/
def IsFullyStratifiedAlgebra {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X) : Prop :=
  SatisfiesSA1 S mul ∧ SatisfiesSA2 S mul ∧ SatisfiesSA3 S mul ∧ SatisfiesSA4 S mul

theorem IsFullyStratifiedAlgebra.toSymmetric {Λ X : Type*} {S : Stratification Λ X}
    {mul : X → X → X} (h : IsFullyStratifiedAlgebra S mul) :
    IsSymmetricStratifiedAlgebra S mul :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem IsSymmetricStratifiedAlgebra.toWeak {Λ X : Type*} {S : Stratification Λ X}
    {mul : X → X → X} (h : IsSymmetricStratifiedAlgebra S mul) :
    IsWeakStratifiedAlgebra S mul :=
  ⟨h.1, h.2.1⟩

/-! ### Stratum-Stability, Stratum-Breaking Propagation, and Subalgebras -/

/-- A non-empty left-associated product `a₀ * a₁ * ⋯ * aₖ` with `aᵢ ∈ S.V (idx i)` is
*stratum-stable* if its result lies in the union `⋃ i, S.V (idx i)` of the operand strata. -/
def IsStratumStable {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X)
    {k : ℕ} (a : Fin (k + 1) → X) (idx : Fin (k + 1) → Λ) : Prop :=
  leftAssoc mul (a 0) (List.ofFn fun i : Fin k ↦ a i.succ) ∈ ⋃ i : Fin (k + 1), S.V (idx i)

/-- A product expression is *stratum-breaking* if it is not stratum-stable. -/
def IsStratumBreaking {Λ X : Type*} (S : Stratification Λ X) (mul : X → X → X)
    {k : ℕ} (a : Fin (k + 1) → X) (idx : Fin (k + 1) → Λ) : Prop :=
  ¬ IsStratumStable S mul a idx

/-- **Propagation Dynamics (Part 1)**: under `(SA2)`, any binary product of elements from
distinct strata is stratum-breaking. -/
theorem stratumBreaking_pair {Λ X : Type*} {S : Stratification Λ X} {mul : X → X → X}
    (hsa2 : SatisfiesSA2 S mul) {α β : Λ} (hαβ : α ≠ β) {a b : X}
    (ha : a ∈ S.V α) (hb : b ∈ S.V β) :
    IsStratumBreaking S mul ![a, b] ![α, β] := by
  intro hstab
  rw [IsStratumStable, Set.mem_iUnion] at hstab
  rcases hstab with ⟨i, hi⟩
  obtain ⟨hout, _, _, _⟩ := hsa2 hαβ a ha b hb
  fin_cases i
  · exact hout (Set.mem_union_left _ (by simpa [leftAssoc] using hi))
  · exact hout (Set.mem_union_right _ (by simpa [leftAssoc] using hi))

/-- **Propagation Dynamics (Part 2)**: under `(SA1)`, once a product enters `S.V γ` and all
subsequent operands lie in `S.V γ`, the extended left-associated product remains in `S.V γ`. -/
theorem stratumStable_extension {Λ X : Type*} {S : Stratification Λ X} {mul : X → X → X}
    (hsa1 : SatisfiesSA1 S mul) {γ : Λ} {x : X} (hx : x ∈ S.V γ)
    {as : List X} (has : ∀ y ∈ as, y ∈ S.V γ) :
    leftAssoc mul x as ∈ S.V γ := by
  induction as generalizing x with
  | nil => exact hx
  | cons a rest ih =>
      have ha : a ∈ S.V γ := has a (List.mem_cons_self ..)
      have hxa : mul x a ∈ S.V γ := (hsa1 γ).1 x hx a ha
      exact ih hxa (fun y hy ↦ has y (List.mem_cons_of_mem a hy))

/-- **Propagation Dynamics (Part 3)**: under `(SA2)`, multiplying an element of `S.V γ` by a
foreign element from `S.V δ` (`δ ≠ γ`) exits `S.V γ ∪ S.V δ`. -/
theorem stratumBreaking_foreign {Λ X : Type*} {S : Stratification Λ X} {mul : X → X → X}
    (hsa2 : SatisfiesSA2 S mul) {γ δ : Λ} (hγδ : γ ≠ δ) {x y : X}
    (hx : x ∈ S.V γ) (hy : y ∈ S.V δ) :
    mul x y ∉ S.V γ ∪ S.V δ :=
  (hsa2 hγδ x hx y hy).1

/-- A subset `W ⊆ X` is a *stratum-stable subalgebra* if it is closed under `mul`. -/
def IsStratumStableSubalgebra {X : Type*} (mul : X → X → X) (W : Set X) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, mul a b ∈ W

/-- Every stratum-stable subalgebra is closed under left-associated products of arbitrary length. -/
theorem IsStratumStableSubalgebra.leftAssoc_mem {X : Type*} {mul : X → X → X} {W : Set X}
    (hW : IsStratumStableSubalgebra mul W) {b : X} (hb : b ∈ W)
    {as : List X} (has : ∀ a ∈ as, a ∈ W) :
    leftAssoc mul b as ∈ W := by
  induction as generalizing b with
  | nil => exact hb
  | cons a rest ih =>
      exact ih (hW b hb a (has a (List.mem_cons_self ..)))
        (fun x hx ↦ has x (List.mem_cons_of_mem a hx))

/-- **Consistency / Non-Vacuity Witness**: There exists a nontrivial stratification satisfying all
four axioms `(SA1)`–`(SA4)` simultaneously (`IsFullyStratifiedAlgebra`). -/
theorem isFullyStratifiedAlgebra_nonvacuous :
    ∃ (S : Stratification ℕ ℕ) (mul : ℕ → ℕ → ℕ),
      Nontrivial ℕ ∧ IsFullyStratifiedAlgebra S mul := by
  let S : Stratification ℕ ℕ :=
    { V := fun α ↦ {α}
      nonempty := fun α ↦ ⟨α, rfl⟩
      pairwiseDisjoint := fun _ _ hαβ ↦ Set.disjoint_singleton.mpr hαβ
      cover := by
        ext x
        simp }
  let mul : ℕ → ℕ → ℕ := fun x y ↦ if x = y then x else if x < y then 2 * y + 2 else 2 * x + 3
  have hmul_self : ∀ x : ℕ, mul x x = x := by
    intro x
    dsimp [mul]
    split_ifs <;> omega
  have hstep : ∀ {α z : ℕ}, α < z → z < mul z α := by
    intro α z hαz
    dsimp [mul]
    split_ifs <;> omega
  have hfold_eq : ∀ (α k : ℕ), leftAssoc mul α (List.replicate k α) = α := by
    intro α k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ, leftAssoc_cons, hmul_self, ih]
  have hfold_gt : ∀ {α z : ℕ} (k : ℕ), α < z → z ≤ leftAssoc mul z (List.replicate k α) := by
    intro α z k hαz
    induction k generalizing z with
    | zero => exact le_rfl
    | succ k ih =>
        rw [List.replicate_succ, leftAssoc_cons]
        have hz' := hstep hαz
        exact le_trans (le_of_lt hz') (ih (lt_trans hαz hz'))
  have hfold_strict : ∀ {α z : ℕ} (k : ℕ), 1 ≤ k → α < z →
      z < leftAssoc mul z (List.replicate k α) := by
    intro α z k hk hαz
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [List.replicate_succ, leftAssoc_cons]
    have hz' := hstep hαz
    exact lt_of_lt_of_le hz' (hfold_gt k' (lt_trans hαz hz'))
  refine ⟨S, mul, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro α
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb
      rw [Set.mem_singleton_iff] at ha hb ⊢
      rw [ha, hb]
      exact hmul_self α
    · intro a ha b hb
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb]
    · intro a ha b hb c hc
      rw [Set.mem_singleton_iff] at ha hb hc
      rw [ha, hb, hc]
      simp [hmul_self]
  · intro α β hαβ a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
    have hgt : max α β < mul α β := by
      dsimp [mul]
      split_ifs <;> omega
    refine ⟨?_, ⟨mul α β, by omega, by omega, rfl⟩, ?_, ?_⟩
    · simp only [S, Set.mem_union, Set.mem_singleton_iff]
      omega
    · dsimp [mul]
      split_ifs <;> omega
    · refine ⟨mul α β, mul α β, rfl, ?_⟩
      rw [hmul_self]
      have hgt2 : max β (mul α β) < mul β (mul α β) := by
        dsimp [mul]
        split_ifs <;> omega
      have hgt3 : max α (mul β (mul α β)) < mul α (mul β (mul α β)) := by
        dsimp [mul]
        split_ifs <;> omega
      omega
  · intro α β _ b hb m a ha σ
    have hfun : a = a ∘ σ := by
      ext i
      exact (ha i).trans (ha (σ i)).symm
    rw [← hfun]
  · intro α β hαβ b hb m l a ha hl1 hlm
    rw [Set.mem_singleton_iff] at hb
    rw [hb]
    have hl_lt : l < m := by omega
    refine ⟨hl_lt, ?_⟩
    have hlist_l : (List.ofFn fun i : Fin l ↦ a ⟨i.1, Nat.lt_trans i.isLt hl_lt⟩) =
        List.replicate l α := by
      have : (fun i : Fin l ↦ a ⟨i.1, Nat.lt_trans i.isLt hl_lt⟩) = fun _ ↦ α :=
        funext fun i ↦ ha _
      rw [this, List.ofFn_const]
    have hlist_r : (List.ofFn fun i : Fin (m - (l + 1)) ↦ a ⟨l + 1 + i.1, by omega⟩) =
        List.replicate (m - (l + 1)) α := by
      have : (fun i : Fin (m - (l + 1)) ↦ a ⟨l + 1 + i.1, by omega⟩) = fun _ ↦ α :=
        funext fun i ↦ ha _
      rw [this, List.ofFn_const]
    have hlist_all : List.ofFn a = List.replicate m α := by
      have : a = fun _ ↦ α := funext fun i ↦ ha i
      rw [this, List.ofFn_const]
    have hal : a ⟨l, hl_lt⟩ = α := ha _
    have hm_split : m = l + (1 + (m - (l + 1))) := by omega
    have hba_gt : max α β < mul β α := by
      dsimp [mul]
      split_ifs <;> omega
    have hleft_gt : max α β < leftAssoc mul β (List.replicate l α) := by
      obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [List.replicate_succ, leftAssoc_cons]
      exact lt_of_lt_of_le hba_gt (hfold_gt l' (lt_of_le_of_lt (le_max_left α β) hba_gt))
    have hbrack_gt : max α β < mul (leftAssoc mul β (List.replicate l α)) α :=
      lt_trans hleft_gt (hstep (lt_of_le_of_lt (le_max_left α β) hleft_gt))
    have hlt_all : mul (leftAssoc mul β (List.replicate l α)) α <
        leftAssoc mul β (List.ofFn a) := by
      rw [hlist_all, hm_split, List.replicate_add, leftAssoc_append,
        List.replicate_add, leftAssoc_append, List.replicate_one, leftAssoc_cons, leftAssoc_nil]
      exact hfold_strict (m - (l + 1)) (by omega)
        (lt_of_le_of_lt (le_max_left α β) hbrack_gt)
    dsimp only
    rw [hlist_l, hlist_r, hal, hfold_eq]
    refine ⟨ne_of_lt hlt_all, mul (leftAssoc mul β (List.replicate l α)) α,
      by omega, by omega, rfl⟩

end Papers.arxiv_2505_18863
