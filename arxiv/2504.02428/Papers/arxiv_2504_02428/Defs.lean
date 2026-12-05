module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Semigroup
   Congruences and Subsemigroups of the Direct Square", arXiv:2504.02428v1,
   https://arxiv.org/abs/2504.02428v1, DOI: https://doi.org/10.1017/S0004972725100166. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesMatrix

/-!
# Diagonal Subsemigroups, Congruences, and DSC Semigroups

This module formalizes Section 1 (Introduction) and Theorem 2.1 of Callum Barber and Nik Ruškuc,
*Semigroup Congruences and Subsemigroups of the Direct Square* (`arXiv:2504.02428`):

- **Definition 1.1**: Diagonal subsemigroups (`IsDiagonalSubsemigroup`), diagonal subgroups
  (`IsDiagonalSubgroup`), congruence subsemigroups (`IsCongruenceSubsemigroup`), congruence
  subgroups (`IsCongruenceSubgroup`), and their canonical order-isomorphism with Mathlib's
  multiplicative congruences `Con S` (`conOrderIsoCongruenceSubsemigroup`).
- **Proposition 1.2 (`\label{Motivation Theorem}`)**: For any group $G$, the diagonal subgroups of
  $G \times G$ are precisely the congruences on $G$ (`isCongruenceSubgroup_iff_isDiagonalSubgroup`),
  together with the Mal'cev-term generalization (`isCongruenceSubsemigroup_of_malcev`).
- **Example 1.3**: In the two-element left-zero semigroup `Semigroup.LeftZeroSemigroup (Fin 2)`,
  $\rho = \{(0, 0), (0, 1), (1, 1)\}$ is a diagonal subsemigroup of $S \times S$ that is not a
  congruence (`leftZeroFinTwoRho_isDiagonalSubsemigroup`,
  `not_isCongruenceSubsemigroup_leftZeroFinTwoRho`, `not_isDSC_leftZeroFinTwo`).
- **Definition 1.4 (`\label{DSC}`)**: A semigroup $S$ is *DSC* (`IsDSC S`) if every diagonal
  subsemigroup of $S \times S$ is a congruence.
- **Example 1.5**: On the infinite cyclic group $\mathbb{Z}$ (`Multiplicative ℤ`), the order
  relation $\{(x, y) \in \mathbb{Z} \times \mathbb{Z} : x \le y\}$ is a diagonal subsemigroup that
  is not a congruence (`intLESubsemigroup_isDiagonalSubsemigroup`,
  `not_isCongruenceSubsemigroup_intLESubsemigroup`, `not_isDSC_multiplicative_int`).
- **Group-semigroup predicate (`IsGroupSemigroup`)**: Canonical characterizations of when a
  semigroup $S$ forms a group (`IsGroupSemigroup S ↔ Semigroup.IsSubgroupSet (Set.univ : Set S)`
  and equivalence with `∃ (G : Type u) (_ : Group G), Nonempty (S ≃* G)`).
- **Theorem 2.1 (`\label{simple semigroup}`)**: Every DSC semigroup is simple (`IsDSC.isSimple`,
  `IsDSC.eq_univ_of_isTwoSidedIdeal`), proved via the paper's ideal diagonal subsemigroup
  $\rho = (I \times S) \cup \Delta$.
-/

public section

namespace Papers.arxiv_2504_02428

open Semigroup

/-! ### 1. Definition 1.1: Diagonal Subsemigroups, Diagonal Subgroups, and Congruences -/

section DiagonalAndCongruenceDefs

variable {S : Type*}

/-- The diagonal subset $\Delta = \{(x, x) : x \in S\} \subseteq S \times S$. -/
def diagonalSet (S : Type*) : Set (S × S) := {p : S × S | p.1 = p.2}

lemma diagonalSet_def (S : Type*) :
    diagonalSet S = {p : S × S | p.1 = p.2} := by rfl

@[simp, grind =] theorem mem_diagonalSet_iff {p : S × S} :
    p ∈ diagonalSet S ↔ p.1 = p.2 := Iff.rfl

theorem pair_mem_diagonalSet_iff {x y : S} :
    (x, y) ∈ diagonalSet S ↔ x = y := Iff.rfl

theorem pair_self_mem_diagonalSet (x : S) : (x, x) ∈ diagonalSet S := by
  rw [pair_mem_diagonalSet_iff]

variable [Mul S]

variable (S) in
/-- The diagonal subsemigroup $\Delta = \{(x, x) : x \in S\} \le S \times S$. -/
def diagonalSubsemigroup : Subsemigroup (S × S) where
  carrier := diagonalSet S
  mul_mem' {p q} hp hq := by
    rw [mem_diagonalSet_iff] at hp hq ⊢
    exact congrArg₂ (· * ·) hp hq

variable (S) in
@[simp, grind =] theorem coe_diagonalSubsemigroup :
    (diagonalSubsemigroup S : Set (S × S)) = diagonalSet S := by rfl

@[simp, grind =] theorem mem_diagonalSubsemigroup_iff {p : S × S} :
    p ∈ diagonalSubsemigroup S ↔ p.1 = p.2 := Iff.rfl

/-- **Definition 1.1 (Diagonal subsemigroup)**: A subsemigroup $\rho$ of $S \times S$ is a
*diagonal subsemigroup* if it contains the diagonal $\Delta = \{(x, x) : x \in S\}$. -/
def IsDiagonalSubsemigroup (ρ : Subsemigroup (S × S)) : Prop :=
  ∀ x : S, (x, x) ∈ ρ

lemma isDiagonalSubsemigroup_def (ρ : Subsemigroup (S × S)) :
    IsDiagonalSubsemigroup ρ = ∀ x : S, (x, x) ∈ ρ := by rfl

@[simp, grind =] theorem isDiagonalSubsemigroup_iff {ρ : Subsemigroup (S × S)} :
    IsDiagonalSubsemigroup ρ ↔ ∀ x : S, (x, x) ∈ ρ := Iff.rfl

theorem isDiagonalSubsemigroup_iff_le {ρ : Subsemigroup (S × S)} :
    IsDiagonalSubsemigroup ρ ↔ diagonalSubsemigroup S ≤ ρ := by
  refine ⟨fun h p hp ↦ ?_, fun h x ↦ h (pair_self_mem_diagonalSet x)⟩
  rcases p with ⟨x, y⟩
  rw [mem_diagonalSubsemigroup_iff] at hp
  dsimp only at hp
  subst hp
  exact h x

variable (S) in
theorem isDiagonalSubsemigroup_diagonalSubsemigroup :
    IsDiagonalSubsemigroup (diagonalSubsemigroup S) :=
  fun x ↦ pair_self_mem_diagonalSet x

variable (S) in
theorem isDiagonalSubsemigroup_top :
    IsDiagonalSubsemigroup (⊤ : Subsemigroup (S × S)) :=
  fun _ ↦ Subsemigroup.mem_top _

/-- A subsemigroup $\rho \le S \times S$ is symmetric if
$(x, y) \in \rho \implies (y, x) \in \rho$. -/
def IsSymmetricSubsemigroup (ρ : Subsemigroup (S × S)) : Prop :=
  ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (y, x) ∈ ρ

lemma isSymmetricSubsemigroup_def (ρ : Subsemigroup (S × S)) :
    IsSymmetricSubsemigroup ρ = ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (y, x) ∈ ρ := by rfl

@[simp, grind =] theorem isSymmetricSubsemigroup_iff {ρ : Subsemigroup (S × S)} :
    IsSymmetricSubsemigroup ρ ↔ ∀ ⦃x y : S⦄, (x, y) ∈ ρ → (y, x) ∈ ρ := Iff.rfl

/-- A subsemigroup $\rho \le S \times S$ is transitive if
$(x, y) \in \rho \land (y, z) \in \rho \implies (x, z) \in \rho$. -/
def IsTransitiveSubsemigroup (ρ : Subsemigroup (S × S)) : Prop :=
  ∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (y, z) ∈ ρ → (x, z) ∈ ρ

lemma isTransitiveSubsemigroup_def (ρ : Subsemigroup (S × S)) :
    IsTransitiveSubsemigroup ρ = ∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (y, z) ∈ ρ → (x, z) ∈ ρ := by rfl

@[simp, grind =] theorem isTransitiveSubsemigroup_iff {ρ : Subsemigroup (S × S)} :
    IsTransitiveSubsemigroup ρ ↔ ∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (y, z) ∈ ρ → (x, z) ∈ ρ := Iff.rfl

/-- **Definition 1.1 (Congruence as a diagonal subsemigroup)**: A *congruence* on $S$ is a
diagonal subsemigroup $\rho \le S \times S$ that is symmetric and transitive. -/
def IsCongruenceSubsemigroup (ρ : Subsemigroup (S × S)) : Prop :=
  IsDiagonalSubsemigroup ρ ∧ IsSymmetricSubsemigroup ρ ∧ IsTransitiveSubsemigroup ρ

lemma isCongruenceSubsemigroup_def (ρ : Subsemigroup (S × S)) :
    IsCongruenceSubsemigroup ρ =
      (IsDiagonalSubsemigroup ρ ∧ IsSymmetricSubsemigroup ρ ∧ IsTransitiveSubsemigroup ρ) := by rfl

@[simp, grind =] theorem isCongruenceSubsemigroup_iff {ρ : Subsemigroup (S × S)} :
    IsCongruenceSubsemigroup ρ ↔
      IsDiagonalSubsemigroup ρ ∧ IsSymmetricSubsemigroup ρ ∧ IsTransitiveSubsemigroup ρ := Iff.rfl

theorem IsCongruenceSubsemigroup.isDiagonalSubsemigroup {ρ : Subsemigroup (S × S)}
    (h : IsCongruenceSubsemigroup ρ) : IsDiagonalSubsemigroup ρ :=
  (isCongruenceSubsemigroup_iff.mp h).1

theorem IsCongruenceSubsemigroup.symm {ρ : Subsemigroup (S × S)}
    (h : IsCongruenceSubsemigroup ρ) {x y : S} (hxy : (x, y) ∈ ρ) : (y, x) ∈ ρ :=
  isSymmetricSubsemigroup_iff.mp (isCongruenceSubsemigroup_iff.mp h).2.1 hxy

theorem IsCongruenceSubsemigroup.trans {ρ : Subsemigroup (S × S)}
    (h : IsCongruenceSubsemigroup ρ) {x y z : S} (hxy : (x, y) ∈ ρ) (hyz : (y, z) ∈ ρ) :
    (x, z) ∈ ρ :=
  isTransitiveSubsemigroup_iff.mp (isCongruenceSubsemigroup_iff.mp h).2.2 hxy hyz

variable (S) in
theorem isCongruenceSubsemigroup_diagonalSubsemigroup :
    IsCongruenceSubsemigroup (diagonalSubsemigroup S) := by
  rw [isCongruenceSubsemigroup_iff, isDiagonalSubsemigroup_iff, isSymmetricSubsemigroup_iff,
    isTransitiveSubsemigroup_iff]
  exact ⟨fun x ↦ pair_self_mem_diagonalSet x,
    fun _ _ h ↦ (mem_diagonalSubsemigroup_iff.mp h).symm,
    fun _ _ _ h₁ h₂ ↦ (mem_diagonalSubsemigroup_iff.mp h₁).trans
      (mem_diagonalSubsemigroup_iff.mp h₂)⟩

variable (S) in
theorem isCongruenceSubsemigroup_top :
    IsCongruenceSubsemigroup (⊤ : Subsemigroup (S × S)) := by
  rw [isCongruenceSubsemigroup_iff, isDiagonalSubsemigroup_iff, isSymmetricSubsemigroup_iff,
    isTransitiveSubsemigroup_iff]
  exact ⟨fun _ ↦ Subsemigroup.mem_top _, fun _ _ _ ↦ Subsemigroup.mem_top _,
    fun _ _ _ _ _ ↦ Subsemigroup.mem_top _⟩

/-- Every multiplicative congruence `c : Con S` defines a subsemigroup of $S \times S$. -/
def conToSubsemigroup (c : Con S) : Subsemigroup (S × S) where
  carrier := {p : S × S | c p.1 p.2}
  mul_mem' hp hq := c.mul hp hq

@[simp, grind =] theorem mem_conToSubsemigroup_iff {c : Con S} {x y : S} :
    (x, y) ∈ conToSubsemigroup c ↔ c x y := Iff.rfl

theorem isDiagonalSubsemigroup_conToSubsemigroup (c : Con S) :
    IsDiagonalSubsemigroup (conToSubsemigroup c) :=
  isDiagonalSubsemigroup_iff.mpr fun x ↦ mem_conToSubsemigroup_iff.mpr (c.refl x)

theorem isCongruenceSubsemigroup_conToSubsemigroup (c : Con S) :
    IsCongruenceSubsemigroup (conToSubsemigroup c) := by
  rw [isCongruenceSubsemigroup_iff, isDiagonalSubsemigroup_iff, isSymmetricSubsemigroup_iff,
    isTransitiveSubsemigroup_iff]
  exact ⟨fun x ↦ mem_conToSubsemigroup_iff.mpr (c.refl x),
    fun _ _ h ↦ mem_conToSubsemigroup_iff.mpr (c.symm (mem_conToSubsemigroup_iff.mp h)),
    fun _ _ _ h₁ h₂ ↦ mem_conToSubsemigroup_iff.mpr
      (c.trans (mem_conToSubsemigroup_iff.mp h₁) (mem_conToSubsemigroup_iff.mp h₂))⟩

/-- Every congruence subsemigroup $\rho \le S \times S$ defines a multiplicative congruence
`Con S`. -/
def subsemigroupToCon (ρ : Subsemigroup (S × S)) (hρ : IsCongruenceSubsemigroup ρ) : Con S where
  r x y := (x, y) ∈ ρ
  iseqv :=
    ⟨isDiagonalSubsemigroup_iff.mp hρ.isDiagonalSubsemigroup,
     fun h ↦ hρ.symm h,
     fun h₁ h₂ ↦ hρ.trans h₁ h₂⟩
  mul' hwx hyz := ρ.mul_mem hwx hyz

@[simp, grind =] theorem subsemigroupToCon_rel_iff {ρ : Subsemigroup (S × S)}
    (hρ : IsCongruenceSubsemigroup ρ) {x y : S} :
    subsemigroupToCon ρ hρ x y ↔ (x, y) ∈ ρ := Iff.rfl

variable (S) in
/-- Canonical order isomorphism between `Con S` and congruence subsemigroups of $S \times S$. -/
def conOrderIsoCongruenceSubsemigroup :
    Con S ≃o {ρ : Subsemigroup (S × S) // IsCongruenceSubsemigroup ρ} where
  toFun c := ⟨conToSubsemigroup c, isCongruenceSubsemigroup_conToSubsemigroup c⟩
  invFun ρ := subsemigroupToCon ρ.1 ρ.2
  left_inv c := by ext x y; rfl
  right_inv ρ := by ext ⟨x, y⟩; rfl
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h x y hxy ↦ h (mem_conToSubsemigroup_iff.mpr hxy),
      fun h p hp ↦ h hp⟩

@[simp, grind =] theorem conOrderIsoCongruenceSubsemigroup_apply_coe (c : Con S) :
    (conOrderIsoCongruenceSubsemigroup S c).1 = conToSubsemigroup c := by rfl

@[simp, grind =] theorem conOrderIsoCongruenceSubsemigroup_symm_apply
    (ρ : {ρ : Subsemigroup (S × S) // IsCongruenceSubsemigroup ρ}) :
    (conOrderIsoCongruenceSubsemigroup S).symm ρ = subsemigroupToCon ρ.1 ρ.2 := by rfl

end DiagonalAndCongruenceDefs

/-! ### 2. Proposition 1.2: Diagonal Subgroups of a Group and Mal'cev Terms -/

section GroupDiagonalSubgroups

variable {G : Type*} [Group G]

/-- **Definition 1.1 for groups**: A subgroup $\rho \le G \times G$ is a *diagonal subgroup* if it
contains the diagonal $\Delta = \{(x, x) : x \in G\}$. -/
def IsDiagonalSubgroup (ρ : Subgroup (G × G)) : Prop :=
  ∀ x : G, (x, x) ∈ ρ

lemma isDiagonalSubgroup_def (ρ : Subgroup (G × G)) :
    IsDiagonalSubgroup ρ = ∀ x : G, (x, x) ∈ ρ := by rfl

@[simp, grind =] theorem isDiagonalSubgroup_iff {ρ : Subgroup (G × G)} :
    IsDiagonalSubgroup ρ ↔ ∀ x : G, (x, x) ∈ ρ := Iff.rfl

theorem isDiagonalSubsemigroup_toSubsemigroup_iff {ρ : Subgroup (G × G)} :
    IsDiagonalSubsemigroup ρ.toSubsemigroup ↔ IsDiagonalSubgroup ρ := by
  simp only [isDiagonalSubsemigroup_iff, isDiagonalSubgroup_iff]
  rfl

/-- A subgroup $\rho \le G \times G$ is a *congruence* on $G$ if its underlying subsemigroup is a
congruence subsemigroup (diagonal, symmetric, and transitive). -/
def IsCongruenceSubgroup (ρ : Subgroup (G × G)) : Prop :=
  IsCongruenceSubsemigroup ρ.toSubsemigroup

lemma isCongruenceSubgroup_def (ρ : Subgroup (G × G)) :
    IsCongruenceSubgroup ρ = IsCongruenceSubsemigroup ρ.toSubsemigroup := by rfl

@[simp, grind =] theorem isCongruenceSubgroup_iff {ρ : Subgroup (G × G)} :
    IsCongruenceSubgroup ρ ↔ IsCongruenceSubsemigroup ρ.toSubsemigroup := Iff.rfl

/-- **Proposition 1.2 (`\label{Motivation Theorem}`)**: Let $G$ be a group. Then the diagonal
subgroups of $G \times G$ are precisely the congruences on $G$. -/
theorem isCongruenceSubgroup_iff_isDiagonalSubgroup (ρ : Subgroup (G × G)) :
    IsCongruenceSubgroup ρ ↔ IsDiagonalSubgroup ρ := by
  rw [isCongruenceSubgroup_iff, isCongruenceSubsemigroup_iff,
    isDiagonalSubsemigroup_toSubsemigroup_iff, isSymmetricSubsemigroup_iff,
    isTransitiveSubsemigroup_iff]
  refine ⟨fun h ↦ h.1, fun hdiag ↦ ⟨hdiag, ?_, ?_⟩⟩
  · intro x y hxy
    change (x, y) ∈ ρ at hxy
    change (y, x) ∈ ρ
    have hdiag' := isDiagonalSubgroup_iff.mp hdiag
    have h1 : ((y, y) : G × G) * (x, y)⁻¹ * (x, x) ∈ ρ :=
      ρ.mul_mem (ρ.mul_mem (hdiag' y) (ρ.inv_mem hxy)) (hdiag' x)
    have h2 : ((y, y) : G × G) * (x, y)⁻¹ * (x, x) = (y, x) := by
      ext <;> simp
    exact h2 ▸ h1
  · intro x y z hxy hyz
    change (x, y) ∈ ρ at hxy
    change (y, z) ∈ ρ at hyz
    change (x, z) ∈ ρ
    have hdiag' := isDiagonalSubgroup_iff.mp hdiag
    have h1 : (x, y) * ((y⁻¹, y⁻¹) : G × G) * (y, z) ∈ ρ :=
      ρ.mul_mem (ρ.mul_mem hxy (hdiag' y⁻¹)) hyz
    have h2 : (x, y) * ((y⁻¹, y⁻¹) : G × G) * (y, z) = (x, z) := by
      ext <;> simp
    exact h2 ▸ h1

/-- Any diagonal subsemigroup of $G \times G$ that is closed under componentwise inversion is a
congruence on $G$. -/
theorem isCongruenceSubsemigroup_of_isDiagonalSubsemigroup_of_inv_mem
    {ρ : Subsemigroup (G × G)} (hdiag : IsDiagonalSubsemigroup ρ)
    (hinv : ∀ ⦃x y : G⦄, (x, y) ∈ ρ → (x⁻¹, y⁻¹) ∈ ρ) :
    IsCongruenceSubsemigroup ρ := by
  let H : Subgroup (G × G) :=
    { ρ with
      one_mem' := isDiagonalSubsemigroup_iff.mp hdiag 1
      inv_mem' := fun {p} hp ↦ hinv hp }
  exact isCongruenceSubgroup_iff.mp
    ((isCongruenceSubgroup_iff_isDiagonalSubgroup H).mpr
      (isDiagonalSubsemigroup_toSubsemigroup_iff.mp hdiag))

/-- Mal'cev term generalization (Section 1, p. 2): if a semigroup $S$ admits a binary-compatible
ternary Mal'cev operation $m : S \to S \to S \to S$ fixing every diagonal subsemigroup of
$S \times S$ and satisfying $m(x, y, y) = x = m(y, y, x)$, then every diagonal subsemigroup of
$S \times S$ is a congruence. -/
theorem isCongruenceSubsemigroup_of_malcev {S : Type*} [Mul S]
    (m : S → S → S → S)
    (hm_left : ∀ x y : S, m x y y = x)
    (hm_right : ∀ x y : S, m y y x = x)
    {ρ : Subsemigroup (S × S)} (hdiag : IsDiagonalSubsemigroup ρ)
    (hclosed : ∀ ⦃a₁ a₂ b₁ b₂ c₁ c₂ : S⦄,
      (a₁, a₂) ∈ ρ → (b₁, b₂) ∈ ρ → (c₁, c₂) ∈ ρ →
      (m a₁ b₁ c₁, m a₂ b₂ c₂) ∈ ρ) :
    IsCongruenceSubsemigroup ρ := by
  rw [isCongruenceSubsemigroup_iff, isSymmetricSubsemigroup_iff, isTransitiveSubsemigroup_iff]
  have hdiag' := isDiagonalSubsemigroup_iff.mp hdiag
  refine ⟨hdiag, ?_, ?_⟩
  · intro x y hxy
    have h := hclosed (hdiag' y) hxy (hdiag' x)
    rwa [hm_left y x, hm_right x y] at h
  · intro x y z hxy hyz
    have h := hclosed hxy (hdiag' y) hyz
    rwa [hm_left x y, hm_right z y] at h

end GroupDiagonalSubgroups

/-! ### 3. Definition 1.4 (`\label{DSC}`) and Examples 1.3 & 1.5 -/

section DSCDefsAndExamples

/-- **Definition 1.4 (`\label{DSC}`)**: A semigroup $S$ is *DSC* if every diagonal subsemigroup of
$S \times S$ is a congruence. -/
def IsDSC (S : Type*) [Semigroup S] : Prop :=
  ∀ ρ : Subsemigroup (S × S), IsDiagonalSubsemigroup ρ → IsCongruenceSubsemigroup ρ

lemma isDSC_def (S : Type*) [Semigroup S] :
    IsDSC S = ∀ ρ : Subsemigroup (S × S),
      IsDiagonalSubsemigroup ρ → IsCongruenceSubsemigroup ρ := by rfl

@[simp, grind =] theorem isDSC_iff {S : Type*} [Semigroup S] :
    IsDSC S ↔ ∀ ρ : Subsemigroup (S × S),
      IsDiagonalSubsemigroup ρ → IsCongruenceSubsemigroup ρ := Iff.rfl

/-- Every subsingleton semigroup is DSC. -/
theorem isDSC_of_subsingleton (S : Type*) [Semigroup S] [Subsingleton S] : IsDSC S := by
  rw [isDSC_iff]
  intro ρ hdiag
  rw [isCongruenceSubsemigroup_iff, isSymmetricSubsemigroup_iff, isTransitiveSubsemigroup_iff]
  have hdiag' := isDiagonalSubsemigroup_iff.mp hdiag
  exact ⟨hdiag, fun x y _ ↦ by rw [Subsingleton.elim y x]; exact hdiag' x,
    fun x _ z _ _ ↦ by rw [Subsingleton.elim x z]; exact hdiag' z⟩

/-- Multiplicative equivalences preserve and reflect the DSC property. -/
theorem isDSC_iff_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsDSC S ↔ IsDSC T := by
  let eProd : S × S ≃* T × T :=
    { toEquiv := e.toEquiv.prodCongr e.toEquiv
      map_mul' := fun _ _ ↦ Prod.ext (map_mul e _ _) (map_mul e _ _) }
  refine ⟨fun hS ↦ isDSC_iff.mpr fun ρ hdiag ↦ ?_,
    fun hT ↦ isDSC_iff.mpr fun ρ hdiag ↦ ?_⟩
  · rw [isCongruenceSubsemigroup_iff, isSymmetricSubsemigroup_iff, isTransitiveSubsemigroup_iff]
    let ρS : Subsemigroup (S × S) := ρ.comap eProd.toMulHom
    have hdiagS : IsDiagonalSubsemigroup ρS :=
      isDiagonalSubsemigroup_iff.mpr fun s ↦ isDiagonalSubsemigroup_iff.mp hdiag (e s)
    have hconS := isDSC_iff.mp hS ρS hdiagS
    refine ⟨hdiag, fun x y hxy ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
    · have hxyS : (e.symm x, e.symm y) ∈ ρS := by
        change (e (e.symm x), e (e.symm y)) ∈ ρ
        simpa using hxy
      have hyxS := hconS.symm hxyS
      change (e (e.symm y), e (e.symm x)) ∈ ρ at hyxS
      simpa using hyxS
    · have hxyS : (e.symm x, e.symm y) ∈ ρS := by
        change (e (e.symm x), e (e.symm y)) ∈ ρ
        simpa using hxy
      have hyzS : (e.symm y, e.symm z) ∈ ρS := by
        change (e (e.symm y), e (e.symm z)) ∈ ρ
        simpa using hyz
      have hxzS := hconS.trans hxyS hyzS
      change (e (e.symm x), e (e.symm z)) ∈ ρ at hxzS
      simpa using hxzS
  · rw [isCongruenceSubsemigroup_iff, isSymmetricSubsemigroup_iff, isTransitiveSubsemigroup_iff]
    let ρT : Subsemigroup (T × T) := ρ.comap eProd.symm.toMulHom
    have hdiagT : IsDiagonalSubsemigroup ρT :=
      isDiagonalSubsemigroup_iff.mpr fun t ↦ isDiagonalSubsemigroup_iff.mp hdiag (e.symm t)
    have hconT := isDSC_iff.mp hT ρT hdiagT
    refine ⟨hdiag, fun x y hxy ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
    · have hxyT : (e x, e y) ∈ ρT := by
        change (e.symm (e x), e.symm (e y)) ∈ ρ
        simpa using hxy
      have hyxT := hconT.symm hxyT
      change (e.symm (e y), e.symm (e x)) ∈ ρ at hyxT
      simpa using hyxT
    · have hxyT : (e x, e y) ∈ ρT := by
        change (e.symm (e x), e.symm (e y)) ∈ ρ
        simpa using hxy
      have hyzT : (e y, e z) ∈ ρT := by
        change (e.symm (e y), e.symm (e z)) ∈ ρ
        simpa using hyz
      have hxzT := hconT.trans hxyT hyzT
      change (e.symm (e x), e.symm (e z)) ∈ ρ at hxzT
      simpa using hxzT

/-- **Example 1.3**: In the two-element left-zero semigroup `LeftZeroSemigroup (Fin 2)` with
multiplication $a b = a$, the subset $\rho = \{(x, x), (x, y), (y, y)\}$ (with $x = 0, y = 1$)
forms a subsemigroup of $S \times S$. -/
def leftZeroFinTwoRho : Subsemigroup (LeftZeroSemigroup (Fin 2) × LeftZeroSemigroup (Fin 2)) where
  carrier := {p | p.1.val ≤ p.2.val}
  mul_mem' hp _ := hp

@[simp, grind =] theorem mem_leftZeroFinTwoRho_iff
    {x y : LeftZeroSemigroup (Fin 2)} :
    (x, y) ∈ leftZeroFinTwoRho ↔ x.val ≤ y.val := Iff.rfl

/-- **Example 1.3**: $\rho = \{(x, x), (x, y), (y, y)\}$ is a diagonal subsemigroup of
`LeftZeroSemigroup (Fin 2) × LeftZeroSemigroup (Fin 2)`. -/
theorem leftZeroFinTwoRho_isDiagonalSubsemigroup :
    IsDiagonalSubsemigroup leftZeroFinTwoRho :=
  isDiagonalSubsemigroup_iff.mpr fun _ ↦ mem_leftZeroFinTwoRho_iff.mpr le_rfl

/-- **Example 1.3**: $\rho = \{(x, x), (x, y), (y, y)\}$ is not a congruence on
`LeftZeroSemigroup (Fin 2)`. -/
theorem not_isCongruenceSubsemigroup_leftZeroFinTwoRho :
    ¬ IsCongruenceSubsemigroup leftZeroFinTwoRho := by
  intro hcon
  have h01 : ((⟨0⟩ : LeftZeroSemigroup (Fin 2)), (⟨1⟩ : LeftZeroSemigroup (Fin 2))) ∈
      leftZeroFinTwoRho := by
    rw [mem_leftZeroFinTwoRho_iff]
    decide
  have h10 := mem_leftZeroFinTwoRho_iff.mp (hcon.symm h01)
  revert h10
  decide

/-- **Example 1.3**: The two-element left-zero semigroup `LeftZeroSemigroup (Fin 2)` is not DSC. -/
theorem not_isDSC_leftZeroFinTwo : ¬ IsDSC (LeftZeroSemigroup (Fin 2)) :=
  fun h ↦ not_isCongruenceSubsemigroup_leftZeroFinTwoRho
    (isDSC_iff.mp h leftZeroFinTwoRho leftZeroFinTwoRho_isDiagonalSubsemigroup)

/-- **Example 1.5**: On the infinite cyclic group $\mathbb{Z}$ (`Multiplicative ℤ`), the order
relation $\{(x, y) \in \mathbb{Z} \times \mathbb{Z} : x \le y\}$ is a subsemigroup of
$\mathbb{Z} \times \mathbb{Z}$. -/
def intLESubsemigroup : Subsemigroup (Multiplicative ℤ × Multiplicative ℤ) where
  carrier := {p | Multiplicative.toAdd p.1 ≤ Multiplicative.toAdd p.2}
  mul_mem' {p q} hp hq := by
    change Multiplicative.toAdd (p.1 * q.1) ≤ Multiplicative.toAdd (p.2 * q.2)
    rw [toAdd_mul, toAdd_mul]
    exact add_le_add hp hq

@[simp, grind =] theorem mem_intLESubsemigroup_iff {x y : Multiplicative ℤ} :
    (x, y) ∈ intLESubsemigroup ↔ Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Iff.rfl

/-- **Example 1.5**: $\{(x, y) \in \mathbb{Z} \times \mathbb{Z} : x \le y\}$ is a diagonal
subsemigroup of $\mathbb{Z} \times \mathbb{Z}$. -/
theorem intLESubsemigroup_isDiagonalSubsemigroup :
    IsDiagonalSubsemigroup intLESubsemigroup :=
  isDiagonalSubsemigroup_iff.mpr fun _ ↦ mem_intLESubsemigroup_iff.mpr le_rfl

/-- **Example 1.5**: $\{(x, y) \in \mathbb{Z} \times \mathbb{Z} : x \le y\}$ is not a congruence
on $\mathbb{Z}$. -/
theorem not_isCongruenceSubsemigroup_intLESubsemigroup :
    ¬ IsCongruenceSubsemigroup intLESubsemigroup := by
  intro hcon
  have h01 : (Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ)) ∈
      intLESubsemigroup := by
    rw [mem_intLESubsemigroup_iff]
    decide
  have h10 := mem_intLESubsemigroup_iff.mp (hcon.symm h01)
  revert h10
  decide

/-- **Example 1.5**: The infinite cyclic group `Multiplicative ℤ` is not a DSC semigroup. -/
theorem not_isDSC_multiplicative_int : ¬ IsDSC (Multiplicative ℤ) :=
  fun h ↦ not_isCongruenceSubsemigroup_intLESubsemigroup
    (isDSC_iff.mp h intLESubsemigroup intLESubsemigroup_isDiagonalSubsemigroup)

end DSCDefsAndExamples

/-! ### 4. Canonical Group-Semigroup Predicate (`IsGroupSemigroup`) -/

section IsGroupSemigroup

/-- A semigroup $S$ is a *group* (`IsGroupSemigroup S`) if its underlying carrier `Set.univ` forms
a subgroup of $S$ in the canonical `PaperLib` sense `Semigroup.IsSubgroupSet (Set.univ : Set S)`
(i.e. $S$ has a two-sided identity element $e$ with respect to which every element has a two-sided
inverse). -/
def IsGroupSemigroup (S : Type*) [Semigroup S] : Prop :=
  IsSubgroupSet (Set.univ : Set S)

lemma isGroupSemigroup_def (S : Type*) [Semigroup S] :
    IsGroupSemigroup S = IsSubgroupSet (Set.univ : Set S) := by rfl

@[simp, grind =] theorem isGroupSemigroup_iff {S : Type*} [Semigroup S] :
    IsGroupSemigroup S ↔ IsSubgroupSet (Set.univ : Set S) := Iff.rfl

theorem isGroupSemigroup_iff_exists_identity_and_inv {S : Type*} [Semigroup S] :
    IsGroupSemigroup S ↔
      ∃ e : S, (∀ g : S, e * g = g ∧ g * e = g) ∧ ∀ g : S, ∃ h : S, g * h = e ∧ h * g = e := by
  rw [isGroupSemigroup_iff, isSubgroupSet_iff]
  refine ⟨fun ⟨e, _, _, hid, _, hinv⟩ ↦ ⟨e, fun g ↦ hid g trivial,
      fun g ↦ let ⟨h, _, hh⟩ := hinv g trivial; ⟨h, hh⟩⟩,
    fun ⟨e, hid, hinv⟩ ↦ ⟨e, trivial, (hid e).1, fun g _ ↦ hid g, fun _ _ _ _ ↦ trivial,
      fun g _ ↦ let ⟨h, hh⟩ := hinv g; ⟨h, trivial, hh⟩⟩⟩

theorem isGroupSemigroup_of_group (G : Type*) [Group G] : IsGroupSemigroup G :=
  isGroupSemigroup_iff_exists_identity_and_inv.mpr
    ⟨1, fun g ↦ ⟨one_mul g, mul_one g⟩, fun g ↦ ⟨g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩⟩

theorem IsGroupSemigroup.nonempty {S : Type*} [Semigroup S] (hS : IsGroupSemigroup S) :
    Nonempty S := by
  obtain ⟨e, _, _⟩ := isGroupSemigroup_iff_exists_identity_and_inv.mp hS
  exact ⟨e⟩

/-- Upgrading a semigroup satisfying `IsGroupSemigroup S` to a `Group S` structure extending the
given `Semigroup S` instance. -/
@[instance_reducible]
noncomputable def IsGroupSemigroup.toGroup {S : Type*} [Semigroup S]
    (hS : IsGroupSemigroup S) : Group S :=
  let e := Classical.choose (isGroupSemigroup_iff_exists_identity_and_inv.mp hS)
  have he := Classical.choose_spec (isGroupSemigroup_iff_exists_identity_and_inv.mp hS)
  { ‹Semigroup S› with
    one := e
    one_mul := fun g ↦ (he.1 g).1
    mul_one := fun g ↦ (he.1 g).2
    inv := fun g ↦ Classical.choose (he.2 g)
    inv_mul_cancel := fun g ↦ (Classical.choose_spec (he.2 g)).2 }

theorem MulEquiv.isGroupSemigroup_iff {S T : Type*} [Semigroup S] [Semigroup T] (f : S ≃* T) :
    IsGroupSemigroup S ↔ IsGroupSemigroup T := by
  simp only [isGroupSemigroup_iff_exists_identity_and_inv]
  refine ⟨fun ⟨e, hid, hinv⟩ ↦ ⟨f e, fun g ↦ ?_, fun g ↦ ?_⟩,
    fun ⟨e, hid, hinv⟩ ↦ ⟨f.symm e, fun g ↦ ?_, fun g ↦ ?_⟩⟩
  · obtain ⟨g₀, rfl⟩ := f.surjective g
    exact ⟨by rw [← map_mul, (hid g₀).1], by rw [← map_mul, (hid g₀).2]⟩
  · obtain ⟨g₀, rfl⟩ := f.surjective g
    obtain ⟨h₀, hh₀⟩ := hinv g₀
    exact ⟨f h₀, by rw [← map_mul, hh₀.1], by rw [← map_mul, hh₀.2]⟩
  · obtain ⟨g₀, rfl⟩ := f.symm.surjective g
    exact ⟨by rw [← map_mul, (hid g₀).1], by rw [← map_mul, (hid g₀).2]⟩
  · obtain ⟨g₀, rfl⟩ := f.symm.surjective g
    obtain ⟨h₀, hh₀⟩ := hinv g₀
    exact ⟨f.symm h₀, by rw [← map_mul, hh₀.1], by rw [← map_mul, hh₀.2]⟩

/-- A semigroup $S$ in `Type u` satisfies `IsGroupSemigroup S` if and only if it is
multiplicatively isomorphic to a `Group G` in `Type u`. -/
theorem isGroupSemigroup_iff_exists_mulEquiv_group.{u} {S : Type u} [Semigroup S] :
    IsGroupSemigroup S ↔ ∃ (G : Type u) (_ : Group G), Nonempty (S ≃* G) := by
  refine ⟨fun hS ↦ ⟨S, hS.toGroup, ⟨MulEquiv.refl S⟩⟩,
    fun ⟨G, _, ⟨f⟩⟩ ↦ (MulEquiv.isGroupSemigroup_iff f).mpr (isGroupSemigroup_of_group G)⟩

end IsGroupSemigroup

/-! ### 5. Theorem 2.1 (`\label{simple semigroup}`): Any DSC Semigroup is Simple -/

section DSCSimple

variable {S : Type*} [Semigroup S]

/-- For any two-sided ideal $I \subseteq S$, the relation $\rho = (I \times S) \cup \Delta$ is a
diagonal subsemigroup of $S \times S$. -/
def idealProdUnivUnionDiag (I : Set S) (hI : IsTwoSidedIdeal I) : Subsemigroup (S × S) where
  carrier := {p : S × S | p.1 ∈ I ∨ p.1 = p.2}
  mul_mem' {p q} hp hq := by
    rcases hp with hpI | hpEq
    · exact Or.inl (hI.2 p.1 q.1 hpI)
    · rcases hq with hqI | hqEq
      · exact Or.inl (hI.1 p.1 q.1 hqI)
      · exact Or.inr (congrArg₂ (· * ·) hpEq hqEq)

@[simp, grind =] theorem mem_idealProdUnivUnionDiag_iff {I : Set S} (hI : IsTwoSidedIdeal I)
    {x y : S} :
    (x, y) ∈ idealProdUnivUnionDiag I hI ↔ x ∈ I ∨ x = y := Iff.rfl

theorem isDiagonalSubsemigroup_idealProdUnivUnionDiag (I : Set S) (hI : IsTwoSidedIdeal I) :
    IsDiagonalSubsemigroup (idealProdUnivUnionDiag I hI) :=
  isDiagonalSubsemigroup_iff.mpr fun _ ↦ mem_idealProdUnivUnionDiag_iff hI |>.mpr (Or.inr rfl)

/-- **Theorem 2.1 (`\label{simple semigroup}`, ideal formulation)**: In a DSC semigroup $S$, every
nonempty two-sided ideal of $S$ equals $S$. -/
theorem IsDSC.eq_univ_of_isTwoSidedIdeal (hS : IsDSC S) {I : Set S} (hI : IsTwoSidedIdeal I)
    (hne : I.Nonempty) : I = Set.univ := by
  rcases hne with ⟨x, hx⟩
  ext y
  simp only [Set.mem_univ, iff_true]
  by_contra hy
  have hcon := isDSC_iff.mp hS (idealProdUnivUnionDiag I hI)
    (isDiagonalSubsemigroup_idealProdUnivUnionDiag I hI)
  have hxy : (x, y) ∈ idealProdUnivUnionDiag I hI :=
    (mem_idealProdUnivUnionDiag_iff hI).mpr (Or.inl hx)
  have hyx : (y, x) ∈ idealProdUnivUnionDiag I hI := hcon.symm hxy
  rcases (mem_idealProdUnivUnionDiag_iff hI).mp hyx with hyI | hyxEq
  · exact hy hyI
  · rw [hyxEq] at hy
    exact hy hx

/-- A semigroup $S$ is simple (`Semigroup.IsSimple S`) if and only if $S$ has no nonempty
two-sided ideals other than `Set.univ`. -/
theorem isSimple_iff_forall_isTwoSidedIdeal_eq_univ :
    IsSimple S ↔ ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I = Set.univ := by
  refine ⟨fun hSimp I hI ⟨x, hx⟩ ↦ Set.eq_univ_iff_forall.mpr fun y ↦ ?_, fun h ↦ ?_⟩
  · rcases greenJLE_iff.mp (greenJ_iff.mp (isSimple_iff.mp hSimp y x)).1 with ⟨u, v, huv⟩
    cases u <;> cases v <;>
      simp only [one_mul, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv
    · exact huv ▸ hx
    · exact huv ▸ hI.2 x _ hx
    · exact huv ▸ hI.1 _ x hx
    · exact huv ▸ hI.2 (_ * x) _ (hI.1 _ x hx)
  · rw [isSimple_iff]
    intro a b
    have hIa : twoSidedPrincipalIdeal a = Set.univ :=
      h (twoSidedPrincipalIdeal a) (isTwoSidedIdeal_twoSidedPrincipalIdeal a)
        ⟨a, mem_twoSidedPrincipalIdeal_iff.mpr (GreenJLE.refl a)⟩
    have hIb : twoSidedPrincipalIdeal b = Set.univ :=
      h (twoSidedPrincipalIdeal b) (isTwoSidedIdeal_twoSidedPrincipalIdeal b)
        ⟨b, mem_twoSidedPrincipalIdeal_iff.mpr (GreenJLE.refl b)⟩
    have ha_in_b : a ∈ twoSidedPrincipalIdeal b := by rw [hIb]; trivial
    have hb_in_a : b ∈ twoSidedPrincipalIdeal a := by rw [hIa]; trivial
    exact greenJ_iff.mpr
      ⟨mem_twoSidedPrincipalIdeal_iff.mp ha_in_b,
       mem_twoSidedPrincipalIdeal_iff.mp hb_in_a⟩

/-- **Theorem 2.1 (`\label{simple semigroup}`)**: Any DSC semigroup is simple. -/
theorem IsDSC.isSimple (hS : IsDSC S) : IsSimple S :=
  isSimple_iff_forall_isTwoSidedIdeal_eq_univ.mpr fun _ hI hne ↦
    hS.eq_univ_of_isTwoSidedIdeal hI hne

end DSCSimple

end Papers.arxiv_2504_02428
