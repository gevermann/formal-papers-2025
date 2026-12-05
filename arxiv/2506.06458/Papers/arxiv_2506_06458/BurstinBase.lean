module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Waldemar Hołubowski, Sławomir Kusiński, "On the methods of reduction of some types of
Marczewski-Burstin measurable functions to continuous functions on products of perfect sets",
arXiv:2506.06458 (arXiv:2506.06458v2), https://arxiv.org/abs/2506.06458. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.SetTheory.Descriptive.MarczewskiIdeal

import TauCeti.Topology.Instances.CantorSpace

/-!
# General Marczewski–Burstin Bases, Perfect Cubes, and Silver Cubes

This module formalizes the foundational definitions and elementary structural results from
Sections 1 and 2 of Hołubowski and Kusiński (`arXiv:2506.06458v2`):

1. **General Marczewski–Burstin bases** (`IsMarczewskiBurstin`, `IsMarczewskiBurstinNull`,
   `IsMarczewskiBurstinMeasurable`): for any family $\mathcal{F} \subseteq \mathcal{P}(\Omega)$,
   $\mathcal{S}(\mathcal{F})$ is an algebra of sets and $\mathcal{S}_0(\mathcal{F})$ is an ideal
   within $\mathcal{S}(\mathcal{F})$.
2. **Product cube families for $d \le \omega$** (`CubeIdx`):
   - Perfect $d$-cubes (`IsPerfectCube`, `perfectCubes`), the $(s^d)$ algebra (`IsMarczewskiS`),
     and the nowhere $(s^d)$-ideal (`IsMarczewskiSNull`).
   - Silver $d$-cubes (`silverCylinder`, `IsSilverCube`, `silverCubes`), showing every Silver
     $d$-cube is a perfect $d$-cube, together with $(v^d)$ and $(v^d_0)$.

## Main declarations

- `Papers.arxiv_2506_06458.IsMarczewskiBurstin`,
  `Papers.arxiv_2506_06458.IsMarczewskiBurstinNull`,
  `Papers.arxiv_2506_06458.IsMarczewskiBurstinMeasurable`
- `Papers.arxiv_2506_06458.CubeIdx`, `Papers.arxiv_2506_06458.IsPerfectCube`,
  `Papers.arxiv_2506_06458.perfectCubes`, `Papers.arxiv_2506_06458.IsMarczewskiS`,
  `Papers.arxiv_2506_06458.IsMarczewskiSNull`,
  `Papers.arxiv_2506_06458.IsMarczewskiSMeasurable`
- `Papers.arxiv_2506_06458.silverCylinder`, `Papers.arxiv_2506_06458.IsSilverCube`,
  `Papers.arxiv_2506_06458.silverCubes`, `Papers.arxiv_2506_06458.IsMarczewskiV`,
  `Papers.arxiv_2506_06458.IsMarczewskiVNull`,
  `Papers.arxiv_2506_06458.IsMarczewskiVMeasurable`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 1 (eq. `\label{MarBur}`, L69–98, L112–113): `IsMarczewskiBurstin`,
  `IsMarczewskiBurstinNull`, `IsMarczewskiBurstinMeasurable`, algebra and ideal closure lemmas.
- Section 2 (L160–173): `CubeIdx`, `IsPerfectCube`, `perfectCubes`, `IsMarczewskiS`,
  `IsMarczewskiSNull`.
- Section 2 (L246–262): `silverCylinder`, `IsSilverCube`, `silverCubes`,
  `IsSilverCube.isPerfectCube`, `IsMarczewskiV`, `IsMarczewskiVNull`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Topology Descriptive
open scoped ENNReal

section GeneralMarczewskiBurstin

variable {Ω : Type*}

/-- A subset $S \subseteq \Omega$ belongs to the Marczewski–Burstin algebra
$\mathcal{S}(\mathcal{F})$ if every $P \in \mathcal{F}$ contains some $Q \in \mathcal{F}$ with
$Q \subseteq S \cap P$ or $Q \subseteq S^{\mathrm{c}} \cap P$. -/
def IsMarczewskiBurstin (ℱ : Set (Set Ω)) (S : Set Ω) : Prop :=
  ∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ S ∩ P ∨ Q ⊆ Sᶜ ∩ P

/-- Definitional unfolding of `IsMarczewskiBurstin`. -/
lemma isMarczewskiBurstin_def (ℱ : Set (Set Ω)) (S : Set Ω) :
    IsMarczewskiBurstin ℱ S = (∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ S ∩ P ∨ Q ⊆ Sᶜ ∩ P) := by
  rfl

/-- Unfolding characterization of `IsMarczewskiBurstin`. -/
@[simp, grind =]
lemma isMarczewskiBurstin_iff {ℱ : Set (Set Ω)} {S : Set Ω} :
    IsMarczewskiBurstin ℱ S ↔ ∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ S ∩ P ∨ Q ⊆ Sᶜ ∩ P := by
  exact Iff.rfl

/-- Alternative characterization of `IsMarczewskiBurstin` using $Q \subseteq P$ and
$Q \subseteq S \lor \mathrm{Disjoint}\;Q\;S$. -/
lemma isMarczewskiBurstin_iff_subset_or_disjoint {ℱ : Set (Set Ω)} {S : Set Ω} :
    IsMarczewskiBurstin ℱ S ↔ ∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ P ∧ (Q ⊆ S ∨ Disjoint Q S) := by
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨Q, hQ, hsub⟩ := h P hP
    rcases hsub with h1 | h2
    · exact ⟨Q, hQ, h1.trans inter_subset_right, Or.inl (h1.trans inter_subset_left)⟩
    · exact ⟨Q, hQ, h2.trans inter_subset_right,
        Or.inr (subset_compl_iff_disjoint_right.mp (h2.trans inter_subset_left))⟩
  · obtain ⟨Q, hQ, hQP, hSD⟩ := h P hP
    refine ⟨Q, hQ, hSD.elim (fun hS ↦ Or.inl (subset_inter hS hQP))
      (fun hD ↦ Or.inr (subset_inter (subset_compl_iff_disjoint_right.mpr hD) hQP))⟩

/-- A subset $S \subseteq \Omega$ belongs to the Marczewski–Burstin ideal
$\mathcal{S}_0(\mathcal{F})$ if every $P \in \mathcal{F}$ contains some $Q \in \mathcal{F}$ with
$Q \subseteq S^{\mathrm{c}} \cap P$. -/
def IsMarczewskiBurstinNull (ℱ : Set (Set Ω)) (S : Set Ω) : Prop :=
  ∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ Sᶜ ∩ P

/-- Definitional unfolding of `IsMarczewskiBurstinNull`. -/
lemma isMarczewskiBurstinNull_def (ℱ : Set (Set Ω)) (S : Set Ω) :
    IsMarczewskiBurstinNull ℱ S = (∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ Sᶜ ∩ P) := by
  rfl

/-- Unfolding characterization of `IsMarczewskiBurstinNull`. -/
@[simp, grind =]
lemma isMarczewskiBurstinNull_iff {ℱ : Set (Set Ω)} {S : Set Ω} :
    IsMarczewskiBurstinNull ℱ S ↔ ∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ Sᶜ ∩ P := by
  exact Iff.rfl

/-- Alternative characterization of `IsMarczewskiBurstinNull` using $Q \subseteq P$ and
disjointness from $S$. -/
lemma isMarczewskiBurstinNull_iff_disjoint {ℱ : Set (Set Ω)} {S : Set Ω} :
    IsMarczewskiBurstinNull ℱ S ↔ ∀ P ∈ ℱ, ∃ Q ∈ ℱ, Q ⊆ P ∧ Disjoint Q S := by
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨Q, hQ, hsub⟩ := h P hP
    exact ⟨Q, hQ, hsub.trans inter_subset_right,
      subset_compl_iff_disjoint_right.mp (hsub.trans inter_subset_left)⟩
  · obtain ⟨Q, hQ, hQP, hD⟩ := h P hP
    exact ⟨Q, hQ, subset_inter (subset_compl_iff_disjoint_right.mpr hD) hQP⟩

/-- Every set in $\mathcal{S}_0(\mathcal{F})$ lies in $\mathcal{S}(\mathcal{F})$. -/
lemma IsMarczewskiBurstinNull.isMarczewskiBurstin {ℱ : Set (Set Ω)} {S : Set Ω}
    (hS : IsMarczewskiBurstinNull ℱ S) : IsMarczewskiBurstin ℱ S := fun P hP ↦
  let ⟨Q, hQ, hsub⟩ := hS P hP; ⟨Q, hQ, Or.inr hsub⟩

/-- The empty set belongs to $\mathcal{S}_0(\mathcal{F})$ for every family $\mathcal{F}$. -/
@[grind .]
lemma isMarczewskiBurstinNull_empty (ℱ : Set (Set Ω)) : IsMarczewskiBurstinNull ℱ ∅ :=
  fun P hP ↦ ⟨P, hP, by simp⟩

/-- The empty set belongs to $\mathcal{S}(\mathcal{F})$ for every family $\mathcal{F}$. -/
@[grind .]
lemma isMarczewskiBurstin_empty (ℱ : Set (Set Ω)) : IsMarczewskiBurstin ℱ ∅ :=
  (isMarczewskiBurstinNull_empty ℱ).isMarczewskiBurstin

/-- The whole space belongs to $\mathcal{S}(\mathcal{F})$ for every family $\mathcal{F}$. -/
@[grind .]
lemma isMarczewskiBurstin_univ (ℱ : Set (Set Ω)) : IsMarczewskiBurstin ℱ Set.univ :=
  fun P hP ↦ ⟨P, hP, Or.inl (by simp)⟩

/-- $\mathcal{S}(\mathcal{F})$ is closed under complements. -/
lemma IsMarczewskiBurstin.compl {ℱ : Set (Set Ω)} {S : Set Ω} (hS : IsMarczewskiBurstin ℱ S) :
    IsMarczewskiBurstin ℱ Sᶜ := fun P hP ↦ by
  obtain ⟨Q, hQ, h1 | h2⟩ := hS P hP
  · exact ⟨Q, hQ, Or.inr (by simpa using h1)⟩
  · exact ⟨Q, hQ, Or.inl h2⟩

/-- Complementation invariance of $\mathcal{S}(\mathcal{F})$. -/
@[grind =]
lemma isMarczewskiBurstin_compl_iff {ℱ : Set (Set Ω)} {S : Set Ω} :
    IsMarczewskiBurstin ℱ Sᶜ ↔ IsMarczewskiBurstin ℱ S :=
  ⟨fun h ↦ compl_compl S ▸ h.compl, IsMarczewskiBurstin.compl⟩

/-- $\mathcal{S}(\mathcal{F})$ is closed under binary intersections. -/
lemma IsMarczewskiBurstin.inter {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hA : IsMarczewskiBurstin ℱ A) (hB : IsMarczewskiBurstin ℱ B) :
    IsMarczewskiBurstin ℱ (A ∩ B) := by
  rw [isMarczewskiBurstin_iff_subset_or_disjoint] at hA hB ⊢
  intro P hP
  obtain ⟨Q₁, hQ₁, hQ₁P, hQ₁A | hQ₁D⟩ := hA P hP
  · obtain ⟨Q₂, hQ₂, hQ₂Q₁, hQ₂B | hQ₂D⟩ := hB Q₁ hQ₁
    · exact ⟨Q₂, hQ₂, hQ₂Q₁.trans hQ₁P, Or.inl (subset_inter (hQ₂Q₁.trans hQ₁A) hQ₂B)⟩
    · exact ⟨Q₂, hQ₂, hQ₂Q₁.trans hQ₁P, Or.inr (hQ₂D.mono_right inter_subset_right)⟩
  · exact ⟨Q₁, hQ₁, hQ₁P, Or.inr (hQ₁D.mono_right inter_subset_left)⟩

/-- $\mathcal{S}(\mathcal{F})$ is closed under binary unions. -/
lemma IsMarczewskiBurstin.union {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hA : IsMarczewskiBurstin ℱ A) (hB : IsMarczewskiBurstin ℱ B) :
    IsMarczewskiBurstin ℱ (A ∪ B) := by
  rw [← isMarczewskiBurstin_compl_iff, compl_union]
  exact hA.compl.inter hB.compl

/-- $\mathcal{S}(\mathcal{F})$ is closed under set differences. -/
lemma IsMarczewskiBurstin.sdiff {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hA : IsMarczewskiBurstin ℱ A) (hB : IsMarczewskiBurstin ℱ B) :
    IsMarczewskiBurstin ℱ (A \ B) :=
  hA.inter hB.compl

/-- $\mathcal{S}_0(\mathcal{F})$ is downward closed under subsets. -/
lemma IsMarczewskiBurstinNull.mono {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hB : IsMarczewskiBurstinNull ℱ B) (hsub : A ⊆ B) :
    IsMarczewskiBurstinNull ℱ A := fun P hP ↦
  let ⟨Q, hQ, hQsub⟩ := hB P hP
  ⟨Q, hQ, hQsub.trans (inter_subset_inter_left P (compl_subset_compl.mpr hsub))⟩

/-- $\mathcal{S}_0(\mathcal{F})$ is closed under binary unions. -/
lemma IsMarczewskiBurstinNull.union {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hA : IsMarczewskiBurstinNull ℱ A) (hB : IsMarczewskiBurstinNull ℱ B) :
    IsMarczewskiBurstinNull ℱ (A ∪ B) := by
  rw [isMarczewskiBurstinNull_iff_disjoint] at hA hB ⊢
  intro P hP
  obtain ⟨Q₁, hQ₁, hQ₁P, hD₁⟩ := hA P hP
  obtain ⟨Q₂, hQ₂, hQ₂Q₁, hD₂⟩ := hB Q₁ hQ₁
  exact ⟨Q₂, hQ₂, hQ₂Q₁.trans hQ₁P, disjoint_union_right.mpr ⟨hD₁.mono_left hQ₂Q₁, hD₂⟩⟩

/-- Intersections with a left factor in $\mathcal{S}_0(\mathcal{F})$ lie in
$\mathcal{S}_0(\mathcal{F})$. -/
lemma IsMarczewskiBurstinNull.inter_left {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hA : IsMarczewskiBurstinNull ℱ A) : IsMarczewskiBurstinNull ℱ (A ∩ B) :=
  hA.mono inter_subset_left

/-- Intersections with a right factor in $\mathcal{S}_0(\mathcal{F})$ lie in
$\mathcal{S}_0(\mathcal{F})$. -/
lemma IsMarczewskiBurstinNull.inter_right {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hB : IsMarczewskiBurstinNull ℱ B) : IsMarczewskiBurstinNull ℱ (A ∩ B) :=
  hB.mono inter_subset_right

/-- Set differences with a minuend in $\mathcal{S}_0(\mathcal{F})$ lie in
$\mathcal{S}_0(\mathcal{F})$. -/
lemma IsMarczewskiBurstinNull.sdiff {ℱ : Set (Set Ω)} {A B : Set Ω}
    (hA : IsMarczewskiBurstinNull ℱ A) : IsMarczewskiBurstinNull ℱ (A \ B) :=
  hA.mono sdiff_subset

/-- A map $f : \Omega \to Y$ into a topological space $Y$ is $\mathcal{S}(\mathcal{F})$-measurable
if the preimage of every open subset of $Y$ belongs to $\mathcal{S}(\mathcal{F})$. -/
def IsMarczewskiBurstinMeasurable {Y : Type*} [TopologicalSpace Y]
    (ℱ : Set (Set Ω)) (f : Ω → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsMarczewskiBurstin ℱ (f ⁻¹' U)

/-- Definitional unfolding of `IsMarczewskiBurstinMeasurable`. -/
lemma isMarczewskiBurstinMeasurable_def {Y : Type*} [TopologicalSpace Y]
    (ℱ : Set (Set Ω)) (f : Ω → Y) :
    IsMarczewskiBurstinMeasurable ℱ f =
      (∀ U : Set Y, IsOpen U → IsMarczewskiBurstin ℱ (f ⁻¹' U)) := by
  rfl

/-- Unfolding characterization of `IsMarczewskiBurstinMeasurable`. -/
@[simp, grind =]
lemma isMarczewskiBurstinMeasurable_iff {Y : Type*} [TopologicalSpace Y]
    {ℱ : Set (Set Ω)} {f : Ω → Y} :
    IsMarczewskiBurstinMeasurable ℱ f ↔
      ∀ U : Set Y, IsOpen U → IsMarczewskiBurstin ℱ (f ⁻¹' U) := by
  exact Iff.rfl

end GeneralMarczewskiBurstin

section CubeIndices

/-- Coordinate index type $\{m \in \mathbb{N} \mid m < d\}$ for a dimension $d \le \omega$
(`d : ℕ∞`). -/
abbrev CubeIdx (d : ℕ∞) : Type := {m : ℕ // (m : ℕ∞) < d}

/-- Unique coordinate index instance for dimension `d = 1`. -/
scoped instance instUniqueCubeIdxOne : Unique (CubeIdx 1) where
  default := ⟨0, by norm_num⟩
  uniq m := Subtype.ext (by
    have hm : m.1 < 1 := Nat.cast_lt.mp m.2
    change m.1 = 0
    omega)

/-- Equivalence identifying `CubeIdx 1` with `Unit`. -/
def cubeIdxOneEquiv : CubeIdx 1 ≃ Unit where
  toFun _ := ()
  invFun _ := default
  left_inv _ := Subsingleton.elim _ _
  right_inv u := by cases u; rfl

/-- Equivalence identifying `CubeIdx ⊤` with `ℕ`. -/
def cubeIdxTopEquiv : CubeIdx ⊤ ≃ ℕ where
  toFun m := m.1
  invFun m := ⟨m, WithTop.coe_lt_top m⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Equivalence identifying `CubeIdx n` with `Fin n` for finite $n : \mathbb{N}$. -/
def cubeIdxNatEquiv (n : ℕ) : CubeIdx (n : ℕ∞) ≃ Fin n where
  toFun m := ⟨m.1, Nat.cast_lt.mp m.2⟩
  invFun m := ⟨m.1, Nat.cast_lt.mpr m.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl

/-- Coordinate index type `CubeIdx d` is finite whenever `d < ⊤`. -/
lemma finite_cubeIdx_of_lt_top {d : ℕ∞} (hd : d < ⊤) : Finite (CubeIdx d) := by
  lift d to ℕ using hd.ne
  exact Equiv.finite_iff (cubeIdxNatEquiv d) |>.mpr inferInstance

end CubeIndices

section PerfectCubes

/-- A subset $P \subseteq \prod_{m < d} X_m$ is a **perfect $d$-cube** if $P = \prod_{m < d} P_m$
where each factor $P_m \subseteq X_m$ is closed, nonempty, and dense-in-itself (`Perfect`). -/
def IsPerfectCube {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    (P : Set (∀ m, X m)) : Prop :=
  ∃ F : ∀ m, Set (X m), (∀ m, Perfect (F m) ∧ (F m).Nonempty) ∧ P = Set.univ.pi F

/-- Definitional unfolding of `IsPerfectCube`. -/
lemma isPerfectCube_def {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    (P : Set (∀ m, X m)) :
    IsPerfectCube P =
      (∃ F : ∀ m, Set (X m), (∀ m, Perfect (F m) ∧ (F m).Nonempty) ∧ P = Set.univ.pi F) := by
  rfl

/-- Unfolding characterization of `IsPerfectCube`. -/
@[simp, grind =]
lemma isPerfectCube_iff {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    {P : Set (∀ m, X m)} :
    IsPerfectCube P ↔
      ∃ F : ∀ m, Set (X m), (∀ m, Perfect (F m) ∧ (F m).Nonempty) ∧ P = Set.univ.pi F := by
  exact Iff.rfl

/-- The family of all perfect $d$-cubes in $\prod_{m < d} X_m$. -/
def perfectCubes (d : ℕ∞) (X : CubeIdx d → Type*) [∀ m, TopologicalSpace (X m)] :
    Set (Set (∀ m, X m)) :=
  {P | IsPerfectCube P}

/-- Definitional unfolding of `perfectCubes`. -/
lemma perfectCubes_def (d : ℕ∞) (X : CubeIdx d → Type*) [∀ m, TopologicalSpace (X m)] :
    perfectCubes d X = {P | IsPerfectCube P} := by
  rfl

/-- Membership characterization for `perfectCubes`. -/
@[simp, grind =]
lemma mem_perfectCubes_iff {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    {P : Set (∀ m, X m)} : P ∈ perfectCubes d X ↔ IsPerfectCube P := by
  exact Iff.rfl

/-- Every perfect $d$-cube is nonempty. -/
lemma IsPerfectCube.nonempty {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    {P : Set (∀ m, X m)} (hP : IsPerfectCube P) : P.Nonempty := by
  rcases hP with ⟨F, hF, rfl⟩
  exact Set.univ_pi_nonempty_iff.mpr fun m ↦ (hF m).2

/-- Every perfect $d$-cube is closed in the product topology. -/
lemma IsPerfectCube.isClosed {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    {P : Set (∀ m, X m)} (hP : IsPerfectCube P) : IsClosed P := by
  rcases hP with ⟨F, hF, rfl⟩
  exact isClosed_set_pi fun m _ ↦ (hF m).1.closed

/-- Factor projections reconstruct the unique generating factors of a perfect $d$-cube. -/
lemma IsPerfectCube.eq_pi_image_eval {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    {P : Set (∀ m, X m)} (hP : IsPerfectCube P) :
    P = Set.univ.pi (fun m ↦ (fun x : ∀ k, X k ↦ x m) '' P) ∧
      ∀ m, Perfect ((fun x : ∀ k, X k ↦ x m) '' P) ∧
        ((fun x : ∀ k, X k ↦ x m) '' P).Nonempty := by
  classical
  rcases hP with ⟨F, hF, rfl⟩
  have himg : ∀ m, ((fun x : ∀ k, X k ↦ x m) '' Set.univ.pi F) = F m := by
    intro m
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx m (mem_univ m)
    · choose g hg using fun k ↦ (hF k).2
      refine ⟨Function.update g m y, fun k _ ↦ ?_, Function.update_self m y g⟩
      rcases eq_or_ne k m with rfl | hne
      · simp [hy]
      · simp [hne, hg k]
  refine ⟨?_, fun m ↦ himg m ▸ hF m⟩
  ext x
  simp only [mem_univ_pi, himg]

/-- The whole product space is a perfect $d$-cube when each factor is nonempty and dense in
itself. -/
lemma isPerfectCube_univ {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    [∀ m, PerfectSpace (X m)] [∀ m, Nonempty (X m)] :
    IsPerfectCube (Set.univ : Set (∀ m, X m)) :=
  ⟨fun m ↦ Set.univ, fun m ↦ ⟨PerfectSpace.univ_perfect (X m), Set.univ_nonempty⟩, by simp⟩

/-- The product-wise Marczewski $(s^d)$-property on $\prod_{m < d} X_m$. -/
abbrev IsMarczewskiS {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    (A : Set (∀ m, X m)) : Prop :=
  IsMarczewskiBurstin (perfectCubes d X) A

/-- Definitional unfolding of `IsMarczewskiS`. -/
lemma isMarczewskiS_def {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    (A : Set (∀ m, X m)) :
    IsMarczewskiS A = IsMarczewskiBurstin (perfectCubes d X) A := by
  rfl

/-- Unfolding characterization of `IsMarczewskiS`. -/
lemma isMarczewskiS_iff {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    {A : Set (∀ m, X m)} :
    IsMarczewskiS A ↔ ∀ P ∈ perfectCubes d X, ∃ Q ∈ perfectCubes d X, Q ⊆ A ∩ P ∨ Q ⊆ Aᶜ ∩ P :=
  isMarczewskiBurstin_iff

/-- Subset-or-disjoint characterization of `IsMarczewskiS`. -/
lemma isMarczewskiS_iff_subset_or_disjoint {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] {A : Set (∀ m, X m)} :
    IsMarczewskiS A ↔
      ∀ P ∈ perfectCubes d X, ∃ Q ∈ perfectCubes d X, Q ⊆ P ∧ (Q ⊆ A ∨ Disjoint Q A) :=
  isMarczewskiBurstin_iff_subset_or_disjoint

/-- The product-wise nowhere $(s^d)$-property ($s^d_0$) on $\prod_{m < d} X_m$. -/
abbrev IsMarczewskiSNull {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    (A : Set (∀ m, X m)) : Prop :=
  IsMarczewskiBurstinNull (perfectCubes d X) A

/-- Definitional unfolding of `IsMarczewskiSNull`. -/
lemma isMarczewskiSNull_def {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    (A : Set (∀ m, X m)) :
    IsMarczewskiSNull A = IsMarczewskiBurstinNull (perfectCubes d X) A := by
  rfl

/-- Unfolding characterization of `IsMarczewskiSNull`. -/
lemma isMarczewskiSNull_iff {d : ℕ∞} {X : CubeIdx d → Type*} [∀ m, TopologicalSpace (X m)]
    {A : Set (∀ m, X m)} :
    IsMarczewskiSNull A ↔ ∀ P ∈ perfectCubes d X, ∃ Q ∈ perfectCubes d X, Q ⊆ Aᶜ ∩ P :=
  isMarczewskiBurstinNull_iff

/-- Disjointness characterization of `IsMarczewskiSNull`. -/
lemma isMarczewskiSNull_iff_disjoint {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] {A : Set (∀ m, X m)} :
    IsMarczewskiSNull A ↔
      ∀ P ∈ perfectCubes d X, ∃ Q ∈ perfectCubes d X, Q ⊆ P ∧ Disjoint Q A :=
  isMarczewskiBurstinNull_iff_disjoint

/-- $(s^d)$-measurability of functions $\prod_{m < d} X_m \to Y$. -/
abbrev IsMarczewskiSMeasurable {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] {Y : Type*} [TopologicalSpace Y] (f : (∀ m, X m) → Y) : Prop :=
  IsMarczewskiBurstinMeasurable (perfectCubes d X) f

/-- Definitional unfolding of `IsMarczewskiSMeasurable`. -/
lemma isMarczewskiSMeasurable_def {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] {Y : Type*} [TopologicalSpace Y] (f : (∀ m, X m) → Y) :
    IsMarczewskiSMeasurable f = IsMarczewskiBurstinMeasurable (perfectCubes d X) f := by
  rfl

/-- Unfolding characterization of `IsMarczewskiSMeasurable`. -/
lemma isMarczewskiSMeasurable_iff {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] {Y : Type*} [TopologicalSpace Y] {f : (∀ m, X m) → Y} :
    IsMarczewskiSMeasurable f ↔ ∀ U : Set Y, IsOpen U → IsMarczewskiS (f ⁻¹' U) :=
  isMarczewskiBurstinMeasurable_iff

/-- Equivalence between `IsMarczewskiSNull` at $d = 1$ (transferred along `Homeomorph.funUnique`)
and `Descriptive.IsMarczewskiNull`. -/
theorem isMarczewskiSNull_one_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsMarczewskiSNull (d := 1) (X := fun _ ↦ X)
      (Homeomorph.funUnique (CubeIdx 1) X ⁻¹' A) ↔ IsMarczewskiNull A := by
  let e : (CubeIdx 1 → X) ≃ₜ X := Homeomorph.funUnique (CubeIdx 1) X
  rw [isMarczewskiSNull_iff_disjoint, isMarczewskiNull_iff]
  let i0 : CubeIdx 1 := default
  have huniq : ∀ m : CubeIdx 1, m = i0 := fun m ↦ Subsingleton.elim m i0
  constructor
  · intro h P hP hne
    let P' : Set (CubeIdx 1 → X) := Set.univ.pi fun _ ↦ P
    have hP' : IsPerfectCube P' := ⟨fun _ ↦ P, fun _ ↦ ⟨hP, hne⟩, rfl⟩
    obtain ⟨Q', hQ', hQ'P, hD⟩ := h P' hP'
    obtain ⟨G, hG, rfl⟩ := hQ'
    refine ⟨G i0, ?_, (hG i0).1, (hG i0).2, ?_⟩
    · intro x hx
      have hx' : (fun _ : CubeIdx 1 ↦ x) ∈ Set.univ.pi G := fun m _ ↦ (huniq m) ▸ hx
      exact (hQ'P hx') i0 (mem_univ i0)
    · rw [disjoint_left] at hD ⊢
      intro x hx hxA
      have hx' : (fun _ : CubeIdx 1 ↦ x) ∈ Set.univ.pi G := fun m _ ↦ (huniq m) ▸ hx
      exact hD hx' (by simpa [e] using hxA)
  · intro h P hP
    rcases hP with ⟨F, hF, rfl⟩
    obtain ⟨Q, hQP, hQ_perf, hQ_ne, hD⟩ := h (hF i0).1 (hF i0).2
    refine ⟨Set.univ.pi fun _ ↦ Q, ⟨fun _ ↦ Q, fun _ ↦ ⟨hQ_perf, hQ_ne⟩, rfl⟩, ?_, ?_⟩
    · intro f hf m _
      rw [huniq m]
      exact hQP (hf i0 (mem_univ i0))
    · rw [disjoint_left] at hD ⊢
      intro f hf hfA
      have hfi : f i0 ∈ Q := hf i0 (mem_univ i0)
      exact hD hfi (by simpa [e] using hfA)

end PerfectCubes

section SilverCubes

/-- The Silver cylinder $[h]$ associated to a domain $D \subseteq \mathbb{N}$ and bit function
$h : \mathbb{N} \to \mathrm{Bool}$, consisting of all $x \in 2^\omega$ agreeing with $h$ on $D$. -/
def silverCylinder (D : Set ℕ) (h : ℕ → Bool) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ n ∈ D, x n = h n}

/-- Definitional unfolding of `silverCylinder`. -/
lemma silverCylinder_def (D : Set ℕ) (h : ℕ → Bool) :
    silverCylinder D h = {x : ℕ → Bool | ∀ n ∈ D, x n = h n} := by
  rfl

/-- Membership characterization for `silverCylinder`. -/
@[simp, grind =]
lemma mem_silverCylinder_iff {D : Set ℕ} {h x : ℕ → Bool} :
    x ∈ silverCylinder D h ↔ ∀ n ∈ D, x n = h n := by
  exact Iff.rfl

/-- Every Silver cylinder $[h]$ is closed in Cantor space $2^\omega$. -/
lemma isClosed_silverCylinder (D : Set ℕ) (h : ℕ → Bool) : IsClosed (silverCylinder D h) := by
  have heq : silverCylinder D h = ⋂ n ∈ D, (fun x : ℕ → Bool ↦ x n) ⁻¹' {h n} := by
    ext x; simp [silverCylinder]
  rw [heq]
  exact isClosed_biInter fun n _ ↦ (isClosed_discrete {h n}).preimage (continuous_apply n)

/-- Every Silver cylinder $[h]$ is nonempty, containing `h`. -/
lemma silverCylinder_nonempty (D : Set ℕ) (h : ℕ → Bool) : (silverCylinder D h).Nonempty :=
  ⟨h, fun _ _ ↦ rfl⟩

/-- Inclusion characterization between Silver cylinders. -/
lemma silverCylinder_subset_iff {D₁ D₂ : Set ℕ} {h₁ h₂ : ℕ → Bool} :
    silverCylinder D₁ h₁ ⊆ silverCylinder D₂ h₂ ↔
      D₂ ⊆ D₁ ∧ ∀ n ∈ D₂, h₁ n = h₂ n := by
  classical
  refine ⟨fun hsub ↦ ⟨fun n hnD₂ ↦ by_contra fun hnD₁ ↦ ?_, fun n hnD₂ ↦ ?_⟩,
    fun ⟨hD, hh⟩ x hx n hnD₂ ↦ (hx n (hD hnD₂)).trans (hh n hnD₂)⟩
  · let y : ℕ → Bool := fun k ↦ if k = n then !h₂ n else h₁ k
    have hy₁ : y ∈ silverCylinder D₁ h₁ := fun k hk ↦ by
      have hkn : k ≠ n := fun hEq ↦ hnD₁ (hEq ▸ hk)
      simp [y, hkn]
    have hy₂ := hsub hy₁ n hnD₂
    simp [y] at hy₂
  · exact hsub (fun _ _ ↦ rfl) n hnD₂

/-- Every Silver cylinder $[h]$ with coinfinite domain $D$ is closed, nonempty, and dense-in-itself
(`Perfect`). -/
theorem silverCylinder_perfect_nonempty {D : Set ℕ} (hD : Dᶜ.Infinite) (h : ℕ → Bool) :
    Perfect (silverCylinder D h) ∧ (silverCylinder D h).Nonempty := by
  refine ⟨⟨isClosed_silverCylinder D h, preperfect_iff_nhds.mpr ?_⟩, silverCylinder_nonempty D h⟩
  intro x hx U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hsub⟩ := hU
  let N : ℕ := I.sup id + 1
  obtain ⟨k, hkDc, hkN⟩ := hD.exists_gt N
  let y : ℕ → Bool := PiNat.flipAt k x
  have hyU : y ∈ U := hsub fun i hi ↦ by
    have hik : i ≠ k := fun hEq ↦ by
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      omega
    rw [show y i = x i from PiNat.flipAt_apply_of_ne hik x]
    exact mem_of_mem_nhds (ht i)
  have hyS : y ∈ silverCylinder D h := fun n hnD ↦ by
    have hnk : n ≠ k := fun hEq ↦ hkDc (hEq ▸ hnD)
    rw [show y n = x n from PiNat.flipAt_apply_of_ne hnk x]
    exact hx n hnD
  have hyx : y ≠ x := fun hEq ↦ by
    have := congrFun hEq k
    simp [y] at this
  exact ⟨y, ⟨hyU, hyS⟩, hyx⟩

/-- A subset $P \subseteq (2^\omega)^d$ is a **Silver $d$-cube** if $P = \prod_{m < d} [h_m]$ where
each partial selector $h_m$ has coinfinite domain $D_m \subseteq \mathbb{N}$. -/
def IsSilverCube {d : ℕ∞} (P : Set (CubeIdx d → (ℕ → Bool))) : Prop :=
  ∃ (D : CubeIdx d → Set ℕ) (h : CubeIdx d → ℕ → Bool),
    (∀ m, (D m)ᶜ.Infinite) ∧ P = Set.univ.pi fun m ↦ silverCylinder (D m) (h m)

/-- Definitional unfolding of `IsSilverCube`. -/
lemma isSilverCube_def {d : ℕ∞} (P : Set (CubeIdx d → (ℕ → Bool))) :
    IsSilverCube P =
      (∃ (D : CubeIdx d → Set ℕ) (h : CubeIdx d → ℕ → Bool),
        (∀ m, (D m)ᶜ.Infinite) ∧ P = Set.univ.pi fun m ↦ silverCylinder (D m) (h m)) := by
  rfl

/-- Unfolding characterization of `IsSilverCube`. -/
@[simp, grind =]
lemma isSilverCube_iff {d : ℕ∞} {P : Set (CubeIdx d → (ℕ → Bool))} :
    IsSilverCube P ↔
      ∃ (D : CubeIdx d → Set ℕ) (h : CubeIdx d → ℕ → Bool),
        (∀ m, (D m)ᶜ.Infinite) ∧ P = Set.univ.pi fun m ↦ silverCylinder (D m) (h m) := by
  exact Iff.rfl

/-- The family of all Silver $d$-cubes in $(2^\omega)^d$. -/
def silverCubes (d : ℕ∞) : Set (Set (CubeIdx d → (ℕ → Bool))) :=
  {P | IsSilverCube P}

/-- Definitional unfolding of `silverCubes`. -/
lemma silverCubes_def (d : ℕ∞) :
    silverCubes d = {P | IsSilverCube P} := by
  rfl

/-- Membership characterization for `silverCubes`. -/
@[simp, grind =]
lemma mem_silverCubes_iff {d : ℕ∞} {P : Set (CubeIdx d → (ℕ → Bool))} :
    P ∈ silverCubes d ↔ IsSilverCube P := by
  exact Iff.rfl

/-- Every Silver $d$-cube is a perfect $d$-cube. -/
theorem IsSilverCube.isPerfectCube {d : ℕ∞} {P : Set (CubeIdx d → (ℕ → Bool))}
    (hP : IsSilverCube P) : IsPerfectCube P := by
  rcases hP with ⟨D, h, hD, rfl⟩
  exact ⟨fun m ↦ silverCylinder (D m) (h m),
    fun m ↦ silverCylinder_perfect_nonempty (hD m) (h m), rfl⟩

/-- Every Silver $d$-cube is nonempty. -/
lemma IsSilverCube.nonempty {d : ℕ∞} {P : Set (CubeIdx d → (ℕ → Bool))} (hP : IsSilverCube P) :
    P.Nonempty :=
  hP.isPerfectCube.nonempty

/-- Every Silver $d$-cube is closed in the product topology. -/
lemma IsSilverCube.isClosed {d : ℕ∞} {P : Set (CubeIdx d → (ℕ → Bool))} (hP : IsSilverCube P) :
    IsClosed P :=
  hP.isPerfectCube.isClosed

/-- The whole space $(2^\omega)^d$ is a Silver $d$-cube. -/
lemma isSilverCube_univ (d : ℕ∞) :
    IsSilverCube (Set.univ : Set (CubeIdx d → (ℕ → Bool))) :=
  ⟨fun _ ↦ ∅, fun _ _ ↦ false, fun _ ↦ by simpa using Set.infinite_univ, by
    ext x; simp [silverCylinder]⟩

/-- The product-wise Silver $(v^d)$-property on $(2^\omega)^d$. -/
abbrev IsMarczewskiV {d : ℕ∞} (A : Set (CubeIdx d → (ℕ → Bool))) : Prop :=
  IsMarczewskiBurstin (silverCubes d) A

/-- Definitional unfolding of `IsMarczewskiV`. -/
lemma isMarczewskiV_def {d : ℕ∞} (A : Set (CubeIdx d → (ℕ → Bool))) :
    IsMarczewskiV A = IsMarczewskiBurstin (silverCubes d) A := by
  rfl

/-- Unfolding characterization of `IsMarczewskiV`. -/
lemma isMarczewskiV_iff {d : ℕ∞} {A : Set (CubeIdx d → (ℕ → Bool))} :
    IsMarczewskiV A ↔
      ∀ P ∈ silverCubes d, ∃ Q ∈ silverCubes d, Q ⊆ A ∩ P ∨ Q ⊆ Aᶜ ∩ P :=
  isMarczewskiBurstin_iff

/-- Subset-or-disjoint characterization of `IsMarczewskiV`. -/
lemma isMarczewskiV_iff_subset_or_disjoint {d : ℕ∞} {A : Set (CubeIdx d → (ℕ → Bool))} :
    IsMarczewskiV A ↔
      ∀ P ∈ silverCubes d, ∃ Q ∈ silverCubes d, Q ⊆ P ∧ (Q ⊆ A ∨ Disjoint Q A) :=
  isMarczewskiBurstin_iff_subset_or_disjoint

/-- The product-wise nowhere $(v^d)$-property ($v^d_0$) on $(2^\omega)^d$. -/
abbrev IsMarczewskiVNull {d : ℕ∞} (A : Set (CubeIdx d → (ℕ → Bool))) : Prop :=
  IsMarczewskiBurstinNull (silverCubes d) A

/-- Definitional unfolding of `IsMarczewskiVNull`. -/
lemma isMarczewskiVNull_def {d : ℕ∞} (A : Set (CubeIdx d → (ℕ → Bool))) :
    IsMarczewskiVNull A = IsMarczewskiBurstinNull (silverCubes d) A := by
  rfl

/-- Unfolding characterization of `IsMarczewskiVNull`. -/
lemma isMarczewskiVNull_iff {d : ℕ∞} {A : Set (CubeIdx d → (ℕ → Bool))} :
    IsMarczewskiVNull A ↔ ∀ P ∈ silverCubes d, ∃ Q ∈ silverCubes d, Q ⊆ Aᶜ ∩ P :=
  isMarczewskiBurstinNull_iff

/-- Disjointness characterization of `IsMarczewskiVNull`. -/
lemma isMarczewskiVNull_iff_disjoint {d : ℕ∞} {A : Set (CubeIdx d → (ℕ → Bool))} :
    IsMarczewskiVNull A ↔
      ∀ P ∈ silverCubes d, ∃ Q ∈ silverCubes d, Q ⊆ P ∧ Disjoint Q A :=
  isMarczewskiBurstinNull_iff_disjoint

/-- $(v^d)$-measurability of functions $(2^\omega)^d \to Y$. -/
abbrev IsMarczewskiVMeasurable {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (f : (CubeIdx d → (ℕ → Bool)) → Y) : Prop :=
  IsMarczewskiBurstinMeasurable (silverCubes d) f

/-- Definitional unfolding of `IsMarczewskiVMeasurable`. -/
lemma isMarczewskiVMeasurable_def {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (f : (CubeIdx d → (ℕ → Bool)) → Y) :
    IsMarczewskiVMeasurable f = IsMarczewskiBurstinMeasurable (silverCubes d) f := by
  rfl

/-- Unfolding characterization of `IsMarczewskiVMeasurable`. -/
lemma isMarczewskiVMeasurable_iff {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    {f : (CubeIdx d → (ℕ → Bool)) → Y} :
    IsMarczewskiVMeasurable f ↔ ∀ U : Set Y, IsOpen U → IsMarczewskiV (f ⁻¹' U) :=
  isMarczewskiBurstinMeasurable_iff

end SilverCubes

end Papers.arxiv_2506_06458
