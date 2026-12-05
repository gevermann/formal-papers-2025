module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import PaperLib.Combinatorics.Quiver.Tensor
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Combinatorics.Quiver.Covering

/-!
# Braided Quivers, Quiver-Theoretic Yang--Baxter Maps, and Their Structure Categories and Groupoids

Formalization of Section 4 of Davide Ferri and Youichi Shibukawa,
*Structure groupoids of quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`):
quiver-theoretic Yang--Baxter maps (YBMs) on a quiver `Q` over a vertex type `V`, their component
characterizations, non-degeneracy and involutivity, their structure categories and structure
groupoids, functoriality under intertwining fixed-vertex quiver morphisms, and nontrivial
separating witnesses. All declarations live in `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Triple-tensor maps and YBE**: `sigma12`, `sigma23`, `IsYangBaxterMap`, `isYangBaxterMap_id`.
* **Components and YBE characterization**: `midVertex`, `lAct`, `rAct`, `sigma_apply_mk`,
  `leftActMap`, `rightActMap`, `isYangBaxterMap_iff_components`.
* **Non-degeneracy and involutivity**: `IsLeftNondegenerate`, `IsRightNondegenerate`,
  `IsNondegenerate`, `leftActEquiv`, `rightActEquiv`, `IsInvolutive`, `isInvolutive_id`,
  `IsInvolutive.toFixedEquiv`, `isInvolutive_iff_components`.
* **Structure category and groupoid**: `structRel`, `StructCat`, `StructCat.of`,
  `StructCat.sound_step`, `StructCat.lift`, `StructCat.lift_spec`, `StructCat.lift_unique`,
  `structGroupoidRel`, `StructGroupoid`, `StructGroupoid.instGroupoid`, `StructGroupoid.of`,
  `StructGroupoid.sound_step`, `StructGroupoid.lift`, `StructGroupoid.lift_spec`,
  `StructGroupoid.lift_unique`, `StructCat.toStructGroupoid`.
* **Intertwining and functoriality**: `IsIntertwining`, `StructCat.map`, `StructCat.map_id`,
  `StructCat.map_comp`, `StructGroupoid.map`, `StructGroupoid.map_id`,
  `StructGroupoid.map_comp`, `isYangBaxterMap_congr`, `isInvolutive_congr`.
* **Nontrivial witnesses**: `codiscreteBoolXorYBM`, `codiscreteBoolNotYBM`,
  `codiscreteFinThreeYBM`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - `\label{section:structure}` (`sigma12`, `sigma23`, `IsYangBaxterMap`, `IsLeftNondegenerate`,
    `IsRightNondegenerate`, `IsNondegenerate`, `IsInvolutive`)
  - `\label{prop:DYBE-and-I-in-components}`, `\label{yb3}`
    (`isYangBaxterMap_iff_components`)
  - `\label{prop:involutivity-in-components}`, `\label{i2}`
    (`isInvolutive_iff_components`)
  - `\label{defin:struct-grp}` (`structRel`, `StructCat`, `structGroupoidRel`, `StructGroupoid`).

## Formalization notes

None.
-/

public section

universe u u' v v' v₁ v₂ v₃

namespace Papers.arxiv_2503_10327

open CategoryTheory Quiver

/-! ### 1. Triple-tensor maps and the Yang--Baxter equation -/

section Basic

variable {V : Type u} [Q : Quiver.{v} V] (σ : FixedHom (tensor Q Q) (tensor Q Q))

/-- Intermediate junction vertex of `σ ⟨b, x, y⟩` for `x : a ⟶ b` and `y : b ⟶ c`. -/
@[expose] def midVertex {a b c : V} (x : a ⟶ b) (y : b ⟶ c) : V := (σ ⟨b, x, y⟩).mid
/-- Left action component `x ⇀ y : a ⟶ midVertex σ x y` for `x : a ⟶ b` and `y : b ⟶ c`. -/
@[expose] def lAct {a b c : V} (x : a ⟶ b) (y : b ⟶ c) : a ⟶ midVertex σ x y := (σ ⟨b, x, y⟩).fst
/-- Right action component `x ↼ y : midVertex σ x y ⟶ c` for `x : a ⟶ b` and `y : b ⟶ c`. -/
@[expose] def rAct {a b c : V} (x : a ⟶ b) (y : b ⟶ c) : midVertex σ x y ⟶ c := (σ ⟨b, x, y⟩).snd

theorem midVertex_def {a b c : V} (x : a ⟶ b) (y : b ⟶ c) : midVertex σ x y = (σ ⟨b, x, y⟩).mid :=
  rfl
theorem lAct_def {a b c : V} (x : a ⟶ b) (y : b ⟶ c) : lAct σ x y = (σ ⟨b, x, y⟩).fst := rfl
theorem rAct_def {a b c : V} (x : a ⟶ b) (y : b ⟶ c) : rAct σ x y = (σ ⟨b, x, y⟩).snd := rfl
@[simp, grind =] theorem sigma_apply_mk {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    σ ⟨b, x, y⟩ = ⟨midVertex σ x y, lAct σ x y, rAct σ x y⟩ := rfl
theorem sigma_apply {a c : V} (t : TensorHom Q Q a c) :
    σ t = ⟨midVertex σ t.fst t.snd, lAct σ t.fst t.snd, rAct σ t.fst t.snd⟩ := rfl
@[simp, grind =] theorem midVertex_id {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    midVertex (FixedHom.id (tensor Q Q)) x y = b := rfl
@[simp, grind =] theorem lAct_id {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    lAct (FixedHom.id (tensor Q Q)) x y = x := rfl
@[simp, grind =] theorem rAct_id {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    rAct (FixedHom.id (tensor Q Q)) x y = y := rfl

/-- The triple-tensor morphism `σ ⊗ id` on `(Q ⊗ Q) ⊗ Q`. -/
@[expose] def sigma12 : FixedHom (tensor (tensor Q Q) Q) (tensor (tensor Q Q) Q) :=
  σ.tensorMap (FixedHom.id Q)
/-- The triple-tensor morphism `id ⊗ σ` conjugated onto `(Q ⊗ Q) ⊗ Q` via `tensorAssoc`. -/
@[expose] def sigma23 : FixedHom (tensor (tensor Q Q) Q) (tensor (tensor Q Q) Q) :=
  (tensorAssoc Q Q Q).invHom.comp (((FixedHom.id Q).tensorMap σ).comp (tensorAssoc Q Q Q).toHom)

theorem sigma12_def : sigma12 σ = σ.tensorMap (FixedHom.id Q) := rfl
theorem sigma23_def : sigma23 σ = (tensorAssoc Q Q Q).invHom.comp
    (((FixedHom.id Q).tensorMap σ).comp (tensorAssoc Q Q Q).toHom) := rfl
@[simp, grind =] theorem sigma12_apply {a d : V} (t : TensorHom (tensor Q Q) Q a d) :
    (sigma12 σ) t = ⟨t.mid, σ t.fst, t.snd⟩ := rfl
@[simp, grind =] theorem sigma23_apply {a d : V} (t : TensorHom (tensor Q Q) Q a d) :
    (sigma23 σ) t = ⟨midVertex σ t.fst.snd t.snd,
      ⟨t.fst.mid, t.fst.fst, lAct σ t.fst.snd t.snd⟩, rAct σ t.fst.snd t.snd⟩ := rfl
@[simp] theorem sigma12_id :
    sigma12 (FixedHom.id (tensor Q Q)) = FixedHom.id (tensor (tensor Q Q) Q) := by ext a d t; rfl
@[simp] theorem sigma23_id :
    sigma23 (FixedHom.id (tensor Q Q)) = FixedHom.id (tensor (tensor Q Q) Q) := by ext a d t; rfl

/-- A fixed-vertex endomorphism `σ` of `Q ⊗ Q` is a *quiver-theoretic Yang--Baxter map* if
`(σ ⊗ id) ∘ (id ⊗ σ) ∘ (σ ⊗ id) = (id ⊗ σ) ∘ (σ ⊗ id) ∘ (id ⊗ σ)` on `(Q ⊗ Q) ⊗ Q`. -/
@[expose] def IsYangBaxterMap : Prop :=
  (sigma12 σ).comp ((sigma23 σ).comp (sigma12 σ)) =
    (sigma23 σ).comp ((sigma12 σ).comp (sigma23 σ))

theorem isYangBaxterMap_def : IsYangBaxterMap σ ↔
    (sigma12 σ).comp ((sigma23 σ).comp (sigma12 σ)) =
      (sigma23 σ).comp ((sigma12 σ).comp (sigma23 σ)) := Iff.rfl
@[simp, grind =] theorem isYangBaxterMap_iff : IsYangBaxterMap σ ↔
    (sigma12 σ).comp ((sigma23 σ).comp (sigma12 σ)) =
      (sigma23 σ).comp ((sigma12 σ).comp (sigma23 σ)) := Iff.rfl

/-- The identity morphism on `Q ⊗ Q` is a Yang--Baxter map on any quiver `Q`. -/
theorem isYangBaxterMap_id : IsYangBaxterMap (FixedHom.id (tensor Q Q)) := by
  simp only [isYangBaxterMap_iff, sigma12_id, sigma23_id]

/-! ### 2. Star/costar action maps and component characterization of the YBE -/

/-- Cast-free left action map `x ⇀ - : Star b → Star a` induced by an arrow `x : a ⟶ b`. -/
@[expose] def leftActMap {a b : V} (x : a ⟶ b) : Quiver.Star b → Quiver.Star a :=
  fun s ↦ ⟨midVertex σ x s.2, lAct σ x s.2⟩
/-- Cast-free right action map `- ↼ y : Costar b → Costar c` induced by an arrow `y : b ⟶ c`. -/
@[expose] def rightActMap {b c : V} (y : b ⟶ c) : Quiver.Costar b → Quiver.Costar c :=
  fun s ↦ ⟨midVertex σ s.2 y, rAct σ s.2 y⟩

theorem leftActMap_def {a b : V} (x : a ⟶ b) :
    leftActMap σ x = fun s ↦ ⟨midVertex σ x s.2, lAct σ x s.2⟩ := rfl
theorem rightActMap_def {b c : V} (y : b ⟶ c) :
    rightActMap σ y = fun s ↦ ⟨midVertex σ s.2 y, rAct σ s.2 y⟩ := rfl
@[simp, grind =] theorem leftActMap_apply {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    leftActMap σ x ⟨c, y⟩ = ⟨midVertex σ x y, lAct σ x y⟩ := rfl
@[simp, grind =] theorem rightActMap_apply {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    rightActMap σ y ⟨a, x⟩ = ⟨midVertex σ x y, rAct σ x y⟩ := rfl
@[simp] theorem leftActMap_fst {a b : V} (x : a ⟶ b) (s : Quiver.Star b) :
    (leftActMap σ x s).1 = midVertex σ x s.2 := rfl
@[simp] theorem rightActMap_fst {b c : V} (y : b ⟶ c) (s : Quiver.Costar b) :
    (rightActMap σ y s).1 = midVertex σ s.2 y := rfl

private lemma tensorTriple_eq_iff {a d m₁ m₂ n₁ n₂ : V}
    (x₁ : a ⟶ m₁) (y₁ : m₁ ⟶ m₂) (z₁ : m₂ ⟶ d) (x₂ : a ⟶ n₁) (y₂ : n₁ ⟶ n₂) (z₂ : n₂ ⟶ d) :
    (⟨m₂, ⟨m₁, x₁, y₁⟩, z₁⟩ : TensorHom (tensor Q Q) Q a d) = ⟨n₂, ⟨n₁, x₂, y₂⟩, z₂⟩ ↔
      (⟨m₁, x₁⟩ : Quiver.Star a) = ⟨n₁, x₂⟩ ∧ (⟨m₁, m₂, y₁⟩ : Quiver.Total V) = ⟨n₁, n₂, y₂⟩ ∧
      (⟨m₂, z₁⟩ : Quiver.Costar d) = ⟨n₂, z₂⟩ := by
  constructor
  · intro h; injection h with hm2 hfst hz; subst hm2
    have hfst' : (⟨m₁, x₁, y₁⟩ : TensorHom Q Q a m₂) = ⟨n₁, x₂, y₂⟩ := eq_of_heq hfst
    injection hfst' with hm1 hx hy; subst hm1
    rw [eq_of_heq hx, eq_of_heq hy, eq_of_heq hz]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩; cases h1; cases h3; cases h2; rfl

/-- Component characterization of the quiver-theoretic Yang--Baxter equation: `σ` is a
Yang--Baxter map if and only if for every composable triple `x : a ⟶ b`, `y : b ⟶ c`,
`z : c ⟶ d`, the three component identities hold in `Quiver.Star a`, `Quiver.Total V`, and
`Quiver.Costar d`, respectively. -/
theorem isYangBaxterMap_iff_components :
    IsYangBaxterMap σ ↔
      ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : b ⟶ c) (z : c ⟶ d),
        leftActMap σ (lAct σ x y) (leftActMap σ (rAct σ x y) ⟨d, z⟩) =
          leftActMap σ x (leftActMap σ y ⟨d, z⟩) ∧
        (⟨_, _, rAct σ (lAct σ x y) (lAct σ (rAct σ x y) z)⟩ : Quiver.Total V) =
          ⟨_, _, lAct σ (rAct σ x (lAct σ y z)) (rAct σ y z)⟩ ∧
        rightActMap σ z (rightActMap σ y ⟨a, x⟩) =
          rightActMap σ (rAct σ y z) (rightActMap σ (lAct σ y z) ⟨a, x⟩) := by
  rw [isYangBaxterMap_iff, FixedHom.ext_iff']
  exact ⟨fun h _ _ _ _ x y z ↦ (tensorTriple_eq_iff _ _ _ _ _ _).mp (h ⟨_, ⟨_, x, y⟩, z⟩),
    fun h _ _ ⟨_, ⟨_, x, y⟩, z⟩ ↦ (tensorTriple_eq_iff _ _ _ _ _ _).mpr (h x y z)⟩

/-! ### 3. Non-degeneracy and involutivity -/

/-- Left-non-degeneracy: every star action map `leftActMap σ x : Star b → Star a` is bijective. -/
@[expose] def IsLeftNondegenerate : Prop :=
  ∀ ⦃a b : V⦄ (x : a ⟶ b), Function.Bijective (leftActMap σ x)
/-- Right-non-degeneracy: every costar action map `rightActMap σ y : Costar b → Costar c` is
bijective. -/
@[expose] def IsRightNondegenerate : Prop :=
  ∀ ⦃b c : V⦄ (y : b ⟶ c), Function.Bijective (rightActMap σ y)
/-- Non-degeneracy: `σ` is both left- and right-non-degenerate. -/
@[expose] def IsNondegenerate : Prop := IsLeftNondegenerate σ ∧ IsRightNondegenerate σ

theorem isLeftNondegenerate_def :
    IsLeftNondegenerate σ ↔ ∀ ⦃a b : V⦄ (x : a ⟶ b), Function.Bijective (leftActMap σ x) := Iff.rfl
@[simp, grind =] theorem isLeftNondegenerate_iff :
    IsLeftNondegenerate σ ↔ ∀ ⦃a b : V⦄ (x : a ⟶ b), Function.Bijective (leftActMap σ x) := Iff.rfl
theorem isRightNondegenerate_def :
    IsRightNondegenerate σ ↔ ∀ ⦃b c : V⦄ (y : b ⟶ c), Function.Bijective (rightActMap σ y) :=
  Iff.rfl
@[simp, grind =] theorem isRightNondegenerate_iff :
    IsRightNondegenerate σ ↔ ∀ ⦃b c : V⦄ (y : b ⟶ c), Function.Bijective (rightActMap σ y) :=
  Iff.rfl
theorem isNondegenerate_def :
    IsNondegenerate σ ↔ IsLeftNondegenerate σ ∧ IsRightNondegenerate σ := Iff.rfl
@[simp, grind =] theorem isNondegenerate_iff :
    IsNondegenerate σ ↔ IsLeftNondegenerate σ ∧ IsRightNondegenerate σ := Iff.rfl

section ActEquiv

variable {σ}

/-- Star equivalence `Quiver.Star b ≃ Quiver.Star a` induced by a left-non-degenerate map `σ` and
an arrow `x : a ⟶ b`. -/
@[expose] noncomputable def leftActEquiv (h : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b) :
    Quiver.Star b ≃ Quiver.Star a := Equiv.ofBijective (leftActMap σ x) (h x)
/-- Costar equivalence `Quiver.Costar b ≃ Quiver.Costar c` induced by a right-non-degenerate map
`σ` and an arrow `y : b ⟶ c`. -/
@[expose] noncomputable def rightActEquiv (h : IsRightNondegenerate σ) {b c : V} (y : b ⟶ c) :
    Quiver.Costar b ≃ Quiver.Costar c := Equiv.ofBijective (rightActMap σ y) (h y)

@[simp, grind =] theorem leftActEquiv_apply (h : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b)
    (s : Quiver.Star b) : leftActEquiv h x s = leftActMap σ x s := rfl
@[simp] theorem leftActMap_leftActEquiv_symm (h : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b)
    (s : Quiver.Star a) : leftActMap σ x ((leftActEquiv h x).symm s) = s :=
  (leftActEquiv h x).apply_symm_apply s
@[simp] theorem leftActEquiv_symm_leftActMap (h : IsLeftNondegenerate σ) {a b : V} (x : a ⟶ b)
    (s : Quiver.Star b) : (leftActEquiv h x).symm (leftActMap σ x s) = s :=
  (leftActEquiv h x).symm_apply_apply s
@[simp, grind =] theorem rightActEquiv_apply (h : IsRightNondegenerate σ) {b c : V} (y : b ⟶ c)
    (s : Quiver.Costar b) : rightActEquiv h y s = rightActMap σ y s := rfl
@[simp] theorem rightActMap_rightActEquiv_symm (h : IsRightNondegenerate σ) {b c : V} (y : b ⟶ c)
    (s : Quiver.Costar c) : rightActMap σ y ((rightActEquiv h y).symm s) = s :=
  (rightActEquiv h y).apply_symm_apply s
@[simp] theorem rightActEquiv_symm_rightActMap (h : IsRightNondegenerate σ) {b c : V} (y : b ⟶ c)
    (s : Quiver.Costar b) : (rightActEquiv h y).symm (rightActMap σ y s) = s :=
  (rightActEquiv h y).symm_apply_apply s

end ActEquiv

/-- A fixed-vertex endomorphism `σ` of `Q ⊗ Q` is *involutive* if `σ ∘ σ = id`. -/
@[expose] def IsInvolutive : Prop := σ.comp σ = FixedHom.id (tensor Q Q)

theorem isInvolutive_def : IsInvolutive σ ↔ σ.comp σ = FixedHom.id (tensor Q Q) := Iff.rfl
@[simp, grind =] theorem isInvolutive_iff : IsInvolutive σ ↔ σ.comp σ = FixedHom.id (tensor Q Q) :=
  Iff.rfl
/-- The identity morphism on `Q ⊗ Q` is involutive on any quiver `Q`. -/
theorem isInvolutive_id : IsInvolutive (FixedHom.id (tensor Q Q)) := FixedHom.id_comp _

/-- An involutive endomorphism `σ` of `Q ⊗ Q` yields a self-inverse fixed-vertex equivalence. -/
@[expose] def IsInvolutive.toFixedEquiv {σ : FixedHom (tensor Q Q) (tensor Q Q)}
    (h : IsInvolutive σ) : FixedEquiv (tensor Q Q) (tensor Q Q) where
  toHom := σ; invHom := σ
  left_inv _ _ t := FixedHom.ext_iff'.mp h t
  right_inv _ _ t := FixedHom.ext_iff'.mp h t

@[simp] theorem IsInvolutive.toFixedEquiv_toHom {σ : FixedHom (tensor Q Q) (tensor Q Q)}
    (h : IsInvolutive σ) : h.toFixedEquiv.toHom = σ := rfl
@[simp] theorem IsInvolutive.toFixedEquiv_invHom {σ : FixedHom (tensor Q Q) (tensor Q Q)}
    (h : IsInvolutive σ) : h.toFixedEquiv.invHom = σ := rfl
@[simp] theorem IsInvolutive.toFixedEquiv_symm {σ : FixedHom (tensor Q Q) (tensor Q Q)}
    (h : IsInvolutive σ) : h.toFixedEquiv.symm = h.toFixedEquiv := rfl

private lemma tensorHom_eq_iff {a c m₁ m₂ : V}
    (x₁ : a ⟶ m₁) (y₁ : m₁ ⟶ c) (x₂ : a ⟶ m₂) (y₂ : m₂ ⟶ c) :
    (⟨m₁, x₁, y₁⟩ : TensorHom Q Q a c) = ⟨m₂, x₂, y₂⟩ ↔
      (⟨m₁, x₁⟩ : Quiver.Star a) = ⟨m₂, x₂⟩ ∧ (⟨m₁, y₁⟩ : Quiver.Costar c) = ⟨m₂, y₂⟩ := by
  constructor
  · intro h; injection h with hm hx hy; subst hm
    rw [eq_of_heq hx, eq_of_heq hy]; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; cases h1; cases h2; rfl

/-- Component characterization of involutivity: `σ ∘ σ = id` if and only if for every composable
pair `x : a ⟶ b`, `y : b ⟶ c`, both `(x ⇀ y) ⇀ (x ↼ y) = x` in `Quiver.Star a` and
`(x ⇀ y) ↼ (x ↼ y) = y` in `Quiver.Costar c`. -/
theorem isInvolutive_iff_components :
    IsInvolutive σ ↔
      ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c),
        leftActMap σ (lAct σ x y) ⟨c, rAct σ x y⟩ = ⟨b, x⟩ ∧
        rightActMap σ (rAct σ x y) ⟨a, lAct σ x y⟩ = ⟨b, y⟩ := by
  rw [isInvolutive_iff, FixedHom.ext_iff']
  exact ⟨fun h _ _ _ x y ↦ (tensorHom_eq_iff _ _ _ _).mp (h ⟨_, x, y⟩),
    fun h _ _ ⟨_, x, y⟩ ↦ (tensorHom_eq_iff _ _ _ _).mpr (h x y)⟩

end Basic

/-! ### 4. Structure category and structure groupoid -/

section StructureCategory

variable {V : Type u} [Q : Quiver.{v} V] (σ : FixedHom (tensor Q Q) (tensor Q Q))

private lemma paths_lift_of_map {W : Type u} [Quiver.{v} W] {C : Type u'} [Category.{v'} C]
    (φ : W ⥤q C) {a b : W} (x : a ⟶ b) : (Paths.lift φ).map ((Paths.of W).map x) = φ.map x :=
  Paths.lift_toPath φ x

/-- Generating hom-relation on `Paths V` identifying each composable pair `x | y` with
`(x ⇀ y) | (x ↼ y)`. -/
inductive structRel : HomRel (Paths V)
  | step {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    structRel ((Paths.of V).map x ≫ (Paths.of V).map y)
      ((Paths.of V).map (lAct σ x y) ≫ (Paths.of V).map (rAct σ x y))

/-- Structure category `𝒞(σ)` defined as the quotient of `Paths V` by `structRel σ`. -/
abbrev StructCat : Type u := CategoryTheory.Quotient (structRel σ)

namespace StructCat

/-- Canonical prefunctor `V ⥤q StructCat σ`. -/
@[expose] def of : V ⥤q StructCat σ :=
  Paths.of V ⋙q (CategoryTheory.Quotient.functor (structRel σ)).toPrefunctor

theorem of_def : of σ =
    Paths.of V ⋙q (CategoryTheory.Quotient.functor (structRel σ)).toPrefunctor := rfl

/-- The defining braided relation in `StructCat σ`: `x ≫ y = (x ⇀ y) ≫ (x ↼ y)`. -/
theorem sound_step ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c) :
    (of σ).map x ≫ (of σ).map y = (of σ).map (lAct σ x y) ≫ (of σ).map (rAct σ x y) := by
  let qF := CategoryTheory.Quotient.functor (structRel σ)
  change qF.map ((Paths.of V).map x) ≫ qF.map ((Paths.of V).map y) =
    qF.map ((Paths.of V).map (lAct σ x y)) ≫ qF.map ((Paths.of V).map (rAct σ x y))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact CategoryTheory.Quotient.sound (structRel σ) (structRel.step (σ := σ) x y)

section Universal

variable {C : Type u'} [Category.{v'} C] (φ : V ⥤q C)
  (hφ : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c),
    φ.map x ≫ φ.map y = φ.map (lAct σ x y) ≫ φ.map (rAct σ x y))

/-- Universal property of `StructCat σ`: a prefunctor `φ : V ⥤q C` respecting the braided
relations lifts uniquely to a functor `StructCat σ ⥤ C`. -/
@[expose] def lift : StructCat σ ⥤ C :=
  CategoryTheory.Quotient.lift (structRel σ) (Paths.lift φ) <| by
    rintro _ _ _ _ ⟨x, y⟩
    rw [Functor.map_comp, Functor.map_comp, paths_lift_of_map, paths_lift_of_map,
      paths_lift_of_map, paths_lift_of_map]; exact hφ x y

@[simp] theorem lift_obj (a : V) : (lift σ φ hφ).obj ((of σ).obj a) = φ.obj a := rfl
@[simp] theorem lift_map_of {a b : V} (x : a ⟶ b) : (lift σ φ hφ).map ((of σ).map x) = φ.map x :=
  Paths.lift_toPath φ x

/-- `StructCat.lift` extends `φ` along `StructCat.of`. -/
theorem lift_spec : of σ ⋙q (lift σ φ hφ).toPrefunctor = φ := by
  rw [of_def, Prefunctor.comp_assoc, Functor.toPrefunctor_comp, lift,
    CategoryTheory.Quotient.lift_spec, Paths.lift_spec]

/-- Uniqueness of the lifted functor out of `StructCat σ`. -/
theorem lift_unique (Φ : StructCat σ ⥤ C) (hΦ : of σ ⋙q Φ.toPrefunctor = φ) :
    Φ = lift σ φ hφ := by
  dsimp only [lift]
  exact CategoryTheory.Quotient.lift_unique _ _ _ Φ (Paths.lift_unique φ _ hΦ)

end Universal

end StructCat

/-- Generating hom-relation on `Paths (Quiver.Symmetrify V)` imposing the positive braided
relations together with formal right and left inverse cancellations for every arrow of `Q`. -/
inductive structGroupoidRel : HomRel (Paths (Symmetrify V))
  | pos {a b c : V} (x : a ⟶ b) (y : b ⟶ c) :
    structGroupoidRel
      ((Paths.of (Symmetrify V)).map (Symmetrify.of.map x) ≫
        (Paths.of (Symmetrify V)).map (Symmetrify.of.map y))
      ((Paths.of (Symmetrify V)).map (Symmetrify.of.map (lAct σ x y)) ≫
        (Paths.of (Symmetrify V)).map (Symmetrify.of.map (rAct σ x y)))
  | comp_inv {a b : V} (e : a ⟶ b) :
    structGroupoidRel
      ((Paths.of (Symmetrify V)).map (Symmetrify.of.map e) ≫
        (Paths.of (Symmetrify V)).map (Quiver.reverse (Symmetrify.of.map e)))
      (𝟙 ((Paths.of (Symmetrify V)).obj (Symmetrify.of.obj a)))
  | inv_comp {a b : V} (e : a ⟶ b) :
    structGroupoidRel
      ((Paths.of (Symmetrify V)).map (Quiver.reverse (Symmetrify.of.map e)) ≫
        (Paths.of (Symmetrify V)).map (Symmetrify.of.map e))
      (𝟙 ((Paths.of (Symmetrify V)).obj (Symmetrify.of.obj b)))

/-- Structure groupoid `𝒢(σ)` defined as the quotient of `Paths (Symmetrify V)` by
`structGroupoidRel σ`. -/
abbrev StructGroupoid : Type u := CategoryTheory.Quotient (structGroupoidRel σ)

namespace StructGroupoid

/-- Formal inverse of a path in `Paths (Symmetrify V)`, valued in `StructGroupoid σ`. -/
@[expose] def revHom {X Y : Paths (Symmetrify V)} (p : X ⟶ Y) :
    (CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj Y ⟶
      (CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj X :=
  ((Paths.lift ({
    obj := fun a ↦ Opposite.op ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj
      ((Paths.of (Symmetrify V)).obj a))
    map := fun e ↦ Opposite.op ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).map
      ((Paths.of (Symmetrify V)).map (Quiver.reverse e)))
  } : Symmetrify V ⥤q (StructGroupoid σ)ᵒᵖ)).map p).unop

private lemma revHom_comp {X Y Z : Paths (Symmetrify V)} (p : X ⟶ Y) (q : Y ⟶ Z) :
    revHom σ (p ≫ q) = revHom σ q ≫ revHom σ p := by
  dsimp only [revHom]; rw [Functor.map_comp]; rfl

private lemma revHom_of_map {a b : Symmetrify V} (e : a ⟶ b) :
    revHom σ ((Paths.of (Symmetrify V)).map e) =
      (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map
        ((Paths.of (Symmetrify V)).map (Quiver.reverse e)) :=
  congrArg Quiver.Hom.unop (paths_lift_of_map _ e)

private lemma qmap_comp_rev_step {a b : Symmetrify V} (e : a ⟶ b) :
    (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map ((Paths.of (Symmetrify V)).map e) ≫
      (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map
        ((Paths.of (Symmetrify V)).map (Quiver.reverse e)) =
      𝟙 ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj
        ((Paths.of (Symmetrify V)).obj a)) := by
  rw [← Functor.map_comp, ← (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map_id]
  cases e with
  | inl f =>
    exact CategoryTheory.Quotient.sound (structGroupoidRel σ)
      (structGroupoidRel.comp_inv (σ := σ) f)
  | inr f =>
    exact CategoryTheory.Quotient.sound (structGroupoidRel σ)
      (structGroupoidRel.inv_comp (σ := σ) f)

/-- Right inverse law for `revHom` on paths in `Symmetrify V`. -/
theorem qmap_comp_revHom :
    ∀ {X Y : Paths (Symmetrify V)} (p : X ⟶ Y),
      (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map p ≫ revHom σ p =
        𝟙 ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj X) := by
  refine Paths.induction
    (fun {X _} p ↦ (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map p ≫ revHom σ p =
      𝟙 ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj X)) ?_ ?_
  · intro _
    rw [(CategoryTheory.Quotient.functor (structGroupoidRel σ)).map_id]; exact Category.id_comp _
  · intro _ _ _ p e ih
    rw [Functor.map_comp, revHom_comp, revHom_of_map, Category.assoc,
      ← Category.assoc ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).map
        ((Paths.of (Symmetrify V)).map e)), qmap_comp_rev_step, Category.id_comp]; exact ih

/-- Left inverse law for `revHom` on paths in `Symmetrify V`. -/
theorem revHom_comp_qmap :
    ∀ {X Y : Paths (Symmetrify V)} (p : X ⟶ Y),
      revHom σ p ≫ (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map p =
        𝟙 ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj Y) := by
  refine Paths.induction
    (fun {_ Y} p ↦ revHom σ p ≫ (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map p =
      𝟙 ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj Y)) ?_ ?_
  · intro _
    rw [(CategoryTheory.Quotient.functor (structGroupoidRel σ)).map_id]; exact Category.id_comp _
  · intro _ _ _ p e ih
    rw [Functor.map_comp, revHom_comp, revHom_of_map, Category.assoc,
      ← Category.assoc (revHom σ p), ih, Category.id_comp]
    simpa only [Quiver.reverse_reverse] using qmap_comp_rev_step σ (Quiver.reverse e)

/-- Contravariant inversion functor `StructGroupoid σ ⥤ (StructGroupoid σ)ᵒᵖ`. -/
@[expose] def invFunctor : StructGroupoid σ ⥤ (StructGroupoid σ)ᵒᵖ :=
  CategoryTheory.Quotient.lift (structGroupoidRel σ) {
    obj := fun X ↦ Opposite.op ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).obj X)
    map := fun p ↦ Opposite.op (revHom σ p)
    map_id := fun _ ↦ rfl
    map_comp := fun p q ↦
      congrArg Quiver.Hom.op (by dsimp only [revHom]; rw [Functor.map_comp]; rfl)
  } <| by
    intro _ _ p₁ p₂ hr
    have hq := CategoryTheory.Quotient.sound (structGroupoidRel σ) hr
    have hunop : revHom σ p₁ = revHom σ p₂ := by
      calc revHom σ p₁ = revHom σ p₁ ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = revHom σ p₁ ≫ ((CategoryTheory.Quotient.functor (structGroupoidRel σ)).map p₂ ≫
              revHom σ p₂) := by rw [qmap_comp_revHom]
        _ = (revHom σ p₁ ≫ (CategoryTheory.Quotient.functor (structGroupoidRel σ)).map p₁) ≫
              revHom σ p₂ := by rw [← hq, Category.assoc]
        _ = 𝟙 _ ≫ revHom σ p₂ := by rw [revHom_comp_qmap]
        _ = revHom σ p₂ := Category.id_comp _
    exact congrArg Quiver.Hom.op hunop

/-- Canonical groupoid instance on `StructGroupoid σ`. -/
@[expose, instance_reducible] def instGroupoid : Groupoid.{max u v} (StructGroupoid σ) where
  inv f := ((invFunctor σ).map f).unop
  inv_comp f := CategoryTheory.Quotient.induction (r := structGroupoidRel σ)
    (P := fun {_ b} g ↦ ((invFunctor σ).map g).unop ≫ g = 𝟙 b) (fun p ↦ revHom_comp_qmap σ p) f
  comp_inv f := CategoryTheory.Quotient.induction (r := structGroupoidRel σ)
    (P := fun {a _} g ↦ g ≫ ((invFunctor σ).map g).unop = 𝟙 a) (fun p ↦ qmap_comp_revHom σ p) f

scoped[Papers.arxiv_2503_10327] attribute [instance] StructGroupoid.instGroupoid

/-- Canonical prefunctor `V ⥤q StructGroupoid σ`. -/
@[expose] def of : V ⥤q StructGroupoid σ :=
  (Symmetrify.of ⋙q Paths.of (Symmetrify V)) ⋙q
    (CategoryTheory.Quotient.functor (structGroupoidRel σ)).toPrefunctor

theorem of_def : of σ = (Symmetrify.of ⋙q Paths.of (Symmetrify V)) ⋙q
    (CategoryTheory.Quotient.functor (structGroupoidRel σ)).toPrefunctor := rfl

/-- The defining braided relation in `StructGroupoid σ`: `x ≫ y = (x ⇀ y) ≫ (x ↼ y)`. -/
theorem sound_step ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c) :
    (of σ).map x ≫ (of σ).map y = (of σ).map (lAct σ x y) ≫ (of σ).map (rAct σ x y) := by
  let qF := CategoryTheory.Quotient.functor (structGroupoidRel σ)
  change qF.map ((Paths.of (Symmetrify V)).map (Symmetrify.of.map x)) ≫
      qF.map ((Paths.of (Symmetrify V)).map (Symmetrify.of.map y)) =
    qF.map ((Paths.of (Symmetrify V)).map (Symmetrify.of.map (lAct σ x y))) ≫
      qF.map ((Paths.of (Symmetrify V)).map (Symmetrify.of.map (rAct σ x y)))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact CategoryTheory.Quotient.sound (structGroupoidRel σ) (structGroupoidRel.pos (σ := σ) x y)

section Universal

variable {G : Type u'} [Groupoid.{v'} G] (φ : V ⥤q G)
  (hφ : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : b ⟶ c),
    φ.map x ≫ φ.map y = φ.map (lAct σ x y) ≫ φ.map (rAct σ x y))

/-- Universal property of `StructGroupoid σ`: a prefunctor `φ : V ⥤q G` into a groupoid `G`
respecting the braided relations lifts uniquely to a functor `StructGroupoid σ ⥤ G`. -/
@[expose] def lift : StructGroupoid σ ⥤ G :=
  CategoryTheory.Quotient.lift (structGroupoidRel σ) (Paths.lift (Symmetrify.lift φ)) <| by
    rintro _ _ _ _ hr; cases hr with
    | pos x y =>
      rw [Functor.map_comp, Functor.map_comp, paths_lift_of_map, paths_lift_of_map,
        paths_lift_of_map, paths_lift_of_map]; exact hφ x y
    | comp_inv e =>
      rw [Functor.map_comp, (Paths.lift (Symmetrify.lift φ)).map_id,
        paths_lift_of_map, paths_lift_of_map]; exact Groupoid.comp_inv (φ.map e)
    | inv_comp e =>
      rw [Functor.map_comp, (Paths.lift (Symmetrify.lift φ)).map_id,
        paths_lift_of_map, paths_lift_of_map]; exact Groupoid.inv_comp (φ.map e)

@[simp] theorem lift_obj (a : V) : (lift σ φ hφ).obj ((of σ).obj a) = φ.obj a := rfl
@[simp] theorem lift_map_of {a b : V} (x : a ⟶ b) : (lift σ φ hφ).map ((of σ).map x) = φ.map x :=
  paths_lift_of_map (Symmetrify.lift φ) (Symmetrify.of.map x)

/-- `StructGroupoid.lift` extends `φ` along `StructGroupoid.of`. -/
theorem lift_spec : of σ ⋙q (lift σ φ hφ).toPrefunctor = φ := by
  rw [of_def, Prefunctor.comp_assoc, Prefunctor.comp_assoc, Functor.toPrefunctor_comp, lift,
    CategoryTheory.Quotient.lift_spec, Paths.lift_spec, Symmetrify.lift_spec]

/-- Uniqueness of the lifted functor out of `StructGroupoid σ`. -/
theorem lift_unique (Φ : StructGroupoid σ ⥤ G) (hΦ : of σ ⋙q Φ.toPrefunctor = φ) :
    Φ = lift σ φ hφ := by
  dsimp only [lift]
  refine CategoryTheory.Quotient.lift_unique _ _ _ Φ
    (Paths.lift_unique _ _ (Symmetrify.lift_unique φ _ hΦ ?_))
  intro X Y e
  let qF := CategoryTheory.Quotient.functor (structGroupoidRel σ)
  let f : qF.obj ((Paths.of (Symmetrify V)).obj X) ⟶ qF.obj ((Paths.of (Symmetrify V)).obj Y) :=
    qF.map ((Paths.of (Symmetrify V)).map e)
  have hrev : qF.map ((Paths.of (Symmetrify V)).map (Quiver.reverse e)) = Groupoid.inv f :=
    (revHom_of_map σ e).symm
  change Φ.map (qF.map ((Paths.of (Symmetrify V)).map (Quiver.reverse e))) = Groupoid.inv (Φ.map f)
  rw [hrev]; simpa only [Groupoid.inv_eq_inv] using Functor.map_inv Φ f

end Universal

end StructGroupoid

/-- Canonical functor `StructCat σ ⥤ StructGroupoid σ` induced by `StructGroupoid.of σ`. -/
@[expose] def StructCat.toStructGroupoid : StructCat σ ⥤ StructGroupoid σ :=
  StructCat.lift σ (StructGroupoid.of σ) (StructGroupoid.sound_step σ)

@[simp] theorem StructCat.toStructGroupoid_spec :
    StructCat.of σ ⋙q (StructCat.toStructGroupoid σ).toPrefunctor = StructGroupoid.of σ :=
  StructCat.lift_spec σ (StructGroupoid.of σ) (StructGroupoid.sound_step σ)

end StructureCategory

/-! ### 5. Intertwining morphisms, functoriality, and equivalence invariance -/

section Intertwining

variable {V : Type u} {Q₁ : Quiver.{v₁} V} {Q₂ : Quiver.{v₂} V} {Q₃ : Quiver.{v₃} V}

/-- A fixed-vertex morphism `f : FixedHom Q₁ Q₂` *intertwines* `σ₁` and `σ₂` if
`(f ⊗ f) ∘ σ₁ = σ₂ ∘ (f ⊗ f)`. -/
@[expose] def IsIntertwining (σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁))
    (σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)) (f : FixedHom Q₁ Q₂) : Prop :=
  (f.tensorMap f).comp σ₁ = σ₂.comp (f.tensorMap f)

theorem isIntertwining_def (σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁))
    (σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)) (f : FixedHom Q₁ Q₂) :
    IsIntertwining σ₁ σ₂ f ↔ (f.tensorMap f).comp σ₁ = σ₂.comp (f.tensorMap f) := Iff.rfl
@[simp, grind =] theorem isIntertwining_iff (σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁))
    (σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)) (f : FixedHom Q₁ Q₂) :
    IsIntertwining σ₁ σ₂ f ↔ (f.tensorMap f).comp σ₁ = σ₂.comp (f.tensorMap f) := Iff.rfl

/-- The identity morphism intertwines every endomorphism `σ` with itself. -/
theorem IsIntertwining.id (σ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)) :
    IsIntertwining σ σ (FixedHom.id Q₁) := by
  simp only [isIntertwining_iff, FixedHom.tensorMap_id, FixedHom.id_comp, FixedHom.comp_id]

/-- Composition of intertwining fixed-vertex quiver morphisms is intertwining. -/
theorem IsIntertwining.comp {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {σ₃ : FixedHom (tensor Q₃ Q₃) (tensor Q₃ Q₃)}
    {g : FixedHom Q₂ Q₃} {f : FixedHom Q₁ Q₂}
    (hg : IsIntertwining σ₂ σ₃ g) (hf : IsIntertwining σ₁ σ₂ f) :
    IsIntertwining σ₁ σ₃ (g.comp f) := by
  rw [isIntertwining_iff, FixedHom.tensorMap_comp, FixedHom.comp_assoc, hf,
    ← FixedHom.comp_assoc, hg, FixedHom.comp_assoc]

/-- The inverse of an intertwining fixed-vertex equivalence is intertwining. -/
theorem IsIntertwining.symm {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {e : FixedEquiv Q₁ Q₂}
    (he : IsIntertwining σ₁ σ₂ e.toHom) : IsIntertwining σ₂ σ₁ e.invHom := by
  rw [isIntertwining_iff, FixedHom.ext_iff']; intro _ _ t
  have h := FixedHom.ext_iff'.mp he ((e.invHom.tensorMap e.invHom) t)
  have h2 : (e.toHom.tensorMap e.toHom) ((e.invHom.tensorMap e.invHom) t) = t :=
    (e.tensorCongr e).right_inv t
  have h4 : (e.invHom.tensorMap e.invHom)
      ((e.toHom.tensorMap e.toHom) (σ₁ ((e.invHom.tensorMap e.invHom) t))) =
      σ₁ ((e.invHom.tensorMap e.invHom) t) := (e.tensorCongr e).left_inv _
  simpa only [FixedHom.comp_apply, h2, h4] using
    (congrArg (fun x ↦ (e.invHom.tensorMap e.invHom) x) h).symm

private lemma comp_of_tensorHom_eq {C : Type u'} [Category.{v'} C]
    (φ : @Prefunctor V Q₂ C _) {a c : V} {t₁ t₂ : TensorHom Q₂ Q₂ a c} (ht : t₁ = t₂) :
    @Prefunctor.map V Q₂ C _ φ a t₁.mid t₁.fst ≫ @Prefunctor.map V Q₂ C _ φ t₁.mid c t₁.snd =
      @Prefunctor.map V Q₂ C _ φ a t₂.mid t₂.fst ≫ @Prefunctor.map V Q₂ C _ φ t₂.mid c t₂.snd := by
  subst ht; rfl

/-- Functor `StructCat σ₁ ⥤ StructCat σ₂` induced by an intertwining fixed-vertex morphism. -/
def StructCat.map {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {f : FixedHom Q₁ Q₂}
    (hf : IsIntertwining σ₁ σ₂ f) : @StructCat V Q₁ σ₁ ⥤ @StructCat V Q₂ σ₂ :=
  @StructCat.lift V Q₁ σ₁ (@StructCat V Q₂ σ₂) _
    (@Prefunctor.comp V Q₁ V Q₂ (@StructCat V Q₂ σ₂) _ f.toPrefunctor (@StructCat.of V Q₂ σ₂)) <|
    fun _ _ _ x y ↦ (@StructCat.sound_step V Q₂ σ₂ _ _ _ (f x) (f y)).trans
      (comp_of_tensorHom_eq (@StructCat.of V Q₂ σ₂) (FixedHom.ext_iff'.mp hf ⟨_, x, y⟩)).symm

/-- `StructCat.map` intertwines the canonical inclusions `StructCat.of`. -/
theorem StructCat.map_spec {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {f : FixedHom Q₁ Q₂}
    (hf : IsIntertwining σ₁ σ₂ f) :
    @Prefunctor.comp V Q₁ (@StructCat V Q₁ σ₁) _ (@StructCat V Q₂ σ₂) _
      (@StructCat.of V Q₁ σ₁) (StructCat.map hf).toPrefunctor =
      @Prefunctor.comp V Q₁ V Q₂ (@StructCat V Q₂ σ₂) _ f.toPrefunctor (@StructCat.of V Q₂ σ₂) :=
  @StructCat.lift_spec V Q₁ σ₁ (@StructCat V Q₂ σ₂) _ _ _

@[simp] theorem StructCat.map_id (σ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)) :
    StructCat.map (IsIntertwining.id σ) = 𝟭 (@StructCat V Q₁ σ) :=
  (@StructCat.lift_unique V Q₁ σ (@StructCat V Q₁ σ) _ _ _ (𝟭 (@StructCat V Q₁ σ)) rfl).symm

theorem StructCat.map_comp {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {σ₃ : FixedHom (tensor Q₃ Q₃) (tensor Q₃ Q₃)}
    {g : FixedHom Q₂ Q₃} {f : FixedHom Q₁ Q₂}
    (hg : IsIntertwining σ₂ σ₃ g) (hf : IsIntertwining σ₁ σ₂ f) :
    StructCat.map (hg.comp hf) = StructCat.map hf ⋙ StructCat.map hg := by
  symm
  refine @StructCat.lift_unique V Q₁ σ₁ (@StructCat V Q₃ σ₃) _ _ _
    (StructCat.map hf ⋙ StructCat.map hg) ?_
  exact (congrArg (fun p ↦ @Prefunctor.comp V Q₁ (@StructCat V Q₂ σ₂) _ (@StructCat V Q₃ σ₃) _
      p (StructCat.map hg).toPrefunctor) (StructCat.map_spec hf)).trans
    (congrArg (fun p ↦ @Prefunctor.comp V Q₁ V Q₂ (@StructCat V Q₃ σ₃) _
      f.toPrefunctor p) (StructCat.map_spec hg))

/-- Functor `StructGroupoid σ₁ ⥤ StructGroupoid σ₂` induced by an intertwining morphism. -/
def StructGroupoid.map {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {f : FixedHom Q₁ Q₂}
    (hf : IsIntertwining σ₁ σ₂ f) : @StructGroupoid V Q₁ σ₁ ⥤ @StructGroupoid V Q₂ σ₂ :=
  @StructGroupoid.lift V Q₁ σ₁ (@StructGroupoid V Q₂ σ₂) (@StructGroupoid.instGroupoid V Q₂ σ₂)
    (@Prefunctor.comp V Q₁ V Q₂ (@StructGroupoid V Q₂ σ₂) _
      f.toPrefunctor (@StructGroupoid.of V Q₂ σ₂)) <|
    fun _ _ _ x y ↦ (@StructGroupoid.sound_step V Q₂ σ₂ _ _ _ (f x) (f y)).trans
      (comp_of_tensorHom_eq (@StructGroupoid.of V Q₂ σ₂) (FixedHom.ext_iff'.mp hf ⟨_, x, y⟩)).symm

/-- `StructGroupoid.map` intertwines the canonical inclusions `StructGroupoid.of`. -/
theorem StructGroupoid.map_spec {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {f : FixedHom Q₁ Q₂}
    (hf : IsIntertwining σ₁ σ₂ f) :
    @Prefunctor.comp V Q₁ (@StructGroupoid V Q₁ σ₁) _ (@StructGroupoid V Q₂ σ₂) _
      (@StructGroupoid.of V Q₁ σ₁) (StructGroupoid.map hf).toPrefunctor =
      @Prefunctor.comp V Q₁ V Q₂ (@StructGroupoid V Q₂ σ₂) _
        f.toPrefunctor (@StructGroupoid.of V Q₂ σ₂) :=
  @StructGroupoid.lift_spec V Q₁ σ₁ (@StructGroupoid V Q₂ σ₂)
    (@StructGroupoid.instGroupoid V Q₂ σ₂) _ _

@[simp] theorem StructGroupoid.map_id (σ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)) :
    StructGroupoid.map (IsIntertwining.id σ) = 𝟭 (@StructGroupoid V Q₁ σ) :=
  (@StructGroupoid.lift_unique V Q₁ σ (@StructGroupoid V Q₁ σ)
    (@StructGroupoid.instGroupoid V Q₁ σ) _ _ (𝟭 (@StructGroupoid V Q₁ σ)) rfl).symm

theorem StructGroupoid.map_comp {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {σ₃ : FixedHom (tensor Q₃ Q₃) (tensor Q₃ Q₃)}
    {g : FixedHom Q₂ Q₃} {f : FixedHom Q₁ Q₂}
    (hg : IsIntertwining σ₂ σ₃ g) (hf : IsIntertwining σ₁ σ₂ f) :
    StructGroupoid.map (hg.comp hf) = StructGroupoid.map hf ⋙ StructGroupoid.map hg := by
  symm
  refine @StructGroupoid.lift_unique V Q₁ σ₁ (@StructGroupoid V Q₃ σ₃)
    (@StructGroupoid.instGroupoid V Q₃ σ₃) _ _ (StructGroupoid.map hf ⋙ StructGroupoid.map hg) ?_
  exact (congrArg (fun p ↦ @Prefunctor.comp V Q₁ (@StructGroupoid V Q₂ σ₂) _
      (@StructGroupoid V Q₃ σ₃) _ p (StructGroupoid.map hg).toPrefunctor)
      (StructGroupoid.map_spec hf)).trans
    (congrArg (fun p ↦ @Prefunctor.comp V Q₁ V Q₂ (@StructGroupoid V Q₃ σ₃) _
      f.toPrefunctor p) (StructGroupoid.map_spec hg))

private lemma intertwine_triple {R₁ : Quiver.{v₁} V} {R₂ : Quiver.{v₂} V}
    {a₁ b₁ c₁ : FixedHom R₁ R₁} {a₂ b₂ c₂ : FixedHom R₂ R₂} {k : FixedHom R₁ R₂}
    (ha : k.comp a₁ = a₂.comp k) (hb : k.comp b₁ = b₂.comp k) (hc : k.comp c₁ = c₂.comp k) :
    k.comp (a₁.comp (b₁.comp c₁)) = (a₂.comp (b₂.comp c₂)).comp k := by
  rw [FixedHom.ext_iff']; intro _ _ t
  have hc' := FixedHom.ext_iff'.mp hc t; have hb' := FixedHom.ext_iff'.mp hb (c₁ t)
  have ha' := FixedHom.ext_iff'.mp ha (b₁ (c₁ t))
  simp only [FixedHom.comp_apply] at hc' hb' ha' ⊢; rw [ha', hb', hc']

private lemma isYangBaxterMap_of_intertwining {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} (e : FixedEquiv Q₁ Q₂)
    (he : IsIntertwining σ₁ σ₂ e.toHom) (hσ₁ : @IsYangBaxterMap V Q₁ σ₁) :
    @IsYangBaxterMap V Q₂ σ₂ := by
  let E := (e.tensorCongr e).tensorCongr e
  have h12 : E.toHom.comp (@sigma12 V Q₁ σ₁) = (@sigma12 V Q₂ σ₂).comp E.toHom := by
    rw [@sigma12_def V Q₁, @sigma12_def V Q₂, FixedEquiv.tensorCongr_toHom,
      FixedEquiv.tensorCongr_toHom, ← FixedHom.tensorMap_comp, ← FixedHom.tensorMap_comp,
      FixedHom.id_comp, FixedHom.comp_id, he]
  have h23 : E.toHom.comp (@sigma23 V Q₁ σ₁) = (@sigma23 V Q₂ σ₂).comp E.toHom := by
    calc E.toHom.comp (@sigma23 V Q₁ σ₁)
        = (tensorAssoc Q₂ Q₂ Q₂).invHom.comp (((e.toHom.tensorMap (e.toHom.tensorMap e.toHom)).comp
            ((FixedHom.id Q₁).tensorMap σ₁)).comp (tensorAssoc Q₁ Q₁ Q₁).toHom) := rfl
      _ = (tensorAssoc Q₂ Q₂ Q₂).invHom.comp ((((FixedHom.id Q₂).tensorMap σ₂).comp
            (e.toHom.tensorMap (e.toHom.tensorMap e.toHom))).comp (tensorAssoc Q₁ Q₁ Q₁).toHom) :=
          by rw [← FixedHom.tensorMap_comp, ← FixedHom.tensorMap_comp, FixedHom.comp_id,
            FixedHom.id_comp, he]
      _ = (@sigma23 V Q₂ σ₂).comp E.toHom := rfl
  rw [@isYangBaxterMap_iff V Q₁] at hσ₁; rw [@isYangBaxterMap_iff V Q₂]
  have hL := intertwine_triple h12 h23 h12; have hR := intertwine_triple h23 h12 h23
  calc (@sigma12 V Q₂ σ₂).comp ((@sigma23 V Q₂ σ₂).comp (@sigma12 V Q₂ σ₂))
      = (((@sigma12 V Q₂ σ₂).comp ((@sigma23 V Q₂ σ₂).comp (@sigma12 V Q₂ σ₂))).comp E.toHom).comp
          E.invHom := by rw [FixedHom.comp_assoc, E.toHom_comp_invHom, FixedHom.comp_id]
    _ = (((@sigma23 V Q₂ σ₂).comp ((@sigma12 V Q₂ σ₂).comp (@sigma23 V Q₂ σ₂))).comp E.toHom).comp
          E.invHom := by rw [← hL, hσ₁, hR]
    _ = (@sigma23 V Q₂ σ₂).comp ((@sigma12 V Q₂ σ₂).comp (@sigma23 V Q₂ σ₂)) := by
        rw [FixedHom.comp_assoc, E.toHom_comp_invHom, FixedHom.comp_id]

/-- An intertwining fixed-vertex equivalence preserves and reflects the Yang--Baxter equation. -/
theorem isYangBaxterMap_congr {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {e : FixedEquiv Q₁ Q₂}
    (he : IsIntertwining σ₁ σ₂ e.toHom) :
    @IsYangBaxterMap V Q₁ σ₁ ↔ @IsYangBaxterMap V Q₂ σ₂ :=
  ⟨isYangBaxterMap_of_intertwining e he, isYangBaxterMap_of_intertwining e.symm he.symm⟩

private lemma isInvolutive_of_intertwining {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} (e : FixedEquiv Q₁ Q₂)
    (he : IsIntertwining σ₁ σ₂ e.toHom) (hσ₁ : @IsInvolutive V Q₁ σ₁) :
    @IsInvolutive V Q₂ σ₂ := by
  let E := e.tensorCongr e; have he' : E.toHom.comp σ₁ = σ₂.comp E.toHom := he
  rw [@isInvolutive_iff V Q₁] at hσ₁; rw [@isInvolutive_iff V Q₂, FixedHom.ext_iff']; intro _ _ t
  have h1 := FixedHom.ext_iff'.mp he' (E.invHom t)
  have h2 := FixedHom.ext_iff'.mp he' (σ₁ (E.invHom t))
  have h3 := FixedHom.ext_iff'.mp hσ₁ (E.invHom t)
  simp only [FixedHom.comp_apply, FixedEquiv.toHom_invHom, FixedHom.id_apply] at h1 h2 h3 ⊢
  rw [← h1, ← h2, h3, FixedEquiv.toHom_invHom]

/-- An intertwining fixed-vertex equivalence preserves and reflects involutivity. -/
theorem isInvolutive_congr {σ₁ : FixedHom (tensor Q₁ Q₁) (tensor Q₁ Q₁)}
    {σ₂ : FixedHom (tensor Q₂ Q₂) (tensor Q₂ Q₂)} {e : FixedEquiv Q₁ Q₂}
    (he : IsIntertwining σ₁ σ₂ e.toHom) :
    @IsInvolutive V Q₁ σ₁ ↔ @IsInvolutive V Q₂ σ₂ :=
  ⟨isInvolutive_of_intertwining e he, isInvolutive_of_intertwining e.symm he.symm⟩

end Intertwining

/-! ### 6. Nontrivial separating witnesses -/

section Witnesses

/-- Positive involutive non-degenerate YBM on `CategoryTheory.Codiscrete Bool` sending
`(a, b, c)` to `(a, xor a (xor b c), c)`. -/
@[expose] def codiscreteBoolXorYBM :
    FixedHom (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance)
      (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance) where
  toFun {a c} t := ⟨⟨xor a.as (xor t.mid.as c.as)⟩, (), ()⟩

/-- `codiscreteBoolXorYBM` satisfies the quiver-theoretic Yang--Baxter equation. -/
theorem isYangBaxterMap_codiscreteBoolXorYBM : IsYangBaxterMap codiscreteBoolXorYBM := by
  rw [isYangBaxterMap_iff, FixedHom.ext_iff']
  rintro ⟨a⟩ ⟨d⟩ ⟨⟨c⟩, ⟨⟨b⟩, ⟨⟩, ⟨⟩⟩, ⟨⟩⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `codiscreteBoolXorYBM` is involutive. -/
theorem isInvolutive_codiscreteBoolXorYBM : IsInvolutive codiscreteBoolXorYBM := by
  rw [isInvolutive_iff, FixedHom.ext_iff']
  rintro ⟨a⟩ ⟨c⟩ ⟨⟨b⟩, ⟨⟩, ⟨⟩⟩; cases a <;> cases b <;> cases c <;> rfl

/-- `codiscreteBoolXorYBM` is left-non-degenerate. -/
theorem isLeftNondegenerate_codiscreteBoolXorYBM : IsLeftNondegenerate codiscreteBoolXorYBM := by
  rintro ⟨a⟩ ⟨b⟩ ⟨⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun s ↦ ⟨⟨xor a (xor b s.1.as)⟩, ()⟩, ?_, ?_⟩ <;>
    · rintro ⟨⟨c⟩, ⟨⟩⟩; cases a <;> cases b <;> cases c <;> rfl

/-- `codiscreteBoolXorYBM` is right-non-degenerate. -/
theorem isRightNondegenerate_codiscreteBoolXorYBM : IsRightNondegenerate codiscreteBoolXorYBM := by
  rintro ⟨b⟩ ⟨c⟩ ⟨⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun s ↦ ⟨⟨xor s.1.as (xor b c)⟩, ()⟩, ?_, ?_⟩ <;>
    · rintro ⟨⟨a⟩, ⟨⟩⟩; cases a <;> cases b <;> cases c <;> rfl

/-- `codiscreteBoolXorYBM` is non-degenerate. -/
theorem isNondegenerate_codiscreteBoolXorYBM : IsNondegenerate codiscreteBoolXorYBM :=
  ⟨isLeftNondegenerate_codiscreteBoolXorYBM, isRightNondegenerate_codiscreteBoolXorYBM⟩

/-- Involutive map on `CategoryTheory.Codiscrete Bool` sending `(a, b, c)` to `(a, !b, c)`, which
fails the Yang--Baxter equation. -/
@[expose] def codiscreteBoolNotYBM :
    FixedHom (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance)
      (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance) where
  toFun {_ _} t := ⟨⟨!t.mid.as⟩, (), ()⟩

/-- `codiscreteBoolNotYBM` is involutive. -/
theorem isInvolutive_codiscreteBoolNotYBM : IsInvolutive codiscreteBoolNotYBM := by
  rw [isInvolutive_iff, FixedHom.ext_iff']; rintro ⟨a⟩ ⟨c⟩ ⟨⟨b⟩, ⟨⟩, ⟨⟩⟩; cases b <;> rfl

/-- Negative `[Nontrivial]` YBM witness: `codiscreteBoolNotYBM` does not satisfy the YBE. -/
theorem not_isYangBaxterMap_codiscreteBoolNotYBM : ¬ IsYangBaxterMap codiscreteBoolNotYBM := by
  intro h
  have heq := FixedHom.ext_iff'.mp h (⟨⟨false⟩, ⟨⟨false⟩, (), ()⟩, ()⟩ :
    TensorHom (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance)
      inferInstance ⟨false⟩ ⟨false⟩)
  exact Bool.false_ne_true (congrArg (fun t ↦ t.fst.mid.as) heq)

/-- Degenerate involutive YBM witness: `FixedHom.id` on `CategoryTheory.Codiscrete Bool` is not
left-non-degenerate. -/
theorem not_isLeftNondegenerate_id_codiscreteBool :
    ¬ IsLeftNondegenerate
      (FixedHom.id (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance)) := by
  intro h
  have heq : (⟨⟨false⟩, ()⟩ : Quiver.Star (⟨false⟩ : Codiscrete Bool)) = ⟨⟨true⟩, ()⟩ :=
    (@h ⟨false⟩ ⟨false⟩ ()).1 rfl
  exact Bool.false_ne_true (congrArg (fun s ↦ s.1.as) heq)

/-- Degenerate involutive YBM witness: `FixedHom.id` on `CategoryTheory.Codiscrete Bool` is not
right-non-degenerate. -/
theorem not_isRightNondegenerate_id_codiscreteBool :
    ¬ IsRightNondegenerate
      (FixedHom.id (tensor (inferInstance : Quiver (Codiscrete Bool)) inferInstance)) := by
  intro h
  have heq : (⟨⟨false⟩, ()⟩ : Quiver.Costar (⟨false⟩ : Codiscrete Bool)) = ⟨⟨true⟩, ()⟩ :=
    (@h ⟨false⟩ ⟨false⟩ ()).1 rfl
  exact Bool.false_ne_true (congrArg (fun s ↦ s.1.as) heq)

/-- Non-involutive, non-degenerate YBM on `CategoryTheory.Codiscrete (Fin 3)` sending
`(a, b, c)` to `(a, a + b + 2 * c, c)`. -/
@[expose] def codiscreteFinThreeYBM :
    FixedHom (tensor (inferInstance : Quiver (Codiscrete (Fin 3))) inferInstance)
      (tensor (inferInstance : Quiver (Codiscrete (Fin 3))) inferInstance) where
  toFun {a c} t := ⟨⟨a.as + t.mid.as + 2 * c.as⟩, (), ()⟩

/-- `CategoryTheory.Codiscrete (Fin 3)` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
theorem nontrivial_codiscreteFinThree : Nontrivial (Codiscrete (Fin 3)) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg Codiscrete.as h) (by decide)⟩⟩

/-- `codiscreteFinThreeYBM` satisfies the quiver-theoretic Yang--Baxter equation. -/
theorem isYangBaxterMap_codiscreteFinThreeYBM : IsYangBaxterMap codiscreteFinThreeYBM := by
  rw [isYangBaxterMap_iff, FixedHom.ext_iff']; rintro ⟨a⟩ ⟨d⟩ ⟨⟨c⟩, ⟨⟨b⟩, ⟨⟩, ⟨⟩⟩, ⟨⟩⟩
  have h : ∀ a b c d : Fin 3,
      a + (a + b + 2 * c) + 2 * ((a + b + 2 * c) + c + 2 * d) = a + b + 2 * (b + c + 2 * d) ∧
      (a + b + 2 * c) + c + 2 * d =
        (a + b + 2 * (b + c + 2 * d)) + (b + c + 2 * d) + 2 * d := by decide
  change (⟨⟨(a + b + 2 * c) + c + 2 * d⟩,
      ⟨⟨a + (a + b + 2 * c) + 2 * ((a + b + 2 * c) + c + 2 * d)⟩, (), ()⟩, ()⟩ :
      TensorHom (tensor (inferInstance : Quiver (Codiscrete (Fin 3))) inferInstance)
        inferInstance ⟨a⟩ ⟨d⟩) =
    ⟨⟨(a + b + 2 * (b + c + 2 * d)) + (b + c + 2 * d) + 2 * d⟩,
      ⟨⟨a + b + 2 * (b + c + 2 * d)⟩, (), ()⟩, ()⟩
  rw [(h a b c d).1, (h a b c d).2]

/-- `codiscreteFinThreeYBM` is left-non-degenerate. -/
theorem isLeftNondegenerate_codiscreteFinThreeYBM : IsLeftNondegenerate codiscreteFinThreeYBM := by
  rintro ⟨a⟩ ⟨b⟩ ⟨⟩
  have h : ∀ a b c : Fin 3,
      2 * ((a + b + 2 * c) - a - b) = c ∧ a + b + 2 * (2 * (c - a - b)) = c := by decide
  refine Function.bijective_iff_has_inverse.mpr ⟨fun s ↦ ⟨⟨2 * (s.1.as - a - b)⟩, ()⟩,
    fun ⟨⟨c⟩, ⟨⟩⟩ ↦ Sigma.ext (congrArg Codiscrete.mk (h a b c).1) (heq_of_eq rfl),
    fun ⟨⟨c⟩, ⟨⟩⟩ ↦ Sigma.ext (congrArg Codiscrete.mk (h a b c).2) (heq_of_eq rfl)⟩

/-- `codiscreteFinThreeYBM` is right-non-degenerate. -/
theorem isRightNondegenerate_codiscreteFinThreeYBM :
    IsRightNondegenerate codiscreteFinThreeYBM := by
  rintro ⟨b⟩ ⟨c⟩ ⟨⟩
  have h : ∀ a b c : Fin 3,
      (a + b + 2 * c) - b - 2 * c = a ∧ (a - b - 2 * c) + b + 2 * c = a := by decide
  refine Function.bijective_iff_has_inverse.mpr ⟨fun s ↦ ⟨⟨s.1.as - b - 2 * c⟩, ()⟩,
    fun ⟨⟨a⟩, ⟨⟩⟩ ↦ Sigma.ext (congrArg Codiscrete.mk (h a b c).1) (heq_of_eq rfl),
    fun ⟨⟨a⟩, ⟨⟩⟩ ↦ Sigma.ext (congrArg Codiscrete.mk (h a b c).2) (heq_of_eq rfl)⟩

/-- `codiscreteFinThreeYBM` is non-degenerate. -/
theorem isNondegenerate_codiscreteFinThreeYBM : IsNondegenerate codiscreteFinThreeYBM :=
  ⟨isLeftNondegenerate_codiscreteFinThreeYBM, isRightNondegenerate_codiscreteFinThreeYBM⟩

/-- Negative `[Nontrivial]` involutivity witness: `codiscreteFinThreeYBM` is a non-degenerate YBM
that is not involutive. -/
theorem not_isInvolutive_codiscreteFinThreeYBM : ¬ IsInvolutive codiscreteFinThreeYBM := by
  intro h
  have heq := FixedHom.ext_iff'.mp h (⟨⟨0⟩, (), ()⟩ :
    TensorHom (inferInstance : Quiver (Codiscrete (Fin 3))) inferInstance ⟨0⟩ ⟨1⟩)
  exact absurd (congrArg (fun t ↦ t.mid.as) heq) (by decide)

end Witnesses

end Papers.arxiv_2503_10327
