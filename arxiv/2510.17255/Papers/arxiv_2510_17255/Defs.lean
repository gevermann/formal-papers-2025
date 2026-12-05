module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Observable $C^*$-Dynamical Systems, Expansive Observables, and Pseudoexpansivity: Definitions

Core definitions and definitional API lemmas for S. Bautista, W. Jung, and C. A. Morales,
*Characterizing expansivity through $C^*$-algebras* (`arXiv:2510.17255v1`).

## Main declarations

- `Papers.arxiv_2510_17255.observableAction`, `Papers.arxiv_2510_17255.observableActionHom`:
  the induced $\mathbb{Z}$-action by $*$-algebra automorphisms $\alpha_i(\varphi)(x) =
  \varphi(f^{-i}(x))$ on $C(X, \mathbb{C})$.
- `Papers.arxiv_2510_17255.IsStronglyExpansiveObservableWith`,
  `Papers.arxiv_2510_17255.IsStronglyExpansiveObservable`,
  `Papers.arxiv_2510_17255.stronglyExpansiveObservables`: strongly expansive observables
  $\mathrm{SExp}(f)$.
- `Papers.arxiv_2510_17255.constObservables`: constant observables $\mathrm{Const}(X)$.
- `Papers.arxiv_2510_17255.IsExpansiveObservableWith`,
  `Papers.arxiv_2510_17255.IsExpansiveObservable`,
  `Papers.arxiv_2510_17255.expansiveObservables`,
  `Papers.arxiv_2510_17255.expansiveObservablesWith`: expansive observables $\mathrm{Exp}(f)$
  and fixed-scale slices $C_\delta(f)$.
- `Papers.arxiv_2510_17255.IsLocallyConstantOnSubspace`,
  `Papers.arxiv_2510_17255.IsTwoSidedEquicontinuous`,
  `Papers.arxiv_2510_17255.IsConjugacyInvariantSubalgebraMap`,
  `Papers.arxiv_2510_17255.IsPointwiseExpansive`,
  `Papers.arxiv_2510_17255.IsPseudoexpansive`,
  `Papers.arxiv_2510_17255.IsStronglyPseudoexpansive`: local constancy on subspaces, two-sided
  equicontinuity, conjugacy-invariant subalgebra maps, pointwise expansivity, pseudoexpansivity,
  and strong pseudoexpansivity.
- `Papers.arxiv_2510_17255.observableStableSet`,
  `Papers.arxiv_2510_17255.observableUnstableSet`: observable stable and unstable sets
  $W^s(x, \varphi)$ and $W^u(x, \varphi)$.

## Source correspondence

Corresponds to `arXiv:2510.17255v1` definitions in Section 1 (lines 140–149, 168–174, 186,
224–227, 274, 288, 292–293, 348–350, 371–374) and Section 2 (lines 612, 706–710).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics

/-! ### Induced $C^*$-dynamical action on observables -/

section ObservableAction

variable {X : Type*} [TopologicalSpace X]

/-- The $*$-algebra automorphism $\alpha_i(\varphi) = \varphi \circ f^{-i}$ of $C(X, \mathbb{C})$
induced by a self-homeomorphism $f : X \simeq_t X$ at integer time $i \in \mathbb{Z}$. -/
noncomputable def observableAction (f : X ≃ₜ X) (i : ℤ) : C(X, ℂ) ≃⋆ₐ[ℂ] C(X, ℂ) :=
  Homeomorph.compStarAlgEquiv' ℂ ℂ (f ^ (-i))

lemma observableAction_def (f : X ≃ₜ X) (i : ℤ) :
    observableAction f i = Homeomorph.compStarAlgEquiv' ℂ ℂ (f ^ (-i)) := by rfl

@[simp, grind =]
lemma observableAction_apply (f : X ≃ₜ X) (i : ℤ) (φ : C(X, ℂ)) (x : X) :
    observableAction f i φ x = φ ((f ^ (-i)) x) := by rfl

/-- At time $0$, `observableAction` is the identity $*$-algebra automorphism of
$C(X, \mathbb{C})$. -/
@[simp]
theorem observableAction_zero (f : X ≃ₜ X) :
    observableAction f 0 = 1 := by
  ext φ x
  simp

/-- `observableAction` sends integer sums $i + j$ to the composite automorphism
$\alpha_i \circ \alpha_j$. -/
theorem observableAction_add (f : X ≃ₜ X) (i j : ℤ) :
    observableAction f (i + j) = observableAction f i * observableAction f j := by
  ext φ x
  simp only [StarAlgEquiv.mul_apply, observableAction_apply, ← homeomorph_zpow_add_apply]
  rw [neg_add_rev, add_comm]

/-- `observableAction` sends $-i$ to the group inverse $(\alpha_i)^{-1}$ in
$C(X, \mathbb{C}) \simeq_{\star\mathrm{alg}} C(X, \mathbb{C})$. -/
theorem observableAction_neg (f : X ≃ₜ X) (i : ℤ) :
    observableAction f (-i) = (observableAction f i)⁻¹ := by
  apply mul_left_cancel (a := observableAction f i)
  rw [← observableAction_add, add_neg_cancel, observableAction_zero, mul_inv_cancel]

/-- The inverse $*$-algebra equivalence of `observableAction f i` is
`observableAction f (-i)`. -/
@[simp]
theorem observableAction_symm (f : X ≃ₜ X) (i : ℤ) :
    (observableAction f i).symm = observableAction f (-i) :=
  (observableAction_neg f i).symm

/-- The group homomorphism $\alpha : \mathrm{Multiplicative}\,\mathbb{Z} \to
(C(X, \mathbb{C}) \simeq_{\star\mathrm{alg}} C(X, \mathbb{C}))$ sending
`Multiplicative.ofAdd i` to `observableAction f i`. -/
noncomputable def observableActionHom (f : X ≃ₜ X) :
    Multiplicative ℤ →* (C(X, ℂ) ≃⋆ₐ[ℂ] C(X, ℂ)) where
  toFun g := observableAction f g.toAdd
  map_one' := observableAction_zero f
  map_mul' g h := observableAction_add f g.toAdd h.toAdd

lemma observableActionHom_def (f : X ≃ₜ X) :
    observableActionHom f =
      { toFun := fun g ↦ observableAction f g.toAdd
        map_one' := observableAction_zero f
        map_mul' := fun g h ↦ observableAction_add f g.toAdd h.toAdd } := by rfl

@[simp, grind =]
lemma observableActionHom_apply (f : X ≃ₜ X) (g : Multiplicative ℤ) :
    observableActionHom f g = observableAction f g.toAdd := by rfl

lemma observableActionHom_ofAdd (f : X ≃ₜ X) (i : ℤ) :
    observableActionHom f (Multiplicative.ofAdd i) = observableAction f i := by rfl

end ObservableAction

/-! ### Strongly expansive observables $\mathrm{SExp}(f)$ -/

section StronglyExpansiveObservables

variable {X : Type*} [TopologicalSpace X]

/-- An observable $\varphi \in C(X, \mathbb{C})$ is strongly expansive for $f : X \simeq_t X$ with
strong expansivity constant $\varepsilon$ if $0 < \varepsilon$ and any two points $x, y \in X$
satisfying $\|\alpha_i(\varphi)(x) - \alpha_i(\varphi)(y)\| \le \varepsilon$ for all
$i \in \mathbb{Z}$ belong to the same level set of $\varphi$. -/
def IsStronglyExpansiveObservableWith (f : X ≃ₜ X) (ε : ℝ) (φ : C(X, ℂ)) : Prop :=
  0 < ε ∧ ∀ ⦃x y : X⦄,
    (∀ i : ℤ, ‖observableAction f i φ x - observableAction f i φ y‖ ≤ ε) → φ x = φ y

lemma isStronglyExpansiveObservableWith_def (f : X ≃ₜ X) (ε : ℝ) (φ : C(X, ℂ)) :
    IsStronglyExpansiveObservableWith f ε φ =
      (0 < ε ∧ ∀ ⦃x y : X⦄,
        (∀ i : ℤ, ‖observableAction f i φ x - observableAction f i φ y‖ ≤ ε) → φ x = φ y) := by rfl

@[simp, grind =]
lemma isStronglyExpansiveObservableWith_iff {f : X ≃ₜ X} {ε : ℝ} {φ : C(X, ℂ)} :
    IsStronglyExpansiveObservableWith f ε φ ↔
      0 < ε ∧ ∀ ⦃x y : X⦄,
        (∀ i : ℤ, ‖observableAction f i φ x - observableAction f i φ y‖ ≤ ε) → φ x = φ y :=
  Iff.rfl

/-- An observable $\varphi \in C(X, \mathbb{C})$ is strongly expansive for $f : X \simeq_t X$ if it
admits a strong expansivity constant $\varepsilon > 0$. -/
def IsStronglyExpansiveObservable (f : X ≃ₜ X) (φ : C(X, ℂ)) : Prop :=
  ∃ ε : ℝ, IsStronglyExpansiveObservableWith f ε φ

lemma isStronglyExpansiveObservable_def (f : X ≃ₜ X) (φ : C(X, ℂ)) :
    IsStronglyExpansiveObservable f φ = ∃ ε : ℝ, IsStronglyExpansiveObservableWith f ε φ := by rfl

@[simp, grind =]
lemma isStronglyExpansiveObservable_iff {f : X ≃ₜ X} {φ : C(X, ℂ)} :
    IsStronglyExpansiveObservable f φ ↔ ∃ ε : ℝ, IsStronglyExpansiveObservableWith f ε φ := Iff.rfl

/-- The set $\mathrm{SExp}(f) \subseteq C(X, \mathbb{C})$ of strongly expansive observables of a
self-homeomorphism $f : X \simeq_t X$. -/
def stronglyExpansiveObservables (f : X ≃ₜ X) : Set C(X, ℂ) :=
  {φ | IsStronglyExpansiveObservable f φ}

lemma stronglyExpansiveObservables_def (f : X ≃ₜ X) :
    stronglyExpansiveObservables f = {φ | IsStronglyExpansiveObservable f φ} := by rfl

@[simp, grind =]
lemma mem_stronglyExpansiveObservables_iff {f : X ≃ₜ X} {φ : C(X, ℂ)} :
    φ ∈ stronglyExpansiveObservables f ↔ IsStronglyExpansiveObservable f φ := Iff.rfl

end StronglyExpansiveObservables

/-! ### Constant observables $\mathrm{Const}(X)$ -/

section ConstObservables

/-- The set $\mathrm{Const}(X) \subseteq C(X, \mathbb{C})$ of constant complex-valued observables on
a topological space $X$. -/
noncomputable def constObservables (X : Type*) [TopologicalSpace X] : Set C(X, ℂ) :=
  Set.range (ContinuousMap.const X)

lemma constObservables_def (X : Type*) [TopologicalSpace X] :
    constObservables X = Set.range (ContinuousMap.const X) := by rfl

@[simp, grind =]
lemma mem_constObservables_iff {X : Type*} [TopologicalSpace X] {φ : C(X, ℂ)} :
    φ ∈ constObservables X ↔ ∃ c : ℂ, ContinuousMap.const X c = φ := Iff.rfl

end ConstObservables

/-! ### Expansive observables $\mathrm{Exp}(f)$ and fixed-scale slices $C_\delta(f)$ -/

section ExpansiveObservables

variable {X : Type*} [PseudoMetricSpace X]

/-- An observable $\varphi \in C(X, \mathbb{C})$ is expansive for $f : X \simeq_t X$ with
expansivity constant $\delta$ if $0 < \delta$ and any two points $x, y \in X$ whose full integer
orbits stay within distance $\delta$ satisfy $\varphi(x) = \varphi(y)$. -/
def IsExpansiveObservableWith (f : X ≃ₜ X) (δ : ℝ) (φ : C(X, ℂ)) : Prop :=
  0 < δ ∧ ∀ ⦃x y : X⦄, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → φ x = φ y

lemma isExpansiveObservableWith_def (f : X ≃ₜ X) (δ : ℝ) (φ : C(X, ℂ)) :
    IsExpansiveObservableWith f δ φ =
      (0 < δ ∧ ∀ ⦃x y : X⦄, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → φ x = φ y) := by rfl

@[simp, grind =]
lemma isExpansiveObservableWith_iff {f : X ≃ₜ X} {δ : ℝ} {φ : C(X, ℂ)} :
    IsExpansiveObservableWith f δ φ ↔
      0 < δ ∧ ∀ ⦃x y : X⦄, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → φ x = φ y := Iff.rfl

/-- An observable $\varphi \in C(X, \mathbb{C})$ is expansive for $f : X \simeq_t X$ if it admits an
expansivity constant $\delta > 0$. -/
def IsExpansiveObservable (f : X ≃ₜ X) (φ : C(X, ℂ)) : Prop :=
  ∃ δ : ℝ, IsExpansiveObservableWith f δ φ

lemma isExpansiveObservable_def (f : X ≃ₜ X) (φ : C(X, ℂ)) :
    IsExpansiveObservable f φ = ∃ δ : ℝ, IsExpansiveObservableWith f δ φ := by rfl

@[simp, grind =]
lemma isExpansiveObservable_iff {f : X ≃ₜ X} {φ : C(X, ℂ)} :
    IsExpansiveObservable f φ ↔ ∃ δ : ℝ, IsExpansiveObservableWith f δ φ := Iff.rfl

/-- The set $\mathrm{Exp}(f) \subseteq C(X, \mathbb{C})$ of expansive observables of a
self-homeomorphism $f : X \simeq_t X$. -/
def expansiveObservables (f : X ≃ₜ X) : Set C(X, ℂ) :=
  {φ | IsExpansiveObservable f φ}

lemma expansiveObservables_def (f : X ≃ₜ X) :
    expansiveObservables f = {φ | IsExpansiveObservable f φ} := by rfl

@[simp, grind =]
lemma mem_expansiveObservables_iff {f : X ≃ₜ X} {φ : C(X, ℂ)} :
    φ ∈ expansiveObservables f ↔ IsExpansiveObservable f φ := Iff.rfl

/-- The set $C_\delta(f) \subseteq C(X, \mathbb{C})$ of observables identifying any two points whose
full integer orbits under $f : X \simeq_t X$ remain within distance $\delta$. -/
def expansiveObservablesWith (f : X ≃ₜ X) (δ : ℝ) : Set C(X, ℂ) :=
  {φ | ∀ ⦃x y : X⦄, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → φ x = φ y}

lemma expansiveObservablesWith_def (f : X ≃ₜ X) (δ : ℝ) :
    expansiveObservablesWith f δ =
      {φ | ∀ ⦃x y : X⦄, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → φ x = φ y} := by rfl

@[simp, grind =]
lemma mem_expansiveObservablesWith_iff {f : X ≃ₜ X} {δ : ℝ} {φ : C(X, ℂ)} :
    φ ∈ expansiveObservablesWith f δ ↔
      ∀ ⦃x y : X⦄, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → φ x = φ y := Iff.rfl

end ExpansiveObservables

/-! ### Subspace local constancy, equicontinuity, conjugacy invariance, and pseudoexpansivity -/

section DynamicalPredicates

/-- An observable $\varphi \in C(X, \mathbb{C})$ is locally constant on a subset $X' \subseteq X$ if
every point $x \in X'$ admits an ambient neighborhood $U \in \mathcal{N}(x)$ such that $\varphi$
equals $\varphi(x)$ throughout $U \cap X'$. -/
def IsLocallyConstantOnSubspace {X : Type*} [TopologicalSpace X] (X' : Set X) (φ : C(X, ℂ)) :
    Prop :=
  ∀ x ∈ X', ∃ U ∈ nhds x, ∀ y ∈ U ∩ X', φ y = φ x

lemma isLocallyConstantOnSubspace_def {X : Type*} [TopologicalSpace X] (X' : Set X) (φ : C(X, ℂ)) :
    IsLocallyConstantOnSubspace X' φ =
      ∀ x ∈ X', ∃ U ∈ nhds x, ∀ y ∈ U ∩ X', φ y = φ x := by rfl

@[simp, grind =]
lemma isLocallyConstantOnSubspace_iff {X : Type*} [TopologicalSpace X] {X' : Set X}
    {φ : C(X, ℂ)} :
    IsLocallyConstantOnSubspace X' φ ↔ ∀ x ∈ X', ∃ U ∈ nhds x, ∀ y ∈ U ∩ X', φ y = φ x := Iff.rfl

/-- A self-homeomorphism $f : X \simeq_t X$ of a pseudometric space is two-sided equicontinuous if
for every $\varepsilon > 0$ there exists $\delta > 0$ such that $\mathrm{dist}(x, y) \le \delta$
implies $\mathrm{dist}(f^i(x), f^i(y)) \le \varepsilon$ for all $i \in \mathbb{Z}$. -/
def IsTwoSidedEquicontinuous {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y : X⦄, dist x y ≤ δ → ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ ε

lemma isTwoSidedEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    IsTwoSidedEquicontinuous f =
      (∀ ε > 0, ∃ δ > 0, ∀ ⦃x y : X⦄, dist x y ≤ δ →
        ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ ε) := by rfl

@[simp, grind =]
lemma isTwoSidedEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    IsTwoSidedEquicontinuous f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y : X⦄, dist x y ≤ δ →
        ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ ε := Iff.rfl

/-- An assignment $E : (X \simeq_t X) \to \mathrm{Subalgebra}\,\mathbb{C}\,C(X, \mathbb{C})$ is
invariant under topological conjugacy if topologically conjugate self-homeomorphisms $f, g$ have
isomorphic $\mathbb{C}$-algebras $E(f)$ and $E(g)$. -/
def IsConjugacyInvariantSubalgebraMap {X : Type*} [TopologicalSpace X]
    (E : (X ≃ₜ X) → Subalgebra ℂ C(X, ℂ)) : Prop :=
  ∀ ⦃f g : X ≃ₜ X⦄, IsTopologicallyConjugate ⇑f ⇑g → Nonempty (E f ≃ₐ[ℂ] E g)

lemma isConjugacyInvariantSubalgebraMap_def {X : Type*} [TopologicalSpace X]
    (E : (X ≃ₜ X) → Subalgebra ℂ C(X, ℂ)) :
    IsConjugacyInvariantSubalgebraMap E =
      (∀ ⦃f g : X ≃ₜ X⦄, IsTopologicallyConjugate ⇑f ⇑g → Nonempty (E f ≃ₐ[ℂ] E g)) := by rfl

@[simp, grind =]
lemma isConjugacyInvariantSubalgebraMap_iff {X : Type*} [TopologicalSpace X]
    {E : (X ≃ₜ X) → Subalgebra ℂ C(X, ℂ)} :
    IsConjugacyInvariantSubalgebraMap E ↔
      ∀ ⦃f g : X ≃ₜ X⦄, IsTopologicallyConjugate ⇑f ⇑g → Nonempty (E f ≃ₐ[ℂ] E g) := Iff.rfl

/-- A self-homeomorphism $f : X \simeq_t X$ of a pseudometric space is pointwise expansive if every
point $x \in X$ admits $\delta > 0$ such that any point $y \in X$ whose full integer orbit stays
within distance $\delta$ of the orbit of $x$ satisfies $x = y$. -/
def IsPointwiseExpansive {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ x : X, ∃ δ > 0, ∀ y : X, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → x = y

lemma isPointwiseExpansive_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    IsPointwiseExpansive f =
      (∀ x : X, ∃ δ > 0, ∀ y : X, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → x = y) := by rfl

@[simp, grind =]
lemma isPointwiseExpansive_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    IsPointwiseExpansive f ↔
      ∀ x : X, ∃ δ > 0, ∀ y : X, (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → x = y := Iff.rfl

/-- A self-homeomorphism $f : X \simeq_t X$ of a pseudometric space is pseudoexpansive if its set
$\mathrm{Exp}(f)$ of expansive observables is dense in $C(X, \mathbb{C})$. -/
def IsPseudoexpansive {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) : Prop :=
  Dense (expansiveObservables f)

lemma isPseudoexpansive_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    IsPseudoexpansive f = Dense (expansiveObservables f) := by rfl

@[simp, grind =]
lemma isPseudoexpansive_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    IsPseudoexpansive f ↔ Dense (expansiveObservables f) := Iff.rfl

/-- A self-homeomorphism $f : X \simeq_t X$ of a topological space is strongly pseudoexpansive if
its set $\mathrm{SExp}(f)$ of strongly expansive observables is dense in $C(X, \mathbb{C})$. -/
def IsStronglyPseudoexpansive {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : Prop :=
  Dense (stronglyExpansiveObservables f)

lemma isStronglyPseudoexpansive_def {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    IsStronglyPseudoexpansive f = Dense (stronglyExpansiveObservables f) := by rfl

@[simp, grind =]
lemma isStronglyPseudoexpansive_iff {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} :
    IsStronglyPseudoexpansive f ↔ Dense (stronglyExpansiveObservables f) := Iff.rfl

end DynamicalPredicates

/-! ### Observable stable and unstable sets $W^s(x, \varphi)$ and $W^u(x, \varphi)$ -/

section ObservableStableUnstableSets

/-- The observable stable set $W^s(x, \varphi)$ of $x \in X$ under $f : X \simeq_t X$ with respect
to $\varphi \in C(X, \mathbb{C})$, consisting of all points $y \in X$ such that
$\|\varphi(f^n(x)) - \varphi(f^n(y))\| \to 0$ as $n \to \infty$. -/
def observableStableSet {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x : X) (φ : C(X, ℂ)) :
    Set X :=
  {y : X | Filter.Tendsto
    (fun n : ℕ ↦ ‖φ ((f ^ (n : ℤ)) x) - φ ((f ^ (n : ℤ)) y)‖) Filter.atTop (nhds 0)}

lemma observableStableSet_def {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x : X)
    (φ : C(X, ℂ)) :
    observableStableSet f x φ =
      {y : X | Filter.Tendsto
        (fun n : ℕ ↦ ‖φ ((f ^ (n : ℤ)) x) - φ ((f ^ (n : ℤ)) y)‖) Filter.atTop (nhds 0)} := by rfl

@[simp, grind =]
lemma mem_observableStableSet_iff {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {x y : X}
    {φ : C(X, ℂ)} :
    y ∈ observableStableSet f x φ ↔
      Filter.Tendsto
        (fun n : ℕ ↦ ‖φ ((f ^ (n : ℤ)) x) - φ ((f ^ (n : ℤ)) y)‖) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- The observable unstable set $W^u(x, \varphi)$ of $x \in X$ under $f : X \simeq_t X$ with respect
to $\varphi \in C(X, \mathbb{C})$, consisting of all points $y \in X$ such that
$\|\varphi(f^{-n}(x)) - \varphi(f^{-n}(y))\| \to 0$ as $n \to \infty$. -/
def observableUnstableSet {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x : X) (φ : C(X, ℂ)) :
    Set X :=
  {y : X | Filter.Tendsto
    (fun n : ℕ ↦ ‖φ ((f ^ (-(n : ℤ))) x) - φ ((f ^ (-(n : ℤ))) y)‖) Filter.atTop (nhds 0)}

lemma observableUnstableSet_def {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x : X)
    (φ : C(X, ℂ)) :
    observableUnstableSet f x φ =
      {y : X | Filter.Tendsto
        (fun n : ℕ ↦ ‖φ ((f ^ (-(n : ℤ))) x) - φ ((f ^ (-(n : ℤ))) y)‖)
        Filter.atTop (nhds 0)} := by rfl

@[simp, grind =]
lemma mem_observableUnstableSet_iff {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {x y : X}
    {φ : C(X, ℂ)} :
    y ∈ observableUnstableSet f x φ ↔
      Filter.Tendsto
        (fun n : ℕ ↦ ‖φ ((f ^ (-(n : ℤ))) x) - φ ((f ^ (-(n : ℤ))) y)‖)
        Filter.atTop (nhds 0) :=
  Iff.rfl

end ObservableStableUnstableSets

end Papers.arxiv_2510_17255
