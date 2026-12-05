module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital H. Joshi and Ekta Shah,
"Topological (F,G)-shadowing property", arXiv:2507.03982 (v1),
https://arxiv.org/abs/2507.03982. Original paper copyright (c) 2025 Shital H. Joshi and
Ekta Shah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and
Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2507_03982/README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.ChainRecurrence
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Topology.UniformSpace.Closeds

/-!
# Preliminaries on Uniform Spaces, Hyperspaces, Chains, and $(\mathcal{F}, \mathcal{G})$-Shadowing

This module formalizes the uniform-space, hyperspace, entourage-transitivity,
$(\mathcal{F}, \mathcal{G})$-shadowing, uniform-chain, Proposition 2.4
($\Omega(f) = \mathrm{CR}(f)$), and finite-shadowing preliminaries from Shital H. Joshi and Ekta
Shah, *Topological $(\mathscr{F}, \mathscr{G})$-shadowing property* (`arXiv:2507.03982v1`):

1. **Uniform spaces and the hyperspace $2^X$** (Section 2.3 and Lemma 4.3):
   cross-section intersection (`ball_sInter`), the entourage intersection characterization
   of Hausdorff uniform spaces (`t2Space_iff_ker_uniformity`,
   `t2Space_iff_sInter_uniformity`), iterated symmetric entourage composition
   (`exists_symm_iterate_comp_id_subset`, `exists_symm_iterate_comp_subset`), the Hausdorff
   uniformity on the hyperspace $2^X$ of nonempty compact subsets
   (`nonemptyCompacts_hasBasis_uniformity_symm_image`,
   `nonemptyCompacts_uniformSpace_toTopologicalSpace`), and the entourage-interior basis of a
   uniformity (`interior_mem_uniformity`, `uniformity_hasBasis_interior`).
2. **Pseudo-orbits, topological shadowing, and $(\mathcal{F}, \mathcal{G})$-shadowing**
   (Sections 2.2, 2.4, and 3):
   uniform and metric pseudo-orbits and shadowing on arbitrary index sets $A, B \subseteq
   \mathbb{N}$
   (`IsUniformPseudoOrbitOn`, `IsUniformPseudoOrbit`, `UniformShadowsOn`, `UniformShadows`,
   `HasUniformFGShadowing`, `HasUniformShadowing`, `IsMetricPseudoOrbitOn`,
   `IsMetricPseudoOrbit`, `MetricShadowsOn`, `MetricShadows`, `HasMetricFGShadowing`,
   `HasMetricShadowing`), equivalence between metric and uniform
   $(\mathcal{F}, \mathcal{G})$-shadowing on pseudometric spaces
   (`hasMetricFGShadowing_iff_hasUniformFGShadowing`,
   `hasMetricShadowing_iff_hasUniformShadowing`), specialization of
   $(\mathcal{F}, \mathcal{G})$-shadowing at $\{\mathbb{N}\}$ to classical topological shadowing
   (`hasUniformShadowing_iff_hasUniformFGShadowing_singleton_univ`), and family
   monotonicity (`HasUniformFGShadowing.mono`, `HasMetricFGShadowing.mono`).
3. **Entourage topological transitivity** (Section 2.4):
   positive-iterate entourage hitting for topologically transitive continuous maps
   (`exists_pos_image_ball_inter_nonempty_of_isTopologicallyTransitive`).
4. **Uniform chains, concatenation, and chain reachability** (Section 2.4):
   finite $D$-chains (`IsUniformChain`), sequence concatenation (`chainAppend`), periodic
   extension (`IsUniformChain.periodicPseudoOrbit`), and ambient/internal chain reachability
   (`IsUniformChainFromTo`, `IsUniformChainInFromTo`).
5. **Chain recurrence and Proposition 2.4** (Section 2.4):
   topological chain transitivity (`IsChainTransitiveUniform`), topological chain mixing
   (`IsChainMixingUniform`), bridge to `Dynamics.IsChainRecurrentPt` and
   `Dynamics.chainRecurrentSet` (`isChainRecurrentPt_iff_forall_isUniformChainFromTo`), and
   $\Omega(f) = \mathrm{CR}(f)$ under topological shadowing
   (`nonwanderingSet_eq_chainRecurrentSet_of_hasUniformShadowing`).
6. **Topological finite shadowing** (Lemma 3.12 `\label{L10}`):
   `HasUniformFiniteShadowing` and equivalence with `HasUniformShadowing` on compact uniform
   spaces (`HasUniformFiniteShadowing.hasUniformShadowing`,
   `hasUniformFiniteShadowing_iff_hasUniformShadowing`).

## Source correspondence

Corresponds to `Draft_7.tex`:
- Section 2.2 (Definition 2.1, L126–133): `IsMetricPseudoOrbitOn`, `IsMetricPseudoOrbit`,
  `MetricShadowsOn`, `MetricShadows`, `HasMetricFGShadowing`, `HasMetricShadowing`,
  `HasMetricFGShadowing.mono`, `hasMetricFGShadowing_iff_hasUniformFGShadowing`,
  `hasMetricShadowing_iff_hasUniformShadowing`.
- Section 2.3 (Definition 2.2 and uniform/hyperspace properties, L138–162): `ball_sInter`,
  `t2Space_iff_ker_uniformity`, `t2Space_iff_sInter_uniformity`,
  `exists_symm_iterate_comp_id_subset`, `exists_symm_iterate_comp_subset`,
  `nonemptyCompacts_hasBasis_uniformity_symm_image`,
  `nonemptyCompacts_uniformSpace_toTopologicalSpace`.
- Section 2.4 (Recurrence, transitivity, Definition 2.3, chains, $\mathrm{CR}(f)$, and
  Proposition 2.4, L163–195):
  `exists_pos_image_ball_inter_nonempty_of_isTopologicallyTransitive`, `HasUniformShadowing`,
  `IsUniformChain`, `IsChainTransitiveUniform`, `IsChainMixingUniform`,
  `isChainRecurrentPt_iff_forall_isUniformChainFromTo`,
  `nonwanderingSet_eq_chainRecurrentSet_of_hasUniformShadowing`.
- Section 3, Definition 3.1 (L197–202): `IsUniformPseudoOrbitOn`, `UniformShadowsOn`,
  `HasUniformFGShadowing`, `hasUniformShadowing_iff_hasUniformFGShadowing_singleton_univ`.
- Section 3, Proposition 3.2 (`\label{L7}`, L204–206): `HasUniformFGShadowing.mono`.
- Section 3, Lemma 3.12 (`\label{L10}`, L308–312): `HasUniformFiniteShadowing`,
  `HasUniformFiniteShadowing.hasUniformShadowing`,
  `hasUniformFiniteShadowing_iff_hasUniformShadowing`.
- Section 4, Lemma 4.3 (`\label{L12}`, L346–348): `interior_mem_uniformity`,
  `uniformity_hasBasis_interior`.

## Formalization notes

- **Index convention for sequences (Sections 2.2, 2.4, and 3)**: Sections 2.2 and 3 mix
  $0$-indexed ($\{x_i\}_{i=0}^\infty$, $\{x_i\}_{i \in \mathbb{N}}$) and $1$-indexed
  ($\{x_i\}_{i=1}^\infty$) sequence notation while comparing indices against $0$-based subsets of
  $\mathbb{N}$ (e.g., density in Section 2.1 and $f^i(y)$ at $i = 0$ in Proposition 2.4). All
  sequences are formalized uniformly over $\mathbb{N} = \{0, 1, 2, \dots\}$.
-/

namespace Papers.arxiv_2507_03982

@[expose] public section

open Filter Function Set TopologicalSpace Dynamics
open scoped Topology Uniformity SetRel

/-! ### 1. Uniform Space and Hyperspace Preliminaries -/

section SetRelPrelims

/-- Cross-section of a setwise intersection of relations equals the intersection of the individual
cross-sections. -/
theorem ball_sInter {X Y : Type*} (𝒮 : Set (SetRel X Y)) (y : Y) :
    SetRel.ball (⋂₀ 𝒮) y = ⋂ U ∈ 𝒮, SetRel.ball U y := by
  ext x; simp

end SetRelPrelims

section UniformSpacePrelims

variable {X : Type*} [UniformSpace X]

/-- A uniform space is Hausdorff (`T2Space`) if and only if the kernel of its uniformity filter
equals the diagonal `SetRel.id`. -/
theorem t2Space_iff_ker_uniformity :
    T2Space X ↔ (𝓤 X).ker = SetRel.id :=
  R1Space.t2Space_iff_t0Space.trans t0Space_iff_ker_uniformity

/-- A uniform space is Hausdorff (`T2Space`) if and only if the intersection of all entourages in
`𝓤 X` equals the diagonal `SetRel.id`. -/
theorem t2Space_iff_sInter_uniformity :
    T2Space X ↔ ⋂ U ∈ 𝓤 X, U = SetRel.id := by
  rw [t2Space_iff_ker_uniformity, Filter.ker_def]

/-- For every entourage `U ∈ 𝓤 X` and `n : ℕ`, there exists a symmetric entourage `V ∈ 𝓤 X` whose
`(n + 1)`-fold relational composition `(V ○ ·)^[n] V` is contained in `U`. -/
theorem exists_symm_iterate_comp_subset {U : SetRel X X} (hU : U ∈ 𝓤 X) (n : ℕ) :
    ∃ V ∈ 𝓤 X, SetRel.IsSymm V ∧ (V ○ ·)^[n] V ⊆ U := by
  obtain ⟨W, hW, hWU⟩ := Filter.eventually_smallSets.mp
    (eventually_uniformity_iterate_comp_subset hU n)
  exact ⟨SetRel.symmetrize W, symmetrize_mem_uniformity hW, inferInstance,
    hWU (SetRel.symmetrize W) SetRel.symmetrize_subset_self⟩

/-- For every entourage `U ∈ 𝓤 X` and `n : ℕ`, there exists a symmetric entourage `V ∈ 𝓤 X` whose
`n`-fold relational power `(V ○ ·)^[n] SetRel.id` is contained in `U`. -/
theorem exists_symm_iterate_comp_id_subset {U : SetRel X X} (hU : U ∈ 𝓤 X) (n : ℕ) :
    ∃ V ∈ 𝓤 X, SetRel.IsSymm V ∧ (V ○ ·)^[n] SetRel.id ⊆ U := by
  obtain ⟨V, hV, hVsymm, hVU⟩ := exists_symm_iterate_comp_subset hU n
  refine ⟨V, hV, hVsymm, Subset.trans ?_ hVU⟩
  have hmono : ∀ k : ℕ, (V ○ ·)^[k] SetRel.id ⊆ (V ○ ·)^[k] V := by
    intro k
    induction k with
    | zero =>
      rintro ⟨a, b⟩ hab
      rw [Function.iterate_zero_apply, SetRel.mem_id] at hab
      subst hab
      exact refl_mem_uniformity hV
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact SetRel.comp_subset_comp_right ih
  exact hmono n

/-- The interior (in the product topology on `X × X`) of every entourage `E ∈ 𝓤 X` is again an
entourage in `𝓤 X`. -/
theorem interior_mem_uniformity {E : Set (X × X)} (hE : E ∈ 𝓤 X) :
    interior E ∈ 𝓤 X :=
  _root_.interior_mem_uniformity hE

/-- With respect to the product topology on `X × X`, the interiors of entourages of `X` form a
filter basis for the uniformity `𝓤 X`. -/
theorem uniformity_hasBasis_interior :
    (𝓤 X).HasBasis (· ∈ 𝓤 X) interior :=
  ⟨fun t ↦ ⟨fun ht ↦ ⟨t, ht, interior_subset⟩,
    fun ⟨_, hs, hst⟩ ↦ Filter.mem_of_superset (interior_mem_uniformity hs) hst⟩⟩

/-- On the hyperspace `NonemptyCompacts X` of nonempty compact subsets of `X`, the Hausdorff
uniformity `𝓤 (NonemptyCompacts X)` admits a basis indexed by symmetric entourages `U ∈ 𝓤 X`,
consisting of pairs `(A, B)` satisfying `A ⊆ U.image B` and `B ⊆ U.image A`. -/
theorem nonemptyCompacts_hasBasis_uniformity_symm_image :
    (𝓤 (NonemptyCompacts X)).HasBasis (fun U : SetRel X X ↦ U ∈ 𝓤 X ∧ SetRel.IsSymm U)
      (fun U ↦ {p : NonemptyCompacts X × NonemptyCompacts X |
        (p.1 : Set X) ⊆ U.image (p.2 : Set X) ∧ (p.2 : Set X) ⊆ U.image (p.1 : Set X)}) := by
  refine UniformSpace.hasBasis_symmetric.uniformity_nonemptyCompacts.congr (fun _ ↦ Iff.rfl) ?_
  rintro U ⟨_, hsymm⟩
  ext ⟨A, B⟩
  simp [hausdorffEntourage, SetRel.preimage_eq_image]

/-- The topology induced by the Hausdorff uniformity `NonemptyCompacts.uniformSpace` on
`NonemptyCompacts X` coincides with the Vietoris topology. -/
theorem nonemptyCompacts_uniformSpace_toTopologicalSpace :
    (NonemptyCompacts.uniformSpace (α := X)).toTopologicalSpace =
      (inferInstance : TopologicalSpace (NonemptyCompacts X)) :=
  rfl

end UniformSpacePrelims

/-! ### 2. Pseudo-Orbits, Shadowing, and $(\mathcal{F}, \mathcal{G})$-Shadowing -/

section UniformPseudoOrbitDefs

variable {X : Type*}

/-- A sequence `x : ℕ → X` is a `D`-pseudo-orbit of `f : X → X` on an index set `A ⊆ ℕ` if
`(f (x i), x (i + 1)) ∈ D` for every `i ∈ A`. -/
def IsUniformPseudoOrbitOn (f : X → X) (D : Set (X × X)) (A : Set ℕ) (x : ℕ → X) : Prop :=
  ∀ i ∈ A, (f (x i), x (i + 1)) ∈ D

lemma isUniformPseudoOrbitOn_def (f : X → X) (D : Set (X × X)) (A : Set ℕ) (x : ℕ → X) :
    IsUniformPseudoOrbitOn f D A x = (∀ i ∈ A, (f (x i), x (i + 1)) ∈ D) := rfl

@[simp, grind =]
lemma isUniformPseudoOrbitOn_iff {f : X → X} {D : Set (X × X)} {A : Set ℕ} {x : ℕ → X} :
    IsUniformPseudoOrbitOn f D A x ↔ ∀ i ∈ A, (f (x i), x (i + 1)) ∈ D := Iff.rfl

/-- Monotonicity of `IsUniformPseudoOrbitOn` under enlarging `D` and shrinking `A`. -/
theorem IsUniformPseudoOrbitOn.mono {f : X → X} {D₁ D₂ : Set (X × X)} {A₁ A₂ : Set ℕ} {x : ℕ → X}
    (h : IsUniformPseudoOrbitOn f D₁ A₁ x) (hD : D₁ ⊆ D₂) (hA : A₂ ⊆ A₁) :
    IsUniformPseudoOrbitOn f D₂ A₂ x :=
  fun i hi ↦ hD (h i (hA hi))

/-- Every sequence is vacuously a `D`-pseudo-orbit on the empty index set `∅`. -/
theorem isUniformPseudoOrbitOn_empty (f : X → X) (D : Set (X × X)) (x : ℕ → X) :
    IsUniformPseudoOrbitOn f D ∅ x :=
  fun _ hi ↦ False.elim hi

/-- A sequence `x : ℕ → X` is a `D`-pseudo-orbit of `f : X → X` if `(f (x i), x (i + 1)) ∈ D` for
all `i : ℕ`. -/
def IsUniformPseudoOrbit (f : X → X) (D : Set (X × X)) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, (f (x i), x (i + 1)) ∈ D

lemma isUniformPseudoOrbit_def (f : X → X) (D : Set (X × X)) (x : ℕ → X) :
    IsUniformPseudoOrbit f D x = (∀ i : ℕ, (f (x i), x (i + 1)) ∈ D) := rfl

@[simp, grind =]
lemma isUniformPseudoOrbit_iff {f : X → X} {D : Set (X × X)} {x : ℕ → X} :
    IsUniformPseudoOrbit f D x ↔ ∀ i : ℕ, (f (x i), x (i + 1)) ∈ D := Iff.rfl

/-- A `D`-pseudo-orbit on `Set.univ` is equivalent to a classical `D`-pseudo-orbit on all of `ℕ`.
-/
theorem isUniformPseudoOrbitOn_univ_iff {f : X → X} {D : Set (X × X)} {x : ℕ → X} :
    IsUniformPseudoOrbitOn f D Set.univ x ↔ IsUniformPseudoOrbit f D x := by simp

/-- Monotonicity of `IsUniformPseudoOrbit` in the relation `D`. -/
theorem IsUniformPseudoOrbit.mono {f : X → X} {D₁ D₂ : Set (X × X)} {x : ℕ → X}
    (h : IsUniformPseudoOrbit f D₁ x) (hD : D₁ ⊆ D₂) : IsUniformPseudoOrbit f D₂ x :=
  fun i ↦ hD (h i)

/-- Every global `D`-pseudo-orbit is a `D`-pseudo-orbit on any subset `A ⊆ ℕ`. -/
theorem IsUniformPseudoOrbit.isUniformPseudoOrbitOn {f : X → X} {D : Set (X × X)} {x : ℕ → X}
    (h : IsUniformPseudoOrbit f D x) (A : Set ℕ) : IsUniformPseudoOrbitOn f D A x :=
  fun i _ ↦ h i

/-- A point `y : X` `E`-shadows (or `E`-traces) a sequence `x : ℕ → X` under `f : X → X` on an
index set `B ⊆ ℕ` if `(f^[i] y, x i) ∈ E` for every `i ∈ B`. -/
def UniformShadowsOn (f : X → X) (E : Set (X × X)) (B : Set ℕ) (y : X) (x : ℕ → X) : Prop :=
  ∀ i ∈ B, (f^[i] y, x i) ∈ E

lemma uniformShadowsOn_def (f : X → X) (E : Set (X × X)) (B : Set ℕ) (y : X) (x : ℕ → X) :
    UniformShadowsOn f E B y x = (∀ i ∈ B, (f^[i] y, x i) ∈ E) := rfl

@[simp, grind =]
lemma uniformShadowsOn_iff {f : X → X} {E : Set (X × X)} {B : Set ℕ} {y : X} {x : ℕ → X} :
    UniformShadowsOn f E B y x ↔ ∀ i ∈ B, (f^[i] y, x i) ∈ E := Iff.rfl

/-- Monotonicity of `UniformShadowsOn` under enlarging `E` and shrinking `B`. -/
theorem UniformShadowsOn.mono {f : X → X} {E₁ E₂ : Set (X × X)} {B₁ B₂ : Set ℕ} {y : X}
    {x : ℕ → X} (h : UniformShadowsOn f E₁ B₁ y x) (hE : E₁ ⊆ E₂) (hB : B₂ ⊆ B₁) :
    UniformShadowsOn f E₂ B₂ y x :=
  fun i hi ↦ hE (h i (hB hi))

/-- A point `y : X` `E`-shadows (or `E`-traces) a sequence `x : ℕ → X` under `f : X → X` if
`(f^[i] y, x i) ∈ E` for all `i : ℕ`. -/
def UniformShadows (f : X → X) (E : Set (X × X)) (y : X) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, (f^[i] y, x i) ∈ E

lemma uniformShadows_def (f : X → X) (E : Set (X × X)) (y : X) (x : ℕ → X) :
    UniformShadows f E y x = (∀ i : ℕ, (f^[i] y, x i) ∈ E) := rfl

@[simp, grind =]
lemma uniformShadows_iff {f : X → X} {E : Set (X × X)} {y : X} {x : ℕ → X} :
    UniformShadows f E y x ↔ ∀ i : ℕ, (f^[i] y, x i) ∈ E := Iff.rfl

/-- `E`-shadowing on `Set.univ` is equivalent to global `E`-shadowing on all of `ℕ`. -/
theorem uniformShadowsOn_univ_iff {f : X → X} {E : Set (X × X)} {y : X} {x : ℕ → X} :
    UniformShadowsOn f E Set.univ y x ↔ UniformShadows f E y x := by simp

/-- Monotonicity of `UniformShadows` in the relation `E`. -/
theorem UniformShadows.mono {f : X → X} {E₁ E₂ : Set (X × X)} {y : X} {x : ℕ → X}
    (h : UniformShadows f E₁ y x) (hE : E₁ ⊆ E₂) : UniformShadows f E₂ y x :=
  fun i ↦ hE (h i)

/-- Global `E`-shadowing restricts to `E`-shadowing on any subset `B ⊆ ℕ`. -/
theorem UniformShadows.uniformShadowsOn {f : X → X} {E : Set (X × X)} {y : X} {x : ℕ → X}
    (h : UniformShadows f E y x) (B : Set ℕ) : UniformShadowsOn f E B y x :=
  fun i _ ↦ h i

end UniformPseudoOrbitDefs

section UniformShadowing

variable {X : Type*} [UniformSpace X]

/-- A self-map `f : X → X` on a uniform space `X` has the topological `(ℱ, 𝒢)`-shadowing property
for families `ℱ, 𝒢 ⊆ 𝒫(ℕ)` if for every entourage `E ∈ 𝓤 X` there exists an entourage `D ∈ 𝓤 X`
such that every `D`-pseudo-orbit on a set `A ∈ ℱ` is `E`-shadowed by some point `y : X` on some set
`B ∈ 𝒢`. -/
def HasUniformFGShadowing (ℱ 𝒢 : Set (Set ℕ)) (f : X → X) : Prop :=
  ∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ A ∈ ℱ, ∀ x : ℕ → X,
    IsUniformPseudoOrbitOn f D A x → ∃ y : X, ∃ B ∈ 𝒢, UniformShadowsOn f E B y x

lemma hasUniformFGShadowing_def (ℱ 𝒢 : Set (Set ℕ)) (f : X → X) :
    HasUniformFGShadowing ℱ 𝒢 f =
      (∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ A ∈ ℱ, ∀ x : ℕ → X,
        IsUniformPseudoOrbitOn f D A x → ∃ y : X, ∃ B ∈ 𝒢, UniformShadowsOn f E B y x) := rfl

@[simp, grind =]
lemma hasUniformFGShadowing_iff {ℱ 𝒢 : Set (Set ℕ)} {f : X → X} :
    HasUniformFGShadowing ℱ 𝒢 f ↔
      ∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ A ∈ ℱ, ∀ x : ℕ → X,
        IsUniformPseudoOrbitOn f D A x → ∃ y : X, ∃ B ∈ 𝒢, UniformShadowsOn f E B y x := Iff.rfl

/-- Monotonicity of topological `(ℱ, 𝒢)`-shadowing: shrinking the source family (`ℱ₁ ⊆ ℱ₀`) and
enlarging the target family (`𝒢₀ ⊆ 𝒢₁`) preserves `HasUniformFGShadowing`. -/
theorem HasUniformFGShadowing.mono {ℱ₀ ℱ₁ 𝒢₀ 𝒢₁ : Set (Set ℕ)} {f : X → X}
    (h : HasUniformFGShadowing ℱ₀ 𝒢₀ f) (hℱ : ℱ₁ ⊆ ℱ₀) (h𝒢 : 𝒢₀ ⊆ 𝒢₁) :
    HasUniformFGShadowing ℱ₁ 𝒢₁ f := by
  intro E hE
  obtain ⟨D, hD, hsh⟩ := h E hE
  refine ⟨D, hD, fun A hA x hx ↦ ?_⟩
  obtain ⟨y, B, hB, hy⟩ := hsh A (hℱ hA) x hx
  exact ⟨y, B, h𝒢 hB, hy⟩

/-- A self-map `f : X → X` on a uniform space `X` has the topological shadowing property if for
every entourage `E ∈ 𝓤 X` there exists an entourage `D ∈ 𝓤 X` such that every `D`-pseudo-orbit is
`E`-shadowed by some point `y : X`. -/
def HasUniformShadowing (f : X → X) : Prop :=
  ∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ x : ℕ → X,
    IsUniformPseudoOrbit f D x → ∃ y : X, UniformShadows f E y x

lemma hasUniformShadowing_def (f : X → X) :
    HasUniformShadowing f =
      (∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ x : ℕ → X,
        IsUniformPseudoOrbit f D x → ∃ y : X, UniformShadows f E y x) := rfl

@[simp, grind =]
lemma hasUniformShadowing_iff {f : X → X} :
    HasUniformShadowing f ↔
      ∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ x : ℕ → X,
        IsUniformPseudoOrbit f D x → ∃ y : X, UniformShadows f E y x := Iff.rfl

/-- Classical topological shadowing is equivalent to topological
`({Set.univ}, {Set.univ})`-shadowing. -/
theorem hasUniformShadowing_iff_hasUniformFGShadowing_singleton_univ {f : X → X} :
    HasUniformShadowing f ↔ HasUniformFGShadowing {Set.univ} {Set.univ} f := by simp

end UniformShadowing

section MetricShadowing

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `x : ℕ → X` in a pseudometric space is a metric `δ`-pseudo-orbit of `f : X → X` on
`A ⊆ ℕ` if `dist (f (x i)) (x (i + 1)) < δ` for all `i ∈ A`. -/
def IsMetricPseudoOrbitOn (f : X → X) (δ : ℝ) (A : Set ℕ) (x : ℕ → X) : Prop :=
  ∀ i ∈ A, dist (f (x i)) (x (i + 1)) < δ

lemma isMetricPseudoOrbitOn_def (f : X → X) (δ : ℝ) (A : Set ℕ) (x : ℕ → X) :
    IsMetricPseudoOrbitOn f δ A x = (∀ i ∈ A, dist (f (x i)) (x (i + 1)) < δ) := rfl

@[simp, grind =]
lemma isMetricPseudoOrbitOn_iff {f : X → X} {δ : ℝ} {A : Set ℕ} {x : ℕ → X} :
    IsMetricPseudoOrbitOn f δ A x ↔ ∀ i ∈ A, dist (f (x i)) (x (i + 1)) < δ := Iff.rfl

/-- Equivalence between `IsMetricPseudoOrbitOn` and `IsUniformPseudoOrbitOn` for the metric
entourage `{p | dist p.1 p.2 < δ}`. -/
theorem isMetricPseudoOrbitOn_iff_isUniformPseudoOrbitOn {f : X → X} {δ : ℝ} {A : Set ℕ}
    {x : ℕ → X} :
    IsMetricPseudoOrbitOn f δ A x ↔
      IsUniformPseudoOrbitOn f {p : X × X | dist p.1 p.2 < δ} A x := Iff.rfl

/-- A sequence `x : ℕ → X` in a pseudometric space is a metric `δ`-pseudo-orbit of `f : X → X` if
`dist (f (x i)) (x (i + 1)) < δ` for all `i : ℕ`. -/
def IsMetricPseudoOrbit (f : X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, dist (f (x i)) (x (i + 1)) < δ

lemma isMetricPseudoOrbit_def (f : X → X) (δ : ℝ) (x : ℕ → X) :
    IsMetricPseudoOrbit f δ x = (∀ i : ℕ, dist (f (x i)) (x (i + 1)) < δ) := rfl

@[simp, grind =]
lemma isMetricPseudoOrbit_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsMetricPseudoOrbit f δ x ↔ ∀ i : ℕ, dist (f (x i)) (x (i + 1)) < δ := Iff.rfl

/-- A point `y : X` metric `ε`-shadows `x : ℕ → X` under `f : X → X` on `B ⊆ ℕ` if
`dist (f^[i] y) (x i) < ε` for all `i ∈ B`. -/
def MetricShadowsOn (f : X → X) (ε : ℝ) (B : Set ℕ) (y : X) (x : ℕ → X) : Prop :=
  ∀ i ∈ B, dist (f^[i] y) (x i) < ε

lemma metricShadowsOn_def (f : X → X) (ε : ℝ) (B : Set ℕ) (y : X) (x : ℕ → X) :
    MetricShadowsOn f ε B y x = (∀ i ∈ B, dist (f^[i] y) (x i) < ε) := rfl

@[simp, grind =]
lemma metricShadowsOn_iff {f : X → X} {ε : ℝ} {B : Set ℕ} {y : X} {x : ℕ → X} :
    MetricShadowsOn f ε B y x ↔ ∀ i ∈ B, dist (f^[i] y) (x i) < ε := Iff.rfl

/-- Equivalence between `MetricShadowsOn` and `UniformShadowsOn` for the metric entourage
`{p | dist p.1 p.2 < ε}`. -/
theorem metricShadowsOn_iff_uniformShadowsOn {f : X → X} {ε : ℝ} {B : Set ℕ} {y : X} {x : ℕ → X} :
    MetricShadowsOn f ε B y x ↔
      UniformShadowsOn f {p : X × X | dist p.1 p.2 < ε} B y x := Iff.rfl

/-- A point `y : X` metric `ε`-shadows `x : ℕ → X` under `f : X → X` if `dist (f^[i] y) (x i) < ε`
for all `i : ℕ`. -/
def MetricShadows (f : X → X) (ε : ℝ) (y : X) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, dist (f^[i] y) (x i) < ε

lemma metricShadows_def (f : X → X) (ε : ℝ) (y : X) (x : ℕ → X) :
    MetricShadows f ε y x = (∀ i : ℕ, dist (f^[i] y) (x i) < ε) := rfl

@[simp, grind =]
lemma metricShadows_iff {f : X → X} {ε : ℝ} {y : X} {x : ℕ → X} :
    MetricShadows f ε y x ↔ ∀ i : ℕ, dist (f^[i] y) (x i) < ε := Iff.rfl

/-- A self-map `f : X → X` on a pseudometric space has the metric `(ℱ, 𝒢)`-shadowing property if
for every `ε > 0` there exists `δ > 0` such that every `δ`-pseudo-orbit on a set `A ∈ ℱ` is
`ε`-shadowed by some point `y : X` on some set `B ∈ 𝒢`. -/
def HasMetricFGShadowing (ℱ 𝒢 : Set (Set ℕ)) (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ A ∈ ℱ, ∀ x : ℕ → X,
    IsMetricPseudoOrbitOn f δ A x → ∃ y : X, ∃ B ∈ 𝒢, MetricShadowsOn f ε B y x

lemma hasMetricFGShadowing_def (ℱ 𝒢 : Set (Set ℕ)) (f : X → X) :
    HasMetricFGShadowing ℱ 𝒢 f =
      (∀ ε > 0, ∃ δ > 0, ∀ A ∈ ℱ, ∀ x : ℕ → X,
        IsMetricPseudoOrbitOn f δ A x → ∃ y : X, ∃ B ∈ 𝒢, MetricShadowsOn f ε B y x) := rfl

@[simp, grind =]
lemma hasMetricFGShadowing_iff {ℱ 𝒢 : Set (Set ℕ)} {f : X → X} :
    HasMetricFGShadowing ℱ 𝒢 f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ A ∈ ℱ, ∀ x : ℕ → X,
        IsMetricPseudoOrbitOn f δ A x → ∃ y : X, ∃ B ∈ 𝒢, MetricShadowsOn f ε B y x := Iff.rfl

/-- On any pseudometric space, metric `(ℱ, 𝒢)`-shadowing is equivalent to topological
`(ℱ, 𝒢)`-shadowing with respect to the metric uniformity. -/
theorem hasMetricFGShadowing_iff_hasUniformFGShadowing {ℱ 𝒢 : Set (Set ℕ)} {f : X → X} :
    HasMetricFGShadowing ℱ 𝒢 f ↔ HasUniformFGShadowing ℱ 𝒢 f := by
  constructor
  · intro hm E hE
    obtain ⟨ε, hε, hεE⟩ := Metric.mem_uniformity_dist.mp hE
    obtain ⟨δ, hδ, hsh⟩ := hm ε hε
    refine ⟨{p : X × X | dist p.1 p.2 < δ}, Metric.dist_mem_uniformity hδ, fun A hA x hx ↦ ?_⟩
    obtain ⟨y, B, hB, hy⟩ := hsh A hA x hx
    exact ⟨y, B, hB, fun i hi ↦ hεE (hy i hi)⟩
  · intro hu ε hε
    obtain ⟨D, hD, hsh⟩ := hu {p : X × X | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε)
    obtain ⟨δ, hδ, hδD⟩ := Metric.mem_uniformity_dist.mp hD
    exact ⟨δ, hδ, fun A hA x hx ↦ hsh A hA x (fun i hi ↦ hδD (hx i hi))⟩

/-- Family monotonicity of `HasMetricFGShadowing`. -/
theorem HasMetricFGShadowing.mono {ℱ₀ ℱ₁ 𝒢₀ 𝒢₁ : Set (Set ℕ)} {f : X → X}
    (h : HasMetricFGShadowing ℱ₀ 𝒢₀ f) (hℱ : ℱ₁ ⊆ ℱ₀) (h𝒢 : 𝒢₀ ⊆ 𝒢₁) :
    HasMetricFGShadowing ℱ₁ 𝒢₁ f :=
  hasMetricFGShadowing_iff_hasUniformFGShadowing.mpr
    ((hasMetricFGShadowing_iff_hasUniformFGShadowing.mp h).mono hℱ h𝒢)

/-- Classical one-sided metric shadowing property on a pseudometric space. -/
def HasMetricShadowing (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsMetricPseudoOrbit f δ x → ∃ y : X, MetricShadows f ε y x

lemma hasMetricShadowing_def (f : X → X) :
    HasMetricShadowing f =
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsMetricPseudoOrbit f δ x → ∃ y : X, MetricShadows f ε y x) :=
  rfl

@[simp, grind =]
lemma hasMetricShadowing_iff {f : X → X} :
    HasMetricShadowing f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsMetricPseudoOrbit f δ x → ∃ y : X, MetricShadows f ε y x :=
  Iff.rfl

/-- On any pseudometric space, classical metric shadowing is equivalent to topological shadowing
with respect to the metric uniformity. -/
theorem hasMetricShadowing_iff_hasUniformShadowing {f : X → X} :
    HasMetricShadowing f ↔ HasUniformShadowing f := by
  have hm : HasMetricShadowing f ↔ HasMetricFGShadowing {Set.univ} {Set.univ} f := by simp
  rw [hm, hasMetricFGShadowing_iff_hasUniformFGShadowing,
    ← hasUniformShadowing_iff_hasUniformFGShadowing_singleton_univ]

end MetricShadowing

/-! ### 3. Entourage Topological Transitivity -/

section TransitivityEntourage

variable {X : Type*} [UniformSpace X]

/-- If `f : X → X` is continuous and topologically transitive on a uniform space `X`, then for any
entourages `D, E ∈ 𝓤 X` and any points `x, y : X`, there exists a positive iterate `n ≥ 1` such
that `f^[n] '' SetRel.ball D x ∩ SetRel.ball E y` is nonempty. -/
theorem exists_pos_image_ball_inter_nonempty_of_isTopologicallyTransitive {f : X → X}
    (htr : IsTopologicallyTransitive f) (hf : Continuous f) {D E : Set (X × X)}
    (hD : D ∈ 𝓤 X) (hE : E ∈ 𝓤 X) (x y : X) :
    ∃ n ≥ 1, (f^[n] '' SetRel.ball D x ∩ SetRel.ball E y).Nonempty := by
  by_cases hker : ∃ a b : X, (a, b) ∉ (𝓤 X).ker
  · rcases hker with ⟨a, b, hab⟩
    have hxq : ∃ q : X, (x, q) ∉ (𝓤 X).ker := by
      by_contra h_all
      push Not at h_all
      apply hab
      rw [Filter.mem_ker]
      intro U hU
      obtain ⟨V, hV, hVsymm, hVU⟩ := comp_symm_mem_uniformity_sets hU
      have hxa : (x, a) ∈ V := Filter.mem_ker.mp (h_all a) V hV
      have hxb : (x, b) ∈ V := Filter.mem_ker.mp (h_all b) V hV
      exact hVU (SetRel.prodMk_mem_comp (SetRel.symm V hxa) hxb)
    rcases hxq with ⟨q, hxq_not⟩
    rw [Filter.mem_ker] at hxq_not
    push Not at hxq_not
    rcases hxq_not with ⟨U₀, hU₀, hxqU₀⟩
    obtain ⟨W, hW, hWsymm, hWcomp⟩ := comp_symm_mem_uniformity_sets (Filter.inter_mem hU₀ hD)
    have hWD : W ⊆ D := fun ⟨u, v⟩ huv ↦
      (hWcomp ⟨v, huv, refl_mem_uniformity hW⟩).2
    have hdisj_ball : Disjoint (SetRel.ball W x) (SetRel.ball W q) := by
      rw [Set.disjoint_left]
      intro z hzx hzq
      rw [SetRel.mem_ball] at hzx hzq
      exact hxqU₀ (hWcomp (SetRel.prodMk_mem_comp (SetRel.symm W hzx) hzq)).1
    let U' : Set X := interior (SetRel.ball W x)
    let Wq : Set X := interior (SetRel.ball W q)
    let V : Set X := interior (SetRel.ball E y)
    have hU'_ne : U'.Nonempty :=
      ⟨x, mem_interior_iff_mem_nhds.mpr (SetRel.ball_mem_nhds x hW)⟩
    have hWq_ne : Wq.Nonempty :=
      ⟨q, mem_interior_iff_mem_nhds.mpr (SetRel.ball_mem_nhds q hW)⟩
    have hV_ne : V.Nonempty :=
      ⟨y, mem_interior_iff_mem_nhds.mpr (SetRel.ball_mem_nhds y hE)⟩
    obtain ⟨k, _, ⟨w, hwWq, rfl⟩, hfkV⟩ :=
      isTopologicallyTransitive_iff.mp htr Wq V isOpen_interior hWq_ne isOpen_interior hV_ne
    let G : Set X := Wq ∩ f^[k] ⁻¹' V
    have hG_open : IsOpen G := isOpen_interior.inter (isOpen_interior.preimage (hf.iterate k))
    have hG_ne : G.Nonempty := ⟨w, hwWq, hfkV⟩
    have hdisj_UG : Disjoint U' G :=
      hdisj_ball.mono interior_subset (inter_subset_left.trans interior_subset)
    obtain ⟨m, _, ⟨u, huU', rfl⟩, hfmG⟩ :=
      isTopologicallyTransitive_iff.mp htr U' G isOpen_interior hU'_ne hG_open hG_ne
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      exact hdisj_UG.le_bot ⟨huU', hfmG⟩
    refine ⟨k + m, by omega, f^[k + m] u, ⟨u, SetRel.ball_mono hWD x (interior_subset huU'), rfl⟩,
      ?_⟩
    rw [Function.iterate_add_apply]
    exact interior_subset hfmG.2
  · push Not at hker
    refine ⟨1, le_rfl, f x, ⟨x, refl_mem_uniformity hD, rfl⟩, ?_⟩
    exact Filter.mem_ker.mp (hker (f x) y) E hE

end TransitivityEntourage

/-! ### 4. Uniform Chains, Concatenation, and Chain Reachability -/

section UniformChains

variable {X : Type*}

/-- A finite sequence `c : ℕ → X` is a `D`-chain of length `n` for `f : X → X` if
`(f (c i), c (i + 1)) ∈ D` for all `i < n`. -/
def IsUniformChain (f : X → X) (D : Set (X × X)) (n : ℕ) (c : ℕ → X) : Prop :=
  ∀ i < n, (f (c i), c (i + 1)) ∈ D

lemma isUniformChain_def (f : X → X) (D : Set (X × X)) (n : ℕ) (c : ℕ → X) :
    IsUniformChain f D n c = (∀ i < n, (f (c i), c (i + 1)) ∈ D) := rfl

@[simp, grind =]
lemma isUniformChain_iff {f : X → X} {D : Set (X × X)} {n : ℕ} {c : ℕ → X} :
    IsUniformChain f D n c ↔ ∀ i < n, (f (c i), c (i + 1)) ∈ D := Iff.rfl

/-- A `D`-chain of length `n` is equivalently a `D`-pseudo-orbit on `Set.Iio n`. -/
theorem isUniformChain_iff_isUniformPseudoOrbitOn_Iio {f : X → X} {D : Set (X × X)} {n : ℕ}
    {c : ℕ → X} :
    IsUniformChain f D n c ↔ IsUniformPseudoOrbitOn f D (Set.Iio n) c := Iff.rfl

/-- Monotonicity of `IsUniformChain` in the relation `D`. -/
theorem IsUniformChain.mono {f : X → X} {D₁ D₂ : Set (X × X)} {n : ℕ} {c : ℕ → X}
    (hc : IsUniformChain f D₁ n c) (hD : D₁ ⊆ D₂) : IsUniformChain f D₂ n c :=
  fun i hi ↦ hD (hc i hi)

/-- Concatenation of two sequences `c₁, c₂ : ℕ → X` at index `p`, taking values from `c₁` on
`{0, ..., p - 1}` and `c₂ (i - p)` for `i ≥ p`. -/
def chainAppend (p : ℕ) (c₁ c₂ : ℕ → X) (i : ℕ) : X :=
  if i < p then c₁ i else c₂ (i - p)

lemma chainAppend_def (p : ℕ) (c₁ c₂ : ℕ → X) (i : ℕ) :
    chainAppend p c₁ c₂ i = (if i < p then c₁ i else c₂ (i - p)) := rfl

@[simp, grind =]
lemma chainAppend_of_lt {p : ℕ} {c₁ c₂ : ℕ → X} {i : ℕ} (hi : i < p) :
    chainAppend p c₁ c₂ i = c₁ i := by simp [chainAppend_def, hi]

@[simp, grind =]
lemma chainAppend_add (p : ℕ) (c₁ c₂ : ℕ → X) (j : ℕ) :
    chainAppend p c₁ c₂ (p + j) = c₂ j := by
  have hnot : ¬ (p + j < p) := by omega
  simp [chainAppend_def, hnot]

/-- Evaluation of `chainAppend` at indices `i ≤ p` when `c₁ p = c₂ 0`. -/
theorem chainAppend_of_le {p : ℕ} {c₁ c₂ : ℕ → X} (hjoin : c₁ p = c₂ 0) {i : ℕ} (hi : i ≤ p) :
    chainAppend p c₁ c₂ i = c₁ i := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact chainAppend_of_lt hlt
  · simp [chainAppend_def, hjoin.symm]

/-- Concatenating a `D`-chain `c₁` of length `p` and a `D`-chain `c₂` of length `q` with matching
junction `c₁ p = c₂ 0` produces a `D`-chain `chainAppend p c₁ c₂` of length `p + q`. -/
theorem IsUniformChain.append {f : X → X} {D : Set (X × X)} {p q : ℕ} {c₁ c₂ : ℕ → X}
    (hc₁ : IsUniformChain f D p c₁) (hc₂ : IsUniformChain f D q c₂) (hjoin : c₁ p = c₂ 0) :
    IsUniformChain f D (p + q) (chainAppend p c₁ c₂) := by
  intro i hi
  by_cases hip : i < p
  · rw [chainAppend_of_lt hip, chainAppend_of_le hjoin (by omega)]
    exact hc₁ i hip
  · have h1 : chainAppend p c₁ c₂ i = c₂ (i - p) := by simp [chainAppend_def, hip]
    have h2 : chainAppend p c₁ c₂ (i + 1) = c₂ (i - p + 1) := by
      have hnot : ¬ (i + 1 < p) := by omega
      have hsub : i + 1 - p = i - p + 1 := by omega
      simp [chainAppend_def, hnot, hsub]
    rw [h1, h2]
    exact hc₂ (i - p) (by omega)

/-- Extending a positive-length cyclic `D`-chain (`0 < n` and `c n = c 0`) periodically modulo `n`
yields an infinite `D`-pseudo-orbit `fun i ↦ c (i % n)`. -/
theorem IsUniformChain.periodicPseudoOrbit {f : X → X} {D : Set (X × X)} {n : ℕ} {c : ℕ → X}
    (hc : IsUniformChain f D n c) (hn : 0 < n) (hloop : c n = c 0) :
    IsUniformPseudoOrbit f D (fun i ↦ c (i % n)) := by
  intro i
  dsimp only
  have hr : i % n < n := Nat.mod_lt i hn
  have hstep : c ((i + 1) % n) = c (i % n + 1) := by
    have hdiv : i + 1 = (i % n + 1) + n * (i / n) := by
      have := Nat.div_add_mod i n; omega
    rw [hdiv, Nat.add_mul_mod_self_left]
    have hle : i % n + 1 ≤ n := hr
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]
    · rw [heq, Nat.mod_self, hloop]
  rw [hstep]
  exact hc (i % n) hr

/-- Existence of a positive-length `D`-chain for `f : X → X` starting at `x` and ending at `y`. -/
def IsUniformChainFromTo (f : X → X) (D : Set (X × X)) (x y : X) : Prop :=
  ∃ (n : ℕ) (c : ℕ → X), 0 < n ∧ c 0 = x ∧ c n = y ∧ IsUniformChain f D n c

lemma isUniformChainFromTo_def (f : X → X) (D : Set (X × X)) (x y : X) :
    IsUniformChainFromTo f D x y =
      (∃ (n : ℕ) (c : ℕ → X), 0 < n ∧ c 0 = x ∧ c n = y ∧ IsUniformChain f D n c) := rfl

@[simp, grind =]
lemma isUniformChainFromTo_iff {f : X → X} {D : Set (X × X)} {x y : X} :
    IsUniformChainFromTo f D x y ↔
      ∃ (n : ℕ) (c : ℕ → X), 0 < n ∧ c 0 = x ∧ c n = y ∧ IsUniformChain f D n c := Iff.rfl

/-- Monotonicity of `IsUniformChainFromTo` in the relation `D`. -/
theorem IsUniformChainFromTo.mono {f : X → X} {D₁ D₂ : Set (X × X)} {x y : X}
    (h : IsUniformChainFromTo f D₁ x y) (hD : D₁ ⊆ D₂) : IsUniformChainFromTo f D₂ x y := by
  rcases h with ⟨n, c, hn, hc0, hcn, hc⟩
  exact ⟨n, c, hn, hc0, hcn, hc.mono hD⟩

/-- Transitivity of `IsUniformChainFromTo` via chain concatenation. -/
theorem IsUniformChainFromTo.trans {f : X → X} {D : Set (X × X)} {x y z : X}
    (hxy : IsUniformChainFromTo f D x y) (hyz : IsUniformChainFromTo f D y z) :
    IsUniformChainFromTo f D x z := by
  rcases hxy with ⟨p, c₁, hp, hc₁0, hc₁p, hc₁⟩
  rcases hyz with ⟨q, c₂, _, hc₂0, hc₂q, hc₂⟩
  have hjoin : c₁ p = c₂ 0 := hc₁p.trans hc₂0.symm
  refine ⟨p + q, chainAppend p c₁ c₂, Nat.add_pos_left hp q, ?_, ?_, hc₁.append hc₂ hjoin⟩
  · rw [chainAppend_of_lt hp, hc₁0]
  · rw [chainAppend_add, hc₂q]

/-- Existence of a positive-length `D`-chain for `f : X → X` from `x` to `y` whose vertices all
lie in `S ⊆ X`. -/
def IsUniformChainInFromTo (f : X → X) (D : Set (X × X)) (S : Set X) (x y : X) : Prop :=
  ∃ (n : ℕ) (c : ℕ → X), 0 < n ∧ c 0 = x ∧ c n = y ∧ (∀ i ≤ n, c i ∈ S) ∧ IsUniformChain f D n c

lemma isUniformChainInFromTo_def (f : X → X) (D : Set (X × X)) (S : Set X) (x y : X) :
    IsUniformChainInFromTo f D S x y =
      (∃ (n : ℕ) (c : ℕ → X),
        0 < n ∧ c 0 = x ∧ c n = y ∧ (∀ i ≤ n, c i ∈ S) ∧ IsUniformChain f D n c) := rfl

@[simp, grind =]
lemma isUniformChainInFromTo_iff {f : X → X} {D : Set (X × X)} {S : Set X} {x y : X} :
    IsUniformChainInFromTo f D S x y ↔
      ∃ (n : ℕ) (c : ℕ → X),
        0 < n ∧ c 0 = x ∧ c n = y ∧ (∀ i ≤ n, c i ∈ S) ∧ IsUniformChain f D n c := Iff.rfl

/-- Forgetting the subset constraint turns `IsUniformChainInFromTo` into `IsUniformChainFromTo`. -/
theorem IsUniformChainInFromTo.isUniformChainFromTo {f : X → X} {D : Set (X × X)} {S : Set X}
    {x y : X} (h : IsUniformChainInFromTo f D S x y) : IsUniformChainFromTo f D x y := by
  rcases h with ⟨n, c, hn, hc0, hcn, _, hc⟩
  exact ⟨n, c, hn, hc0, hcn, hc⟩

/-- Equivalence of `IsUniformChainInFromTo` on `Set.univ` with `IsUniformChainFromTo`. -/
theorem isUniformChainInFromTo_univ_iff {f : X → X} {D : Set (X × X)} {x y : X} :
    IsUniformChainInFromTo f D Set.univ x y ↔ IsUniformChainFromTo f D x y := by simp

/-- Monotonicity of `IsUniformChainInFromTo` in both `D` and `S`. -/
theorem IsUniformChainInFromTo.mono {f : X → X} {D₁ D₂ : Set (X × X)} {S₁ S₂ : Set X} {x y : X}
    (h : IsUniformChainInFromTo f D₁ S₁ x y) (hD : D₁ ⊆ D₂) (hS : S₁ ⊆ S₂) :
    IsUniformChainInFromTo f D₂ S₂ x y := by
  rcases h with ⟨n, c, hn, hc0, hcn, hcS, hc⟩
  exact ⟨n, c, hn, hc0, hcn, fun i hi ↦ hS (hcS i hi), hc.mono hD⟩

/-- Transitivity of `IsUniformChainInFromTo` via chain concatenation inside `S`. -/
theorem IsUniformChainInFromTo.trans {f : X → X} {D : Set (X × X)} {S : Set X} {x y z : X}
    (hxy : IsUniformChainInFromTo f D S x y) (hyz : IsUniformChainInFromTo f D S y z) :
    IsUniformChainInFromTo f D S x z := by
  rcases hxy with ⟨p, c₁, hp, hc₁0, hc₁p, hc₁S, hc₁⟩
  rcases hyz with ⟨q, c₂, _, hc₂0, hc₂q, hc₂S, hc₂⟩
  have hjoin : c₁ p = c₂ 0 := hc₁p.trans hc₂0.symm
  refine ⟨p + q, chainAppend p c₁ c₂, Nat.add_pos_left hp q, ?_, ?_, ?_, hc₁.append hc₂ hjoin⟩
  · rw [chainAppend_of_lt hp, hc₁0]
  · rw [chainAppend_add, hc₂q]
  · intro i hi
    by_cases hip : i ≤ p
    · rw [chainAppend_of_le hjoin hip]
      exact hc₁S i hip
    · have heq : i = p + (i - p) := by omega
      rw [heq, chainAppend_add]
      exact hc₂S (i - p) (by omega)

end UniformChains

/-! ### 5. Chain Recurrence and Proposition 2.4 (`Ω(f) = CR(f)`) -/

section ChainRecurrenceAndProposition24

variable {X : Type*} [UniformSpace X]

/-- A self-map `f : X → X` on a uniform space is topologically chain transitive if for every
`x, y : X` and every entourage `D ∈ 𝓤 X`, there exists a positive-length `D`-chain from `x` to `y`.
-/
def IsChainTransitiveUniform (f : X → X) : Prop :=
  ∀ x y : X, ∀ D ∈ 𝓤 X, IsUniformChainFromTo f D x y

lemma isChainTransitiveUniform_def (f : X → X) :
    IsChainTransitiveUniform f = (∀ x y : X, ∀ D ∈ 𝓤 X, IsUniformChainFromTo f D x y) := rfl

@[simp, grind =]
lemma isChainTransitiveUniform_iff {f : X → X} :
    IsChainTransitiveUniform f ↔ ∀ x y : X, ∀ D ∈ 𝓤 X, IsUniformChainFromTo f D x y := Iff.rfl

/-- A self-map `f : X → X` on a uniform space is topologically chain mixing if for every
`x, y : X` and every entourage `D ∈ 𝓤 X`, there exists `N ≥ 1` such that for every `n ≥ N` there is
a `D`-chain of length `n` from `x` to `y`. -/
def IsChainMixingUniform (f : X → X) : Prop :=
  ∀ x y : X, ∀ D ∈ 𝓤 X, ∃ N ≥ 1, ∀ n ≥ N, ∃ c : ℕ → X,
    c 0 = x ∧ c n = y ∧ IsUniformChain f D n c

lemma isChainMixingUniform_def (f : X → X) :
    IsChainMixingUniform f =
      (∀ x y : X, ∀ D ∈ 𝓤 X, ∃ N ≥ 1, ∀ n ≥ N, ∃ c : ℕ → X,
        c 0 = x ∧ c n = y ∧ IsUniformChain f D n c) := rfl

@[simp, grind =]
lemma isChainMixingUniform_iff {f : X → X} :
    IsChainMixingUniform f ↔
      ∀ x y : X, ∀ D ∈ 𝓤 X, ∃ N ≥ 1, ∀ n ≥ N, ∃ c : ℕ → X,
        c 0 = x ∧ c n = y ∧ IsUniformChain f D n c := Iff.rfl

/-- Every topologically chain-mixing map is topologically chain transitive. -/
theorem IsChainMixingUniform.isChainTransitiveUniform {f : X → X} (h : IsChainMixingUniform f) :
    IsChainTransitiveUniform f := by
  intro x y D hD
  obtain ⟨N, hN1, hN⟩ := h x y D hD
  obtain ⟨c, hc0, hcN, hc⟩ := hN N le_rfl
  exact ⟨N, c, hN1, hc0, hcN, hc⟩

/-- Characterization of `Dynamics.IsChainRecurrentPt` in terms of `IsUniformChainFromTo`. -/
theorem isChainRecurrentPt_iff_forall_isUniformChainFromTo {f : X → X} {x : X} :
    IsChainRecurrentPt f x ↔ ∀ D ∈ 𝓤 X, IsUniformChainFromTo f D x x := by
  rw [isChainRecurrentPt_iff]
  constructor
  · intro h D hD
    obtain ⟨n, hn1, s, hs0, hsn, hs⟩ := h D hD
    classical
    refine ⟨n, fun k ↦ if hk : k ≤ n then s ⟨k, Nat.lt_succ_of_le hk⟩ else x, hn1, ?_, ?_,
      fun i hi ↦ ?_⟩
    · simp only [Nat.zero_le, ↓reduceDIte]
      exact hs0
    · simp only [le_rfl, ↓reduceDIte]
      exact hsn
    · have hi0 : i ≤ n := Nat.le_of_lt hi
      have hi1 : i + 1 ≤ n := hi
      simp only [hi0, hi1, ↓reduceDIte]
      exact hs ⟨i, hi⟩
  · intro h E hE
    obtain ⟨n, c, hn, hc0, hcn, hc⟩ := h E hE
    exact ⟨n, hn, fun i ↦ c i.1, hc0, hcn, fun i ↦ hc i.1 i.2⟩

/-- Every point of a topologically chain-transitive map is chain recurrent. -/
theorem IsChainTransitiveUniform.chainRecurrentSet_eq_univ {f : X → X}
    (h : IsChainTransitiveUniform f) : chainRecurrentSet f = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    mem_chainRecurrentSet_iff.mpr
      (isChainRecurrentPt_iff_forall_isUniformChainFromTo.mpr fun D hD ↦ h x x D hD)

/-- On a uniform space, the chain-recurrent set of any continuous map `f : X → X` is
closed. -/
theorem isClosed_chainRecurrentSet_of_compactSpace {f : X → X}
    (hf : Continuous f) : IsClosed (chainRecurrentSet f) :=
  isClosed_chainRecurrentSet hf

/-- Under a uniformly continuous map `f : X → X`, the image `f x` of a chain-recurrent point `x`
is chain recurrent. -/
theorem isChainRecurrentPt_map {f : X → X} (hf : UniformContinuous f) {x : X}
    (hx : IsChainRecurrentPt f x) : IsChainRecurrentPt f (f x) := by
  rw [isChainRecurrentPt_iff_forall_isUniformChainFromTo] at hx ⊢
  intro D hD
  obtain ⟨n, c, hn, hc0, hcn, hc⟩ := hx (Prod.map f f ⁻¹' D) (hf hD)
  exact ⟨n, f ∘ c, hn, congrArg f hc0, congrArg f hcn, fun i hi ↦ hc i hi⟩

/-- The chain-recurrent set `Dynamics.chainRecurrentSet f` is forward invariant under any uniformly
continuous self-map `f : X → X`. -/
theorem mapsTo_chainRecurrentSet {f : X → X} (hf : UniformContinuous f) :
    Set.MapsTo f (chainRecurrentSet f) (chainRecurrentSet f) :=
  fun _ hx ↦ isChainRecurrentPt_map hf (mem_chainRecurrentSet_iff.mp hx)

/-- On a compact uniform space, the chain-recurrent set `Dynamics.chainRecurrentSet f` is forward
invariant under any continuous self-map `f : X → X`. -/
theorem mapsTo_chainRecurrentSet_of_compactSpace [CompactSpace X] {f : X → X}
    (hf : Continuous f) : Set.MapsTo f (chainRecurrentSet f) (chainRecurrentSet f) :=
  mapsTo_chainRecurrentSet (CompactSpace.uniformContinuous_of_continuous hf)

/-- On a uniform space, the nonwandering set of any continuous map `f : X → X` is contained
in the chain-recurrent set: `Ω(f) ⊆ CR(f)`. -/
theorem nonwanderingSet_subset_chainRecurrentSet_of_compactSpace {f : X → X}
    (hf : Continuous f) : nonwanderingSet f ⊆ chainRecurrentSet f :=
  nonwanderingSet_subset_chainRecurrentSet hf

/-- If `f : X → X` has topological shadowing on a uniform space, then every chain-recurrent point
of `f` is nonwandering. -/
theorem isNonwanderingPt_of_isChainRecurrentPt_of_hasUniformShadowing {f : X → X}
    (hsh : HasUniformShadowing f) {x : X} (hx : IsChainRecurrentPt f x) :
    IsNonwanderingPt f x := by
  rw [isNonwanderingPt_iff]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := UniformSpace.mem_nhds_iff.mp hU
  obtain ⟨D, hD, hDsh⟩ := hsh E hE
  obtain ⟨n, c, hn, hc0, hcn, hc⟩ :=
    (isChainRecurrentPt_iff_forall_isUniformChainFromTo.mp hx) D hD
  obtain ⟨z, hz⟩ := hDsh (fun i ↦ c (i % n)) (hc.periodicPseudoOrbit hn (hcn.trans hc0.symm))
  have hz0 : z ∈ SetRel.ball E x := by
    simpa only [SetRel.mem_ball, Function.iterate_zero_apply, Nat.zero_mod, hc0] using hz 0
  have hzn : f^[n] z ∈ SetRel.ball E x := by
    simpa only [SetRel.mem_ball, Nat.mod_self, hc0] using hz n
  exact ⟨n, hn, z, hEU hz0, hEU hzn⟩

/-- If `f : X → X` has topological shadowing on a uniform space, then `CR(f) ⊆ Ω(f)`. -/
theorem chainRecurrentSet_subset_nonwanderingSet_of_hasUniformShadowing {f : X → X}
    (hsh : HasUniformShadowing f) : chainRecurrentSet f ⊆ nonwanderingSet f :=
  fun _ hx ↦ mem_nonwanderingSet_iff.mpr
    (isNonwanderingPt_of_isChainRecurrentPt_of_hasUniformShadowing hsh
      (mem_chainRecurrentSet_iff.mp hx))

/-- For a uniformly continuous self-map `f : X → X` with topological shadowing on a uniform space,
the nonwandering set equals the chain-recurrent set: `Ω(f) = CR(f)`. -/
theorem nonwanderingSet_eq_chainRecurrentSet_of_uniformContinuous {f : X → X}
    (hf : UniformContinuous f) (hsh : HasUniformShadowing f) :
    nonwanderingSet f = chainRecurrentSet f :=
  Subset.antisymm (nonwanderingSet_subset_chainRecurrentSet hf.continuous)
    (chainRecurrentSet_subset_nonwanderingSet_of_hasUniformShadowing hsh)

/-- On a compact uniform space, if a continuous self-map `f : X → X` has the topological shadowing
property, then its nonwandering set coincides with its chain-recurrent set: `Ω(f) = CR(f)`. -/
theorem nonwanderingSet_eq_chainRecurrentSet_of_hasUniformShadowing [CompactSpace X] {f : X → X}
    (hf : Continuous f) (hsh : HasUniformShadowing f) :
    nonwanderingSet f = chainRecurrentSet f :=
  nonwanderingSet_eq_chainRecurrentSet_of_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous hf) hsh

end ChainRecurrenceAndProposition24

/-! ### 6. Topological Finite Shadowing (Lemma 3.12) -/

section FiniteShadowing

variable {X : Type*} [UniformSpace X]

/-- A self-map `f : X → X` on a uniform space has topological finite shadowing if for every
entourage `E ∈ 𝓤 X` there exists an entourage `D ∈ 𝓤 X` such that every finite `D`-chain of any
length `n : ℕ` is `E`-shadowed on `{0, ..., n}` by some point `y : X`. -/
def HasUniformFiniteShadowing (f : X → X) : Prop :=
  ∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ (n : ℕ) (c : ℕ → X),
    IsUniformChain f D n c → ∃ y : X, ∀ i ≤ n, (f^[i] y, c i) ∈ E

lemma hasUniformFiniteShadowing_def (f : X → X) :
    HasUniformFiniteShadowing f =
      (∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ (n : ℕ) (c : ℕ → X),
        IsUniformChain f D n c → ∃ y : X, ∀ i ≤ n, (f^[i] y, c i) ∈ E) := rfl

@[simp, grind =]
lemma hasUniformFiniteShadowing_iff {f : X → X} :
    HasUniformFiniteShadowing f ↔
      ∀ E ∈ 𝓤 X, ∃ D ∈ 𝓤 X, ∀ (n : ℕ) (c : ℕ → X),
        IsUniformChain f D n c → ∃ y : X, ∀ i ≤ n, (f^[i] y, c i) ∈ E := Iff.rfl

/-- Topological shadowing implies topological finite shadowing on any uniform space, by extending
each finite `D`-chain beyond index `n` along the exact forward orbit of `c n`. -/
theorem HasUniformShadowing.hasUniformFiniteShadowing {f : X → X} (hsh : HasUniformShadowing f) :
    HasUniformFiniteShadowing f := by
  intro E hE
  obtain ⟨D, hD, hDsh⟩ := hsh E hE
  refine ⟨D, hD, fun n c hc ↦ ?_⟩
  let x : ℕ → X := fun i ↦ if i ≤ n then c i else f^[i - n] (c n)
  have hx : IsUniformPseudoOrbit f D x := by
    intro i
    by_cases hi : i < n
    · have hi1 : i + 1 ≤ n := hi
      have hi0 : i ≤ n := Nat.le_of_lt hi
      simpa only [x, hi0, hi1, ↓reduceIte] using hc i hi
    · by_cases heq : i = n
      · subst heq
        have hnot : ¬ (i + 1 ≤ i) := by omega
        simpa only [x, le_rfl, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Function.iterate_one]
          using refl_mem_uniformity hD
      · have hnot0 : ¬ (i ≤ n) := by omega
        have hnot1 : ¬ (i + 1 ≤ n) := by omega
        have hsub : i + 1 - n = (i - n) + 1 := by omega
        simpa only [x, hnot0, hnot1, ↓reduceIte, hsub, Function.iterate_succ_apply']
          using refl_mem_uniformity hD
  obtain ⟨y, hy⟩ := hDsh x hx
  exact ⟨y, fun i hi ↦ by simpa only [x, hi, ↓reduceIte] using hy i⟩

/-- On a compact uniform space, topological finite shadowing implies topological shadowing for any
continuous self-map `f : X → X`. -/
theorem HasUniformFiniteShadowing.hasUniformShadowing [CompactSpace X] {f : X → X}
    (hf : Continuous f) (hfin : HasUniformFiniteShadowing f) :
    HasUniformShadowing f := by
  intro E hE
  obtain ⟨E', hE'_mem, hE'_closed, hE'_sub⟩ := mem_uniformity_isClosed hE
  obtain ⟨D, hD, hDfin⟩ := hfin E' hE'_mem
  refine ⟨D, hD, fun x hx ↦ ?_⟩
  let F : ℕ → Set X := fun n ↦ ⋂ i ≤ n, {y : X | (f^[i] y, x i) ∈ E'}
  have hF_anti : ∀ n : ℕ, F (n + 1) ⊆ F n := by
    intro n y hy
    rw [mem_iInter₂] at hy ⊢
    exact fun i hi ↦ hy i (Nat.le_succ_of_le hi)
  have hF_ne : ∀ n : ℕ, (F n).Nonempty := by
    intro n
    obtain ⟨y, hy⟩ := hDfin n x (fun i _ ↦ hx i)
    exact ⟨y, mem_iInter₂.mpr hy⟩
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      hE'_closed.preimage ((hf.iterate i).prodMk continuous_const)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    hF_anti hF_ne (hF_closed 0).isCompact hF_closed
  refine ⟨y, fun i ↦ hE'_sub (mem_iInter₂.mp (mem_iInter.mp hy i) i le_rfl)⟩

/-- On a compact uniform space, topological finite shadowing and topological shadowing are
equivalent for any continuous self-map `f : X → X`. -/
theorem hasUniformFiniteShadowing_iff_hasUniformShadowing [CompactSpace X] {f : X → X}
    (hf : Continuous f) : HasUniformFiniteShadowing f ↔ HasUniformShadowing f :=
  ⟨fun h ↦ h.hasUniformShadowing hf, fun h ↦ h.hasUniformFiniteShadowing⟩

end FiniteShadowing

end

end Papers.arxiv_2507_03982
