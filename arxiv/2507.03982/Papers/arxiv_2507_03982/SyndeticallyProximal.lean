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

public import Mathlib.Topology.UniformSpace.OfCompactT2
public import Papers.arxiv_2507_03982.Families
public import Papers.arxiv_2507_03982.Preliminaries

namespace Setoid

@[expose] public section

def IsSaturated {α : Type*} (s : Setoid α) (U : Set α) : Prop :=
  ∀ ⦃x y : α⦄, s x y → x ∈ U → y ∈ U

lemma isSaturated_iff {α : Type*} {s : Setoid α} {U : Set α} :
    s.IsSaturated U ↔ ∀ x y : α, s x y → x ∈ U → y ∈ U :=
  Iff.rfl

def HasSaturatedOpenSeparation {α : Type*} [TopologicalSpace α] (s : Setoid α) : Prop :=
  ∀ ⦃x y : α⦄, ¬ s x y →
    ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ s.IsSaturated U ∧ s.IsSaturated V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint U V

lemma hasSaturatedOpenSeparation_iff {α : Type*} [TopologicalSpace α] {s : Setoid α} :
    s.HasSaturatedOpenSeparation ↔
      ∀ x y : α, ¬ s x y →
        ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ s.IsSaturated U ∧ s.IsSaturated V ∧
          x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  Iff.rfl

theorem HasSaturatedOpenSeparation.t2Space_quotient {α : Type*} [TopologicalSpace α]
    {s : Setoid α} (h : s.HasSaturatedOpenSeparation) : T2Space (Quotient s) := by
  refine ⟨fun {q₁ q₂} hne ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  have hxy : ¬ s x y := fun hrel ↦ hne (Quotient.sound hrel)
  obtain ⟨U, V, hUo, hVo, hUsat, hVsat, hxU, hyV, hUV⟩ := h hxy
  have hpreU : Quotient.mk s ⁻¹' (Quotient.mk s '' U) = U :=
    Set.Subset.antisymm
      (fun a ⟨b, hbU, hba⟩ ↦ hUsat (Quotient.eq.mp hba) hbU)
      (Set.subset_preimage_image _ _)
  have hpreV : Quotient.mk s ⁻¹' (Quotient.mk s '' V) = V :=
    Set.Subset.antisymm
      (fun a ⟨b, hbV, hba⟩ ↦ hVsat (Quotient.eq.mp hba) hbV)
      (Set.subset_preimage_image _ _)
  have hUo' : IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U)) := hpreU.symm ▸ hUo
  have hVo' : IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' V)) := hpreV.symm ▸ hVo
  refine ⟨Quotient.mk s '' U, Quotient.mk s '' V,
    isOpen_coinduced.mpr hUo', isOpen_coinduced.mpr hVo',
    ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
  refine Set.disjoint_left.mpr fun q ⟨u, huU, huq⟩ ⟨v, hvV, hvq⟩ ↦ ?_
  exact Set.disjoint_left.mp hUV (hUsat (Quotient.eq.mp (huq.trans hvq.symm)) huU) hvV

end

end Setoid

/-!
# Syndetically Proximal Relation and $(\mathcal{P}(\mathbb{N}), \mathcal{F}_{ps})$-Shadowing

This module formalizes the syndetically proximal relation on uniform dynamical systems, its thickly
syndetic characterization, the sufficient criterion via a unique singleton minimal subset, and the
density obstruction to topological $(\mathscr{P}(\mathbb{N}), \mathscr{F}_{ps})$-shadowing from
Shital H. Joshi and Ekta Shah, *Topological $(\mathscr{F}, \mathscr{G})$-shadowing property*
(`arXiv:2507.03982v1`):

1. **Syndetically proximal pairs, relation, and metric bridge** (Section 2.2 and Definition 4.1):
   uniform syndetically proximal pairs (`IsSyndeticallyProximal`), the syndetically proximal
   relation $\mathrm{SPR}(f)$ (`syndeticallyProximalRel`), globally syndetically proximal maps
   (`IsSyndeticallyProximalMap`), metric syndetically proximal pairs
   (`IsMetricSyndeticallyProximal`), and equivalence between the metric and uniform notions on
   pseudometric spaces (`isMetricSyndeticallyProximal_iff_isSyndeticallyProximal`).
2. **Thickly syndetic characterization** (Proposition 4.2):
   for uniformly continuous maps on uniform spaces—and in particular for continuous maps on compact
   uniform spaces—a pair $(x, y)$ belongs to $\mathrm{SPR}(f)$ if and only if
   $\{n \in \mathbb{N} \mid (f^n(x), f^n(y)) \in E\}$ is thickly syndetic for every entourage $E$
   (`isSyndeticallyProximal_iff_forall_isThicklySyndetic`,
   `mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic`).
3. **Minimal points and unique fixed-point minimal subset** (Section 2.4 L165 and Theorem 4.4):
   syndetic-return-time characterization of the minimal point locus
   $M(f) = \mathrm{UR}(f)$ (`mem_uniformlyRecurrentSet_iff_forall_isOpen_isSyndetic`), and the
   theorem that if a continuous self-map $f$ on a compact Hausdorff uniform space has a fixed point
   $c$ such that $\{c\}$ is the unique minimal subset of $(X, f)$—equivalently,
   $\mathrm{UR}(f) = \{c\}$ (`uniformlyRecurrentSet_eq_singleton_iff`)—then $f$ is syndetically
   proximal (`isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton`,
   `isSyndeticallyProximalMap_of_uniformlyRecurrentSet_eq_singleton`).
4. **Closed-invariant quotient collapse and obstruction to
   $(\mathcal{P}(\mathbb{N}), \mathcal{F}_{ps})$-shadowing** (Theorem 4.5):
   single-subset quotient equivalence relation (`collapseSetoid`), saturated open separation and
   Hausdorff quotient structure when collapsing a closed subset of a compact Hausdorff space
   (`hasSaturatedOpenSeparation_collapseSetoid`, `t2Space_quotient_collapseSetoid`), induced
   factor dynamics (`collapseMap`), and the theorem that if $\mathrm{UR}(f)$ is not dense in a
   compact Hausdorff uniform space $X$, then $f$ does not have topological
   $(\mathcal{P}(\mathbb{N}), \mathcal{F}_{ps})$-shadowing
   (`not_hasUniformFGShadowing_univ_piecewiseSyndetic_of_not_dense`,
   `not_hasMetricFGShadowing_univ_piecewiseSyndetic_of_not_dense`).
5. **Infinite compact Hausdorff witnesses**:
   the continuous surjective squaring map $t \mapsto t^2$ on $[0, 1]$ (`unitIntervalSqMap`) has
   $\Omega(t \mapsto t^2) = \mathrm{UR}(t \mapsto t^2) = \{0, 1\}$, witnessing Theorem 4.5
   (`not_hasUniformFGShadowing_unitIntervalSqMap`), while its quotient collapsing $\{0, 1\}$
   (`inducedUnitIntervalSqMap`) is an infinite compact Hausdorff uniform dynamical system with a
   continuous surjective map and a unique singleton minimal subset, witnessing Theorem 4.4
   (`isSyndeticallyProximalMap_inducedUnitIntervalSqMap`).

## Main declarations

- `IsSyndeticallyProximal`, `syndeticallyProximalRel`, `IsSyndeticallyProximalMap`,
  `IsMetricSyndeticallyProximal`, `isMetricSyndeticallyProximal_iff_isSyndeticallyProximal`:
  uniform and metric syndetical proximality and their equivalence on pseudometric spaces.
- `isSyndeticallyProximal_iff_forall_isThicklySyndetic`,
  `mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic`:
  thickly syndetic characterization of $\mathrm{SPR}(f)$.
- `mem_uniformlyRecurrentSet_iff_forall_isOpen_isSyndetic`,
  `uniformlyRecurrentSet_eq_singleton_iff`,
  `isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton`,
  `isSyndeticallyProximalMap_of_uniformlyRecurrentSet_eq_singleton`:
  minimal-point characterization and syndetical proximality from a unique fixed-point minimal
  subset.
- `collapseSetoid`, `hasSaturatedOpenSeparation_collapseSetoid`,
  `t2Space_quotient_collapseSetoid`, `collapseMap`,
  `not_hasUniformFGShadowing_univ_piecewiseSyndetic_of_not_dense`,
  `not_hasMetricFGShadowing_univ_piecewiseSyndetic_of_not_dense`:
  quotient collapse along a closed invariant subset and the non-density obstruction to
  $(\mathcal{P}(\mathbb{N}), \mathcal{F}_{ps})$-shadowing.
- `unitIntervalSqMap`, `not_dense_uniformlyRecurrentSet_unitIntervalSqMap`,
  `not_hasUniformFGShadowing_unitIntervalSqMap`, `inducedUnitIntervalSqMap`,
  `unique_isMinimalSubset_inducedUnitIntervalSqMap`,
  `isSyndeticallyProximalMap_inducedUnitIntervalSqMap`:
  concrete infinite compact Hausdorff witnesses on $[0, 1]$ and $[0, 1] / \{0, 1\}$.

## Source correspondence

Corresponds to `Draft_7.tex` (`arXiv:2507.03982v1`):
- Section 2.2 (L134–137): `IsMetricSyndeticallyProximal`,
  `isMetricSyndeticallyProximal_iff_isSyndeticallyProximal`.
- Section 2.4 (L165): `mem_uniformlyRecurrentSet_iff_forall_isOpen_isSyndetic`.
- Section 4, Definition 4.1 (L330–332): `IsSyndeticallyProximal`, `syndeticallyProximalRel`,
  `IsSyndeticallyProximalMap`.
- Section 4, Proposition 4.2 (`\label{L8}`, L335–344):
  `isSyndeticallyProximal_iff_forall_isThicklySyndetic`,
  `mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic_of_uniformContinuous`,
  `mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic`.
- Section 4, Theorem 4.4 (`\label{L11}`, L351–375): `uniformlyRecurrentSet_eq_singleton_iff`,
  `isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton`,
  `isSyndeticallyProximalMap_of_uniformlyRecurrentSet_eq_singleton`.
- Section 4, Theorem 4.5 (`\label{T3}`, L378–385): `collapseSetoid`,
  `hasSaturatedOpenSeparation_collapseSetoid`, `t2Space_quotient_collapseSetoid`, `collapseMap`,
  `not_hasUniformFGShadowing_univ_piecewiseSyndetic_of_not_dense`,
  `not_hasMetricFGShadowing_univ_piecewiseSyndetic_of_not_dense`.

## Formalization notes

- **Non-sequential neighborhood argument in Theorem 4.4 (`\label{L11}`, L362)**:
  Case (ii) of the source proof extracts a sequence $(f \times f)^{n_k}(x, y) \to (c, c)$ from
  $(c, c) \in \overline{O_{f \times f}(x, y)}$, which requires sequential limit-point extraction on
  general non-metrizable compact uniform spaces. Applying open-neighborhood intersection directly to
  $E^\circ \in \mathscr{U}$ at $(c, c)$ establishes
  $\bigcup_{n=1}^{\infty} (f \times f)^{-n}(E^\circ) = X \times X$ on arbitrary compact Hausdorff
  uniform spaces without countability assumptions.
- **Closure collapse and complement typo in the proof of Theorem 4.5 (`\label{T3}`, L382–384)**:
  In general $M(f)$ need not be closed in $X$, so the quotient $X / M(f)$ need not be Hausdorff;
  collapsing the closed invariant subset $K = \overline{M(f)} \neq X$ yields a compact Hausdorff
  quotient $Y = X / \overline{M(f)}$ to which Theorem 4.4 applies. In L384, Proposition 4.2 implies
  that $\{n \in \mathbb{N} \mid g^n(y) \in U\}$ (rather than $\{n \in \mathbb{N} \mid g^n(y) \notin
  U\}$) is thickly syndetic, and hence its complement $\{n \in \mathbb{N} \mid g^n(y) \notin U\}$ is
  not piecewise syndetic.
-/

namespace Papers.arxiv_2507_03982

@[expose] public section

open Filter Function Set TopologicalSpace Dynamics
open scoped Topology Uniformity SetRel

/-! ### 1. Syndetically Proximal Pairs, Relation, and Metric Bridge -/

section SyndeticallyProximalDefs

variable {X : Type*} [UniformSpace X]

/-- A pair of points `(x, y)` in a uniform space `X` is syndetically proximal under `f : X → X`
if for every entourage `E ∈ 𝓤 X`, the set `{n : ℕ | (f^[n] x, f^[n] y) ∈ E}` is syndetic. -/
def IsSyndeticallyProximal (f : X → X) (x y : X) : Prop :=
  ∀ E ∈ 𝓤 X, {n : ℕ | (f^[n] x, f^[n] y) ∈ E}.IsSyndetic

/-- Definitional equality for `IsSyndeticallyProximal`. -/
theorem isSyndeticallyProximal_def (f : X → X) (x y : X) :
    IsSyndeticallyProximal f x y =
      (∀ E ∈ 𝓤 X, {n : ℕ | (f^[n] x, f^[n] y) ∈ E}.IsSyndetic) :=
  rfl

@[simp, grind =]
theorem isSyndeticallyProximal_iff {f : X → X} {x y : X} :
    IsSyndeticallyProximal f x y ↔
      ∀ E ∈ 𝓤 X, {n : ℕ | (f^[n] x, f^[n] y) ∈ E}.IsSyndetic :=
  Iff.rfl

/-- Reflexivity of `IsSyndeticallyProximal`: every point is syndetically proximal to itself. -/
theorem IsSyndeticallyProximal.refl (f : X → X) (x : X) :
    IsSyndeticallyProximal f x x :=
  fun _ hE ↦ isThicklySyndetic_univ.isSyndetic.mono fun _ _ ↦ refl_mem_uniformity hE

/-- Symmetry of `IsSyndeticallyProximal`. -/
theorem IsSyndeticallyProximal.symm {f : X → X} {x y : X}
    (h : IsSyndeticallyProximal f x y) : IsSyndeticallyProximal f y x :=
  fun E hE ↦ (h (Prod.swap ⁻¹' E) (symm_le_uniformity hE)).mono fun _ hn ↦ hn

/-- Symmetry equivalence for `IsSyndeticallyProximal`. -/
theorem isSyndeticallyProximal_comm {f : X → X} {x y : X} :
    IsSyndeticallyProximal f x y ↔ IsSyndeticallyProximal f y x :=
  ⟨IsSyndeticallyProximal.symm, IsSyndeticallyProximal.symm⟩

/-- The syndetically proximal relation `SPR(f) = {p : X × X | IsSyndeticallyProximal f p.1 p.2}`
of a self-map `f : X → X` on a uniform space `X`. -/
def syndeticallyProximalRel (f : X → X) : Set (X × X) :=
  {p : X × X | IsSyndeticallyProximal f p.1 p.2}

/-- Definitional equality for `syndeticallyProximalRel`. -/
theorem syndeticallyProximalRel_def (f : X → X) :
    syndeticallyProximalRel f = {p : X × X | IsSyndeticallyProximal f p.1 p.2} :=
  rfl

@[simp, grind =]
theorem mem_syndeticallyProximalRel_iff {f : X → X} {p : X × X} :
    p ∈ syndeticallyProximalRel f ↔ IsSyndeticallyProximal f p.1 p.2 :=
  Iff.rfl

/-- The diagonal `SetRel.id` is contained in `syndeticallyProximalRel f`. -/
theorem id_subset_syndeticallyProximalRel (f : X → X) :
    SetRel.id ⊆ syndeticallyProximalRel f := by
  rintro ⟨x, y⟩ hxy
  rw [SetRel.mem_id] at hxy
  subst hxy
  exact IsSyndeticallyProximal.refl f x

/-- The relation `syndeticallyProximalRel f` is symmetric. -/
theorem isSymm_syndeticallyProximalRel (f : X → X) :
    SetRel.IsSymm (syndeticallyProximalRel f) :=
  ⟨fun _ _ h ↦ h.symm⟩

/-- A self-map `f : X → X` on a uniform space `X` is syndetically proximal if every pair of points
`(x, y)` in `X` is syndetically proximal under `f`. -/
def IsSyndeticallyProximalMap (f : X → X) : Prop :=
  ∀ x y : X, IsSyndeticallyProximal f x y

/-- Definitional equality for `IsSyndeticallyProximalMap`. -/
theorem isSyndeticallyProximalMap_def (f : X → X) :
    IsSyndeticallyProximalMap f = (∀ x y : X, IsSyndeticallyProximal f x y) :=
  rfl

@[simp, grind =]
theorem isSyndeticallyProximalMap_iff {f : X → X} :
    IsSyndeticallyProximalMap f ↔ ∀ x y : X, IsSyndeticallyProximal f x y :=
  Iff.rfl

/-- A self-map `f : X → X` is syndetically proximal if and only if its syndetically proximal
relation `syndeticallyProximalRel f` equals `Set.univ`. -/
theorem isSyndeticallyProximalMap_iff_syndeticallyProximalRel_eq_univ {f : X → X} :
    IsSyndeticallyProximalMap f ↔ syndeticallyProximalRel f = Set.univ := by
  simp [Set.eq_univ_iff_forall, Prod.forall]

end SyndeticallyProximalDefs

section MetricBridge

variable {X : Type*} [PseudoMetricSpace X]

/-- A pair of points `(x, y)` in a pseudometric space `X` is metric syndetically proximal under
`f : X → X` if for every `ε > 0`, the set `{n : ℕ | dist (f^[n] x) (f^[n] y) < ε}` is syndetic. -/
def IsMetricSyndeticallyProximal (f : X → X) (x y : X) : Prop :=
  ∀ ε > 0, {n : ℕ | dist (f^[n] x) (f^[n] y) < ε}.IsSyndetic

/-- Definitional equality for `IsMetricSyndeticallyProximal`. -/
theorem isMetricSyndeticallyProximal_def (f : X → X) (x y : X) :
    IsMetricSyndeticallyProximal f x y =
      (∀ ε > 0, {n : ℕ | dist (f^[n] x) (f^[n] y) < ε}.IsSyndetic) :=
  rfl

@[simp, grind =]
theorem isMetricSyndeticallyProximal_iff {f : X → X} {x y : X} :
    IsMetricSyndeticallyProximal f x y ↔
      ∀ ε > 0, {n : ℕ | dist (f^[n] x) (f^[n] y) < ε}.IsSyndetic :=
  Iff.rfl

/-- On any pseudometric space, metric syndetical proximality coincides with uniform syndetical
proximality for the induced metric uniformity. -/
theorem isMetricSyndeticallyProximal_iff_isSyndeticallyProximal {f : X → X} {x y : X} :
    IsMetricSyndeticallyProximal f x y ↔ IsSyndeticallyProximal f x y := by
  rw [isMetricSyndeticallyProximal_iff, isSyndeticallyProximal_iff]
  constructor
  · intro hm E hE
    obtain ⟨ε, hε, hεE⟩ := Metric.mem_uniformity_dist.mp hE
    exact (hm ε hε).mono fun _ hn ↦ hεE hn
  · intro hu ε hε
    exact hu {p : X × X | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε)

end MetricBridge

/-! ### 2. Thickly Syndetic Characterization of Syndetically Proximal Pairs -/

section ThicklySyndeticCharacterization

private lemma uniformContinuous_iterate {X : Type*} [UniformSpace X] {f : X → X}
    (hf : UniformContinuous f) (j : ℕ) : UniformContinuous (f^[j]) := by
  induction j with
  | zero => simpa using uniformContinuous_id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact hf.comp ih

/-- For a uniformly continuous self-map `f : X → X` on a uniform space `X`, a pair `(x, y)` is
syndetically proximal if and only if `{n : ℕ | (f^[n] x, f^[n] y) ∈ E}` is thickly syndetic for
every entourage `E ∈ 𝓤 X`. -/
theorem isSyndeticallyProximal_iff_forall_isThicklySyndetic {X : Type*} [UniformSpace X]
    {f : X → X} (hf : UniformContinuous f) {x y : X} :
    IsSyndeticallyProximal f x y ↔
      ∀ E ∈ 𝓤 X, IsThicklySyndetic {n : ℕ | (f^[n] x, f^[n] y) ∈ E} := by
  rw [isSyndeticallyProximal_iff]
  refine ⟨fun hsp E hE ↦ isThicklySyndetic_iff.mpr fun k ↦ ?_,
    fun hts E hE ↦ (hts E hE).isSyndetic⟩
  let D : Set (X × X) :=
    ⋂ j ∈ Finset.range k, (fun p : X × X ↦ (f^[j] p.1, f^[j] p.2)) ⁻¹' E
  have hD : D ∈ 𝓤 X :=
    (Filter.biInter_finset_mem (Finset.range k)).mpr fun j _ ↦
      (uniformContinuous_iterate hf j) hE
  refine (hsp D hD).mono fun n hn j hj ↦ ?_
  have hmem := Set.mem_iInter₂.mp hn j (Finset.mem_range.mpr hj)
  rw [Set.mem_ofPred_eq, Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply]
  exact hmem

/-- Membership in `syndeticallyProximalRel f` for a uniformly continuous self-map `f` is
equivalent to thick syndeticity of `{n : ℕ | (f^[n] x, f^[n] y) ∈ E}` for every `E ∈ 𝓤 X`. -/
theorem mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic_of_uniformContinuous
    {X : Type*} [UniformSpace X] {f : X → X} (hf : UniformContinuous f) {x y : X} :
    (x, y) ∈ syndeticallyProximalRel f ↔
      ∀ E ∈ 𝓤 X, IsThicklySyndetic {n : ℕ | (f^[n] x, f^[n] y) ∈ E} := by
  rw [mem_syndeticallyProximalRel_iff]
  exact isSyndeticallyProximal_iff_forall_isThicklySyndetic hf

/-- On a compact uniform space `X`, for any continuous self-map `f : X → X`, `(x, y)` belongs to
`syndeticallyProximalRel f` if and only if `{n : ℕ | (f^[n] x, f^[n] y) ∈ E}` is thickly
syndetic for every entourage `E ∈ 𝓤 X`. -/
theorem mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic {X : Type*} [UniformSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) {x y : X} :
    (x, y) ∈ syndeticallyProximalRel f ↔
      ∀ E ∈ 𝓤 X, IsThicklySyndetic {n : ℕ | (f^[n] x, f^[n] y) ∈ E} :=
  mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic_of_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous hf)

end ThicklySyndeticCharacterization

/-! ### 3. Unique Singleton Minimal Subset Implies Syndetical Proximality -/

section UniqueMinimalSingleton

/-- Characterization of the minimal (uniformly recurrent) point locus
`M(f) = Dynamics.uniformlyRecurrentSet f` in terms of syndeticity of return-time sets
`N_f(x, U) = {n : ℕ | f^[n] x ∈ U}` for open neighborhoods `U` of `x`. -/
theorem mem_uniformlyRecurrentSet_iff_forall_isOpen_isSyndetic {X : Type*} [TopologicalSpace X]
    {f : X → X} {x : X} :
    x ∈ uniformlyRecurrentSet f ↔
      ∀ U : Set X, IsOpen U → x ∈ U → {n : ℕ | f^[n] x ∈ U}.IsSyndetic := by
  rw [mem_uniformlyRecurrentSet_iff, isUniformlyRecurrentPt_iff_isOpen]
  refine forall₃_congr fun U _ _ ↦ ?_
  rw [returnTimes_def, isSyndetic_iff_isAddSyndeticSet]

/-- In a `T₁` topological space, the singleton `{c}` of any fixed point `c` of `f : X → X` is a
minimal closed forward-invariant subset for `f`. -/
theorem isMinimalSubset_singleton_of_isFixedPt {X : Type*} [TopologicalSpace X] [T1Space X]
    {f : X → X} {c : X} (hfix : Function.IsFixedPt f c) :
    IsMinimalSubset f {c} := by
  refine isMinimalSubset_iff.mpr ⟨Set.singleton_nonempty c, isClosed_singleton, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff]
    exact hfix
  · intro K hK hKne _ _
    refine Subset.antisymm hK ?_
    obtain ⟨x, hx⟩ := hKne
    rw [← Set.mem_singleton_iff.mp (hK hx)]
    exact Set.singleton_subset_iff.mpr hx

/-- On a compact Hausdorff space `X`, for any continuous self-map `f : X → X` and `c : X`, the
uniformly recurrent locus `Dynamics.uniformlyRecurrentSet f` equals `{c}` if and only if `c` is a
fixed point of `f` and `{c}` is the unique minimal subset of `(X, f)`. -/
theorem uniformlyRecurrentSet_eq_singleton_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {f : X → X} (hf : Continuous f) {c : X} :
    uniformlyRecurrentSet f = {c} ↔
      Function.IsFixedPt f c ∧ ∀ M : Set X, IsMinimalSubset f M → M = {c} := by
  constructor
  · intro hM
    have hc_mem : c ∈ uniformlyRecurrentSet f := hM.symm ▸ Set.mem_singleton c
    have hfc_mem : f c ∈ uniformlyRecurrentSet f := mapsTo_uniformlyRecurrentSet hf hc_mem
    rw [hM, Set.mem_singleton_iff] at hfc_mem
    refine ⟨hfc_mem, fun M hM_min ↦ ?_⟩
    have hsub : M ⊆ {c} := by
      intro x hx
      have hx_ur : x ∈ uniformlyRecurrentSet f := mem_uniformlyRecurrentSet_iff.mpr
        (hM_min.isUniformlyRecurrentPt_of_isCompact hf hM_min.isClosed.isCompact hx)
      rwa [hM] at hx_ur
    obtain ⟨x₀, hx₀⟩ := hM_min.nonempty
    refine Subset.antisymm hsub ?_
    rw [← Set.mem_singleton_iff.mp (hsub hx₀)]
    exact Set.singleton_subset_iff.mpr hx₀
  · rintro ⟨hfix, huniq⟩
    ext x
    rw [mem_uniformlyRecurrentSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hmin := hx.isMinimalSubset_closure_orbit hf
      have heq := huniq _ hmin
      have hx_mem : x ∈ closure (Set.range fun n : ℕ ↦ f^[n] x) := subset_closure ⟨0, rfl⟩
      rwa [heq, Set.mem_singleton_iff] at hx_mem
    · rintro rfl
      exact isUniformlyRecurrentPt_of_isPeriodicPt Nat.one_pos hfix

private lemma prodMap_iterate {X : Type*} (f : X → X) (m : ℕ) (p : X × X) :
    (Prod.map f f)^[m] p = (f^[m] p.1, f^[m] p.2) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

private lemma mem_isMinimalSubset_prodMap_of_unique_singleton {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {f : X → X} {c : X} (hfix : Function.IsFixedPt f c)
    (huniq : ∀ M : Set X, IsMinimalSubset f M → M = {c}) {K : Set (X × X)}
    (hK : IsMinimalSubset (Prod.map f f) K) :
    (c, c) ∈ K := by
  let P₁ : Set X := Prod.fst '' K
  have hP₁_ne : P₁.Nonempty := hK.nonempty.image Prod.fst
  have hP₁_cpt : IsCompact P₁ := hK.isClosed.isCompact.image continuous_fst
  have hP₁_inv : Set.MapsTo f P₁ P₁ := by
    rintro _ ⟨p, hpK, rfl⟩
    exact ⟨Prod.map f f p, hK.mapsTo hpK, rfl⟩
  obtain ⟨M₁, hM₁P₁, hM₁⟩ := exists_isMinimalSubset_of_isCompact hP₁_cpt hP₁_ne hP₁_inv
  have hcP₁ : c ∈ P₁ := hM₁P₁ ((huniq M₁ hM₁).symm ▸ Set.mem_singleton c)
  obtain ⟨p, hpK, hpc⟩ := hcP₁
  let S : Set X := {y : X | (c, y) ∈ K}
  have hS_ne : S.Nonempty :=
    ⟨p.2, by simpa only [S, Set.mem_ofPred_eq, ← hpc, Prod.mk.eta] using hpK⟩
  have hS_cl : IsClosed S := hK.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hS_inv : Set.MapsTo f S S := fun y hyS ↦ by
    simpa only [S, Set.mem_ofPred_eq, Prod.map_apply, hfix.eq] using hK.mapsTo hyS
  obtain ⟨M₂, hM₂S, hM₂⟩ := exists_isMinimalSubset_of_isCompact hS_cl.isCompact hS_ne hS_inv
  exact hM₂S ((huniq M₂ hM₂).symm ▸ Set.mem_singleton c)

/-- On a compact Hausdorff uniform space `X`, if a continuous self-map `f : X → X` has a fixed
point `c` such that `{c}` is the unique minimal subset of `(X, f)`, then `f` is syndetically
proximal. -/
theorem isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton {X : Type*}
    [UniformSpace X] [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f) {c : X}
    (hfix : Function.IsFixedPt f c) (huniq : ∀ M : Set X, IsMinimalSubset f M → M = {c}) :
    IsSyndeticallyProximalMap f := by
  rw [isSyndeticallyProximalMap_iff]
  intro x y
  rw [isSyndeticallyProximal_iff]
  intro E hE
  let U : Set (X × X) := interior E
  have hU_open : IsOpen U := isOpen_interior
  have hU_mem : U ∈ 𝓤 X := interior_mem_uniformity hE
  have hccU : (c, c) ∈ U := refl_mem_uniformity hU_mem
  let F : X × X → X × X := Prod.map f f
  have hF : Continuous F := hf.prodMap hf
  have hcover : (Set.univ : Set (X × X)) ⊆ ⋃ m : ℕ, F^[m + 1] ⁻¹' U := by
    intro p _
    let K₀ : Set (X × X) := closure (Set.range fun m : ℕ ↦ F^[m + 1] p)
    have hK₀_ne : K₀.Nonempty := ⟨F p, subset_closure ⟨0, rfl⟩⟩
    have hK₀_cpt : IsCompact K₀ := isClosed_closure.isCompact
    have hK₀_inv : Set.MapsTo F K₀ K₀ := by
      refine MapsTo.closure (fun _ ↦ ?_) hF
      rintro ⟨m, rfl⟩
      exact ⟨m + 1, Function.iterate_succ_apply' F (m + 1) p⟩
    obtain ⟨K, hKK₀, hK_min⟩ := exists_isMinimalSubset_of_isCompact hK₀_cpt hK₀_ne hK₀_inv
    have hccK₀ : (c, c) ∈ K₀ :=
      hKK₀ (mem_isMinimalSubset_prodMap_of_unique_singleton hfix huniq hK_min)
    obtain ⟨_, ⟨hqU, ⟨m, rfl⟩⟩⟩ := mem_closure_iff.mp hccK₀ U hU_open hccU
    exact Set.mem_iUnion.mpr ⟨m, hqU⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun m : ℕ ↦ F^[m + 1] ⁻¹' U)
    (fun m ↦ hU_open.preimage (hF.iterate (m + 1))) hcover
  rw [Set.isSyndetic_iff_exists_forall_mem_Ico]
  refine ⟨S.sup (fun m ↦ m + 1) + 1, by omega, fun a ↦ ?_⟩
  obtain ⟨m, hmS, hmemU⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (f^[a] x, f^[a] y)))
  have hm_le : m + 1 ≤ S.sup (fun m ↦ m + 1) := Finset.le_sup (f := fun m ↦ m + 1) hmS
  refine ⟨a + (m + 1), ?_, by omega, by omega⟩
  rw [Set.mem_ofPred_eq, Nat.add_comm a (m + 1), Function.iterate_add_apply f (m + 1) a x,
    Function.iterate_add_apply f (m + 1) a y]
  have hprod : F^[m + 1] (f^[a] x, f^[a] y) ∈ U := hmemU
  rw [prodMap_iterate] at hprod
  exact interior_subset hprod

/-- On a compact Hausdorff uniform space `X`, if `Dynamics.uniformlyRecurrentSet f = {c}` for a
continuous self-map `f : X → X`, then `f` is syndetically proximal. -/
theorem isSyndeticallyProximalMap_of_uniformlyRecurrentSet_eq_singleton {X : Type*}
    [UniformSpace X] [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f) {c : X}
    (hM : uniformlyRecurrentSet f = {c}) :
    IsSyndeticallyProximalMap f := by
  obtain ⟨hfix, huniq⟩ := (uniformlyRecurrentSet_eq_singleton_iff hf).mp hM
  exact isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton hf hfix huniq

end UniqueMinimalSingleton

/-! ### 4. Quotient Collapse and $(\mathcal{P}(\mathbb{N}), \mathcal{F}_{ps})$-Shadowing -/

section CollapseQuotient

/-- Equivalence relation on `X` collapsing all points of `K ⊆ X` into a single equivalence class
while keeping every point outside `K` in its singleton class. -/
def collapseSetoid {X : Type*} (K : Set X) : Setoid X where
  r x y := x = y ∨ x ∈ K ∧ y ∈ K
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun hxy ↦ Or.inl hxy.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩,
     fun h₁ h₂ ↦ h₁.elim (fun hxy ↦ hxy ▸ h₂) fun ⟨hx, _⟩ ↦
       h₂.elim (fun hyz ↦ hyz ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩

/-- Definitional equality for `collapseSetoid`. -/
theorem collapseSetoid_def {X : Type*} (K : Set X) :
    collapseSetoid K =
      ⟨fun x y ↦ x = y ∨ x ∈ K ∧ y ∈ K,
        ⟨fun _ ↦ Or.inl rfl,
         fun h ↦ h.elim (fun hxy ↦ Or.inl hxy.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩,
         fun h₁ h₂ ↦ h₁.elim (fun hxy ↦ hxy ▸ h₂) fun ⟨hx, _⟩ ↦
           h₂.elim (fun hyz ↦ hyz ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩⟩ :=
  rfl

@[simp]
theorem collapseSetoid_rel_iff {X : Type*} {K : Set X} {x y : X} :
    collapseSetoid K x y ↔ x = y ∨ x ∈ K ∧ y ∈ K :=
  Iff.rfl

/-- Every superset `U` of `K` is saturated with respect to `collapseSetoid K`. -/
theorem isSaturated_collapseSetoid_of_subset {X : Type*} {K U : Set X} (hKU : K ⊆ U) :
    (collapseSetoid K).IsSaturated U :=
  Setoid.isSaturated_iff.mpr fun _ _ hxy hx ↦
    (collapseSetoid_rel_iff.mp hxy).elim (fun e ↦ e ▸ hx) fun ⟨_, hyK⟩ ↦ hKU hyK

/-- Every subset `U` disjoint from `K` is saturated with respect to `collapseSetoid K`. -/
theorem isSaturated_collapseSetoid_of_disjoint {X : Type*} {K U : Set X} (hd : Disjoint U K) :
    (collapseSetoid K).IsSaturated U :=
  Setoid.isSaturated_iff.mpr fun _ _ hxy hx ↦
    (collapseSetoid_rel_iff.mp hxy).elim (fun e ↦ e ▸ hx) fun ⟨hxK, _⟩ ↦
      (Set.disjoint_left.mp hd hx hxK).elim

/-- On a compact Hausdorff space `X`, collapsing any closed subset `K ⊆ X` via
`collapseSetoid K` satisfies `Setoid.HasSaturatedOpenSeparation`. -/
theorem hasSaturatedOpenSeparation_collapseSetoid {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {K : Set X} (hK : IsClosed K) :
    (collapseSetoid K).HasSaturatedOpenSeparation := by
  rw [Setoid.hasSaturatedOpenSeparation_iff]
  intro x y hxy
  rw [collapseSetoid_rel_iff] at hxy
  push Not at hxy
  obtain ⟨hne, hnotK⟩ := hxy
  by_cases hxK : x ∈ K
  · have hyK : y ∉ K := hnotK hxK
    obtain ⟨U, V, hUo, hVo, hKU, hyV, hd⟩ :=
      normal_separation hK isClosed_singleton (Set.disjoint_singleton_right.mpr hyK)
    exact ⟨U, V, hUo, hVo, isSaturated_collapseSetoid_of_subset hKU,
      isSaturated_collapseSetoid_of_disjoint (hd.symm.mono_right hKU),
      hKU hxK, hyV (Set.mem_singleton y), hd⟩
  · by_cases hyK : y ∈ K
    · obtain ⟨U, V, hUo, hVo, hxU, hKV, hd⟩ :=
        normal_separation isClosed_singleton hK (Set.disjoint_singleton_left.mpr hxK)
      exact ⟨U, V, hUo, hVo, isSaturated_collapseSetoid_of_disjoint (hd.mono_right hKV),
        isSaturated_collapseSetoid_of_subset hKV,
        hxU (Set.mem_singleton x), hKV hyK, hd⟩
    · obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hyV₀, hd₀⟩ := t2_separation hne
      refine ⟨U₀ ∩ Kᶜ, V₀ ∩ Kᶜ, hU₀.inter hK.isOpen_compl, hV₀.inter hK.isOpen_compl,
        isSaturated_collapseSetoid_of_disjoint
          (disjoint_compl_left.mono_left Set.inter_subset_right),
        isSaturated_collapseSetoid_of_disjoint
          (disjoint_compl_left.mono_left Set.inter_subset_right),
        ⟨hxU₀, hxK⟩, ⟨hyV₀, hyK⟩, hd₀.mono Set.inter_subset_left Set.inter_subset_left⟩

/-- On a compact Hausdorff space `X`, the quotient `Quotient (collapseSetoid K)` by any closed
subset `K ⊆ X` is Hausdorff (`T2Space`). -/
theorem t2Space_quotient_collapseSetoid {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {K : Set X} (hK : IsClosed K) :
    T2Space (Quotient (collapseSetoid K)) :=
  (hasSaturatedOpenSeparation_collapseSetoid hK).t2Space_quotient

/-- Factor self-map on `Quotient (collapseSetoid K)` induced by a forward-invariant subset `K ⊆ X`
(`Set.MapsTo f K K`). -/
def collapseMap {X : Type*} {K : Set X} {f : X → X} (hKinv : Set.MapsTo f K K) :
    Quotient (collapseSetoid K) → Quotient (collapseSetoid K) :=
  Quotient.lift (fun x ↦ Quotient.mk (collapseSetoid K) (f x)) fun _ _ hxy ↦
    Quotient.sound <| (collapseSetoid_rel_iff.mp hxy).elim
      (fun e ↦ collapseSetoid_rel_iff.mpr (Or.inl (congrArg f e)))
      (fun ⟨hx, hy⟩ ↦ collapseSetoid_rel_iff.mpr (Or.inr ⟨hKinv hx, hKinv hy⟩))

/-- Definitional equality for `collapseMap`. -/
theorem collapseMap_def {X : Type*} {K : Set X} {f : X → X} (hKinv : Set.MapsTo f K K) :
    collapseMap hKinv =
      Quotient.lift (fun x ↦ Quotient.mk (collapseSetoid K) (f x)) fun _ _ hxy ↦
        Quotient.sound <| (collapseSetoid_rel_iff.mp hxy).elim
          (fun e ↦ collapseSetoid_rel_iff.mpr (Or.inl (congrArg f e)))
          (fun ⟨hx, hy⟩ ↦ collapseSetoid_rel_iff.mpr (Or.inr ⟨hKinv hx, hKinv hy⟩)) :=
  rfl

@[simp, grind =]
theorem collapseMap_mk {X : Type*} {K : Set X} {f : X → X} (hKinv : Set.MapsTo f K K) (x : X) :
    collapseMap hKinv (Quotient.mk (collapseSetoid K) x) =
      Quotient.mk (collapseSetoid K) (f x) :=
  rfl

/-- Factor-map semiconjugacy `π ∘ f = g ∘ π` for `collapseMap`. -/
theorem collapseMap_comp_mk {X : Type*} {K : Set X} {f : X → X} (hKinv : Set.MapsTo f K K) :
    collapseMap hKinv ∘ Quotient.mk (collapseSetoid K) =
      Quotient.mk (collapseSetoid K) ∘ f :=
  rfl

@[simp, grind =]
theorem iterate_collapseMap_mk {X : Type*} {K : Set X} {f : X → X} (hKinv : Set.MapsTo f K K)
    (n : ℕ) (x : X) :
    (collapseMap hKinv)^[n] (Quotient.mk (collapseSetoid K) x) =
      Quotient.mk (collapseSetoid K) (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, collapseMap_mk, ih, Function.iterate_succ_apply]

/-- For every `k ∈ K`, its quotient class in `Quotient (collapseSetoid K)` is a fixed point of
`collapseMap`. -/
theorem isFixedPt_collapseMap_mk_of_mem {X : Type*} {K : Set X} {f : X → X}
    (hKinv : Set.MapsTo f K K) {k : X} (hk : k ∈ K) :
    Function.IsFixedPt (collapseMap hKinv) (Quotient.mk (collapseSetoid K) k) := by
  rw [Function.IsFixedPt, collapseMap_mk]
  exact Quotient.sound (collapseSetoid_rel_iff.mpr (Or.inr ⟨hKinv hk, hk⟩))

/-- Continuity of `collapseMap` when `f : X → X` is continuous. -/
theorem continuous_collapseMap {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → X}
    (hf : Continuous f) (hKinv : Set.MapsTo f K K) :
    Continuous (collapseMap hKinv) :=
  (continuous_quotient_mk'.comp hf).quotient_lift _

/-- Surjectivity of `collapseMap` when `f : X → X` is surjective. -/
theorem surjective_collapseMap {X : Type*} {K : Set X} {f : X → X}
    (hf : Function.Surjective f) (hKinv : Set.MapsTo f K K) :
    Function.Surjective (collapseMap hKinv) :=
  Quotient.ind fun y ↦
    let ⟨x, hx⟩ := hf y
    ⟨Quotient.mk (collapseSetoid K) x, by rw [collapseMap_mk, hx]⟩

/-- On a compact Hausdorff uniform space `X`, if the set of uniformly recurrent (minimal) points
`Dynamics.uniformlyRecurrentSet f` of a continuous self-map `f : X → X` is not dense in `X`, then
`f` does not have the topological `(𝒫(ℕ), ℱ_ps)`-shadowing property. -/
theorem not_hasUniformFGShadowing_univ_piecewiseSyndetic_of_not_dense {X : Type*}
    [UniformSpace X] [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f)
    (hnd : ¬ Dense (uniformlyRecurrentSet f)) :
    ¬ HasUniformFGShadowing Set.univ piecewiseSyndeticFamily f := by
  intro hsh
  let K : Set X := closure (uniformlyRecurrentSet f)
  have hK_ne_univ : K ≠ Set.univ := by
    rwa [dense_iff_closure_eq] at hnd
  obtain ⟨x₀, hx₀K⟩ : ∃ x₀ : X, x₀ ∉ K := by
    by_contra h_all
    push Not at h_all
    exact hK_ne_univ (Set.eq_univ_of_forall h_all)
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨k₀, hk₀_ur⟩ := nonempty_uniformlyRecurrentSet hf
  have hk₀ : k₀ ∈ K := subset_closure hk₀_ur
  have hK_cl : IsClosed K := isClosed_closure
  have hK_inv : Set.MapsTo f K K := MapsTo.closure (mapsTo_uniformlyRecurrentSet hf) hf
  let s : Setoid X := collapseSetoid K
  let π : X → Quotient s := Quotient.mk s
  let g : Quotient s → Quotient s := collapseMap hK_inv
  let p : Quotient s := π k₀
  have ht2Y : T2Space (Quotient s) := t2Space_quotient_collapseSetoid hK_cl
  have hcptY : CompactSpace (Quotient s) := inferInstance
  have hg_cont : Continuous g := continuous_collapseMap hf hK_inv
  have hp_fix : Function.IsFixedPt g p := isFixedPt_collapseMap_mk_of_mem hK_inv hk₀
  have hL_uniq : ∀ L : Set (Quotient s), IsMinimalSubset g L → L = {p} := by
    intro L hL
    let P : Set X := π ⁻¹' L
    have hP_ne : P.Nonempty := by
      obtain ⟨q, hqL⟩ := hL.nonempty
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨x, hqL⟩
    have hP_cl : IsClosed P := hL.isClosed.preimage continuous_quotient_mk'
    have hP_inv : Set.MapsTo f P P := by
      intro x hxP
      change Quotient.mk (collapseSetoid K) (f x) ∈ L
      rw [← collapseMap_mk hK_inv x]
      exact hL.mapsTo hxP
    obtain ⟨M₀, hM₀P, hM₀⟩ := exists_isMinimalSubset_of_isCompact hP_cl.isCompact hP_ne hP_inv
    obtain ⟨m₀, hm₀M⟩ := hM₀.nonempty
    have hm₀K : m₀ ∈ K := subset_closure <| mem_uniformlyRecurrentSet_iff.mpr <|
      hM₀.isUniformlyRecurrentPt_of_isCompact hf hM₀.isClosed.isCompact hm₀M
    have hp_eq : π m₀ = p := Quotient.sound (collapseSetoid_rel_iff.mpr (Or.inr ⟨hm₀K, hk₀⟩))
    have hpL : p ∈ L := hp_eq ▸ hM₀P hm₀M
    exact (hL.eq_of_subset (Set.singleton_subset_iff.mpr hpL) (Set.singleton_nonempty p)
      isClosed_singleton (isMinimalSubset_singleton_of_isFixedPt hp_fix).mapsTo).symm
  let uY : UniformSpace (Quotient s) :=
    @uniformSpaceOfCompactR1 (Quotient s) _ hcptY inferInstance
  have hg_sp : @IsSyndeticallyProximalMap (Quotient s) uY g :=
    @isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton (Quotient s) uY hcptY ht2Y g
      hg_cont p hp_fix hL_uniq
  have hp_ne : p ≠ π x₀ := fun heq ↦
    (collapseSetoid_rel_iff.mp (Quotient.eq.mp heq)).elim (fun e ↦ hx₀K (e ▸ hk₀))
      (fun ⟨_, hx₀K'⟩ ↦ hx₀K hx₀K')
  obtain ⟨U, V₀, hU_open, hV₀_open, hpU, hx₀V₀, hUV₀⟩ := t2_separation hp_ne
  obtain ⟨E_Y, hE_Y_mem, hE_Y_sub⟩ :=
    (@UniformSpace.mem_nhds_iff (Quotient s) uY p U).mp (hU_open.mem_nhds hpU)
  obtain ⟨D₀, hD₀_mem, hD₀_sub⟩ :=
    UniformSpace.mem_nhds_iff.mp ((hV₀_open.preimage continuous_quotient_mk').mem_nhds hx₀V₀)
  obtain ⟨D', _, hD'_sh⟩ := hasUniformFGShadowing_iff.mp hsh D₀ hD₀_mem
  obtain ⟨z, F, hF_mem, hz_sh⟩ :=
    hD'_sh ∅ (Set.mem_univ ∅) (fun _ ↦ x₀) (isUniformPseudoOrbitOn_empty f D' (fun _ ↦ x₀))
  have hF_ps : F.IsPiecewiseSyndetic := mem_piecewiseSyndeticFamily_iff.mp hF_mem
  have hzp_sp : (π z, p) ∈ @syndeticallyProximalRel (Quotient s) uY g :=
    (@mem_syndeticallyProximalRel_iff (Quotient s) uY g (π z, p)).mpr
      ((@isSyndeticallyProximalMap_iff (Quotient s) uY g).mp hg_sp (π z) p)
  have hts : IsThicklySyndetic {n : ℕ | (g^[n] (π z), g^[n] p) ∈ E_Y} :=
    ((@mem_syndeticallyProximalRel_iff_forall_isThicklySyndetic (Quotient s) uY hcptY g hg_cont
      (π z) p).mp hzp_sp) E_Y hE_Y_mem
  have hdisj : Disjoint {n : ℕ | (g^[n] (π z), g^[n] p) ∈ E_Y} F := by
    refine Set.disjoint_left.mpr fun n hnE hnF ↦ ?_
    rw [Set.mem_ofPred_eq, hp_fix.iterate n] at hnE
    have hgzU : g^[n] (π z) ∈ U := hE_Y_sub (SetRel.mem_ball.mpr hnE)
    have hfzV₀ : Quotient.mk (collapseSetoid K) (f^[n] z) ∈ V₀ :=
      hD₀_sub (SetRel.mem_ball.mpr (uniformShadowsOn_iff.mp hz_sh n hnF))
    rw [← iterate_collapseMap_mk hK_inv n z] at hfzV₀
    exact Set.disjoint_left.mp hUV₀ hgzU hfzV₀
  exact hts.not_isPiecewiseSyndetic_of_disjoint hdisj hF_ps

/-- On a compact metric space `X`, if `Dynamics.uniformlyRecurrentSet f` is not dense in `X` for a
continuous self-map `f : X → X`, then `f` does not have the metric `(𝒫(ℕ), ℱ_ps)`-shadowing
property. -/
theorem not_hasMetricFGShadowing_univ_piecewiseSyndetic_of_not_dense {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f)
    (hnd : ¬ Dense (uniformlyRecurrentSet f)) :
    ¬ HasMetricFGShadowing Set.univ piecewiseSyndeticFamily f := by
  rw [hasMetricFGShadowing_iff_hasUniformFGShadowing]
  exact not_hasUniformFGShadowing_univ_piecewiseSyndetic_of_not_dense hf hnd

end CollapseQuotient

/-! ### 5. Concrete Infinite Compact Hausdorff Witnesses on `[0, 1]` and `[0, 1] / {0, 1}` -/

section UnitIntervalWitnesses

/-- The continuous surjective squaring self-map `t ↦ t ^ 2` on the compact unit interval
`Set.Icc (0 : ℝ) 1`. -/
def unitIntervalSqMap (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨t.1 ^ 2, ⟨sq_nonneg t.1, by nlinarith [t.2.1, t.2.2]⟩⟩

/-- Definitional equality for `unitIntervalSqMap`. -/
theorem unitIntervalSqMap_def (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalSqMap t = ⟨t.1 ^ 2, ⟨sq_nonneg t.1, by nlinarith [t.2.1, t.2.2]⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_unitIntervalSqMap (t : Set.Icc (0 : ℝ) 1) :
    (unitIntervalSqMap t : ℝ) = (t : ℝ) ^ 2 :=
  rfl

@[simp]
theorem coe_iterate_unitIntervalSqMap (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ((unitIntervalSqMap^[n] t : Set.Icc (0 : ℝ) 1) : ℝ) = (t : ℝ) ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_unitIntervalSqMap, ih, ← pow_mul, ← pow_succ]

/-- Continuity of `unitIntervalSqMap`. -/
theorem continuous_unitIntervalSqMap : Continuous unitIntervalSqMap :=
  (continuous_subtype_val.pow 2).subtype_mk _

/-- Surjectivity of `unitIntervalSqMap` on `Set.Icc (0 : ℝ) 1`. -/
theorem surjective_unitIntervalSqMap : Function.Surjective unitIntervalSqMap := by
  intro y
  refine ⟨⟨Real.sqrt y.1, ⟨Real.sqrt_nonneg y.1, Real.sqrt_le_one.mpr y.2.2⟩⟩, ?_⟩
  ext
  exact Real.sq_sqrt y.2.1

/-- The boundary pair `{0, 1}` inside `Set.Icc (0 : ℝ) 1`. -/
def unitIntervalEndpoints : Set (Set.Icc (0 : ℝ) 1) :=
  {⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩}

/-- Definitional equality for `unitIntervalEndpoints`. -/
theorem unitIntervalEndpoints_def :
    unitIntervalEndpoints = {⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩} :=
  rfl

@[simp, grind =]
theorem mem_unitIntervalEndpoints_iff {t : Set.Icc (0 : ℝ) 1} :
    t ∈ unitIntervalEndpoints ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [unitIntervalEndpoints_def, Set.mem_insert_iff, Set.mem_singleton_iff,
    Subtype.ext_iff, Subtype.ext_iff]

/-- `unitIntervalEndpoints` is a closed subset of `Set.Icc (0 : ℝ) 1`. -/
theorem isClosed_unitIntervalEndpoints : IsClosed unitIntervalEndpoints := by
  rw [unitIntervalEndpoints_def]
  exact (Set.finite_singleton _).insert _ |>.isClosed

/-- `unitIntervalEndpoints` is forward invariant under `unitIntervalSqMap`. -/
theorem mapsTo_unitIntervalSqMap_unitIntervalEndpoints :
    Set.MapsTo unitIntervalSqMap unitIntervalEndpoints unitIntervalEndpoints := by
  intro t ht
  rw [mem_unitIntervalEndpoints_iff] at ht ⊢
  rcases ht with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

private lemma not_mem_nonwanderingSet_unitIntervalSqMap_of_mem_Ioo {t : Set.Icc (0 : ℝ) 1}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    t ∉ nonwanderingSet unitIntervalSqMap := by
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_isOpen]
  intro hnw
  let x : ℝ := (t : ℝ)
  let d : ℝ := x * (1 - x)
  have hd : 0 < d := mul_pos ht0 (sub_pos.mpr ht1)
  have hd_le : d ≤ 1 / 4 := by
    dsimp only [d]
    nlinarith [sq_nonneg (x - 1 / 2)]
  let u : ℝ := x + d / 3
  have hxu : x < u := by dsimp only [u]; linarith
  have hu2_lt_x : u ^ 2 < x := by
    have hident : x - u ^ 2 = d * (1 - 2 / 3 * x - d / 9) := by
      dsimp only [u, d]
      ring
    have hpos : 0 < d * (1 - 2 / 3 * x - d / 9) := mul_pos hd (by dsimp only [x] at *; linarith)
    linarith
  let l : ℝ := (u ^ 2 + x) / 2
  let U : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo l u
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have htU : t ∈ U := ⟨by dsimp only [l, x]; linarith, hxu⟩
  obtain ⟨n, hn1, z, hzU, hfnzU⟩ := hnw U hU_open htU
  have hzu : (z : ℝ) < u := hzU.2
  have hz_sq_lt : (z : ℝ) ^ 2 < u ^ 2 := by
    have hdiff : u ^ 2 - (z : ℝ) ^ 2 = (u - (z : ℝ)) * (u + (z : ℝ)) := by ring
    have hu_pos : 0 < u := lt_trans ht0 hxu
    have hpos : 0 < (u - (z : ℝ)) * (u + (z : ℝ)) :=
      mul_pos (by linarith) (by linarith [z.2.1])
    linarith
  have hpow_le : (z : ℝ) ^ (2 ^ n) ≤ (z : ℝ) ^ 2 := by
    have h2 : 2 ≤ 2 ^ n := by
      have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn1
      simpa using h1
    exact pow_le_pow_of_le_one z.2.1 z.2.2 h2
  have hl_lt : l < (z : ℝ) ^ (2 ^ n) := by
    have hmem : l < ((unitIntervalSqMap^[n] z : Set.Icc (0 : ℝ) 1) : ℝ) := hfnzU.1
    rwa [coe_iterate_unitIntervalSqMap] at hmem
  dsimp only [l] at hl_lt
  linarith

private lemma isUniformlyRecurrentPt_unitIntervalSqMap_of_mem_endpoints {t : Set.Icc (0 : ℝ) 1}
    (ht : t ∈ unitIntervalEndpoints) : IsUniformlyRecurrentPt unitIntervalSqMap t := by
  refine isUniformlyRecurrentPt_of_isPeriodicPt Nat.one_pos (Subtype.ext ?_)
  rcases mem_unitIntervalEndpoints_iff.mp ht with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The nonwandering set of `unitIntervalSqMap` is `{0, 1}`. -/
theorem nonwanderingSet_unitIntervalSqMap :
    nonwanderingSet unitIntervalSqMap = unitIntervalEndpoints := by
  ext t
  refine ⟨fun hnw ↦ ?_, fun ht ↦
    recurrentSet_subset_nonwanderingSet unitIntervalSqMap <|
      uniformlyRecurrentSet_subset_recurrentSet unitIntervalSqMap <|
        mem_uniformlyRecurrentSet_iff.mpr
          (isUniformlyRecurrentPt_unitIntervalSqMap_of_mem_endpoints ht)⟩
  rw [mem_unitIntervalEndpoints_iff]
  by_contra hnot
  push Not at hnot
  exact not_mem_nonwanderingSet_unitIntervalSqMap_of_mem_Ioo
    (lt_of_le_of_ne t.2.1 hnot.1.symm) (lt_of_le_of_ne t.2.2 hnot.2) hnw

/-- The uniformly recurrent locus of `unitIntervalSqMap` is `{0, 1}`. -/
theorem uniformlyRecurrentSet_unitIntervalSqMap :
    uniformlyRecurrentSet unitIntervalSqMap = unitIntervalEndpoints := by
  refine Subset.antisymm ?_ fun _ ht ↦ mem_uniformlyRecurrentSet_iff.mpr
    (isUniformlyRecurrentPt_unitIntervalSqMap_of_mem_endpoints ht)
  rw [← nonwanderingSet_unitIntervalSqMap]
  exact (uniformlyRecurrentSet_subset_recurrentSet unitIntervalSqMap).trans
    (recurrentSet_subset_nonwanderingSet unitIntervalSqMap)

/-- The uniformly recurrent locus of `unitIntervalSqMap` is not dense in `Set.Icc (0 : ℝ) 1`. -/
theorem not_dense_uniformlyRecurrentSet_unitIntervalSqMap :
    ¬ Dense (uniformlyRecurrentSet unitIntervalSqMap) := by
  rw [uniformlyRecurrentSet_unitIntervalSqMap, dense_iff_closure_eq,
    isClosed_unitIntervalEndpoints.closure_eq]
  intro heq
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem : half ∈ unitIntervalEndpoints := heq.symm ▸ Set.mem_univ half
  rw [mem_unitIntervalEndpoints_iff] at hmem
  change (1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 at hmem
  norm_num at hmem

/-- `unitIntervalSqMap` does not have the topological `(𝒫(ℕ), ℱ_ps)`-shadowing property. -/
theorem not_hasUniformFGShadowing_unitIntervalSqMap :
    ¬ HasUniformFGShadowing Set.univ piecewiseSyndeticFamily unitIntervalSqMap :=
  not_hasUniformFGShadowing_univ_piecewiseSyndetic_of_not_dense
    continuous_unitIntervalSqMap not_dense_uniformlyRecurrentSet_unitIntervalSqMap

/-- `unitIntervalSqMap` does not have the metric `(𝒫(ℕ), ℱ_ps)`-shadowing property. -/
theorem not_hasMetricFGShadowing_unitIntervalSqMap :
    ¬ HasMetricFGShadowing Set.univ piecewiseSyndeticFamily unitIntervalSqMap :=
  not_hasMetricFGShadowing_univ_piecewiseSyndetic_of_not_dense
    continuous_unitIntervalSqMap not_dense_uniformlyRecurrentSet_unitIntervalSqMap

/-- Hausdorff separation on the quotient `Quotient (collapseSetoid unitIntervalEndpoints)`
collapsing `{0, 1} ⊆ [0, 1]`. -/
theorem t2Space_quotient_unitIntervalEndpoints :
    T2Space (Quotient (collapseSetoid unitIntervalEndpoints)) :=
  t2Space_quotient_collapseSetoid isClosed_unitIntervalEndpoints

/-- Local `T2Space` instance on `Quotient (collapseSetoid unitIntervalEndpoints)` inside this
section. -/
local instance instT2SpaceQuotientUnitIntervalEndpoints :
    T2Space (Quotient (collapseSetoid unitIntervalEndpoints)) :=
  t2Space_quotient_unitIntervalEndpoints

/-- Local compact-Hausdorff `UniformSpace` instance on
`Quotient (collapseSetoid unitIntervalEndpoints)` inside this section. -/
local instance instUniformSpaceQuotientUnitIntervalEndpoints :
    UniformSpace (Quotient (collapseSetoid unitIntervalEndpoints)) :=
  uniformSpaceOfCompactR1

/-- `Quotient (collapseSetoid unitIntervalEndpoints)` is infinite, witnessed by the distinct classes
of `1 / (n + 2)` for `n : ℕ`. -/
theorem infinite_quotient_unitIntervalEndpoints :
    Infinite (Quotient (collapseSetoid unitIntervalEndpoints)) := by
  let ι : ℕ → Quotient (collapseSetoid unitIntervalEndpoints) := fun n ↦
    Quotient.mk (collapseSetoid unitIntervalEndpoints)
      ⟨1 / ((n : ℝ) + 2), ⟨by positivity, by
        rw [div_le_one (by positivity)]
        linarith⟩⟩
  refine Infinite.of_injective ι fun m n hmn ↦ ?_
  have hrel := collapseSetoid_rel_iff.mp (Quotient.eq.mp hmn)
  rcases hrel with heq | ⟨hmE, _⟩
  · have hval : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congrArg Subtype.val heq
    have hm_ne : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hn_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hdenom : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      field_simp at hval
      linarith
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  · rw [mem_unitIntervalEndpoints_iff] at hmE
    change (1 : ℝ) / ((m : ℝ) + 2) = 0 ∨ (1 : ℝ) / ((m : ℝ) + 2) = 1 at hmE
    have hm_gt : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rcases hmE with h0 | h1
    · exact absurd h0 (one_div_ne_zero (by linarith))
    · have : (1 : ℝ) = 1 * ((m : ℝ) + 2) := (div_eq_iff (by linarith : ((m : ℝ) + 2) ≠ 0)).mp h1
      linarith

/-- Local `Infinite` instance on `Quotient (collapseSetoid unitIntervalEndpoints)` inside this
section. -/
local instance instInfiniteQuotientUnitIntervalEndpoints :
    Infinite (Quotient (collapseSetoid unitIntervalEndpoints)) :=
  infinite_quotient_unitIntervalEndpoints

/-- The continuous surjective map induced by `unitIntervalSqMap` on the infinite compact
Hausdorff quotient `Quotient (collapseSetoid unitIntervalEndpoints)`. -/
def inducedUnitIntervalSqMap :
    Quotient (collapseSetoid unitIntervalEndpoints) →
      Quotient (collapseSetoid unitIntervalEndpoints) :=
  collapseMap mapsTo_unitIntervalSqMap_unitIntervalEndpoints

/-- Definitional equality for `inducedUnitIntervalSqMap`. -/
theorem inducedUnitIntervalSqMap_def :
    inducedUnitIntervalSqMap = collapseMap mapsTo_unitIntervalSqMap_unitIntervalEndpoints :=
  rfl

@[simp, grind =]
theorem inducedUnitIntervalSqMap_mk (t : Set.Icc (0 : ℝ) 1) :
    inducedUnitIntervalSqMap (Quotient.mk (collapseSetoid unitIntervalEndpoints) t) =
      Quotient.mk (collapseSetoid unitIntervalEndpoints) (unitIntervalSqMap t) :=
  rfl

/-- Continuity of `inducedUnitIntervalSqMap`. -/
theorem continuous_inducedUnitIntervalSqMap : Continuous inducedUnitIntervalSqMap :=
  continuous_collapseMap continuous_unitIntervalSqMap
    mapsTo_unitIntervalSqMap_unitIntervalEndpoints

/-- Surjectivity of `inducedUnitIntervalSqMap`. -/
theorem surjective_inducedUnitIntervalSqMap : Function.Surjective inducedUnitIntervalSqMap :=
  surjective_collapseMap surjective_unitIntervalSqMap
    mapsTo_unitIntervalSqMap_unitIntervalEndpoints

/-- The collapsed endpoint class `[0] = [1]` in
`Quotient (collapseSetoid unitIntervalEndpoints)`. -/
def inducedUnitIntervalBasepoint : Quotient (collapseSetoid unitIntervalEndpoints) :=
  Quotient.mk (collapseSetoid unitIntervalEndpoints) ⟨0, le_rfl, zero_le_one⟩

/-- Definitional equality for `inducedUnitIntervalBasepoint`. -/
theorem inducedUnitIntervalBasepoint_def :
    inducedUnitIntervalBasepoint =
      Quotient.mk (collapseSetoid unitIntervalEndpoints) ⟨0, le_rfl, zero_le_one⟩ :=
  rfl

/-- `inducedUnitIntervalBasepoint` is a fixed point of `inducedUnitIntervalSqMap`. -/
theorem isFixedPt_inducedUnitIntervalSqMap_basepoint :
    Function.IsFixedPt inducedUnitIntervalSqMap inducedUnitIntervalBasepoint :=
  isFixedPt_collapseMap_mk_of_mem mapsTo_unitIntervalSqMap_unitIntervalEndpoints
    (mem_unitIntervalEndpoints_iff.mpr (Or.inl rfl))

/-- `{inducedUnitIntervalBasepoint}` is the unique minimal subset of
`inducedUnitIntervalSqMap`. -/
theorem unique_isMinimalSubset_inducedUnitIntervalSqMap
    (M : Set (Quotient (collapseSetoid unitIntervalEndpoints)))
    (hM : IsMinimalSubset inducedUnitIntervalSqMap M) :
    M = {inducedUnitIntervalBasepoint} := by
  let π : Set.Icc (0 : ℝ) 1 → Quotient (collapseSetoid unitIntervalEndpoints) :=
    Quotient.mk (collapseSetoid unitIntervalEndpoints)
  let P : Set (Set.Icc (0 : ℝ) 1) := π ⁻¹' M
  have hP_ne : P.Nonempty := by
    obtain ⟨q, hqM⟩ := hM.nonempty
    obtain ⟨t, rfl⟩ := Quotient.exists_rep q
    exact ⟨t, hqM⟩
  have hP_cl : IsClosed P := hM.isClosed.preimage continuous_quotient_mk'
  have hP_inv : Set.MapsTo unitIntervalSqMap P P := by
    intro t htP
    change Quotient.mk (collapseSetoid unitIntervalEndpoints) (unitIntervalSqMap t) ∈ M
    rw [← inducedUnitIntervalSqMap_mk t]
    exact hM.mapsTo htP
  obtain ⟨M₀, hM₀P, hM₀⟩ := exists_isMinimalSubset_of_isCompact hP_cl.isCompact hP_ne hP_inv
  obtain ⟨m₀, hm₀M⟩ := hM₀.nonempty
  have hm₀_ur : m₀ ∈ uniformlyRecurrentSet unitIntervalSqMap :=
    mem_uniformlyRecurrentSet_iff.mpr
      (hM₀.isUniformlyRecurrentPt_of_isCompact continuous_unitIntervalSqMap
        hM₀.isClosed.isCompact hm₀M)
  rw [uniformlyRecurrentSet_unitIntervalSqMap] at hm₀_ur
  have hbase_eq : π m₀ = inducedUnitIntervalBasepoint :=
    Quotient.sound <| collapseSetoid_rel_iff.mpr <|
      Or.inr ⟨hm₀_ur, mem_unitIntervalEndpoints_iff.mpr (Or.inl rfl)⟩
  have hbaseM : inducedUnitIntervalBasepoint ∈ M := hbase_eq ▸ hM₀P hm₀M
  exact (hM.eq_of_subset (Set.singleton_subset_iff.mpr hbaseM)
    (Set.singleton_nonempty inducedUnitIntervalBasepoint) isClosed_singleton
    (isMinimalSubset_singleton_of_isFixedPt
      isFixedPt_inducedUnitIntervalSqMap_basepoint).mapsTo).symm

/-- The uniformly recurrent locus of `inducedUnitIntervalSqMap` is the singleton
`{inducedUnitIntervalBasepoint}`. -/
theorem uniformlyRecurrentSet_inducedUnitIntervalSqMap :
    uniformlyRecurrentSet inducedUnitIntervalSqMap = {inducedUnitIntervalBasepoint} :=
  (uniformlyRecurrentSet_eq_singleton_iff continuous_inducedUnitIntervalSqMap).mpr
    ⟨isFixedPt_inducedUnitIntervalSqMap_basepoint,
      unique_isMinimalSubset_inducedUnitIntervalSqMap⟩

/-- `inducedUnitIntervalSqMap` on the infinite compact Hausdorff space
`Quotient (collapseSetoid unitIntervalEndpoints)` is syndetically proximal. -/
theorem isSyndeticallyProximalMap_inducedUnitIntervalSqMap :
    IsSyndeticallyProximalMap inducedUnitIntervalSqMap :=
  isSyndeticallyProximalMap_of_unique_isMinimalSubset_singleton
    continuous_inducedUnitIntervalSqMap isFixedPt_inducedUnitIntervalSqMap_basepoint
    unique_isMinimalSubset_inducedUnitIntervalSqMap

end UnitIntervalWitnesses

end

end Papers.arxiv_2507_03982
