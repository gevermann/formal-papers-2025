module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Francis Peters, Tane Vergili, Fatih
   Ucan, Divagar Vakeesan, "Indefinite Descriptive Proximities Inherent in Dynamical Systems. An
   Axiomatic Approach", arXiv:2501.02585, https://arxiv.org/abs/2501.02585v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization adaptations licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2501_02585/README.md.
-/

public import PaperLib.Dynamics.Interval.UnimodalMap
public import PaperLib.Dynamics.Topological.DevaneyChaos
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Sets.VietorisTopology
public import Papers.arxiv_2501_02585.DescriptiveProximity

/-!
# Descriptive Dynamical Systems and Hyperspace Descriptive Devaney Chaos

This module formalizes Section 4 (*Descriptive Case*) of Peters, Vergili, Ucan, and Vakeesan
(`arXiv:2501.02585v1`, `arxivdynamic.tex`, lines 492–618):

- Iteration orbits (`orbitPos`, `orbitNat`), descriptive dynamical systems
  (`DescriptiveDynamicalSystem`), descriptive orbits, descriptive fixed and period-$m$ sets and
  points (`IsDescriptiveFixedSet`, `IsDescriptivePeriodSet`, `IsDescriptiveFixedPt`,
  `IsDescriptivePeriodPt`), and descriptive periodic point sets (`descriptivePeriodicPtsOfPeriod`,
  `descriptivePeriodicPts`).
- Proof that every period-$m$ set of $f$ is a descriptive period-$k$ set for some $1 \le k \le m$
  (`exists_le_isDescriptivePeriodSet_of_periodSet`), paired with a non-constant trigonometric probe
  witness showing that the converse fails (`exists_descriptiveFixedSet_not_periodicSet`).
- The induced continuous hyperspace self-map $\bar{f} : \mathcal{K}(X) \to \mathcal{K}(X)$
  (`hyperspaceMap` on `TopologicalSpace.NonemptyCompacts X`), the subset extension
  $e(A) = \{K \in \mathcal{K}(X) : K \subseteq A\}$ (`hyperspaceExtension`), and all five
  Román-Flores hyperspace extension identities (`hyperspaceExtension_nonempty_iff`,
  `isOpen_hyperspaceExtension`, `hyperspaceExtension_inter`,
  `image_hyperspaceMap_extension_subset`, `hyperspaceMap_iterate`).
- Hyperspace descriptive Devaney chaos (`IsHyperspaceDescriptivelyChaotic`), proving that dense
  periodic compact sets imply dense descriptively periodic compact sets
  (`dense_hyperspaceDescriptivePeriodicSets_of_dense_periodicSets`) and positive-time topological
  transitivity of $\bar{f}$ implies descriptive transitivity
  (`isHyperspaceDescriptivelyTransitive_of_posTopologicallyTransitive`).
- Concrete infinite-metric-space joint witness on $[0, 1]$: for the symmetric tent map
  `Dynamics.tentMapIcc`, $\bar{T}$ has dense periodic compact sets, is topologically mixing (hence
  positive-time topologically transitive) on `NonemptyCompacts (Icc 0 1)`, and satisfies all three
  axioms of `IsHyperspaceDescriptivelyChaotic` (`tentMapIcc_hyperspace_descriptivelyChaotic`).

## Main declarations

- `Papers.arxiv_2501_02585.orbitPos`,
  `Papers.arxiv_2501_02585.orbitNat`,
  `Papers.arxiv_2501_02585.DescriptiveDynamicalSystem`
- `Papers.arxiv_2501_02585.IsDescriptiveFixedSet`,
  `Papers.arxiv_2501_02585.IsDescriptivePeriodSet`,
  `Papers.arxiv_2501_02585.IsDescriptiveFixedPt`,
  `Papers.arxiv_2501_02585.IsDescriptivePeriodPt`,
  `Papers.arxiv_2501_02585.descriptivePeriodicPtsOfPeriod`,
  `Papers.arxiv_2501_02585.descriptivePeriodicPts`
- `Papers.arxiv_2501_02585.exists_le_isDescriptivePeriodSet_of_periodSet`,
  `Papers.arxiv_2501_02585.exists_descriptiveFixedSet_not_periodicSet`
- `Papers.arxiv_2501_02585.hyperspaceMap`,
  `Papers.arxiv_2501_02585.hyperspaceExtension`,
  `Papers.arxiv_2501_02585.hyperspaceExtension_properties`
- `Papers.arxiv_2501_02585.IsHyperspaceDescriptivelyTransitive`,
  `Papers.arxiv_2501_02585.IsHyperspaceDescriptivelySensitive`,
  `Papers.arxiv_2501_02585.IsHyperspaceDescriptivelyChaotic`
- `Papers.arxiv_2501_02585.dense_hyperspaceDescriptivePeriodicSets_of_dense_periodicSets`,
  `Papers.arxiv_2501_02585.isHyperspaceDescriptivelyTransitive_of_posTopologicallyTransitive`,
  `Papers.arxiv_2501_02585.tentMapIcc_hyperspace_descriptivelyChaotic`

## Source correspondence

- `arxivdynamic.tex:501-510`: `orbitPos`, `orbitNat`,
  `orbitNat_eq_insert_orbitPos`
- `arxivdynamic.tex:514-519`: `DescriptiveDynamicalSystem`,
  `DescriptiveDynamicalSystem.descriptiveOrbitPos`,
  `DescriptiveDynamicalSystem.descriptiveOrbitNat`
- `arxivdynamic.tex:521-537`: `IsDescriptiveFixedSet`,
  `IsDescriptivePeriodSet`, `IsDescriptiveFixedPt`, `IsDescriptivePeriodPt`,
  `isDescriptiveFixedSet_singleton_iff`, `isDescriptivePeriodSet_singleton_iff`
- `arxivdynamic.tex:539-548`:
  `descriptivePeriodicPtsOfPeriod`, `descriptivePeriodicPts`,
  `periodicPts_subset_descriptivePeriodicPts`
- `arxivdynamic.tex:552-555` (Remark 4): `exists_le_isDescriptivePeriodSet_of_periodSet`,
  `exists_descriptiveFixedSet_not_periodicSet`
- `arxivdynamic.tex:562-576`: `hyperspaceMap`, `completeDescription_hyperspaceMap`,
  `hyperspaceExtension`
- `arxivdynamic.tex:579-588` (Román-Flores hyperspace lemma):
  `hyperspaceExtension_nonempty_iff`, `isOpen_hyperspaceExtension`, `hyperspaceExtension_inter`,
  `image_hyperspaceMap_extension_subset`, `hyperspaceMap_iterate`, `hyperspaceExtension_properties`
- `arxivdynamic.tex:590-599`: `hyperspaceDescriptivePeriodicOfPeriod`,
  `hyperspaceDescriptivePeriodicSets`, `IsHyperspaceDescriptivelyTransitive`,
  `IsHyperspaceDescriptivelySensitive`, `IsHyperspaceDescriptivelyChaotic`
- `arxivdynamic.tex:606-611`: `dense_hyperspaceDescriptivePeriodicSets_of_dense_periodicSets`
- `arxivdynamic.tex:613-618`: `IsPosTopologicallyTransitive`,
  `isHyperspaceDescriptivelyTransitive_of_posTopologicallyTransitive`,
  `tentMapIcc_hyperspace_descriptivelyChaotic`

## Formalization Notes

None in Section 4 (note only standard notation conventions: $\subset$ in $e(A) = \{K \in
\mathcal{K}(X) : K \subseteq A\}$ at `arxivdynamic.tex:574` denotes non-strict subset inclusion as
confirmed by $e(A) \neq \emptyset \iff A \neq \emptyset$ at `arxivdynamic.tex:582`, and `m` at the
end of `arxivdynamic.tex:586` is a typographical variable name for the iterate exponent `n`).
-/

public section

namespace Papers.arxiv_2501_02585

open Filter Function Metric Set TopologicalSpace
open scoped Topology

universe u

/-! ### Orbits, descriptive dynamical systems, and descriptive periodic sets/points -/

/-- Positive-time forward orbit $\mathrm{Orb}_f^+(x) = \{f^n(x) : n \in \mathbb{Z}^+\}$ of $x \in X$
under $f : X \to X$. -/
def orbitPos {X : Type u} (f : X → X) (x : X) : Set X :=
  {y : X | ∃ n : ℕ, 1 ≤ n ∧ f^[n] x = y}

/-- Full forward orbit $\{f^n(x) : n \in \mathbb{N}\} = \{x, f(x), f^2(x), \dots\}$ of $x \in X$. -/
def orbitNat {X : Type u} (f : X → X) (x : X) : Set X :=
  range (fun n : ℕ ↦ f^[n] x)

theorem orbitNat_eq_insert_orbitPos {X : Type u} (f : X → X) (x : X) :
    orbitNat f x = insert x (orbitPos f x) := by
  ext y
  simp only [orbitNat, mem_range, orbitPos, mem_insert_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl rfl
    · exact Or.inr ⟨n, Nat.one_le_iff_ne_zero.2 hn, rfl⟩
  · rintro (rfl | ⟨n, _, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n, rfl⟩

/-- A descriptive dynamical system $(X, f, \Phi)$ consisting of a state self-map $f : X \to X$ and
an $n$-characteristic probe map $\Phi : X \to \mathbb{R}^n$. -/
structure DescriptiveDynamicalSystem (X : Type u) (n : ℕ) where
  /-- State transition map $f : X \to X$. -/
  step : X → X
  /-- Feature probe map $\Phi : X \to \mathbb{R}^n$. -/
  probe : X → EuclideanSpace ℝ (Fin n)

/-- Positive-time descriptive orbit $\{\Phi(f^n(x)) : n \in \mathbb{Z}^+\}$ in $\mathbb{R}^n$. -/
def DescriptiveDynamicalSystem.descriptiveOrbitPos {X : Type u} {n : ℕ}
    (S : DescriptiveDynamicalSystem X n) (x : X) : Set (EuclideanSpace ℝ (Fin n)) :=
  completeDescription S.probe (orbitPos S.step x)

/-- Full descriptive orbit $\{\Phi(x), \Phi(f(x)), \Phi(f^2(x)), \dots\}$ in $\mathbb{R}^n$. -/
def DescriptiveDynamicalSystem.descriptiveOrbitNat {X : Type u} {n : ℕ}
    (S : DescriptiveDynamicalSystem X n) (x : X) : Set (EuclideanSpace ℝ (Fin n)) :=
  completeDescription S.probe (orbitNat S.step x)

/-- A subset $A \subseteq X$ is a descriptive fixed subset of $f$ under $\Phi$ when
$\Phi(f(A)) = \Phi(A)$. -/
def IsDescriptiveFixedSet {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) (A : Set X) : Prop :=
  completeDescription Φ (f '' A) = completeDescription Φ A

/-- A subset $A \subseteq X$ is a descriptive period-$m$ set of $f$ under $\Phi$ when $m \ge 1$,
$\Phi(f^m(A)) = \Phi(A)$, and $\Phi(f^j(A)) \neq \Phi(A)$ for all $1 \le j < m$. -/
def IsDescriptivePeriodSet {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) (m : ℕ) (A : Set X) : Prop :=
  1 ≤ m ∧ completeDescription Φ (f^[m] '' A) = completeDescription Φ A ∧
    ∀ j : ℕ, 1 ≤ j → j < m → completeDescription Φ (f^[j] '' A) ≠ completeDescription Φ A

/-- A point $a \in X$ is a descriptive fixed point of $f$ under $\Phi$ when
$\Phi(f(a)) = \Phi(a)$. -/
def IsDescriptiveFixedPt {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) (a : X) : Prop :=
  Φ (f a) = Φ a

/-- A point $a \in X$ is a descriptive period-$m$ point of $f$ under $\Phi$ when $m \ge 1$,
$\Phi(f^m(a)) = \Phi(a)$, and $\Phi(f^j(a)) \neq \Phi(a)$ for all $1 \le j < m$. -/
def IsDescriptivePeriodPt {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) (m : ℕ) (a : X) : Prop :=
  1 ≤ m ∧ Φ (f^[m] a) = Φ a ∧ ∀ j : ℕ, 1 ≤ j → j < m → Φ (f^[j] a) ≠ Φ a

@[simp]
theorem isDescriptiveFixedSet_singleton_iff {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) (a : X) :
    IsDescriptiveFixedSet f Φ {a} ↔ IsDescriptiveFixedPt f Φ a := by
  simp [IsDescriptiveFixedSet, IsDescriptiveFixedPt]

@[simp]
theorem isDescriptivePeriodSet_singleton_iff {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) (m : ℕ) (a : X) :
    IsDescriptivePeriodSet f Φ m {a} ↔ IsDescriptivePeriodPt f Φ m a := by
  simp [IsDescriptivePeriodSet, IsDescriptivePeriodPt]

/-- Set of descriptive $m$-periodic points $\mathrm{Per}_m(f, \Phi) = \{a \in X :
\Phi(f^m(a)) = \Phi(a)\}$. -/
def descriptivePeriodicPtsOfPeriod {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) (m : ℕ) : Set X :=
  {a : X | Φ (f^[m] a) = Φ a}

/-- Set of all descriptive periodic points
$\mathrm{Per}(f, \Phi) = \bigcup_{m \in \mathbb{Z}^+} \mathrm{Per}_m(f, \Phi)$. -/
def descriptivePeriodicPts {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) : Set X :=
  ⋃ (m : ℕ) (_ : 1 ≤ m), descriptivePeriodicPtsOfPeriod f Φ m

@[simp]
theorem mem_descriptivePeriodicPts_iff {X : Type u} {n : ℕ}
    {f : X → X} {Φ : X → EuclideanSpace ℝ (Fin n)} {a : X} :
    a ∈ descriptivePeriodicPts f Φ ↔ ∃ m : ℕ, 1 ≤ m ∧ Φ (f^[m] a) = Φ a := by
  simp [descriptivePeriodicPts, descriptivePeriodicPtsOfPeriod]

/-- Every ordinary periodic point of $f$ is a descriptive periodic point of $(X, f, \Phi)$. -/
theorem periodicPts_subset_descriptivePeriodicPts {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) :
    periodicPts f ⊆ descriptivePeriodicPts f Φ := by
  intro a ⟨m, hm, hfix⟩
  exact mem_descriptivePeriodicPts_iff.2 ⟨m, hm, congr_arg Φ hfix.eq⟩

/-- Every set $A \subseteq X$ satisfying $f^m(A) = A$ for $m \ge 1$ is a descriptive period-$k$ set
of $(X, f, \Phi)$ for some minimal positive period $1 \le k \le m$. -/
theorem exists_le_isDescriptivePeriodSet_of_periodSet {X : Type u} {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) {m : ℕ} (hm : 1 ≤ m)
    {A : Set X} (hper : f^[m] '' A = A) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ IsDescriptivePeriodSet f Φ k A := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ completeDescription Φ (f^[k] '' A) = completeDescription Φ A :=
    ⟨m, hm, by rw [hper]⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hm, by rw [hper]⟩,
    (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj1 hjlt hjeq ↦ ?_⟩
  exact Nat.find_min hex hjlt ⟨hj1, hjeq⟩

/-- Non-converseness witness with a non-constant sinusoidal probe: for $f(x) = x + 1$ on
$\mathbb{R}$ and $\Phi(x) = (\sin(2\pi x))$, $\{0\}$ is a descriptive fixed (period-$1$) set even
though $f^m(\{0\}) \neq \{0\}$ for every $m \ge 1$. -/
theorem exists_descriptiveFixedSet_not_periodicSet :
    ∃ (f : ℝ → ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 1)) (A : Set ℝ),
      (∃ x y : ℝ, Φ x ≠ Φ y) ∧
        A.Nonempty ∧
        IsDescriptivePeriodSet f Φ 1 A ∧
        ∀ m : ℕ, 1 ≤ m → f^[m] '' A ≠ A := by
  let f : ℝ → ℝ := fun x ↦ x + 1
  let Φ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single 0 (Real.sin (2 * Real.pi * x))
  have hiter : ∀ m : ℕ, ∀ x : ℝ, f^[m] x = x + m := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x]
      dsimp [f]
      push_cast
      ring
  refine ⟨f, Φ, {0}, ⟨0, 1 / 4, ?_⟩, singleton_nonempty 0, ?_, fun m hm heq ↦ ?_⟩
  · intro heq
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [Φ, PiLp.single_eq_same, mul_zero, Real.sin_zero] at hval
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two] at hval
    norm_num at hval
  · rw [isDescriptivePeriodSet_singleton_iff]
    refine ⟨le_rfl, ?_, fun j hj1 hjlt ↦ by omega⟩
    simp [Φ, f, Real.sin_two_pi]
  · have hmem : (m : ℝ) ∈ f^[m] '' ({0} : Set ℝ) := by
      refine ⟨0, mem_singleton 0, ?_⟩
      simpa using hiter m 0
    rw [heq, mem_singleton_iff] at hmem
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    linarith

/-! ### Compact hyperspace map $\bar{f}$, extension $e(A)$, and Román-Flores identities -/

/-- Induced continuous hyperspace map $\bar{f} : \mathcal{K}(X) \to \mathcal{K}(X)$ sending each
nonempty compact set $K \in \mathcal{K}(X)$ to $f(K) = \{f(a) : a \in K\}$. -/
def hyperspaceMap {X : Type u} [TopologicalSpace X] (f : X → X) (hf : Continuous f) :
    NonemptyCompacts X → NonemptyCompacts X :=
  NonemptyCompacts.map f hf

@[simp]
theorem coe_hyperspaceMap {X : Type u} [TopologicalSpace X] (f : X → X) (hf : Continuous f)
    (K : NonemptyCompacts X) :
    ((hyperspaceMap f hf K : NonemptyCompacts X) : Set X) = f '' (K : Set X) := by
  rfl

/-- Complete description of $\bar{f}(K)$: $\Phi(\bar{f}(K)) = \{\Phi(f(a)) : a \in K\}$. -/
theorem completeDescription_hyperspaceMap {X : Type u} [TopologicalSpace X] {n : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin n))
    (K : NonemptyCompacts X) :
    completeDescription Φ ((hyperspaceMap f hf K : NonemptyCompacts X) : Set X) =
      (fun a ↦ Φ (f a)) '' (K : Set X) := by
  rw [coe_hyperspaceMap, completeDescription_def, image_image]

/-- Extension $e(A) = \{K \in \mathcal{K}(X) : K \subseteq A\}$ of a subset $A \subseteq X$ to the
hyperspace `NonemptyCompacts X`. -/
def hyperspaceExtension {X : Type u} [TopologicalSpace X] (A : Set X) :
    Set (NonemptyCompacts X) :=
  {K : NonemptyCompacts X | (K : Set X) ⊆ A}

@[simp]
theorem mem_hyperspaceExtension_iff {X : Type u} [TopologicalSpace X] {A : Set X}
    {K : NonemptyCompacts X} :
    K ∈ hyperspaceExtension A ↔ (K : Set X) ⊆ A := by
  rfl

/-- First Román-Flores identity: $e(A) \neq \emptyset \iff A \neq \emptyset$. -/
@[simp]
theorem hyperspaceExtension_nonempty_iff {X : Type u} [TopologicalSpace X] (A : Set X) :
    (hyperspaceExtension A).Nonempty ↔ A.Nonempty := by
  constructor
  · rintro ⟨K, hKA⟩
    exact K.nonempty.mono hKA
  · rintro ⟨x, hx⟩
    exact ⟨{x}, by simpa [hyperspaceExtension] using singleton_subset_iff.2 hx⟩

/-- Second Román-Flores identity: if $A \subseteq X$ is open, then $e(A)$ is open in
$\mathcal{K}(X)$ (under both the Vietoris topology and the Hausdorff metric topology when $X$ is a
metric space). -/
theorem isOpen_hyperspaceExtension {X : Type u} [TopologicalSpace X] {A : Set X}
    (hA : IsOpen A) :
    IsOpen (hyperspaceExtension A) :=
  NonemptyCompacts.isOpen_subsets_of_isOpen hA

/-- Third Román-Flores identity: $e(A \cap B) = e(A) \cap e(B)$. -/
@[simp]
theorem hyperspaceExtension_inter {X : Type u} [TopologicalSpace X] (A B : Set X) :
    hyperspaceExtension (A ∩ B) = hyperspaceExtension A ∩ hyperspaceExtension B := by
  ext K
  exact subset_inter_iff

/-- Fourth Román-Flores identity: $\bar{f}(e(A)) \subseteq e(f(A))$. -/
theorem image_hyperspaceMap_extension_subset {X : Type u} [TopologicalSpace X]
    (f : X → X) (hf : Continuous f) (A : Set X) :
    hyperspaceMap f hf '' hyperspaceExtension A ⊆ hyperspaceExtension (f '' A) := by
  rintro _ ⟨K, hKA, rfl⟩
  exact image_mono hKA

/-- Fifth Román-Flores identity: $(\bar{f})^n = \overline{f^n}$ for all $n \in \mathbb{N}$ (and in
particular all $n \in \mathbb{Z}^+$). -/
theorem hyperspaceMap_iterate {X : Type u} [TopologicalSpace X]
    (f : X → X) (hf : Continuous f) (n : ℕ) :
    (hyperspaceMap f hf)^[n] = hyperspaceMap (f^[n]) (hf.iterate n) := by
  induction n with
  | zero =>
    ext K x
    simp [hyperspaceMap]
  | succ n ih =>
    ext K x
    rw [Function.iterate_succ_apply, ih]
    simp [hyperspaceMap, image_image]

/-- Bundled Román-Flores five-part lemma for hyperspace extensions $e(A), e(B) \subseteq
\mathcal{K}(X)$ and continuous maps $f : X \to X$. -/
theorem hyperspaceExtension_properties {X : Type u} [TopologicalSpace X]
    (f : X → X) (hf : Continuous f) (A B : Set X) :
    ((hyperspaceExtension A).Nonempty ↔ A.Nonempty) ∧
      (IsOpen A → IsOpen (hyperspaceExtension A)) ∧
      hyperspaceExtension (A ∩ B) = hyperspaceExtension A ∩ hyperspaceExtension B ∧
      hyperspaceMap f hf '' hyperspaceExtension A ⊆ hyperspaceExtension (f '' A) ∧
      ∀ n : ℕ, (hyperspaceMap f hf)^[n] = hyperspaceMap (f^[n]) (hf.iterate n) :=
  ⟨hyperspaceExtension_nonempty_iff A, isOpen_hyperspaceExtension,
    hyperspaceExtension_inter A B, image_hyperspaceMap_extension_subset f hf A,
    hyperspaceMap_iterate f hf⟩

/-! ### Hyperspace descriptive Devaney chaos and transitivity/density transfer lemmas -/

/-- Collection of periodic nonempty compact subsets $\mathrm{Per}(\bar{f}) =
\{K \in \mathcal{K}(X) : \exists m \ge 1,\, \bar{f}^m(K) = K\}$. -/
def hyperspacePeriodicSets {X : Type u} [TopologicalSpace X] (f : X → X) (hf : Continuous f) :
    Set (NonemptyCompacts X) :=
  {K : NonemptyCompacts X | ∃ m : ℕ, 1 ≤ m ∧ (hyperspaceMap f hf)^[m] K = K}

/-- Collection $\mathrm{Per}_m(\bar{f}, \Phi)$ of $m$-descriptively periodic nonempty compact sets
satisfying $\Phi(\bar{f}^m(K)) = \Phi(K)$. -/
def hyperspaceDescriptivePeriodicOfPeriod {X : Type u} [TopologicalSpace X] {d : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Set (NonemptyCompacts X) :=
  {K : NonemptyCompacts X |
    completeDescription Φ (((hyperspaceMap f hf)^[m] K : NonemptyCompacts X) : Set X) =
      completeDescription Φ (K : Set X)}

/-- Collection $\mathrm{Per}(\bar{f}, \Phi) = \bigcup_{m \in \mathbb{Z}^+}
\mathrm{Per}_m(\bar{f}, \Phi)$ of descriptively periodic nonempty compact sets. -/
def hyperspaceDescriptivePeriodicSets {X : Type u} [TopologicalSpace X] {d : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin d)) :
    Set (NonemptyCompacts X) :=
  ⋃ (m : ℕ) (_ : 1 ≤ m), hyperspaceDescriptivePeriodicOfPeriod f hf Φ m

/-- Set-level lift $\Phi(\mathcal{F}) = \{\Phi(K) : K \in \mathcal{F}\}$ of a family
$\mathcal{F} \subseteq \mathcal{K}(X)$ of compact subsets. -/
def familyCompleteDescriptions {X : Type u} [TopologicalSpace X] {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (ℱ : Set (NonemptyCompacts X)) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  (fun K : NonemptyCompacts X ↦ completeDescription Φ (K : Set X)) '' ℱ

/-- Hyperspace descriptive transitivity of $\bar{f}$: for every pair of nonempty open subsets
$U, V \subseteq X$, there exists $n \in \mathbb{Z}^+$ such that
$\Phi(\bar{f}^n(e(U))) \cap \Phi(e(V)) \neq \emptyset$. -/
def IsHyperspaceDescriptivelyTransitive {X : Type u} [TopologicalSpace X] {d : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 1 ≤ n ∧
      (familyCompleteDescriptions Φ ((hyperspaceMap f hf)^[n] '' hyperspaceExtension U) ∩
        familyCompleteDescriptions Φ (hyperspaceExtension V)).Nonempty

/-- Hyperspace descriptive sensitivity of $\bar{f}$: there exists a sensitivity constant
$\delta > 0$ such that for every nonempty open $U \subseteq X$, there exist $A, B \in e(U)$ and
$n \in \mathbb{Z}^+$ with $d_H(\Phi(\bar{f}^n(A)), \Phi(\bar{f}^n(B))) > \delta$. -/
def IsHyperspaceDescriptivelySensitive {X : Type u} [TopologicalSpace X] {d : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ A ∈ hyperspaceExtension U, ∃ B ∈ hyperspaceExtension U, ∃ n : ℕ, 1 ≤ n ∧
        δ < descriptiveHausdorffDist Φ
          (((hyperspaceMap f hf)^[n] A : NonemptyCompacts X) : Set X)
          (((hyperspaceMap f hf)^[n] B : NonemptyCompacts X) : Set X)

/-- Hyperspace descriptive Devaney chaos of $\bar{f} : \mathcal{K}(X) \to \mathcal{K}(X)$:
density of $\mathrm{Per}(\bar{f}, \Phi)$ in $\mathcal{K}(X)$, descriptive transitivity, and
descriptive sensitivity. -/
def IsHyperspaceDescriptivelyChaotic {X : Type u} [MetricSpace X] {d : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin d)) : Prop :=
  Dense (hyperspaceDescriptivePeriodicSets f hf Φ) ∧
    IsHyperspaceDescriptivelyTransitive f hf Φ ∧
    IsHyperspaceDescriptivelySensitive f hf Φ

/-- If the collection of periodic compact sets is dense in the Hausdorff metric hyperspace
$\mathcal{K}(X)$, then the collection $\mathrm{Per}(\bar{f}, \Phi)$ of descriptively periodic
compact sets is also dense in $\mathcal{K}(X)$. -/
theorem dense_hyperspaceDescriptivePeriodicSets_of_dense_periodicSets
    {X : Type u} [MetricSpace X] {d : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin d))
    (hdense : Dense (hyperspacePeriodicSets f hf)) :
    Dense (hyperspaceDescriptivePeriodicSets f hf Φ) := by
  refine hdense.mono ?_
  rintro K ⟨m, hm, hfix⟩
  exact mem_iUnion₂.2 ⟨m, hm, by simp [hyperspaceDescriptivePeriodicOfPeriod, hfix]⟩

/-- Positive-time topological transitivity of a self-map $g : Y \to Y$: for every pair of nonempty
open sets $\mathcal{U}, \mathcal{V} \subseteq Y$, there exists $m \in \mathbb{Z}^+$ with
$g^m(\mathcal{U}) \cap \mathcal{V} \neq \emptyset$. -/
def IsPosTopologicallyTransitive {Y : Type u} [TopologicalSpace Y] (g : Y → Y) : Prop :=
  ∀ 𝒰 𝒱 : Set Y, IsOpen 𝒰 → 𝒰.Nonempty → IsOpen 𝒱 → 𝒱.Nonempty →
    ∃ m : ℕ, 1 ≤ m ∧ (g^[m] '' 𝒰 ∩ 𝒱).Nonempty

/-- Topological mixing implies positive-time topological transitivity. -/
theorem isPosTopologicallyTransitive_of_isTopologicallyMixing {Y : Type u} [TopologicalSpace Y]
    {g : Y → Y} (hmix : Dynamics.IsTopologicallyMixing g) :
    IsPosTopologicallyTransitive g := by
  intro 𝒰 𝒱 hU hUne hV hVne
  obtain ⟨N, hN⟩ := hmix 𝒰 𝒱 hU hUne hV hVne
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

/-- If $\bar{f} : \mathcal{K}(X) \to \mathcal{K}(X)$ is positive-time topologically transitive,
then $\bar{f}$ is descriptively transitive for every probe map $\Phi : X \to \mathbb{R}^d$. -/
theorem isHyperspaceDescriptivelyTransitive_of_posTopologicallyTransitive
    {X : Type u} [TopologicalSpace X] {d : ℕ}
    (f : X → X) (hf : Continuous f) (Φ : X → EuclideanSpace ℝ (Fin d))
    (htrans : IsPosTopologicallyTransitive (hyperspaceMap f hf)) :
    IsHyperspaceDescriptivelyTransitive f hf Φ := by
  intro U V hU hUne hV hVne
  have heU_open : IsOpen (hyperspaceExtension U) := isOpen_hyperspaceExtension hU
  have heV_open : IsOpen (hyperspaceExtension V) := isOpen_hyperspaceExtension hV
  have heU_ne : (hyperspaceExtension U).Nonempty := (hyperspaceExtension_nonempty_iff U).2 hUne
  have heV_ne : (hyperspaceExtension V).Nonempty := (hyperspaceExtension_nonempty_iff V).2 hVne
  obtain ⟨m, hm, K, ⟨K', hK'U, rfl⟩, hKV⟩ :=
    htrans (hyperspaceExtension U) (hyperspaceExtension V) heU_open heU_ne heV_open heV_ne
  refine ⟨m, hm, completeDescription Φ (((hyperspaceMap f hf)^[m] K' : NonemptyCompacts X) : Set X),
    ⟨(hyperspaceMap f hf)^[m] K', ⟨K', hK'U, rfl⟩, rfl⟩,
    ⟨(hyperspaceMap f hf)^[m] K', hKV, rfl⟩⟩

/-! ### Joint infinite-metric-space witness on `[0, 1]` via the symmetric tent map -/

/-- Continuity of the restricted symmetric tent map `Dynamics.tentMapIcc` on $[0, 1]$. -/
theorem continuous_tentMapIcc : Continuous Dynamics.tentMapIcc :=
  Dynamics.isMetricDevaneyChaotic_tentMapIcc.continuous

/-- Finite subsets of periodic points of any continuous map $f : X \to X$ are periodic compact
subsets of $\bar{f}$; hence dense periodic points in $X$ imply dense periodic compact subsets in
$\mathcal{K}(X)$. -/
theorem dense_hyperspacePeriodicSets_of_dense_periodicPts {X : Type u} [MetricSpace X]
    {f : X → X} (hf : Continuous f) (hdense : Dense (periodicPts f)) :
    Dense (hyperspacePeriodicSets f hf) := by
  classical
  have hfin_dense : Dense {K : NonemptyCompacts X | (K : Set X).Finite ∧ ↑K ⊆ periodicPts f} := by
    rw [dense_iff_closure_eq, NonemptyCompacts.closure_finite_subsets, hdense.closure_eq]
    ext K
    simp
  refine hfin_dense.mono ?_
  rintro K ⟨hKfin, hKsub⟩
  choose m hm_pos hm_fix using fun x : K ↦ hKsub x.2
  let _ : Fintype K := hKfin.fintype
  let M : ℕ := ∏ x : K, m x
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun x _ ↦ hm_pos x
  refine ⟨M, hM_pos, ?_⟩
  rw [hyperspaceMap_iterate f hf M]
  ext y
  rw [coe_hyperspaceMap]
  constructor
  · rintro ⟨x, hxK, rfl⟩
    let xSub : K := ⟨x, hxK⟩
    have hdvd : m xSub ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ xSub)
    obtain ⟨c, hc⟩ := hdvd
    have hfixM : IsPeriodicPt f M x := hc ▸ (hm_fix xSub).mul_const c
    simpa [hfixM.eq] using hxK
  · intro hyK
    let ySub : K := ⟨y, hyK⟩
    have hdvd : m ySub ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ ySub)
    obtain ⟨c, hc⟩ := hdvd
    have hfixM : IsPeriodicPt f M y := hc ▸ (hm_fix ySub).mul_const c
    exact ⟨y, hyK, hfixM.eq⟩

/-- The induced hyperspace map $\bar{T}$ of the full symmetric tent map on $[0, 1]$ is
topologically mixing (and therefore positive-time topologically transitive) on the Hausdorff
hyperspace `NonemptyCompacts (Icc (0 : ℝ) 1)`. -/
theorem isTopologicallyMixing_hyperspaceMap_tentMapIcc :
    Dynamics.IsTopologicallyMixing
      (hyperspaceMap Dynamics.tentMapIcc continuous_tentMapIcc) := by
  classical
  intro 𝒰 𝒱 hU hUne hV hVne
  obtain ⟨K₀, hK₀⟩ := hUne
  obtain ⟨L₀, hL₀⟩ := hVne
  obtain ⟨_, ⟨u, ⟨hu_fin, hu_ne, hu_open⟩, rfl⟩, hK₀u, hu_sub⟩ :=
    NonemptyCompacts.isTopologicalBasis.mem_nhds_iff.1 (hU.mem_nhds hK₀)
  obtain ⟨_, ⟨v, ⟨hv_fin, hv_ne, hv_open⟩, rfl⟩, hL₀v, hv_sub⟩ :=
    NonemptyCompacts.isTopologicalBasis.mem_nhds_iff.1 (hV.mem_nhds hL₀)
  have hU_nonempty : ∀ U : u, (U : Set (Icc (0 : ℝ) 1)).Nonempty :=
    fun U ↦ (hK₀u.2 U U.2).mono inter_subset_right
  have hV_nonempty : ∀ V : v, (V : Set (Icc (0 : ℝ) 1)).Nonempty :=
    fun V ↦ (hL₀v.2 V V.2).mono inter_subset_right
  choose N_fn hN_fn using fun U : u ↦
    Dynamics.exists_tentMapIcc_iterate_image_eq_univ (hu_open U U.2) (hU_nonempty U)
  let _ : Fintype u := hu_fin.fintype
  let _ : Fintype v := hv_fin.fintype
  let N : ℕ := Finset.univ.sup N_fn
  refine ⟨N, fun n hn ↦ ?_⟩
  choose y hy using fun V : v ↦ hV_nonempty V
  have hsurj : ∀ U : u, ∀ V : v, ∃ x ∈ (U : Set (Icc (0 : ℝ) 1)),
      Dynamics.tentMapIcc^[n] x = y V := by
    intro U V
    have hnU : N_fn U ≤ n := (Finset.le_sup (Finset.mem_univ U)).trans hn
    have himg : Dynamics.tentMapIcc^[n] '' (U : Set (Icc (0 : ℝ) 1)) = univ := hN_fn U n hnU
    have hmem : y V ∈ Dynamics.tentMapIcc^[n] '' (U : Set (Icc (0 : ℝ) 1)) := by
      rw [himg]; exact mem_univ _
    exact hmem
  choose x hxU hfx using hsurj
  let S : Set (Icc (0 : ℝ) 1) := range (fun p : u × v ↦ x p.1 p.2)
  obtain ⟨U₀, hU₀⟩ := hu_ne
  obtain ⟨V₀, hV₀⟩ := hv_ne
  have hSne : S.Nonempty := ⟨x ⟨U₀, hU₀⟩ ⟨V₀, hV₀⟩, ⟨(⟨U₀, hU₀⟩, ⟨V₀, hV₀⟩), rfl⟩⟩
  have hSfin : S.Finite := finite_range _
  let K : NonemptyCompacts (Icc (0 : ℝ) 1) := ⟨⟨S, hSfin.isCompact⟩, hSne⟩
  have hK_mem : K ∈ 𝒰 := by
    apply hu_sub
    refine ⟨?_, fun U hU_in ↦ ?_⟩
    · rintro _ ⟨⟨U, V⟩, rfl⟩
      exact subset_sUnion_of_mem U.2 (hxU U V)
    · exact ⟨x ⟨U, hU_in⟩ ⟨V₀, hV₀⟩, ⟨(⟨U, hU_in⟩, ⟨V₀, hV₀⟩), rfl⟩, hxU ⟨U, hU_in⟩ ⟨V₀, hV₀⟩⟩
  have hfK_mem : (hyperspaceMap Dynamics.tentMapIcc continuous_tentMapIcc)^[n] K ∈ 𝒱 := by
    apply hv_sub
    rw [hyperspaceMap_iterate]
    refine ⟨?_, fun V hV_in ↦ ?_⟩
    · rw [coe_hyperspaceMap]
      rintro _ ⟨_, ⟨⟨U, V'⟩, rfl⟩, rfl⟩
      rw [hfx U V']
      exact subset_sUnion_of_mem V'.2 (hy V')
    · rw [coe_hyperspaceMap]
      refine ⟨y ⟨V, hV_in⟩, ⟨x ⟨U₀, hU₀⟩ ⟨V, hV_in⟩,
        ⟨(⟨U₀, hU₀⟩, ⟨V, hV_in⟩), rfl⟩, hfx ⟨U₀, hU₀⟩ ⟨V, hV_in⟩⟩, hy ⟨V, hV_in⟩⟩
  exact ⟨(hyperspaceMap Dynamics.tentMapIcc continuous_tentMapIcc)^[n] K,
    ⟨K, hK_mem, rfl⟩, hfK_mem⟩

/-- Canonical isometric probe $\Phi : [0, 1] \to \mathbb{R}^1$ embedding $x \in [0, 1]$ as
$(x) \in \mathbb{R}^1$. -/
noncomputable def unitIntervalProbe (x : Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (x : ℝ)

/-- Joint non-vacuity and concrete infinite-metric-space theorem: on $[0, 1]$, the hyperspace tent
map $\bar{T}$ simultaneously satisfies dense periodic compact sets, positive-time topological
transitivity, and all three conditions of `IsHyperspaceDescriptivelyChaotic`. -/
theorem tentMapIcc_hyperspace_descriptivelyChaotic :
    Dense (hyperspacePeriodicSets Dynamics.tentMapIcc continuous_tentMapIcc) ∧
      IsPosTopologicallyTransitive
        (hyperspaceMap Dynamics.tentMapIcc continuous_tentMapIcc) ∧
      IsHyperspaceDescriptivelyChaotic
        Dynamics.tentMapIcc continuous_tentMapIcc unitIntervalProbe := by
  have hdense_per : Dense (hyperspacePeriodicSets Dynamics.tentMapIcc continuous_tentMapIcc) :=
    dense_hyperspacePeriodicSets_of_dense_periodicPts continuous_tentMapIcc
      Dynamics.isMetricDevaneyChaotic_tentMapIcc.dense_periodicPts
  have hpos_trans : IsPosTopologicallyTransitive
      (hyperspaceMap Dynamics.tentMapIcc continuous_tentMapIcc) :=
    isPosTopologicallyTransitive_of_isTopologicallyMixing
      isTopologicallyMixing_hyperspaceMap_tentMapIcc
  refine ⟨hdense_per, hpos_trans,
    dense_hyperspaceDescriptivePeriodicSets_of_dense_periodicSets _ _ _ hdense_per,
    isHyperspaceDescriptivelyTransitive_of_posTopologicallyTransitive _ _ _ hpos_trans, ?_⟩
  obtain ⟨δ, hδ, hsens⟩ :=
    Dynamics.hasSensitiveDependence_iff_exists_gt.1 Dynamics.hasSensitiveDependence_tentMapIcc
  refine ⟨δ, hδ, fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨y, hxy, n, hsep⟩ := hsens x₀ (min r δ) (lt_min hr hδ)
  have hyU : y ∈ U := hball (by simpa [Metric.mem_ball, dist_comm] using (lt_min_iff.1 hxy).1)
  have hn_pos : 1 ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Function.iterate_zero, id_eq] at hsep
      linarith [(lt_min_iff.1 hxy).2]
    · exact Nat.one_le_iff_ne_zero.2 hn0
  refine ⟨{x₀}, by simpa [hyperspaceExtension] using singleton_subset_iff.2 hx₀,
    {y}, by simpa [hyperspaceExtension] using singleton_subset_iff.2 hyU, n, hn_pos, ?_⟩
  rw [hyperspaceMap_iterate]
  have hdesc1 : completeDescription unitIntervalProbe
      ((hyperspaceMap (Dynamics.tentMapIcc^[n]) (continuous_tentMapIcc.iterate n) {x₀} :
        NonemptyCompacts (Icc (0 : ℝ) 1)) : Set (Icc (0 : ℝ) 1)) =
      {unitIntervalProbe (Dynamics.tentMapIcc^[n] x₀)} := by
    simp [coe_hyperspaceMap]
  have hdesc2 : completeDescription unitIntervalProbe
      ((hyperspaceMap (Dynamics.tentMapIcc^[n]) (continuous_tentMapIcc.iterate n) {y} :
        NonemptyCompacts (Icc (0 : ℝ) 1)) : Set (Icc (0 : ℝ) 1)) =
      {unitIntervalProbe (Dynamics.tentMapIcc^[n] y)} := by
    simp [coe_hyperspaceMap]
  rw [← descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc hdesc1 hdesc2,
    descriptiveDist_of_completeDescription_singletons hdesc1 hdesc2,
    unitIntervalProbe, unitIntervalProbe, PiLp.dist_single_same, ← Subtype.dist_eq]
  exact hsep

end Papers.arxiv_2501_02585

end
