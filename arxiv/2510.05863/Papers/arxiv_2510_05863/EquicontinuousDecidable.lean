module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2510_05863.KoopmanHaltingRE

/-!
# Equicontinuous Symbolic Dynamical Systems and Finite-Dimensional Koopman Cyclic Subspaces

This module formalizes the dynamical and operator-theoretic core of Section 4 (Definition 3 and
Theorem 2, Part 1, together with the periodic resolvent closed-form reduction and Cantor-space
benchmarks) of Caravelli–Delvenne (`arXiv:2510.05863v1`):

1. **Equicontinuity of a discrete-time dynamical system (`IsEquicontinuousDyn`)**:
   A map $F : X \to X$ on a pseudometric space $X$ is equicontinuous if for every $\varepsilon > 0$
   there exists $\delta > 0$ such that $d(x, x') < \delta \implies \forall n \in \mathbb{N},\;
   d(F^{[n]}(x), F^{[n]}(x')) < \varepsilon$, proved equivalent to Mathlib's
   `UniformEquicontinuous (fun n : ℕ ↦ F^[n])` and (on compact spaces)
   `Equicontinuous (fun n : ℕ ↦ F^[n])`.
2. **Prefix-modulus characterization and preimage/iterate periodicity on Cantor space**:
   On `ℕ → α` over a discrete alphabet `α` equipped with Mathlib's dyadic ultrametric
   `PiNat.metricSpace`:
   - Every piecewise-constant continuous observable $g \in C(\mathbb{N} \to \alpha, \mathbb{C})$
     (`IsPiecewiseConstant`) depends on finitely many prefix coordinates, proved equivalent to
     `IsLocallyConstant` when `α` is compact discrete (`isPiecewiseConstant_iff_isLocallyConstant`).
   - Equicontinuity of $F$ is equivalent to the metric-free prefix-modulus condition that for every
     $\ell \in \mathbb{N}$ there exists $N \in \mathbb{N}$ such that agreeing on coordinates $< N$
     implies all forward iterates $F^{[n]}$ agree on coordinates $< \ell$
     (`exists_prefix_modulus_of_isEquicontinuous`, `isEquicontinuousDyn_cantor_iff`).
   - When `α` is finite, iterated preimages $(F^{[n]})^{-1}(\mathrm{wordCylinder}\,w)$ eventually
     repeat (`exists_iterate_preimage_eq_of_isEquicontinuous`), the Koopman iterate sequence
     $n \mapsto \mathcal{K}^n g$ of any piecewise-constant observable is eventually periodic
     (`exists_koopmanCLM_pow_eq_of_isEquicontinuous`), and the cyclic subspace
     $\mathrm{span}_{\mathbb{C}}\{ \mathcal{K}^n g \mid n \in \mathbb{N} \}$ is finite-dimensional
     (`finiteDimensional_koopmanCyclicSpan`).
3. **Closed-form periodic resolvent formula (`koopmanResolvent_eq_periodic_sum`)**:
   Whenever $\mathcal{K}^{n_0} g = \mathcal{K}^{m_0} g$ with $n_0 < m_0$ (period $p = m_0 - n_0$)
   and $1 < \|\mu\|$, folding the Neumann series tail yields the exact finite sum
   $$(\mu I - \mathcal{K})^{-1} g = \mu^{-1} \sum_{n=0}^{n_0 - 1} \mu^{-n} \mathcal{K}^n g
     + \mu^{-1} (1 - \mu^{-p})^{-1} \sum_{r=0}^{p - 1} \mu^{-(n_0 + r)} \mathcal{K}^{n_0 + r} g.$$
4. **Cantor-space equicontinuity benchmarks**:
   On `ℕ → Bool`, every coordinate-flip homeomorphism `PiNat.flipAt k` is equicontinuous
   (`isEquicontinuousDyn_flipAt`), whereas the one-sided shift `x ↦ (n ↦ x (n + 1))` is not
   equicontinuous (`not_isEquicontinuousDyn_shift`).

Downstream sibling modules construct the effective piecewise-constant observable algebra on
`ℕ → Bool` and establish computability of the cyclic dimension and decidability of
`KoopmanHaltingProblem` for equicontinuous symbolic systems.

## Main declarations

- `Papers.arxiv_2510_05863.IsEquicontinuousDyn`,
  `Papers.arxiv_2510_05863.isEquicontinuousDyn_iff_uniformEquicontinuous`,
  `Papers.arxiv_2510_05863.isEquicontinuousDyn_iff_equicontinuous`:
  equicontinuity of discrete-time dynamics and equivalence with Mathlib equicontinuity.
- `Papers.arxiv_2510_05863.IsPiecewiseConstant`,
  `Papers.arxiv_2510_05863.isPiecewiseConstant_iff_isLocallyConstant`:
  piecewise-constant continuous observables on sequence spaces and equivalence with local
  constancy over compact discrete alphabets.
- `Papers.arxiv_2510_05863.koopmanCyclicSpan`,
  `Papers.arxiv_2510_05863.koopmanCyclicSpan_eq_span_range_of_pow_eq`,
  `Papers.arxiv_2510_05863.exists_prefix_modulus_of_isEquicontinuous`,
  `Papers.arxiv_2510_05863.isEquicontinuousDyn_cantor_iff`,
  `Papers.arxiv_2510_05863.exists_iterate_preimage_eq_of_isEquicontinuous`,
  `Papers.arxiv_2510_05863.exists_koopmanCLM_pow_eq_of_isEquicontinuous`,
  `Papers.arxiv_2510_05863.finiteDimensional_koopmanCyclicSpan`:
  prefix-modulus characterization, preimage and Koopman iterate periodicity, and
  finite-dimensionality of Koopman cyclic subspaces.
- `Papers.arxiv_2510_05863.koopmanResolvent_eq_periodic_sum`:
  exact finite-sum formula for $(\mu I - \mathcal{K})^{-1} g$ on eventually periodic Koopman
  orbits.
- `Papers.arxiv_2510_05863.isEquicontinuousDyn_flipAt`,
  `Papers.arxiv_2510_05863.not_isEquicontinuousDyn_shift`:
  positive and negative equicontinuity benchmarks on Cantor space `ℕ → Bool`.

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Section 4 (Definition 3
  `Equicontinuity`, Theorem 2 Part 1, and the periodic resolvent reduction).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05863

open scoped Topology BigOperators
open Filter Set Function

/-! ### 1. Equicontinuous dynamical systems -/

section Equicontinuity

variable {X : Type*} [PseudoMetricSpace X]

/-- A discrete-time dynamical system $F : X \to X$ on a pseudometric space $X$ is *equicontinuous*
if for every $\varepsilon > 0$ there exists $\delta > 0$ such that for all $x, x' \in X$ with
$d(x, x') < \delta$, one has $d(F^{[n]}(x), F^{[n]}(x')) < \varepsilon$ for all
$n \in \mathbb{N}$. -/
def IsEquicontinuousDyn (F : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x x' : X⦄, dist x x' < δ → ∀ n : ℕ, dist (F^[n] x) (F^[n] x') < ε

/-- Definitional equality for `IsEquicontinuousDyn`. -/
theorem isEquicontinuousDyn_def (F : X → X) :
    IsEquicontinuousDyn F =
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃x x' : X⦄, dist x x' < δ → ∀ n : ℕ, dist (F^[n] x) (F^[n] x') < ε :=
  rfl

/-- Unfolded characterization of `IsEquicontinuousDyn`. -/
@[simp, grind =]
theorem isEquicontinuousDyn_iff {F : X → X} :
    IsEquicontinuousDyn F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃x x' : X⦄, dist x x' < δ → ∀ n : ℕ, dist (F^[n] x) (F^[n] x') < ε :=
  Iff.rfl

/-- Equivalence between `IsEquicontinuousDyn F` and Mathlib's `UniformEquicontinuous` for the
iterate family `fun n : ℕ ↦ F^[n]`. -/
theorem isEquicontinuousDyn_iff_uniformEquicontinuous {F : X → X} :
    IsEquicontinuousDyn F ↔ UniformEquicontinuous (fun n : ℕ ↦ F^[n]) := by
  rw [isEquicontinuousDyn_iff, Metric.uniformEquicontinuous_iff]

/-- On a compact pseudometric space, `IsEquicontinuousDyn F` is equivalent to Mathlib's
`Equicontinuous (fun n : ℕ ↦ F^[n])`. -/
theorem isEquicontinuousDyn_iff_equicontinuous [CompactSpace X] {F : X → X} :
    IsEquicontinuousDyn F ↔ Equicontinuous (fun n : ℕ ↦ F^[n]) := by
  rw [isEquicontinuousDyn_iff_uniformEquicontinuous]
  exact ⟨UniformEquicontinuous.equicontinuous,
    CompactSpace.uniformEquicontinuous_of_equicontinuous⟩

end Equicontinuity

/-! ### 2. Piecewise-constant observables and finite-dimensional Koopman cyclic subspaces -/

section CantorEquicontinuous

/-- A continuous observable $g \in C(\mathbb{N} \to \alpha, \mathbb{C})$ on a sequence space is
*piecewise constant* if it depends only on finitely many initial coordinates. -/
def IsPiecewiseConstant {α : Type*} [TopologicalSpace α] (g : C(ℕ → α, ℂ)) : Prop :=
  ∃ ℓ : ℕ, ∀ x y : ℕ → α, (∀ i < ℓ, x i = y i) → g x = g y

/-- Definitional equality for `IsPiecewiseConstant`. -/
theorem isPiecewiseConstant_def {α : Type*} [TopologicalSpace α] (g : C(ℕ → α, ℂ)) :
    IsPiecewiseConstant g = ∃ ℓ : ℕ, ∀ x y : ℕ → α, (∀ i < ℓ, x i = y i) → g x = g y := rfl

/-- Unfolded characterization of `IsPiecewiseConstant`. -/
theorem isPiecewiseConstant_iff {α : Type*} [TopologicalSpace α] {g : C(ℕ → α, ℂ)} :
    IsPiecewiseConstant g ↔ ∃ ℓ : ℕ, ∀ x y : ℕ → α, (∀ i < ℓ, x i = y i) → g x = g y :=
  Iff.rfl

/-- On `ℕ → α` over a compact discrete alphabet `α`, a continuous observable $g$ is piecewise
constant iff it is locally constant (`IsLocallyConstant g`). -/
theorem isPiecewiseConstant_iff_isLocallyConstant {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [CompactSpace α] (g : C(ℕ → α, ℂ)) :
    IsPiecewiseConstant g ↔ IsLocallyConstant (g : (ℕ → α) → ℂ) := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hopen : IsOpen (PiNat.cylinder x ℓ) := PiNat.isOpen_cylinder (fun _ ↦ α) x ℓ
    filter_upwards [hopen.mem_nhds (PiNat.self_mem_cylinder x ℓ)] with y hy
    exact hℓ y x (PiNat.mem_cylinder_iff.mp hy)
  · intro hlc
    have hex : ∀ x : ℕ → α, ∃ ℓ : ℕ, ∀ y ∈ PiNat.cylinder x ℓ, g y = g x := by
      intro x
      have hopen : IsOpen (g ⁻¹' {g x}) := hlc.isOpen_fiber (g x)
      obtain ⟨U, ⟨z, ℓ, rfl⟩, hxU, hUsub⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ ↦ α)).exists_subset_of_mem_open rfl hopen
      rw [← PiNat.mem_cylinder_iff_eq.mp hxU] at hUsub
      exact ⟨ℓ, fun y hy ↦ hUsub hy⟩
    choose r hr using hex
    have hcov : (Set.univ : Set (ℕ → α)) ⊆ ⋃ x : ℕ → α, PiNat.cylinder x (r x) :=
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, PiNat.self_mem_cylinder x (r x)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : ℕ → α ↦ PiNat.cylinder x (r x))
      (fun x ↦ PiNat.isOpen_cylinder (fun _ ↦ α) x (r x)) hcov
    refine ⟨t.sup r, fun x y hxy ↦ ?_⟩
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have hle : r z ≤ t.sup r := Finset.le_sup hz
    have hyz : y ∈ PiNat.cylinder z (r z) := by
      rw [PiNat.mem_cylinder_iff] at hxz ⊢
      intro i hi
      rw [← hxy i (hi.trans_le hle), hxz i hi]
    rw [hr z x hxz, hr z y hyz]

/-- The cyclic Koopman subspace $\mathrm{span}_{\mathbb{C}}\{ \mathcal{K}^n g \mid n \in \mathbb{N}
\} \subseteq C(X, \mathbb{C})$ generated by the forward Koopman iterates of an observable $g$. -/
noncomputable def koopmanCyclicSpan {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : C(X, X)) (g : C(X, ℂ)) : Submodule ℂ C(X, ℂ) :=
  Submodule.span ℂ (Set.range fun n : ℕ ↦ ((koopmanCLM F) ^ n) g)

/-- Definitional equality for `koopmanCyclicSpan`. -/
theorem koopmanCyclicSpan_def {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : C(X, X)) (g : C(X, ℂ)) :
    koopmanCyclicSpan F g = Submodule.span ℂ (Set.range fun n : ℕ ↦ ((koopmanCLM F) ^ n) g) := rfl

/-- If $\mathcal{K}^{n_0} g = \mathcal{K}^{m_0} g$ with $n_0 < m_0$, then `koopmanCyclicSpan F g`
equals the finite span of $\{ \mathcal{K}^k g \mid k < m_0 \}$. -/
theorem koopmanCyclicSpan_eq_span_range_of_pow_eq {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (F : C(X, X)) (g : C(X, ℂ)) {n₀ m₀ : ℕ} (hlt : n₀ < m₀)
    (heq : ((koopmanCLM F) ^ n₀) g = ((koopmanCLM F) ^ m₀) g) :
    koopmanCyclicSpan F g =
      Submodule.span ℂ ((fun k : Fin m₀ ↦ ((koopmanCLM F) ^ k.val) g) '' Set.univ) := by
  have hall : ∀ k : ℕ, ∃ j : Fin m₀, ((koopmanCLM F) ^ j.val) g = ((koopmanCLM F) ^ k) g := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hkm : k < m₀
      · exact ⟨⟨k, hkm⟩, rfl⟩
      · push Not at hkm
        have hstep : ((koopmanCLM F) ^ k) g = ((koopmanCLM F) ^ (k - m₀ + n₀)) g := by
          conv_lhs => rw [show k = (k - m₀) + m₀ by omega]
          rw [pow_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp, heq]
        obtain ⟨j, hj⟩ := ih (k - m₀ + n₀) (by omega)
        exact ⟨j, hj.trans hstep.symm⟩
  rw [koopmanCyclicSpan_def]
  refine le_antisymm ?_ ?_
  · refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := hall k
    exact ⟨j, Set.mem_univ _, hj⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨j, _, rfl⟩
    exact ⟨j.val, rfl⟩

section CantorMetric

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

attribute [local instance] PiNat.metricSpace

/-- Prefix modulus for equicontinuous maps on `ℕ → α` over a discrete alphabet `α` (equipped with
`PiNat.metricSpace`): for every `ℓ : ℕ` there exists `N : ℕ` such that agreeing on `< N` implies
all forward iterates agree on `< ℓ`. -/
theorem exists_prefix_modulus_of_isEquicontinuous {F : (ℕ → α) → (ℕ → α)}
    (hF : IsEquicontinuousDyn F) (ℓ : ℕ) :
    ∃ N : ℕ, ∀ ⦃x y : ℕ → α⦄, (∀ i < N, x i = y i) →
      ∀ n : ℕ, ∀ i < ℓ, (F^[n] x) i = (F^[n] y) i := by
  have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ ℓ := by positivity
  obtain ⟨δ, hδ, hmod⟩ := hF _ hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < δ :=
    exists_pow_lt_of_lt_one hδ (by norm_num)
  refine ⟨N, fun x y hxy n i hi ↦ ?_⟩
  have hdist : dist x y < δ := by
    have hmem : y ∈ PiNat.cylinder x N :=
      PiNat.mem_cylinder_iff.mpr fun j hj ↦ (hxy j hj).symm
    have hle : dist y x ≤ (1 / 2 : ℝ) ^ N := PiNat.mem_cylinder_iff_dist_le.mp hmem
    rw [dist_comm] at hle
    exact hle.trans_lt hN
  have hFn : dist (F^[n] x) (F^[n] y) < (1 / 2 : ℝ) ^ ℓ := hmod hdist n
  exact PiNat.apply_eq_of_dist_lt hFn hi.le

/-- Metric-free prefix-modulus characterization of `IsEquicontinuousDyn` on `ℕ → α` over a discrete
alphabet `α` (with respect to `PiNat.metricSpace`): `F` is equicontinuous if and only if for every
output prefix length `ℓ : ℕ` there exists an input prefix length `N : ℕ` such that agreeing on
`< N` forces all iterates `F^[n]` to agree on `< ℓ`. -/
theorem isEquicontinuousDyn_cantor_iff {F : (ℕ → α) → (ℕ → α)} :
    IsEquicontinuousDyn F ↔
      ∀ ℓ : ℕ, ∃ N : ℕ, ∀ ⦃x y : ℕ → α⦄, (∀ i < N, x i = y i) →
        ∀ n : ℕ, ∀ i < ℓ, (F^[n] x) i = (F^[n] y) i := by
  refine ⟨fun hF ↦ exists_prefix_modulus_of_isEquicontinuous hF, fun h ↦ ?_⟩
  rw [isEquicontinuousDyn_iff]
  intro ε hε
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ < ε :=
    exists_pow_lt_of_lt_one hε (by norm_num)
  obtain ⟨N, hN⟩ := h ℓ
  refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun x x' hx n ↦ ?_⟩
  have hagree : ∀ i < N, x i = x' i :=
    fun i hi ↦ PiNat.apply_eq_of_dist_lt hx hi.le
  have hmem : F^[n] x' ∈ PiNat.cylinder (F^[n] x) ℓ :=
    PiNat.mem_cylinder_iff.mpr fun i hi ↦ (hN hagree n i hi).symm
  have hle : dist (F^[n] x') (F^[n] x) ≤ (1 / 2 : ℝ) ^ ℓ :=
    PiNat.mem_cylinder_iff_dist_le.mp hmem
  rw [dist_comm] at hle
  exact hle.trans_lt hℓ

variable [Finite α]

/-- For an equicontinuous map $F : (\mathbb{N} \to \alpha) \to (\mathbb{N} \to \alpha)$ on Cantor
space over a finite discrete alphabet $\alpha$, and any cylinder $A = \mathrm{wordCylinder}\,w$,
the sequence of iterated preimages $n \mapsto (F^{[n]})^{-1}(A)$ is eventually periodic: there
exist $n < m$ such that $(F^{[n]})^{-1}(A) = (F^{[m]})^{-1}(A)$. -/
theorem exists_iterate_preimage_eq_of_isEquicontinuous {F : (ℕ → α) → (ℕ → α)}
    (hF : IsEquicontinuousDyn F) (w : List α) :
    ∃ n m : ℕ, n < m ∧ (F^[n]) ⁻¹' PiNat.wordCylinder w = (F^[m]) ⁻¹' PiNat.wordCylinder w := by
  classical
  obtain ⟨N, hN⟩ := exists_prefix_modulus_of_isEquicontinuous hF w.length
  rcases isEmpty_or_nonempty α with hE | ⟨⟨a₀⟩⟩
  · refine ⟨0, 1, Nat.zero_lt_one, ?_⟩
    ext x; exact (IsEmpty.false (x 0)).elim
  · let pad : (Fin N → α) → (ℕ → α) := fun u i ↦ if h : i < N then u ⟨i, h⟩ else a₀
    let sig : ℕ → ((Fin N → α) → Bool) := fun n u ↦
      decide (F^[n] (pad u) ∈ PiNat.wordCylinder w)
    have hnotinj : ¬ Function.Injective sig := fun hinj ↦
      absurd (Finite.of_injective sig hinj) Infinite.not_finite
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨n₁, n₂, hsig, hne⟩ := hnotinj
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hsig.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    refine ⟨n₁, n₂, hlt, ?_⟩
    ext x
    simp only [Set.mem_preimage]
    let u : Fin N → α := fun i ↦ x i.val
    have hagree : ∀ i < N, x i = pad u i := fun i hi ↦ by simp [pad, u, hi]
    have h1 : F^[n₁] x ∈ PiNat.wordCylinder w ↔ F^[n₁] (pad u) ∈ PiNat.wordCylinder w := by
      simp only [PiNat.mem_wordCylinder_iff]
      exact forall₂_congr fun i hi ↦ by rw [hN hagree n₁ i hi]
    have h2 : F^[n₂] x ∈ PiNat.wordCylinder w ↔ F^[n₂] (pad u) ∈ PiNat.wordCylinder w := by
      simp only [PiNat.mem_wordCylinder_iff]
      exact forall₂_congr fun i hi ↦ by rw [hN hagree n₂ i hi]
    have hbool : decide (F^[n₁] (pad u) ∈ PiNat.wordCylinder w) =
        decide (F^[n₂] (pad u) ∈ PiNat.wordCylinder w) := congrFun hsig u
    rw [h1, h2]
    exact decide_eq_decide.mp hbool

/-- For an equicontinuous continuous map $F$ on Cantor space $\mathbb{N} \to \alpha$ over a finite
discrete alphabet $\alpha$ and any piecewise-constant continuous observable
$g \in C(\mathbb{N} \to \alpha, \mathbb{C})$, the sequence of Koopman iterates
$n \mapsto \mathcal{K}^n g$ is eventually periodic: there exist $n < m$ such that
$\mathcal{K}^n g = \mathcal{K}^m g$. -/
theorem exists_koopmanCLM_pow_eq_of_isEquicontinuous (F : C(ℕ → α, ℕ → α))
    (hF : IsEquicontinuousDyn (F : (ℕ → α) → (ℕ → α)))
    (g : C(ℕ → α, ℂ)) (hg : IsPiecewiseConstant g) :
    ∃ n m : ℕ, n < m ∧ ((koopmanCLM F) ^ n) g = ((koopmanCLM F) ^ m) g := by
  obtain ⟨ℓ, hℓ⟩ := hg
  obtain ⟨N, hN⟩ := exists_prefix_modulus_of_isEquicontinuous hF ℓ
  rcases isEmpty_or_nonempty α with hE | ⟨⟨a₀⟩⟩
  · refine ⟨0, 1, Nat.zero_lt_one, ?_⟩
    ext x; exact (IsEmpty.false (x 0)).elim
  · let pad : (Fin N → α) → (ℕ → α) := fun u i ↦ if h : i < N then u ⟨i, h⟩ else a₀
    let state : ℕ → ((Fin N → α) → (Fin ℓ → α)) := fun n u j ↦ (F^[n] (pad u)) j.val
    have hnotinj : ¬ Function.Injective state := fun hinj ↦
      absurd (Finite.of_injective state hinj) Infinite.not_finite
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨n₁, n₂, hst, hne⟩ := hnotinj
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hst.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    refine ⟨n₁, n₂, hlt, ?_⟩
    ext x
    rw [koopmanCLM_pow_apply, koopmanCLM_pow_apply]
    let u : Fin N → α := fun i ↦ x i.val
    have hagree : ∀ i < N, x i = pad u i := fun i hi ↦ by simp [pad, u, hi]
    apply hℓ
    intro i hi
    have h1 := hN hagree n₁ i hi
    have h2 := hN hagree n₂ i hi
    have h3 : (F^[n₁] (pad u)) i = (F^[n₂] (pad u)) i :=
      congrFun (congrFun hst u) ⟨i, hi⟩
    rw [h1, h3, ← h2]

/-- For any equicontinuous continuous map $F$ on Cantor space $\mathbb{N} \to \alpha$ over a finite
discrete alphabet $\alpha$ and any piecewise-constant continuous observable
$g \in C(\mathbb{N} \to \alpha, \mathbb{C})$, the Koopman cyclic subspace
$\mathrm{span}_{\mathbb{C}}\{ g, \mathcal{K} g, \mathcal{K}^2 g, \dots \}$ is finite-dimensional. -/
theorem finiteDimensional_koopmanCyclicSpan (F : C(ℕ → α, ℕ → α))
    (hF : IsEquicontinuousDyn (F : (ℕ → α) → (ℕ → α)))
    (g : C(ℕ → α, ℂ)) (hg : IsPiecewiseConstant g) :
    FiniteDimensional ℂ (koopmanCyclicSpan F g) := by
  obtain ⟨n₀, m₀, hlt, heq⟩ := exists_koopmanCLM_pow_eq_of_isEquicontinuous F hF g hg
  rw [koopmanCyclicSpan_eq_span_range_of_pow_eq F g hlt heq]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_univ.image _)

end CantorMetric

/-- Closed-form finite-sum formula for $(\mu I - \mathcal{K})^{-1} g$ when $\mathcal{K}^{n_0} g =
\mathcal{K}^{m_0} g$ ($n_0 < m_0$, period $p = m_0 - n_0 \ge 1$) and $\|\mu\| > 1$:
$$(\mu I - \mathcal{K})^{-1} g = \mu^{-1} \sum_{n=0}^{n_0 - 1} \mu^{-n} \mathcal{K}^n g
  + \mu^{-1} (1 - \mu^{-p})^{-1} \sum_{r=0}^{p - 1} \mu^{-(n_0 + r)} \mathcal{K}^{n_0 + r} g.$$ -/
theorem koopmanResolvent_eq_periodic_sum {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : C(X, X)) {μ : ℂ} (hμ : 1 < ‖μ‖) (g : C(X, ℂ)) {n₀ m₀ : ℕ} (hlt : n₀ < m₀)
    (heq : ((koopmanCLM F) ^ n₀) g = ((koopmanCLM F) ^ m₀) g) :
    let p := m₀ - n₀
    koopmanResolvent F μ g =
      μ⁻¹ • (∑ n ∈ Finset.range n₀, (μ⁻¹) ^ n • ((koopmanCLM F) ^ n) g +
        (1 - (μ⁻¹) ^ p)⁻¹ •
          ∑ r ∈ Finset.range p, (μ⁻¹) ^ (n₀ + r) • ((koopmanCLM F) ^ (n₀ + r)) g) := by
  intro p
  have hp : 0 < p := by omega
  have hm₀ : n₀ + p = m₀ := by omega
  have hper : ∀ k : ℕ,
      ((koopmanCLM F) ^ (n₀ + k)) g = ((koopmanCLM F) ^ (n₀ + k % p)) g := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hkp : k < p
      · rw [Nat.mod_eq_of_lt hkp]
      · push Not at hkp
        have hstep : ((koopmanCLM F) ^ (n₀ + k)) g = ((koopmanCLM F) ^ (n₀ + (k - p))) g := by
          have hk : n₀ + k = (k - p) + m₀ := by omega
          have hk' : n₀ + (k - p) = (k - p) + n₀ := by omega
          rw [hk, hk', pow_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp, heq]
        rw [hstep, ih (k - p) (by omega), Nat.mod_eq_sub_mod hkp]
  have hsum := summable_inv_pow_smul_koopmanCLM_pow_apply F hμ g
  rw [koopmanResolvent_apply_eq_tsum F hμ g]
  congr 1
  rw [← hsum.sum_add_tsum_nat_add n₀]
  congr 1
  have htail_sum : Summable fun k : ℕ ↦ (μ⁻¹) ^ (k + n₀) • ((koopmanCLM F) ^ (k + n₀)) g :=
    (summable_nat_add_iff n₀).mpr hsum
  set T : C(X, ℂ) := ∑' k : ℕ, (μ⁻¹) ^ (k + n₀) • ((koopmanCLM F) ^ (k + n₀)) g
  have h1_ne : 1 - (μ⁻¹) ^ p ≠ 0 := by
    intro h0
    have heq1 : (μ⁻¹) ^ p = 1 := (sub_eq_zero.mp h0).symm
    have hnorm1 : (‖μ‖⁻¹) ^ p = 1 := by
      simpa [norm_pow, norm_inv] using congrArg norm heq1
    have hlt1 : (‖μ‖⁻¹) ^ p < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hμ) hp.ne'
    linarith
  have htelescope : (1 - (μ⁻¹) ^ p) • T =
      ∑ r ∈ Finset.range p, (μ⁻¹) ^ (n₀ + r) • ((koopmanCLM F) ^ (n₀ + r)) g := by
    have hshift := htail_sum.sum_add_tsum_nat_add p
    have hshift_tail :
        (∑' k : ℕ, (μ⁻¹) ^ (k + p + n₀) • ((koopmanCLM F) ^ (k + p + n₀)) g) =
          (μ⁻¹) ^ p • T := by
      have hterm_eq : ∀ k : ℕ,
          (μ⁻¹) ^ (k + p + n₀) • ((koopmanCLM F) ^ (k + p + n₀)) g =
            (μ⁻¹) ^ p • ((μ⁻¹) ^ (k + n₀) • ((koopmanCLM F) ^ (k + n₀)) g) := fun k ↦ by
        have hk1 : k + p + n₀ = n₀ + (k + p) := by omega
        have hk2 : k + n₀ = n₀ + k := by omega
        rw [hk1, hk2, hper (k + p), Nat.add_mod_right, ← hper k, smul_smul, ← pow_add]
        congr 2; omega
      simp_rw [hterm_eq]
      exact (htail_sum.hasSum.const_smul ((μ⁻¹) ^ p)).tsum_eq
    rw [hshift_tail] at hshift
    rw [sub_smul, one_smul, sub_eq_iff_eq_add]
    refine hshift.symm.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.add_comm r n₀]
  rw [← htelescope, smul_smul, inv_mul_cancel₀ h1_ne, one_smul]

end CantorEquicontinuous

/-! ### 3. Equicontinuity benchmarks on Cantor space `ℕ → Bool` -/

section CantorBenchmarks

attribute [local instance] PiNat.metricSpace

/-- Positive benchmark on Cantor space `ℕ → Bool`: every coordinate-flip homeomorphism
`PiNat.flipAt k` is equicontinuous. -/
theorem isEquicontinuousDyn_flipAt (k : ℕ) :
    IsEquicontinuousDyn (PiNat.flipAt k : (ℕ → Bool) → (ℕ → Bool)) := by
  rw [isEquicontinuousDyn_cantor_iff]
  intro ℓ
  refine ⟨ℓ, fun x y hxy n i hi ↦ ?_⟩
  induction n with
  | zero => exact hxy i hi
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases eq_or_ne i k with rfl | hne
    · rw [PiNat.flipAt_apply_self, PiNat.flipAt_apply_self, ih]
    · rw [PiNat.flipAt_apply_of_ne hne, PiNat.flipAt_apply_of_ne hne, ih]

/-- Negative benchmark on Cantor space `ℕ → Bool`: the one-sided shift `x ↦ (n ↦ x (n + 1))`
is not equicontinuous (exhibiting sensitivity to initial conditions). -/
theorem not_isEquicontinuousDyn_shift :
    ¬ IsEquicontinuousDyn (fun (x : ℕ → Bool) (n : ℕ) ↦ x (n + 1)) := by
  let S : (ℕ → Bool) → (ℕ → Bool) := fun x n ↦ x (n + 1)
  have hiter : ∀ (m : ℕ) (x : ℕ → Bool) (i : ℕ), (S^[m] x) i = x (i + m) := by
    intro m
    induction m with
    | zero => intro x i; rfl
    | succ m ih =>
      intro x i
      rw [Function.iterate_succ_apply, ih (S x) i]
      rfl
  rw [isEquicontinuousDyn_cantor_iff]
  intro h
  obtain ⟨N, hN⟩ := h 1
  let x₀ : ℕ → Bool := fun _ ↦ false
  let y₀ : ℕ → Bool := Function.update x₀ N true
  have hagree : ∀ i < N, x₀ i = y₀ i :=
    fun i hi ↦ (Function.update_of_ne hi.ne true x₀).symm
  have h0 := hN hagree N 0 Nat.zero_lt_one
  rw [hiter N x₀ 0, hiter N y₀ 0, Nat.zero_add] at h0
  simp [x₀, y₀] at h0

end CantorBenchmarks

end Papers.arxiv_2510_05863
