module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdenebayar Bayarmagnai, Fatemeh Mohammadi,
   Rémi Prébet, "Beyond Affine Loops: A Geometric Approach to Program Synthesis",
   arXiv:2505.00620 (v1), https://arxiv.org/abs/2505.00620v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial Loops, Invariant Sets, and Structured Coefficient Varieties

This module formalizes the foundational objects and definitions from the preliminaries and
loop-to-system formulation of Bayarmagnai, Mohammadi, and Prébet (`arXiv:2505.00620v1`).

## Main declarations

- `Papers.arxiv_2505_00620.polyEvalMap` and `Papers.arxiv_2505_00620.IsPolynomialMap`:
  evaluation of a tuple of multivariate polynomials as an affine map and the predicate of being
  a polynomial map.
- `Papers.arxiv_2505_00620.IsAlgebraicVariety`: affine algebraic varieties as common zero loci
  of polynomial ideals, together with finite-generator equivalence via Hilbert's basis theorem.
- `Papers.arxiv_2505_00620.invariantSet` and `Papers.arxiv_2505_00620.iterPreimage`:
  the forward-invariant subset $S_{(F, X)}$ of a set $X$ under a self-map $F$, and its finite
  preimage approximants $X_m = \bigcap_{k \le m} F^{-k}(X)$.
- `Papers.arxiv_2505_00620.PolynomialLoop`, `Papers.arxiv_2505_00620.IsLoopInvariant`, and
  `Papers.arxiv_2505_00620.invariantIdeal`: polynomial while-loops
  $\mathcal{L}(\mathbf{a}, h, F)$, guarded polynomial invariants, and the invariant ideal
  $I_{\mathcal{L}(\mathbf{a}, h, F)}$.
- `Papers.arxiv_2505_00620.structuredUpdate`, `Papers.arxiv_2505_00620.structuredMap`,
  `Papers.arxiv_2505_00620.structuredLoop`, and `Papers.arxiv_2505_00620.coeffVariety`:
  template-structured polynomial update maps $F_{\mathbf{f}, \mathbf{b}}$ and the target
  coefficient set $\mathscr{C}(\mathbf{a}, h, \mathbf{f}; \mathbf{g})$.

## Source correspondence

- `arXiv.tex`, lines 215–238 (`arXiv:2505.00620v1`): polynomial loops
  $\mathcal{L}(\mathbf{a}, h, F)$ and unguarded loops $\mathcal{L}(\mathbf{a}, 1, F)$.
- `arXiv.tex`, lines 293–301 (`arXiv:2505.00620v1`): ideals, finite generation, algebraic
  varieties $\mathbf{V}(S) = \mathbf{V}(\langle S \rangle)$, and polynomial maps.
- `arXiv.tex`, lines 304–311: `invariantSet`.
- `arXiv.tex`, lines 316–320 (`\label{prop:stabilization}` setup): `iterPreimage`.
- `arXiv.tex`, lines 368–375: `IsLoopInvariant`.
- `arXiv.tex`, lines 376–380: `invariantIdeal`.
- `arXiv.tex`, lines 382–386: `structuredUpdate` and `structuredMap`.
- `arXiv.tex`, lines 389–398: `coeffVariety`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00620

noncomputable section

/-! ### Polynomial maps and affine algebraic varieties -/

section PolynomialMapsAndVarieties

variable (K : Type*) [CommSemiring K] {k σ τ : Type*} [CommSemiring k] [Algebra k K]

/-- The affine map `(σ → K) → (τ → K)` induced by evaluating a family of multivariate polynomials
`F : τ → MvPolynomial σ k` at points in `σ → K`. -/
def polyEvalMap (F : τ → MvPolynomial σ k) (x : σ → K) : τ → K :=
  fun i ↦ MvPolynomial.aeval x (F i)

theorem polyEvalMap_def (F : τ → MvPolynomial σ k) (x : σ → K) :
    polyEvalMap K F x = fun i ↦ MvPolynomial.aeval x (F i) := by
  rfl

@[simp]
theorem polyEvalMap_apply (F : τ → MvPolynomial σ k) (x : σ → K) (i : τ) :
    polyEvalMap K F x i = MvPolynomial.aeval x (F i) := by
  rfl

end PolynomialMapsAndVarieties

section SameCoeffEval

variable {K σ τ : Type*} [CommSemiring K]

/-- Specialization of `polyEvalMap_apply` when polynomials and points share the same ring `K`. -/
theorem polyEvalMap_self_apply (F : τ → MvPolynomial σ K) (x : σ → K) (i : τ) :
    polyEvalMap K F x i = MvPolynomial.eval x (F i) := by
  simp

theorem polyEvalMap_map_algebraMap {k : Type*} [CommSemiring k] [Algebra k K]
    (F : τ → MvPolynomial σ k) :
    polyEvalMap K (fun i ↦ MvPolynomial.map (algebraMap k K) (F i)) = polyEvalMap K F := by
  funext x i
  simp [polyEvalMap_apply, MvPolynomial.aeval_def]

/-- A map `(σ → K) → (τ → K)` is a polynomial map if its coordinate functions are given by
evaluating multivariate polynomials over `K`. -/
def IsPolynomialMap (Φ : (σ → K) → (τ → K)) : Prop :=
  ∃ F : τ → MvPolynomial σ K, Φ = polyEvalMap K F

theorem isPolynomialMap_def (Φ : (σ → K) → (τ → K)) :
    IsPolynomialMap Φ ↔ ∃ F : τ → MvPolynomial σ K, Φ = polyEvalMap K F := by
  rfl

theorem isPolynomialMap_polyEvalMap (F : τ → MvPolynomial σ K) :
    IsPolynomialMap (polyEvalMap K F) :=
  ⟨F, rfl⟩

end SameCoeffEval

section AlgebraicVarieties

variable {K σ : Type*} [Field K]

/-- A subset `X ⊆ (σ → K)` is an affine algebraic variety (algebraic set) if it is closed in
`AlgebraicGeometry.affineZariskiTopology K σ` — equivalently, the common zero locus
`MvPolynomial.zeroLocus K I` of an ideal `I` in `MvPolynomial σ K`. -/
def IsAlgebraicVariety (X : Set (σ → K)) : Prop :=
  @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) X

/-- Equivalence between `IsAlgebraicVariety` and Zariski closedness in
`AlgebraicGeometry.affineZariskiTopology K σ`. -/
theorem isAlgebraicVariety_iff_isClosed_affineZariski (X : Set (σ → K)) :
    IsAlgebraicVariety X ↔
      @IsClosed (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) X := by
  rfl

theorem isAlgebraicVariety_def (X : Set (σ → K)) :
    IsAlgebraicVariety X ↔ ∃ I : Ideal (MvPolynomial σ K), X = MvPolynomial.zeroLocus K I := by
  rw [IsAlgebraicVariety, AlgebraicGeometry.isClosed_affineZariski_iff]
  exact exists_congr fun _ ↦ eq_comm

theorem isAlgebraicVariety_zeroLocus (I : Ideal (MvPolynomial σ K)) :
    IsAlgebraicVariety (MvPolynomial.zeroLocus K I) :=
  AlgebraicGeometry.isClosed_affineZariski_zeroLocus I

/-- The common zero locus of a set `S` of polynomials coincides with the zero locus of the ideal
generated by `S` (`arXiv.tex`, line 298: $\mathbf{V}(S) = \mathbf{V}(\langle S \rangle)$). -/
theorem setOf_eval_eq_zero_eq_zeroLocus_span (S : Set (MvPolynomial σ K)) :
    {x : σ → K | ∀ p ∈ S, MvPolynomial.eval x p = 0} =
      MvPolynomial.zeroLocus K (Ideal.span S) := by
  ext x
  simp [MvPolynomial.zeroLocus_span]

/-- By Hilbert's basis theorem, a subset of `σ → K` (for finite `σ`) is an algebraic variety if
and only if it is the common zero locus of finitely many polynomials (`arXiv.tex`, lines 295–298).
-/
theorem isAlgebraicVariety_iff_exists_finset [Finite σ] (X : Set (σ → K)) :
    IsAlgebraicVariety X ↔
      ∃ S : Finset (MvPolynomial σ K),
        X = MvPolynomial.zeroLocus K (Ideal.span (S : Set (MvPolynomial σ K))) := by
  rw [isAlgebraicVariety_def]
  constructor
  · rintro ⟨I, rfl⟩
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
    exact ⟨S, by rw [← hS]⟩
  · rintro ⟨S, rfl⟩
    exact ⟨Ideal.span (S : Set (MvPolynomial σ K)), rfl⟩

end AlgebraicVarieties

/-! ### Invariant sets and iterated preimages -/

section InvariantSet

variable {α : Type*}

/-- The forward-invariant set
$S_{(F, X)} = \{x \in X \mid \forall m \in \mathbb{N}, F^{(m)}(x) \in X\}$ of a subset `X` under
iterates of a map `F` (`arXiv.tex`, lines 304–311). -/
def invariantSet (F : α → α) (X : Set α) : Set α :=
  {x ∈ X | ∀ m : ℕ, (F^[m]) x ∈ X}

theorem invariantSet_def (F : α → α) (X : Set α) :
    invariantSet F X = {x ∈ X | ∀ m : ℕ, (F^[m]) x ∈ X} := by
  rfl

@[simp]
theorem mem_invariantSet_iff {F : α → α} {X : Set α} {x : α} :
    x ∈ invariantSet F X ↔ ∀ m : ℕ, (F^[m]) x ∈ X :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h 0, h⟩⟩

theorem invariantSet_subset (F : α → α) (X : Set α) : invariantSet F X ⊆ X :=
  fun _ hx ↦ (mem_invariantSet_iff.mp hx) 0

theorem mapsTo_invariantSet (F : α → α) (X : Set α) :
    Set.MapsTo F (invariantSet F X) (invariantSet F X) := by
  intro x hx
  rw [mem_invariantSet_iff] at hx ⊢
  intro m
  simpa only [Function.iterate_succ_apply] using hx (m + 1)

/-- `invariantSet F X` contains every `F`-invariant subset `Y ⊆ X`. -/
theorem invariantSet_maximal {F : α → α} {X Y : Set α}
    (hYX : Y ⊆ X) (hF : Set.MapsTo F Y Y) : Y ⊆ invariantSet F X := by
  intro x hx
  rw [mem_invariantSet_iff]
  intro m
  exact hYX (hF.iterate m hx)

/-- `invariantSet F` distributes over arbitrary intersections (`arXiv.tex`, line 416). -/
theorem invariantSet_iInter {ι : Type*} (F : α → α) (X : ι → Set α) :
    invariantSet F (⋂ i, X i) = ⋂ i, invariantSet F (X i) := by
  ext x
  simp only [mem_invariantSet_iff, Set.mem_iInter]
  exact forall_comm

theorem invariantSet_inter (F : α → α) (X Y : Set α) :
    invariantSet F (X ∩ Y) = invariantSet F X ∩ invariantSet F Y := by
  ext x
  simp [forall_and]

/-- The $m$-step preimage intersection $X_m = X \cap F^{-1}(X) \cap \dots \cap F^{-m}(X)$
approximating `invariantSet F X` from outside (`arXiv.tex`, line 316). -/
def iterPreimage (F : α → α) (X : Set α) (m : ℕ) : Set α :=
  ⋂ k ≤ m, (F^[k]) ⁻¹' X

theorem iterPreimage_def (F : α → α) (X : Set α) (m : ℕ) :
    iterPreimage F X m = ⋂ k ≤ m, (F^[k]) ⁻¹' X := by
  rfl

@[simp]
theorem mem_iterPreimage_iff {F : α → α} {X : Set α} {m : ℕ} {x : α} :
    x ∈ iterPreimage F X m ↔ ∀ k ≤ m, (F^[k]) x ∈ X := by
  simp [iterPreimage]

@[simp]
theorem iterPreimage_zero (F : α → α) (X : Set α) : iterPreimage F X 0 = X := by
  ext x
  simp

theorem iterPreimage_succ (F : α → α) (X : Set α) (m : ℕ) :
    iterPreimage F X (m + 1) = iterPreimage F X m ∩ (F^[m + 1]) ⁻¹' X := by
  ext x
  simp only [mem_iterPreimage_iff, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro h
    exact ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (m + 1) le_rfl⟩
  · rintro ⟨hm, hsucc⟩ k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · exact hm k hle
    · exact hsucc

/-- One-step shift recurrence $X_{m+1} = X \cap F^{-1}(X_m)$ for iterated preimage intersections. -/
theorem iterPreimage_succ_eq_inter_preimage (F : α → α) (X : Set α) (m : ℕ) :
    iterPreimage F X (m + 1) = X ∩ F ⁻¹' iterPreimage F X m := by
  ext x
  simp only [mem_iterPreimage_iff, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), fun k hk ↦ ?_⟩
    simpa only [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_le_succ hk)
  · rintro ⟨hx0, hfx⟩ k hk
    cases k with
    | zero => simpa using hx0
    | succ k =>
      simpa only [Function.iterate_succ_apply] using hfx k (Nat.le_of_succ_le_succ hk)

theorem iterPreimage_antitone (F : α → α) (X : Set α) : Antitone (iterPreimage F X) := by
  intro m₁ m₂ hle x hx
  rw [mem_iterPreimage_iff] at hx ⊢
  exact fun k hk ↦ hx k (hk.trans hle)

theorem invariantSet_eq_iInter_iterPreimage (F : α → α) (X : Set α) :
    invariantSet F X = ⋂ m : ℕ, iterPreimage F X m := by
  ext x
  simp only [mem_invariantSet_iff, Set.mem_iInter, mem_iterPreimage_iff]
  exact ⟨fun h m k _ ↦ h k, fun h m ↦ h m m le_rfl⟩

end InvariantSet

/-! ### Polynomial loops, loop invariants, and the invariant ideal -/

section PolynomialLoops

/-- A polynomial while-loop $\mathcal{L}(\mathbf{a}, h, F)$ over a commutative semiring `K` in
variables indexed by `σ`, consisting of an initial state `init`, a single inequation guard
`guard ≠ 0`, and a polynomial update map `update` (`arXiv.tex`, lines 215–238). -/
@[ext]
structure PolynomialLoop (K : Type*) [CommSemiring K] (σ : Type*) where
  /-- Initial state vector $\mathbf{a} \in K^\sigma$. -/
  init : σ → K
  /-- Guard polynomial $h \in K[\mathbf{x}]$; the loop executes while $h(\mathbf{x}) \neq 0$. -/
  guard : MvPolynomial σ K
  /-- Polynomial update tuple $F = (F_i)_{i \in \sigma}$ in $K[\mathbf{x}]$. -/
  update : σ → MvPolynomial σ K

variable {K σ : Type*} [CommSemiring K]

/-- The affine state-transition map `(σ → K) → (σ → K)` of a polynomial loop `L`. -/
def PolynomialLoop.evalUpdate (L : PolynomialLoop K σ) : (σ → K) → (σ → K) :=
  polyEvalMap K L.update

@[simp]
theorem PolynomialLoop.evalUpdate_apply (L : PolynomialLoop K σ) (x : σ → K) (i : σ) :
    L.evalUpdate x i = MvPolynomial.eval x (L.update i) :=
  polyEvalMap_self_apply L.update x i

/-- The $m$-th unguarded iterate $F^{(m)}(\mathbf{a})$ of a polynomial loop `L`. -/
def PolynomialLoop.orbit (L : PolynomialLoop K σ) (m : ℕ) : σ → K :=
  (L.evalUpdate^[m]) L.init

theorem PolynomialLoop.orbit_def (L : PolynomialLoop K σ) (m : ℕ) :
    L.orbit m = (L.evalUpdate^[m]) L.init := by
  rfl

@[simp]
theorem PolynomialLoop.orbit_zero (L : PolynomialLoop K σ) : L.orbit 0 = L.init := by
  rfl

@[simp]
theorem PolynomialLoop.orbit_succ (L : PolynomialLoop K σ) (m : ℕ) :
    L.orbit (m + 1) = L.evalUpdate (L.orbit m) :=
  Function.iterate_succ_apply' L.evalUpdate m L.init

/-- An unguarded (infinite) polynomial loop $\mathcal{L}(\mathbf{a}, 1, F)$ (`arXiv.tex`, line 238).
-/
def PolynomialLoop.unguarded (a : σ → K) (F : σ → MvPolynomial σ K) : PolynomialLoop K σ where
  init := a
  guard := 1
  update := F

@[simp]
theorem PolynomialLoop.unguarded_init (a : σ → K) (F : σ → MvPolynomial σ K) :
    (PolynomialLoop.unguarded a F).init = a := by
  rfl

@[simp]
theorem PolynomialLoop.unguarded_guard (a : σ → K) (F : σ → MvPolynomial σ K) :
    (PolynomialLoop.unguarded a F).guard = 1 := by
  rfl

@[simp]
theorem PolynomialLoop.unguarded_update (a : σ → K) (F : σ → MvPolynomial σ K) :
    (PolynomialLoop.unguarded a F).update = F := by
  rfl

@[simp]
theorem PolynomialLoop.unguarded_evalUpdate (a : σ → K) (F : σ → MvPolynomial σ K) :
    (PolynomialLoop.unguarded a F).evalUpdate = polyEvalMap K F := by
  rfl

@[simp]
theorem PolynomialLoop.unguarded_orbit (a : σ → K) (F : σ → MvPolynomial σ K) (m : ℕ) :
    (PolynomialLoop.unguarded a F).orbit m = ((polyEvalMap K F)^[m]) a := by
  rfl

/-- A polynomial `g` is an invariant of the polynomial loop `L = ℒ(a, h, F)` if either `g` vanishes
along the entire orbit $F^{(m)}(\mathbf{a})$ for all $m \in \mathbb{N}$, or there exists a first
halting step $m \in \mathbb{N}$ with $g(F^{(m)}(\mathbf{a})) = h(F^{(m)}(\mathbf{a})) = 0$ and
$g(F^{(l)}(\mathbf{a})) = 0$, $h(F^{(l)}(\mathbf{a})) \neq 0$ for all $l < m$
(`arXiv.tex`, lines 368–375). -/
def IsLoopInvariant (L : PolynomialLoop K σ) (g : MvPolynomial σ K) : Prop :=
  (∀ m : ℕ, MvPolynomial.eval (L.orbit m) g = 0) ∨
    ∃ m : ℕ, MvPolynomial.eval (L.orbit m) g = 0 ∧
      MvPolynomial.eval (L.orbit m) L.guard = 0 ∧
      ∀ l < m, MvPolynomial.eval (L.orbit l) g = 0 ∧
        MvPolynomial.eval (L.orbit l) L.guard ≠ 0

theorem isLoopInvariant_def (L : PolynomialLoop K σ) (g : MvPolynomial σ K) :
    IsLoopInvariant L g ↔
      (∀ m : ℕ, MvPolynomial.eval (L.orbit m) g = 0) ∨
        ∃ m : ℕ, MvPolynomial.eval (L.orbit m) g = 0 ∧
          MvPolynomial.eval (L.orbit m) L.guard = 0 ∧
          ∀ l < m, MvPolynomial.eval (L.orbit l) g = 0 ∧
            MvPolynomial.eval (L.orbit l) L.guard ≠ 0 := by
  rfl

/-- Operational characterization of `IsLoopInvariant`: `g` is a loop invariant of `L` if and only
if `g(F^{(m)}(a)) = 0` at every step `m` reachable while the guard `h` has remained nonzero at all
prior steps `l < m`. -/
theorem isLoopInvariant_iff_forall_guard (L : PolynomialLoop K σ) (g : MvPolynomial σ K) :
    IsLoopInvariant L g ↔
      ∀ m : ℕ, (∀ l < m, MvPolynomial.eval (L.orbit l) L.guard ≠ 0) →
        MvPolynomial.eval (L.orbit m) g = 0 := by
  classical
  constructor
  · rintro (hall | ⟨m₀, hgm₀, hhm₀, hlt⟩) m hguard
    · exact hall m
    · rcases lt_trichotomy m m₀ with hltm | rfl | hgtm
      · exact (hlt m hltm).1
      · exact hgm₀
      · exact absurd hhm₀ (hguard m₀ hgtm)
  · intro hreach
    by_cases hhalt : ∃ m : ℕ, MvPolynomial.eval (L.orbit m) L.guard = 0
    · right
      let m₀ := Nat.find hhalt
      have hm₀ : MvPolynomial.eval (L.orbit m₀) L.guard = 0 := Nat.find_spec hhalt
      have hmin : ∀ l < m₀, MvPolynomial.eval (L.orbit l) L.guard ≠ 0 :=
        fun l hl ↦ Nat.find_min hhalt hl
      refine ⟨m₀, hreach m₀ hmin, hm₀, fun l hl ↦ ⟨?_, hmin l hl⟩⟩
      exact hreach l fun j hj ↦ hmin j (hj.trans hl)
    · left
      push Not at hhalt
      exact fun m ↦ hreach m fun l _ ↦ hhalt l

@[simp]
theorem isLoopInvariant_unguarded_iff [Nontrivial K] (a : σ → K) (F : σ → MvPolynomial σ K)
    (g : MvPolynomial σ K) :
    IsLoopInvariant (PolynomialLoop.unguarded a F) g ↔
      ∀ m : ℕ, MvPolynomial.eval (((polyEvalMap K F)^[m]) a) g = 0 := by
  rw [isLoopInvariant_iff_forall_guard]
  simp [one_ne_zero]

/-- The invariant ideal $I_{\mathcal{L}(\mathbf{a}, h, F)}$ consisting of all polynomial invariants
of the loop `L` (`arXiv.tex`, lines 376–380). -/
def invariantIdeal (L : PolynomialLoop K σ) : Ideal (MvPolynomial σ K) where
  carrier := {g | IsLoopInvariant L g}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isLoopInvariant_iff_forall_guard]
    intro m _
    simp
  add_mem' {p q} hp hq := by
    rw [Set.mem_ofPred_eq, isLoopInvariant_iff_forall_guard] at hp hq ⊢
    intro m hm
    simp [hp m hm, hq m hm]
  smul_mem' r p hp := by
    rw [Set.mem_ofPred_eq, isLoopInvariant_iff_forall_guard] at hp ⊢
    intro m hm
    simp [smul_eq_mul, hp m hm]

@[simp]
theorem mem_invariantIdeal_iff {L : PolynomialLoop K σ} {g : MvPolynomial σ K} :
    g ∈ invariantIdeal L ↔ IsLoopInvariant L g := by
  rfl

end PolynomialLoops

/-! ### Template-structured update maps and coefficient varieties -/

section StructuredLoops

/-- Double-index type `Σ i : Fin n, Fin (l i)` indexing the $l_1 + \dots + l_n$ unknown
coefficients $b_{i, j}$ (and indeterminates $y_{i, j}$) of a loop template with support sizes
$l = (l_1, \dots, l_n)$ (`arXiv.tex`, lines 382–398). -/
abbrev ParamIdx {n : ℕ} (l : Fin n → ℕ) : Type :=
  Σ i : Fin n, Fin (l i)

theorem card_paramIdx {n : ℕ} (l : Fin n → ℕ) :
    Fintype.card (ParamIdx l) = ∑ i : Fin n, l i := by
  simp [ParamIdx]

variable {K : Type*} [CommSemiring K] {n : ℕ} {l : Fin n → ℕ}

/-- The $i$-th polynomial component $F_i = \sum_{j=1}^{l_i} b_{i,j} f_{i,j}$ of a structured
update map (`arXiv.tex`, lines 382–386). -/
def structuredUpdate (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) (i : Fin n) : MvPolynomial (Fin n) K :=
  ∑ j : Fin (l i), MvPolynomial.C (b ⟨i, j⟩) * f i j

theorem structuredUpdate_def (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) (i : Fin n) :
    structuredUpdate f b i = ∑ j : Fin (l i), MvPolynomial.C (b ⟨i, j⟩) * f i j := by
  rfl

@[simp]
theorem eval_structuredUpdate (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) (x : Fin n → K) (i : Fin n) :
    MvPolynomial.eval x (structuredUpdate f b i) =
      ∑ j : Fin (l i), b ⟨i, j⟩ * MvPolynomial.eval x (f i j) := by
  simp [structuredUpdate]

/-- Each component `structuredUpdate f b i` lies in the `K`-linear span of the template basis
polynomials `f i 1, ..., f i (l i)` (`arXiv.tex`, lines 380, 472). -/
theorem structuredUpdate_mem_span (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) (i : Fin n) :
    structuredUpdate f b i ∈ Submodule.span K (Set.range (f i)) := by
  rw [structuredUpdate_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ (b ⟨i, j⟩) (Submodule.subset_span ⟨j, rfl⟩)

/-- The affine polynomial map $F_{\mathbf{f}, \mathbf{b}} : K^n \to K^n$ associated with a template
`f` and coefficient vector `b` (`arXiv.tex`, lines 382–386). -/
def structuredMap (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) : (Fin n → K) → (Fin n → K) :=
  polyEvalMap K (structuredUpdate f b)

theorem structuredMap_def (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) :
    structuredMap f b = polyEvalMap K (structuredUpdate f b) := by
  rfl

@[simp]
theorem structuredMap_apply (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) (x : Fin n → K) (i : Fin n) :
    structuredMap f b x i = ∑ j : Fin (l i), b ⟨i, j⟩ * MvPolynomial.eval x (f i j) := by
  simp [structuredMap]

/-- The structured polynomial loop $\mathcal{L}(\mathbf{a}, h, F_{\mathbf{f}, \mathbf{b}})$
(`arXiv.tex`, lines 396–407). -/
def structuredLoop (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (b : ParamIdx l → K) : PolynomialLoop K (Fin n) where
  init := a
  guard := h
  update := structuredUpdate f b

@[simp]
theorem structuredLoop_init (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K) (b : ParamIdx l → K) :
    (structuredLoop a h f b).init = a := by
  rfl

@[simp]
theorem structuredLoop_guard (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K) (b : ParamIdx l → K) :
    (structuredLoop a h f b).guard = h := by
  rfl

@[simp]
theorem structuredLoop_update (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K) (b : ParamIdx l → K) :
    (structuredLoop a h f b).update = structuredUpdate f b := by
  rfl

@[simp]
theorem structuredLoop_evalUpdate (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K) (b : ParamIdx l → K) :
    (structuredLoop a h f b).evalUpdate = structuredMap f b := by
  rfl

/-- The coefficient set $\mathscr{C}(\mathbf{a}, h, \mathbf{f}; \mathbf{g})$ of all coefficient
assignments $\mathbf{b} \in K^{l_1 + \dots + l_n}$ for which every polynomial in `g` lies in
$I_{\mathcal{L}(\mathbf{a}, h, F_{\mathbf{f}, \mathbf{b}})}$ (`arXiv.tex`, lines 389–398). -/
def coeffVariety {m : ℕ} (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (g : Fin m → MvPolynomial (Fin n) K) : Set (ParamIdx l → K) :=
  {b : ParamIdx l → K | Set.range g ⊆ (invariantIdeal (structuredLoop a h f b) : Set _)}

theorem coeffVariety_def {m : ℕ} (a : Fin n → K) (h : MvPolynomial (Fin n) K)
    (f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K)
    (g : Fin m → MvPolynomial (Fin n) K) :
    coeffVariety a h f g =
      {b : ParamIdx l → K | Set.range g ⊆ (invariantIdeal (structuredLoop a h f b) : Set _)} := by
  rfl

@[simp]
theorem mem_coeffVariety_iff {m : ℕ} {a : Fin n → K} {h : MvPolynomial (Fin n) K}
    {f : (i : Fin n) → Fin (l i) → MvPolynomial (Fin n) K}
    {g : Fin m → MvPolynomial (Fin n) K} {b : ParamIdx l → K} :
    b ∈ coeffVariety a h f g ↔
      ∀ k : Fin m, g k ∈ invariantIdeal (structuredLoop a h f b) := by
  simp [coeffVariety, Set.range_subset_iff]

end StructuredLoops

end

end Papers.arxiv_2505_00620
