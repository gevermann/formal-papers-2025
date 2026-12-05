module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Algorithms for Dynamic
   Computational Geometry with Applications", arXiv:2509.21681,
   https://arxiv.org/abs/2509.21681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Defs.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise Defined Continuous Functions and Motion Approximation (Section 2)

This module formalizes Section 2 of Laurence Boxer, *"Algorithms for Dynamic Computational
Geometry with Applications"* (`arXiv:2509.21681`):

- Section 2.2 (`On more general motion`, `circMotion`): uniform polynomial approximation of
  continuous functions and planar elliptic motion on `[0, M]`.
- Section 2.3 (`pieceDef`, `switchPieceDef`, `switchInterior`, `switchPtsAndPieces`): pieces,
  switchpoints, interiority of switchpoints, a counterexample showing that Lemma 2.4 requires a
  non-overlap hypothesis on distinct basis functions, and the sharp repaired equivalence under
  `PairwiseNoIntervalOverlap`.

All theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_21681

open Set

/-! ### Polynomials Restricted to `[0, M]` -/

/-- Restriction of a real polynomial `p : Polynomial ℝ` to the closed interval `[0, M]`,
bundled as a ring homomorphism into `Set.Icc 0 M → ℝ`. -/
@[expose, simps]
def polyOn (M : ℝ) : Polynomial ℝ →+* (Set.Icc (0 : ℝ) M → ℝ) where
  toFun p t := p.eval t.1
  map_one' := by ext t; simp
  map_mul' p q := by ext t; simp
  map_zero' := by ext t; simp
  map_add' p q := by ext t; simp

/-- Every polynomial restricted to `[0, M]` is continuous. -/
@[fun_prop]
theorem continuous_polyOn (M : ℝ) (p : Polynomial ℝ) : Continuous (polyOn M p) :=
  p.continuous.comp continuous_subtype_val

/-- Two polynomials that agree on a nondegenerate subinterval `[u, v] ⊆ [0, M]` are equal. -/
theorem polyOn_eq_of_eqOn_Icc {M u v : ℝ} {p q : Polynomial ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ M)
    (heq : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Icc u v → polyOn M p t = polyOn M q t) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hroot : Set.Icc u v ⊆ ((p - q).roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub,
      Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    have hxM : x ∈ Set.Icc (0 : ℝ) M := ⟨hu.trans hx.1, hx.2.trans hv⟩
    exact heq ⟨x, hxM⟩ hx
  exact (Set.Icc_infinite huv) (((p - q).roots.toFinset.finite_toSet).subset hroot)

/-- On a nondegenerate interval `[0, M]` (`0 < M`), `polyOn M` is injective. -/
theorem polyOn_injective {M : ℝ} (hM : 0 < M) : Function.Injective (polyOn M) := by
  intro p q h
  exact polyOn_eq_of_eqOn_Icc le_rfl hM le_rfl (fun t _ => congrFun h t)

/-! ### Section 2.2: Polynomial Approximation of General and Elliptic Motion -/

/-- Uniform approximation of any continuous function on `[0, M]` by a polynomial
(Section 2.2, `main.tex:108-114`). -/
theorem approx_continuous_by_polynomial {M : ℝ} (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ t ∈ Set.Icc (0 : ℝ) M, |g t - p.eval t| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 M g hg ε hε
  exact ⟨p, fun t ht => by rw [abs_sub_comm]; exact hp t ht⟩

/-- Planar elliptic motion with constant angular velocity
(Section 2.2, equation `circMotion`, `main.tex:119-125`). -/
noncomputable def ellipticMotion (R₁ R₂ a θ₀ x₀ y₀ : ℝ) (t : ℝ) : ℝ × ℝ :=
  (R₁ * Real.cos (a * t + θ₀) + x₀, R₂ * Real.sin (a * t + θ₀) + y₀)

/-- Planar elliptic motion can be uniformly approximated in each coordinate on `[0, M]` by
polynomials (Section 2.2, `main.tex:134-143`). -/
theorem approx_ellipticMotion_by_polynomials {M : ℝ} (R₁ R₂ a θ₀ x₀ y₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ px py : Polynomial ℝ, ∀ t ∈ Set.Icc (0 : ℝ) M,
      |(ellipticMotion R₁ R₂ a θ₀ x₀ y₀ t).1 - px.eval t| < ε ∧
      |(ellipticMotion R₁ R₂ a θ₀ x₀ y₀ t).2 - py.eval t| < ε := by
  have hcx : ContinuousOn (fun t => R₁ * Real.cos (a * t + θ₀) + x₀) (Set.Icc 0 M) :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).add continuous_const
      |>.continuousOn
  have hcy : ContinuousOn (fun t => R₂ * Real.sin (a * t + θ₀) + y₀) (Set.Icc 0 M) :=
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const))).add continuous_const
      |>.continuousOn
  obtain ⟨px, hpx⟩ := approx_continuous_by_polynomial _ hcx hε
  obtain ⟨py, hpy⟩ := approx_continuous_by_polynomial _ hcy hε
  exact ⟨px, py, fun t ht => ⟨hpx t ht, hpy t ht⟩⟩

/-! ### Section 2.3: Pieces and Switchpoints (Definitions 2.1–2.2, Remark 2.3) -/

/-- Agreement of two functions on `[0, M]` across a subinterval `[u, v]`. -/
def EqOnSubinterval (M : ℝ) (h f : Set.Icc (0 : ℝ) M → ℝ) (u v : ℝ) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Icc u v → h t = f t

/-- Characterization of `EqOnSubinterval`. -/
theorem eqOnSubinterval_iff {M u v : ℝ} {h f : Set.Icc (0 : ℝ) M → ℝ} :
    EqOnSubinterval M h f u v ↔ ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Icc u v → h t = f t :=
  Iff.rfl

/-- Applying `EqOnSubinterval` at a point in `[u, v]`. -/
theorem EqOnSubinterval.apply {M u v : ℝ} {h f : Set.Icc (0 : ℝ) M → ℝ}
    (heq : EqOnSubinterval M h f u v) {t : Set.Icc (0 : ℝ) M} (ht : t.1 ∈ Set.Icc u v) :
    h t = f t :=
  heq t ht

/-- Restricting `EqOnSubinterval` to a smaller subinterval. -/
theorem EqOnSubinterval.mono {M u v u' v' : ℝ} {h f : Set.Icc (0 : ℝ) M → ℝ}
    (heq : EqOnSubinterval M h f u v) (hu : u ≤ u') (hv : v' ≤ v) :
    EqOnSubinterval M h f u' v' :=
  fun t ht => heq t ⟨hu.trans ht.1, ht.2.trans hv⟩

/-- A piece `(func, [left, right])` on `[0, M]` (Definition 2.1, `pieceDef`, `main.tex:208-221`). -/
@[ext]
structure Piece (M : ℝ) where
  /-- The basis function active on this piece. -/
  func : Set.Icc (0 : ℝ) M → ℝ
  /-- Left endpoint of the piece interval. -/
  left : ℝ
  /-- Right endpoint of the piece interval. -/
  right : ℝ

/-- Predicate asserting that `h : [0, M] → ℝ` is locally given by nondegenerate closed intervals
on which `h` agrees with functions from the continuous basis `F`
(Definition 2.1, `pieceDef`, `main.tex:211-215`). -/
def IsPiecewiseBasedOn (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : Prop :=
  (∀ f ∈ F, Continuous f) ∧
    ∀ t : Set.Icc (0 : ℝ) M, ∃ f ∈ F, ∃ u v : ℝ,
      0 ≤ u ∧ u < v ∧ v ≤ M ∧ t.1 ∈ Set.Icc u v ∧ EqOnSubinterval M h f u v

/-- Characterization of `IsPiecewiseBasedOn`. -/
theorem isPiecewiseBasedOn_iff {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} :
    IsPiecewiseBasedOn M h F ↔
      (∀ f ∈ F, Continuous f) ∧
      ∀ t : Set.Icc (0 : ℝ) M, ∃ f ∈ F, ∃ u v : ℝ,
        0 ≤ u ∧ u < v ∧ v ≤ M ∧ t.1 ∈ Set.Icc u v ∧ EqOnSubinterval M h f u v :=
  Iff.rfl

/-- Predicate asserting that `p = (f, [u, v])` is a maximal nondegenerate piece of `h` based on `F`
(Definition 2.1, `pieceDef`, `main.tex:216-220`). -/
def IsPiece (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) (p : Piece M) : Prop :=
  p.func ∈ F ∧ 0 ≤ p.left ∧ p.left < p.right ∧ p.right ≤ M ∧
    EqOnSubinterval M h p.func p.left p.right ∧
    ∀ u v : ℝ, 0 ≤ u → u ≤ p.left → p.right ≤ v → v ≤ M →
      EqOnSubinterval M h p.func u v → u = p.left ∧ v = p.right

/-- Characterization of `IsPiece`. -/
theorem isPiece_iff {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} :
    IsPiece M h F p ↔
      p.func ∈ F ∧ 0 ≤ p.left ∧ p.left < p.right ∧ p.right ≤ M ∧
      EqOnSubinterval M h p.func p.left p.right ∧
      ∀ u v : ℝ, 0 ≤ u → u ≤ p.left → p.right ≤ v → v ≤ M →
        EqOnSubinterval M h p.func u v → u = p.left ∧ v = p.right :=
  Iff.rfl

/-- The function of a piece belongs to the basis `F`. -/
theorem IsPiece.func_mem {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} (hp : IsPiece M h F p) : p.func ∈ F :=
  hp.1

/-- The left endpoint of a piece is nonnegative. -/
theorem IsPiece.left_nonneg {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} (hp : IsPiece M h F p) : 0 ≤ p.left :=
  hp.2.1

/-- A piece has strictly positive length. -/
theorem IsPiece.left_lt_right {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} (hp : IsPiece M h F p) : p.left < p.right :=
  hp.2.2.1

/-- The right endpoint of a piece is at most `M`. -/
theorem IsPiece.right_le {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} (hp : IsPiece M h F p) : p.right ≤ M :=
  hp.2.2.2.1

/-- The function `h` agrees with `p.func` on `[p.left, p.right]`. -/
theorem IsPiece.eqOn {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} (hp : IsPiece M h F p) :
    EqOnSubinterval M h p.func p.left p.right :=
  hp.2.2.2.2.1

/-- Maximality of a piece interval `[p.left, p.right]`. -/
theorem IsPiece.maximal {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} (hp : IsPiece M h F p)
    {u v : ℝ} (hu : 0 ≤ u) (hule : u ≤ p.left) (hvge : p.right ≤ v) (hv : v ≤ M)
    (heq : EqOnSubinterval M h p.func u v) : u = p.left ∧ v = p.right :=
  hp.2.2.2.2.2 u v hu hule hvge hv heq

/-- The set of all pieces of `h` based on `F` on `[0, M]`. -/
def pieces (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : Set (Piece M) :=
  {p | IsPiece M h F p}

/-- Membership in `pieces M h F`. -/
@[simp]
theorem mem_pieces_iff {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {p : Piece M} :
    p ∈ pieces M h F ↔ IsPiece M h F p :=
  Iff.rfl

/-- Predicate asserting that `t₀` is a switchpoint of `h` based on `F`
(Definition 2.2, `switchPieceDef`, `main.tex:223-235`). -/
def IsSwitchpoint (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) (t₀ : ℝ) : Prop :=
  ∃ p₁ p₂ : Piece M, IsPiece M h F p₁ ∧ IsPiece M h F p₂ ∧
    p₁.right = t₀ ∧ p₂.left = t₀ ∧ p₁.func ≠ p₂.func

/-- Characterization of `IsSwitchpoint`. -/
theorem isSwitchpoint_iff {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {t₀ : ℝ} :
    IsSwitchpoint M h F t₀ ↔
      ∃ p₁ p₂ : Piece M, IsPiece M h F p₁ ∧ IsPiece M h F p₂ ∧
        p₁.right = t₀ ∧ p₂.left = t₀ ∧ p₁.func ≠ p₂.func :=
  Iff.rfl

/-- The set of all switchpoints of `h` based on `F` on `[0, M]`. -/
def switchpoints (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : Set ℝ :=
  {t₀ | IsSwitchpoint M h F t₀}

/-- Membership in `switchpoints M h F`. -/
@[simp]
theorem mem_switchpoints_iff {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {t₀ : ℝ} :
    t₀ ∈ switchpoints M h F ↔ IsSwitchpoint M h F t₀ :=
  Iff.rfl

/-- Non-overlap property: no two distinct functions in `F` agree on any nondegenerate
subinterval of `[0, M]`. This holds for every family of polynomials and for every family whose
distinct members intersect finitely often. -/
def PairwiseNoIntervalOverlap (M : ℝ) (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ M →
    EqOnSubinterval M f g u v → f = g

/-- Every family of polynomials restricted to `[0, M]` satisfies `PairwiseNoIntervalOverlap`. -/
theorem pairwiseNoIntervalOverlap_poly (M : ℝ) (S : Set (Polynomial ℝ)) :
    PairwiseNoIntervalOverlap M (polyOn M '' S) := by
  rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩ u v hu huv hv heq
  congr 1
  exact polyOn_eq_of_eqOn_Icc hu huv hv heq

/-- Any family of functions on `[0, M]` whose distinct pairs agree at only finitely many points
satisfies `PairwiseNoIntervalOverlap`. -/
theorem pairwiseNoIntervalOverlap_of_finite_inter {M : ℝ} {F : Set (Set.Icc (0 : ℝ) M → ℝ)}
    (hfin : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → {t : Set.Icc (0 : ℝ) M | f t = g t}.Finite) :
    PairwiseNoIntervalOverlap M F := by
  intro f hf g hg u v hu huv hv heq
  by_contra hne
  have hsub : Set.Icc u v ⊆ Subtype.val '' {t : Set.Icc (0 : ℝ) M | f t = g t} := by
    intro x hx
    have hxM : x ∈ Set.Icc (0 : ℝ) M := ⟨hu.trans hx.1, hx.2.trans hv⟩
    exact ⟨⟨x, hxM⟩, heq ⟨x, hxM⟩ hx, rfl⟩
  exact Set.Icc_infinite huv (((hfin f hf g hg hne).image Subtype.val).subset hsub)

/-- **Remark 2.3** (`switchInterior`, `main.tex:241-244`): every switchpoint of `h` based on `F`
lies in the open interior `(0, M)` of `[0, M]`. -/
theorem switchpoint_mem_Ioo {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} {t₀ : ℝ}
    (ht : IsSwitchpoint M h F t₀) : t₀ ∈ Set.Ioo (0 : ℝ) M := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hr, hl, _⟩ := ht
  exact ⟨lt_of_le_of_lt hp₁.2.1 (hr ▸ hp₁.2.2.1), lt_of_lt_of_le (hl ▸ hp₂.2.2.1) hp₂.2.2.2.1⟩

/-- Helper: continuity extends agreement on `(a, b]` to `[a, b]` (for `a < b`). -/
private theorem eq_at_left_of_eq_on_Ioc {M a b : ℝ} {h f : Set.Icc (0 : ℝ) M → ℝ}
    (hh : Continuous h) (hf : Continuous f)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ M)
    (heq : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Ioc a b → h t = f t) :
    h ⟨a, ha, hab.le.trans hb⟩ = f ⟨a, ha, hab.le.trans hb⟩ := by
  have hclosed : IsClosed {t : Set.Icc (0 : ℝ) M | h t = f t} := isClosed_eq hh hf
  let seq : ℕ → Set.Icc (0 : ℝ) M := fun n =>
    ⟨a + (b - a) / ((n + 1 : ℕ) : ℝ),
      by
        have hpos : (0 : ℝ) < (b - a) / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith,
      by
        have hle : (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a :=
          div_le_self (by linarith) (by norm_cast; omega)
        linarith⟩
  have hmem : ∀ n, seq n ∈ {t : Set.Icc (0 : ℝ) M | h t = f t} := by
    intro n
    apply heq
    constructor
    · have hpos : (0 : ℝ) < (b - a) / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have hle : (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a :=
        div_le_self (by linarith) (by norm_cast; omega)
      linarith
  have htend : Filter.Tendsto seq Filter.atTop (nhds ⟨a, ha, hab.le.trans hb⟩) := by
    rw [tendsto_subtype_rng]
    have hdiv : Filter.Tendsto (fun n : ℕ => (b - a) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [seq] using (tendsto_const_nhds (x := a)).add hdiv
  exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Helper: continuity extends agreement on `[a, b)` to `[a, b]` (for `a < b`). -/
private theorem eq_at_right_of_eq_on_Ico {M a b : ℝ} {h f : Set.Icc (0 : ℝ) M → ℝ}
    (hh : Continuous h) (hf : Continuous f)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ M)
    (heq : ∀ t : Set.Icc (0 : ℝ) M, t.1 ∈ Set.Ico a b → h t = f t) :
    h ⟨b, ha.trans hab.le, hb⟩ = f ⟨b, ha.trans hab.le, hb⟩ := by
  have hclosed : IsClosed {t : Set.Icc (0 : ℝ) M | h t = f t} := isClosed_eq hh hf
  let seq : ℕ → Set.Icc (0 : ℝ) M := fun n =>
    ⟨b - (b - a) / ((n + 1 : ℕ) : ℝ),
      by
        have hle : (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a :=
          div_le_self (by linarith) (by norm_cast; omega)
        linarith,
      by
        have hpos : (0 : ℝ) < (b - a) / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith⟩
  have hmem : ∀ n, seq n ∈ {t : Set.Icc (0 : ℝ) M | h t = f t} := by
    intro n
    apply heq
    constructor
    · have hle : (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a :=
        div_le_self (by linarith) (by norm_cast; omega)
      linarith
    · have hpos : (0 : ℝ) < (b - a) / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
  have htend : Filter.Tendsto seq Filter.atTop (nhds ⟨b, ha.trans hab.le, hb⟩) := by
    rw [tendsto_subtype_rng]
    have hdiv : Filter.Tendsto (fun n : ℕ => (b - a) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [seq] using (tendsto_const_nhds (x := b)).sub hdiv
  exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Any nondegenerate interval `[u, v] ⊆ [0, M]` on which continuous `h` agrees with a
continuous `f ∈ F` extends to a maximal piece `p ∈ pieces M h F`. -/
theorem exists_isPiece_of_eqOnSubinterval {M u v : ℝ}
    {h f : Set.Icc (0 : ℝ) M → ℝ} {F : Set (Set.Icc (0 : ℝ) M → ℝ)}
    (hh : Continuous h) (hfF : f ∈ F) (hf : Continuous f)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ M) (heq : EqOnSubinterval M h f u v) :
    ∃ p : Piece M, IsPiece M h F p ∧ p.func = f ∧ p.left ≤ u ∧ v ≤ p.right := by
  let L : Set ℝ := {a | 0 ≤ a ∧ a ≤ u ∧ EqOnSubinterval M h f a v}
  have hLne : L.Nonempty := ⟨u, hu, le_rfl, heq⟩
  have hLbdd : BddBelow L := ⟨0, fun a ha => ha.1⟩
  let u₀ := sInf L
  have hu₀_ge : 0 ≤ u₀ := le_csInf hLne (fun a ha => ha.1)
  have hu₀_le : u₀ ≤ u := csInf_le hLbdd ⟨hu, le_rfl, heq⟩
  have hu₀_eq : EqOnSubinterval M h f u₀ v := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with hlt | hEq
    · obtain ⟨a, haL, ha_lt⟩ := exists_lt_of_csInf_lt hLne hlt
      exact haL.2.2 t ⟨ha_lt.le, ht.2⟩
    · have ht' : t = ⟨u₀, hu₀_ge, (hu₀_le.trans huv.le).trans hv⟩ := Subtype.ext hEq.symm
      rw [ht']
      apply eq_at_left_of_eq_on_Ioc hh hf hu₀_ge (lt_of_le_of_lt hu₀_le huv) hv
      intro s hs
      obtain ⟨a, haL, ha_lt⟩ := exists_lt_of_csInf_lt hLne hs.1
      exact haL.2.2 s ⟨ha_lt.le, hs.2⟩
  let R : Set ℝ := {b | v ≤ b ∧ b ≤ M ∧ EqOnSubinterval M h f u₀ b}
  have hRne : R.Nonempty := ⟨v, le_rfl, hv, hu₀_eq⟩
  have hRbdd : BddAbove R := ⟨M, fun b hb => hb.2.1⟩
  let v₀ := sSup R
  have hv₀_ge : v ≤ v₀ := le_csSup hRbdd ⟨le_rfl, hv, hu₀_eq⟩
  have hv₀_le : v₀ ≤ M := csSup_le hRne (fun b hb => hb.2.1)
  have hu₀v₀ : u₀ < v₀ := lt_of_le_of_lt hu₀_le (lt_of_lt_of_le huv hv₀_ge)
  have hv₀_eq : EqOnSubinterval M h f u₀ v₀ := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | hEq
    · obtain ⟨b, hbR, hb_gt⟩ := exists_lt_of_lt_csSup hRne hlt
      exact hbR.2.2 t ⟨ht.1, hb_gt.le⟩
    · have ht' : t = ⟨v₀, hu₀_ge.trans hu₀v₀.le, hv₀_le⟩ := Subtype.ext hEq
      rw [ht']
      apply eq_at_right_of_eq_on_Ico hh hf hu₀_ge hu₀v₀ hv₀_le
      intro s hs
      obtain ⟨b, hbR, hb_gt⟩ := exists_lt_of_lt_csSup hRne hs.2
      exact hbR.2.2 s ⟨hs.1, hb_gt.le⟩
  refine ⟨⟨f, u₀, v₀⟩, ⟨hfF, hu₀_ge, hu₀v₀, hv₀_le, hv₀_eq, ?_⟩, rfl, hu₀_le, hv₀_ge⟩
  intro u' v' hu' hu'le hv'ge hv' heq'
  have hu'_mem : u' ∈ L := ⟨hu', hu'le.trans hu₀_le, fun t ht =>
    heq' t ⟨ht.1, ht.2.trans (hv₀_ge.trans hv'ge)⟩⟩
  have hu'_eq : u' = u₀ := le_antisymm hu'le (csInf_le hLbdd hu'_mem)
  have hv'_mem : v' ∈ R := ⟨hv₀_ge.trans hv'ge, hv', fun t ht =>
    heq' t ⟨hu'le.trans ht.1, ht.2⟩⟩
  have hv'_eq : v' = v₀ := le_antisymm (le_csSup hRbdd hv'_mem) hv'ge
  exact ⟨hu'_eq, hv'_eq⟩

/-- Under `PairwiseNoIntervalOverlap`, distinct pieces of `h` have disjoint open interiors. -/
theorem pieces_disjoint_Ioo {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hno : PairwiseNoIntervalOverlap M F)
    {p₁ p₂ : Piece M} (hp₁ : IsPiece M h F p₁) (hp₂ : IsPiece M h F p₂) (hne : p₁ ≠ p₂) :
    Disjoint (Set.Ioo p₁.left p₁.right) (Set.Ioo p₂.left p₂.right) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hmax_lt : max p₁.left p₂.left < min p₁.right p₂.right := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hx₁.1.trans hx₁.2, hx₂.1.trans hx₁.2⟩, ⟨hx₁.1.trans hx₂.2, hx₂.1.trans hx₂.2⟩⟩
  have hfunc : p₁.func = p₂.func := by
    apply hno p₁.func hp₁.1 p₂.func hp₂.1 (max p₁.left p₂.left) (min p₁.right p₂.right)
      (le_max_of_le_left hp₁.2.1) hmax_lt (min_le_of_left_le hp₁.2.2.2.1)
    intro t ht
    have ht₁ : t.1 ∈ Set.Icc p₁.left p₁.right :=
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht₂ : t.1 ∈ Set.Icc p₂.left p₂.right :=
      ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩
    rw [← hp₁.2.2.2.2.1 t ht₁, hp₂.2.2.2.2.1 t ht₂]
  have hunion : EqOnSubinterval M h p₁.func (min p₁.left p₂.left) (max p₁.right p₂.right) := by
    intro t ht
    by_cases hle : t.1 ≤ x
    · rcases le_total p₁.left p₂.left with h12 | h21
      · exact hp₁.2.2.2.2.1 t ⟨(min_eq_left h12).symm ▸ ht.1, hle.trans hx₁.2.le⟩
      · rw [hfunc]
        exact hp₂.2.2.2.2.1 t ⟨(min_eq_right h21).symm ▸ ht.1, hle.trans hx₂.2.le⟩
    · rcases le_total p₁.right p₂.right with h12 | h21
      · rw [hfunc]
        exact hp₂.2.2.2.2.1 t ⟨hx₂.1.le.trans (le_of_not_ge hle), (max_eq_right h12).symm ▸ ht.2⟩
      · exact hp₁.2.2.2.2.1 t ⟨hx₁.1.le.trans (le_of_not_ge hle), (max_eq_left h21).symm ▸ ht.2⟩
  have h1 := hp₁.2.2.2.2.2 (min p₁.left p₂.left) (max p₁.right p₂.right)
    (le_min hp₁.2.1 hp₂.2.1) (min_le_left _ _) (le_max_left _ _)
    (max_le hp₁.2.2.2.1 hp₂.2.2.2.1) hunion
  have h2 := hp₂.2.2.2.2.2 (min p₁.left p₂.left) (max p₁.right p₂.right)
    (le_min hp₁.2.1 hp₂.2.1) (min_le_right _ _) (le_max_right _ _)
    (max_le hp₁.2.2.2.1 hp₂.2.2.2.1) (hfunc ▸ hunion)
  apply hne
  exact Piece.ext hfunc (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

/-- Under `PairwiseNoIntervalOverlap`, the set of pieces of `h` is countable. -/
theorem pieces_countable {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hno : PairwiseNoIntervalOverlap M F) :
    (pieces M h F).Countable := by
  classical
  have hex : ∀ p : pieces M h F, ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo p.1.left p.1.right := fun p =>
    exists_rat_btwn p.2.2.2.1
  let pick : pieces M h F → ℚ := fun p => (hex p).choose
  have hinj : Function.Injective pick := by
    intro p₁ p₂ hq
    by_contra hne
    have hdisj := pieces_disjoint_Ioo hno p₁.2 p₂.2 (fun heq => hne (Subtype.ext heq))
    have h1 : (pick p₁ : ℝ) ∈ Set.Ioo p₁.1.left p₁.1.right := (hex p₁).choose_spec
    have h2 : (pick p₂ : ℝ) ∈ Set.Ioo p₂.1.left p₂.1.right := (hex p₂).choose_spec
    rw [hq] at h1
    exact Set.disjoint_left.mp hdisj h1 h2
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

/-- Every point in `[0, M]` belongs to at least one piece when `h` is continuous and piecewise
based on `F`. -/
theorem pieces_cover {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hh : Continuous h) (hpb : IsPiecewiseBasedOn M h F)
    (t : Set.Icc (0 : ℝ) M) :
    ∃ p ∈ pieces M h F, t.1 ∈ Set.Icc p.left p.right := by
  obtain ⟨f, hfF, u, v, hu, huv, hv, ht, heq⟩ := hpb.2 t
  obtain ⟨p, hp, _, hlu, hvr⟩ :=
    exists_isPiece_of_eqOnSubinterval hh hfF (hpb.1 f hfF) hu huv hv heq
  exact ⟨p, hp, hlu.trans ht.1, ht.2.trans hvr⟩

/-! ### Lemma 2.4 (`switchPtsAndPieces`): Counterexample and Sharp Repaired Equivalence -/

/-- Counterexample function for Lemma 2.4 (`switchPtsAndPieces`, `main.tex:246-250`): continuous
on `[0, 5]`, vanishing identically on `[1, 2]` and `[3, 4]` and strictly positive elsewhere. -/
private def counterexF2 (t : Set.Icc (0 : ℝ) 5) : ℝ :=
  max 0 (1 - t.1) + max 0 (min (t.1 - 2) (3 - t.1)) + max 0 (t.1 - 4)

private theorem continuous_counterexF2 : Continuous counterexF2 := by
  unfold counterexF2
  fun_prop

private theorem counterexF2_eq_zero_iff (t : Set.Icc (0 : ℝ) 5) :
    counterexF2 t = 0 ↔ t.1 ∈ Set.Icc (1 : ℝ) 2 ∨ t.1 ∈ Set.Icc (3 : ℝ) 4 := by
  unfold counterexF2
  have h1 : 0 ≤ max (0 : ℝ) (1 - t.1) := le_max_left _ _
  have h2 : 0 ≤ max (0 : ℝ) (min (t.1 - 2) (3 - t.1)) := le_max_left _ _
  have h3 : 0 ≤ max (0 : ℝ) (t.1 - 4) := le_max_left _ _
  constructor
  · intro hz
    have ha : max (0 : ℝ) (1 - t.1) = 0 := by linarith
    have hb : max (0 : ℝ) (min (t.1 - 2) (3 - t.1)) = 0 := by linarith
    have hc : max (0 : ℝ) (t.1 - 4) = 0 := by linarith
    have ha' : 1 - t.1 ≤ 0 := max_eq_left_iff.mp ha
    have hb' : min (t.1 - 2) (3 - t.1) ≤ 0 := max_eq_left_iff.mp hb
    have hc' : t.1 - 4 ≤ 0 := max_eq_left_iff.mp hc
    rcases min_le_iff.mp hb' with hle2 | hge3
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · have ha : max (0 : ℝ) (1 - t.1) = 0 := max_eq_left (by linarith)
      have hb : max (0 : ℝ) (min (t.1 - 2) (3 - t.1)) = 0 :=
        max_eq_left (min_le_of_left_le (by linarith))
      have hc : max (0 : ℝ) (t.1 - 4) = 0 := max_eq_left (by linarith)
      linarith
    · have ha : max (0 : ℝ) (1 - t.1) = 0 := max_eq_left (by linarith)
      have hb : max (0 : ℝ) (min (t.1 - 2) (3 - t.1)) = 0 :=
        max_eq_left (min_le_of_right_le (by linarith))
      have hc : max (0 : ℝ) (t.1 - 4) = 0 := max_eq_left (by linarith)
      linarith

/-- **Counterexample to the literal statement of Lemma 2.4** (`switchPtsAndPieces`,
`main.tex:246-250`): without a non-overlap condition on distinct continuous basis functions
`{f₁, f₂}` on `[0, 5]`, there exist two distinct continuous functions `f₁, f₂` and a continuous
function `h = f₂` piecewise based on `{f₁, f₂}` that has **3 pieces** (`2 + 1`) yet **0
switchpoints** (`≠ 2`). -/
theorem switchPtsAndPieces_counterexample :
    ∃ (M : ℝ) (_ : 0 < M) (f₁ f₂ h : Set.Icc (0 : ℝ) M → ℝ),
      Continuous f₁ ∧ Continuous f₂ ∧ Continuous h ∧ f₁ ≠ f₂ ∧
      IsPiecewiseBasedOn M h {f₁, f₂} ∧
      (pieces M h {f₁, f₂}).Finite ∧ (pieces M h {f₁, f₂}).ncard = 3 ∧
      switchpoints M h {f₁, f₂} = ∅ := by
  set f₁ : Set.Icc (0 : ℝ) 5 → ℝ := fun _ => 0
  set f₂ : Set.Icc (0 : ℝ) 5 → ℝ := counterexF2
  have hfne : f₁ ≠ f₂ := by
    intro heq
    have h0 := congrFun heq ⟨0, by norm_num, by norm_num⟩
    simp [f₁, f₂, counterexF2] at h0
  have hpb : IsPiecewiseBasedOn 5 f₂ {f₁, f₂} := by
    refine ⟨?_, fun t => ⟨f₂, by simp, 0, 5, by norm_num, by norm_num, by norm_num, t.2,
      fun _ _ => rfl⟩⟩
    rintro f (rfl | rfl)
    · exact continuous_const
    · exact continuous_counterexF2
  set pFull : Piece 5 := ⟨f₂, 0, 5⟩
  set p12 : Piece 5 := ⟨f₁, 1, 2⟩
  set p34 : Piece 5 := ⟨f₁, 3, 4⟩
  have hpFull : IsPiece 5 f₂ {f₁, f₂} pFull := by
    refine ⟨Or.inr rfl, by norm_num, by norm_num, by norm_num, fun _ _ => rfl, ?_⟩
    intro u v hu hule hvge hv _
    exact ⟨le_antisymm hule hu, le_antisymm hv hvge⟩
  have hp12 : IsPiece 5 f₂ {f₁, f₂} p12 := by
    refine ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro t ht; exact (counterexF2_eq_zero_iff t).mpr (Or.inl ht)
    · intro u v hu hule hvge hv heq
      have hule' : u ≤ 1 := hule
      have hvge' : 2 ≤ v := hvge
      constructor
      · by_contra hne
        have hlt : u < 1 := lt_of_le_of_ne hule' hne
        have hmem : (u + 1) / 2 ∈ Set.Icc (0 : ℝ) 5 := ⟨by linarith, by linarith⟩
        have hz : counterexF2 ⟨(u + 1) / 2, hmem⟩ = 0 :=
          heq ⟨(u + 1) / 2, hmem⟩ ⟨by linarith, by linarith⟩
        rcases (counterexF2_eq_zero_iff _).mp hz with ⟨hlo, _⟩ | ⟨hlo, _⟩ <;> linarith
      · by_contra hne
        have hgt : 2 < v := lt_of_le_of_ne hvge' (Ne.symm hne)
        set x := min v 2.5
        have hx_le1 : x ≤ v := min_le_left v 2.5
        have hx_le2 : x ≤ 2.5 := min_le_right v 2.5
        have hx_gt2 : 2 < x := lt_min hgt (by norm_num)
        have hmem : x ∈ Set.Icc (0 : ℝ) 5 := ⟨by linarith, by linarith⟩
        have hz : counterexF2 ⟨x, hmem⟩ = 0 := heq ⟨x, hmem⟩ ⟨by linarith, hx_le1⟩
        rcases (counterexF2_eq_zero_iff _).mp hz with ⟨_, hhi⟩ | ⟨hlo, _⟩ <;> linarith
  have hp34 : IsPiece 5 f₂ {f₁, f₂} p34 := by
    refine ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro t ht; exact (counterexF2_eq_zero_iff t).mpr (Or.inr ht)
    · intro u v hu hule hvge hv heq
      have hule' : u ≤ 3 := hule
      have hvge' : 4 ≤ v := hvge
      constructor
      · by_contra hne
        have hlt : u < 3 := lt_of_le_of_ne hule' hne
        set x := max u 2.5
        have hx_ge1 : u ≤ x := le_max_left u 2.5
        have hx_ge2 : 2.5 ≤ x := le_max_right u 2.5
        have hx_lt3 : x < 3 := max_lt hlt (by norm_num)
        have hmem : x ∈ Set.Icc (0 : ℝ) 5 := ⟨by linarith, by linarith⟩
        have hz : counterexF2 ⟨x, hmem⟩ = 0 := heq ⟨x, hmem⟩ ⟨hx_ge1, by linarith⟩
        rcases (counterexF2_eq_zero_iff _).mp hz with ⟨_, hhi⟩ | ⟨hlo, _⟩ <;> linarith
      · by_contra hne
        have hgt : 4 < v := lt_of_le_of_ne hvge' (Ne.symm hne)
        have hmem : (4 + v) / 2 ∈ Set.Icc (0 : ℝ) 5 := ⟨by linarith, by linarith⟩
        have hz : counterexF2 ⟨(4 + v) / 2, hmem⟩ = 0 :=
          heq ⟨(4 + v) / 2, hmem⟩ ⟨by linarith, by linarith⟩
        rcases (counterexF2_eq_zero_iff _).mp hz with ⟨_, hhi⟩ | ⟨_, hhi⟩ <;> linarith
  have hpieces_eq : pieces 5 f₂ {f₁, f₂} = {pFull, p12, p34} := by
    ext p
    simp only [pieces, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hp
      rcases hp.1 with hpf | hpf
      · have hpf_zero : ∀ t : Set.Icc (0 : ℝ) 5, t.1 ∈ Set.Icc p.left p.right →
            counterexF2 t = 0 := by
          intro t ht
          have heq := hp.2.2.2.2.1 t ht
          rw [hpf] at heq
          exact heq
        have hmid_mem : (p.left + p.right) / 2 ∈ Set.Icc (0 : ℝ) 5 :=
          ⟨by linarith [hp.2.1, hp.2.2.1], by linarith [hp.2.2.1, hp.2.2.2.1]⟩
        have hmid_z : counterexF2 ⟨(p.left + p.right) / 2, hmid_mem⟩ = 0 :=
          hpf_zero _ ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.1]⟩
        have hno25 : ¬((2.5 : ℝ) ∈ Set.Icc p.left p.right) := by
          intro h25
          have hz := hpf_zero ⟨2.5, by norm_num, by norm_num⟩ h25
          have := (counterexF2_eq_zero_iff ⟨2.5, by norm_num, by norm_num⟩).mp hz
          norm_num at this
        rcases (counterexF2_eq_zero_iff _).mp hmid_z with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · have hle : p.right ≤ 2.5 := by
            by_contra hgt; push Not at hgt
            exact hno25 ⟨by linarith [hp.2.2.1], hgt.le⟩
          have h1 : 1 ≤ p.left := by
            have hz := hpf_zero ⟨p.left, hp.2.1, hp.2.2.1.le.trans hp.2.2.2.1⟩
              ⟨le_rfl, hp.2.2.1.le⟩
            rcases (counterexF2_eq_zero_iff _).mp hz with ⟨hl, _⟩ | ⟨hl, _⟩
            · exact hl
            · linarith [hp.2.2.1]
          have h2 : p.right ≤ 2 := by
            have hz := hpf_zero ⟨p.right, hp.2.1.trans hp.2.2.1.le, hp.2.2.2.1⟩
              ⟨hp.2.2.1.le, le_rfl⟩
            rcases (counterexF2_eq_zero_iff _).mp hz with ⟨_, hr⟩ | ⟨hl, _⟩
            · exact hr
            · linarith
          have hmax := hp.2.2.2.2.2 1 2 (by norm_num) h1 h2 (by norm_num)
            (fun t ht => by rw [hpf]; exact (counterexF2_eq_zero_iff t).mpr (Or.inl ht))
          exact Or.inr (Or.inl (Piece.ext hpf hmax.1.symm hmax.2.symm))
        · have hge : 2.5 ≤ p.left := by
            by_contra hlt; push Not at hlt
            exact hno25 ⟨hlt.le, by linarith [hp.2.2.1]⟩
          have h1 : 3 ≤ p.left := by
            have hz := hpf_zero ⟨p.left, hp.2.1, hp.2.2.1.le.trans hp.2.2.2.1⟩
              ⟨le_rfl, hp.2.2.1.le⟩
            rcases (counterexF2_eq_zero_iff _).mp hz with ⟨_, hr⟩ | ⟨hl, _⟩
            · linarith
            · exact hl
          have h2 : p.right ≤ 4 := by
            have hz := hpf_zero ⟨p.right, hp.2.1.trans hp.2.2.1.le, hp.2.2.2.1⟩
              ⟨hp.2.2.1.le, le_rfl⟩
            rcases (counterexF2_eq_zero_iff _).mp hz with ⟨_, hr⟩ | ⟨_, hr⟩
            · linarith [hp.2.2.1]
            · exact hr
          have hmax := hp.2.2.2.2.2 3 4 (by norm_num) h1 h2 (by norm_num)
            (fun t ht => by rw [hpf]; exact (counterexF2_eq_zero_iff t).mpr (Or.inr ht))
          exact Or.inr (Or.inr (Piece.ext hpf hmax.1.symm hmax.2.symm))
      · have hmax := hp.2.2.2.2.2 0 5 le_rfl hp.2.1 hp.2.2.2.1 le_rfl
          (fun _ _ => by rw [hpf])
        exact Or.inl (Piece.ext hpf hmax.1.symm hmax.2.symm)
    · rintro (rfl | rfl | rfl)
      · exact hpFull
      · exact hp12
      · exact hp34
  refine ⟨5, by norm_num, f₁, f₂, f₂, continuous_const, continuous_counterexF2,
    continuous_counterexF2, hfne, hpb, ?_, ?_, ?_⟩
  · rw [hpieces_eq]; exact Set.toFinite _
  · rw [hpieces_eq, Set.ncard_eq_three]
    refine ⟨pFull, p12, p34, ?_, ?_, ?_, rfl⟩
    · intro h; exact hfne.symm (congrArg Piece.func h)
    · intro h; exact hfne.symm (congrArg Piece.func h)
    · intro h; have := congrArg Piece.left h; norm_num [p12, p34] at this
  · ext t₀
    simp only [switchpoints, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨p₁, p₂, hp₁, hp₂, hr, hl, _⟩
    have hm₁ : p₁ ∈ pieces 5 f₂ {f₁, f₂} := hp₁
    have hm₂ : p₂ ∈ pieces 5 f₂ {f₁, f₂} := hp₂
    rw [hpieces_eq] at hm₁ hm₂
    rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl <;>
      norm_num [pFull, p12, p34] at hr hl <;> linarith

/-! #### Sharp Repair of Lemma 2.4 (`switchPtsAndPieces`) -/

/-- The closed boundary set of points in `[0, M]` not lying in the open interior of any piece. -/
def pieceBoundary (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : Set ℝ :=
  Set.Icc (0 : ℝ) M \ ⋃ p ∈ pieces M h F, Set.Ioo p.left p.right

/-- Every element of `pieceBoundary M h F` lies in `[0, M]`. -/
theorem pieceBoundary_subset_Icc (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : pieceBoundary M h F ⊆ Set.Icc (0 : ℝ) M :=
  Set.sdiff_subset

/-- The boundary set `pieceBoundary M h F` is closed in `ℝ`. -/
theorem isClosed_pieceBoundary (M : ℝ) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : IsClosed (pieceBoundary M h F) :=
  isClosed_Icc.sdiff (isOpen_biUnion fun _ _ => isOpen_Ioo)

/-- The left endpoint `0` lies in `pieceBoundary M h F` whenever `0 ≤ M`. -/
theorem zero_mem_pieceBoundary {M : ℝ} (hM : 0 ≤ M) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : (0 : ℝ) ∈ pieceBoundary M h F := by
  refine ⟨⟨le_rfl, hM⟩, ?_⟩
  simp only [mem_iUnion, mem_Ioo, not_exists]
  intro p hp h0
  linarith [hp.2.1, h0.1]

/-- The right endpoint `M` lies in `pieceBoundary M h F` whenever `0 ≤ M`. -/
theorem right_mem_pieceBoundary {M : ℝ} (hM : 0 ≤ M) (h : Set.Icc (0 : ℝ) M → ℝ)
    (F : Set (Set.Icc (0 : ℝ) M → ℝ)) : M ∈ pieceBoundary M h F := by
  refine ⟨⟨hM, le_rfl⟩, ?_⟩
  simp only [mem_iUnion, mem_Ioo, not_exists]
  intro p hp hM'
  linarith [hp.2.2.2.1, hM'.2]

/-- Under `PairwiseNoIntervalOverlap`, every piece's left endpoint lies in `pieceBoundary`. -/
theorem piece_left_mem_pieceBoundary {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hno : PairwiseNoIntervalOverlap M F)
    {p : Piece M} (hp : IsPiece M h F p) : p.left ∈ pieceBoundary M h F := by
  refine ⟨⟨hp.2.1, hp.2.2.1.le.trans hp.2.2.2.1⟩, ?_⟩
  simp only [mem_iUnion, mem_Ioo, not_exists]
  intro q hq hx
  have hne : p ≠ q := by intro heq; subst heq; linarith [hx.1]
  have hlt : p.left < min p.right q.right := lt_min hp.2.2.1 hx.2
  have hy₁ : (p.left + min p.right q.right) / 2 ∈ Set.Ioo p.left p.right :=
    ⟨by linarith, by linarith [min_le_left p.right q.right]⟩
  have hy₂ : (p.left + min p.right q.right) / 2 ∈ Set.Ioo q.left q.right :=
    ⟨by linarith [hx.1], by linarith [min_le_right p.right q.right]⟩
  exact Set.disjoint_left.mp (pieces_disjoint_Ioo hno hp hq hne) hy₁ hy₂

/-- Under `PairwiseNoIntervalOverlap`, every piece's right endpoint lies in `pieceBoundary`. -/
theorem piece_right_mem_pieceBoundary {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hno : PairwiseNoIntervalOverlap M F)
    {p : Piece M} (hp : IsPiece M h F p) : p.right ∈ pieceBoundary M h F := by
  refine ⟨⟨hp.2.1.trans hp.2.2.1.le, hp.2.2.2.1⟩, ?_⟩
  simp only [mem_iUnion, mem_Ioo, not_exists]
  intro q hq hx
  have hne : p ≠ q := by intro heq; subst heq; linarith [hx.2]
  have hlt : max p.left q.left < p.right := max_lt hp.2.2.1 hx.1
  have hy₁ : (max p.left q.left + p.right) / 2 ∈ Set.Ioo p.left p.right :=
    ⟨by linarith [le_max_left p.left q.left], by linarith⟩
  have hy₂ : (max p.left q.left + p.right) / 2 ∈ Set.Ioo q.left q.right :=
    ⟨by linarith [le_max_right p.left q.left], by linarith [hx.2]⟩
  exact Set.disjoint_left.mp (pieces_disjoint_Ioo hno hp hq hne) hy₁ hy₂

private theorem pieceBoundary_subset_endpoints {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hh : Continuous h) (hpb : IsPiecewiseBasedOn M h F) :
    pieceBoundary M h F ⊆
      (fun p : Piece M => p.left) '' pieces M h F ∪
      (fun p : Piece M => p.right) '' pieces M h F := by
  intro x hx
  obtain ⟨p, hp, hxp⟩ := pieces_cover hh hpb ⟨x, hx.1⟩
  have hnot : x ∉ Set.Ioo p.left p.right := fun hmem =>
    hx.2 (Set.mem_biUnion hp hmem)
  rcases eq_or_lt_of_le hxp.1 with rfl | hlt
  · exact Or.inl ⟨p, hp, rfl⟩
  · rcases eq_or_lt_of_le hxp.2 with rfl | hlt2
    · exact Or.inr ⟨p, hp, rfl⟩
    · exact (hnot ⟨hlt, hlt2⟩).elim

private theorem pieceBoundary_countable {M : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hh : Continuous h) (hpb : IsPiecewiseBasedOn M h F)
    (hno : PairwiseNoIntervalOverlap M F) : (pieceBoundary M h F).Countable := by
  have hc := pieces_countable (h := h) hno
  exact ((hc.image _).union (hc.image _)).mono (pieceBoundary_subset_endpoints hh hpb)

/-- Any nonempty open interval `(a, b) ⊆ [0, M]` disjoint from `pieceBoundary` lies inside the
open interior of a single piece. -/
theorem exists_piece_covering_Ioo {M a b : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hno : PairwiseNoIntervalOverlap M F)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ M)
    (hdisj : Disjoint (Set.Ioo a b) (pieceBoundary M h F)) :
    ∃ p ∈ pieces M h F, Set.Ioo a b ⊆ Set.Ioo p.left p.right := by
  have hcov : Set.Ioo a b ⊆ ⋃ p ∈ pieces M h F, Set.Ioo p.left p.right := by
    intro x hx
    have hxM : x ∈ Set.Icc (0 : ℝ) M := ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    by_contra hnot
    exact Set.disjoint_left.mp hdisj hx ⟨hxM, hnot⟩
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hp_mid⟩ := Set.mem_iUnion₂.mp (hcov hmid)
  refine ⟨p, hp, ?_⟩
  let U : Set ℝ := Set.Ioo p.left p.right
  let V : Set ℝ := ⋃ q ∈ pieces M h F \ {p}, Set.Ioo q.left q.right
  have hUopen : IsOpen U := isOpen_Ioo
  have hVopen : IsOpen V := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hUV : Set.Ioo a b ⊆ U ∪ V := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp (hcov hx)
    by_cases hqp : q = p
    · subst hqp; exact Or.inl hxq
    · exact Or.inr (Set.mem_biUnion ⟨hq, hqp⟩ hxq)
  have hUVdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    obtain ⟨q, ⟨hq, hqp⟩, hxq⟩ := Set.mem_iUnion₂.mp hxV
    exact Set.disjoint_left.mp (pieces_disjoint_Ioo hno hp hq (Ne.symm hqp)) hxU hxq
  rcases (isConnected_Ioo hab).isPreconnected.subset_or_subset hUopen hVopen hUVdisj hUV with
      hsubU | hsubV
  · exact hsubU
  · exfalso
    exact Set.disjoint_left.mp hUVdisj hp_mid (hsubV hmid)

/-- An isolated point of `pieceBoundary` in `(0, M)` is a switchpoint. -/
private theorem isolated_mem_switchpoints {M x δ : ℝ} {h : Set.Icc (0 : ℝ) M → ℝ}
    {F : Set (Set.Icc (0 : ℝ) M → ℝ)} (hno : PairwiseNoIntervalOverlap M F)
    (hxB : x ∈ pieceBoundary M h F) (hx0 : 0 < x) (hxM : x < M)
    (hδ : 0 < δ) (hiso : ∀ y ∈ pieceBoundary M h F, |y - x| < δ → y = x) :
    IsSwitchpoint M h F x := by
  set ε := min (min δ x) (M - x)
  have hε : 0 < ε := lt_min (lt_min hδ hx0) (sub_pos.mpr hxM)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hεx : ε ≤ x := (min_le_left _ _).trans (min_le_right _ _)
  have hεMx : ε ≤ M - x := min_le_right _ _
  have hε0 : 0 ≤ x - ε := by linarith
  have hεM : x + ε ≤ M := by linarith
  have hdisjL : Disjoint (Set.Ioo (x - ε) x) (pieceBoundary M h F) := by
    rw [Set.disjoint_left]
    intro y hy hyB
    have habs : |y - x| < δ := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hεδ]
    linarith [hiso y hyB habs, hy.2]
  have hdisjR : Disjoint (Set.Ioo x (x + ε)) (pieceBoundary M h F) := by
    rw [Set.disjoint_left]
    intro y hy hyB
    have habs : |y - x| < δ := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hεδ]
    linarith [hiso y hyB habs, hy.1]
  obtain ⟨p₁, hp₁, hsub₁⟩ := exists_piece_covering_Ioo hno hε0 (by linarith) hxM.le hdisjL
  obtain ⟨p₂, hp₂, hsub₂⟩ := exists_piece_covering_Ioo hno hx0.le (by linarith) hεM hdisjR
  have hr₁ : p₁.right = x := by
    have hnot : x ∉ Set.Ioo p₁.left p₁.right := fun hm => hxB.2 (Set.mem_biUnion hp₁ hm)
    have hmid_in : x - ε / 2 ∈ Set.Ioo (x - ε) x := ⟨by linarith, by linarith⟩
    have hmid := hsub₁ hmid_in
    have hle : p₁.right ≤ x := by
      by_contra hgt; push Not at hgt
      exact hnot ⟨by linarith [hmid.1], hgt⟩
    have hge : x ≤ p₁.right := by
      by_contra hlt; push Not at hlt
      have hmax : max (x - ε) p₁.right < x := max_lt (by linarith) hlt
      have hz : (max (x - ε) p₁.right + x) / 2 ∈ Set.Ioo (x - ε) x :=
        ⟨by linarith [le_max_left (x - ε) p₁.right], by linarith⟩
      have hz' := hsub₁ hz
      linarith [le_max_right (x - ε) p₁.right, hz'.2]
    exact le_antisymm hle hge
  have hl₂ : p₂.left = x := by
    have hnot : x ∉ Set.Ioo p₂.left p₂.right := fun hm => hxB.2 (Set.mem_biUnion hp₂ hm)
    have hmid_in : x + ε / 2 ∈ Set.Ioo x (x + ε) := ⟨by linarith, by linarith⟩
    have hmid := hsub₂ hmid_in
    have hge : x ≤ p₂.left := by
      by_contra hlt; push Not at hlt
      exact hnot ⟨hlt, by linarith [hmid.2]⟩
    have hle : p₂.left ≤ x := by
      by_contra hgt; push Not at hgt
      have hmin : x < min (x + ε) p₂.left := lt_min (by linarith) hgt
      have hz : (x + min (x + ε) p₂.left) / 2 ∈ Set.Ioo x (x + ε) :=
        ⟨by linarith, by linarith [min_le_left (x + ε) p₂.left]⟩
      have hz' := hsub₂ hz
      linarith [min_le_right (x + ε) p₂.left, hz'.1]
    exact le_antisymm hle hge
  have hne : p₁.func ≠ p₂.func := by
    intro heq
    have hunion : EqOnSubinterval M h p₁.func p₁.left p₂.right := by
      intro t ht
      by_cases hle : t.1 ≤ x
      · exact hp₁.2.2.2.2.1 t ⟨ht.1, hr₁.symm ▸ hle⟩
      · rw [heq]
        exact hp₂.2.2.2.2.1 t ⟨hl₂.symm ▸ (le_of_not_ge hle), ht.2⟩
    have hmax := hp₁.2.2.2.2.2 p₁.left p₂.right hp₁.2.1 le_rfl
      (hr₁.symm ▸ hl₂.symm ▸ hp₂.2.2.1.le) hp₂.2.2.2.1 hunion
    linarith [hmax.2, hr₁, hl₂, hp₂.2.2.1]
  exact ⟨p₁, p₂, hp₁, hp₂, hr₁, hl₂, hne⟩

/-- When `switchpoints M h F` is finite (under `PairwiseNoIntervalOverlap`), the boundary set
equals `switchpoints M h F ∪ {0, M}` (proved via the Baire category theorem). -/
theorem pieceBoundary_eq_switchpoints_union_endpoints {M : ℝ} (hM : 0 < M)
    {h : Set.Icc (0 : ℝ) M → ℝ} {F : Set (Set.Icc (0 : ℝ) M → ℝ)}
    (hh : Continuous h) (hpb : IsPiecewiseBasedOn M h F)
    (hno : PairwiseNoIntervalOverlap M F) (hfin : (switchpoints M h F).Finite) :
    pieceBoundary M h F = switchpoints M h F ∪ {0, M} := by
  apply Set.Subset.antisymm
  · intro x hxB
    by_contra hxnot
    let S : Set ℝ := switchpoints M h F ∪ {0, M}
    let U : Set ℝ := pieceBoundary M h F \ S
    have hSfin : S.Finite := hfin.union (Set.toFinite _)
    have hU_gdelta : IsGδ U :=
      (isClosed_pieceBoundary M h F).isGδ.inter hSfin.isClosed.isOpen_compl.isGδ
    have : BaireSpace U := hU_gdelta.baireSpace_of_t2Space_locallyCompactSpace
    have hUcount : Countable U :=
      Set.countable_coe_iff.mpr ((pieceBoundary_countable hh hpb hno).mono Set.sdiff_subset)
    have hdense : ∀ u : U, Dense ({u}ᶜ : Set U) := by
      intro u
      rw [dense_iff_closure_eq, closure_compl]
      by_contra hne
      have hnonempty : (interior ({u} : Set U)).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Set.compl_empty] at hne
        exact hne rfl
      obtain ⟨v, hv⟩ := hnonempty
      have hvu : v = u := Set.mem_singleton_iff.mp (interior_subset hv)
      subst hvu
      have hopen_sing : IsOpen ({v} : Set U) := by
        rw [← interior_eq_iff_isOpen]
        exact Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hv)
      rw [isOpen_induced_iff] at hopen_sing
      obtain ⟨W, hWopen, hWsub⟩ := hopen_sing
      have hvW : v.1 ∈ W ∩ Sᶜ :=
        ⟨by
          have : v ∈ Subtype.val ⁻¹' W := hWsub.symm ▸ Set.mem_singleton v
          exact this, v.2.2⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hWopen.inter hSfin.isClosed.isOpen_compl)
        v.1 hvW
      have hv0 : 0 < v.1 := lt_of_le_of_ne v.2.1.1.1 (fun h0 => v.2.2 (Or.inr (Or.inl h0.symm)))
      have hvM : v.1 < M := lt_of_le_of_ne v.2.1.1.2 (fun h1 => v.2.2 (Or.inr (Or.inr h1)))
      have hsw : IsSwitchpoint M h F v.1 := by
        apply isolated_mem_switchpoints hno v.2.1 hv0 hvM hδ
        intro y hyB hyabs
        have hyWS : y ∈ W ∩ Sᶜ := hball (by simpa [Real.dist_eq] using hyabs)
        have hyU : y ∈ U := ⟨hyB, hyWS.2⟩
        have hy_mem : (⟨y, hyU⟩ : U) ∈ ({v} : Set U) := by
          rw [← hWsub]; exact hyWS.1
        exact congrArg Subtype.val (Set.mem_singleton_iff.mp hy_mem)
      exact v.2.2 (Or.inl hsw)
    have hall : Dense (⋂ u : U, ({u}ᶜ : Set U)) :=
      dense_iInter_of_isOpen (fun u => isClosed_singleton.isOpen_compl) hdense
    have hemp : (⋂ u : U, ({u}ᶜ : Set U)) = ∅ := by
      ext u; simp
    rw [hemp] at hall
    have : Nonempty U := ⟨⟨x, hxB, hxnot⟩⟩
    exact Set.not_nonempty_empty (hall.nonempty)
  · intro x hx
    rcases hx with ⟨p₁, _, hp₁, _, rfl, _, _⟩ | rfl | rfl
    · exact piece_right_mem_pieceBoundary hno hp₁
    · exact zero_mem_pieceBoundary hM.le h F
    · exact right_mem_pieceBoundary hM.le h F

/-- **Sharp Repaired Lemma 2.4** (`switchPtsAndPieces`, `main.tex:246-255`):
On a nondegenerate interval `[0, M]` (`0 < M`), for a continuous function `h` piecewise based on
a non-overlapping family `F` of continuous functions, `h` has finitely many (`k`) switchpoints if
and only if `h` has finitely many (`k + 1`) pieces. -/
theorem switchpoints_iff_pieces {M : ℝ} (hM : 0 < M)
    {h : Set.Icc (0 : ℝ) M → ℝ} {F : Set (Set.Icc (0 : ℝ) M → ℝ)}
    (hh : Continuous h) (hpb : IsPiecewiseBasedOn M h F)
    (hno : PairwiseNoIntervalOverlap M F) (k : ℕ) :
    ((switchpoints M h F).Finite ∧ (switchpoints M h F).ncard = k) ↔
    ((pieces M h F).Finite ∧ (pieces M h F).ncard = k + 1) := by
  have hbij : ∀ (hfin : (switchpoints M h F).Finite),
      (pieces M h F).Finite ∧ (pieces M h F).ncard = (switchpoints M h F).ncard + 1 := by
    intro hfin
    have hBeq := pieceBoundary_eq_switchpoints_union_endpoints hM hh hpb hno hfin
    have hBfin : (pieceBoundary M h F).Finite := by
      rw [hBeq]; exact hfin.union (Set.toFinite _)
    have himg : (fun p : Piece M => p.left) '' pieces M h F = pieceBoundary M h F \ {M} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨piece_left_mem_pieceBoundary hno hp, ne_of_lt (lt_of_lt_of_le hp.2.2.1 hp.2.2.2.1)⟩
      · rintro ⟨hxB, hxneM⟩
        have hxltM : x < M := lt_of_le_of_ne hxB.1.2 hxneM
        let above : Set ℝ := {y ∈ pieceBoundary M h F | x < y}
        have habove_fin : above.Finite := hBfin.subset (fun y hy => hy.1)
        have habove_ne : above.Nonempty := ⟨M, right_mem_pieceBoundary hM.le h F, hxltM⟩
        let y := habove_fin.toFinset.min' (habove_fin.toFinset_nonempty.mpr habove_ne)
        have hy_mem : y ∈ above :=
          habove_fin.mem_toFinset.mp (Finset.min'_mem _ _)
        have hdisj : Disjoint (Set.Ioo x y) (pieceBoundary M h F) := by
          rw [Set.disjoint_left]
          intro z hz hzB
          have hzy : y ≤ z := Finset.min'_le _ _ (habove_fin.mem_toFinset.mpr ⟨hzB, hz.1⟩)
          linarith [hz.2]
        obtain ⟨p, hp, hsub⟩ :=
          exists_piece_covering_Ioo hno hxB.1.1 hy_mem.2 hy_mem.1.1.2 hdisj
        refine ⟨p, hp, ?_⟩
        have hnot : x ∉ Set.Ioo p.left p.right := fun hm => hxB.2 (Set.mem_biUnion hp hm)
        have hmid_in : (x + y) / 2 ∈ Set.Ioo x y := ⟨by linarith [hy_mem.2], by linarith [hy_mem.2]⟩
        have hmid := hsub hmid_in
        have hge : x ≤ p.left := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨hlt, by linarith [hmid.2, hy_mem.2]⟩
        have hle : p.left ≤ x := by
          by_contra hgt; push Not at hgt
          have hmin : x < min y p.left := lt_min hy_mem.2 hgt
          have hz : (x + min y p.left) / 2 ∈ Set.Ioo x y :=
            ⟨by linarith, by linarith [min_le_left y p.left]⟩
          linarith [(hsub hz).1, min_le_right y p.left]
        exact le_antisymm hle hge
    have hinj : Set.InjOn (fun p : Piece M => p.left) (pieces M h F) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hleft_eq : p₁.left = p₂.left := heq
      by_contra hne
      have hlt : p₁.left < min p₁.right p₂.right := lt_min hp₁.2.2.1 (hleft_eq ▸ hp₂.2.2.1)
      have hz₁ : (p₁.left + min p₁.right p₂.right) / 2 ∈ Set.Ioo p₁.left p₁.right :=
        ⟨by linarith, by linarith [min_le_left p₁.right p₂.right]⟩
      have hz₂ : (p₁.left + min p₁.right p₂.right) / 2 ∈ Set.Ioo p₂.left p₂.right :=
        ⟨by linarith [hleft_eq], by linarith [min_le_right p₁.right p₂.right]⟩
      exact Set.disjoint_left.mp (pieces_disjoint_Ioo hno hp₁ hp₂ hne) hz₁ hz₂
    have hPfin : (pieces M h F).Finite := by
      have himg_fin : ((fun p : Piece M => p.left) '' pieces M h F).Finite := by
        rw [himg]; exact hBfin.sdiff
      exact himg_fin.of_finite_image hinj
    have hdiff_eq : pieceBoundary M h F \ {M} = insert 0 (switchpoints M h F) := by
      rw [hBeq]
      ext x
      simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hx | rfl | rfl, hneM⟩
        · exact Or.inr hx
        · exact Or.inl rfl
        · exact (hneM rfl).elim
      · rintro (rfl | hx)
        · exact ⟨Or.inr (Or.inl rfl), ne_of_lt hM⟩
        · exact ⟨Or.inl hx, ne_of_lt (switchpoint_mem_Ioo hx).2⟩
    have h0not : (0 : ℝ) ∉ switchpoints M h F := fun h0 =>
      lt_irrefl (0 : ℝ) (switchpoint_mem_Ioo h0).1
    refine ⟨hPfin, ?_⟩
    rw [← hinj.ncard_image, himg, hdiff_eq, Set.ncard_insert_of_notMem h0not hfin]
  constructor
  · rintro ⟨hfin, hcard⟩
    obtain ⟨hPfin, hPcard⟩ := hbij hfin
    exact ⟨hPfin, hPcard.trans (by rw [hcard])⟩
  · rintro ⟨hPfin, hPcard⟩
    have hsw_sub : switchpoints M h F ⊆ (fun p : Piece M => p.right) '' pieces M h F := by
      rintro x ⟨p₁, _, hp₁, _, rfl, _, _⟩
      exact ⟨p₁, hp₁, rfl⟩
    have hfin : (switchpoints M h F).Finite := (hPfin.image _).subset hsw_sub
    obtain ⟨_, hPcard'⟩ := hbij hfin
    exact ⟨hfin, by omega⟩

/-- Corollary of `switchpoints_iff_pieces`: when `h` has finitely many switchpoints, the number
of pieces is one more than the number of switchpoints. -/
theorem pieces_ncard_eq_switchpoints_ncard_add_one {M : ℝ} (hM : 0 < M)
    {h : Set.Icc (0 : ℝ) M → ℝ} {F : Set (Set.Icc (0 : ℝ) M → ℝ)}
    (hh : Continuous h) (hpb : IsPiecewiseBasedOn M h F)
    (hno : PairwiseNoIntervalOverlap M F) (hfin : (switchpoints M h F).Finite) :
    (pieces M h F).Finite ∧ (pieces M h F).ncard = (switchpoints M h F).ncard + 1 :=
  (switchpoints_iff_pieces hM hh hpb hno (switchpoints M h F).ncard).mp ⟨hfin, rfl⟩

end Papers.arxiv_2509_21681

end
