module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 10", arXiv:2504.04593 (v1), https://arxiv.org/abs/2504.04593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.Topology.FixedPoint.AdmissibleContraction
public import PaperLib.Topology.FixedPoint.WeakContraction
public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2504_04593.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Analysis of Parveen–Raman, Saluja–Jhade, and Shaheen et al.

Formalizes Sections 6–8 of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital Topology,
10* (`arXiv:2504.04593v1`):
1. Section 6 (`\label{ParvRamanAssert}`, Proposition 6.2): `0/0`
   indeterminacy of Parveen–Raman's quotient at common fixed points and explicit refutation on
   $[0, 1]_{\mathbb{Z}}$ via $x \mapsto 1 - x$.
2. Section 7 (`\label{SalujaEtal3.1}`, Proposition 7.3): weak commutativity vs.
   `Function.WeaklyCompatible`, constant-map collapse for Saluja–Jhade contractions, `#X = 1`
   characterization, and Euclidean refutation on $[0, 1]_{\mathbb{Z}}$.
3. Section 8 (`\section{\cite{ShaheenEtAl}'s iterative algorithms}`):
   - 8.1: `IsTStable`, eventual exactness ($\varepsilon_n \to 0$), and global equality
     $y_n = x_n$ (plus limit transfer) under uniform-discreteness separation bounds.
   - 8.2: Boxer–Staecker's incomplete, non-uniformly discrete digital metric space on
     $\mathbb{N}^* \subset \mathbb{Z}^1$ (`SimpleGraph.DigitalImage 1`), misquoted Berinde Lemma
     counterexample, and true Berinde lemma ($\varepsilon_n \to 0$).
   - 8.3: non-natural and non-integer values of $F(t) = t/2 + 1$ on $\mathbb{N}^*$.

## Main declarations & Source correspondence (`main-4-6-25.tex`, `arXiv:2504.04593v1`)

- Section 6 (`\label{ParvRamanAssert}`, Prop. 6.2): `parvRamanNum`,
  `parvRamanDenom`, `ParvRamanAssertion`, `parvRamanDenom_eq_zero_of_common_isFixedPt`,
  `parvRamanNum_eq_zero_of_common_isFixedPt`, `parvRaman_indeterminate_at_common_isFixedPt`,
  `parvRamanFlip`, `parvRamanFlip_cross_mul_le`, `not_exists_isFixedPt_parvRamanFlip`,
  `not_parvRamanAssertion_unitInterval`.
- Section 7 (`\label{SalujaEtal3.1}`, Prop. 7.3): `IsWeaklyCommutative`,
  `IsWeaklyCommutative.weaklyCompatible`, `IsSalujaContraction`, `IsSalujaContraction.const_left`,
  `IsSalujaContraction.const_right`, `SalujaAssertion31`, `salujaAssertion31_iff_subsingleton`,
  `not_salujaAssertion31_euclidean`.
- Section 8 (`Subsections 8.1–8.3`): `IsTStable`,
  `eventually_eq_iterate_of_isUniformlyDiscreteSpace`,
  `isTStable_of_eventually_eq_of_isUniformlyDiscreteSpace`,
  `iterate_eq_of_isUniformlyDiscreteSpace_of_dist_lt`,
  `tendsto_of_isUniformlyDiscreteSpace_of_dist_lt`, `natInvCarrier`, `natInvImage`, `natInvDist`,
  `natInvMetricSpace`, `not_isUniformlyDiscreteSpace_natInv`, `not_completeSpace_natInv`,
  `berinde_misquote_counterexample`, `berinde_lemma_of_tendsto_zero`,
  `shaheen_example1_not_nat_valued`, `shaheen_example1_not_int_valued`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_04593

open Filter Function Set
open scoped Topology

/-! ### 1. Section 6: Parveen and Raman's Rational Inequality -/

section ParveenRaman

/-- Numerator $d(x, Tx)d(x, Sy) + d(y, Sy)d(y, Tx)$ of Parveen and Raman's rational contractive
expression. -/
noncomputable def parvRamanNum {X : Type*} [PseudoMetricSpace X] (T S : X → X) (x y : X) : ℝ :=
  dist x (T x) * dist x (S y) + dist y (S y) * dist y (T x)

/-- Definitional expansion of `parvRamanNum`. -/
lemma parvRamanNum_def {X : Type*} [PseudoMetricSpace X] (T S : X → X) (x y : X) :
    parvRamanNum T S x y = dist x (T x) * dist x (S y) + dist y (S y) * dist y (T x) := by rfl

/-- Denominator $d(x, Sy) + d(y, Tx)$ of Parveen and Raman's rational contractive
expression. -/
noncomputable def parvRamanDenom {X : Type*} [PseudoMetricSpace X] (T S : X → X) (x y : X) : ℝ :=
  dist x (S y) + dist y (T x)

/-- Definitional expansion of `parvRamanDenom`. -/
lemma parvRamanDenom_def {X : Type*} [PseudoMetricSpace X] (T S : X → X) (x y : X) :
    parvRamanDenom T S x y = dist x (S y) + dist y (T x) := by rfl

/-- Parveen and Raman's claimed common fixed-point property for complete digital metric spaces,
guarded by denominator nonvanishing where the rational quotient is evaluated. -/
def ParvRamanAssertion {X : Type*} [MetricSpace X]
    (_G : SimpleGraph X) (T S : X → X) : Prop :=
  CompleteSpace X → Continuous T → Continuous S →
    (∀ x y : X, parvRamanDenom T S x y ≠ 0 →
      dist (T x) (S y) ≤ parvRamanNum T S x y / parvRamanDenom T S x y) →
    (∃ (x : ℕ → X) (φ : ℕ → ℕ) (a : X),
      (∀ n : ℕ, x (2 * n + 1) = T (x (2 * n))) ∧
      (∀ n : ℕ, x (2 * n + 2) = S (x (2 * n + 1))) ∧
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)) →
    ∃! a : X, IsFixedPt S a ∧ IsFixedPt T a

/-- At any common fixed point $x_0$ of $T$ and $S$, `parvRamanDenom T S x₀ x₀` vanishes. -/
theorem parvRamanDenom_eq_zero_of_common_isFixedPt {X : Type*} [PseudoMetricSpace X]
    {T S : X → X} {x₀ : X} (hT : IsFixedPt T x₀) (hS : IsFixedPt S x₀) :
    parvRamanDenom T S x₀ x₀ = 0 := by simp [parvRamanDenom, hT.eq, hS.eq]

/-- At any common fixed point $x_0$ of $T$ and $S$, `parvRamanNum T S x₀ x₀` also vanishes. -/
theorem parvRamanNum_eq_zero_of_common_isFixedPt {X : Type*} [PseudoMetricSpace X]
    {T S : X → X} {x₀ : X} (hT : IsFixedPt T x₀) (hS : IsFixedPt S x₀) :
    parvRamanNum T S x₀ x₀ = 0 := by simp [parvRamanNum, hT.eq, hS.eq]

/-- Whenever $T$ and $S$ share a common fixed point $x_0$, both numerator and denominator of the
Parveen–Raman quotient vanish at $(x_0, x_0)$, yielding the undefined $0/0$ form. -/
theorem parvRaman_indeterminate_at_common_isFixedPt {X : Type*} [PseudoMetricSpace X]
    {T S : X → X} {x₀ : X} (hT : IsFixedPt T x₀) (hS : IsFixedPt S x₀) :
    parvRamanNum T S x₀ x₀ = 0 ∧ parvRamanDenom T S x₀ x₀ = 0 :=
  ⟨parvRamanNum_eq_zero_of_common_isFixedPt hT hS,
    parvRamanDenom_eq_zero_of_common_isFixedPt hT hS⟩

/-- The involution $x \mapsto 1 - x$ on $[0, 1]_{\mathbb{Z}}$ (`intIntervalDigitalImage 0 1`)
used to refute `ParvRamanAssertion`. -/
def parvRamanFlip (x : (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier) :
    (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier :=
  ⟨fun _ ↦ 1 - x.1 0, by
    have hx : x.1 ∈ Combinatorics.Grid.intInterval 0 1 := x.2
    rw [Combinatorics.Grid.mem_intInterval] at hx
    change (fun _ : Fin 1 ↦ 1 - x.1 0) ∈ Combinatorics.Grid.intInterval 0 1
    rw [Combinatorics.Grid.mem_intInterval]
    omega⟩

/-- Coordinate evaluation of `parvRamanFlip`. -/
@[simp, grind =]
lemma parvRamanFlip_apply_coord
    (x : (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier) (i : Fin 1) :
    (parvRamanFlip x).1 i = 1 - x.1 0 := by rfl

private def unitPt0 : (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier :=
  ⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr ⟨le_rfl, zero_le_one⟩⟩

private def unitPt1 : (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier :=
  ⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr ⟨zero_le_one, le_rfl⟩⟩

private lemma unitPt_cases (x : (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier) :
    x = unitPt0 ∨ x = unitPt1 := by
  have hx : x.1 ∈ Combinatorics.Grid.intInterval 0 1 := x.2
  rw [Combinatorics.Grid.mem_intInterval] at hx
  rcases (by omega : x.1 0 = 0 ∨ x.1 0 = 1) with h0 | h1
  · left; exact Subtype.ext (funext fun i ↦ by fin_cases i; exact h0)
  · right; exact Subtype.ext (funext fun i ↦ by fin_cases i; exact h1)

private lemma parvRamanFlip_unitPt0 : parvRamanFlip unitPt0 = unitPt1 := by
  ext i; fin_cases i; norm_num [parvRamanFlip, unitPt0, unitPt1]

private lemma parvRamanFlip_unitPt1 : parvRamanFlip unitPt1 = unitPt0 := by
  ext i; fin_cases i; norm_num [parvRamanFlip, unitPt0, unitPt1]

private lemma dist_unitPt0_unitPt1 :
    @dist _ (subsetLpMetricSpace
      (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier
      (le_rfl : (1 : ℝ) ≤ 1)).toDist unitPt0 unitPt1 = 1 := by
  rw [subsetLpMetricSpace_dist, lpDist_def]; simp [unitPt0, unitPt1]

/-- On $[0, 1]_{\mathbb{Z}}$ with the $\ell_1$ metric, `parvRamanFlip` satisfies the
cross-multiplied Parveen–Raman inequality everywhere. -/
theorem parvRamanFlip_cross_mul_le
    (x y : (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier) :
    let m := subsetLpMetricSpace
      (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier (le_rfl : (1 : ℝ) ≤ 1)
    @dist _ m.toDist (parvRamanFlip x) (parvRamanFlip y) *
        @parvRamanDenom _ m.toPseudoMetricSpace parvRamanFlip parvRamanFlip x y ≤
      @parvRamanNum _ m.toPseudoMetricSpace parvRamanFlip parvRamanFlip x y := by
  intro m
  have hself0 : @dist _ m.toDist unitPt0 unitPt0 = 0 := @dist_self _ m.toPseudoMetricSpace _
  have hself1 : @dist _ m.toDist unitPt1 unitPt1 = 0 := @dist_self _ m.toPseudoMetricSpace _
  have h10 : @dist _ m.toDist unitPt1 unitPt0 = 1 :=
    (@dist_comm _ m.toPseudoMetricSpace unitPt1 unitPt0).trans dist_unitPt0_unitPt1
  rcases unitPt_cases x with rfl | rfl <;> rcases unitPt_cases y with rfl | rfl <;>
    simp only [parvRamanNum, parvRamanDenom, parvRamanFlip_unitPt0, parvRamanFlip_unitPt1,
      dist_unitPt0_unitPt1, h10, hself0, hself1] <;>
    norm_num

/-- `parvRamanFlip` has no fixed point on $[0, 1]_{\mathbb{Z}}$. -/
theorem not_exists_isFixedPt_parvRamanFlip :
    ¬ ∃ a : (SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one).carrier,
      IsFixedPt parvRamanFlip a ∧ IsFixedPt parvRamanFlip a := by
  rintro ⟨a, ha, _⟩
  have h0 := congrArg (fun v ↦ v.1 0) ha
  simp [parvRamanFlip] at h0; omega

/-- Explicit refutation of `ParvRamanAssertion` on $[0, 1]_{\mathbb{Z}}$
(`SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one`) with $d_1$ and $T = S = \text{flip}$. -/
theorem not_parvRamanAssertion_unitInterval :
    let I := SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one
    let m := subsetLpMetricSpace I.carrier (le_rfl : (1 : ℝ) ≤ 1)
    ¬ @ParvRamanAssertion I.carrier m I.adj parvRamanFlip parvRamanFlip := by
  intro I m hassert
  have hud : @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace :=
    isUniformlyDiscreteSpace_subsetLpMetricSpace I.carrier le_rfl
  have hcomp : @CompleteSpace I.carrier m.toUniformSpace :=
    @completeSpace_of_isUniformlyDiscreteSpace I.carrier m hud
  have hcont :
      @Continuous I.carrier I.carrier m.toUniformSpace.toTopologicalSpace
        m.toUniformSpace.toTopologicalSpace parvRamanFlip :=
    @continuous_of_isUniformlyDiscreteSpace I.carrier I.carrier m m hud parvRamanFlip
  have hineq : ∀ x y : I.carrier,
      @parvRamanDenom I.carrier m.toPseudoMetricSpace parvRamanFlip parvRamanFlip x y ≠ 0 →
        @dist I.carrier m.toDist (parvRamanFlip x) (parvRamanFlip y) ≤
          @parvRamanNum I.carrier m.toPseudoMetricSpace parvRamanFlip parvRamanFlip x y /
            @parvRamanDenom I.carrier m.toPseudoMetricSpace parvRamanFlip parvRamanFlip x y := by
    intro x y hden
    have hnn : 0 ≤ @parvRamanDenom I.carrier m.toPseudoMetricSpace
        parvRamanFlip parvRamanFlip x y :=
      add_nonneg (@dist_nonneg I.carrier m.toPseudoMetricSpace _ _)
        (@dist_nonneg I.carrier m.toPseudoMetricSpace _ _)
    exact (le_div_iff₀ (lt_of_le_of_ne hnn hden.symm)).mpr (parvRamanFlip_cross_mul_le x y)
  let seq : ℕ → I.carrier := fun n ↦ if n % 2 = 0 then unitPt0 else unitPt1
  have hsub : ∃ (x : ℕ → I.carrier) (φ : ℕ → ℕ) (a : I.carrier),
      (∀ n : ℕ, x (2 * n + 1) = parvRamanFlip (x (2 * n))) ∧
      (∀ n : ℕ, x (2 * n + 2) = parvRamanFlip (x (2 * n + 1))) ∧ StrictMono φ ∧
      @Tendsto ℕ I.carrier (x ∘ φ) atTop
        (@nhds I.carrier m.toUniformSpace.toTopologicalSpace a) := by
    refine ⟨seq, fun k ↦ 2 * k, unitPt0, ?_, ?_, fun _ _ hab ↦ by dsimp; omega, ?_⟩
    · intro n
      have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
      have h0 : (2 * n) % 2 = 0 := by omega
      simp only [seq, h1, h0, ↓reduceIte, parvRamanFlip_unitPt0]
    · intro n
      have h2 : (2 * n + 2) % 2 = 0 := by omega
      have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
      simp only [seq, h2, h1, ↓reduceIte, parvRamanFlip_unitPt1]
    · have hcomp_eq : (seq ∘ fun k ↦ 2 * k) = fun _ ↦ unitPt0 := by
        funext k; dsimp; simp [seq, show (2 * k) % 2 = 0 by omega]
      rw [hcomp_eq]
      exact @tendsto_const_nhds I.carrier m.toUniformSpace.toTopologicalSpace ℕ unitPt0 atTop
  obtain ⟨a, ha, _⟩ := hassert hcomp hcont hcont hineq hsub
  exact not_exists_isFixedPt_parvRamanFlip ⟨a, ha⟩

end ParveenRaman

/-! ### 2. Section 7: Saluja and Jhade's Contractive Framework -/

section SalujaJhade

/-- Two self-maps $S, T : X \to X$ on a pseudometric space are **weakly commutative** if
$d(S(T x), T(S x)) \le d(S x, T x)$ for all $x \in X$. -/
def IsWeaklyCommutative {X : Type*} [PseudoMetricSpace X] (S T : X → X) : Prop :=
  ∀ x : X, dist (S (T x)) (T (S x)) ≤ dist (S x) (T x)

/-- Definitional expansion of `IsWeaklyCommutative`. -/
lemma isWeaklyCommutative_def {X : Type*} [PseudoMetricSpace X] (S T : X → X) :
    IsWeaklyCommutative S T = ∀ x : X, dist (S (T x)) (T (S x)) ≤ dist (S x) (T x) := by
  rfl

/-- Logical characterization of `IsWeaklyCommutative`. -/
@[simp, grind =]
lemma isWeaklyCommutative_iff {X : Type*} [PseudoMetricSpace X] {S T : X → X} :
    IsWeaklyCommutative S T ↔ ∀ x : X, dist (S (T x)) (T (S x)) ≤ dist (S x) (T x) :=
  Iff.rfl

/-- On a metric space, every weakly commutative pair of maps is weakly compatible in the sense of
Jungck (`Function.WeaklyCompatible`). -/
theorem IsWeaklyCommutative.weaklyCompatible {X : Type*} [MetricSpace X] {S T : X → X}
    (h : IsWeaklyCommutative S T) : Function.WeaklyCompatible S T := by
  intro x hx
  have hzero : dist (S x) (T x) = 0 := by rw [hx, dist_self]
  exact dist_le_zero.mp ((h x).trans_eq hzero)

/-- Saluja and Jhade's contractive condition $d(Ju, Jq) + d(Ku, Kq) \le \xi\,d(Ku, Kq)$ for all
$u, q \in X$ and some $0 \le \xi < 1$. -/
def IsSalujaContraction {X : Type*} [PseudoMetricSpace X] (ξ : ℝ) (J K : X → X) : Prop :=
  0 ≤ ξ ∧ ξ < 1 ∧
    ∀ u q : X, dist (J u) (J q) + dist (K u) (K q) ≤ ξ * dist (K u) (K q)

/-- Definitional expansion of `IsSalujaContraction`. -/
lemma isSalujaContraction_def {X : Type*} [PseudoMetricSpace X] (ξ : ℝ) (J K : X → X) :
    IsSalujaContraction ξ J K =
      (0 ≤ ξ ∧ ξ < 1 ∧
        ∀ u q : X, dist (J u) (J q) + dist (K u) (K q) ≤ ξ * dist (K u) (K q)) := by
  rfl

/-- Under `IsSalujaContraction ξ J K` on a metric space, $J$ is constant. -/
theorem IsSalujaContraction.const_left {X : Type*} [MetricSpace X] {ξ : ℝ} {J K : X → X}
    (h : IsSalujaContraction ξ J K) (u q : X) : J u = J q := by
  obtain ⟨_, hξ1, hlip⟩ := h
  have h1 := hlip u q
  have hJ0 : 0 ≤ dist (J u) (J q) := dist_nonneg
  have hK0 : 0 ≤ dist (K u) (K q) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

/-- Under `IsSalujaContraction ξ J K` on a metric space, $K$ is constant. -/
theorem IsSalujaContraction.const_right {X : Type*} [MetricSpace X] {ξ : ℝ} {J K : X → X}
    (h : IsSalujaContraction ξ J K) (u q : X) : K u = K q := by
  obtain ⟨_, hξ1, hlip⟩ := h
  have h1 := hlip u q
  have hJ0 : 0 ≤ dist (J u) (J q) := dist_nonneg
  have hK0 : 0 ≤ dist (K u) (K q) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

/-- Saluja and Jhade's claimed common fixed-point property instantiated on a digital metric space
`(X, d, G)`. -/
def SalujaAssertion31 (X : Type*) [MetricSpace X] (_G : SimpleGraph X) : Prop :=
  ∀ (J K : X → X) (ξ : ℝ),
    Continuous K →
    IsWeaklyCommutative J K →
    IsSalujaContraction ξ J K →
    ∃ z : X, IsFixedPt J z ∧ IsFixedPt K z

/-- Definitional expansion of `SalujaAssertion31`. -/
lemma salujaAssertion31_def (X : Type*) [MetricSpace X] (G : SimpleGraph X) :
    SalujaAssertion31 X G =
      ∀ (J K : X → X) (ξ : ℝ),
        Continuous K →
        IsWeaklyCommutative J K →
        IsSalujaContraction ξ J K →
        ∃ z : X, IsFixedPt J z ∧ IsFixedPt K z := by
  rfl

/-- On a nonempty digital metric space `(X, d, G)`, `SalujaAssertion31 X G` holds for all
admissible pairs $(J, K)$ if and only if $\# X = 1$ (`Subsingleton X`). -/
theorem salujaAssertion31_iff_subsingleton (X : Type*) [MetricSpace X] [Nonempty X]
    (G : SimpleGraph X) :
    SalujaAssertion31 X G ↔ Subsingleton X := by
  constructor
  · intro hsal
    refine ⟨fun x y ↦ ?_⟩
    by_contra hxy
    let J : X → X := fun _ ↦ x
    let K : X → X := fun _ ↦ y
    have hKcont : Continuous K := continuous_const
    have hwc : IsWeaklyCommutative J K := fun u ↦ by simp [J, K]
    have hcontr : IsSalujaContraction 0 J K := by
      refine ⟨le_rfl, zero_lt_one, fun u q ↦ ?_⟩; simp [J, K]
    obtain ⟨z, hzJ, hzK⟩ := hsal J K 0 hKcont hwc hcontr
    exact hxy ((hzJ : x = z).trans (hzK : y = z).symm)
  · intro hsub J K _ _ _ _
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨x₀, Subsingleton.elim (J x₀) x₀, Subsingleton.elim (K x₀) x₀⟩

/-- Explicit refutation of `SalujaAssertion31` on $[0, 1]_{\mathbb{Z}}$ equipped with the
Euclidean metric ($p = 2$). -/
theorem not_salujaAssertion31_euclidean :
    let I := SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one
    let m := subsetLpMetricSpace (Combinatorics.Grid.intInterval 0 1) (by norm_num : (1 : ℝ) ≤ 2)
    ¬ @SalujaAssertion31 I.carrier m I.adj := by
  intro I m
  rw [@salujaAssertion31_iff_subsingleton I.carrier m _ I.adj]
  intro hsub
  have h01 : (0 : ℤ) = 1 :=
    congrArg (fun z : I.carrier ↦ z.1 0) (Subsingleton.elim unitPt0 unitPt1)
  omega

end SalujaJhade

/-! ### 3. Section 8: Iterative Algorithms, Incomplete Digital Metrics, and Counterexamples -/

section ShaheenEtAl

/-- Harder and Hicks's definition of **$T$-stability** at a fixed point $p \in \mathrm{Fix}(T)$:
$p$ is a fixed point of $T$, and every sequence $(y_n)$ with residual
$\varepsilon_n = d(y_{n+1}, f(T, y_n)) \to 0$ satisfies $y_n \to p$. -/
def IsTStable {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : (X → X) → X → X)
    (p : X) : Prop :=
  IsFixedPt T p ∧
    ∀ y : ℕ → X,
      Tendsto (fun n ↦ dist (y (n + 1)) (f T (y n))) atTop (𝓝 0) →
      Tendsto y atTop (𝓝 p)

/-- Definitional expansion of `IsTStable`. -/
lemma isTStable_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : (X → X) → X → X)
    (p : X) :
    IsTStable T f p =
      (IsFixedPt T p ∧
        ∀ y : ℕ → X,
          Tendsto (fun n ↦ dist (y (n + 1)) (f T (y n))) atTop (𝓝 0) →
          Tendsto y atTop (𝓝 p)) := by
  rfl

/-- Logical characterization of `IsTStable`. -/
@[simp, grind =]
lemma isTStable_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {f : (X → X) → X → X}
    {p : X} :
    IsTStable T f p ↔
      IsFixedPt T p ∧
        ∀ y : ℕ → X,
          Tendsto (fun n ↦ dist (y (n + 1)) (f T (y n))) atTop (𝓝 0) →
          Tendsto y atTop (𝓝 p) :=
  Iff.rfl

/-- In a uniformly discrete metric space, any approximate iteration sequence $(y_n)$ whose
residual $\varepsilon_n = d(y_{n+1}, f(T, y_n))$ tends to $0$ satisfies
$y_{n+1} = f(T, y_n)$ for all sufficiently large $n$. -/
theorem eventually_eq_iterate_of_isUniformlyDiscreteSpace {X : Type*} [MetricSpace X]
    (hud : Metric.IsUniformlyDiscreteSpace X) (T : X → X) (f : (X → X) → X → X) (y : ℕ → X)
    (heps : Tendsto (fun n ↦ dist (y (n + 1)) (f T (y n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, y (n + 1) = f T (y n) := by
  obtain ⟨ε, hε, hdisc⟩ := Metric.isUniformlyDiscreteSpace_iff_lt_imp_eq.mp hud
  rw [Metric.tendsto_atTop] at heps
  obtain ⟨N, hN⟩ := heps ε hε
  rw [eventually_atTop]
  refine ⟨N, fun n hn ↦ hdisc _ _ ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN n hn

/-- In a uniformly discrete metric space, verifying $T$-stability reduces to convergence of
sequences that are eventually exact iterates $y_{n+1} = f(T, y_n)$. -/
theorem isTStable_of_eventually_eq_of_isUniformlyDiscreteSpace {X : Type*} [MetricSpace X]
    (hud : Metric.IsUniformlyDiscreteSpace X) (T : X → X) (f : (X → X) → X → X) (p : X)
    (hp : IsFixedPt T p)
    (hconv : ∀ y : ℕ → X, (∀ᶠ n in atTop, y (n + 1) = f T (y n)) → Tendsto y atTop (𝓝 p)) :
    IsTStable T f p :=
  ⟨hp, fun y heps ↦ hconv y (eventually_eq_iterate_of_isUniformlyDiscreteSpace hud T f y heps)⟩

/-- In a uniformly discrete metric space with separation threshold $\delta > 0$, if $y_0 = x_0$,
$x_{n+1} = f(T, x_n)$, and every step rounding error satisfies
$d(y_{n+1}, f(T, y_n)) < \delta$, then $y_n = x_n$ for all $n$. -/
theorem iterate_eq_of_isUniformlyDiscreteSpace_of_dist_lt {X : Type*} [MetricSpace X]
    {T : X → X} {f : (X → X) → X → X} {x y : ℕ → X} {δ : ℝ}
    (_hδ : 0 < δ) (hdisc : ∀ u v : X, dist u v < δ → u = v)
    (hy0 : y 0 = x 0) (hx : ∀ n : ℕ, x (n + 1) = f T (x n))
    (hy : ∀ n : ℕ, dist (y (n + 1)) (f T (y n)) < δ) :
    ∀ n : ℕ, y n = x n := by
  intro n
  induction n with
  | zero => exact hy0
  | succ n ih =>
    have hstep : y (n + 1) = f T (y n) := hdisc _ _ (hy n)
    rw [hstep, ih, ← hx n]

/-- Under the hypotheses of `iterate_eq_of_isUniformlyDiscreteSpace_of_dist_lt`, convergence
$x_n \to p$ immediately implies $y_n \to p$. -/
theorem tendsto_of_isUniformlyDiscreteSpace_of_dist_lt {X : Type*} [MetricSpace X]
    {T : X → X} {f : (X → X) → X → X} {x y : ℕ → X} {δ : ℝ} {p : X}
    (hδ : 0 < δ) (hdisc : ∀ u v : X, dist u v < δ → u = v)
    (hy0 : y 0 = x 0) (hx : ∀ n : ℕ, x (n + 1) = f T (x n))
    (hy : ∀ n : ℕ, dist (y (n + 1)) (f T (y n)) < δ)
    (hp : Tendsto x atTop (𝓝 p)) :
    Tendsto y atTop (𝓝 p) := by
  have heq : y = x :=
    funext (iterate_eq_of_isUniformlyDiscreteSpace_of_dist_lt hδ hdisc hy0 hx hy)
  rwa [heq]

/-- Carrier subset $\mathbb{N}^* = \{x \in \mathbb{Z}^1 \mid 0 \le x_0\}$ for the
Boxer–Staecker incomplete digital metric space witness. -/
def natInvCarrier : Set (Fin 1 → ℤ) :=
  {x | 0 ≤ x 0}

/-- Definitional expansion of `natInvCarrier`. -/
lemma natInvCarrier_def : natInvCarrier = {x : Fin 1 → ℤ | 0 ≤ x 0} := by
  rfl

/-- Membership characterization for `natInvCarrier`. -/
@[simp, grind =]
lemma mem_natInvCarrier {x : Fin 1 → ℤ} : x ∈ natInvCarrier ↔ 0 ≤ x 0 := by
  rw [natInvCarrier_def]; rfl

/-- Canonical `SimpleGraph.DigitalImage 1` on $\mathbb{N}^* \subset \mathbb{Z}^1$ with
$c_1$-adjacency. -/
def natInvImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos natInvCarrier ⟨0, mem_natInvCarrier.mpr le_rfl⟩

/-- Definitional expansion of `natInvImage`. -/
lemma natInvImage_def :
    natInvImage =
      SimpleGraph.cuDigitalImage 1 1 Nat.one_pos natInvCarrier
        ⟨0, mem_natInvCarrier.mpr le_rfl⟩ := by
  rfl

/-- Carrier of `natInvImage`. -/
@[simp, grind =]
lemma natInvImage_carrier : natInvImage.carrier = natInvCarrier := by
  change (SimpleGraph.cuDigitalImage 1 1 Nat.one_pos natInvCarrier
    ⟨0, mem_natInvCarrier.mpr le_rfl⟩).carrier = natInvCarrier
  exact SimpleGraph.cuDigitalImage_carrier _ _ _ _ _

/-- Adjacency characterization for `natInvImage`. -/
@[simp, grind =]
lemma natInvImage_adj (m n : natInvImage.carrier) :
    natInvImage.adj.Adj m n ↔ Combinatorics.Grid.cuAdj 1 1 m.1 n.1 := by
  change (Combinatorics.Grid.cuAdjGraph 1 1).Adj m.1 n.1 ↔ Combinatorics.Grid.cuAdj 1 1 m.1 n.1
  exact Combinatorics.Grid.cuAdjGraph_adj

/-- The reciprocal distance $d(m, n) = |1/(m_0 + 1) - 1/(n_0 + 1)|$ on `natInvImage.carrier`. -/
noncomputable def natInvDist (m n : natInvImage.carrier) : ℝ :=
  |(1 : ℝ) / ((m.1 0 : ℝ) + 1) - (1 : ℝ) / ((n.1 0 : ℝ) + 1)|

/-- Definitional expansion of `natInvDist`. -/
lemma natInvDist_def (m n : natInvImage.carrier) :
    natInvDist m n = |(1 : ℝ) / ((m.1 0 : ℝ) + 1) - (1 : ℝ) / ((n.1 0 : ℝ) + 1)| := by
  rfl

/-- Nonnegativity of `natInvDist`. -/
lemma natInvDist_nonneg (m n : natInvImage.carrier) : 0 ≤ natInvDist m n :=
  abs_nonneg _

/-- Characterization of `natInvDist m n = 0`. -/
lemma natInvDist_eq_zero_iff (m n : natInvImage.carrier) : natInvDist m n = 0 ↔ m = n := by
  rw [natInvDist_def, abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    have hm_int : 0 ≤ m.1 0 := mem_natInvCarrier.mp (natInvImage_carrier ▸ m.2)
    have hn_int : 0 ≤ n.1 0 := mem_natInvCarrier.mp (natInvImage_carrier ▸ n.2)
    have hm0 : (0 : ℝ) ≤ (m.1 0 : ℝ) := Int.cast_nonneg hm_int
    have hn0 : (0 : ℝ) ≤ (n.1 0 : ℝ) := Int.cast_nonneg hn_int
    have hmul := (div_eq_div_iff (by positivity : (m.1 0 : ℝ) + 1 ≠ 0)
      (by positivity : (n.1 0 : ℝ) + 1 ≠ 0)).mp h
    have hint : m.1 0 = n.1 0 := Int.cast_injective (by linarith : (m.1 0 : ℝ) = (n.1 0 : ℝ))
    exact Subtype.ext (funext fun i ↦ by fin_cases i; exact hint)
  · intro h; rw [h]

/-- Metric space structure on `natInvImage.carrier` induced by `natInvDist`. -/
@[instance_reducible]
noncomputable def natInvMetricSpace : MetricSpace natInvImage.carrier where
  dist := natInvDist
  dist_self m := by simp [natInvDist]
  dist_comm m n := abs_sub_comm _ _
  dist_triangle m k n := abs_sub_le _ _ _
  eq_of_dist_eq_zero h := (natInvDist_eq_zero_iff _ _).mp h
  edist_dist m n := by simp [ENNReal.ofReal_eq_coe_nnreal (natInvDist_nonneg m n)]

/-- Distance formula for `natInvMetricSpace`. -/
@[simp]
lemma natInvMetricSpace_dist (m n : natInvImage.carrier) :
    @dist natInvImage.carrier natInvMetricSpace.toDist m n = natInvDist m n := by
  rfl

private def natInvPt (n : ℕ) : natInvImage.carrier :=
  ⟨fun _ ↦ (n : ℤ), by simp [Int.natCast_nonneg n]⟩

/-- A digital metric space need not be complete: on `natInvImage` equipped with
`natInvMetricSpace`, the sequence $x_n = n$ is Cauchy yet has no limit in `natInvImage`. -/
theorem not_completeSpace_natInv :
    ¬ @CompleteSpace natInvImage.carrier natInvMetricSpace.toUniformSpace := by
  intro hcomp
  have hcauchy : @CauchySeq natInvImage.carrier ℕ natInvMetricSpace.toUniformSpace _ natInvPt := by
    rw [@Metric.cauchySeq_iff natInvImage.carrier ℕ natInvMetricSpace.toPseudoMetricSpace]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN' : (2 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hinv_m : (1 : ℝ) / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hm1]; have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; nlinarith
    have hinv_n : (1 : ℝ) / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hn1]; have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; nlinarith
    rw [natInvMetricSpace_dist, natInvDist_def]
    have hpm : (natInvPt m).1 0 = (m : ℤ) := rfl
    have hpn : (natInvPt n).1 0 = (n : ℤ) := rfl
    rw [hpm, hpn, Int.cast_natCast, Int.cast_natCast, abs_lt]
    constructor <;> linarith [one_div_pos.mpr hm1, one_div_pos.mpr hn1]
  obtain ⟨L, hL⟩ := @cauchySeq_tendsto_of_complete natInvImage.carrier ℕ
    natInvMetricSpace.toUniformSpace _ hcomp natInvPt hcauchy
  rw [@Metric.tendsto_atTop natInvImage.carrier ℕ natInvMetricSpace.toPseudoMetricSpace] at hL
  have hL0 : 0 ≤ L.1 0 := mem_natInvCarrier.mp (natInvImage_carrier ▸ L.2)
  let k : ℕ := (L.1 0).toNat
  have hk_real : (k : ℝ) = (L.1 0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hL0
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨N, hN⟩ := hL ((1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) (by positivity)
  let m : ℕ := max N (2 * k + 2)
  have hmL : 2 * k + 1 < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right N _)
  have hdist := hN m (le_max_left N _)
  rw [natInvMetricSpace_dist, natInvDist_def] at hdist
  have hpt : (natInvPt m).1 0 = (m : ℤ) := rfl
  rw [hpt, Int.cast_natCast, ← hk_real] at hdist
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt_denom : ((k : ℝ) + 1) < (m : ℝ) + 1 := by
    have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega); linarith
  have hinv_lt : (1 : ℝ) / ((m : ℝ) + 1) < (1 : ℝ) / ((k : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hk1 hlt_denom
  rw [abs_of_neg (by linarith)] at hdist
  have hhalf' : (1 : ℝ) / (2 * ((k : ℝ) + 1)) < (1 : ℝ) / ((m : ℝ) + 1) := by
    have hmul : (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) := by
      field_simp
    linarith
  have hle_m : (m : ℝ) + 1 < 2 * ((k : ℝ) + 1) :=
    (one_div_lt_one_div (by positivity) hm1).mp hhalf'
  have hm_cast : (2 * (k : ℝ) + 1) < (m : ℝ) := by exact_mod_cast hmL
  linarith

/-- Consequently, `natInvImage` equipped with `natInvMetricSpace` is not uniformly discrete. -/
theorem not_isUniformlyDiscreteSpace_natInv :
    ¬ @Metric.IsUniformlyDiscreteSpace natInvImage.carrier
      natInvMetricSpace.toPseudoMetricSpace :=
  fun hud ↦ not_completeSpace_natInv
    (@Metric.IsUniformlyDiscreteSpace.completeSpace natInvImage.carrier natInvMetricSpace hud)

/-- Replacing $\varepsilon_n \to 0$ with an unrelated sequence $\nu_n \to 0$ in
$a_{n+1} \le \delta a_n + \varepsilon_n$ fails to imply $a_n \to 0$, as witnessed by $a_n = 1$,
$\delta = 1/2$, $\varepsilon_n = 1/2$, and $\nu_n = 0$. -/
theorem berinde_misquote_counterexample :
    ∃ (a ε ν : ℕ → ℝ) (δ : ℝ),
      0 ≤ δ ∧ δ < 1 ∧
      (∀ n : ℕ, 0 ≤ a n) ∧ (∀ n : ℕ, 0 ≤ ε n) ∧
      (∀ n : ℕ, a (n + 1) ≤ δ * a n + ε n) ∧
      Tendsto ν atTop (𝓝 0) ∧ ¬ Tendsto a atTop (𝓝 0) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1 / 2, fun _ ↦ 0, 1 / 2,
    by norm_num, by norm_num, fun _ ↦ zero_le_one, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, tendsto_const_nhds, ?_⟩
  intro hlim
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h1

/-- Berinde's Lemma 1 (the true version): if $0 \le \delta < 1$, $a_n \ge 0$, $\varepsilon_n \ge 0$,
$a_{n+1} \le \delta a_n + \varepsilon_n$ for all $n$, and $\varepsilon_n \to 0$, then
$a_n \to 0$. -/
theorem berinde_lemma_of_tendsto_zero {a ε : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ha : ∀ n : ℕ, 0 ≤ a n) (hε : ∀ n : ℕ, 0 ≤ ε n)
    (hle : ∀ n : ℕ, a (n + 1) ≤ δ * a n + ε n)
    (htend : Tendsto ε atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro η hη
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨N₁, hN₁⟩ := htend (η * (1 - δ) / 2) (by positivity)
  have hbound : ∀ k : ℕ, a (N₁ + k) ≤ δ ^ k * a N₁ + η / 2 := by
    intro k
    induction k with
    | zero => simp only [add_zero, pow_zero, one_mul]; linarith
    | succ k ih =>
      have hε_lt : ε (N₁ + k) < η * (1 - δ) / 2 := by
        have hlt := hN₁ (N₁ + k) (Nat.le_add_right N₁ k)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hε (N₁ + k))] at hlt
      have hstep : a (N₁ + (k + 1)) ≤ δ * a (N₁ + k) + ε (N₁ + k) := by
        simpa only [Nat.add_assoc] using hle (N₁ + k)
      have hmul : δ * a (N₁ + k) ≤ δ * (δ ^ k * a N₁ + η / 2) :=
        mul_le_mul_of_nonneg_left ih hδ0
      have hring : δ * (δ ^ k * a N₁ + η / 2) + η * (1 - δ) / 2 =
          δ ^ (k + 1) * a N₁ + η / 2 := by ring
      linarith
  have hpow : Tendsto (fun k : ℕ ↦ δ ^ k * a N₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const (a N₁)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨N₂, hN₂⟩ := hpow (η / 2) (half_pos hη)
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  have hn_eq : N₁ + (n - N₁) = n := Nat.add_sub_of_le (le_trans (Nat.le_add_right N₁ N₂) hn)
  have hpow_lt : δ ^ (n - N₁) * a N₁ < η / 2 := by
    have hnn : 0 ≤ δ ^ (n - N₁) * a N₁ := mul_nonneg (pow_nonneg hδ0 _) (ha N₁)
    have hlt := hN₂ (n - N₁) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
  have ha_lt : a n < η := by rw [← hn_eq]; linarith [hbound (n - N₁)]
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]

/-- The affine map $F(t) = t / 2 + 1$ does not map $\mathbb{N}^* = \mathbb{N} \cup \{0\}$ into
$\mathbb{N}^*$: for every odd integer $2n + 1$, $F(2n + 1)$ is not a natural number. -/
theorem shaheen_example1_not_nat_valued (n : ℕ) :
    ((2 * n + 1 : ℝ) / 2 + 1) ∉ range (Nat.cast : ℕ → ℝ) := by
  rintro ⟨k, hk⟩
  have h2 : (2 * (n : ℝ) + 1) + 2 = 2 * (k : ℝ) := by linarith
  have hnat : 2 * n + 3 = 2 * k := by exact_mod_cast h2
  omega

/-- More generally, $F(2n + 1) = (2n + 1) / 2 + 1$ is not an integer for any $n \in \mathbb{N}$. -/
theorem shaheen_example1_not_int_valued (n : ℕ) :
    ((2 * (n : ℝ) + 1) / 2 + 1) ∉ range (Int.cast : ℤ → ℝ) := by
  rintro ⟨k, hk⟩
  have h2 : (2 * (n : ℝ) + 1) + 2 = 2 * (k : ℝ) := by linarith
  have hint : 2 * (n : ℤ) + 3 = 2 * k := by exact_mod_cast h2
  omega

end ShaheenEtAl

end Papers.arxiv_2504_04593
