module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities",
   arXiv:2507.02881 (v1), https://arxiv.org/abs/2507.02881v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.JungckContraction
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions for $C_q$-Commuting Maps and Generalized Gregús-Type Inequalities

This module defines the core predicates and operators used in Babu, Negash, and Bogale
(`arXiv:2507.02881v1`): reciprocal continuity (`ReciprocallyContinuousOn`), affine, affine-at-$q$,
and $q$-affine self-mappings (`IsAffineOn`, `IsAffineAtOn`, `IsQAffineOn`), radial dilations
(`dilatedMap`), $C_q$-commuting pairs (`cqSet`, `IsCqCommutingOn`), demiclosedness and weak
continuity (`IsDemiclosedAtOn`, `IsSeqWeaklyContinuousOn`, `IsWeaklyContinuousOn`), best
approximant sets (`bestApproximants`), and the generalized Gregús-type quadratic inequality
(`SatisfiesGregusQuadIneq`).

## Main declarations

- `Papers.arxiv_2507_02881.ReciprocallyContinuousOn`: Pant's sequential reciprocal continuity on
  a subset $E$.
- `Papers.arxiv_2507_02881.IsAffineOn`, `Papers.arxiv_2507_02881.IsAffineAtOn`,
  `Papers.arxiv_2507_02881.IsQAffineOn`: affine, affine with respect to $q$, and $q$-affine
  self-mappings on a subset $E$.
- `Papers.arxiv_2507_02881.dilatedMap`, `Papers.arxiv_2507_02881.cqSet`,
  `Papers.arxiv_2507_02881.IsCqCommutingOn`: radial dilations $T_k(x) = k T x + (1 - k) q$ and
  Al-Thagafi–Shahzad $C_q$-commutativity.
- `Papers.arxiv_2507_02881.IsDemiclosedAtOn`,
  `Papers.arxiv_2507_02881.IsSeqWeaklyContinuousOn`,
  `Papers.arxiv_2507_02881.IsWeaklyContinuousOn`: demiclosedness at a point and weak continuity.
- `Papers.arxiv_2507_02881.bestApproximants`: set of best approximants $P_E(u)$.
- `Papers.arxiv_2507_02881.SatisfiesGregusQuadIneq`: generalized Gregús-type quadratic
  inequality.

## Source correspondence

- `Common_Fixed_Points_of_Cq-Commuting_Maps.tex`
  (`arXiv:2507.02881v1`), Section 1 (Definitions 1.2(2), 1.6, 1.7, 1.10, 1.11, 1.12, 1.13;
  Remark 1.8) and Section 2 (Equation `(2.1.1)`).

## Formalization Notes

- In Definition 1.10, the paper writes $C_q(A, T) = \bigcup_{k \in [0,1]} C(A, T_k)$ with
  $T_k x = k T x + (1 - k) q$, while Theorem 2.1 requires $A_n x = S x$ (i.e., $S x = k_n A x +
  (1 - k_n) q$, membership in $C_q(S, A)$) to deduce weak compatibility of $(A_n, S)$.
- In Definition 1.11, demiclosedness is stated for $y \in E$, whereas Theorems 2.3 and 3.3 apply
  demiclosedness of $S - A : E \to X$ at $0 \in X$, which need not belong to $E$.
-/

@[expose] public section

namespace Papers.arxiv_2507_02881

open Filter Set Topology

section ReciprocalContinuity

variable {X : Type*} [TopologicalSpace X]

/-- Two self-mappings $A, T : E \to E$ on a subset $E$ of a topological space are *reciprocally
continuous* (Pant, 1998) if $\lim_{n \to \infty} A(T(x_n)) = A(t)$ and
$\lim_{n \to \infty} T(A(x_n)) = T(t)$ whenever $(x_n)$ is a sequence in $E$ with
$\lim_{n \to \infty} A(x_n) = \lim_{n \to \infty} T(x_n) = t \in E$. -/
def ReciprocallyContinuousOn (E : Set X) (A T : E → E) : Prop :=
  ∀ (x : ℕ → E) (t : E),
    Tendsto (fun n ↦ A (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ A (T (x n))) atTop (𝓝 (A t)) ∧
      Tendsto (fun n ↦ T (A (x n))) atTop (𝓝 (T t))

/-- Unfolding identity for `ReciprocallyContinuousOn`. -/
lemma reciprocallyContinuousOn_def (E : Set X) (A T : E → E) :
    ReciprocallyContinuousOn E A T = ∀ (x : ℕ → E) (t : E),
      Tendsto (fun n ↦ A (x n)) atTop (𝓝 t) →
      Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
      Tendsto (fun n ↦ A (T (x n))) atTop (𝓝 (A t)) ∧
        Tendsto (fun n ↦ T (A (x n))) atTop (𝓝 (T t)) :=
  rfl

/-- Unfolding characterization of `ReciprocallyContinuousOn`. -/
@[simp, grind =]
lemma reciprocallyContinuousOn_iff {E : Set X} {A T : E → E} :
    ReciprocallyContinuousOn E A T ↔ ∀ (x : ℕ → E) (t : E),
      Tendsto (fun n ↦ A (x n)) atTop (𝓝 t) →
      Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
      Tendsto (fun n ↦ A (T (x n))) atTop (𝓝 (A t)) ∧
        Tendsto (fun n ↦ T (A (x n))) atTop (𝓝 (T t)) :=
  Iff.rfl

/-- Reciprocal continuity is symmetric in the two self-mappings. -/
lemma ReciprocallyContinuousOn.symm {E : Set X} {A T : E → E}
    (h : ReciprocallyContinuousOn E A T) : ReciprocallyContinuousOn E T A := by
  intro x t hTx hAx
  exact ⟨(h x t hAx hTx).2, (h x t hAx hTx).1⟩

/-- Symmetry equivalence for `ReciprocallyContinuousOn`. -/
theorem reciprocallyContinuousOn_comm {E : Set X} {A T : E → E} :
    ReciprocallyContinuousOn E A T ↔ ReciprocallyContinuousOn E T A :=
  ⟨ReciprocallyContinuousOn.symm, ReciprocallyContinuousOn.symm⟩

/-- Any two continuous self-mappings on $E$ are reciprocally continuous. -/
theorem Continuous.reciprocallyContinuousOn {E : Set X} {A T : E → E}
    (hA : Continuous A) (hT : Continuous T) : ReciprocallyContinuousOn E A T := by
  intro x t hAx hTx
  exact ⟨(hA.tendsto t).comp hTx, (hT.tendsto t).comp hAx⟩

end ReciprocalContinuity

section AffineMaps

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A self-mapping $T : E \to E$ is *affine* on $E$ if
$T(\lambda x + (1 - \lambda) y) = \lambda T(x) + (1 - \lambda) T(y)$ whenever $x, y \in E$,
$\lambda \in (0, 1)$, and $\lambda x + (1 - \lambda) y \in E$. -/
def IsAffineOn (E : Set X) (T : E → E) : Prop :=
  ∀ (x y : E) (l : ℝ), 0 < l → l < 1 → ∀ (hxy : l • x.1 + (1 - l) • y.1 ∈ E),
    (T ⟨l • x.1 + (1 - l) • y.1, hxy⟩ : X) = l • (T x).1 + (1 - l) • (T y).1

/-- Unfolding identity for `IsAffineOn`. -/
lemma isAffineOn_def (E : Set X) (T : E → E) :
    IsAffineOn E T = ∀ (x y : E) (l : ℝ), 0 < l → l < 1 →
      ∀ (hxy : l • x.1 + (1 - l) • y.1 ∈ E),
        (T ⟨l • x.1 + (1 - l) • y.1, hxy⟩ : X) = l • (T x).1 + (1 - l) • (T y).1 :=
  rfl

/-- A self-mapping $T : E \to E$ is *affine with respect to $q \in E$* if
$T(\lambda x + (1 - \lambda) q) = \lambda T(x) + (1 - \lambda) T(q)$ whenever $x \in E$,
$\lambda \in (0, 1)$, and $\lambda x + (1 - \lambda) q \in E$. -/
def IsAffineAtOn (E : Set X) (q : E) (T : E → E) : Prop :=
  ∀ (x : E) (l : ℝ), 0 < l → l < 1 → ∀ (hxq : l • x.1 + (1 - l) • q.1 ∈ E),
    (T ⟨l • x.1 + (1 - l) • q.1, hxq⟩ : X) = l • (T x).1 + (1 - l) • (T q).1

/-- Unfolding identity for `IsAffineAtOn`. -/
lemma isAffineAtOn_def (E : Set X) (q : E) (T : E → E) :
    IsAffineAtOn E q T = ∀ (x : E) (l : ℝ), 0 < l → l < 1 →
      ∀ (hxq : l • x.1 + (1 - l) • q.1 ∈ E),
        (T ⟨l • x.1 + (1 - l) • q.1, hxq⟩ : X) = l • (T x).1 + (1 - l) • (T q).1 :=
  rfl

/-- A self-mapping $T : E \to E$ on a $q$-starshaped subset $E$ is *$q$-affine* if $E$ is
star-convex at $q$ and $T(\lambda x + (1 - \lambda) q) = \lambda T(x) + (1 - \lambda) q$ for all
$x \in E$ and $\lambda \in (0, 1)$. -/
def IsQAffineOn (E : Set X) (q : E) (T : E → E) : Prop :=
  StarConvex ℝ q.1 E ∧ ∀ (x : E) (l : ℝ), 0 < l → l < 1 →
    ∀ (hxq : l • x.1 + (1 - l) • q.1 ∈ E),
      (T ⟨l • x.1 + (1 - l) • q.1, hxq⟩ : X) = l • (T x).1 + (1 - l) • q.1

/-- Unfolding identity for `IsQAffineOn`. -/
lemma isQAffineOn_def (E : Set X) (q : E) (T : E → E) :
    IsQAffineOn E q T = (StarConvex ℝ q.1 E ∧ ∀ (x : E) (l : ℝ), 0 < l → l < 1 →
      ∀ (hxq : l • x.1 + (1 - l) • q.1 ∈ E),
        (T ⟨l • x.1 + (1 - l) • q.1, hxq⟩ : X) = l • (T x).1 + (1 - l) • q.1) :=
  rfl

/-- A $q$-affine mapping is defined on a $q$-starshaped domain. -/
lemma IsQAffineOn.starConvex {E : Set X} {q : E} {T : E → E} (hT : IsQAffineOn E q T) :
    StarConvex ℝ q.1 E :=
  hT.1

/-- Every affine self-mapping on $E$ is affine with respect to any $q \in E$. -/
theorem IsAffineOn.isAffineAtOn {E : Set X} {T : E → E} (hT : IsAffineOn E T) (q : E) :
    IsAffineAtOn E q T :=
  fun x l hl0 hl1 hxq ↦ hT x q l hl0 hl1 hxq

/-- Every affine self-mapping fixing $q$ on a $q$-starshaped set $E$ is $q$-affine. -/
theorem IsAffineOn.isQAffineOn {E : Set X} {q : E} {T : E → E} (hT : IsAffineOn E T)
    (hq : StarConvex ℝ q.1 E) (hTq : T q = q) : IsQAffineOn E q T := by
  refine ⟨hq, fun x l hl0 hl1 hxq ↦ ?_⟩
  rw [hT x q l hl0 hl1 hxq, hTq]

/-- Every $q$-affine self-mapping fixes the star-center $q$. -/
theorem IsQAffineOn.apply_starCenter {E : Set X} {q : E} {T : E → E} (hT : IsQAffineOn E q T) :
    T q = q := by
  have hhalf : (1 / 2 : ℝ) • q.1 + (1 - (1 / 2 : ℝ)) • q.1 = q.1 := by
    rw [← add_smul]
    norm_num
  have hmem : (1 / 2 : ℝ) • q.1 + (1 - (1 / 2 : ℝ)) • q.1 ∈ E := by
    rw [hhalf]
    exact q.2
  have heq := hT.2 q (1 / 2) (by norm_num) (by norm_num) hmem
  have hsub : (⟨(1 / 2 : ℝ) • q.1 + (1 - (1 / 2 : ℝ)) • q.1, hmem⟩ : E) = q :=
    Subtype.ext hhalf
  rw [hsub] at heq
  apply Subtype.ext
  have hdiff : (1 / 2 : ℝ) • ((T q).1 - q.1) = 0 := by
    rw [smul_sub, sub_eq_zero]
    have h12 : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [h12] at heq
    have hsum : (1 / 2 : ℝ) • (T q).1 + (1 / 2 : ℝ) • (T q).1 =
        (1 / 2 : ℝ) • (T q).1 + (1 / 2 : ℝ) • q.1 := by
      rw [← add_smul]
      norm_num
      exact heq
    exact add_left_cancel hsum
  have hzero : (T q).1 - q.1 = 0 := (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
  exact sub_eq_zero.mp hzero

/-- Every $q$-affine self-mapping is affine with respect to $q$. -/
theorem IsQAffineOn.isAffineAtOn {E : Set X} {q : E} {T : E → E} (hT : IsQAffineOn E q T) :
    IsAffineAtOn E q T := by
  intro x l hl0 hl1 hxq
  rw [hT.2 x l hl0 hl1 hxq, hT.apply_starCenter]

/-- A $q$-affine mapping satisfies the affine-at-$q$ identity for all closed parameters
$k \in [0, 1]$, including the endpoints $k = 0$ and $k = 1$. -/
theorem IsQAffineOn.apply_comb {E : Set X} {q : E} {T : E → E} (hT : IsQAffineOn E q T)
    (x : E) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hxq : k • x.1 + (1 - k) • q.1 ∈ E) :
    (T ⟨k • x.1 + (1 - k) • q.1, hxq⟩ : X) = k • (T x).1 + (1 - k) • q.1 := by
  rcases eq_or_lt_of_le hk0 with rfl | hk0'
  · have hsub : (⟨(0 : ℝ) • x.1 + (1 - (0 : ℝ)) • q.1, hxq⟩ : E) = q := by
      apply Subtype.ext
      simp
    rw [hsub, hT.apply_starCenter]
    simp
  · rcases eq_or_lt_of_le hk1 with rfl | hk1'
    · have hsub : (⟨(1 : ℝ) • x.1 + (1 - (1 : ℝ)) • q.1, hxq⟩ : E) = x := by
        apply Subtype.ext
        simp
      rw [hsub]
      simp
    · exact hT.2 x k hk0' hk1' hxq

end AffineMaps

section CqCommuting

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Membership of $k T(x) + (1 - k) q$ in a $q$-starshaped subset $E$ for $k \in [0, 1]$. -/
lemma starConvex_comb_mem {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    (y : E) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    k • y.1 + (1 - k) • q.1 ∈ E := by
  have h := hq y.2 (sub_nonneg.mpr hk1) hk0 (sub_add_cancel 1 k)
  rwa [add_comm] at h

/-- The radial dilation $T_k(x) = k T(x) + (1 - k) q$ of a self-mapping $T : E \to E$ on a
$q$-starshaped subset $E$ for $k \in [0, 1]$. -/
def dilatedMap (E : Set X) (q : E) (hq : StarConvex ℝ q.1 E) (T : E → E)
    (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : E → E :=
  fun x ↦ ⟨k • (T x).1 + (1 - k) • q.1, starConvex_comb_mem hq (T x) hk0 hk1⟩

/-- Coercion of `dilatedMap` to the ambient vector space. -/
@[simp, grind =]
lemma coe_dilatedMap (E : Set X) (q : E) (hq : StarConvex ℝ q.1 E) (T : E → E)
    (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (x : E) :
    (dilatedMap E q hq T k hk0 hk1 x : X) = k • (T x).1 + (1 - k) • q.1 :=
  rfl

/-- Coincidence set $C(f, g) = \{x \mid f(x) = g(x)\}$ of two maps. -/
def coincidenceSet {α β : Type*} (f g : α → β) : Set α :=
  {x | f x = g x}

/-- Membership characterization for `coincidenceSet`. -/
@[simp, grind =]
lemma mem_coincidenceSet_iff {α β : Type*} {f g : α → β} {x : α} :
    x ∈ coincidenceSet f g ↔ f x = g x :=
  Iff.rfl

/-- The union $C_q(A, T) = \bigcup_{k \in [0, 1]} C(A, T_k)$ of coincidence sets of $A$ with the
radial dilations $T_k$ of $T$. -/
def cqSet (E : Set X) (q : E) (hq : StarConvex ℝ q.1 E) (A T : E → E) : Set E :=
  ⋃ (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1), coincidenceSet A (dilatedMap E q hq T k hk0 hk1)

/-- Membership characterization for `cqSet`. -/
@[simp, grind =]
lemma mem_cqSet_iff {E : Set X} {q : E} {hq : StarConvex ℝ q.1 E} {A T : E → E} {x : E} :
    x ∈ cqSet E q hq A T ↔
      ∃ (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1), A x = dilatedMap E q hq T k hk0 hk1 x := by
  simp [cqSet]

/-- A pair $(A, T)$ of self-mappings on a $q$-starshaped subset $E$ is *$C_q$-commuting*
(Al-Thagafi and Shahzad, 2006) if $A(T(x)) = T(A(x))$ for every $x \in C_q(A, T)$. -/
def IsCqCommutingOn (E : Set X) (q : E) (hq : StarConvex ℝ q.1 E) (A T : E → E) : Prop :=
  ∀ x ∈ cqSet E q hq A T, A (T x) = T (A x)

/-- Unfolding identity for `IsCqCommutingOn`. -/
lemma isCqCommutingOn_def (E : Set X) (q : E) (hq : StarConvex ℝ q.1 E) (A T : E → E) :
    IsCqCommutingOn E q hq A T = ∀ x ∈ cqSet E q hq A T, A (T x) = T (A x) :=
  rfl

/-- Unfolding characterization of `IsCqCommutingOn`. -/
@[simp, grind =]
lemma isCqCommutingOn_iff {E : Set X} {q : E} {hq : StarConvex ℝ q.1 E} {A T : E → E} :
    IsCqCommutingOn E q hq A T ↔ ∀ x ∈ cqSet E q hq A T, A (T x) = T (A x) :=
  Iff.rfl

/-- Every $C_q$-commuting pair is weakly compatible (taking $k = 1$). -/
theorem IsCqCommutingOn.weaklyCompatible {E : Set X} {q : E} {hq : StarConvex ℝ q.1 E}
    {A T : E → E} (h : IsCqCommutingOn E q hq A T) : Function.WeaklyCompatible A T := by
  intro x hx
  have h1 : dilatedMap E q hq T 1 zero_le_one le_rfl x = T x := by
    apply Subtype.ext
    simp
  have hmem : x ∈ cqSet E q hq A T :=
    mem_cqSet_iff.mpr ⟨1, zero_le_one, le_rfl, hx.trans h1.symm⟩
  exact h x hmem

/-- Any globally commuting pair of self-mappings on $E$ is $C_q$-commuting. -/
theorem Commute.isCqCommutingOn {E : Set X} {q : E} (hq : StarConvex ℝ q.1 E)
    {A T : E → E} (h : Function.Commute A T) : IsCqCommutingOn E q hq A T :=
  fun x _ ↦ h x

/-- If $(S, A)$ is $C_q$-commuting and $S$ is $q$-affine, then $(A_k, S)$ is weakly compatible for
every $k \in [0, 1]$. -/
theorem IsCqCommutingOn.weaklyCompatible_dilatedMap {E : Set X} {q : E}
    {hq : StarConvex ℝ q.1 E} {A S : E → E} (hcomm : IsCqCommutingOn E q hq S A)
    (hS : IsQAffineOn E q S) (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    Function.WeaklyCompatible (dilatedMap E q hq A k hk0 hk1) S := by
  intro x hx
  have hmem : x ∈ cqSet E q hq S A :=
    mem_cqSet_iff.mpr ⟨k, hk0, hk1, hx.symm⟩
  have hSA : S (A x) = A (S x) := hcomm x hmem
  apply Subtype.ext
  have hcomb := hS.apply_comb (A x) hk0 hk1 (starConvex_comb_mem hq (A x) hk0 hk1)
  calc (dilatedMap E q hq A k hk0 hk1 (S x) : X)
      = k • (A (S x)).1 + (1 - k) • q.1 := rfl
    _ = k • (S (A x)).1 + (1 - k) • q.1 := by rw [← hSA]
    _ = (S ⟨k • (A x).1 + (1 - k) • q.1, starConvex_comb_mem hq (A x) hk0 hk1⟩ : X) :=
        hcomb.symm
    _ = (S (dilatedMap E q hq A k hk0 hk1 x) : X) := rfl

end CqCommuting

section WeakAndDemiclosed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A mapping $f : E \to X$ is *demiclosed at $y \in X$* if $f(z) = y$ whenever $(x_n)$ is a
sequence in $E$ converging weakly to $z \in E$ such that $(f(x_n))$ converges strongly to $y$. -/
def IsDemiclosedAtOn (E : Set X) (f : E → X) (y : X) : Prop :=
  ∀ (x : ℕ → E) (z : E),
    Tendsto (fun n ↦ toWeakSpace ℝ X (x n).1) atTop (𝓝 (toWeakSpace ℝ X z.1)) →
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 y) →
    f z = y

/-- Unfolding identity for `IsDemiclosedAtOn`. -/
lemma isDemiclosedAtOn_def (E : Set X) (f : E → X) (y : X) :
    IsDemiclosedAtOn E f y = ∀ (x : ℕ → E) (z : E),
      Tendsto (fun n ↦ toWeakSpace ℝ X (x n).1) atTop (𝓝 (toWeakSpace ℝ X z.1)) →
      Tendsto (fun n ↦ f (x n)) atTop (𝓝 y) →
      f z = y :=
  rfl

/-- A self-mapping $T : E \to E$ is *sequentially weakly continuous* if $T(x_n) \to T(x)$ weakly
whenever $(x_n)$ is a sequence in $E$ converging weakly to $x \in E$. -/
def IsSeqWeaklyContinuousOn (E : Set X) (T : E → E) : Prop :=
  ∀ (x : ℕ → E) (z : E),
    Tendsto (fun n ↦ toWeakSpace ℝ X (x n).1) atTop (𝓝 (toWeakSpace ℝ X z.1)) →
    Tendsto (fun n ↦ toWeakSpace ℝ X (T (x n)).1) atTop (𝓝 (toWeakSpace ℝ X (T z).1))

/-- Unfolding identity for `IsSeqWeaklyContinuousOn`. -/
lemma isSeqWeaklyContinuousOn_def (E : Set X) (T : E → E) :
    IsSeqWeaklyContinuousOn E T = ∀ (x : ℕ → E) (z : E),
      Tendsto (fun n ↦ toWeakSpace ℝ X (x n).1) atTop (𝓝 (toWeakSpace ℝ X z.1)) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (T (x n)).1) atTop (𝓝 (toWeakSpace ℝ X (T z).1)) :=
  rfl

/-- A self-mapping $T : E \to E$ is *weakly continuous* if the induced map
$x \mapsto \mathrm{toWeakSpace}(T(x))$ is continuous for the subspace weak topology on $E$. -/
def IsWeaklyContinuousOn (E : Set X) (T : E → E) : Prop :=
  Continuous fun x : toWeakSpace ℝ X '' E ↦
    (⟨toWeakSpace ℝ X (T ⟨(toWeakSpace ℝ X).symm x.1, by
        rcases x.2 with ⟨y, hy, hyx⟩
        have hsy : (toWeakSpace ℝ X).symm x.1 = y :=
          (toWeakSpace ℝ X).injective (by simp [← hyx])
        rwa [hsy]⟩).1,
      ⟨(T _).1, (T _).2, rfl⟩⟩ : toWeakSpace ℝ X '' E)

/-- Topological weak continuity implies sequential weak continuity. -/
theorem IsWeaklyContinuousOn.isSeqWeaklyContinuousOn {E : Set X} {T : E → E}
    (hT : IsWeaklyContinuousOn E T) : IsSeqWeaklyContinuousOn E T := by
  intro x z hxz
  let u : ℕ → toWeakSpace ℝ X '' E := fun n ↦ ⟨toWeakSpace ℝ X (x n).1, ⟨(x n).1, (x n).2, rfl⟩⟩
  let w : toWeakSpace ℝ X '' E := ⟨toWeakSpace ℝ X z.1, ⟨z.1, z.2, rfl⟩⟩
  have huw : Tendsto u atTop (𝓝 w) := tendsto_subtype_rng.mpr hxz
  have hcomp := (hT.tendsto w).comp huw
  have hval := continuous_subtype_val.continuousAt.tendsto.comp hcomp
  refine hval.congr fun n ↦ ?_
  dsimp [u]
  congr 1

end WeakAndDemiclosed

section BestApproximationAndGregus

variable {X : Type*} [NormedAddCommGroup X]

/-- The set $P_E(u) = \{y \in E \mid \|u - y\| = \delta(u, E)\}$ of best approximants to $u \in X$
from $E \subseteq X$. -/
def bestApproximants (E : Set X) (u : X) : Set X :=
  {y ∈ E | ‖u - y‖ = Metric.infDist u E}

/-- Unfolding identity for `bestApproximants`. -/
lemma bestApproximants_def (E : Set X) (u : X) :
    bestApproximants E u = {y ∈ E | ‖u - y‖ = Metric.infDist u E} :=
  rfl

/-- Membership characterization for `bestApproximants`. -/
@[simp, grind =]
lemma mem_bestApproximants_iff {E : Set X} {u y : X} :
    y ∈ bestApproximants E u ↔ y ∈ E ∧ ‖u - y‖ = Metric.infDist u E :=
  Iff.rfl

/-- Every best approximant from $E$ lies in $E$. -/
lemma bestApproximants_subset (E : Set X) (u : X) : bestApproximants E u ⊆ E :=
  fun _ hy ↦ hy.1

variable [NormedSpace ℝ X]

/-- The generalized Gregús-type quadratic inequality `(2.1.1)` for self-mappings $A, B, S, T$ on a
$q$-starshaped subset $E$ with coefficients $c_1, c_2, c_3 \ge 0$, $c_1 + 2 c_2 = 1$, and
$c_1 + c_3 = 1$. -/
def SatisfiesGregusQuadIneq (E : Set X) (q : E) (A B S T : E → E) (c₁ c₂ c₃ : ℝ) : Prop :=
  0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + 2 * c₂ = 1 ∧ c₁ + c₃ = 1 ∧
    ∀ x y : E,
      ‖(A x).1 - (B y).1‖ ^ 2 ≤
        c₁ * max (max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) ^ 2)
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) ^ 2))
            (‖(S x).1 - (T y).1‖ ^ 2) +
          c₂ * max (Metric.infDist (S x).1 (segment ℝ q.1 (A x).1) *
                Metric.infDist (S x).1 (segment ℝ q.1 (B y).1))
              (Metric.infDist (T y).1 (segment ℝ q.1 (B y).1) *
                Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)) +
          c₃ * Metric.infDist (S x).1 (segment ℝ q.1 (B y).1) *
            Metric.infDist (T y).1 (segment ℝ q.1 (A x).1)

/-- The radial dilation $A_k(x) = k A(x) + (1 - k) q$ lies on the line segment $[q, A(x)]$. -/
lemma dilatedMap_mem_segment (E : Set X) (q : E) (hq : StarConvex ℝ q.1 E) (A : E → E)
    (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (x : E) :
    (dilatedMap E q hq A k hk0 hk1 x : X) ∈ segment ℝ q.1 (A x).1 := by
  refine ⟨1 - k, k, sub_nonneg.mpr hk1, hk0, sub_add_cancel 1 k, ?_⟩
  rw [coe_dilatedMap, add_comm]

/-- For every $k \in [0, 1]$, the infimum distance from $z$ to $[q, A(x)]$ is bounded above by
$\|z - A_k(x)\|$. -/
theorem infDist_segment_le_norm_sub_dilatedMap (E : Set X) (q : E) (hq : StarConvex ℝ q.1 E)
    (A : E → E) (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (z : X) (x : E) :
    Metric.infDist z (segment ℝ q.1 (A x).1) ≤ ‖z - (dilatedMap E q hq A k hk0 hk1 x : X)‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (dilatedMap_mem_segment E q hq A k hk0 hk1 x)

end BestApproximationAndGregus

end Papers.arxiv_2507_02881
