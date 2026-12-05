module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Johnston, "Totalities of Infinite
   Sets", arXiv:2512.09940 (v2), https://arxiv.org/abs/2512.09940. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.OuterMeasure.Defs
public import Mathlib.MeasureTheory.OuterMeasure.OfFunction
public import Mathlib.Order.Sum.Order
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Totalities of Infinite Sets

Shared types, orderings, totality predicates, and outer-measure totality constructions for
William Johnston, *Totalities of Infinite Sets* (`arXiv:2512.09940v2`).
-/

public section

namespace Papers.arxiv_2512_09940

open Set MeasureTheory Metric
open scoped ENNReal

/-- Complement-refined cardinality scale for subsets of `ℝ` (Definition 1). -/
inductive CompCard : Type
  | fin (n : ℕ)
  | aleph0
  | aleph1SubAleph1
  | aleph1SubAleph0
  | aleph1SubFin (n : ℕ)
  deriving DecidableEq, Repr

namespace CompCard

/-- Order-preserving embedding of `CompCard` into `ℤ ×ₗ ℤ`. -/
def toLex : CompCard → ℤ ×ₗ ℤ
  | .fin n => _root_.toLex (0, (n : ℤ))
  | .aleph0 => _root_.toLex (1, 0)
  | .aleph1SubAleph1 => _root_.toLex (2, 0)
  | .aleph1SubAleph0 => _root_.toLex (3, 0)
  | .aleph1SubFin n => _root_.toLex (4, -(n : ℤ))

theorem toLex_injective : Function.Injective toLex := by
  intro a b h
  cases a <;> cases b <;>
    simp only [toLex, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Int.natCast_inj, neg_inj,
      true_and] at h <;>
    first | rfl | (subst h; rfl) | (rcases h with ⟨h1, h2⟩; omega)

end CompCard

/-- Canonical coercion from `ℕ` to `CompCard` sending `n` to `CompCard.fin n`. -/
scoped instance instNatCastCompCard : NatCast CompCard where
  natCast n := .fin n

/-- Linear order on `CompCard` induced by `CompCard.toLex`. -/
scoped instance instLinearOrderCompCard : LinearOrder CompCard :=
  LinearOrder.lift' CompCard.toLex CompCard.toLex_injective

namespace CompCard

@[simp]
theorem natCast_eq_fin (n : ℕ) : (n : CompCard) = .fin n := rfl

@[simp]
theorem fin_lt_fin_iff {m n : ℕ} : CompCard.fin m < CompCard.fin n ↔ m < n := by
  change toLex (.fin m) < toLex (.fin n) ↔ m < n
  simp [toLex, Prod.Lex.lt_iff]

@[simp]
theorem fin_le_fin_iff {m n : ℕ} : CompCard.fin m ≤ CompCard.fin n ↔ m ≤ n := by
  change toLex (.fin m) ≤ toLex (.fin n) ↔ m ≤ n
  simp [toLex, Prod.Lex.le_iff]

@[simp]
theorem fin_lt_aleph0 (n : ℕ) : CompCard.fin n < CompCard.aleph0 := by
  change toLex (.fin n) < toLex .aleph0
  simp [toLex, Prod.Lex.lt_iff]

@[simp]
theorem aleph0_lt_aleph1SubAleph1 : CompCard.aleph0 < CompCard.aleph1SubAleph1 := by
  change toLex .aleph0 < toLex .aleph1SubAleph1
  simp [toLex, Prod.Lex.lt_iff]

@[simp]
theorem aleph1SubAleph1_lt_aleph1SubAleph0 :
    CompCard.aleph1SubAleph1 < CompCard.aleph1SubAleph0 := by
  change toLex .aleph1SubAleph1 < toLex .aleph1SubAleph0
  simp [toLex, Prod.Lex.lt_iff]

@[simp]
theorem aleph1SubAleph0_lt_aleph1SubFin (n : ℕ) :
    CompCard.aleph1SubAleph0 < CompCard.aleph1SubFin n := by
  change toLex .aleph1SubAleph0 < toLex (.aleph1SubFin n)
  simp [toLex, Prod.Lex.lt_iff]

@[simp]
theorem aleph1SubFin_lt_aleph1SubFin_iff {m n : ℕ} :
    CompCard.aleph1SubFin m < CompCard.aleph1SubFin n ↔ n < m := by
  change toLex (.aleph1SubFin m) < toLex (.aleph1SubFin n) ↔ n < m
  simp [toLex, Prod.Lex.lt_iff]

@[simp]
theorem aleph1SubFin_le_aleph1SubFin_iff {m n : ℕ} :
    CompCard.aleph1SubFin m ≤ CompCard.aleph1SubFin n ↔ n ≤ m := by
  change toLex (.aleph1SubFin m) ≤ toLex (.aleph1SubFin n) ↔ n ≤ m
  simp [toLex, Prod.Lex.le_iff]

end CompCard

/-- Complement-refined cardinality of a subset `A : Set ℝ` (Definition 1). -/
noncomputable def realCompCard (A : Set ℝ) : CompCard := by
  classical
  exact if A.Finite then .fin A.ncard
    else if A.Countable then .aleph0
    else if Aᶜ.Finite then .aleph1SubFin Aᶜ.ncard
    else if Aᶜ.Countable then .aleph1SubAleph0
    else .aleph1SubAleph1

@[simp]
theorem realCompCard_of_finite {A : Set ℝ} (hA : A.Finite) :
    realCompCard A = .fin A.ncard := by
  classical
  simp only [realCompCard, hA, ↓reduceIte]

@[simp]
theorem realCompCard_of_countable_infinite {A : Set ℝ} (hinf : A.Infinite) (hc : A.Countable) :
    realCompCard A = .aleph0 := by
  classical
  have hnf : ¬ A.Finite := hinf
  simp only [realCompCard, hnf, hc, ↓reduceIte]

@[simp]
theorem realCompCard_of_uncountable_compl_finite {A : Set ℝ} (hu : ¬ A.Countable)
    (hAc : Aᶜ.Finite) : realCompCard A = .aleph1SubFin Aᶜ.ncard := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [realCompCard, hinf, hu, hAc, ↓reduceIte]

@[simp]
theorem realCompCard_of_uncountable_compl_countable_infinite {A : Set ℝ} (hu : ¬ A.Countable)
    (hcinf : Aᶜ.Infinite) (hcc : Aᶜ.Countable) : realCompCard A = .aleph1SubAleph0 := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  have hcnf : ¬ Aᶜ.Finite := hcinf
  simp only [realCompCard, hinf, hu, hcnf, hcc, ↓reduceIte]

@[simp]
theorem realCompCard_of_uncountable_compl_uncountable {A : Set ℝ} (hu : ¬ A.Countable)
    (hcu : ¬ Aᶜ.Countable) : realCompCard A = .aleph1SubAleph1 := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  have hcinf : ¬ Aᶜ.Finite := fun hf ↦ hcu hf.countable
  simp only [realCompCard, hinf, hu, hcinf, hcu, ↓reduceIte]

/-- Universe-polymorphic totality value scale `ℕ ⊕ₗ S` combining finite cardinalities `.fin n`
with infinite totality labels `.omega s` (`Ω_s`). -/
inductive TotalityVal (S : Type*) : Type _
  | fin (n : ℕ)
  | omega (s : S)
  deriving DecidableEq, Repr

namespace TotalityVal

/-- Order-preserving embedding of `TotalityVal S` into `ℕ ⊕ₗ S`. -/
def toSumLex {S : Type*} : TotalityVal S → ℕ ⊕ₗ S
  | .fin n => _root_.toLex (Sum.inl n)
  | .omega s => _root_.toLex (Sum.inr s)

theorem toSumLex_injective {S : Type*} : Function.Injective (toSumLex (S := S)) := by
  intro a b h
  cases a <;> cases b <;> simp only [toSumLex, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h <;> subst h <;> rfl

end TotalityVal

/-- Canonical coercion from `ℕ` to `TotalityVal S` sending `n` to `TotalityVal.fin n`. -/
scoped instance instNatCastTotalityVal {S : Type*} : NatCast (TotalityVal S) where
  natCast n := .fin n

/-- Linear order on `TotalityVal S` induced by `TotalityVal.toSumLex`. -/
scoped instance instLinearOrderTotalityVal {S : Type*} [LinearOrder S] :
    LinearOrder (TotalityVal S) :=
  LinearOrder.lift' TotalityVal.toSumLex TotalityVal.toSumLex_injective

namespace TotalityVal

@[simp]
theorem natCast_eq_fin {S : Type*} (n : ℕ) : (n : TotalityVal S) = .fin n := rfl

@[simp]
theorem fin_lt_fin_iff {S : Type*} [LinearOrder S] {m n : ℕ} :
    (TotalityVal.fin m : TotalityVal S) < .fin n ↔ m < n := by
  change toSumLex (S := S) (.fin m) < toSumLex (S := S) (.fin n) ↔ m < n
  simp [toSumLex]

@[simp]
theorem fin_le_fin_iff {S : Type*} [LinearOrder S] {m n : ℕ} :
    (TotalityVal.fin m : TotalityVal S) ≤ .fin n ↔ m ≤ n := by
  change toSumLex (S := S) (.fin m) ≤ toSumLex (S := S) (.fin n) ↔ m ≤ n
  simp [toSumLex]

@[simp]
theorem fin_lt_omega {S : Type*} [LinearOrder S] (n : ℕ) (s : S) :
    TotalityVal.fin n < TotalityVal.omega s := by
  change toSumLex (.fin n) < toSumLex (.omega s)
  simp [toSumLex]

@[simp]
theorem omega_lt_omega_iff {S : Type*} [LinearOrder S] {s t : S} :
    TotalityVal.omega s < TotalityVal.omega t ↔ s < t := by
  change toSumLex (.omega s) < toSumLex (.omega t) ↔ s < t
  simp [toSumLex]

@[simp]
theorem omega_le_omega_iff {S : Type*} [LinearOrder S] {s t : S} :
    TotalityVal.omega s ≤ TotalityVal.omega t ↔ s ≤ t := by
  change toSumLex (.omega s) ≤ toSumLex (.omega t) ↔ s ≤ t
  simp [toSumLex]

end TotalityVal

/-- Well-defined monotonic totality on subsets of `X` (Section 2, lines 181–186). -/
structure IsTotality {X : Type*} {T : Type*} [Preorder T] [NatCast T] (τ : Set X → T) : Prop where
  /-- Agreement with cardinality on every finite subset. -/
  finite_eq : ∀ A : Set X, A.Finite → τ A = (A.ncard : T)
  /-- Monotonicity with respect to set inclusion. -/
  monotone : Monotone τ

/-- Strategic totality pair on `(Set X, Set (Set X))` (Section 3, lines 204–211). -/
structure IsStrategicTotalityPair {X : Type*} {T : Type*} [LinearOrder T] [NatCast T]
    (τX : Set X → T) (τP : Set (Set X) → T) : Prop where
  /-- `τX` is a well-defined monotonic totality on `Set X`. -/
  totality_base : IsTotality τX
  /-- `τP` is a well-defined monotonic totality on `Set (Set X)`. -/
  totality_power : IsTotality τP
  /-- Infinite subsets of `X` and `ℙ(X)` attain the same totality values. -/
  range_infinite_eq : ∀ t : T,
    (∃ P : Set (Set X), P.Infinite ∧ τP P = t) ↔ (∃ A : Set X, A.Infinite ∧ τX A = t)
  /-- Full spaces `X` and `ℙ(X)` have equal totality. -/
  univ_eq : τX Set.univ = τP Set.univ

/-- Diameter-gauge premeasure on open balls of a pseudo-emetric space `(X, edist)`. -/
noncomputable def ballDiameterPremeasure (X : Type*) [PseudoEMetricSpace X]
    (U : Set X) : ℝ≥0∞ := by
  classical
  exact if U = ∅ then 0 else
    ⨅ (x : X) (r : ℝ) (_ : 0 < r) (_ : U = Metric.eball x (ENNReal.ofReal r)),
      ENNReal.ofReal (2 * r)

theorem ballDiameterPremeasure_eq_of_nonempty (X : Type*) [PseudoEMetricSpace X] {U : Set X}
    (hne : U ≠ ∅) :
    ballDiameterPremeasure X U =
      ⨅ (x : X) (r : ℝ) (_ : 0 < r) (_ : U = Metric.eball x (ENNReal.ofReal r)),
        ENNReal.ofReal (2 * r) := by
  classical
  simp only [ballDiameterPremeasure, hne, ↓reduceIte]

@[simp]
theorem ballDiameterPremeasure_empty (X : Type*) [PseudoEMetricSpace X] :
    ballDiameterPremeasure X ∅ = 0 := by
  classical
  simp [ballDiameterPremeasure]

theorem ballDiameterPremeasure_eball_le (X : Type*) [PseudoEMetricSpace X] (x : X)
    {r : ℝ} (hr : 0 < r) :
    ballDiameterPremeasure X (Metric.eball x (ENNReal.ofReal r)) ≤ ENNReal.ofReal (2 * r) := by
  have hne : Metric.eball x (ENNReal.ofReal r) ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨x, Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hr)⟩
  rw [ballDiameterPremeasure_eq_of_nonempty X hne]
  exact iInf_le_of_le x (iInf_le_of_le r (iInf_le_of_le hr (iInf_le _ rfl)))

theorem le_ballDiameterPremeasure_of_nonempty_of_eball_imp (X : Type*) [PseudoEMetricSpace X]
    {U : Set X} (hne : U ≠ ∅) {c : ℝ≥0∞}
    (h : ∀ (x : X) (r : ℝ), 0 < r → U = Metric.eball x (ENNReal.ofReal r) →
      c ≤ ENNReal.ofReal (2 * r)) :
    c ≤ ballDiameterPremeasure X U := by
  rw [ballDiameterPremeasure_eq_of_nonempty X hne]
  exact le_iInf fun x ↦ le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hball ↦ h x r hr hball

/-- Method-I metric outer measure generated by open balls with diameter gauge `2r`. -/
@[expose]
noncomputable def metricOuterMeasure (X : Type*) [PseudoEMetricSpace X] :
    MeasureTheory.OuterMeasure X :=
  MeasureTheory.OuterMeasure.ofFunction (ballDiameterPremeasure X)
    (ballDiameterPremeasure_empty X)

theorem metricOuterMeasure_def (X : Type*) [PseudoEMetricSpace X] :
    metricOuterMeasure X = MeasureTheory.OuterMeasure.ofFunction (ballDiameterPremeasure X)
      (ballDiameterPremeasure_empty X) := rfl

theorem metricOuterMeasure_apply (X : Type*) [PseudoEMetricSpace X] (A : Set X) :
    metricOuterMeasure X A =
      ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n), ∑' n, ballDiameterPremeasure X (t n) := by
  rw [metricOuterMeasure_def, MeasureTheory.OuterMeasure.ofFunction_apply]

/-- Totality on `Set X` induced by `metricOuterMeasure X` (Section 3, line 227): finite sets map
to `.fin A.ncard`, countably infinite sets map to `Ω_{-1}` (`.omega (-1)`), and uncountable sets
map to `Ω_{m(A)}` (`.omega (m(A) : EReal)`). -/
noncomputable def metricTotality {X : Type*} [PseudoEMetricSpace X] (A : Set X) :
    TotalityVal EReal := by
  classical
  exact if A.Finite then .fin A.ncard
    else if A.Countable then .omega (-1)
    else .omega (metricOuterMeasure X A : EReal)

@[simp]
theorem metricTotality_of_finite {X : Type*} [PseudoEMetricSpace X] {A : Set X} (hA : A.Finite) :
    metricTotality A = .fin A.ncard := by
  classical
  simp only [metricTotality, hA, ↓reduceIte]

@[simp]
theorem metricTotality_of_countable_infinite {X : Type*} [PseudoEMetricSpace X] {A : Set X}
    (hinf : A.Infinite) (hc : A.Countable) : metricTotality A = .omega (-1) := by
  classical
  have hnf : ¬ A.Finite := hinf
  simp only [metricTotality, hnf, hc, ↓reduceIte]

@[simp]
theorem metricTotality_of_uncountable {X : Type*} [PseudoEMetricSpace X] {A : Set X}
    (hu : ¬ A.Countable) :
    metricTotality A = .omega (metricOuterMeasure X A : EReal) := by
  classical
  have hnf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [metricTotality, hnf, hu, ↓reduceIte]

theorem neg_one_lt_coe_ennreal (s : ℝ≥0∞) : (-1 : EReal) < (s : EReal) :=
  lt_of_lt_of_le (by norm_num : (-1 : EReal) < 0) (EReal.coe_ennreal_nonneg s)

/-- Open Hausdorff ball `B_r(S)` on `Set X` (Section 3, line 239). -/
@[expose]
def hausdorffBall {X : Type*} [PseudoEMetricSpace X] (S : Set X) (r : ℝ) : Set (Set X) :=
  {T : Set X | Metric.hausdorffEDist S T < ENNReal.ofReal r}

@[simp]
theorem mem_hausdorffBall_iff {X : Type*} [PseudoEMetricSpace X] {S T : Set X} {r : ℝ} :
    T ∈ hausdorffBall S r ↔ Metric.hausdorffEDist S T < ENNReal.ofReal r :=
  Iff.rfl

theorem hausdorff_eball_eq_hausdorffBall {X : Type*} [PseudoEMetricSpace X]
    (S : Set X) (r : ℝ) :
    @Metric.eball (Set X) PseudoEMetricSpace.hausdorff.toEDist S (ENNReal.ofReal r) =
      hausdorffBall S r := by
  ext T
  change Metric.hausdorffEDist T S < ENNReal.ofReal r ↔
    Metric.hausdorffEDist S T < ENNReal.ofReal r
  rw [Metric.hausdorffEDist_comm]

/-- Diameter-gauge premeasure on `Set (Set X)` via `PseudoEMetricSpace.hausdorff`. -/
@[expose]
noncomputable def hausdorffBallPremeasure (X : Type*) [PseudoEMetricSpace X]
    (P : Set (Set X)) : ℝ≥0∞ :=
  @ballDiameterPremeasure (Set X) PseudoEMetricSpace.hausdorff P

theorem hausdorffBallPremeasure_def (X : Type*) [PseudoEMetricSpace X] (P : Set (Set X)) :
    hausdorffBallPremeasure X P = @ballDiameterPremeasure (Set X) PseudoEMetricSpace.hausdorff P :=
  rfl

@[simp]
theorem hausdorffBallPremeasure_empty (X : Type*) [PseudoEMetricSpace X] :
    hausdorffBallPremeasure X ∅ = 0 :=
  @ballDiameterPremeasure_empty (Set X) PseudoEMetricSpace.hausdorff

theorem le_hausdorffBallPremeasure_of_nonempty_of_ball_imp (X : Type*) [PseudoEMetricSpace X]
    {P : Set (Set X)} (hne : P ≠ ∅) {c : ℝ≥0∞}
    (h : ∀ (S : Set X) (r : ℝ), 0 < r → P = hausdorffBall S r →
      c ≤ ENNReal.ofReal (2 * r)) :
    c ≤ hausdorffBallPremeasure X P := by
  rw [hausdorffBallPremeasure_def]
  refine @le_ballDiameterPremeasure_of_nonempty_of_eball_imp (Set X)
    PseudoEMetricSpace.hausdorff P hne c fun S r hr hball ↦ ?_
  rw [hausdorff_eball_eq_hausdorffBall] at hball
  exact h S r hr hball

/-- Hausdorff metric outer measure `μ` on `Set X` (Section 3, line 241). -/
@[expose]
noncomputable def hausdorffOuterMeasure (X : Type*) [PseudoEMetricSpace X] :
    MeasureTheory.OuterMeasure (Set X) :=
  @metricOuterMeasure (Set X) PseudoEMetricSpace.hausdorff

theorem hausdorffOuterMeasure_def (X : Type*) [PseudoEMetricSpace X] :
    hausdorffOuterMeasure X = @metricOuterMeasure (Set X) PseudoEMetricSpace.hausdorff := rfl

theorem hausdorffOuterMeasure_apply (X : Type*) [PseudoEMetricSpace X] (P : Set (Set X)) :
    hausdorffOuterMeasure X P =
      ⨅ (t : ℕ → Set (Set X)) (_ : P ⊆ ⋃ n, t n), ∑' n, hausdorffBallPremeasure X (t n) := by
  rw [hausdorffOuterMeasure_def, metricOuterMeasure_apply]
  rfl

/-- Totality on `Set (Set X)` induced by `hausdorffOuterMeasure X` (Section 3, line 243). -/
@[expose]
noncomputable def hausdorffTotality {X : Type*} [PseudoEMetricSpace X] (P : Set (Set X)) :
    TotalityVal EReal :=
  @metricTotality (Set X) PseudoEMetricSpace.hausdorff P

theorem hausdorffTotality_def {X : Type*} [PseudoEMetricSpace X] (P : Set (Set X)) :
    hausdorffTotality P = @metricTotality (Set X) PseudoEMetricSpace.hausdorff P := rfl

@[simp]
theorem hausdorffTotality_of_finite {X : Type*} [PseudoEMetricSpace X] {P : Set (Set X)}
    (hP : P.Finite) : hausdorffTotality P = .fin P.ncard :=
  @metricTotality_of_finite (Set X) PseudoEMetricSpace.hausdorff P hP

@[simp]
theorem hausdorffTotality_of_countable_infinite {X : Type*} [PseudoEMetricSpace X]
    {P : Set (Set X)} (hinf : P.Infinite) (hc : P.Countable) :
    hausdorffTotality P = .omega (-1) :=
  @metricTotality_of_countable_infinite (Set X) PseudoEMetricSpace.hausdorff P hinf hc

@[simp]
theorem hausdorffTotality_of_uncountable {X : Type*} [PseudoEMetricSpace X] {P : Set (Set X)}
    (hu : ¬ P.Countable) :
    hausdorffTotality P = .omega (hausdorffOuterMeasure X P : EReal) :=
  @metricTotality_of_uncountable (Set X) PseudoEMetricSpace.hausdorff P hu

/-- `n`-fold iterated power space `ℙⁿ(X)` carrying the iterated Hausdorff extended pseudometric
from `PseudoEMetricSpace.hausdorff` (Section 3, line 253). -/
@[expose]
def IterPower.{u} : ℕ → Type u → Type u
  | 0, X => X
  | n + 1, X => Set (IterPower n X)

/-- Iterated Hausdorff `PseudoEMetricSpace` structure on `IterPower n X`. -/
noncomputable scoped instance instPseudoEMetricSpaceIterPower {X : Type*}
    [instX : PseudoEMetricSpace X] : ∀ n : ℕ, PseudoEMetricSpace (IterPower n X)
  | 0 => instX
  | n + 1 =>
    @PseudoEMetricSpace.hausdorff (IterPower n X) (instPseudoEMetricSpaceIterPower n)

end Papers.arxiv_2512_09940
