module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Diffeology.Basic
public import Papers.arxiv_2503_09209.LoopBlowUp
public import Papers.arxiv_2503_09209.ParametricReparam
public import TauCeti.Geometry.Diffeology.Quotient

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Winding-Number Sectors, Loop-Space Diffeologies, and Blow-Up Diffeomorphisms

This module formalizes the winding-number sector decompositions of the untwisted and twisted loop
spaces, the doubling map $\Delta : \mathfrak{L}_-\mathfrak{Z} \to \mathfrak{LZ}$, the covering
involution quotient $z \sim -z$, the infinite-dimensional smooth diffeological structures on loop
spaces and their sectors, and the induced diffeomorphisms
$\Sigma_n : \mathfrak{L}_n\mathfrak{Z}/I \simeq_{C^\infty} \mathfrak{L}_{2n}\mathfrak{Q}$ for both
integer and half-integer winding numbers from Urs Frauenfelder, *Periodic orbits in time-dependent
planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09209.loopWindingNumber`, `Papers.arxiv_2503_09209.FreeLoopSectorSet`,
  `Papers.arxiv_2503_09209.FreeLoopSector`: integer winding-number functional and sector
  decomposition $\mathfrak{LQ} = \bigcup_{n \in \mathbb{Z}} \mathfrak{L}_n\mathfrak{Q}$.
* `Papers.arxiv_2503_09209.twistedDoubling`,
  `Papers.arxiv_2503_09209.TwistedLoopOddSectorSet`,
  `Papers.arxiv_2503_09209.TwistedLoopHalfIntSector`: the doubling map $\Delta(z)(t) = z(2t)$
  and half-integer winding-number sectors
  $\mathfrak{L}_-\mathfrak{Z} = \bigcup_{n \in \mathbb{Z}} \mathfrak{L}_{n + 1/2}\mathfrak{Z}$.
* `Papers.arxiv_2503_09209.involutionSetoid`, `Papers.arxiv_2503_09209.InvolutionQuotient`:
  quotient by the covering involution $I(z) = -z$.
* `Papers.arxiv_2503_09209.instDiffeologicalSpaceFreeLoop`,
  `Papers.arxiv_2503_09209.instDiffeologicalSpaceTwistedLoop`: infinite-dimensional functional
  diffeologies on smooth untwisted and twisted loop spaces.
* `Papers.arxiv_2503_09209.loopBlowUpSectorDiffeomorph`,
  `Papers.arxiv_2503_09209.twistedLoopBlowUpSectorDiffeomorph`,
  `Papers.arxiv_2503_09209.combinedRegularBlowUpEquiv`: the sector diffeomorphisms $\Sigma_n$
  (`Diffeology.DDiffeomorph`, `≃ᵈ`) for integer and half-integer winding numbers and the global
  regular blow-up bijection.

## Source correspondence

* Section 7 (`\label{correspondence}`, lines 532–556): `loopWindingNumber`, `FreeLoopSectorSet`,
  `FreeLoopSector`, `twistedDoubling`, `TwistedLoopOddSectorSet`, `TwistedLoopHalfIntSector`,
  `involutionSetoid`, `InvolutionQuotient`, `loopBlowUpSectorDiffeomorph`,
  `twistedLoopBlowUpSectorDiffeomorph`, and `combinedRegularBlowUpEquiv`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Diffeology Interval Topology

namespace Papers.arxiv_2503_09209

/-! ### 1. Winding-Number Sectors and the Twisted Doubling Map $\Delta$ -/

/-- The integer winding number around the origin of a smooth free loop $q \in \mathfrak{L}U$. -/
noncomputable def loopWindingNumber {U : Set ℂ} (q : FreeLoop U) : ℤ :=
  curveWindingInt q.periodicLift

/-- Defining formula for `loopWindingNumber`. -/
theorem loopWindingNumber_def {U : Set ℂ} (q : FreeLoop U) :
    loopWindingNumber q = curveWindingInt q.periodicLift := by rfl

/-- Negation preserves the winding number on $\mathfrak{LZ}$. -/
@[simp]
theorem loopWindingNumber_neg {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    loopWindingNumber (-z) = loopWindingNumber z := by
  rw [loopWindingNumber_def, loopWindingNumber_def, FreeLoop.periodicLift_neg_squaringDomain]
  exact curveWindingInt_neg z.contDiff_periodicLift z.periodic_periodicLift
    fun t ↦ (mem_squaringDomain_iff.mp (z.periodicLift_mem t)).2

/-- The Levi-Civita blow-up map $\Sigma$ doubles the winding number of an untwisted loop:
$\mathrm{wind}(\Sigma(z)) = 2\,\mathrm{wind}(z)$. -/
@[simp]
theorem loopWindingNumber_loopBlowUp {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    loopWindingNumber (loopBlowUp z) = 2 * loopWindingNumber z := by
  rw [loopWindingNumber_def, loopWindingNumber_def, periodicLift_loopBlowUp]
  exact curveWindingInt_blownUpCurve_of_periodic z.contDiff_periodicLift z.periodic_periodicLift
    fun τ ↦ (mem_squaringDomain_iff.mp (z.periodicLift_mem τ)).2

/-- The $n$-th winding-number sector $\mathfrak{L}_n U = \{q \in \mathfrak{L}U :
\mathrm{wind}(q) = n\}$ as a subset of `FreeLoop U`. -/
def FreeLoopSectorSet (U : Set ℂ) (n : ℤ) : Set (FreeLoop U) :=
  {q | loopWindingNumber q = n}

/-- Defining formula for `FreeLoopSectorSet`. -/
theorem freeLoopSectorSet_def (U : Set ℂ) (n : ℤ) :
    FreeLoopSectorSet U n = {q | loopWindingNumber q = n} := by rfl

@[simp, grind =]
theorem mem_freeLoopSectorSet_iff {U : Set ℂ} {n : ℤ} {q : FreeLoop U} :
    q ∈ FreeLoopSectorSet U n ↔ loopWindingNumber q = n := by rfl

/-- Decomposition of the free loop space into integer winding-number sectors:
$\mathfrak{L}U = \bigcup_{n \in \mathbb{Z}} \mathfrak{L}_n U$. -/
theorem iUnion_freeLoopSectorSet (U : Set ℂ) :
    (⋃ n : ℤ, FreeLoopSectorSet U n) = univ := by
  ext q; simp

/-- Distinct winding-number sectors of `FreeLoop U` are pairwise disjoint. -/
theorem pairwise_disjoint_freeLoopSectorSet (U : Set ℂ) :
    Pairwise (Disjoint on FreeLoopSectorSet U) := fun _ _ hmn ↦
  Set.disjoint_left.mpr fun _ hqm hqn ↦ hmn (hqm.symm.trans hqn)

/-- The subtype $\mathfrak{L}_n U$ of smooth free loops in $U$ with integer winding number $n$;
equipped with the subspace diffeology `TauCeti.Diffeology.inducedDiffeology Subtype.val`. -/
abbrev FreeLoopSector (U : Set ℂ) (n : ℤ) : Type :=
  {q : FreeLoop U // loopWindingNumber q = n}

namespace FreeLoopSector

/-- Covering involution $I(z) = -z$ restricted to the integer winding sector
$\mathfrak{L}_n\mathfrak{Z}$. -/
instance instNeg {Q₀ : Set ℂ} {n : ℤ} : Neg (FreeLoopSector (squaringDomain Q₀) n) where
  neg z := ⟨-z.1, by rw [loopWindingNumber_neg]; exact z.2⟩

instance instInvolutiveNeg {Q₀ : Set ℂ} {n : ℤ} :
    InvolutiveNeg (FreeLoopSector (squaringDomain Q₀) n) where
  neg_neg z := Subtype.ext (neg_neg z.1)

@[simp, grind =]
theorem val_neg {Q₀ : Set ℂ} {n : ℤ} (z : FreeLoopSector (squaringDomain Q₀) n) :
    ((-z : FreeLoopSector (squaringDomain Q₀) n) : FreeLoop (squaringDomain Q₀)) = -z.1 := by
  rfl

end FreeLoopSector

/-- The doubling map $\Delta : \mathfrak{L}_- U \to \mathfrak{L}U$ sending a $1$-antiperiodic
smooth loop $z$ to the $1$-periodic loop $t \mapsto z(2t)$. -/
noncomputable def twistedDoubling {U : Set ℂ} (z : TwistedLoop U) : FreeLoop U :=
  FreeLoop.ofPeriodic (fun t ↦ z (2 * t))
    (z.contDiff_toFun.comp (contDiff_const.mul contDiff_id))
    (fun t ↦ by
      change z (2 * (t + 1)) = z (2 * t)
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring,
        z.apply_add_one, z.apply_add_one, neg_neg])
    (fun t ↦ z.apply_mem (2 * t))

/-- Defining formula for `twistedDoubling`. -/
theorem twistedDoubling_def {U : Set ℂ} (z : TwistedLoop U) (t : ℝ) :
    twistedDoubling z (t : UnitAddCircle) = z (2 * t) := by rfl

@[simp, grind =]
theorem twistedDoubling_coe {U : Set ℂ} (z : TwistedLoop U) (t : ℝ) :
    twistedDoubling z (t : UnitAddCircle) = z (2 * t) := by rfl

@[simp, grind =]
theorem periodicLift_twistedDoubling {U : Set ℂ} (z : TwistedLoop U) :
    (twistedDoubling z).periodicLift = fun t ↦ z (2 * t) := by rfl

/-- Equivariance $\Delta(-z) = -\Delta(z)$ of the doubling map under negation on
$\mathfrak{L}_-\mathfrak{Z}$. -/
@[simp]
theorem twistedDoubling_neg {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) :
    twistedDoubling (-z) = -twistedDoubling z := by
  ext t
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp

/-- For any domain $U \subseteq \mathbb{C}$ avoiding the origin and any $z \in \mathfrak{L}_- U$,
the doubled loop $\Delta(z)$ has odd integer winding number. -/
theorem odd_loopWindingNumber_twistedDoubling {U : Set ℂ} (h0 : (0 : ℂ) ∉ U)
    (z : TwistedLoop U) :
    Odd (loopWindingNumber (twistedDoubling z)) := by
  have hne : ∀ t, z t ≠ 0 := fun t ht ↦ h0 (ht ▸ z.apply_mem t)
  obtain ⟨h1, h2⟩ := curveWindingInt_sq_of_antiperiodic z.contDiff_toFun z.antiperiodic hne
  rw [loopWindingNumber_def, periodicLift_twistedDoubling, ← h1]
  exact h2

/-- On $\mathfrak{L}_-\mathfrak{Z}$, the blow-up map $\Sigma$ produces a loop whose winding number
equals that of the doubled loop $\Delta(z)$. -/
@[simp]
theorem loopWindingNumber_twistedLoopBlowUp {Q₀ : Set ℂ}
    (z : TwistedLoop (squaringDomain Q₀)) :
    loopWindingNumber (twistedLoopBlowUp z) = loopWindingNumber (twistedDoubling z) := by
  rw [loopWindingNumber_def, loopWindingNumber_def, periodicLift_twistedLoopBlowUp,
    periodicLift_twistedDoubling]
  exact (curveWindingInt_blownUpCurve_of_antiperiodic z.contDiff_toFun z.antiperiodic
    fun τ ↦ (mem_squaringDomain_iff.mp (z.apply_mem τ)).2).1

/-- The winding sector $\mathfrak{L}_{m/2} U = \{z \in \mathfrak{L}_- U :
\mathrm{wind}(\Delta(z)) = m\}$ of twisted loops whose doubled loop has winding number $m$. -/
def TwistedLoopOddSectorSet (U : Set ℂ) (m : ℤ) : Set (TwistedLoop U) :=
  {z | loopWindingNumber (twistedDoubling z) = m}

/-- Defining formula for `TwistedLoopOddSectorSet`. -/
theorem twistedLoopOddSectorSet_def (U : Set ℂ) (m : ℤ) :
    TwistedLoopOddSectorSet U m = {z | loopWindingNumber (twistedDoubling z) = m} := by rfl

@[simp, grind =]
theorem mem_twistedLoopOddSectorSet_iff {U : Set ℂ} {m : ℤ} {z : TwistedLoop U} :
    z ∈ TwistedLoopOddSectorSet U m ↔ loopWindingNumber (twistedDoubling z) = m := by rfl

/-- When $0 \notin U$, every even sector `TwistedLoopOddSectorSet U (2 * n)` is empty because
$\mathrm{wind}(\Delta(z))$ is always odd. -/
theorem twistedLoopOddSectorSet_even_eq_empty {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) (n : ℤ) :
    TwistedLoopOddSectorSet U (2 * n) = ∅ := by
  ext z
  simp only [mem_twistedLoopOddSectorSet_iff, mem_empty_iff_false, iff_false]
  intro hz
  obtain ⟨k, hk⟩ := odd_loopWindingNumber_twistedDoubling h0 z
  omega

/-- Decomposition of the twisted loop space into half-integer winding sectors when $0 \notin U$:
$\mathfrak{L}_- U = \bigcup_{n \in \mathbb{Z}} \mathfrak{L}_{n + 1/2} U$. -/
theorem iUnion_twistedLoopHalfIntSectorSet {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) :
    (⋃ n : ℤ, TwistedLoopOddSectorSet U (2 * n + 1)) = univ := by
  ext z
  simp only [mem_iUnion, mem_twistedLoopOddSectorSet_iff, mem_univ, iff_true]
  exact odd_loopWindingNumber_twistedDoubling h0 z

/-- Distinct sectors `TwistedLoopOddSectorSet U m` are pairwise disjoint. -/
theorem pairwise_disjoint_twistedLoopOddSectorSet (U : Set ℂ) :
    Pairwise (Disjoint on TwistedLoopOddSectorSet U) := fun _ _ hmn ↦
  Set.disjoint_left.mpr fun _ hzm hzn ↦ hmn (hzm.symm.trans hzn)

/-- Distinct half-integer winding sectors `TwistedLoopOddSectorSet U (2 * n + 1)` are pairwise
disjoint. -/
theorem pairwise_disjoint_twistedLoopHalfIntSectorSet (U : Set ℂ) :
    Pairwise (Disjoint on fun n : ℤ ↦ TwistedLoopOddSectorSet U (2 * n + 1)) := fun _ _ hmn ↦
  Set.disjoint_left.mpr fun _ hzm hzn ↦ hmn (by
    rw [mem_twistedLoopOddSectorSet_iff] at hzm hzn; omega)

/-- The half-integer winding sector $\mathfrak{L}_{n + 1/2} U =
\{z \in \mathfrak{L}_- U : \mathrm{wind}(\Delta(z)) = 2n + 1\}$; equipped with the subspace
diffeology `TauCeti.Diffeology.inducedDiffeology Subtype.val`. -/
abbrev TwistedLoopHalfIntSector (U : Set ℂ) (n : ℤ) : Type :=
  {z : TwistedLoop U // loopWindingNumber (twistedDoubling z) = 2 * n + 1}

namespace TwistedLoopHalfIntSector

/-- Covering involution $I(z) = -z$ restricted to the half-integer winding sector
$\mathfrak{L}_{n + 1/2}\mathfrak{Z}$. -/
instance instNeg {Q₀ : Set ℂ} {n : ℤ} :
    Neg (TwistedLoopHalfIntSector (squaringDomain Q₀) n) where
  neg z := ⟨-z.1, by rw [twistedDoubling_neg, loopWindingNumber_neg]; exact z.2⟩

instance instInvolutiveNeg {Q₀ : Set ℂ} {n : ℤ} :
    InvolutiveNeg (TwistedLoopHalfIntSector (squaringDomain Q₀) n) where
  neg_neg z := Subtype.ext (neg_neg z.1)

@[simp, grind =]
theorem val_neg {Q₀ : Set ℂ} {n : ℤ}
    (z : TwistedLoopHalfIntSector (squaringDomain Q₀) n) :
    ((-z : TwistedLoopHalfIntSector (squaringDomain Q₀) n) : TwistedLoop (squaringDomain Q₀)) =
      -z.1 := by rfl

end TwistedLoopHalfIntSector

/-! ### 2. Involution Quotient and Loop-Space Diffeologies -/

/-- Setoid generated by an involutive negation $I : \alpha \to \alpha$, identifying $x$ with
$y$ iff $x = y$ or $x = -y$. -/
def involutionSetoid (α : Type*) [InvolutiveNeg α] : Setoid α where
  r x y := x = y ∨ x = -y
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (neg_neg y).symm
    · intro x y z hxy hyz
      rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg z)

/-- Defining equivalence relation for `involutionSetoid`. -/
theorem involutionSetoid_def (α : Type*) [InvolutiveNeg α] (x y : α) :
    (involutionSetoid α).r x y ↔ x = y ∨ x = -y := by rfl

@[simp, grind =]
theorem involutionSetoid_rel_iff {α : Type*} [InvolutiveNeg α] {x y : α} :
    (involutionSetoid α).r x y ↔ x = y ∨ x = -y := by rfl

/-- Quotient $X / I$ of a type with involutive negation by $x \sim -x$; inherits the quotient
diffeology `TauCeti.Diffeology.instDiffeologicalSpaceQuotient` whenever $X$ is a
`DiffeologicalSpace`. -/
abbrev InvolutionQuotient (α : Type*) [InvolutiveNeg α] : Type _ :=
  Quotient (involutionSetoid α)

@[simp]
theorem quotient_mk_involutionSetoid_eq_iff {α : Type*} [InvolutiveNeg α] {x y : α} :
    Quotient.mk (involutionSetoid α) x = Quotient.mk (involutionSetoid α) y ↔
      x = y ∨ x = -y :=
  Quotient.eq

@[simp]
theorem quotient_mk_involutionSetoid_neg {α : Type*} [InvolutiveNeg α] (x : α) :
    Quotient.mk (involutionSetoid α) (-x) = Quotient.mk (involutionSetoid α) x :=
  Quotient.sound (Or.inr rfl)

/-- Infinite-dimensional functional diffeology on the smooth free loop space $\mathfrak{L}U$:
a map $p : \mathbb{R}^k \to \mathfrak{L}U$ is a plot iff $(u, t) \mapsto p(u)(t)$ is jointly
$C^\infty$ on $\mathbb{R}^k \times \mathbb{R}$. -/
noncomputable instance instDiffeologicalSpaceFreeLoop {U : Set ℂ} :
    DiffeologicalSpace (FreeLoop U) :=
  DiffeologicalSpace.ofCorePlotsOn {
    isPlotOn := fun {_ u} _ p ↦
      ContDiffOn ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin _) × ℝ ↦ (p x.1).periodicLift x.2) (u ×ˢ univ)
    isPlotOn_congr := by intro n u hu p q h; exact contDiffOn_congr fun _ hx ↦ by rw [h hx.1]
    isPlot := fun p ↦
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin _) × ℝ ↦ (p x.1).periodicLift x.2)
    isPlotOn_univ := by intro n p; rw [univ_prod_univ, contDiffOn_univ]
    isPlot_const := by intro n q; exact q.contDiff_periodicLift.comp contDiff_snd
    isPlotOn_reparam := by
      intro n m u v hu hv p f h hp hf
      exact hp.comp
        ((hf.comp (contDiff_fst.contDiffOn (s := v ×ˢ (univ : Set ℝ))) fun _ hy ↦ hy.1).prodMk
          contDiff_snd.contDiffOn)
        fun _ hy ↦ ⟨h hy.1, trivial⟩
    locality := by
      intro n u hu p hp y hy
      obtain ⟨v, hv, hyv, hpv⟩ := hp y.1 hy.1
      exact ((hpv y ⟨hyv, trivial⟩).contDiffAt
        ((hv.prod isOpen_univ).mem_nhds ⟨hyv, trivial⟩)).contDiffWithinAt
  }

/-- Infinite-dimensional functional diffeology on the smooth twisted loop space
$\mathfrak{L}_- U$: a map $p : \mathbb{R}^k \to \mathfrak{L}_- U$ is a plot iff
$(u, t) \mapsto p(u)(t)$ is jointly $C^\infty$ on $\mathbb{R}^k \times \mathbb{R}$. -/
noncomputable instance instDiffeologicalSpaceTwistedLoop {U : Set ℂ} :
    DiffeologicalSpace (TwistedLoop U) :=
  DiffeologicalSpace.ofCorePlotsOn {
    isPlotOn := fun {_ u} _ p ↦
      ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin _) × ℝ ↦ p x.1 x.2) (u ×ˢ univ)
    isPlotOn_congr := by intro n u hu p q h; exact contDiffOn_congr fun _ hx ↦ by rw [h hx.1]
    isPlot := fun p ↦
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin _) × ℝ ↦ p x.1 x.2)
    isPlotOn_univ := by intro n p; rw [univ_prod_univ, contDiffOn_univ]
    isPlot_const := by intro n z; exact z.contDiff_toFun.comp contDiff_snd
    isPlotOn_reparam := by
      intro n m u v hu hv p f h hp hf
      exact hp.comp
        ((hf.comp (contDiff_fst.contDiffOn (s := v ×ˢ (univ : Set ℝ))) fun _ hy ↦ hy.1).prodMk
          contDiff_snd.contDiffOn)
        fun _ hy ↦ ⟨h hy.1, trivial⟩
    locality := by
      intro n u hu p hp y hy
      obtain ⟨v, hv, hyv, hpv⟩ := hp y.1 hy.1
      exact ((hpv y ⟨hyv, trivial⟩).contDiffAt
        ((hv.prod isOpen_univ).mem_nhds ⟨hyv, trivial⟩)).contDiffWithinAt
  }

@[simp]
theorem isPlot_freeLoop_iff {U : Set ℂ} {k : ℕ}
    {p : EuclideanSpace ℝ (Fin k) → FreeLoop U} :
    Diffeology.IsPlot p ↔
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin k) × ℝ ↦ (p x.1).periodicLift x.2) := by
  rfl

@[simp]
theorem isPlot_twistedLoop_iff {U : Set ℂ} {k : ℕ}
    {p : EuclideanSpace ℝ (Fin k) → TwistedLoop U} :
    Diffeology.IsPlot p ↔
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin k) × ℝ ↦ p x.1 x.2) := by
  rfl

theorem isPlot_freeLoopSector_iff {U : Set ℂ} {n : ℤ} {k : ℕ}
    {p : EuclideanSpace ℝ (Fin k) → FreeLoopSector U n} :
    Diffeology.IsPlot p ↔
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin k) × ℝ ↦ (p x.1).1.periodicLift x.2) := by
  rw [TauCeti.Diffeology.isPlot_subtype_iff, isPlot_freeLoop_iff]
  rfl

theorem isPlot_twistedLoopHalfIntSector_iff {U : Set ℂ} {n : ℤ} {k : ℕ}
    {p : EuclideanSpace ℝ (Fin k) → TwistedLoopHalfIntSector U n} :
    Diffeology.IsPlot p ↔
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin k) × ℝ ↦ (p x.1).1 x.2) := by
  rw [TauCeti.Diffeology.isPlot_subtype_iff, isPlot_twistedLoop_iff]
  rfl

/-- Diffeological smoothness of the covering involution $z \mapsto -z$ on $\mathfrak{LZ}$. -/
theorem dSmooth_neg_freeLoop {Q₀ : Set ℂ} :
    Diffeology.DSmooth
      (Neg.neg : FreeLoop (squaringDomain Q₀) → FreeLoop (squaringDomain Q₀)) := by
  intro k p hp
  rw [isPlot_freeLoop_iff] at hp ⊢
  exact hp.neg

/-- Diffeological smoothness of the covering involution $z \mapsto -z$ on
$\mathfrak{L}_-\mathfrak{Z}$. -/
theorem dSmooth_neg_twistedLoop {Q₀ : Set ℂ} :
    Diffeology.DSmooth
      (Neg.neg : TwistedLoop (squaringDomain Q₀) → TwistedLoop (squaringDomain Q₀)) := by
  intro k p hp
  rw [isPlot_twistedLoop_iff] at hp ⊢
  exact hp.neg

/-- Diffeological smoothness of the doubling map $\Delta : \mathfrak{L}_- U \to \mathfrak{L}U$. -/
theorem dSmooth_twistedDoubling {U : Set ℂ} :
    Diffeology.DSmooth (twistedDoubling (U := U)) := by
  intro k p hp
  rw [isPlot_twistedLoop_iff] at hp
  rw [isPlot_freeLoop_iff]
  exact hp.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-! ### 3. Reparametrization Inversion and Square-Root Lift Theory for $\Sigma$ -/

private lemma contDiff_invNormReparamInvLift {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hper : ∀ s, ‖q (s + 1)‖ = ‖q s‖) (hne : ∀ t, q t ≠ 0) :
    ContDiff ℝ ∞ (invNormReparamInvLift q) :=
  (contDiff_parametric_invNormReparamInv (k := 0) (Q := fun p ↦ q p.2)
    (hq.comp contDiff_snd) (fun _ t ↦ hne t) (fun _ t ↦ hper t)).2.comp
    ((contDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contDiff_id)

/-- If a smooth nonvanishing curve $z$ with $1$-periodic norm blows up to $q = \mathrm{blownUpCurve}
\,z$, then the inverse-norm reparametrization of $q$ recovers `reparamInvLift z`, its inverse
recovers `reparamLift z`, and $z(\tau)^2 = q(\tau_q^{-1}(\tau))$ holds identically. -/
theorem invNormReparam_eq_of_blownUpCurve {z q : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hne : ∀ τ, z τ ≠ 0) (hq_eq : blownUpCurve z = q) :
    invNormReparamLift q = reparamInvLift z ∧
      invNormReparamInvLift q = reparamLift z ∧
      ∀ τ, (z τ) ^ 2 = q (invNormReparamInvLift q τ) := by
  subst hq_eq
  have hpos : 0 < normSqIntegral z := normSqIntegral_pos_of_ne_zero hz.continuous hne
  have hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite := finite_zeros_of_ne_zero hne
  have hbc_cd : ContDiff ℝ ∞ (blownUpCurve z) := contDiff_blownUpCurve_of_ne_zero hz hper hne
  have hbc_ne : ∀ s, blownUpCurve z s ≠ 0 := fun s ↦ by
    rw [blownUpCurve_apply]; exact pow_ne_zero 2 (hne _)
  have hbc_norm_per : ∀ s, ‖blownUpCurve z (s + 1)‖ = ‖blownUpCurve z s‖ := fun s ↦ by
    rw [blownUpCurve_apply, blownUpCurve_apply, reparamInvLift_add_one hz hper hpos hfin,
      norm_pow, norm_pow, hper]
  have hcomp_id : ∀ τ, invNormReparamLift (blownUpCurve z) (reparamLift z τ) = τ := fun τ ↦ by
    have hcov := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := τ) (f := reparamLift z)
      (f' := fun σ ↦ ‖z σ‖ ^ 2 / normSqIntegral z)
      (g := fun s ↦ (‖blownUpCurve z s‖)⁻¹)
      (fun σ _ ↦ hasDerivAt_reparamLift hz.continuous σ)
      (((hz.continuous.norm.pow 2).div_const _).continuousOn)
      (hbc_cd.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hbc_ne s))
    rw [reparamLift_zero] at hcov
    have hint_congr : (∫ σ in (0 : ℝ)..τ,
        ((fun s ↦ (‖blownUpCurve z s‖)⁻¹) ∘ reparamLift z) σ *
          (‖z σ‖ ^ 2 / normSqIntegral z)) =
        ∫ _ in (0 : ℝ)..τ, (normSqIntegral z)⁻¹ := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp only [Function.comp_apply, blownUpCurve_apply,
        reparamInvLift_reparamLift hz hper hpos hfin σ, norm_pow]
      have hzn : ‖z σ‖ ≠ 0 := norm_ne_zero_iff.mpr (hne σ)
      field_simp [hpos.ne', hzn]
    have hden := (integral_inv_norm_blownUpCurve hz hper hpos hfin).2
    rw [invNormReparamLift_def, ← hcov, hint_congr, hden, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_div_cancel_right₀ _ (inv_ne_zero hpos.ne')]
  have h1 : invNormReparamLift (blownUpCurve z) = reparamInvLift z := by
    ext t
    have h := hcomp_id (reparamInvLift z t)
    rwa [reparamLift_reparamInvLift hz hper hpos hfin t] at h
  have h2 : invNormReparamInvLift (blownUpCurve z) = reparamLift z := by
    ext τ
    have hspec := invNormReparamInvLift_spec hbc_cd hbc_norm_per hbc_ne
    calc invNormReparamInvLift (blownUpCurve z) τ
        = invNormReparamInvLift (blownUpCurve z)
            (invNormReparamLift (blownUpCurve z) (reparamLift z τ)) := by rw [hcomp_id τ]
      _ = reparamLift z τ := hspec.2.1 (reparamLift z τ)
  refine ⟨h1, h2, fun τ ↦ ?_⟩
  rw [h2, blownUpCurve_apply, reparamInvLift_reparamLift hz hper hpos hfin τ]

/-- Two smooth nonvanishing curves with $1$-periodic norm having the same `blownUpCurve` differ at
most by sign ($z_1 = z_2$ or $z_1 = -z_2$). -/
theorem eq_or_eq_neg_of_blownUpCurve_eq_of_ne_zero {z₁ z₂ : ℝ → ℂ}
    (hz₁ : ContDiff ℝ ∞ z₁) (hper₁ : ∀ s, ‖z₁ (s + 1)‖ = ‖z₁ s‖) (hne₁ : ∀ τ, z₁ τ ≠ 0)
    (hz₂ : ContDiff ℝ ∞ z₂) (hper₂ : ∀ s, ‖z₂ (s + 1)‖ = ‖z₂ s‖) (hne₂ : ∀ τ, z₂ τ ≠ 0)
    (hsq_per₂ : Periodic (fun s ↦ (z₂ s) ^ 2) 1)
    (heq : blownUpCurve z₁ = blownUpCurve z₂) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  set q := blownUpCurve z₂
  have hq_cd : ContDiff ℝ ∞ q := contDiff_blownUpCurve_of_ne_zero hz₂ hper₂ hne₂
  have hq_per : Periodic q 1 :=
    periodic_blownUpCurve hz₂ hsq_per₂ (normSqIntegral_pos_of_ne_zero hz₂.continuous hne₂)
      (finite_zeros_of_ne_zero hne₂)
  have hq_ne : ∀ t, q t ≠ 0 := fun t ↦ by
    change blownUpCurve z₂ t ≠ 0
    rw [blownUpCurve_apply]; exact pow_ne_zero 2 (hne₂ _)
  have hS_cd := contDiff_invNormReparamInvLift hq_cd (fun s ↦ by rw [hq_per s]) hq_ne
  have hS_shift := (invNormReparamInvLift_spec hq_cd (fun s ↦ by rw [hq_per s]) hq_ne).2.2.2
  have hw_cd : ContDiff ℝ ∞ (fun τ ↦ q (invNormReparamInvLift q τ)) := hq_cd.comp hS_cd
  have hw_per : Periodic (fun τ ↦ q (invNormReparamInvLift q τ)) 1 := fun τ ↦ by
    dsimp only; rw [hS_shift τ, hq_per]
  have hsq₁ := (invNormReparam_eq_of_blownUpCurve hz₁ hper₁ hne₁ heq).2.2
  have hsq₂ := (invNormReparam_eq_of_blownUpCurve hz₂ hper₂ hne₂ rfl).2.2
  exact (exists_contDiff_sqrt_lift hw_cd hw_per (fun _ ↦ hq_ne _)).2 z₁ z₂
    hz₁.continuous hz₂.continuous hsq₁ hsq₂

/-- Converse blow-up reconstruction: if $q$ is smooth, $1$-periodic, and nonvanishing, and $z$ is
any smooth curve satisfying $z(\tau)^2 = q(\tau_q^{-1}(\tau))$ for all $\tau$, then $z$ is
nonvanishing with `reparamLift z = invNormReparamInvLift q`, `reparamInvLift z =
invNormReparamLift q`, and `blownUpCurve z = q`. -/
theorem blownUpCurve_eq_of_sq_eq_comp_invNormReparamInvLift {q z : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hper_q : Periodic q 1) (hne_q : ∀ t, q t ≠ 0)
    (hz : ContDiff ℝ ∞ z) (hsq : ∀ τ, (z τ) ^ 2 = q (invNormReparamInvLift q τ)) :
    (∀ τ, z τ ≠ 0) ∧
      reparamLift z = invNormReparamInvLift q ∧
      reparamInvLift z = invNormReparamLift q ∧
      blownUpCurve z = q := by
  have hq_norm_per : ∀ s, ‖q (s + 1)‖ = ‖q s‖ := fun s ↦ by rw [hper_q s]
  obtain ⟨_, hS_left, hS_right, hS_shift⟩ := invNormReparamInvLift_spec hq hq_norm_per hne_q
  set S := invNormReparamInvLift q
  have hS_cd : ContDiff ℝ ∞ S := contDiff_invNormReparamInvLift hq hq_norm_per hne_q
  have hne_z : ∀ τ, z τ ≠ 0 := fun τ h0 ↦
    hne_q (S τ) (by rw [← hsq τ, h0, zero_pow two_ne_zero])
  have hw_cont : Continuous (fun s ↦ (‖q s‖)⁻¹) :=
    hq.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hne_q s)
  set D : ℝ := ∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹
  have hD_pos : 0 < D :=
    intervalIntegral.integral_pos zero_lt_one hw_cont.continuousOn
      (fun s _ ↦ inv_nonneg.mpr (norm_nonneg _))
      ⟨0, ⟨le_rfl, zero_le_one⟩, inv_pos.mpr (norm_pos_iff.mpr (hne_q 0))⟩
  have hnorm_z_sq : ∀ σ, ‖z σ‖ ^ 2 = D⁻¹ * deriv S σ := fun σ ↦ by
    have hd_lift : HasDerivAt (invNormReparamLift q) ((‖q (S σ)‖)⁻¹ / D) (S σ) := by
      rw [funext (invNormReparamLift_def q)]
      exact ((hw_cont.integral_hasStrictDerivAt 0 (S σ)).hasDerivAt).div_const D
    have hd_S : HasDerivAt S (deriv S σ) σ :=
      (hS_cd.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd_id : HasDerivAt (fun r ↦ invNormReparamLift q (S r)) 1 σ := by
      rw [funext hS_right]; exact hasDerivAt_id σ
    have hprod : ((‖q (S σ)‖)⁻¹ / D) * deriv S σ = 1 := (hd_lift.comp σ hd_S).unique hd_id
    have hq_norm_ne : ‖q (S σ)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_q (S σ))
    have hnorm_eq : ‖z σ‖ ^ 2 = ‖q (S σ)‖ := by rw [← norm_pow, hsq σ]
    rw [hnorm_eq]
    field_simp [hq_norm_ne, hD_pos.ne'] at hprod ⊢; linarith
  have hS0 : S 0 = 0 := by
    have h0 : invNormReparamLift q 0 = 0 := by
      rw [invNormReparamLift_def, intervalIntegral.integral_same, zero_div]
    calc S 0 = S (invNormReparamLift q 0) := by rw [h0]
      _ = 0 := hS_left 0
  have hint_z : ∀ τ, (∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2) = D⁻¹ * S τ := fun τ ↦ by
    have hdS_cont : Continuous (deriv S) := (contDiff_infty_iff_deriv.mp hS_cd).2.continuous
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := τ) (f := S) (f' := deriv S)
      (fun x _ ↦ (hS_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
      (hdS_cont.intervalIntegrable 0 τ)
    rw [funext hnorm_z_sq, intervalIntegral.integral_const_mul, hftc, hS0, sub_zero]
  have hnormSq : normSqIntegral z = D⁻¹ := by
    have hS1 : S 1 = 1 := by have h := hS_shift 0; rw [zero_add, hS0, zero_add] at h; exact h
    rw [normSqIntegral_def, hint_z 1, hS1, mul_one]
  have hrep : reparamLift z = S := by
    ext τ
    rw [reparamLift_def, hint_z τ, hnormSq, mul_div_cancel_left₀ _ (inv_ne_zero hD_pos.ne')]
  have hper_z_norm : ∀ τ, ‖z (τ + 1)‖ = ‖z τ‖ := fun τ ↦ by
    have h : ‖z (τ + 1)‖ ^ 2 = ‖z τ‖ ^ 2 := by
      rw [← norm_pow, ← norm_pow, hsq (τ + 1), hsq τ, hS_shift τ, hper_q (S τ)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hpos_z : 0 < normSqIntegral z := normSqIntegral_pos_of_ne_zero hz.continuous hne_z
  have hfin_z : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite := finite_zeros_of_ne_zero hne_z
  have hrepInv : reparamInvLift z = invNormReparamLift q := by
    ext t
    calc reparamInvLift z t
        = reparamInvLift z (S (invNormReparamLift q t)) := by rw [hS_left t]
      _ = reparamInvLift z (reparamLift z (invNormReparamLift q t)) := by rw [hrep]
      _ = invNormReparamLift q t := reparamInvLift_reparamLift hz hper_z_norm hpos_z hfin_z _
  refine ⟨hne_z, hrep, hrepInv, ?_⟩
  ext t
  rw [blownUpCurve_apply, hrepInv, hsq, hS_left]

/-! ### 4. Parametric Smooth Square-Root Lifts and Induced Diffeomorphisms $\Sigma_n$ -/

private lemma contDiff_parametric_var_integral {k : ℕ}
    {G : EuclideanSpace ℝ (Fin k) × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
      ∫ σ in (0 : ℝ)..p.2, G (p.1, σ)) := by
  have hEq : (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ ∫ σ in (0 : ℝ)..p.2, G (p.1, σ)) =
      fun p ↦ p.2 • ∫ θ in (0 : ℝ)..1, G (p.1, θ * p.2) := by
    ext ⟨u, τ⟩
    have hGu : Continuous (fun σ ↦ G (u, σ)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    have hcov := intervalIntegral.integral_deriv_smul_comp
      (a := (0 : ℝ)) (b := 1) (f := fun θ : ℝ ↦ θ * τ) (f' := fun _ ↦ τ)
      (g := fun σ ↦ G (u, σ))
      (fun θ _ ↦ by simpa using (hasDerivAt_id θ).mul_const τ)
      continuousOn_const hGu
    simp only [zero_mul, one_mul, Function.comp_apply] at hcov
    rw [← hcov, intervalIntegral.integral_smul]
  rw [hEq]
  have hinner : ContDiff ℝ ∞
      (fun q : (EuclideanSpace ℝ (Fin k) × ℝ) × ℝ ↦ G (q.1.1, q.2 * q.1.2)) :=
    hG.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  exact contDiff_snd.smul (hinner.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1))

private lemma contDiff_parametric_logDerivIntegral {k : ℕ}
    {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ} (hW : ContDiff ℝ ∞ W)
    (hW_ne : ∀ u τ, W (u, τ) ≠ 0) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦
      ∫ σ in (0 : ℝ)..p.2, deriv (fun r ↦ W (p.1, r)) σ / W (p.1, σ)) := by
  have hdW_eq : (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ deriv (fun r ↦ W (p.1, r)) p.2) =
      fun p ↦ fderiv ℝ W p ((0 : EuclideanSpace ℝ (Fin k)), (1 : ℝ)) := by
    ext ⟨u, r⟩
    have hd_tot := ((hW.differentiable (by simp)).differentiableAt (x := (u, r))).hasFDerivAt
    have hd_slice : HasDerivAt (fun s : ℝ ↦ (u, s))
        ((0 : EuclideanSpace ℝ (Fin k)), (1 : ℝ)) r :=
      (hasDerivAt_const r u).prodMk (hasDerivAt_id r)
    exact (hd_tot.comp_hasDerivAt r hd_slice).deriv
  have hdW_cd : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ deriv (fun r ↦ W (p.1, r)) p.2) := by
    rw [hdW_eq]
    exact (ContinuousLinearMap.apply ℝ ℂ
      ((0 : EuclideanSpace ℝ (Fin k)), (1 : ℝ))).contDiff.comp
      (contDiff_infty_iff_fderiv.mp hW).2
  have hinv_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ (W p)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun p ↦
      (contDiffAt_inv ℝ (hW_ne p.1 p.2)).comp p hW.contDiffAt
  have hquot_cd : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ deriv (fun r ↦ W (p.1, r)) p.2 / W p) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ deriv (fun r ↦ W (p.1, r)) p.2 / W p) =
      fun p ↦ deriv (fun r ↦ W (p.1, r)) p.2 * (W p)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    exact hdW_cd.mul hinv_cd
  exact contDiff_parametric_var_integral hquot_cd

private def paramSlitNhd {k : ℕ} (W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ)
    (u₀ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  {u | 0 < (W (u, 0) / W (u₀, 0)).re}

private lemma isOpen_paramSlitNhd {k : ℕ} {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (u₀ : EuclideanSpace ℝ (Fin k)) :
    IsOpen (paramSlitNhd W u₀) :=
  isOpen_lt continuous_const
    (Complex.continuous_re.comp
      ((hW.continuous.comp (continuous_id.prodMk continuous_const)).div_const _))

private lemma mem_paramSlitNhd_self {k : ℕ} {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW_ne : ∀ u τ, W (u, τ) ≠ 0) (u₀ : EuclideanSpace ℝ (Fin k)) :
    u₀ ∈ paramSlitNhd W u₀ := by
  change 0 < (W (u₀, 0) / W (u₀, 0)).re
  rw [div_self (hW_ne u₀ 0), Complex.one_re]
  exact zero_lt_one

private noncomputable def paramLogBranch {k : ℕ} (W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ)
    (u₀ u : EuclideanSpace ℝ (Fin k)) (τ : ℝ) : ℂ :=
  Complex.log (W (u₀, 0)) + Complex.log (W (u, 0) / W (u₀, 0)) +
    ∫ σ in (0 : ℝ)..τ, deriv (fun r ↦ W (u, r)) σ / W (u, σ)

private noncomputable def paramSqrtLift {k : ℕ} (W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ)
    (u₀ u : EuclideanSpace ℝ (Fin k)) (τ : ℝ) : ℂ :=
  Complex.exp (paramLogBranch W u₀ u τ / 2)

private lemma cexp_paramLogBranch {k : ℕ} {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW_ne : ∀ u τ, W (u, τ) ≠ 0)
    (u₀ u : EuclideanSpace ℝ (Fin k)) (τ : ℝ) :
    Complex.exp (paramLogBranch W u₀ u τ) = W (u, τ) := by
  have hWu : ContDiff ℝ ∞ (fun s ↦ W (u, s)) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hWu_d : ContDiff ℝ ∞ (deriv fun s ↦ W (u, s)) := (contDiff_infty_iff_deriv.mp hWu).2
  have hq_cont : Continuous (fun s ↦ deriv (fun r ↦ W (u, r)) s / W (u, s)) :=
    hWu_d.continuous.div hWu.continuous (hW_ne u)
  have hdL : ∀ s, HasDerivAt (paramLogBranch W u₀ u)
      (deriv (fun r ↦ W (u, r)) s / W (u, s)) s := fun s ↦
    ((hq_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  set g : ℝ → ℂ := fun s ↦ W (u, s) * Complex.exp (-paramLogBranch W u₀ u s)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hdW := (hWu.differentiable (by simp)).differentiableAt (x := s) |>.hasDerivAt
    refine (hdW.mul (hdL s).neg.cexp).congr_deriv ?_
    have hs_ne := hW_ne u s
    field_simp [hs_ne]; ring
  have hg_const : g τ = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) τ 0
  have hexp0 : Complex.exp (paramLogBranch W u₀ u 0) = W (u, 0) := by
    simp only [paramLogBranch, intervalIntegral.integral_same, add_zero]
    rw [Complex.exp_add, Complex.exp_log (hW_ne u₀ 0),
      Complex.exp_log (div_ne_zero (hW_ne u 0) (hW_ne u₀ 0)),
      mul_div_cancel₀ _ (hW_ne u₀ 0)]
  have hg0 : g 0 = 1 := by
    simp only [g, Complex.exp_neg, hexp0, mul_inv_cancel₀ (hW_ne u 0)]
  have hgτ : W (u, τ) * Complex.exp (-paramLogBranch W u₀ u τ) = 1 := hg_const.trans hg0
  calc Complex.exp (paramLogBranch W u₀ u τ)
      = (W (u, τ) * Complex.exp (-paramLogBranch W u₀ u τ)) *
          Complex.exp (paramLogBranch W u₀ u τ) := by rw [hgτ, one_mul]
    _ = W (u, τ) * (Complex.exp (-paramLogBranch W u₀ u τ) *
          Complex.exp (paramLogBranch W u₀ u τ)) := by ring
    _ = W (u, τ) := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma sq_paramSqrtLift {k : ℕ} {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW_ne : ∀ u τ, W (u, τ) ≠ 0)
    (u₀ u : EuclideanSpace ℝ (Fin k)) (τ : ℝ) :
    (paramSqrtLift W u₀ u τ) ^ 2 = W (u, τ) := by
  simp only [paramSqrtLift, sq, ← Complex.exp_add]
  rw [show paramLogBranch W u₀ u τ / 2 + paramLogBranch W u₀ u τ / 2 =
    paramLogBranch W u₀ u τ by ring]
  exact cexp_paramLogBranch hW hW_ne u₀ u τ

private lemma contDiff_slice_paramSqrtLift {k : ℕ} {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW_ne : ∀ u τ, W (u, τ) ≠ 0)
    (u₀ u : EuclideanSpace ℝ (Fin k)) :
    ContDiff ℝ ∞ (paramSqrtLift W u₀ u) := by
  have hint_cd : ContDiff ℝ ∞
      (fun τ : ℝ ↦ ∫ σ in (0 : ℝ)..τ, deriv (fun r ↦ W (u, r)) σ / W (u, σ)) :=
    (contDiff_parametric_logDerivIntegral hW hW_ne).comp (contDiff_const.prodMk contDiff_id)
  exact Complex.contDiff_exp.comp ((contDiff_const.add hint_cd).div_const 2)

private lemma paramLogBranch_add_one {k : ℕ} {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW_per : ∀ u, Periodic (fun τ ↦ W (u, τ)) 1)
    (hW_ne : ∀ u τ, W (u, τ) ≠ 0) (u₀ u : EuclideanSpace ℝ (Fin k)) (τ : ℝ) :
    paramLogBranch W u₀ u (τ + 1) =
      paramLogBranch W u₀ u τ +
        2 * Real.pi * Complex.I * (curveWindingInt (fun r ↦ W (u, r)) : ℂ) := by
  set γ : ℝ → ℂ := fun r ↦ W (u, r)
  have hγ : ContDiff ℝ ∞ γ := hW.comp (contDiff_const.prodMk contDiff_id)
  have hγ_per : Periodic γ 1 := hW_per u
  have hper_q : Periodic (fun s ↦ deriv γ s / γ s) 1 := fun s ↦ by
    have hd1 := ((hγ.differentiable (by simp)).differentiableAt.hasDerivAt).comp_add_const s 1
    have hd2 : HasDerivAt (fun r ↦ γ (r + 1)) (deriv γ s) s := by
      rw [show (fun r ↦ γ (r + 1)) = γ from funext hγ_per]
      exact (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
    dsimp only
    rw [hd1.unique hd2, hγ_per s]
  have hcont_q : Continuous (fun s ↦ deriv γ s / γ s) :=
    (contDiff_infty_iff_deriv.mp hγ).2.continuous.div hγ.continuous (hW_ne u)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont_q.intervalIntegrable (μ := volume) 0 τ)
    (hcont_q.intervalIntegrable (μ := volume) τ (τ + 1))
  have ht1 : (∫ s in τ..(τ + 1), deriv γ s / γ s) = ∫ s in (0 : ℝ)..1, deriv γ s / γ s := by
    simpa [zero_add] using hper_q.intervalIntegral_add_eq τ 0
  dsimp only [paramLogBranch]
  change Complex.log (W (u₀, 0)) + Complex.log (W (u, 0) / W (u₀, 0)) +
      (∫ σ in (0 : ℝ)..(τ + 1), deriv γ σ / γ σ) =
    (Complex.log (W (u₀, 0)) + Complex.log (W (u, 0) / W (u₀, 0)) +
      (∫ σ in (0 : ℝ)..τ, deriv γ σ / γ σ)) +
      2 * Real.pi * Complex.I * (curveWindingInt γ : ℂ)
  rw [← hadj, ht1, integral_deriv_div_eq_curveWindingInt hγ (hW_per u) (hW_ne u)]
  ring

private lemma periodic_paramSqrtLift_of_even {k : ℕ} {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW_per : ∀ u, Periodic (fun τ ↦ W (u, τ)) 1)
    (hW_ne : ∀ u τ, W (u, τ) ≠ 0) (u₀ u : EuclideanSpace ℝ (Fin k)) {n : ℤ}
    (hw : curveWindingInt (fun r ↦ W (u, r)) = 2 * n) :
    Periodic (paramSqrtLift W u₀ u) 1 ∧ curveWindingInt (paramSqrtLift W u₀ u) = n := by
  have hper : Periodic (paramSqrtLift W u₀ u) 1 := fun τ ↦ by
    simp only [paramSqrtLift, paramLogBranch_add_one hW hW_per hW_ne u₀ u τ, hw]
    have hdiv : (paramLogBranch W u₀ u τ + 2 * Real.pi * Complex.I * ((2 * n : ℤ) : ℂ)) / 2 =
        paramLogBranch W u₀ u τ / 2 + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hdiv, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩, mul_one]
  have hz_cd := contDiff_slice_paramSqrtLift hW hW_ne u₀ u
  have hz_ne : ∀ τ, paramSqrtLift W u₀ u τ ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hsq := curveWindingInt_sq_of_periodic hz_cd hper hz_ne
  rw [funext (sq_paramSqrtLift hW hW_ne u₀ u), hw] at hsq
  exact ⟨hper, by omega⟩

private lemma antiperiodic_paramSqrtLift_of_odd {k : ℕ}
    {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW_per : ∀ u, Periodic (fun τ ↦ W (u, τ)) 1)
    (hW_ne : ∀ u τ, W (u, τ) ≠ 0) (u₀ u : EuclideanSpace ℝ (Fin k)) {n : ℤ}
    (hw : curveWindingInt (fun r ↦ W (u, r)) = 2 * n + 1) :
    Antiperiodic (paramSqrtLift W u₀ u) 1 ∧
      curveWindingInt (fun t ↦ paramSqrtLift W u₀ u (2 * t)) = 2 * n + 1 := by
  have hanti : Antiperiodic (paramSqrtLift W u₀ u) 1 := fun τ ↦ by
    simp only [paramSqrtLift, paramLogBranch_add_one hW hW_per hW_ne u₀ u τ, hw]
    have hdiv :
        (paramLogBranch W u₀ u τ + 2 * Real.pi * Complex.I * ((2 * n + 1 : ℤ) : ℂ)) / 2 =
          (paramLogBranch W u₀ u τ / 2 + (n : ℂ) * (2 * Real.pi * Complex.I)) +
            Real.pi * Complex.I := by
      push_cast; ring
    rw [hdiv, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one,
      Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩, mul_one]
  have hz_cd := contDiff_slice_paramSqrtLift hW hW_ne u₀ u
  have hz_ne : ∀ τ, paramSqrtLift W u₀ u τ ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hsq := (curveWindingInt_sq_of_antiperiodic hz_cd hanti hz_ne).1
  rw [funext (sq_paramSqrtLift hW hW_ne u₀ u), hw] at hsq
  exact ⟨hanti, hsq.symm⟩

private lemma contDiff_comp_paramSqrtLift {k m : ℕ}
    {W : EuclideanSpace ℝ (Fin k) × ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hW_ne : ∀ u τ, W (u, τ) ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin k)) {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    (hfV : MapsTo f univ (paramSlitNhd W u₀)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) × ℝ ↦ paramSqrtLift W u₀ (f y.1) y.2) := by
  let g : EuclideanSpace ℝ (Fin m) → ℂ := fun z ↦ W (f z, 0) / W (u₀, 0)
  have hg_cd : ContDiff ℝ ∞ g := (hW.comp (hf.prodMk contDiff_const)).div_const _
  have hg_slit : ∀ z, g z ∈ Complex.slitPlane := fun z ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hfV (mem_univ z)))
  have hlog_g : ContDiff ℝ ∞ (fun z ↦ Complex.log (g z)) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      ((analyticAt_clog (hg_slit z)).restrictScalars).contDiffAt.comp z hg_cd.contDiffAt
  have hint_cd : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin m) × ℝ ↦
        ∫ σ in (0 : ℝ)..y.2, deriv (fun r ↦ W (f y.1, r)) σ / W (f y.1, σ)) :=
    (contDiff_parametric_logDerivIntegral hW hW_ne).comp
      ((hf.comp contDiff_fst).prodMk contDiff_snd)
  have hL_cd : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin m) × ℝ ↦ paramLogBranch W u₀ (f y.1) y.2) :=
    (contDiff_const.add (hlog_g.comp contDiff_fst)).add hint_cd
  exact Complex.contDiff_exp.comp (hL_cd.div_const 2)

/-- Diffeological smoothness of the untwisted blow-up map
$\Sigma : \mathfrak{LZ} \to \mathfrak{LQ}$. -/
theorem dSmooth_loopBlowUp {Q₀ : Set ℂ} :
    Diffeology.DSmooth (loopBlowUp (Q₀ := Q₀)) := by
  intro k p hp
  rw [isPlot_freeLoop_iff] at hp ⊢
  have hne : ∀ u τ, (p u).periodicLift τ ≠ 0 :=
    fun u τ ↦ (mem_squaringDomain_iff.mp ((p u).periodicLift_mem τ)).2
  have hper : ∀ u τ, ‖(p u).periodicLift (τ + 1)‖ = ‖(p u).periodicLift τ‖ :=
    fun u τ ↦ by rw [(p u).periodic_periodicLift τ]
  have hτ_cd := contDiff_parametric_reparamInv hp hne hper
  have hEq : (fun x : EuclideanSpace ℝ (Fin k) × ℝ ↦ ((loopBlowUp ∘ p) x.1).periodicLift x.2) =
      fun x ↦ ((p x.1).periodicLift (reparamInvLift (p x.1).periodicLift x.2)) ^ 2 := by
    ext ⟨u, t⟩
    simp only [Function.comp_apply, periodicLift_loopBlowUp, blownUpCurve_apply]
  rw [hEq]
  exact (hp.comp (contDiff_fst.prodMk hτ_cd)).pow 2

/-- Diffeological smoothness of the twisted blow-up map
$\Sigma : \mathfrak{L}_-\mathfrak{Z} \to \mathfrak{LQ}$. -/
theorem dSmooth_twistedLoopBlowUp {Q₀ : Set ℂ} :
    Diffeology.DSmooth (twistedLoopBlowUp (Q₀ := Q₀)) := by
  intro k p hp
  rw [isPlot_twistedLoop_iff] at hp
  rw [isPlot_freeLoop_iff]
  have hne : ∀ u τ, p u τ ≠ 0 :=
    fun u τ ↦ (mem_squaringDomain_iff.mp ((p u).apply_mem τ)).2
  have hper : ∀ u τ, ‖p u (τ + 1)‖ = ‖p u τ‖ :=
    fun u τ ↦ (p u).norm_add_one τ
  have hτ_cd := contDiff_parametric_reparamInv hp hne hper
  have hEq :
      (fun x : EuclideanSpace ℝ (Fin k) × ℝ ↦ ((twistedLoopBlowUp ∘ p) x.1).periodicLift x.2) =
      fun x ↦ (p x.1 (reparamInvLift (p x.1) x.2)) ^ 2 := by
    ext ⟨u, t⟩
    simp only [Function.comp_apply, periodicLift_twistedLoopBlowUp, blownUpCurve_apply]
  rw [hEq]
  exact (hp.comp (contDiff_fst.prodMk hτ_cd)).pow 2

/-- Sector-restricted untwisted blow-up map $\mathfrak{L}_n\mathfrak{Z} \to
\mathfrak{L}_{2n}\mathfrak{Q}$. -/
noncomputable def loopBlowUpSector (Q₀ : Set ℂ) (n : ℤ)
    (z : FreeLoopSector (squaringDomain Q₀) n) :
    FreeLoopSector (puncturedDomain Q₀) (2 * n) :=
  ⟨loopBlowUp z.1, by rw [loopWindingNumber_loopBlowUp, z.2]⟩

@[simp, grind =]
theorem val_loopBlowUpSector {Q₀ : Set ℂ} {n : ℤ}
    (z : FreeLoopSector (squaringDomain Q₀) n) :
    (loopBlowUpSector Q₀ n z).1 = loopBlowUp z.1 := by rfl

/-- Sector-restricted twisted blow-up map $\mathfrak{L}_{n + 1/2}\mathfrak{Z} \to
\mathfrak{L}_{2n + 1}\mathfrak{Q}$. -/
noncomputable def twistedLoopBlowUpSector (Q₀ : Set ℂ) (n : ℤ)
    (z : TwistedLoopHalfIntSector (squaringDomain Q₀) n) :
    FreeLoopSector (puncturedDomain Q₀) (2 * n + 1) :=
  ⟨twistedLoopBlowUp z.1, by rw [loopWindingNumber_twistedLoopBlowUp, z.2]⟩

@[simp, grind =]
theorem val_twistedLoopBlowUpSector {Q₀ : Set ℂ} {n : ℤ}
    (z : TwistedLoopHalfIntSector (squaringDomain Q₀) n) :
    (twistedLoopBlowUpSector Q₀ n z).1 = twistedLoopBlowUp z.1 := by rfl

private lemma exists_sqrt_preimage_of_freeLoop {Q₀ : Set ℂ}
    (q : FreeLoop (puncturedDomain Q₀)) :
    ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧
      (∀ τ, z τ ∈ squaringDomain Q₀) ∧
      blownUpCurve z = q.periodicLift ∧
      ((Periodic z 1 ∧ Even (loopWindingNumber q)) ∨
        (Antiperiodic z 1 ∧ Odd (loopWindingNumber q))) := by
  have hq_cd := q.contDiff_periodicLift
  have hq_per := q.periodic_periodicLift
  have hq_ne : ∀ t, q.periodicLift t ≠ 0 :=
    fun t ↦ (mem_puncturedDomain_iff.mp (q.periodicLift_mem t)).2
  have hS_cd := contDiff_invNormReparamInvLift hq_cd (fun s ↦ by rw [hq_per s]) hq_ne
  have hS_shift := (invNormReparamInvLift_spec hq_cd (fun s ↦ by rw [hq_per s]) hq_ne).2.2.2
  set w : ℝ → ℂ := q.periodicLift ∘ invNormReparamInvLift q.periodicLift
  have hw_cd : ContDiff ℝ ∞ w := hq_cd.comp hS_cd
  have hw_per : Periodic w 1 := fun τ ↦ by
    dsimp only [w, Function.comp_apply]; rw [hS_shift τ, hq_per]
  have hw_wind : curveWindingInt w = loopWindingNumber q := by
    rw [curveWindingInt_comp_reparam hq_cd hq_per hq_ne hS_cd hS_shift, ← loopWindingNumber_def]
  obtain ⟨z, hz_cd, hz_sq, hpar⟩ := (exists_contDiff_sqrt_lift hw_cd hw_per (fun _ ↦ hq_ne _)).1
  rw [hw_wind] at hpar
  refine ⟨z, hz_cd, fun τ ↦ ?_, ?_, hpar⟩
  · rw [mem_squaringDomain_iff_puncturedDomain, hz_sq τ]; exact q.periodicLift_mem _
  · exact (blownUpCurve_eq_of_sq_eq_comp_invNormReparamInvLift hq_cd hq_per hq_ne hz_cd hz_sq).2.2.2

private lemma eq_or_eq_neg_freeLoop_of_loopBlowUp_eq {Q₀ : Set ℂ}
    {z₁ z₂ : FreeLoop (squaringDomain Q₀)} (h : loopBlowUp z₁ = loopBlowUp z₂) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  have hbc : blownUpCurve z₁.periodicLift = blownUpCurve z₂.periodicLift := by
    simpa only [periodicLift_loopBlowUp] using congrArg FreeLoop.periodicLift h
  have hor := eq_or_eq_neg_of_blownUpCurve_eq_of_ne_zero
    z₁.contDiff_periodicLift (fun s ↦ by rw [z₁.periodic_periodicLift s])
    (fun τ ↦ (mem_squaringDomain_iff.mp (z₁.periodicLift_mem τ)).2)
    z₂.contDiff_periodicLift (fun s ↦ by rw [z₂.periodic_periodicLift s])
    (fun τ ↦ (mem_squaringDomain_iff.mp (z₂.periodicLift_mem τ)).2)
    (fun s ↦ by dsimp only; rw [z₂.periodic_periodicLift s]) hbc
  rcases hor with hp | hn
  · left; ext t; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; exact congrFun hp s
  · right; ext t; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; exact congrFun hn s

private lemma eq_or_eq_neg_twistedLoop_of_twistedLoopBlowUp_eq {Q₀ : Set ℂ}
    {z₁ z₂ : TwistedLoop (squaringDomain Q₀)} (h : twistedLoopBlowUp z₁ = twistedLoopBlowUp z₂) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  have hbc : blownUpCurve z₁ = blownUpCurve z₂ := by
    simpa only [periodicLift_twistedLoopBlowUp] using congrArg FreeLoop.periodicLift h
  have hor := eq_or_eq_neg_of_blownUpCurve_eq_of_ne_zero
    z₁.contDiff_toFun z₁.norm_add_one
    (fun τ ↦ (mem_squaringDomain_iff.mp (z₁.apply_mem τ)).2)
    z₂.contDiff_toFun z₂.norm_add_one
    (fun τ ↦ (mem_squaringDomain_iff.mp (z₂.apply_mem τ)).2)
    z₂.sq_add_one hbc
  rcases hor with hp | hn
  · left; ext t; exact congrFun hp t
  · right; ext t; exact congrFun hn t

/-- Quotient-descended blow-up map $\mathfrak{L}_n\mathfrak{Z}/I \to \mathfrak{L}_{2n}\mathfrak{Q}$
on integer winding-number sectors. -/
noncomputable def loopBlowUpSectorQuotMap (Q₀ : Set ℂ) (n : ℤ) :
    InvolutionQuotient (FreeLoopSector (squaringDomain Q₀) n) →
      FreeLoopSector (puncturedDomain Q₀) (2 * n) :=
  Quotient.lift (s := involutionSetoid _) (loopBlowUpSector Q₀ n) fun a b hab ↦ by
    rcases hab with rfl | rfl
    · rfl
    · exact Subtype.ext (loopBlowUp_neg b.1)

/-- Quotient-descended blow-up map
$\mathfrak{L}_{n + 1/2}\mathfrak{Z}/I \to \mathfrak{L}_{2n + 1}\mathfrak{Q}$ on half-integer
winding-number sectors. -/
noncomputable def twistedLoopBlowUpSectorQuotMap (Q₀ : Set ℂ) (n : ℤ) :
    InvolutionQuotient (TwistedLoopHalfIntSector (squaringDomain Q₀) n) →
      FreeLoopSector (puncturedDomain Q₀) (2 * n + 1) :=
  Quotient.lift (s := involutionSetoid _) (twistedLoopBlowUpSector Q₀ n) fun a b hab ↦ by
    rcases hab with rfl | rfl
    · rfl
    · exact Subtype.ext (twistedLoopBlowUp_neg b.1)

private lemma bijective_loopBlowUpSectorQuotMap (Q₀ : Set ℂ) (n : ℤ) :
    Bijective (loopBlowUpSectorQuotMap Q₀ n) := by
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
    rw [quotient_mk_involutionSetoid_eq_iff]
    rcases eq_or_eq_neg_freeLoop_of_loopBlowUp_eq (congrArg Subtype.val hz) with hp | hn
    · exact Or.inl (Subtype.ext hp)
    · exact Or.inr (Subtype.ext hn)
  · intro q
    obtain ⟨z, hz_cd, hz_mem, hbc, hpar⟩ := exists_sqrt_preimage_of_freeLoop q.1
    have hz_per : Periodic z 1 :=
      hpar.elim And.left fun ⟨_, k, hk⟩ ↦ by exfalso; rw [q.2] at hk; omega
    let z₀ : FreeLoop (squaringDomain Q₀) := FreeLoop.ofPeriodic z hz_cd hz_per hz_mem
    have hblow_eq : loopBlowUp z₀ = q.1 := by
      ext t; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; exact congrFun hbc s
    have hwind_z₀ : loopWindingNumber z₀ = n := by
      have h2 : loopWindingNumber (loopBlowUp z₀) = 2 * n := by rw [hblow_eq, q.2]
      rw [loopWindingNumber_loopBlowUp] at h2; omega
    exact ⟨Quotient.mk (involutionSetoid _) ⟨z₀, hwind_z₀⟩, Subtype.ext hblow_eq⟩

private lemma bijective_twistedLoopBlowUpSectorQuotMap (Q₀ : Set ℂ) (n : ℤ) :
    Bijective (twistedLoopBlowUpSectorQuotMap Q₀ n) := by
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
    rw [quotient_mk_involutionSetoid_eq_iff]
    rcases eq_or_eq_neg_twistedLoop_of_twistedLoopBlowUp_eq (congrArg Subtype.val hz) with hp | hn
    · exact Or.inl (Subtype.ext hp)
    · exact Or.inr (Subtype.ext hn)
  · intro q
    obtain ⟨z, hz_cd, hz_mem, hbc, hpar⟩ := exists_sqrt_preimage_of_freeLoop q.1
    have hz_anti : Antiperiodic z 1 :=
      hpar.elim (fun ⟨_, k, hk⟩ ↦ by exfalso; rw [q.2] at hk; omega) And.left
    let z₀ : TwistedLoop (squaringDomain Q₀) := ⟨z, hz_cd, hz_anti, hz_mem⟩
    have hblow_eq : twistedLoopBlowUp z₀ = q.1 := by
      ext t; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; exact congrFun hbc s
    have hwind_z₀ : loopWindingNumber (twistedDoubling z₀) = 2 * n + 1 := by
      rw [← loopWindingNumber_twistedLoopBlowUp, hblow_eq, q.2]
    exact ⟨Quotient.mk (involutionSetoid _) ⟨z₀, hwind_z₀⟩, Subtype.ext hblow_eq⟩

private noncomputable def reparamPlotFamily {Q₀ : Set ℂ} {m : ℤ} {k : ℕ}
    (p : EuclideanSpace ℝ (Fin k) → FreeLoopSector (puncturedDomain Q₀) m) :
    EuclideanSpace ℝ (Fin k) × ℝ → ℂ :=
  fun x ↦ (p x.1).1.periodicLift (invNormReparamInvLift (p x.1).1.periodicLift x.2)

private lemma reparamPlotFamily_props {Q₀ : Set ℂ} {m : ℤ} {k : ℕ}
    {p : EuclideanSpace ℝ (Fin k) → FreeLoopSector (puncturedDomain Q₀) m}
    (hp : Diffeology.IsPlot p) :
    ContDiff ℝ ∞ (reparamPlotFamily p) ∧
      (∀ u τ, reparamPlotFamily p (u, τ) ≠ 0) ∧
      (∀ u, Periodic (fun τ ↦ reparamPlotFamily p (u, τ)) 1) ∧
      (∀ u, curveWindingInt (fun τ ↦ reparamPlotFamily p (u, τ)) = m) := by
  rw [isPlot_freeLoopSector_iff] at hp
  have hQ_ne : ∀ u t, (p u).1.periodicLift t ≠ 0 :=
    fun u t ↦ (mem_puncturedDomain_iff.mp ((p u).1.periodicLift_mem t)).2
  have hQ_per : ∀ u t, ‖(p u).1.periodicLift (t + 1)‖ = ‖(p u).1.periodicLift t‖ :=
    fun u t ↦ by rw [(p u).1.periodic_periodicLift t]
  have hS_cd := (contDiff_parametric_invNormReparamInv hp hQ_ne hQ_per).2
  refine ⟨hp.comp (contDiff_fst.prodMk hS_cd), fun u _ ↦ hQ_ne u _, fun u τ ↦ ?_, fun u ↦ ?_⟩
  · have hspec := invNormReparamInvLift_spec (p u).1.contDiff_periodicLift (hQ_per u) (hQ_ne u)
    dsimp only [reparamPlotFamily]; rw [hspec.2.2.2 τ, (p u).1.periodic_periodicLift]
  · have hSu_cd : ContDiff ℝ ∞ (invNormReparamInvLift (p u).1.periodicLift) :=
      hS_cd.comp (contDiff_const.prodMk contDiff_id)
    have hspec := invNormReparamInvLift_spec (p u).1.contDiff_periodicLift (hQ_per u) (hQ_ne u)
    change curveWindingInt ((p u).1.periodicLift ∘
      invNormReparamInvLift (p u).1.periodicLift) = m
    rw [curveWindingInt_comp_reparam (p u).1.contDiff_periodicLift
      (p u).1.periodic_periodicLift (hQ_ne u) hSu_cd hspec.2.2.2,
      ← loopWindingNumber_def, (p u).2]

/-- Induced loop-space diffeomorphism
$\Sigma_n : \mathfrak{L}_n\mathfrak{Z}/I \simeq_{C^\infty} \mathfrak{L}_{2n}\mathfrak{Q}$ on
integer winding-number sectors. -/
noncomputable def loopBlowUpSectorDiffeomorph (Q₀ : Set ℂ) (n : ℤ) :
    InvolutionQuotient (FreeLoopSector (squaringDomain Q₀) n) ≃ᵈ
      FreeLoopSector (puncturedDomain Q₀) (2 * n) where
  toEquiv := Equiv.ofBijective (loopBlowUpSectorQuotMap Q₀ n)
    (bijective_loopBlowUpSectorQuotMap Q₀ n)
  dSmooth_toFun := by
    exact ((dSmooth_loopBlowUp.comp TauCeti.Diffeology.dSmooth_subtype_val).subtype_mk
      _).quotient_lift _
  dSmooth_invFun := by
    set eqv := Equiv.ofBijective (loopBlowUpSectorQuotMap Q₀ n)
      (bijective_loopBlowUpSectorQuotMap Q₀ n)
    intro k p hp
    obtain ⟨hW_cd, hW_ne, hW_per, hW_wind⟩ := reparamPlotFamily_props hp
    rw [TauCeti.Diffeology.isPlot_quotient_iff, TauCeti.Diffeology.locallyLifts_iff]
    intro u₀ _
    let lift : EuclideanSpace ℝ (Fin k) → FreeLoopSector (squaringDomain Q₀) n := fun u ↦
      let hz_cd := contDiff_slice_paramSqrtLift hW_cd hW_ne u₀ u
      let hz_even := periodic_paramSqrtLift_of_even hW_cd hW_per hW_ne u₀ u (hW_wind u)
      let hz_mem : ∀ τ, paramSqrtLift (reparamPlotFamily p) u₀ u τ ∈ squaringDomain Q₀ :=
        fun τ ↦ by
          rw [mem_squaringDomain_iff_puncturedDomain, sq_paramSqrtLift hW_cd hW_ne u₀ u τ]
          exact (p u).1.periodicLift_mem _
      ⟨FreeLoop.ofPeriodic (paramSqrtLift (reparamPlotFamily p) u₀ u) hz_cd hz_even.1 hz_mem, by
        rw [loopWindingNumber_def, FreeLoop.periodicLift_ofPeriodic]; exact hz_even.2⟩
    refine ⟨paramSlitNhd (reparamPlotFamily p) u₀, isOpen_paramSlitNhd hW_cd u₀,
      mem_paramSlitNhd_self hW_ne u₀, subset_univ _, lift, ?_, fun u _ ↦ ?_⟩
    · rw [TauCeti.Diffeology.isPlotOn_iff]
      intro m f hfV hf
      rw [isPlot_freeLoopSector_iff]
      exact contDiff_comp_paramSqrtLift hW_cd hW_ne u₀ hfV hf
    · change Quotient.mk (involutionSetoid _) (lift u) = eqv.symm (p u)
      apply eqv.injective
      rw [eqv.apply_symm_apply]
      have hrec := blownUpCurve_eq_of_sq_eq_comp_invNormReparamInvLift
        (p u).1.contDiff_periodicLift (p u).1.periodic_periodicLift
        (fun t ↦ (mem_puncturedDomain_iff.mp ((p u).1.periodicLift_mem t)).2)
        (lift u).1.contDiff_periodicLift fun τ ↦ by
          rw [FreeLoop.periodicLift_ofPeriodic]; exact sq_paramSqrtLift hW_cd hW_ne u₀ u τ
      refine Subtype.ext ?_
      ext t; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; exact congrFun hrec.2.2.2 s

@[simp]
theorem loopBlowUpSectorDiffeomorph_mk_apply (Q₀ : Set ℂ) (n : ℤ)
    (z : FreeLoopSector (squaringDomain Q₀) n) :
    loopBlowUpSectorDiffeomorph Q₀ n (Quotient.mk (involutionSetoid _) z) =
      loopBlowUpSector Q₀ n z := by rfl

/-- Induced loop-space diffeomorphism
$\Sigma_{n + 1/2} : \mathfrak{L}_{n + 1/2}\mathfrak{Z}/I \simeq_{C^\infty}
\mathfrak{L}_{2n + 1}\mathfrak{Q}$ on half-integer winding-number sectors. -/
noncomputable def twistedLoopBlowUpSectorDiffeomorph (Q₀ : Set ℂ) (n : ℤ) :
    InvolutionQuotient (TwistedLoopHalfIntSector (squaringDomain Q₀) n) ≃ᵈ
      FreeLoopSector (puncturedDomain Q₀) (2 * n + 1) where
  toEquiv := Equiv.ofBijective (twistedLoopBlowUpSectorQuotMap Q₀ n)
    (bijective_twistedLoopBlowUpSectorQuotMap Q₀ n)
  dSmooth_toFun := by
    exact ((dSmooth_twistedLoopBlowUp.comp TauCeti.Diffeology.dSmooth_subtype_val).subtype_mk
      _).quotient_lift _
  dSmooth_invFun := by
    set eqv := Equiv.ofBijective (twistedLoopBlowUpSectorQuotMap Q₀ n)
      (bijective_twistedLoopBlowUpSectorQuotMap Q₀ n)
    intro k p hp
    obtain ⟨hW_cd, hW_ne, hW_per, hW_wind⟩ := reparamPlotFamily_props hp
    rw [TauCeti.Diffeology.isPlot_quotient_iff, TauCeti.Diffeology.locallyLifts_iff]
    intro u₀ _
    let lift : EuclideanSpace ℝ (Fin k) → TwistedLoopHalfIntSector (squaringDomain Q₀) n :=
      fun u ↦
        let hz_cd := contDiff_slice_paramSqrtLift hW_cd hW_ne u₀ u
        let hz_odd := antiperiodic_paramSqrtLift_of_odd hW_cd hW_per hW_ne u₀ u (hW_wind u)
        let hz_mem : ∀ τ, paramSqrtLift (reparamPlotFamily p) u₀ u τ ∈ squaringDomain Q₀ :=
          fun τ ↦ by
            rw [mem_squaringDomain_iff_puncturedDomain, sq_paramSqrtLift hW_cd hW_ne u₀ u τ]
            exact (p u).1.periodicLift_mem _
        ⟨⟨paramSqrtLift (reparamPlotFamily p) u₀ u, hz_cd, hz_odd.1, hz_mem⟩, by
          rw [loopWindingNumber_def, periodicLift_twistedDoubling]; exact hz_odd.2⟩
    refine ⟨paramSlitNhd (reparamPlotFamily p) u₀, isOpen_paramSlitNhd hW_cd u₀,
      mem_paramSlitNhd_self hW_ne u₀, subset_univ _, lift, ?_, fun u _ ↦ ?_⟩
    · rw [TauCeti.Diffeology.isPlotOn_iff]
      intro m f hfV hf
      rw [isPlot_twistedLoopHalfIntSector_iff]
      exact contDiff_comp_paramSqrtLift hW_cd hW_ne u₀ hfV hf
    · change Quotient.mk (involutionSetoid _) (lift u) = eqv.symm (p u)
      apply eqv.injective
      rw [eqv.apply_symm_apply]
      have hrec := blownUpCurve_eq_of_sq_eq_comp_invNormReparamInvLift
        (p u).1.contDiff_periodicLift (p u).1.periodic_periodicLift
        (fun t ↦ (mem_puncturedDomain_iff.mp ((p u).1.periodicLift_mem t)).2)
        (lift u).1.contDiff_toFun fun τ ↦ sq_paramSqrtLift hW_cd hW_ne u₀ u τ
      refine Subtype.ext ?_
      ext t; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; exact congrFun hrec.2.2.2 s

@[simp]
theorem twistedLoopBlowUpSectorDiffeomorph_mk_apply (Q₀ : Set ℂ) (n : ℤ)
    (z : TwistedLoopHalfIntSector (squaringDomain Q₀) n) :
    twistedLoopBlowUpSectorDiffeomorph Q₀ n (Quotient.mk (involutionSetoid _) z) =
      twistedLoopBlowUpSector Q₀ n z := by rfl

/-! ### 5. Combined Global Regular Blow-Up Bijection Across All Winding Sectors -/

/-- The combined regular blow-up map
$(\mathfrak{LZ}/I) \oplus (\mathfrak{L}_-\mathfrak{Z}/I) \to \mathfrak{LQ}$ across all even and
odd winding-number sectors. -/
noncomputable def combinedRegularBlowUpMap (Q₀ : Set ℂ) :
    InvolutionQuotient (FreeLoop (squaringDomain Q₀)) ⊕
      InvolutionQuotient (TwistedLoop (squaringDomain Q₀)) →
      FreeLoop (puncturedDomain Q₀) :=
  Sum.elim
    (Quotient.lift (s := involutionSetoid _) loopBlowUp fun a b hab ↦ by
      rcases hab with rfl | rfl
      · rfl
      · exact loopBlowUp_neg b)
    (Quotient.lift (s := involutionSetoid _) twistedLoopBlowUp fun a b hab ↦ by
      rcases hab with rfl | rfl
      · rfl
      · exact twistedLoopBlowUp_neg b)

/-- Defining formula for `combinedRegularBlowUpMap` on untwisted equivalence classes. -/
@[simp]
theorem combinedRegularBlowUpMap_inl_mk (Q₀ : Set ℂ) (z : FreeLoop (squaringDomain Q₀)) :
    combinedRegularBlowUpMap Q₀ (Sum.inl (Quotient.mk (involutionSetoid _) z)) =
      loopBlowUp z := by rfl

/-- Defining formula for `combinedRegularBlowUpMap` on twisted equivalence classes. -/
@[simp]
theorem combinedRegularBlowUpMap_inr_mk (Q₀ : Set ℂ) (z : TwistedLoop (squaringDomain Q₀)) :
    combinedRegularBlowUpMap Q₀ (Sum.inr (Quotient.mk (involutionSetoid _) z)) =
      twistedLoopBlowUp z := by rfl

private lemma bijective_combinedRegularBlowUpMap (Q₀ : Set ℂ) :
    Bijective (combinedRegularBlowUpMap Q₀) := by
  constructor
  · rintro (q₁ | q₁) (q₂ | q₂) hq
    · refine congrArg Sum.inl (Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq)
      exact quotient_mk_involutionSetoid_eq_iff.mpr (eq_or_eq_neg_freeLoop_of_loopBlowUp_eq hz)
    · refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
      have hw := congrArg loopWindingNumber hz
      simp only [combinedRegularBlowUpMap_inl_mk, combinedRegularBlowUpMap_inr_mk,
        loopWindingNumber_loopBlowUp, loopWindingNumber_twistedLoopBlowUp] at hw
      obtain ⟨k, hk⟩ := odd_loopWindingNumber_twistedDoubling (zero_notMem_squaringDomain Q₀) z₂
      omega
    · refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
      have hw := congrArg loopWindingNumber hz
      simp only [combinedRegularBlowUpMap_inl_mk, combinedRegularBlowUpMap_inr_mk,
        loopWindingNumber_loopBlowUp, loopWindingNumber_twistedLoopBlowUp] at hw
      obtain ⟨k, hk⟩ := odd_loopWindingNumber_twistedDoubling (zero_notMem_squaringDomain Q₀) z₁
      omega
    · refine congrArg Sum.inr (Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq)
      exact quotient_mk_involutionSetoid_eq_iff.mpr
        (eq_or_eq_neg_twistedLoop_of_twistedLoopBlowUp_eq hz)
  · intro q
    rcases Int.even_or_odd (loopWindingNumber q) with ⟨n, hn⟩ | ⟨n, hn⟩
    · obtain ⟨qz, hqz⟩ := EquivLike.surjective (loopBlowUpSectorDiffeomorph Q₀ n) ⟨q, by omega⟩
      exact Quotient.inductionOn qz (fun z hz ↦
        ⟨Sum.inl (Quotient.mk (involutionSetoid _) z.1), congrArg Subtype.val hz⟩) hqz
    · obtain ⟨qz, hqz⟩ := EquivLike.surjective (twistedLoopBlowUpSectorDiffeomorph Q₀ n) ⟨q, hn⟩
      exact Quotient.inductionOn qz (fun z hz ↦
        ⟨Sum.inr (Quotient.mk (involutionSetoid _) z.1), congrArg Subtype.val hz⟩) hqz

/-- Global regular blow-up bijection
$(\mathfrak{LZ}/I) \oplus (\mathfrak{L}_-\mathfrak{Z}/I) \simeq \mathfrak{LQ}$ combining the even
and odd winding-number correspondences. -/
noncomputable def combinedRegularBlowUpEquiv (Q₀ : Set ℂ) :
    InvolutionQuotient (FreeLoop (squaringDomain Q₀)) ⊕
      InvolutionQuotient (TwistedLoop (squaringDomain Q₀)) ≃
      FreeLoop (puncturedDomain Q₀) :=
  Equiv.ofBijective (combinedRegularBlowUpMap Q₀) (bijective_combinedRegularBlowUpMap Q₀)

@[simp]
theorem combinedRegularBlowUpEquiv_inl_mk (Q₀ : Set ℂ) (z : FreeLoop (squaringDomain Q₀)) :
    combinedRegularBlowUpEquiv Q₀ (Sum.inl (Quotient.mk (involutionSetoid _) z)) =
      loopBlowUp z := by rfl

@[simp]
theorem combinedRegularBlowUpEquiv_inr_mk (Q₀ : Set ℂ) (z : TwistedLoop (squaringDomain Q₀)) :
    combinedRegularBlowUpEquiv Q₀ (Sum.inr (Quotient.mk (involutionSetoid _) z)) =
      twistedLoopBlowUp z := by rfl

/-! ### 6. Sector Non-Vacuity Across All Integer and Half-Integer Winding Numbers -/

/-- Every integer winding sector $\mathfrak{L}_n\mathfrak{Z}$ and every half-integer winding
sector $\mathfrak{L}_{n + 1/2}\mathfrak{Z}$ is nonempty whenever $\mathfrak{Q}_0$ contains a
circle $\{w \in \mathbb{C} : |w| = r^2\}$ of positive radius $r > 0$. -/
theorem nonempty_sectors_of_circle_subset {Q₀ : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hcircle : ∀ w : ℂ, ‖w‖ = r ^ 2 → w ∈ Q₀) (n : ℤ) :
    Nonempty (FreeLoopSector (squaringDomain Q₀) n) ∧
      Nonempty (TwistedLoopHalfIntSector (squaringDomain Q₀) n) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hharmonic (m : ℤ) :
      let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * t)
      ContDiff ℝ ∞ γ ∧ Periodic γ 1 ∧ (∀ t, γ t ∈ squaringDomain Q₀) ∧
        curveWindingInt γ = m := by
    dsimp only
    let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * t)
    have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
    have hγ_per : Periodic γ 1 := fun t ↦ by
      simp only [γ, Complex.ofReal_add, Complex.ofReal_one]
      rw [show 2 * Real.pi * Complex.I * (m : ℂ) * ((t : ℂ) + 1) =
        2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩, mul_one]
    have hγ_ne : ∀ t, γ t ≠ 0 := fun t ↦ mul_ne_zero hr_ne (Complex.exp_ne_zero _)
    have hγ_mem : ∀ t, γ t ∈ squaringDomain Q₀ := fun t ↦ by
      refine mem_squaringDomain_iff.mpr ⟨hcircle _ ?_, hγ_ne t⟩
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show 2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) =
          ((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hexp, mul_one]
    refine ⟨hγ_cd, hγ_per, hγ_mem, (eq_curveWindingInt_of_integral hγ_cd hγ_per hγ_ne ?_).symm⟩
    have hquot : (fun t : ℝ ↦ deriv γ t / γ t) = fun _ ↦ 2 * Real.pi * Complex.I * (m : ℂ) := by
      ext t
      have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))
          (2 * Real.pi * Complex.I * (m : ℂ)) t := by
        simpa [Complex.real_smul, mul_one] using
          (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul
            (2 * Real.pi * Complex.I * (m : ℂ))
      have hd_γ : HasDerivAt γ (2 * Real.pi * Complex.I * (m : ℂ) * γ t) t :=
        (hd_lin.cexp.const_mul (r : ℂ)).congr_deriv (by simp only [γ]; ring)
      rw [hd_γ.deriv, mul_div_cancel_right₀ _ (hγ_ne t)]
    rw [hquot, intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨?_, ?_⟩
  · obtain ⟨hcd, hper, hmem, hwind⟩ := hharmonic n
    exact ⟨⟨FreeLoop.ofPeriodic _ hcd hper hmem, by
      rw [loopWindingNumber_def, FreeLoop.periodicLift_ofPeriodic, hwind]⟩⟩
  · let η : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (Real.pi * Complex.I * (2 * n + 1 : ℂ) * t)
    have hη_cd : ContDiff ℝ ∞ η := contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
    have hη_anti : Antiperiodic η 1 := fun t ↦ by
      simp only [η, Complex.ofReal_add, Complex.ofReal_one]
      rw [show Real.pi * Complex.I * (2 * (n : ℂ) + 1) * ((t : ℂ) + 1) =
        (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * (t : ℂ) +
          (n : ℂ) * (2 * Real.pi * Complex.I)) + Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one, Complex.exp_add,
        Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩, mul_one, mul_neg]
    have hη_mem : ∀ t, η t ∈ squaringDomain Q₀ := fun t ↦ by
      refine mem_squaringDomain_iff.mpr ⟨hcircle _ ?_, mul_ne_zero hr_ne (Complex.exp_ne_zero _)⟩
      have hexp : ‖Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * (t : ℂ))‖ = 1 := by
        rw [show Real.pi * Complex.I * (2 * (n : ℂ) + 1) * (t : ℂ) =
          ((Real.pi * (2 * (n : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hexp, mul_one]
    obtain ⟨_, _, _, hwind_odd⟩ := hharmonic (2 * n + 1)
    have hΔ_eq : (fun t : ℝ ↦ η (2 * t)) =
        fun t : ℝ ↦ (r : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 * n + 1 : ℤ) : ℂ) * (t : ℂ)) := by
      ext t; simp only [η, Complex.ofReal_mul, Complex.ofReal_ofNat]; push_cast; congr 2; ring
    exact ⟨⟨⟨η, hη_cd, hη_anti, hη_mem⟩, by
      rw [loopWindingNumber_def, periodicLift_twistedDoubling]
      change curveWindingInt (fun t ↦ η (2 * t)) = 2 * n + 1; rwa [hΔ_eq]⟩⟩

end Papers.arxiv_2503_09209
