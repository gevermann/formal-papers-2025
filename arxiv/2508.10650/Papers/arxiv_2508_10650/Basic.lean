module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.FixedPoints
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Transfinite Phi-Iteration and Structured State Spaces

Foundational definitions for the transfinite $\Phi$-process on structured state spaces from
Section 1 of Alpay and Kilictas (*The $\Phi$-Process: Operator-Algebraic Embeddings of
Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion*,
`arXiv:2508.10650`).

## Main declarations

- `Papers.arxiv_2508_10650.ordinalOrderIter`: transfinite ordinal iteration $\Phi^{(\alpha)}(x)$
  on a complete lattice using `Ordinal.limitRecOn` and `⨆` at limit ordinals.
- `Papers.arxiv_2508_10650.ordinalOrderIter_mono_of_le_apply`: ordinal monotonicity for monotone
  operators satisfying $x \le \Phi(x)$.
- `Papers.arxiv_2508_10650.exists_ordinalOrderIter_eq_add_one`: Hartogs-cardinality stabilization
  before `(Order.succ (Cardinal.mk α)).ord`.
- `Papers.arxiv_2508_10650.phiOrderStage`, `Papers.arxiv_2508_10650.phiOrderLimit`: first
  ordinal fixed-point stage and canonical limit $\Phi^{(\infty)}(x)$.
- `Papers.arxiv_2508_10650.phiOrderLimit_eq_closureFixedPoint`,
  `Papers.arxiv_2508_10650.phiOrderLimit_bot_eq_lfp`,
  `Papers.arxiv_2508_10650.phiOrderStage_le_omega0`: identification with Knaster–Tarski closure
  fixed points and $\omega$-bound under $\omega$-Scott continuity.
- `Papers.arxiv_2508_10650.HasOmegaLimit`, `Papers.arxiv_2508_10650.omegaLimit`: stage-$\omega$
  limit in metric, Hilbert, and general Hausdorff topological state spaces.

## Source correspondence

- `\label{ax:spaces}`: structured state spaces realized directly on canonical complete lattices,
  complete metric spaces, Hilbert and uniformly convex Banach spaces, and `ClosedSubmodule`
  orthomodular lattices (`axiom1_stateSpaces_inhabited`).
- `\label{def:phi}`: `ordinalOrderIter`, `phiOrderStage`, `phiOrderLimit`, `HasOmegaLimit`,
  `omegaLimit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section OrdinalIteration

open Order

universe u

variable {α : Type u} [CompleteLattice α]

/-- Transfinite ordinal iteration $\Phi^{(\alpha)}(x)$ on a complete lattice, defined by
$\Phi^{(0)}(x) = x$, $\Phi^{(\alpha+1)}(x) = \Phi(\Phi^{(\alpha)}(x))$, and
$\Phi^{(\mu)}(x) = \sup_{\gamma < \mu} \Phi^{(\gamma)}(x)$ at limit ordinals. -/
noncomputable def ordinalOrderIter (Φ : α → α) (x : α) (β : Ordinal.{u}) : α :=
  Ordinal.limitRecOn β x (fun _ prev ↦ Φ prev)
    fun o _ f ↦ ⨆ γ : Set.Iio o, f γ.1 γ.2

/-- Explicit unfolding lemma for `ordinalOrderIter`. -/
theorem ordinalOrderIter_def (Φ : α → α) (x : α) (β : Ordinal.{u}) :
    ordinalOrderIter Φ x β =
      Ordinal.limitRecOn β x (fun _ prev ↦ Φ prev)
        fun o _ f ↦ ⨆ γ : Set.Iio o, f γ.1 γ.2 :=
  rfl

@[simp, grind =]
lemma ordinalOrderIter_zero (Φ : α → α) (x : α) : ordinalOrderIter Φ x 0 = x := by
  rw [ordinalOrderIter_def, Ordinal.limitRecOn_zero]

@[simp, grind =]
lemma ordinalOrderIter_add_one (Φ : α → α) (x : α) (β : Ordinal.{u}) :
    ordinalOrderIter Φ x (β + 1) = Φ (ordinalOrderIter Φ x β) := by
  rw [ordinalOrderIter_def, Ordinal.limitRecOn_add_one]
  rfl

lemma ordinalOrderIter_limit (Φ : α → α) (x : α) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    ordinalOrderIter Φ x o = ⨆ γ : Set.Iio o, ordinalOrderIter Φ x γ.1 := by
  rw [ordinalOrderIter_def, Ordinal.limitRecOn_limit _ _ _ _ ho]
  rfl

@[simp]
lemma ordinalOrderIter_natCast (Φ : α → α) (x : α) (n : ℕ) :
    ordinalOrderIter Φ x n = Φ^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ordinalOrderIter_add_one, ih, Function.iterate_succ_apply']

lemma ordinalOrderIter_omega0 (Φ : α → α) (x : α) :
    ordinalOrderIter Φ x Ordinal.omega0.{u} = ⨆ n : ℕ, Φ^[n] x := by
  rw [ordinalOrderIter_limit Φ x Ordinal.isSuccLimit_omega0]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨γ, hγ⟩ ↦ ?_
    rw [Set.mem_Iio, Ordinal.lt_omega0] at hγ
    obtain ⟨n, rfl⟩ := hγ
    rw [ordinalOrderIter_natCast]
    exact le_iSup (fun m : ℕ ↦ Φ^[m] x) n
  · refine iSup_le fun n ↦ ?_
    rw [← ordinalOrderIter_natCast Φ x n]
    exact le_iSup (fun γ : Set.Iio Ordinal.omega0.{u} ↦ ordinalOrderIter Φ x γ.1)
      ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩⟩

private lemma ordinalOrderIter_step_and_mono {Φ : α → α} (hΦ : Monotone Φ) {x : α}
    (hx : x ≤ Φ x) (γ : Ordinal.{u}) :
    (∀ β ≤ γ, ordinalOrderIter Φ x β ≤ ordinalOrderIter Φ x γ) ∧
      ordinalOrderIter Φ x γ ≤ Φ (ordinalOrderIter Φ x γ) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    refine ⟨fun β hβ ↦ ?_, by simpa⟩
    rw [nonpos_iff_eq_zero.mp hβ]
  | add_one δ ih =>
    have hstep : ordinalOrderIter Φ x δ ≤ ordinalOrderIter Φ x (δ + 1) := by
      simpa [ordinalOrderIter_add_one] using ih.2
    refine ⟨fun β hβ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hβ with rfl | hlt
      · exact le_rfl
      · exact (ih.1 β (Order.lt_add_one_iff.mp hlt)).trans hstep
    · rw [ordinalOrderIter_add_one]
      exact hΦ ih.2
  | limit o ho ih =>
    have hmono_lt : ∀ β < o,
        ordinalOrderIter Φ x β ≤ ordinalOrderIter Φ x o := fun β hβ ↦ by
      rw [ordinalOrderIter_limit Φ x ho]
      exact le_iSup (fun γ : Set.Iio o ↦ ordinalOrderIter Φ x γ.1) ⟨β, hβ⟩
    refine ⟨fun β hβ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hβ with rfl | hlt
      · exact le_rfl
      · exact hmono_lt β hlt
    · rw [ordinalOrderIter_limit Φ x ho]
      refine iSup_le fun ⟨γ, hγ⟩ ↦ ?_
      have h1 : ordinalOrderIter Φ x γ ≤ Φ (ordinalOrderIter Φ x γ) := (ih γ hγ).2
      have h2 : Φ (ordinalOrderIter Φ x γ) ≤
          Φ (⨆ δ : Set.Iio o, ordinalOrderIter Φ x δ.1) := by
        refine hΦ ?_
        exact le_iSup (fun δ : Set.Iio o ↦ ordinalOrderIter Φ x δ.1) ⟨γ, hγ⟩
      exact h1.trans h2

/-- Ordinal monotonicity of $\Phi^{(\beta)}(x)$ whenever $\Phi$ is monotone and $x \le \Phi(x)$. -/
theorem ordinalOrderIter_mono_of_le_apply {Φ : α → α} (hΦ : Monotone Φ) {x : α} (hx : x ≤ Φ x) :
    Monotone (ordinalOrderIter Φ x) :=
  fun _ _ hβγ ↦ (ordinalOrderIter_step_and_mono hΦ hx _).1 _ hβγ

/-- Each stage satisfies $\Phi^{(\beta)}(x) \le \Phi^{(\beta+1)}(x)$ when $\Phi$ is monotone and
$x \le \Phi(x)$. -/
theorem ordinalOrderIter_le_add_one {Φ : α → α} (hΦ : Monotone Φ) {x : α} (hx : x ≤ Φ x)
    (β : Ordinal.{u}) :
    ordinalOrderIter Φ x β ≤ ordinalOrderIter Φ x (β + 1) := by
  simpa [ordinalOrderIter_add_one] using (ordinalOrderIter_step_and_mono hΦ hx β).2

/-- Every ordinal iterate of a monotone operator with $x \le \Phi(x)$ is bounded above by every
prefixed point $t \ge x$. -/
theorem ordinalOrderIter_le_of_prefixed {Φ : α → α} (hΦ : Monotone Φ) {x t : α}
    (hxt : x ≤ t) (ht : Φ t ≤ t) (β : Ordinal.{u}) :
    ordinalOrderIter Φ x β ≤ t := by
  induction β using Ordinal.limitRecOn with
  | zero => simpa
  | add_one δ ih =>
    rw [ordinalOrderIter_add_one]
    exact (hΦ ih).trans ht
  | limit o ho ih =>
    rw [ordinalOrderIter_limit Φ x ho]
    exact iSup_le fun ⟨γ, hγ⟩ ↦ ih γ hγ

/-- Hartogs stabilization: for a monotone operator $\Phi : \alpha \to \alpha$ with $x \le \Phi(x)$,
the transfinite chain stabilizes strictly before `(Order.succ (Cardinal.mk α)).ord`. -/
theorem exists_ordinalOrderIter_eq_add_one {Φ : α → α} (hΦ : Monotone Φ) {x : α}
    (hx : x ≤ Φ x) :
    ∃ β < (Order.succ (Cardinal.mk α)).ord,
      ordinalOrderIter Φ x β = ordinalOrderIter Φ x (β + 1) := by
  by_contra h
  push Not at h
  have hstrict :
      ∀ {β γ : Ordinal.{u}}, β < γ → γ < (Order.succ (Cardinal.mk α)).ord →
        ordinalOrderIter Φ x β < ordinalOrderIter Φ x γ := by
    intro β γ hβγ hγ
    have hlt1 : ordinalOrderIter Φ x β < ordinalOrderIter Φ x (β + 1) :=
      lt_of_le_of_ne (ordinalOrderIter_le_add_one hΦ hx β) (h β (hβγ.trans hγ))
    exact lt_of_lt_of_le hlt1
      (ordinalOrderIter_mono_of_le_apply hΦ hx (Order.add_one_le_iff.mpr hβγ))
  let f : Set.Iio (Order.succ (Cardinal.mk α)).ord → α := fun β ↦ ordinalOrderIter Φ x β.1
  have hinj : Function.Injective f := by
    rintro ⟨β, hβ⟩ ⟨γ, hγ⟩ heq
    rcases lt_trichotomy β γ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hstrict hlt hγ))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hstrict hgt hβ))
  have hcard := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_lift] at hcard
  have hle : Order.succ (Cardinal.mk α) ≤ Cardinal.mk α := Cardinal.lift_le.mp hcard
  exact (not_le_of_gt (Order.lt_succ (Cardinal.mk α))) hle

/-- First ordinal stage $\alpha$ at which the transfinite order iteration satisfies
$\Phi^{(\alpha)}(x) = \Phi^{(\alpha+1)}(x)$. -/
noncomputable def phiOrderStage (Φ : α → α) (x : α) : Ordinal.{u} :=
  sInf {β : Ordinal.{u} | ordinalOrderIter Φ x β = ordinalOrderIter Φ x (β + 1)}

/-- Explicit unfolding lemma for `phiOrderStage`. -/
theorem phiOrderStage_def (Φ : α → α) (x : α) :
    phiOrderStage Φ x =
      sInf {β : Ordinal.{u} | ordinalOrderIter Φ x β = ordinalOrderIter Φ x (β + 1)} :=
  rfl

/-- Terminal state $\Phi^{(\infty)}(x) := \Phi^{(\alpha^\star)}(x)$ at the first stabilization
stage $\alpha^\star = \mathrm{phiOrderStage}(\Phi, x)$. -/
noncomputable def phiOrderLimit (Φ : α → α) (x : α) : α :=
  ordinalOrderIter Φ x (phiOrderStage Φ x)

/-- Explicit unfolding lemma for `phiOrderLimit`. -/
theorem phiOrderLimit_def (Φ : α → α) (x : α) :
    phiOrderLimit Φ x = ordinalOrderIter Φ x (phiOrderStage Φ x) :=
  rfl

lemma phiOrderStage_lt_succ_ord {Φ : α → α} (hΦ : Monotone Φ) {x : α} (hx : x ≤ Φ x) :
    phiOrderStage Φ x < (Order.succ (Cardinal.mk α)).ord := by
  obtain ⟨β, hβlt, hβeq⟩ := exists_ordinalOrderIter_eq_add_one hΦ hx
  exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) hβeq) hβlt

/-- The first stabilization stage `phiOrderStage Φ x` is indeed a fixed stage:
$\Phi^{(\alpha^\star)}(x) = \Phi^{(\alpha^\star + 1)}(x)$. -/
theorem ordinalOrderIter_phiOrderStage_eq_add_one {Φ : α → α} (hΦ : Monotone Φ) {x : α}
    (hx : x ≤ Φ x) :
    ordinalOrderIter Φ x (phiOrderStage Φ x) =
      ordinalOrderIter Φ x (phiOrderStage Φ x + 1) := by
  obtain ⟨β, _, hβeq⟩ := exists_ordinalOrderIter_eq_add_one hΦ hx
  exact csInf_mem (s := {γ | ordinalOrderIter Φ x γ = ordinalOrderIter Φ x (γ + 1)})
    ⟨β, hβeq⟩

/-- Minimality of `phiOrderStage Φ x`: no strictly earlier stage stabilizes. -/
theorem ordinalOrderIter_lt_add_one_of_lt_phiOrderStage {Φ : α → α} (hΦ : Monotone Φ) {x : α}
    (hx : x ≤ Φ x) {γ : Ordinal.{u}} (hγ : γ < phiOrderStage Φ x) :
    ordinalOrderIter Φ x γ < ordinalOrderIter Φ x (γ + 1) := by
  refine lt_of_le_of_ne (ordinalOrderIter_le_add_one hΦ hx γ) fun heq ↦ ?_
  exact not_le_of_gt hγ (csInf_le (OrderBot.bddBelow _) heq)

/-- Fixed-point equation $\Phi(\Phi^{(\infty)}(x)) = \Phi^{(\infty)}(x)$. -/
theorem map_phiOrderLimit {Φ : α → α} (hΦ : Monotone Φ) {x : α} (hx : x ≤ Φ x) :
    Φ (phiOrderLimit Φ x) = phiOrderLimit Φ x := by
  rw [phiOrderLimit_def, ← ordinalOrderIter_add_one Φ x (phiOrderStage Φ x)]
  exact (ordinalOrderIter_phiOrderStage_eq_add_one hΦ hx).symm

/-- Every stage beyond `phiOrderStage Φ x` stays constant at `phiOrderLimit Φ x`. -/
theorem ordinalOrderIter_eq_phiOrderLimit_of_le {Φ : α → α} (hΦ : Monotone Φ) {x : α}
    (hx : x ≤ Φ x) {β : Ordinal.{u}} (hβ : phiOrderStage Φ x ≤ β) :
    ordinalOrderIter Φ x β = phiOrderLimit Φ x := by
  have hle1 : phiOrderLimit Φ x ≤ ordinalOrderIter Φ x β :=
    ordinalOrderIter_mono_of_le_apply hΦ hx hβ
  have hx_lim : x ≤ phiOrderLimit Φ x := by
    rw [phiOrderLimit_def]
    nth_rw 1 [← ordinalOrderIter_zero Φ x]
    exact ordinalOrderIter_mono_of_le_apply hΦ hx zero_le
  have hle2 : ordinalOrderIter Φ x β ≤ phiOrderLimit Φ x :=
    ordinalOrderIter_le_of_prefixed hΦ hx_lim (map_phiOrderLimit hΦ hx).le β
  exact le_antisymm hle2 hle1

/-- Identification of the transfinite stabilization limit $\Phi^{(\infty)}(x)$ with the
Knaster–Tarski closure fixed point `Order.closureFixedPoint Φ x` (the least fixed point of $\Phi$
above $x$). -/
theorem phiOrderLimit_eq_closureFixedPoint {Φ : α → α} (hΦ : Monotone Φ) {x : α} (hx : x ≤ Φ x) :
    phiOrderLimit Φ x = closureFixedPoint Φ x := by
  refine le_antisymm ?_ ?_
  · rw [phiOrderLimit_def]
    exact le_closureFixedPoint_iff.mpr fun t hxt ht ↦
      ordinalOrderIter_le_of_prefixed hΦ hxt ht (phiOrderStage Φ x)
  · refine closureFixedPoint_le ?_ (map_phiOrderLimit hΦ hx).le
    rw [phiOrderLimit_def]
    nth_rw 1 [← ordinalOrderIter_zero Φ x]
    exact ordinalOrderIter_mono_of_le_apply hΦ hx zero_le

/-- When $x = \bot$, `phiOrderLimit Φ ⊥` coincides with `OrderHom.lfp ⟨Φ, hΦ⟩`. -/
theorem phiOrderLimit_bot_eq_lfp {Φ : α → α} (hΦ : Monotone Φ) :
    phiOrderLimit Φ ⊥ = (OrderHom.mk Φ hΦ).lfp := by
  rw [phiOrderLimit_eq_closureFixedPoint hΦ bot_le]
  have hpref : Φ (closureFixedPoint Φ ⊥) ≤ closureFixedPoint Φ ⊥ :=
    le_closureFixedPoint_iff.mpr fun t _ ht ↦ (hΦ (closureFixedPoint_le bot_le ht)).trans ht
  exact le_antisymm (closureFixedPoint_le bot_le (OrderHom.mk Φ hΦ).map_lfp.le)
    ((OrderHom.mk Φ hΦ).lfp_le hpref)

/-- For an inflationary monotone operator $\Phi$, `phiOrderLimit Φ x` equals
`(hΦ.toOrderHom).nextFixed x (hΦ.le_apply x)` for every $x \in \alpha$. -/
theorem phiOrderLimit_eq_nextFixed {Φ : α → α} (hΦ : IsInflationaryOperator Φ) (x : α) :
    phiOrderLimit Φ x = hΦ.toOrderHom.nextFixed x (hΦ.le_apply x) := by
  rw [phiOrderLimit_eq_closureFixedPoint hΦ.monotone (hΦ.le_apply x)]
  exact hΦ.closureFixedPoint_eq_nextFixed x

/-- Under $\omega$-Scott continuity, transfinite iteration from $x \le \Phi(x)$ stabilizes by
stage $\omega$. -/
theorem phiOrderStage_le_omega0 {Φ : α → α} (hΦ : OmegaCompletePartialOrder.ωScottContinuous Φ)
    {x : α} (hx : x ≤ Φ x) :
    phiOrderStage Φ x ≤ Ordinal.omega0.{u} := by
  refine csInf_le (OrderBot.bddBelow _) ?_
  change ordinalOrderIter Φ x Ordinal.omega0.{u} = ordinalOrderIter Φ x (Ordinal.omega0.{u} + 1)
  rw [ordinalOrderIter_add_one Φ x Ordinal.omega0.{u}, ordinalOrderIter_omega0]
  let c : OmegaCompletePartialOrder.Chain α :=
    ⟨fun n : ℕ ↦ Φ^[n] x, fun m n hmn ↦ by
      simpa only [ordinalOrderIter_natCast] using
        ordinalOrderIter_mono_of_le_apply hΦ.monotone hx (Nat.cast_le.mpr hmn)⟩
  have hc_sup : (⨆ n : ℕ, Φ^[n] x) = OmegaCompletePartialOrder.ωSup c :=
    (OmegaCompletePartialOrder.ωSup_eq_of_isLUB (c := c) isLUB_iSup).symm
  have hmap : Φ (⨆ n : ℕ, Φ^[n] x) = ⨆ n : ℕ, Φ (Φ^[n] x) := by
    rw [hc_sup, hΦ.map_ωSup c]
    exact (OmegaCompletePartialOrder.ωSup_eq_of_isLUB
      (c := c.map ⟨Φ, hΦ.monotone⟩) isLUB_iSup).symm
  rw [hmap]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ le_trans ?_ (le_iSup (fun m : ℕ ↦ Φ (Φ^[m] x)) n)
    rw [← Function.iterate_succ_apply' Φ n x]
    simpa only [← Nat.cast_succ, ordinalOrderIter_natCast] using
      ordinalOrderIter_le_add_one hΦ.monotone hx n
  · refine iSup_le fun n ↦ ?_
    rw [← Function.iterate_succ_apply' Φ n x]
    exact le_iSup (fun m : ℕ ↦ Φ^[m] x) (n + 1)

/-- Under $\omega$-Scott continuity, $\Phi^{(\infty)}(x) = \sup_{n \in \mathbb{N}} \Phi^n(x)$ for
every $x$ with $x \le \Phi(x)$. -/
theorem phiOrderLimit_eq_iSup_iterate {Φ : α → α}
    (hΦ : OmegaCompletePartialOrder.ωScottContinuous Φ) {x : α} (hx : x ≤ Φ x) :
    phiOrderLimit Φ x = ⨆ n : ℕ, Φ^[n] x := by
  rw [← ordinalOrderIter_omega0]
  exact (ordinalOrderIter_eq_phiOrderLimit_of_le hΦ.monotone hx
    (phiOrderStage_le_omega0 hΦ hx)).symm

end OrdinalIteration

section TopologicalOmegaLimit

open Filter
open scoped Topology

/-- Existence of a stage-$\omega$ limit $\lim_{n \to \infty} \Phi^n(x)$ in a topological state
space (covering metric spaces and Hilbert spaces under norm/strong convergence). -/
def HasOmegaLimit {X : Type*} [TopologicalSpace X] (Φ : X → X) (x : X) : Prop :=
  ∃ L : X, Tendsto (fun n : ℕ ↦ Φ^[n] x) atTop (𝓝 L)

theorem hasOmegaLimit_iff {X : Type*} [TopologicalSpace X] {Φ : X → X} {x : X} :
    HasOmegaLimit Φ x ↔ ∃ L : X, Tendsto (fun n : ℕ ↦ Φ^[n] x) atTop (𝓝 L) :=
  Iff.rfl

/-- Canonical stage-$\omega$ limit $\Phi^{(\omega)}(x) := \lim_{n \to \infty} \Phi^n(x)$ in a
topological space, returning $x$ when the orbit does not converge. -/
noncomputable def omegaLimit {X : Type*} [TopologicalSpace X] (Φ : X → X) (x : X) : X :=
  @dite _ (HasOmegaLimit Φ x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x)

theorem omegaLimit_def {X : Type*} [TopologicalSpace X] (Φ : X → X) (x : X) :
    omegaLimit Φ x =
      @dite _ (HasOmegaLimit Φ x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x) :=
  rfl

/-- Whenever $\Phi^n(x) \to L$ in a Hausdorff topological space, `omegaLimit Φ x = L`. -/
theorem omegaLimit_eq {X : Type*} [TopologicalSpace X] [T2Space X] {Φ : X → X} {x L : X}
    (hL : Tendsto (fun n : ℕ ↦ Φ^[n] x) atTop (𝓝 L)) :
    omegaLimit Φ x = L := by
  have hex : HasOmegaLimit Φ x := ⟨L, hL⟩
  rw [omegaLimit_def, dite_eq_left hex]
  exact tendsto_nhds_unique hex.choose_spec hL

/-- If $\Phi^n(x) \to L$ and $\Phi$ is continuous at $L$, then $\Phi^{(\omega)}(x)$ is a fixed
point of $\Phi$ (stabilization at stage $\omega$). -/
theorem isFixedPt_omegaLimit_of_continuousAt {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : X → X} {x L : X} (hL : Tendsto (fun n : ℕ ↦ Φ^[n] x) atTop (𝓝 L))
    (hcont : ContinuousAt Φ L) :
    Φ (omegaLimit Φ x) = omegaLimit Φ x := by
  rw [omegaLimit_eq hL]
  have h1 : Tendsto (fun n : ℕ ↦ Φ (Φ^[n] x)) atTop (𝓝 (Φ L)) := hcont.tendsto.comp hL
  have h2 : Tendsto (fun n : ℕ ↦ Φ^[n + 1] x) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  simp_rw [Function.iterate_succ_apply'] at h2
  exact tendsto_nhds_unique h1 h2

/-- Witness confirming that the four structured state-space classes (complete lattices,
complete metric spaces, Hilbert/uniformly convex Banach spaces, and orthomodular lattices of closed
Hilbert subspaces) are all concretely inhabited. -/
theorem axiom1_stateSpaces_inhabited :
    (∃ (_ : CompleteLattice (Set ℕ)), True) ∧
      (∃ (_ : MetricSpace ℝ) (_ : CompleteSpace ℝ), True) ∧
      (∃ (_ : InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 2)))
        (_ : UniformConvexSpace (EuclideanSpace ℂ (Fin 2)))
        (_ : CompleteSpace (EuclideanSpace ℂ (Fin 2))), True) ∧
      (∃ (_ : ComplOrthomodularLattice (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))), True) :=
  ⟨⟨inferInstance, trivial⟩,
    ⟨inferInstance, inferInstance, trivial⟩,
    ⟨inferInstance, inferInstance, inferInstance, trivial⟩,
    ⟨inferInstance, trivial⟩⟩

end TopologicalOmegaLimit

end Papers.arxiv_2508_10650
