module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Oprea, Alex Townsend, Yunan Yang,
   "The Distributional Koopman Operator for Random Dynamical Systems", arXiv:2504.11643,
   https://arxiv.org/abs/2504.11643, DOI: https://doi.org/10.1007/s00498-025-00423-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Random Dynamical Systems, Transfer Operators, and Koopman Operators

This module formalizes under standard Lean axioms the foundational structures for random
dynamical systems (RDSs), their Markovian independence hypothesis, the pushforward transfer
operator on probability measures, the Stochastic Koopman Operator (SKO), and the Distributional
Koopman Operator (DKO). Time is parameterized over a preordered commutative additive monoid `T`
with measurable structure, unifying continuous time (`T = ℝ`, `0 ≤ t`) and discrete time (`T = ℕ`).

## Main declarations

* `Papers.arxiv_2504_11643.RandomDynamicalSystem`, `skewProduct`, `ofDeterministic`, `ofIIDStep`,
  `uniformRandomWalkRDS`: RDS carrier, skew-product flow, and canonical Markov RDS constructions.
* `Papers.arxiv_2504_11643.IsMarkovRDS`, `measure_eq_zero_or_one_of_indepFun_id`,
  `not_indepFun_id_id_uniformIcc01`: Markov independence mixin and zero-one counterexample.
* `Papers.arxiv_2504_11643.RandomDynamicalSystem.transferOp`: transfer operator on
  `ProbabilityMeasure M`, test-function integrals, semigroup law, Dirac action, Giry measurability,
  and Feller continuity (`continuous_transferOp_of_ae_continuous`).
* `Papers.arxiv_2504_11643.IsBoundedMeasurable`, `BoundedMeasurableObs`,
  `RandomDynamicalSystem.sko`: bounded measurable observables, `Lp` projection, and SKO semigroup.
* `Papers.arxiv_2504_11643.DKOObservable`, `RandomDynamicalSystem.dkoRaw`,
  `RandomDynamicalSystem.dkoFeller`: raw and Feller Distributional Koopman Operators.

## Source correspondence

* Section 2.1: `RandomDynamicalSystem`, `skewProduct`,
  `IsMarkovRDS`, `ofIIDStep`.
* Section 2.2: `transferOp`,
  `integral_transferOp`, `integral_transferOp_of_hasCompactSupport`.
* Section 2.3: `IsBoundedMeasurable`,
  `BoundedMeasurableObs`, `sko`, `sko_add`.
* Section 3.1: `DKOObservable`, `dkoRaw`,
  `dkoFeller`, `dkoRaw_add`, `dkoFeller_add`.
* Appendix A: `transferOp_add`.

## Formalization Notes

* In Section 2.1 (line 229) and Appendix A (line 1187) of `arXiv:2504.11643`, the prose states
  that $\omega$ and $\theta_t \omega$ are independent under $p$. Taken literally as independence of
  $\mathrm{id}$ and $\theta_t$, this forces $p(A) \in \{0, 1\}$ for every measurable $A$
  (`measure_eq_zero_or_one_of_indepFun_id`) and fails on $[0, 1]$ with uniform Lebesgue measure
  (`not_indepFun_id_id_uniformIcc01`). The Markovian condition used in Appendix A is independence
  of $\theta_s$ and $\omega \mapsto \Phi_s(\omega, x)$ for each $x \in M$ (`IsMarkovRDS`).
-/

public section

open MeasureTheory Filter Set Topology ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_2504_11643

/-! ### Random dynamical systems and skew-product flows -/

/-- A random dynamical system over time monoid `T`, probability space `(Ω, p)` with measure-
preserving shift `θ`, and state space `M` with jointly measurable cocycle `Φ`. -/
structure RandomDynamicalSystem (T Ω M : Type*)
    [AddCommMonoid T] [Preorder T] [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M] where
  /-- Probability distribution governing the noise space `Ω`. -/
  p : ProbabilityMeasure Ω
  /-- Base shift semigroup on the noise space `Ω`. -/
  θ : T → Ω → Ω
  /-- Random state evolution cocycle on `M`. -/
  Φ : T → Ω → M → M
  /-- Measurability of the base shift `θ t` for nonnegative time `0 ≤ t`. -/
  measurable_θ : ∀ ⦃t : T⦄, 0 ≤ t → Measurable (θ t)
  /-- Measure preservation of `(Ω, p)` under `θ t` for nonnegative time `0 ≤ t`. -/
  measurePreserving_θ : ∀ ⦃t : T⦄, 0 ≤ t → MeasurePreserving (θ t) (p : Measure Ω) (p : Measure Ω)
  /-- Identity action of the base shift at time `0`. -/
  θ_zero : ∀ ω, θ 0 ω = ω
  /-- Semigroup composition law for the base shift at nonnegative times. -/
  θ_add : ∀ ⦃t s : T⦄, 0 ≤ t → 0 ≤ s → ∀ ω, θ (t + s) ω = θ t (θ s ω)
  /-- Joint measurability of `(t, ω, x) ↦ Φ t ω x` on `T × Ω × M`. -/
  measurable_Φ : Measurable (fun q : T × Ω × M ↦ Φ q.1 q.2.1 q.2.2)
  /-- Cocycle identity law at time `0`. -/
  Φ_zero : ∀ ω x, Φ 0 ω x = x
  /-- Cocycle composition law for nonnegative times `0 ≤ t` and `0 ≤ s`. -/
  Φ_add : ∀ ⦃t s : T⦄, 0 ≤ t → 0 ≤ s → ∀ ω x, Φ (t + s) ω x = Φ t (θ s ω) (Φ s ω x)

attribute [simp, grind =] RandomDynamicalSystem.θ_zero RandomDynamicalSystem.Φ_zero

namespace RandomDynamicalSystem

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
  (rds : RandomDynamicalSystem T Ω M)

/-- At time `0`, the base shift equals the identity map on `Ω`. -/
theorem θ_zero_eq_id : rds.θ 0 = id := funext rds.θ_zero

/-- At time `0` and fixed noise sample `ω`, the state map equals the identity on `M`. -/
theorem Φ_zero_eq_id (ω : Ω) : rds.Φ 0 ω = id := funext (rds.Φ_zero ω)

/-- Slice measurability of `(ω, x) ↦ rds.Φ t ω x` on `Ω × M` at fixed time `t`. -/
@[fun_prop]
theorem measurable_Φ_uncurry (t : T) : Measurable (Function.uncurry (rds.Φ t)) :=
  rds.measurable_Φ.comp (measurable_const.prodMk measurable_id)

/-- Slice measurability of `x ↦ rds.Φ t ω x` on `M` at fixed time `t` and noise `ω`. -/
@[fun_prop]
theorem measurable_Φ_omega (t : T) (ω : Ω) : Measurable (rds.Φ t ω) :=
  rds.measurable_Φ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Slice measurability of `ω ↦ rds.Φ t ω x` on `Ω` at fixed time `t` and state `x`. -/
@[fun_prop]
theorem measurable_Φ_state (t : T) (x : M) : Measurable (fun ω ↦ rds.Φ t ω x) :=
  rds.measurable_Φ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

/-- Deterministic skew-product evolution `(ω, x) ↦ (θ_t ω, Φ_t(ω, x))` on `Ω × M`. -/
def skewProduct (t : T) (q : Ω × M) : Ω × M := (rds.θ t q.1, rds.Φ t q.1 q.2)

/-- Unfolding identity for `skewProduct`. -/
theorem skewProduct_def (t : T) (q : Ω × M) :
    rds.skewProduct t q = (rds.θ t q.1, rds.Φ t q.1 q.2) := by rfl

/-- Evaluation of `skewProduct` on a pair `(ω, x)`. -/
@[simp, grind =]
theorem skewProduct_apply (t : T) (ω : Ω) (x : M) :
    rds.skewProduct t (ω, x) = (rds.θ t ω, rds.Φ t ω x) := by rfl

/-- The skew-product map at time `0` fixes every pair in `Ω × M`. -/
@[simp, grind =]
theorem skewProduct_zero (q : Ω × M) : rds.skewProduct 0 q = q := by cases q; simp

/-- The skew-product map at time `0` is the identity function on `Ω × M`. -/
theorem skewProduct_zero_eq_id : rds.skewProduct 0 = id := funext rds.skewProduct_zero

/-- Semigroup property of the skew-product flow for nonnegative times. -/
theorem skewProduct_add {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    rds.skewProduct (t + s) = rds.skewProduct t ∘ rds.skewProduct s := by
  ext ⟨ω, x⟩ <;> simp [rds.θ_add ht hs, rds.Φ_add ht hs]

/-- Pointwise semigroup property of the skew-product flow for nonnegative times. -/
theorem skewProduct_add_apply {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s) (q : Ω × M) :
    rds.skewProduct (t + s) q = rds.skewProduct t (rds.skewProduct s q) :=
  congrFun (rds.skewProduct_add ht hs) q

/-- Joint measurability of the skew-product map `rds.skewProduct t` for `0 ≤ t`. -/
@[fun_prop]
theorem measurable_skewProduct {t : T} (ht : 0 ≤ t) : Measurable (rds.skewProduct t) :=
  ((rds.measurable_θ ht).comp measurable_fst).prodMk (rds.measurable_Φ_uncurry t)

end RandomDynamicalSystem

/-! ### Markovian random dynamical systems and independence counterexample -/

/-- Markovian independence property: for every `0 ≤ s` and `x : M`, the shifted noise `rds.θ s` is
independent of the time-`s` state realization `ω ↦ rds.Φ s ω x` under `rds.p`. -/
class IsMarkovRDS {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    (rds : RandomDynamicalSystem T Ω M) : Prop where
  /-- Independence of shifted noise `θ_s` and evolved state `ω ↦ Φ_s(ω, x)`. -/
  indepFun_θ_Φ :
    ∀ ⦃s : T⦄, 0 ≤ s → ∀ x : M, IndepFun (rds.θ s) (fun ω ↦ rds.Φ s ω x) (rds.p : Measure Ω)

/-- Characterization of `IsMarkovRDS` in terms of `ProbabilityTheory.IndepFun`. -/
theorem isMarkovRDS_iff {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    (rds : RandomDynamicalSystem T Ω M) :
    IsMarkovRDS rds ↔
      ∀ ⦃s : T⦄, 0 ≤ s → ∀ x : M, IndepFun (rds.θ s) (fun ω ↦ rds.Φ s ω x) (rds.p : Measure Ω) := by
  exact ⟨fun h ↦ h.indepFun_θ_Φ, fun h ↦ ⟨h⟩⟩

/-- If `id` and a measure-preserving map `θ : Ω → Ω` are independent under a probability measure
`p`, then `p` is trivial: every measurable set has probability `0` or `1`. -/
theorem measure_eq_zero_or_one_of_indepFun_id {Ω : Type*} [MeasurableSpace Ω]
    (p : ProbabilityMeasure Ω) {θ : Ω → Ω}
    (hθ : MeasurePreserving θ (p : Measure Ω) (p : Measure Ω))
    (hind : IndepFun id θ (p : Measure Ω)) {A : Set Ω} (hA : MeasurableSet A) :
    (p : Measure Ω) A = 0 ∨ (p : Measure Ω) A = 1 := by
  have hmul := hind.measure_inter_preimage_eq_mul (θ ⁻¹' A) A (hθ.measurable hA) hA
  have hpres : (p : Measure Ω) (θ ⁻¹' A) = (p : Measure Ω) A :=
    hθ.measure_preimage hA.nullMeasurableSet
  simp only [preimage_id_eq, id_eq, inter_self, hpres] at hmul
  by_cases h0 : (p : Measure Ω) A = 0
  · exact Or.inl h0
  · exact Or.inr <| (ENNReal.mul_eq_left h0 (measure_ne_top (p : Measure Ω) A)).mp hmul.symm

/-- The uniform Lebesgue probability measure on `[0, 1] ⊂ ℝ`. -/
noncomputable def uniformIcc01 : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by simp [Real.volume_Icc]⟩⟩

/-- Coercion of `uniformIcc01` to `Measure ℝ` is Lebesgue measure restricted to `[0, 1]`. -/
@[simp, grind =]
theorem toMeasure_uniformIcc01 :
    (uniformIcc01 : Measure ℝ) = volume.restrict (Icc (0 : ℝ) 1) := by rfl

/-- The uniform probability measure on `[0, 1]` admits a measurable event `[0, 1/2]` whose
probability is neither `0` nor `1`. -/
theorem exists_measurableSet_uniformIcc01_ne_zero_ne_one :
    ∃ A : Set ℝ, MeasurableSet A ∧
      (uniformIcc01 : Measure ℝ) A ≠ 0 ∧ (uniformIcc01 : Measure ℝ) A ≠ 1 := by
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hval : (uniformIcc01 : Measure ℝ) (Icc 0 (1 / 2)) = ENNReal.ofReal (1 / 2 - 0) := by
    rw [toMeasure_uniformIcc01, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hsub, Real.volume_Icc]
  refine ⟨Icc 0 (1 / 2), measurableSet_Icc, ?_, ?_⟩ <;> rw [hval]
  · exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)).ne

/-- No measure-preserving map `θ` on `([0, 1], uniformIcc01)` is independent of `id`. -/
theorem not_indepFun_id_of_measurePreserving_uniformIcc01 {θ : ℝ → ℝ}
    (hθ : MeasurePreserving θ (uniformIcc01 : Measure ℝ) (uniformIcc01 : Measure ℝ)) :
    ¬ IndepFun id θ (uniformIcc01 : Measure ℝ) := by
  intro hind
  obtain ⟨A, hA, hne0, hne1⟩ := exists_measurableSet_uniformIcc01_ne_zero_ne_one
  exact (measure_eq_zero_or_one_of_indepFun_id uniformIcc01 hθ hind hA).elim hne0 hne1

/-- Concrete counterexample at `t = 0` (`θ = id`) on `ℝ` with `uniformIcc01`. -/
theorem not_indepFun_id_id_uniformIcc01 :
    MeasurePreserving (id : ℝ → ℝ) (uniformIcc01 : Measure ℝ) (uniformIcc01 : Measure ℝ) ∧
      ¬ IndepFun (id : ℝ → ℝ) id (uniformIcc01 : Measure ℝ) :=
  ⟨MeasurePreserving.id _, not_indepFun_id_of_measurePreserving_uniformIcc01 (.id _)⟩

/-! ### Canonical Markov RDS constructions -/

namespace RandomDynamicalSystem

/-- Any deterministic jointly measurable semiflow `φ : T → M → M` over `(Ω, p)` defines an RDS. -/
def ofDeterministic {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    (p : ProbabilityMeasure Ω) (φ : T → M → M) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_zero : ∀ x, φ 0 x = x)
    (hφ_add : ∀ ⦃t s : T⦄, 0 ≤ t → 0 ≤ s → ∀ x, φ (t + s) x = φ t (φ s x)) :
    RandomDynamicalSystem T Ω M where
  p := p
  θ _ := id
  Φ t _ x := φ t x
  measurable_θ _ _ := measurable_id
  measurePreserving_θ _ _ := MeasurePreserving.id _
  θ_zero _ := rfl
  θ_add _ _ _ _ _ := rfl
  measurable_Φ := hφ_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  Φ_zero _ x := hφ_zero x
  Φ_add _ _ ht hs _ x := hφ_add ht hs x

/-- Every deterministic semiflow RDS satisfies `IsMarkovRDS`. -/
instance isMarkovRDS_ofDeterministic {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    (p : ProbabilityMeasure Ω) (φ : T → M → M) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_zero : ∀ x, φ 0 x = x)
    (hφ_add : ∀ ⦃t s : T⦄, 0 ≤ t → 0 ≤ s → ∀ x, φ (t + s) x = φ t (φ s x)) :
    IsMarkovRDS (ofDeterministic p φ hφ_meas hφ_zero hφ_add) where
  indepFun_θ_Φ _ _ x := indepFun_const_right id (φ _ x)

/-- Iterate a random one-step map `step : Ξ → M → M` along a noise sequence `ω : ℕ → Ξ`. -/
def iidIterate {Ξ M : Type*} (step : Ξ → M → M) : ℕ → (ℕ → Ξ) → M → M
  | 0, _, x => x
  | n + 1, ω, x => step (ω n) (iidIterate step n ω x)

@[simp, grind =]
theorem iidIterate_zero {Ξ M : Type*} (step : Ξ → M → M) (ω : ℕ → Ξ) (x : M) :
    iidIterate step 0 ω x = x := by rfl

@[simp, grind =]
theorem iidIterate_succ {Ξ M : Type*} (step : Ξ → M → M) (n : ℕ) (ω : ℕ → Ξ) (x : M) :
    iidIterate step (n + 1) ω x = step (ω n) (iidIterate step n ω x) := by rfl

theorem iidIterate_add {Ξ M : Type*} (step : Ξ → M → M) (n m : ℕ) (ω : ℕ → Ξ) (x : M) :
    iidIterate step (n + m) ω x =
      iidIterate step n (fun k ↦ ω (k + m)) (iidIterate step m ω x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, iidIterate_succ, ih, iidIterate_succ]

private theorem measurable_iidIterate_slice {Ξ M : Type*} [MeasurableSpace Ξ] [MeasurableSpace M]
    {step : Ξ → M → M} (hstep : Measurable (Function.uncurry step)) :
    ∀ n : ℕ, Measurable (fun q : (ℕ → Ξ) × M ↦ iidIterate step n q.1 q.2)
  | 0 => measurable_snd
  | n + 1 =>
    hstep.comp (((measurable_pi_apply n).comp measurable_fst).prodMk
      (measurable_iidIterate_slice hstep n))

private def iidIteratePrefix {Ξ M : Type*} (step : Ξ → M → M) : (n : ℕ) → (Fin n → Ξ) → M → M
  | 0, _, x => x
  | n + 1, u, x => step (u (Fin.last n)) (iidIteratePrefix step n (Fin.init u) x)

private theorem iidIterate_eq_prefix {Ξ M : Type*} (step : Ξ → M → M) :
    ∀ (n : ℕ) (ω : ℕ → Ξ) (x : M),
      iidIterate step n ω x = iidIteratePrefix step n (fun i : Fin n ↦ ω i) x
  | 0, _, _ => rfl
  | n + 1, ω, x => congrArg (step (ω n)) (iidIterate_eq_prefix step n ω x)

private theorem measurable_iidIteratePrefix {Ξ M : Type*} [MeasurableSpace Ξ] [MeasurableSpace M]
    {step : Ξ → M → M} (hstep : Measurable (Function.uncurry step)) (x : M) :
    ∀ n : ℕ, Measurable (fun u : Fin n → Ξ ↦ iidIteratePrefix step n u x)
  | 0 => measurable_const
  | n + 1 => by
    have hinit : Measurable (Fin.init : (Fin (n + 1) → Ξ) → (Fin n → Ξ)) :=
      Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (Fin.castSucc i)
    exact hstep.comp ((measurable_pi_apply (Fin.last n)).prodMk
      ((measurable_iidIteratePrefix hstep x n).comp hinit))

private theorem measurePreserving_shift_infinitePi {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : ProbabilityMeasure Ξ) (m : ℕ) :
    MeasurePreserving (fun (ω : ℕ → Ξ) k ↦ ω (k + m))
      (Measure.infinitePi fun _ : ℕ ↦ (ν : Measure Ξ))
      (Measure.infinitePi fun _ : ℕ ↦ (ν : Measure Ξ)) := by
  have hm : Measurable (fun (ω : ℕ → Ξ) k ↦ ω (k + m)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + m)
  refine ⟨hm, Measure.eq_infinitePi (fun _ : ℕ ↦ (ν : Measure Ξ)) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let emb : ℕ ↪ ℕ := ⟨(· + m), add_left_injective m⟩
  let t' : ℕ → Set Ξ := fun j ↦ if m ≤ j then t (j - m) else univ
  have hpre : (fun (ω : ℕ → Ξ) k ↦ ω (k + m)) ⁻¹' Set.pi s t = Set.pi (s.map emb) t' := by
    ext ω; simp only [mem_preimage, Set.mem_pi]
    refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      change ω (i + m) ∈ t' (i + m); simp [t', Nat.le_add_left m i, h i hi]
    · simpa [emb, t', Nat.le_add_left m i] using h (emb i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [hpre, Measure.infinitePi_pi _ fun j _ ↦ ?_, Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [emb, t', Nat.le_add_left m i]
  · simp only [t']; split_ifs; exacts [ht _, .univ]

private theorem iIndepFun_coord_infinitePi {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : ProbabilityMeasure Ξ) :
    iIndepFun (fun (k : ℕ) (ω : ℕ → Ξ) ↦ ω k)
      (Measure.infinitePi fun _ : ℕ ↦ (ν : Measure Ξ)) := by
  rw [iIndepFun_iff_finset]; intro s
  change iIndepFun (fun (i : s) (ω : ℕ → Ξ) ↦ ω i)
    (Measure.infinitePi fun _ : ℕ ↦ (ν : Measure Ξ))
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i : s ↦ (measurable_pi_apply (i : ℕ)).aemeasurable)]
  change (Measure.infinitePi fun _ : ℕ ↦ (ν : Measure Ξ)).map s.restrict = _
  rw [Measure.infinitePi_map_restrict]; simp_rw [Measure.infinitePi_map_eval]

/-- Canonical discrete-time (`T = ℕ`) Markov RDS generated by i.i.d. noise on `ℕ → Ξ` with
single-step marginal `ν` and measurable transition `step : Ξ → M → M`. -/
noncomputable def ofIIDStep {Ξ M : Type*} [MeasurableSpace Ξ] [MeasurableSpace M]
    (ν : ProbabilityMeasure Ξ) (step : Ξ → M → M) (hstep : Measurable (Function.uncurry step)) :
    RandomDynamicalSystem ℕ (ℕ → Ξ) M where
  p := ⟨Measure.infinitePi fun _ : ℕ ↦ (ν : Measure Ξ), inferInstance⟩
  θ n ω k := ω (k + n)
  Φ := iidIterate step
  measurable_θ n _ := Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)
  measurePreserving_θ n _ := measurePreserving_shift_infinitePi ν n
  θ_zero _ := by ext k; simp
  θ_add t s _ _ ω := by ext k; simp [Nat.add_assoc, Nat.add_comm t s]
  measurable_Φ := measurable_from_prod_countable_right fun n ↦ measurable_iidIterate_slice hstep n
  Φ_zero := iidIterate_zero step
  Φ_add _ _ _ _ := iidIterate_add step _ _

/-- Every discrete-time i.i.d. step system `ofIIDStep ν step hstep` is a Markov RDS. -/
instance isMarkovRDS_ofIIDStep {Ξ M : Type*} [MeasurableSpace Ξ] [MeasurableSpace M]
    (ν : ProbabilityMeasure Ξ) (step : Ξ → M → M) (hstep : Measurable (Function.uncurry step)) :
    IsMarkovRDS (ofIIDStep ν step hstep) where
  indepFun_θ_Φ s _ x := by
    let S : Set ℕ := {k | s ≤ k}
    let Tset : Set ℕ := {k | k < s}
    have hdisj : Disjoint S Tset :=
      Set.disjoint_left.mpr fun k (hkS : s ≤ k) (hkT : k < s) ↦ (not_lt_of_ge hkS) hkT
    have hblock := (iIndepFun_coord_infinitePi ν).indepFun_set S Tset hdisj measurable_pi_apply
    have hm₁ : Measurable (fun (u : S → Ξ) (k : ℕ) ↦ u ⟨k + s, Nat.le_add_left s k⟩) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (⟨k + s, Nat.le_add_left s k⟩ : S)
    have hm₂ : Measurable (fun v : Tset → Ξ ↦
        iidIteratePrefix step s (fun i : Fin s ↦ v ⟨i.1, i.2⟩) x) :=
      (measurable_iidIteratePrefix hstep x s).comp
        (Measurable.of_eval fun i : Fin s ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Tset))
    refine (hblock.comp hm₁ hm₂).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
    exact (iidIterate_eq_prefix step s ω x).symm

/-- Non-degenerate random walk RDS on `ℝ` driven by i.i.d. uniform steps in `[0, 1]`. -/
noncomputable def uniformRandomWalkRDS : RandomDynamicalSystem ℕ (ℕ → ℝ) ℝ :=
  ofIIDStep uniformIcc01 (fun ξ x ↦ x + ξ) (measurable_snd.add measurable_fst)

/-- The concrete uniform random walk RDS on `ℝ` satisfies `IsMarkovRDS`. -/
instance : IsMarkovRDS uniformRandomWalkRDS := isMarkovRDS_ofIIDStep _ _ _

end RandomDynamicalSystem

/-! ### Bounded measurable state-space observables -/

/-- Pointwise measurability and uniform norm boundedness on `X`. -/
def IsBoundedMeasurable {X 𝕜 : Type*} [MeasurableSpace X] [NormedAddCommGroup 𝕜]
    [MeasurableSpace 𝕜] (f : X → 𝕜) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- Unfolding equivalence for `IsBoundedMeasurable`. -/
theorem isBoundedMeasurable_iff {X 𝕜 : Type*} [MeasurableSpace X] [NormedAddCommGroup 𝕜]
    [MeasurableSpace 𝕜] (f : X → 𝕜) :
    IsBoundedMeasurable f ↔ Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by rfl

/-- Definition unfolding lemma for `IsBoundedMeasurable`. -/
theorem isBoundedMeasurable_def {X 𝕜 : Type*} [MeasurableSpace X] [NormedAddCommGroup 𝕜]
    [MeasurableSpace 𝕜] (f : X → 𝕜) :
    IsBoundedMeasurable f = (Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) := by rfl

namespace IsBoundedMeasurable

section NormedGroup

variable {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup 𝕜] [MeasurableSpace 𝕜]

/-- Measurability projection from `IsBoundedMeasurable`. -/
protected theorem measurable {f : X → 𝕜} (hf : IsBoundedMeasurable f) : Measurable f := hf.1

/-- Nonnegative uniform norm bound extracted from `IsBoundedMeasurable`. -/
theorem exists_nonneg_bound {f : X → 𝕜} (hf : IsBoundedMeasurable f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

/-- Constant functions are bounded and measurable. -/
@[simp]
theorem const (c : 𝕜) : IsBoundedMeasurable (fun _ : X ↦ c) :=
  ⟨measurable_const, ⟨‖c‖, fun _ ↦ le_rfl⟩⟩

/-- The zero function is bounded and measurable. -/
@[simp]
protected theorem zero : IsBoundedMeasurable (0 : X → 𝕜) :=
  ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩⟩

/-- Precomposition with a measurable map preserves `IsBoundedMeasurable`. -/
theorem comp_measurable {f : Y → 𝕜} (hf : IsBoundedMeasurable f) {g : X → Y} (hg : Measurable g) :
    IsBoundedMeasurable (f ∘ g) := by
  obtain ⟨C, hC⟩ := hf.2; exact ⟨hf.1.comp hg, ⟨C, fun x ↦ hC (g x)⟩⟩

end NormedGroup

section RCLike

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]

/-- Negation preserves `IsBoundedMeasurable`. -/
protected theorem neg {f : X → 𝕜} (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (-f) := by
  obtain ⟨C, hC⟩ := hf.2; exact ⟨hf.1.neg, ⟨C, fun x ↦ by simp [hC x]⟩⟩

/-- Pointwise addition preserves `IsBoundedMeasurable`. -/
protected theorem add {f g : X → 𝕜} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (f + g) := by
  obtain ⟨C₁, hC₁⟩ := hf.2; obtain ⟨C₂, hC₂⟩ := hg.2
  exact ⟨hf.1.add hg.1, ⟨C₁ + C₂, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩⟩

/-- Pointwise subtraction preserves `IsBoundedMeasurable`. -/
protected theorem sub {f g : X → 𝕜} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (f - g) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication by a constant in `𝕜` preserves `IsBoundedMeasurable`. -/
protected theorem smul (c : 𝕜) {f : X → 𝕜} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (c • f) := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  refine ⟨hf.1.const_smul c, ⟨‖c‖ * C, fun x ↦ ?_⟩⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- Scalar multiplication by `n : ℕ` preserves `IsBoundedMeasurable`. -/
protected theorem nsmul (n : ℕ) {f : X → 𝕜} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (n • f) := by
  have heq : n • f = (n : 𝕜) • f := by ext x; simp
  exact heq ▸ hf.smul (n : 𝕜)

/-- Scalar multiplication by `z : ℤ` preserves `IsBoundedMeasurable`. -/
protected theorem zsmul (z : ℤ) {f : X → 𝕜} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (z • f) := by
  have heq : z • f = (z : 𝕜) • f := by ext x; simp
  exact heq ▸ hf.smul (z : 𝕜)

/-- Pointwise multiplication over `[RCLike 𝕜]` preserves `IsBoundedMeasurable`. -/
protected theorem mul {f g : X → 𝕜} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (f * g) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  refine ⟨hf.1.mul hg.1, ⟨C₁ * C₂, fun x ↦ ?_⟩⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁₀

/-- Every bounded measurable function belongs to `MemLp f ⊤ μ` for any measure `μ`. -/
theorem memLp_top {f : X → 𝕜} (hf : IsBoundedMeasurable f) (μ : Measure X) : MemLp f ⊤ μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact memLp_top_of_bound hf.1.aestronglyMeasurable C (ae_of_all μ hC)

/-- Every bounded measurable function is Bochner integrable with respect to any finite measure. -/
theorem integrable {f : X → 𝕜} (hf : IsBoundedMeasurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := (hf.memLp_top μ).integrable le_top

end RCLike

end IsBoundedMeasurable

/-- Every `BoundedContinuousFunction` on a space with measurable opens is bounded and measurable. -/
theorem isBoundedMeasurable_bcf {X 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [RCLike 𝕜] (f : X →ᵇ 𝕜) :
    IsBoundedMeasurable (f : X → 𝕜) :=
  ⟨f.continuous.measurable, ⟨‖f‖, f.norm_coe_le_norm⟩⟩

/-- Bundled space of pointwise measurable and uniformly bounded observables `X → 𝕜`. -/
structure BoundedMeasurableObs (X 𝕜 : Type*) [MeasurableSpace X] [RCLike 𝕜] where
  /-- Underlying pointwise function `X → 𝕜`. -/
  toFun : X → 𝕜
  /-- Proof that `toFun` is measurable and uniformly bounded. -/
  isBoundedMeasurable' : IsBoundedMeasurable toFun

namespace BoundedMeasurableObs

variable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]

instance instFunLike : FunLike (BoundedMeasurableObs X 𝕜) X 𝕜 where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : BoundedMeasurableObs X 𝕜} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =]
theorem coe_mk (f : X → 𝕜) (hf : IsBoundedMeasurable f) :
    ((⟨f, hf⟩ : BoundedMeasurableObs X 𝕜) : X → 𝕜) = f := by rfl

/-- Every `BoundedMeasurableObs` satisfies `IsBoundedMeasurable`. -/
theorem isBoundedMeasurable (f : BoundedMeasurableObs X 𝕜) : IsBoundedMeasurable (f : X → 𝕜) :=
  f.isBoundedMeasurable'

/-- Every `BoundedMeasurableObs` is measurable. -/
@[fun_prop]
protected theorem measurable (f : BoundedMeasurableObs X 𝕜) : Measurable (f : X → 𝕜) :=
  f.isBoundedMeasurable'.1

instance : Zero (BoundedMeasurableObs X 𝕜) := ⟨⟨0, .zero⟩⟩
instance : One (BoundedMeasurableObs X 𝕜) := ⟨⟨fun _ ↦ 1, .const 1⟩⟩
instance : Add (BoundedMeasurableObs X 𝕜) := ⟨fun f g ↦ ⟨f + g, f.2.add g.2⟩⟩
instance : Neg (BoundedMeasurableObs X 𝕜) := ⟨fun f ↦ ⟨-f, f.2.neg⟩⟩
instance : Sub (BoundedMeasurableObs X 𝕜) := ⟨fun f g ↦ ⟨f - g, f.2.sub g.2⟩⟩
instance : Mul (BoundedMeasurableObs X 𝕜) := ⟨fun f g ↦ ⟨f * g, f.2.mul g.2⟩⟩
instance : SMul ℕ (BoundedMeasurableObs X 𝕜) := ⟨fun n f ↦ ⟨n • f, f.2.nsmul n⟩⟩
instance : SMul ℤ (BoundedMeasurableObs X 𝕜) := ⟨fun z f ↦ ⟨z • f, f.2.zsmul z⟩⟩
instance : SMul 𝕜 (BoundedMeasurableObs X 𝕜) := ⟨fun c f ↦ ⟨c • f, f.2.smul c⟩⟩

@[simp, grind =] theorem coe_zero : ((0 : BoundedMeasurableObs X 𝕜) : X → 𝕜) = 0 := by rfl
@[simp, grind =] theorem coe_one : ((1 : BoundedMeasurableObs X 𝕜) : X → 𝕜) = 1 := by rfl
@[simp, grind =]
theorem coe_add (f g : BoundedMeasurableObs X 𝕜) : (↑(f + g) : X → 𝕜) = f + g := by rfl
@[simp, grind =] theorem coe_neg (f : BoundedMeasurableObs X 𝕜) : (↑(-f) : X → 𝕜) = -f := by rfl
@[simp, grind =]
theorem coe_sub (f g : BoundedMeasurableObs X 𝕜) : (↑(f - g) : X → 𝕜) = f - g := by rfl
@[simp, grind =]
theorem coe_mul (f g : BoundedMeasurableObs X 𝕜) : (↑(f * g) : X → 𝕜) = f * g := by rfl
@[simp, grind =]
theorem coe_nsmul (n : ℕ) (f : BoundedMeasurableObs X 𝕜) : (↑(n • f) : X → 𝕜) = n • f := by rfl
@[simp, grind =]
theorem coe_zsmul (z : ℤ) (f : BoundedMeasurableObs X 𝕜) : (↑(z • f) : X → 𝕜) = z • f := by rfl
@[simp, grind =]
theorem coe_smul (c : 𝕜) (f : BoundedMeasurableObs X 𝕜) : (↑(c • f) : X → 𝕜) = c • f := by rfl

instance : AddCommGroup (BoundedMeasurableObs X 𝕜) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul n a := n • a
  nsmul_zero a := by ext x; simp
  nsmul_succ n a := by ext x; simp; ring
  neg_add_cancel a := by ext x; simp
  sub_eq_add_neg a b := by ext x; simp [sub_eq_add_neg]
  zsmul z a := z • a
  zsmul_zero' a := by ext x; simp
  zsmul_succ' n a := by ext x; simp; ring
  zsmul_neg' n a := by ext x; simp; ring
  add_comm a b := by ext x; simp [add_comm]

instance : Module 𝕜 (BoundedMeasurableObs X 𝕜) where
  one_smul a := by ext x; simp
  mul_smul c d a := by ext x; simp; ring
  smul_zero c := by ext x; simp
  smul_add c a b := by ext x; simp; ring
  add_smul c d a := by ext x; simp; ring
  zero_smul a := by ext x; simp

/-- Canonical projection from `BoundedMeasurableObs X 𝕜` into `MeasureTheory.Lp 𝕜 ⊤ μ`. -/
noncomputable def toLp (μ : Measure X) (f : BoundedMeasurableObs X 𝕜) : Lp 𝕜 ⊤ μ :=
  (f.isBoundedMeasurable.memLp_top μ).toLp f

theorem toLp_def (μ : Measure X) (f : BoundedMeasurableObs X 𝕜) :
    toLp μ f = (f.isBoundedMeasurable.memLp_top μ).toLp f := by rfl

/-- Linear map sending a bounded measurable observable to its equivalence class in `Lp 𝕜 ⊤ μ`. -/
noncomputable def toLpLinearMap (μ : Measure X) : BoundedMeasurableObs X 𝕜 →ₗ[𝕜] Lp 𝕜 ⊤ μ where
  toFun := toLp μ
  map_add' f g := by
    simp only [toLp_def]
    exact (MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp)).trans
      (MemLp.toLp_add (f.isBoundedMeasurable.memLp_top μ) (g.isBoundedMeasurable.memLp_top μ))
  map_smul' c f := by
    simp only [toLp_def, RingHom.id_apply]
    exact (MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp)).trans
      (MemLp.toLp_const_smul c (f.isBoundedMeasurable.memLp_top μ))

/-- View a bounded continuous function as a `BoundedMeasurableObs`. -/
def ofBCF [TopologicalSpace X] [OpensMeasurableSpace X] (f : X →ᵇ 𝕜) : BoundedMeasurableObs X 𝕜 :=
  ⟨f, isBoundedMeasurable_bcf f⟩

@[simp, grind =]
theorem coe_ofBCF [TopologicalSpace X] [OpensMeasurableSpace X] (f : X →ᵇ 𝕜) :
    (ofBCF f : X → 𝕜) = f := by rfl

end BoundedMeasurableObs

/-! ### Transfer operator on probability distributions -/

namespace RandomDynamicalSystem

section TransferOperator

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
  (rds : RandomDynamicalSystem T Ω M)

/-- The transfer operator $T_t \colon \mathcal{P}(M) \to \mathcal{P}(M)$ pushing `π` forward to the
law of `Φ_t(ω, x)` under `(ω, x) ~ p ⊗ π`. -/
noncomputable def transferOp (t : T) (π : ProbabilityMeasure M) : ProbabilityMeasure M :=
  (rds.p.prod π).map (Function.uncurry (rds.Φ t))

/-- Definition unfolding lemma for `transferOp`. -/
theorem transferOp_def (t : T) (π : ProbabilityMeasure M) :
    rds.transferOp t π = (rds.p.prod π).map (Function.uncurry (rds.Φ t)) := by rfl

/-- Underlying `Measure M` of `rds.transferOp t π`. -/
@[simp, grind =]
theorem toMeasure_transferOp (t : T) (π : ProbabilityMeasure M) :
    (rds.transferOp t π : Measure M) =
      ((rds.p : Measure Ω).prod (π : Measure M)).map (Function.uncurry (rds.Φ t)) := by rfl

/-- Evaluation of `rds.transferOp t π` on measurable `B ⊆ M` as `∫⁻ ω, π(Φ_t(ω, ·)⁻¹(B)) ∂p`. -/
theorem transferOp_apply (t : T) (π : ProbabilityMeasure M) {B : Set M} (hB : MeasurableSet B) :
    (rds.transferOp t π : Measure M) B =
      ∫⁻ ω, (π : Measure M) (rds.Φ t ω ⁻¹' B) ∂(rds.p : Measure Ω) := by
  rw [toMeasure_transferOp, Measure.map_apply (rds.measurable_Φ_uncurry t) hB,
    Measure.prod_apply ((rds.measurable_Φ_uncurry t) hB)]
  rfl

/-- Double-integral formula for integrating a bounded measurable `ĥ : M → 𝕜` against `T_t π`. -/
theorem integral_transferOp_eq_double_integral {𝕜 : Type*} [RCLike 𝕜] (t : T)
    (π : ProbabilityMeasure M) {ĥ : M → 𝕜} (hmeas : Measurable ĥ) (hbdd : ∃ C : ℝ, ∀ x, ‖ĥ x‖ ≤ C) :
    ∫ x, ĥ x ∂(rds.transferOp t π : Measure M) =
      ∫ ω, (∫ x, ĥ (rds.Φ t ω x) ∂(π : Measure M)) ∂(rds.p : Measure Ω) := by
  have hcomp : IsBoundedMeasurable (fun q : Ω × M ↦ ĥ (Function.uncurry (rds.Φ t) q)) :=
    IsBoundedMeasurable.comp_measurable ⟨hmeas, hbdd⟩ (rds.measurable_Φ_uncurry t)
  rw [toMeasure_transferOp,
    integral_map (rds.measurable_Φ_uncurry t).aemeasurable hmeas.aestronglyMeasurable,
    integral_prod (fun q : Ω × M ↦ ĥ (Function.uncurry (rds.Φ t) q)) (hcomp.integrable _)]
  rfl

/-- Defining test-function identity for the transfer operator via fiberwise pushforwards. -/
theorem integral_transferOp {𝕜 : Type*} [RCLike 𝕜] (t : T)
    (π : ProbabilityMeasure M) {ĥ : M → 𝕜} (hmeas : Measurable ĥ) (hbdd : ∃ C : ℝ, ∀ x, ‖ĥ x‖ ≤ C) :
    ∫ x, ĥ x ∂(rds.transferOp t π : Measure M) =
      ∫ ω, (∫ x, ĥ x ∂((π : Measure M).map (rds.Φ t ω))) ∂(rds.p : Measure Ω) := by
  rw [rds.integral_transferOp_eq_double_integral t π hmeas hbdd]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    (integral_map (rds.measurable_Φ_omega t ω).aemeasurable hmeas.aestronglyMeasurable).symm)

/-- Transfer-operator integral identity specialized to bounded continuous functions `M →ᵇ 𝕜`. -/
theorem integral_transferOp_bcf {𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace M]
    [OpensMeasurableSpace M] (t : T) (π : ProbabilityMeasure M) (ĥ : M →ᵇ 𝕜) :
    ∫ x, ĥ x ∂(rds.transferOp t π : Measure M) =
      ∫ ω, (∫ x, ĥ x ∂((π : Measure M).map (rds.Φ t ω))) ∂(rds.p : Measure Ω) :=
  rds.integral_transferOp t π ĥ.continuous.measurable ⟨‖ĥ‖, ĥ.norm_coe_le_norm⟩

/-- Transfer-operator integral identity specialized to compactly supported continuous maps. -/
theorem integral_transferOp_compactlySupported {𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace M]
    [OpensMeasurableSpace M] (t : T) (π : ProbabilityMeasure M) (ĥ : C_c(M, 𝕜)) :
    ∫ x, ĥ x ∂(rds.transferOp t π : Measure M) =
      ∫ ω, (∫ x, ĥ x ∂((π : Measure M).map (rds.Φ t ω))) ∂(rds.p : Measure Ω) :=
  rds.integral_transferOp_bcf t π ĥ.toBoundedContinuousFunction

/-- Transfer-operator integral identity for any continuous compactly supported test function. -/
theorem integral_transferOp_of_hasCompactSupport {𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace M]
    [OpensMeasurableSpace M] (t : T) (π : ProbabilityMeasure M) {ĥ : M → 𝕜}
    (hcont : Continuous ĥ) (hsupp : HasCompactSupport ĥ) :
    ∫ x, ĥ x ∂(rds.transferOp t π : Measure M) =
      ∫ ω, (∫ x, ĥ x ∂((π : Measure M).map (rds.Φ t ω))) ∂(rds.p : Measure Ω) :=
  rds.integral_transferOp_compactlySupported t π ⟨⟨ĥ, hcont⟩, hsupp⟩

/-- At time `0`, the transfer operator fixes every probability distribution `π`. -/
@[simp, grind =]
theorem transferOp_zero (π : ProbabilityMeasure M) : rds.transferOp 0 π = π := by
  ext B hB; rw [rds.transferOp_apply 0 π hB]; simp [rds.Φ_zero_eq_id]

/-- At time `0`, the transfer operator is the identity map on `ProbabilityMeasure M`. -/
theorem transferOp_zero_eq_id : rds.transferOp 0 = id := funext rds.transferOp_zero

/-- Semigroup property `T_{t + s}(π) = T_t(T_s(π))` of the transfer operator for a Markov RDS. -/
theorem transferOp_add_apply [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (π : ProbabilityMeasure M) :
    rds.transferOp (t + s) π = rds.transferOp t (rds.transferOp s π) := by
  ext B hB
  let g : Ω × M → ℝ≥0∞ := (Function.uncurry (rds.Φ t) ⁻¹' B).indicator 1
  have hg_meas : Measurable g := measurable_one.indicator ((rds.measurable_Φ_uncurry t) hB)
  rw [rds.transferOp_apply (t + s) π hB]
  have hlhs (ω : Ω) : (π : Measure M) (rds.Φ (t + s) ω ⁻¹' B) =
      ∫⁻ x, g (rds.θ s ω, rds.Φ s ω x) ∂(π : Measure M) := by
    have hpre : rds.Φ (t + s) ω ⁻¹' B = (fun x ↦ (rds.θ s ω, rds.Φ s ω x)) ⁻¹'
        (Function.uncurry (rds.Φ t) ⁻¹' B) := by ext x; simp [rds.Φ_add ht hs ω x]
    rw [← lintegral_indicator_one ((rds.measurable_Φ_omega (t + s) ω) hB), hpre]; rfl
  simp_rw [hlhs]
  have hjoint : Measurable (fun q : Ω × M ↦ g (rds.θ s q.1, rds.Φ s q.1 q.2)) :=
    hg_meas.comp (((rds.measurable_θ hs).comp measurable_fst).prodMk (rds.measurable_Φ_uncurry s))
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hinner (x : M) :
      ∫⁻ ω, g (rds.θ s ω, rds.Φ s ω x) ∂(rds.p : Measure Ω) =
        ∫⁻ ω', (∫⁻ ω, g (ω', rds.Φ s ω x) ∂(rds.p : Measure Ω)) ∂(rds.p : Measure Ω) := by
    have hf₁ : Measurable (rds.θ s) := rds.measurable_θ hs
    have hf₂ : Measurable (fun ω ↦ rds.Φ s ω x) := rds.measurable_Φ_state s x
    have hind := (IsMarkovRDS.indepFun_θ_Φ (rds := rds) hs x).map_prod_eq_prod_map_map
      hf₁.aemeasurable hf₂.aemeasurable
    rw [(rds.measurePreserving_θ hs).map_eq] at hind
    let μx := (rds.p : Measure Ω).map (fun ω ↦ rds.Φ s ω x)
    calc
      ∫⁻ ω, g (rds.θ s ω, rds.Φ s ω x) ∂(rds.p : Measure Ω)
        = ∫⁻ q, g q ∂((rds.p : Measure Ω).map (fun ω ↦ (rds.θ s ω, rds.Φ s ω x))) :=
          (lintegral_map hg_meas (hf₁.prodMk hf₂)).symm
      _ = ∫⁻ q, g q ∂((rds.p : Measure Ω).prod μx) := by rw [hind]
      _ = ∫⁻ ω', (∫⁻ y, g (ω', y) ∂μx) ∂(rds.p : Measure Ω) := lintegral_prod g hg_meas.aemeasurable
      _ = ∫⁻ ω', (∫⁻ ω, g (ω', rds.Φ s ω x) ∂(rds.p : Measure Ω)) ∂(rds.p : Measure Ω) :=
          lintegral_congr fun ω' ↦
            lintegral_map (hg_meas.comp (measurable_const.prodMk measurable_id)) hf₂
  simp_rw [hinner]
  have htriple : Measurable (fun q : M × Ω ↦ ∫⁻ ω, g (q.2, rds.Φ s ω q.1) ∂(rds.p : Measure Ω)) :=
    (hg_meas.comp ((measurable_snd.comp measurable_fst).prodMk
      ((rds.measurable_Φ_uncurry s).comp
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))).lintegral_prod_right'
  rw [lintegral_lintegral_swap htriple.aemeasurable, rds.transferOp_apply t _ hB]
  refine lintegral_congr fun ω' ↦ ?_
  have hB' : MeasurableSet (rds.Φ t ω' ⁻¹' B) := (rds.measurable_Φ_omega t ω') hB
  have hswap : Measurable (fun q : M × Ω ↦ g (ω', rds.Φ s q.2 q.1)) :=
    hg_meas.comp (measurable_const.prodMk
      ((rds.measurable_Φ_uncurry s).comp (measurable_snd.prodMk measurable_fst)))
  rw [lintegral_lintegral_swap hswap.aemeasurable, rds.transferOp_apply s π hB']
  exact lintegral_congr fun ω ↦ (lintegral_congr fun _ ↦ rfl).trans
    (lintegral_indicator_one ((rds.measurable_Φ_omega s ω) hB'))

/-- Operator-level semigroup property `T_{t + s} = T_t ∘ T_s` for a Markov RDS. -/
theorem transferOp_add [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    rds.transferOp (t + s) = rds.transferOp t ∘ rds.transferOp s :=
  funext (rds.transferOp_add_apply ht hs)

/-- Commutativity of transfer operators `T_t` and `T_s` at nonnegative times for a Markov RDS. -/
theorem transferOp_comm [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    rds.transferOp t ∘ rds.transferOp s = rds.transferOp s ∘ rds.transferOp t := by
  rw [← rds.transferOp_add ht hs, add_comm t s, rds.transferOp_add hs ht]

/-- Action of `transferOp` on a Dirac point mass: `T_t(δ_x)` is the law of `ω ↦ Φ_t(ω, x)`. -/
theorem transferOp_dirac (t : T) (x : M) :
    rds.transferOp t (diracProba x) = rds.p.map (fun ω ↦ rds.Φ t ω x) := by
  ext B hB
  rw [rds.transferOp_apply t (diracProba x) hB, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (rds.measurable_Φ_state t x) hB]
  have hind (ω : Ω) : (diracProba x : Measure M) (rds.Φ t ω ⁻¹' B) =
      ((fun ω' ↦ rds.Φ t ω' x) ⁻¹' B).indicator 1 ω := by
    rw [diracProba_toMeasure_apply' x ((rds.measurable_Φ_omega t ω) hB)]; rfl
  simp_rw [hind]; exact lintegral_indicator_one ((rds.measurable_Φ_state t x) hB)

/-- Giry measurability of `rds.transferOp t : ProbabilityMeasure M → ProbabilityMeasure M`. -/
@[fun_prop]
theorem measurable_transferOp (t : T) : Measurable (rds.transferOp t) := by
  refine (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_).subtype_mk
  have hpre : MeasurableSet (Function.uncurry (rds.Φ t) ⁻¹' B) := (rds.measurable_Φ_uncurry t) hB
  have hfun : (fun π : ProbabilityMeasure M ↦ (rds.transferOp t π : Measure M) B) =
      fun π : ProbabilityMeasure M ↦
        ((rds.p : Measure Ω).prod (π : Measure M)) (Function.uncurry (rds.Φ t) ⁻¹' B) := by
    ext π; rw [toMeasure_transferOp, Measure.map_apply (rds.measurable_Φ_uncurry t) hB]
  change Measurable fun π : ProbabilityMeasure M ↦ (rds.transferOp t π : Measure M) B
  rw [hfun]
  exact (Measure.measurable_coe hpre).comp
    (ProbabilityMeasure.measurable_fun_prod.comp (measurable_const.prodMk measurable_id))

private theorem lintegral_transferOp_bcnn [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (π : ProbabilityMeasure M) (f : M →ᵇ ℝ≥0) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂(rds.transferOp t π : Measure M) =
      ∫⁻ ω, (∫⁻ x, (f (rds.Φ t ω x) : ℝ≥0∞) ∂(π : Measure M)) ∂(rds.p : Measure Ω) := by
  have hf : Measurable (fun x : M ↦ (f x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  rw [toMeasure_transferOp, lintegral_map hf (rds.measurable_Φ_uncurry t),
    lintegral_prod (fun q : Ω × M ↦ (f (Function.uncurry (rds.Φ t) q) : ℝ≥0∞))
      (hf.comp (rds.measurable_Φ_uncurry t)).aemeasurable]
  rfl

/-- Sequential Feller continuity of `rds.transferOp t` under almost-sure continuity of
`x ↦ rds.Φ t ω x`. -/
theorem seqContinuous_transferOp_of_ae_continuous [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (hcont : ∀ᵐ ω ∂(rds.p : Measure Ω), Continuous (rds.Φ t ω)) :
    SeqContinuous (rds.transferOp t) := by
  intro πs π hπ
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; intro f
  simp only [Function.comp_apply, rds.lintegral_transferOp_bcnn]
  have hf : Measurable (fun x : M ↦ (f x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  refine tendsto_lintegral_of_dominated_convergence (fun _ : Ω ↦ edist 0 f)
    (fun _ ↦ (hf.comp (rds.measurable_Φ_uncurry t)).lintegral_prod_right') ?_ (by simp) ?_
  · intro n; refine ae_of_all _ fun ω ↦ ?_
    calc
      ∫⁻ x, (f (rds.Φ t ω x) : ℝ≥0∞) ∂(πs n : Measure M)
        ≤ ∫⁻ _, edist 0 f ∂(πs n : Measure M) :=
          lintegral_mono fun x ↦ f.apply_le_edist_zero (rds.Φ t ω x)
      _ = edist 0 f := by simp
  · filter_upwards [hcont] with ω hω
    exact ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hπ
      (f.compContinuous ⟨rds.Φ t ω, hω⟩)

/-- Feller continuity of `rds.transferOp t` when `ProbabilityMeasure M` is sequential (for instance
on any Polish or separable pseudometrizable space `M`) and `rds.Φ t ω` is a.s. continuous. -/
theorem continuous_transferOp_of_ae_continuous [TopologicalSpace M] [OpensMeasurableSpace M]
    [SequentialSpace (ProbabilityMeasure M)] (t : T)
    (hcont : ∀ᵐ ω ∂(rds.p : Measure Ω), Continuous (rds.Φ t ω)) :
    Continuous (rds.transferOp t) :=
  continuous_iff_seqContinuous.mpr (rds.seqContinuous_transferOp_of_ae_continuous t hcont)

end TransferOperator

/-! ### Stochastic Koopman Operator (SKO) -/

section SKO

variable {T Ω M 𝕜 : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M] [RCLike 𝕜]
  (rds : RandomDynamicalSystem T Ω M)

/-- The Stochastic Koopman Operator $(\mathcal{S}_t \hat{h})(x) = \int_\Omega \hat{h}(\Phi_t(\omega,
x)) \, dp(\omega)$ averaging a state observable over `rds.p`. -/
noncomputable def sko (t : T) (ĥ : M → 𝕜) (x : M) : 𝕜 := ∫ ω, ĥ (rds.Φ t ω x) ∂(rds.p : Measure Ω)

/-- Function-level unfolding identity for `sko`. -/
theorem sko_def (t : T) (ĥ : M → 𝕜) :
    rds.sko t ĥ = fun x ↦ ∫ ω, ĥ (rds.Φ t ω x) ∂(rds.p : Measure Ω) := by rfl

/-- Pointwise evaluation of `sko`. -/
@[simp, grind =]
theorem sko_apply (t : T) (ĥ : M → 𝕜) (x : M) :
    rds.sko t ĥ x = ∫ ω, ĥ (rds.Φ t ω x) ∂(rds.p : Measure Ω) := by rfl

/-- At time `0`, `sko` acts as the identity on every function `M → 𝕜`. -/
@[simp, grind =]
theorem sko_zero (ĥ : M → 𝕜) : rds.sko 0 ĥ = ĥ := by ext x; simp

/-- At time `0`, `rds.sko 0` is the identity operator on `M → 𝕜`. -/
theorem sko_zero_eq_id : rds.sko 0 = (id : (M → 𝕜) → (M → 𝕜)) := funext rds.sko_zero

/-- `sko` fixes constant observables at all times `t`. -/
@[simp]
theorem sko_const (t : T) (c : 𝕜) : rds.sko t (fun _ ↦ c) = fun _ ↦ c := by ext x; simp

/-- Scalar-multiplication linearity of `sko`. -/
theorem sko_smul_fun (t : T) (c : 𝕜) (ĥ : M → 𝕜) : rds.sko t (c • ĥ) = c • rds.sko t ĥ := by
  ext x; exact integral_smul c fun ω ↦ ĥ (rds.Φ t ω x)

/-- Additivity of `sko` on observables whose compositions with `rds.Φ t · x` are integrable. -/
theorem sko_add_fun_of_integrable (t : T) {ĥ₁ ĥ₂ : M → 𝕜}
    (h₁ : ∀ x, Integrable (fun ω ↦ ĥ₁ (rds.Φ t ω x)) (rds.p : Measure Ω))
    (h₂ : ∀ x, Integrable (fun ω ↦ ĥ₂ (rds.Φ t ω x)) (rds.p : Measure Ω)) :
    rds.sko t (ĥ₁ + ĥ₂) = rds.sko t ĥ₁ + rds.sko t ĥ₂ := by
  ext x; exact integral_add (h₁ x) (h₂ x)

/-- Additivity of `sko` on bounded measurable state observables. -/
theorem sko_add_fun (t : T) {ĥ₁ ĥ₂ : M → 𝕜}
    (h₁ : IsBoundedMeasurable ĥ₁) (h₂ : IsBoundedMeasurable ĥ₂) :
    rds.sko t (ĥ₁ + ĥ₂) = rds.sko t ĥ₁ + rds.sko t ĥ₂ :=
  rds.sko_add_fun_of_integrable t
    (fun x ↦ (h₁.comp_measurable (rds.measurable_Φ_state t x)).integrable _)
    (fun x ↦ (h₂.comp_measurable (rds.measurable_Φ_state t x)).integrable _)

/-- Pointwise supremum-norm contraction bound `‖rds.sko t ĥ x‖ ≤ C` when `∀ y, ‖ĥ y‖ ≤ C`. -/
theorem norm_sko_le (t : T) {ĥ : M → 𝕜} {C : ℝ} (hC : ∀ y, ‖ĥ y‖ ≤ C) (x : M) :
    ‖rds.sko t ĥ x‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := (rds.p : Measure Ω))
    (f := fun ω ↦ ĥ (rds.Φ t ω x)) (C := C) (ae_of_all _ fun ω ↦ hC (rds.Φ t ω x))

/-- `sko` maps bounded measurable observables to bounded measurable observables. -/
theorem isBoundedMeasurable_sko (t : T) {ĥ : M → 𝕜} (hĥ : IsBoundedMeasurable ĥ) :
    IsBoundedMeasurable (rds.sko t ĥ) := by
  refine ⟨((hĥ.1.comp (rds.measurable_Φ_uncurry t)).stronglyMeasurable).integral_prod_left'
    |>.measurable, ?_⟩
  obtain ⟨C, hC⟩ := hĥ.2; exact ⟨C, rds.norm_sko_le t hC⟩

/-- Action of `sko` bundled on `BoundedMeasurableObs M 𝕜` as a `𝕜`-linear map. -/
noncomputable def skoLinearMap (t : T) :
    BoundedMeasurableObs M 𝕜 →ₗ[𝕜] BoundedMeasurableObs M 𝕜 where
  toFun ĥ := ⟨rds.sko t ĥ, rds.isBoundedMeasurable_sko t ĥ.isBoundedMeasurable⟩
  map_add' ĥ₁ ĥ₂ := by
    ext x; simp only [BoundedMeasurableObs.coe_mk, BoundedMeasurableObs.coe_add]
    exact congrFun (rds.sko_add_fun t ĥ₁.isBoundedMeasurable ĥ₂.isBoundedMeasurable) x
  map_smul' c ĥ := by
    ext x; simp only [BoundedMeasurableObs.coe_mk, BoundedMeasurableObs.coe_smul, RingHom.id_apply]
    exact congrFun (rds.sko_smul_fun t c ĥ) x

/-- Duality `∫ y, ĥ y ∂(T_t π) = ∫ x, (S_t ĥ)(x) ∂π` between `transferOp` and `sko`. -/
theorem integral_transferOp_eq_integral_sko (t : T) {ĥ : M → 𝕜} (hĥ : IsBoundedMeasurable ĥ)
    (π : ProbabilityMeasure M) :
    ∫ y, ĥ y ∂(rds.transferOp t π : Measure M) = ∫ x, rds.sko t ĥ x ∂(π : Measure M) := by
  have hcomp : IsBoundedMeasurable (fun q : Ω × M ↦ ĥ (Function.uncurry (rds.Φ t) q)) :=
    hĥ.comp_measurable (rds.measurable_Φ_uncurry t)
  rw [toMeasure_transferOp,
    integral_map (rds.measurable_Φ_uncurry t).aemeasurable hĥ.1.aestronglyMeasurable,
    integral_prod_symm (fun q : Ω × M ↦ ĥ (Function.uncurry (rds.Φ t) q)) (hcomp.integrable _)]
  rfl

/-- Evaluating `sko` at `x` coincides with integrating against `T_t(δ_x)`. -/
theorem sko_eq_integral_transferOp_dirac (t : T) {ĥ : M → 𝕜} (hĥ : IsBoundedMeasurable ĥ) (x : M) :
    rds.sko t ĥ x = ∫ y, ĥ y ∂(rds.transferOp t (diracProba x) : Measure M) := by
  rw [rds.transferOp_dirac t x, ProbabilityMeasure.toMeasure_map,
    integral_map (rds.measurable_Φ_state t x).aemeasurable hĥ.1.aestronglyMeasurable]
  rfl

/-- Reversed-order semigroup identity `S_{t + s} ĥ = S_s (S_t ĥ)` for a Markov RDS. -/
theorem sko_add_swap [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {ĥ : M → 𝕜} (hĥ : IsBoundedMeasurable ĥ) :
    rds.sko (t + s) ĥ = rds.sko s (rds.sko t ĥ) := by
  ext x
  rw [rds.sko_eq_integral_transferOp_dirac (t + s) hĥ x,
    rds.transferOp_add_apply ht hs (diracProba x),
    rds.integral_transferOp_eq_integral_sko t hĥ (rds.transferOp s (diracProba x)),
    ← rds.sko_eq_integral_transferOp_dirac s (rds.isBoundedMeasurable_sko t hĥ) x]

/-- Semigroup property `S_{t + s} ĥ = S_t (S_s ĥ)` of `sko` for a Markov RDS. -/
theorem sko_add [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {ĥ : M → 𝕜} (hĥ : IsBoundedMeasurable ĥ) :
    rds.sko (t + s) ĥ = rds.sko t (rds.sko s ĥ) := by
  rw [add_comm t s, rds.sko_add_swap hs ht hĥ]

/-- Commutativity `S_t (S_s ĥ) = S_s (S_t ĥ)` of `sko` for a Markov RDS. -/
theorem sko_comm [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {ĥ : M → 𝕜} (hĥ : IsBoundedMeasurable ĥ) :
    rds.sko t (rds.sko s ĥ) = rds.sko s (rds.sko t ĥ) := by
  rw [← rds.sko_add ht hs hĥ, rds.sko_add_swap ht hs hĥ]

end SKO

end RandomDynamicalSystem

/-! ### Distributional Koopman Operator (DKO) -/

/-- Space of bounded continuous real-valued observables on `ProbabilityMeasure M`. -/
abbrev DKOObservable (M : Type*) [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] : Type _ :=
  ProbabilityMeasure M →ᵇ ℝ

namespace RandomDynamicalSystem

section DKO

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
  (rds : RandomDynamicalSystem T Ω M)

/-- Pointwise Distributional Koopman Operator $(\mathcal{D}_t h)(\pi) = h(T_t(\pi))$. -/
noncomputable def dkoRaw {α : Type*} (t : T) (h : ProbabilityMeasure M → α)
    (π : ProbabilityMeasure M) : α := h (rds.transferOp t π)

/-- Function-level unfolding identity for `dkoRaw`. -/
theorem dkoRaw_def {α : Type*} (t : T) (h : ProbabilityMeasure M → α) :
    rds.dkoRaw t h = h ∘ rds.transferOp t := by rfl

/-- Pointwise evaluation of `dkoRaw`. -/
@[simp, grind =]
theorem dkoRaw_apply {α : Type*} (t : T) (h : ProbabilityMeasure M → α)
    (π : ProbabilityMeasure M) : rds.dkoRaw t h π = h (rds.transferOp t π) := by rfl

/-- At time `0`, `dkoRaw` acts as the identity on observables. -/
@[simp, grind =]
theorem dkoRaw_zero {α : Type*} (h : ProbabilityMeasure M → α) : rds.dkoRaw 0 h = h := by
  ext π; simp

/-- Linear-combination identity $\mathcal{D}_t(\alpha h + \beta g) = \alpha \mathcal{D}_t h +
\beta \mathcal{D}_t g$ for `dkoRaw`. -/
theorem dkoRaw_linearCombo {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (t : T) (a b : R) (h g : ProbabilityMeasure M → E) :
    rds.dkoRaw t (a • h + b • g) = a • rds.dkoRaw t h + b • rds.dkoRaw t g := by rfl

/-- Composition order `D_{t + s} h = D_s (D_t h)` induced directly by `T_{t + s} = T_t ∘ T_s`. -/
theorem dkoRaw_add_swap {α : Type*} [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : ProbabilityMeasure M → α) :
    rds.dkoRaw (t + s) h = rds.dkoRaw s (rds.dkoRaw t h) := by
  ext π; simp [rds.transferOp_add_apply ht hs π]

/-- Semigroup property `D_{t + s} = D_t ∘ D_s` of `dkoRaw` for a Markov RDS. -/
theorem dkoRaw_add {α : Type*} [IsMarkovRDS rds] {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    rds.dkoRaw (t + s) = (rds.dkoRaw t : (ProbabilityMeasure M → α) → _) ∘ rds.dkoRaw s := by
  ext h π; rw [add_comm t s, rds.dkoRaw_add_swap hs ht h]; rfl

/-- When `rds.transferOp t` is weakly continuous (Feller), the Distributional Koopman Operator
defines a bounded linear operator `DKOObservable M →L[ℝ] DKOObservable M`. -/
noncomputable def dkoFeller [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (ht : Continuous (rds.transferOp t)) :
    DKOObservable M →L[ℝ] DKOObservable M :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ h.compContinuous ⟨rds.transferOp t, ht⟩
      map_add' := fun h g ↦ by ext π; rfl
      map_smul' := fun c h ↦ by ext π; rfl }
    1 (fun h ↦ by simpa using h.norm_compContinuous_le ⟨rds.transferOp t, ht⟩)

/-- Underlying bounded continuous function of `rds.dkoFeller t ht h`. -/
theorem dkoFeller_def [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (ht : Continuous (rds.transferOp t)) (h : DKOObservable M) :
    rds.dkoFeller t ht h = h.compContinuous ⟨rds.transferOp t, ht⟩ := by rfl

/-- Pointwise evaluation of `dkoFeller` at a probability distribution `π`. -/
@[simp, grind =]
theorem dkoFeller_apply [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (ht : Continuous (rds.transferOp t)) (h : DKOObservable M)
    (π : ProbabilityMeasure M) : rds.dkoFeller t ht h π = h (rds.transferOp t π) := by rfl

/-- Coercing `rds.dkoFeller t ht h` to a function agrees with `rds.dkoRaw t h`. -/
theorem coe_dkoFeller [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (ht : Continuous (rds.transferOp t)) (h : DKOObservable M) :
    (rds.dkoFeller t ht h : ProbabilityMeasure M → ℝ) = rds.dkoRaw t h := by rfl

/-- Supremum-norm contraction bound `‖rds.dkoFeller t ht h‖ ≤ ‖h‖`. -/
theorem norm_dkoFeller_apply_le [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (ht : Continuous (rds.transferOp t)) (h : DKOObservable M) :
    ‖rds.dkoFeller t ht h‖ ≤ ‖h‖ := by
  exact h.norm_compContinuous_le ⟨rds.transferOp t, ht⟩

/-- Operator-norm bound `‖rds.dkoFeller t ht‖ ≤ 1`. -/
theorem norm_dkoFeller_le [TopologicalSpace M] [OpensMeasurableSpace M]
    (t : T) (ht : Continuous (rds.transferOp t)) :
    ‖rds.dkoFeller t ht‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- At time `0`, `dkoFeller` is the identity continuous linear operator on `DKOObservable M`. -/
@[simp]
theorem dkoFeller_zero [TopologicalSpace M] [OpensMeasurableSpace M]
    (h0 : Continuous (rds.transferOp 0)) :
    rds.dkoFeller 0 h0 = ContinuousLinearMap.id ℝ (DKOObservable M) := by ext h π; simp

/-- Semigroup property `D_{t + s} = D_t ∘L D_s` of `dkoFeller` for a Markov RDS. -/
theorem dkoFeller_add [TopologicalSpace M] [OpensMeasurableSpace M] [IsMarkovRDS rds]
    {t s : T} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hts_cont : Continuous (rds.transferOp (t + s)))
    (ht_cont : Continuous (rds.transferOp t))
    (hs_cont : Continuous (rds.transferOp s)) :
    rds.dkoFeller (t + s) hts_cont =
      (rds.dkoFeller t ht_cont).comp (rds.dkoFeller s hs_cont) := by
  ext h π
  change rds.dkoRaw (t + s) h π = rds.dkoRaw t (rds.dkoRaw s h) π
  exact congrFun (congrFun (rds.dkoRaw_add ht hs) h) π

end DKO

end RandomDynamicalSystem

end Papers.arxiv_2504_11643
