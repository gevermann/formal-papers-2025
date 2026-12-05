module

public import Papers.arxiv_2512_17071.InverseLimitGraphing

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Integral.PiSystem

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Edge Stabilization and Finite-Level Conditional Expectation

Formalizes Borel–Cantelli edge stabilization for sequences of finite circulations (Section 3.3)
and the finite-level conditional expectation approximation `γ_n` in `L^2(η)` (Section 3.4) of
Kun–Tóth (`arXiv:2512.17071`):

1. **Edge-function lifts (`liftEdgeFun`)**: measurability, `L^p` membership, and exact `L^2`
   inner-product and norm isometry with `finiteEdgeInner` / `finiteEdgeNorm`.
2. **Borel–Cantelli edge stabilization (`stabilizedEdgeLimit`)**: a.e. and `L^2` convergence of
   stabilizing finite circulations to a graphing circulation (`isCirculation_stabilizedEdgeLimit`).
3. **Conditional expectation (`levelCondExp`, `edgeCondExp`)**: orthogonality to level-`n`
   Koopman pullbacks, best `L^2` approximation, `L^2` convergence `edgeCondExp_tendsto_L2`, and
   antisymmetry (`levelCondExp_swap`, `edgeCondExp_swap`).

Proven under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Papers.arxiv_2512_17071

namespace Papers.arxiv_2512_17071

section EdgeFunctionLifts

/-- Lift an edge function `φ : V m × V m → ℝ` at finite level `m` to the inverse limit
`InvLimVert V f × InvLimVert V f` via `(p.1.1 m, p.2.1 m)`. -/
def liftEdgeFun {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ) (φ : V m × V m → ℝ)
    (p : InvLimVert V f × InvLimVert V f) : ℝ :=
  φ (p.1.1 m, p.2.1 m)

lemma liftEdgeFun_def {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (φ : V m × V m → ℝ) :
    liftEdgeFun f m φ = fun p : InvLimVert V f × InvLimVert V f ↦ φ (p.1.1 m, p.2.1 m) := by rfl

@[simp, grind =] lemma liftEdgeFun_apply {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (φ : V m × V m → ℝ) (p : InvLimVert V f × InvLimVert V f) :
    liftEdgeFun f m φ p = φ (p.1.1 m, p.2.1 m) := by rfl

@[simp] lemma liftEdgeFun_zero {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ) :
    liftEdgeFun f m (0 : V m × V m → ℝ) = 0 := by ext p; simp [liftEdgeFun_apply]

lemma liftEdgeFun_add {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (φ ψ : V m × V m → ℝ) :
    liftEdgeFun f m (φ + ψ) = liftEdgeFun f m φ + liftEdgeFun f m ψ := by
  ext p; simp [liftEdgeFun_apply]

lemma liftEdgeFun_sub {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (φ ψ : V m × V m → ℝ) :
    liftEdgeFun f m (φ - ψ) = liftEdgeFun f m φ - liftEdgeFun f m ψ := by
  ext p; simp [liftEdgeFun_apply]

lemma liftEdgeFun_smul {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ) (c : ℝ)
    (φ : V m × V m → ℝ) :
    liftEdgeFun f m (c • φ) = c • liftEdgeFun f m φ := by
  ext p; simp [liftEdgeFun_apply]

lemma liftEdgeFun_mul {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) (m : ℕ)
    (φ ψ : V m × V m → ℝ) :
    liftEdgeFun f m (φ * ψ) = liftEdgeFun f m φ * liftEdgeFun f m ψ := by
  ext p; simp [liftEdgeFun_apply]

lemma liftEdgeFun_comp_bond {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n) {m n : ℕ}
    (hmn : m ≤ n) (φ : V m × V m → ℝ) :
    liftEdgeFun f m φ =
      liftEdgeFun f n (fun q : V n × V n ↦ φ (bondSeq f hmn q.1, bondSeq f hmn q.2)) := by
  ext p; simp only [liftEdgeFun_apply, p.1.bond hmn, p.2.bond hmn]

lemma measurable_liftEdgeFun {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)]
    (f : ∀ n, V (n + 1) → V n) (m : ℕ) (φ : V m × V m → ℝ) :
    Measurable (liftEdgeFun f m φ) :=
  (Measurable.of_discrete (f := φ)).comp
    (((Topology.DirectedInverseLimit.measurable_proj m).comp measurable_fst).prodMk
      ((Topology.DirectedInverseLimit.measurable_proj m).comp measurable_snd))

theorem integral_edgeLevelMeasure {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (m : ℕ) (φ : V m × V m → ℝ) :
    ∫ q, φ q ∂edgeLevelMeasure G m = finiteEdgeInner (G m) φ (fun _ ↦ 1) := by
  classical
  rw [edgeLevelMeasure_def, finiteEdgeInner_def]
  by_cases h0 : dirEdgeCount (G m) = 0
  · simp [h0]
  · rw [ite_eq_right h0, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ← integral_indicator MeasurableSet.of_discrete, integral_count,
      Fintype.sum_prod_type, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : (G m).Adj u v <;> simp [Set.indicator, huv]

section EdgeMeasureLifts

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

lemma isFiniteMeasure_invLimEdgeMeasure (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) : IsFiniteMeasure (invLimEdgeMeasure G f hprop) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set (InvLimVert V f × InvLimVert V f)) =
      {p | (p.1.1 0, p.2.1 0) ∈ (Set.univ : Set (V 0 × V 0))} by ext; simp,
    invLimEdgeMeasure_proj hprop 0 Set.univ, Set.univ_inter, ← dirEdgeCount_eq_ncard_adjSet]
  by_cases h0 : dirEdgeCount (G 0) = 0
  · simp [h0]
  · rw [ENNReal.div_self (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _)]
    exact ENNReal.one_lt_top

lemma memLp_liftEdgeFun (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (m : ℕ) (φ : V m × V m → ℝ) (p : ℝ≥0∞) :
    MemLp (liftEdgeFun f m φ) p (invLimEdgeMeasure G f hprop) := by
  have _ := isFiniteMeasure_invLimEdgeMeasure G f hprop
  refine MemLp.of_bound (measurable_liftEdgeFun f m φ).aestronglyMeasurable
    (∑ q : V m × V m, |φ q|) (ae_of_all _ fun e ↦ ?_)
  rw [Real.norm_eq_abs, liftEdgeFun_apply]
  exact Finset.single_le_sum (fun q _ ↦ abs_nonneg (φ q)) (Finset.mem_univ (e.1.1 m, e.2.1 m))

theorem integral_liftEdgeFun_eq_edgeLevelMeasure (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ)
    (φ : V m × V m → ℝ) :
    ∫ p, liftEdgeFun f m φ p ∂invLimEdgeMeasure G f hprop =
      ∫ q, φ q ∂edgeLevelMeasure G m := by
  have hmp := measurePreserving_proj_edge hprop m
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (Measurable.of_discrete (f := φ)).aestronglyMeasurable]
  simp only [liftEdgeFun_apply]

theorem integral_liftEdgeFun_eq_finiteEdgeInner (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ)
    (φ : V m × V m → ℝ) :
    ∫ p, liftEdgeFun f m φ p ∂invLimEdgeMeasure G f hprop =
      finiteEdgeInner (G m) φ (fun _ ↦ 1) :=
  (integral_liftEdgeFun_eq_edgeLevelMeasure G f hprop m φ).trans (integral_edgeLevelMeasure G m φ)

theorem integral_liftEdgeFun_mul_eq_finiteEdgeInner (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ)
    (φ ψ : V m × V m → ℝ) :
    ∫ p, liftEdgeFun f m φ p * liftEdgeFun f m ψ p ∂invLimEdgeMeasure G f hprop =
      finiteEdgeInner (G m) φ ψ := by
  rw [show (fun p ↦ liftEdgeFun f m φ p * liftEdgeFun f m ψ p) = liftEdgeFun f m (φ * ψ) from
    (liftEdgeFun_mul f m φ ψ).symm, integral_liftEdgeFun_eq_finiteEdgeInner]
  classical
  simp only [finiteEdgeInner_def, Pi.mul_apply, mul_one]

theorem inner_toLp_liftEdgeFun_eq_finiteEdgeInner (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ)
    (φ ψ : V m × V m → ℝ) :
    @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
      ((memLp_liftEdgeFun G f hprop m φ 2).toLp (liftEdgeFun f m φ))
      ((memLp_liftEdgeFun G f hprop m ψ 2).toLp (liftEdgeFun f m ψ)) =
      finiteEdgeInner (G m) φ ψ := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun p ↦ @inner ℝ ℝ _
      (((memLp_liftEdgeFun G f hprop m φ 2).toLp (liftEdgeFun f m φ)) p)
      (((memLp_liftEdgeFun G f hprop m ψ 2).toLp (liftEdgeFun f m ψ)) p)) =ᵐ[
        invLimEdgeMeasure G f hprop] fun p ↦ liftEdgeFun f m φ p * liftEdgeFun f m ψ p := by
    filter_upwards [(memLp_liftEdgeFun G f hprop m φ 2).coeFn_toLp,
      (memLp_liftEdgeFun G f hprop m ψ 2).coeFn_toLp] with p hp hq
    rw [RCLike.inner_apply, conj_trivial, hp, hq, mul_comm]
  rw [integral_congr_ae hae]
  exact integral_liftEdgeFun_mul_eq_finiteEdgeInner G f hprop m φ ψ

theorem norm_toLp_liftEdgeFun_eq_finiteEdgeNorm (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (m : ℕ)
    (φ : V m × V m → ℝ) :
    ‖(memLp_liftEdgeFun G f hprop m φ 2).toLp (liftEdgeFun f m φ)‖ =
      finiteEdgeNorm (G m) φ := by
  rw [norm_eq_sqrt_real_inner, inner_toLp_liftEdgeFun_eq_finiteEdgeInner,
    finiteEdgeNorm_def, finiteEdgeNormSq_def]

end EdgeMeasureLifts

end EdgeFunctionLifts

section BorelCantelliEdgeStabilization

private lemma isFiniteMeasure_edgeLevelMeasure {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    (G : ∀ n, SimpleGraph (V n)) (n : ℕ) : IsFiniteMeasure (edgeLevelMeasure G n) := by
  refine ⟨?_⟩
  rw [edgeLevelMeasure_apply, Set.univ_inter, ← dirEdgeCount_eq_ncard_adjSet]
  by_cases h0 : dirEdgeCount (G n) = 0
  · simp [h0]
  · rw [ENNReal.div_self (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _)]
    exact ENNReal.one_lt_top

/-- Pointwise stabilization limit of a sequence of finite-level edge functions `α n` along
`InvLimVert V f × InvLimVert V f` (`0` on the null set where the sequence does not eventually
stabilize). -/
noncomputable def stabilizedEdgeLimit {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    (α : ∀ n, V n × V n → ℝ) (p : InvLimVert V f × InvLimVert V f) : ℝ := by
  classical
  exact if h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → liftEdgeFun f n (α n) p = liftEdgeFun f N (α N) p
    then liftEdgeFun f h.choose (α h.choose) p else 0

lemma stabilizedEdgeLimit_def {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    (α : ∀ n, V n × V n → ℝ) (p : InvLimVert V f × InvLimVert V f) :
    stabilizedEdgeLimit f α p = by
      classical
      exact if h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → liftEdgeFun f n (α n) p = liftEdgeFun f N (α N) p
        then liftEdgeFun f h.choose (α h.choose) p else 0 := by rfl

lemma stabilizedEdgeLimit_eq_of_eventually_const {V : ℕ → Type*} (f : ∀ n, V (n + 1) → V n)
    (α : ∀ n, V n × V n → ℝ) {p : InvLimVert V f × InvLimVert V f} {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n → liftEdgeFun f n (α n) p = liftEdgeFun f N (α N) p) :
    stabilizedEdgeLimit f α p = liftEdgeFun f N (α N) p := by
  classical
  rw [stabilizedEdgeLimit_def]; split_ifs with hex
  · exact (hex.choose_spec (max N hex.choose) (le_max_right _ _)).symm.trans
      (hN (max N hex.choose) (le_max_left _ _))
  · exact absurd ⟨N, hN⟩ hex

lemma measurable_stabilizedEdgeLimit {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    [∀ n, MeasurableSingletonClass (V n)] [∀ n, Countable (V n)]
    (f : ∀ n, V (n + 1) → V n) (α : ∀ n, V n × V n → ℝ) :
    Measurable (stabilizedEdgeLimit f α) := by
  classical
  let T : ℕ → Set (InvLimVert V f × InvLimVert V f) := fun N ↦
    {p | ∀ n : ℕ, N ≤ n → liftEdgeFun f n (α n) p = liftEdgeFun f N (α N) p}
  have hTm : ∀ N, MeasurableSet (T N) := fun N ↦ by
    rw [show T N = ⋂ (n : ℕ) (_ : N ≤ n),
        {p | liftEdgeFun f n (α n) p - liftEdgeFun f N (α N) p = 0} by ext p; simp [T, sub_eq_zero]]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_liftEdgeFun f n (α n)).sub (measurable_liftEdgeFun f N (α N)))
        (measurableSet_singleton 0)
  let E : ℕ → Set (InvLimVert V f × InvLimVert V f) := fun N ↦ T N \ ⋃ k < N, T k
  have hnot_zero : ∀ p, (¬ ∃ N, p ∈ T N) → stabilizedEdgeLimit f α p = 0 := fun p hex ↦ by
    rw [stabilizedEdgeLimit_def]; split_ifs with h
    · exact absurd h hex
    · rfl
  intro s hs
  have hpre : stabilizedEdgeLimit f α ⁻¹' s =
      (⋃ N : ℕ, E N ∩ liftEdgeFun f N (α N) ⁻¹' s) ∪
        ((⋃ N : ℕ, T N)ᶜ ∩ if 0 ∈ s then Set.univ else ∅) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    constructor
    · intro hp
      by_cases hex : ∃ N, p ∈ T N
      · have hpE : p ∈ E (Nat.find hex) :=
          ⟨Nat.find_spec hex, by
            simp only [Set.mem_iUnion, not_exists]
            exact fun _ hk ↦ Nat.find_min hex hk⟩
        refine Or.inl ⟨Nat.find hex, hpE, ?_⟩
        rwa [← stabilizedEdgeLimit_eq_of_eventually_const f α hpE.1]
      · refine Or.inr ⟨fun ⟨N, hN⟩ ↦ hex ⟨N, hN⟩, ?_⟩
        rw [hnot_zero p hex] at hp; simp [hp]
    · rintro (⟨N, hEN, hNs⟩ | ⟨hnotT, h0⟩)
      · rwa [stabilizedEdgeLimit_eq_of_eventually_const f α hEN.1]
      · rw [hnot_zero p (by simpa [T] using hnotT)]
        by_cases hmem : 0 ∈ s
        · exact hmem
        · simp [hmem] at h0
  rw [hpre]
  refine (MeasurableSet.iUnion fun N ↦
    ((hTm N).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hTm k)).inter
      (measurable_liftEdgeFun f N (α N) hs)).union ((MeasurableSet.iUnion hTm).compl.inter ?_)
  split_ifs <;> simp

private lemma liftEdgeFun_eventually_const_of_not_mem {V : ℕ → Type*} {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {p : InvLimVert V f × InvLimVert V f} (hpadj : p ∈ (invLimGraph G f).adjSet) {N : ℕ}
    (hN : ∀ n, N ≤ n → p.1.1 (n + 1) ∉ U n ∧ p.2.1 (n + 1) ∉ U n) :
    ∀ n, N ≤ n → liftEdgeFun f n (α n) p = liftEdgeFun f N (α N) p := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot := hN (N + k) (Nat.le_add_right N k)
    have hadj : (G (N + k + 1)).Adj (p.1.1 (N + k + 1)) (p.2.1 (N + k + 1)) :=
      (invLimGraph_adj G f).mp hpadj (N + k + 1)
    have hb1 : f (N + k) (p.1.1 (N + k + 1)) = p.1.1 (N + k) := by
      rw [← bondSeq_succ_self f (N + k)]; exact p.1.bond (Nat.le_succ (N + k))
    have hb2 : f (N + k) (p.2.1 (N + k + 1)) = p.2.1 (N + k) := by
      rw [← bondSeq_succ_self f (N + k)]; exact p.2.bond (Nat.le_succ (N + k))
    rw [← Nat.add_assoc, liftEdgeFun_apply, hstab (N + k) _ _ hadj hnot.1 hnot.2, hb1, hb2]
    exact ih (Nat.le_add_right N k)

section EdgeStabilization

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

private lemma ae_mem_adjSet_invLim (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) :
    ∀ᵐ p ∂invLimEdgeMeasure G f hprop, p ∈ (invLimGraph G f).adjSet :=
  ae_iff.mpr (invLimEdgeMeasure_compl_adjSet G f hprop)

private lemma invLimEdgeMeasure_fst_mem_le {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (n : ℕ) (U : Set (V (n + 1))) :
    invLimEdgeMeasure G f hprop {p : InvLimVert V f × InvLimVert V f | p.1.1 (n + 1) ∈ U} ≤
      vertexLevelMeasure V (n + 1) U := by
  classical
  have hset : {p : InvLimVert V f × InvLimVert V f | p.1.1 (n + 1) ∈ U} =
      {p | (p.1.1 (n + 1), p.2.1 (n + 1)) ∈ U ×ˢ (Set.univ : Set (V (n + 1)))} := by ext p; simp
  rw [hset, invLimEdgeMeasure_proj hprop (n + 1), vertexLevelMeasure_apply]
  by_cases hd0 : d = 0
  · have hemp : U ×ˢ (Set.univ : Set (V (n + 1))) ∩ {p | (G (n + 1)).Adj p.1 p.2} = ∅ := by
      ext ⟨u, v⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]; intro _ huv
      have hpos := (Set.ncard_pos (Set.toFinite ((G (n + 1)).neighborSet u))).mpr ⟨v, huv⟩
      have hzero := isDProperSeq_reg hprop (n + 1) u; omega
    simp [hemp]
  · have hcard : ((U ×ˢ Set.univ ∩ {q : V (n + 1) × V (n + 1) | (G (n + 1)).Adj q.1 q.2}).ncard :
        ℝ≥0∞) = (d : ℝ≥0∞) * (U.ncard : ℝ≥0∞) := by
      rw [← finite_adj_sum_eq_ncard (G (n + 1)) U Set.univ]
      have hterm : ∀ u : V (n + 1), U.indicator
          (fun u ↦ (((G (n + 1)).neighborSet u ∩ Set.univ).ncard : ℝ≥0∞)) u =
          U.indicator (fun _ ↦ (d : ℝ≥0∞)) u := fun u ↦ by
        by_cases hu : u ∈ U
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.inter_univ,
            isDProperSeq_reg hprop (n + 1) u]
        · simp [hu]
      simp_rw [hterm]
      rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
        ← Set.ncard_coe_finset,
        show ((Finset.univ.filter (· ∈ U) : Finset (V (n + 1))) : Set (V (n + 1))) = U from
          by ext; simp]
    rw [hcard, dirEdgeCount_eq_mul_of_regular (G (n + 1)) (isDProperSeq_reg hprop (n + 1)),
      Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd0)
        (ENNReal.natCast_ne_top d)]

private lemma invLimEdgeMeasure_snd_mem_le {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (n : ℕ) (U : Set (V (n + 1))) :
    invLimEdgeMeasure G f hprop {p : InvLimVert V f × InvLimVert V f | p.2.1 (n + 1) ∈ U} ≤
      vertexLevelMeasure V (n + 1) U := by
  have hm : MeasurableSet {p : InvLimVert V f × InvLimVert V f | p.1.1 (n + 1) ∈ U} :=
    ((Topology.DirectedInverseLimit.measurable_proj (n + 1)).comp measurable_fst)
      MeasurableSet.of_discrete
  rw [show {p : InvLimVert V f × InvLimVert V f | p.2.1 (n + 1) ∈ U} =
      Prod.swap ⁻¹' {p : InvLimVert V f × InvLimVert V f | p.1.1 (n + 1) ∈ U} by ext p; simp,
    ← Measure.map_apply measurable_swap hm, invLimEdgeMeasure_map_swap]
  exact invLimEdgeMeasure_fst_mem_le hprop n U

lemma ae_eventually_eq_of_stabilize_outside {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1)))
    (hsumm : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v)) :
    ∀ᵐ p ∂invLimEdgeMeasure G f hprop,
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → liftEdgeFun f n (α n) p = liftEdgeFun f N (α N) p := by
  let S : ℕ → Set (InvLimVert V f × InvLimVert V f) := fun n ↦
    {p | p.1.1 (n + 1) ∈ U n} ∪ {p | p.2.1 (n + 1) ∈ U n}
  have hsumU : (∑' n : ℕ, vertexLevelMeasure V (n + 1) (U n)) ≠ ∞ := by
    refine tsum_ennreal_ne_top_of_toReal_summable (fun n ↦ ?_) hsumm
    rw [vertexLevelMeasure_apply]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsumS : (∑' n : ℕ, invLimEdgeMeasure G f hprop (S n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hsumU) ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun n ↦ (measure_union_le _ _).trans
      ((add_le_add (invLimEdgeMeasure_fst_mem_le hprop n (U n))
        (invLimEdgeMeasure_snd_mem_le hprop n (U n))).trans_eq (two_mul _).symm)
  filter_upwards [MeasureTheory.ae_eventually_notMem hsumS,
    ae_mem_adjSet_invLim G f hprop] with p hp hpadj
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hp
  exact ⟨N, liftEdgeFun_eventually_const_of_not_mem α U hstab hpadj fun n hn ↦ by
    simpa [S] using hN n hn⟩

lemma ae_eventually_eq_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1)))
    (hsumm : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v)) :
    ∀ᵐ p ∂invLimEdgeMeasure G f hprop,
      ∀ᶠ n in atTop, liftEdgeFun f n (α n) p = stabilizedEdgeLimit f α p := by
  refine (ae_eventually_eq_of_stabilize_outside hprop α U hsumm hstab).mono fun p ⟨N, hN⟩ ↦ ?_
  rw [Filter.eventually_atTop]
  exact ⟨N, fun n hn ↦ (hN n hn).trans (stabilizedEdgeLimit_eq_of_eventually_const f α hN).symm⟩

theorem tendsto_ae_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1)))
    (hsumm : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v)) :
    ∀ᵐ p ∂invLimEdgeMeasure G f hprop,
      Tendsto (fun n ↦ liftEdgeFun f n (α n) p) atTop (𝓝 (stabilizedEdgeLimit f α p)) :=
  (ae_eventually_eq_stabilizedEdgeLimit hprop α U hsumm hstab).mono fun _ hp ↦
    tendsto_const_nhds.congr' (hp.mono fun _ h ↦ h.symm)

theorem memLp_stabilizedEdgeLimit_of_bound (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) (α : ∀ n, V n × V n → ℝ)
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M) (p : ℝ≥0∞) :
    MemLp (stabilizedEdgeLimit f α) p (invLimEdgeMeasure G f hprop) := by
  have _ := isFiniteMeasure_invLimEdgeMeasure G f hprop
  refine MemLp.of_bound (measurable_stabilizedEdgeLimit f α).aestronglyMeasurable (max M 0)
    ((ae_mem_adjSet_invLim G f hprop).mono fun q hq ↦ ?_)
  classical
  rw [Real.norm_eq_abs, stabilizedEdgeLimit_def]; split_ifs with hex
  · exact (hbound hex.choose _ _ ((invLimGraph_adj G f).mp hq hex.choose)).trans (le_max_left M 0)
  · rw [abs_zero]; exact le_max_right M 0

theorem tendsto_Lp_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1)))
    (hsumm : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M) :
    Tendsto (fun n : ℕ ↦ (memLp_liftEdgeFun G f hprop n (α n) 2).toLp (liftEdgeFun f n (α n)))
      atTop (𝓝 ((memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α))) := by
  have _ := isFiniteMeasure_invLimEdgeMeasure G f hprop
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hui : UnifIntegrable (fun n ↦ liftEdgeFun f n (α n)) 2 (invLimEdgeMeasure G f hprop) := by
    refine (unifIntegrable_const one_le_two ENNReal.ofNat_ne_top (memLp_const (max M 0))).ae_mono
      (fun n ↦ (measurable_liftEdgeFun f n (α n)).aestronglyMeasurable)
      fun n ↦ (ae_mem_adjSet_invLim G f hprop).mono fun q hq ↦ ?_
    rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right M 0),
      liftEdgeFun_apply]
    exact (hbound n _ _ ((invLimGraph_adj G f).mp hq n)).trans (le_max_left M 0)
  exact tendsto_Lp_finite_of_tendsto_ae one_le_two ENNReal.ofNat_ne_top
    (fun n ↦ (measurable_liftEdgeFun f n (α n)).aestronglyMeasurable)
    (memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2) hui
    (tendsto_ae_stabilizedEdgeLimit hprop α U hsumm hstab)

theorem stabilizedEdgeLimit_ae_swap {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hsumm : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    (hanti : ∀ n u v, (G n).Adj u v → α n (v, u) = -α n (u, v)) :
    ∀ᵐ p ∂invLimEdgeMeasure G f hprop,
      stabilizedEdgeLimit f α p.swap = -stabilizedEdgeLimit f α p := by
  have hmp : MeasurePreserving Prod.swap
      (invLimEdgeMeasure G f hprop) (invLimEdgeMeasure G f hprop) :=
    ⟨measurable_swap, invLimEdgeMeasure_map_swap G f hprop⟩
  have hae := ae_eventually_eq_stabilizedEdgeLimit hprop α U hsumm hstab
  filter_upwards [hae, hmp.quasiMeasurePreserving.ae hae,
    ae_mem_adjSet_invLim G f hprop] with p hp hpswap hpadj
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hp
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hpswap
  rw [← hN₂ (max N₁ N₂) (le_max_right N₁ N₂), ← hN₁ (max N₁ N₂) (le_max_left N₁ N₂),
    liftEdgeFun_apply, liftEdgeFun_apply]
  exact hanti (max N₁ N₂) _ _ ((invLimGraph_adj G f).mp hpadj (max N₁ N₂))

theorem vertexSum_stabilizedEdgeLimit_ae_zero {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    (hsum0 : ∀ n u, finiteVertexSum (G n) (α n) u = 0) :
    ∀ᵐ x ∂invLimVertexMeasure G f hprop,
      (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).vertexSum
        (stabilizedEdgeLimit f α) x = 0 := by
  classical
  let U' : ∀ n, Set (V (n + 1)) := fun n ↦
    U n ∪ {u : V (n + 1) | ∃ v : V (n + 1), (G (n + 1)).Adj u v ∧ v ∈ U n}
  have hsumU : (∑' n : ℕ, vertexLevelMeasure V (n + 1) (U n)) ≠ ∞ := by
    refine tsum_ennreal_ne_top_of_toReal_summable (fun n ↦ ?_) hsumm_U
    rw [vertexLevelMeasure_apply]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hle_U' : ∀ n, vertexLevelMeasure V (n + 1) (U' n) ≤
      (1 + d : ℝ≥0∞) * vertexLevelMeasure V (n + 1) (U n) := fun n ↦ by
    let B : Set (V (n + 1)) := {u | ∃ v, (G (n + 1)).Adj u v ∧ v ∈ U n}
    have hBcard : B.ncard ≤ d * (U n).ncard := by
      calc B.ncard ≤ (⋃ v ∈ (U n).toFinset, (G (n + 1)).neighborSet v).ncard :=
            Set.ncard_le_ncard (fun _ ⟨_, huv, hvU⟩ ↦
              Set.mem_biUnion (Set.mem_toFinset.mpr hvU) huv.symm) (Set.toFinite _)
        _ = ((U n).toFinset.biUnion fun v ↦ ((G (n + 1)).neighborSet v).toFinset).card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
        _ ≤ ∑ v ∈ (U n).toFinset, (((G (n + 1)).neighborSet v).toFinset).card :=
            Finset.card_biUnion_le
        _ = d * (U n).ncard := by
            simp_rw [fun v ↦ show (((G (n + 1)).neighborSet v).toFinset).card = d from by
              rw [← Set.ncard_coe_finset, Set.coe_toFinset]
              exact isDProperSeq_reg hprop (n + 1) v]
            rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset, Set.coe_toFinset]
    calc vertexLevelMeasure V (n + 1) (U' n)
        ≤ vertexLevelMeasure V (n + 1) (U n) + vertexLevelMeasure V (n + 1) B :=
          measure_union_le _ _
      _ ≤ vertexLevelMeasure V (n + 1) (U n) + (d : ℝ≥0∞) * vertexLevelMeasure V (n + 1) (U n) := by
          gcongr; rw [vertexLevelMeasure_apply, vertexLevelMeasure_apply, mul_div_assoc',
            ← Nat.cast_mul]; gcongr
      _ = (1 + d : ℝ≥0∞) * vertexLevelMeasure V (n + 1) (U n) := by ring
  have hsumS' : (∑' n : ℕ, invLimVertexMeasure G f hprop
      (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) (n + 1) ⁻¹' U' n)) ≠ ∞ := by
    simp_rw [fun n ↦ (measurePreserving_proj_vertex hprop (n + 1)).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top d⟩) hsumU) ?_
    rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hle_U'
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  filter_upwards [ae_eventually_mem_goodTail hprop hsumm_bij,
    MeasureTheory.ae_eventually_notMem hsumS'] with x ⟨m₁, hm₁⟩ hxU'
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp hxU'
  let m := max m₁ m₂
  have hbij := neighborSet_bijOn_of_goodTail (isDProperSeq_hom hprop)
    (goodTail_mono (le_max_left m₁ m₂) hm₁)
  rw [𝒢.vertexSum_def]
  have hfin_sum : (∑ y ∈ (𝒢.finite_neighborSet x).toFinset, stabilizedEdgeLimit f α (x, y)) =
      ∑ v ∈ Finset.univ.filter (fun v : V m ↦ (G m).Adj (x.1 m) v), α m (x.1 m, v) := by
    refine Finset.sum_bij (fun y _ ↦ y.1 m)
      (fun y hy ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hbij.mapsTo (by
          simpa only [𝒢, invLimGraphing_of_summable_nonLocalIso_graph] using
            (𝒢.finite_neighborSet x).mem_toFinset.mp hy)⟩)
      (fun y₁ hy₁ y₂ hy₂ h ↦ hbij.injOn
        (by simpa only [𝒢, invLimGraphing_of_summable_nonLocalIso_graph] using
          (𝒢.finite_neighborSet x).mem_toFinset.mp hy₁)
        (by simpa only [𝒢, invLimGraphing_of_summable_nonLocalIso_graph] using
          (𝒢.finite_neighborSet x).mem_toFinset.mp hy₂) h)
      (fun v hv ↦ let ⟨y, hy, hyEq⟩ := hbij.surjOn (Finset.mem_filter.mp hv).2
        ⟨y, (𝒢.finite_neighborSet x).mem_toFinset.mpr (by
          simpa only [𝒢, invLimGraphing_of_summable_nonLocalIso_graph] using hy), hyEq⟩)
      (fun y hy ↦ ?_)
    have hy' : (invLimGraph G f).Adj x y := by
      simpa only [𝒢, invLimGraphing_of_summable_nonLocalIso_graph,
        SimpleGraph.mem_neighborSet] using (𝒢.finite_neighborSet x).mem_toFinset.mp hy
    exact (stabilizedEdgeLimit_eq_of_eventually_const f α
      (liftEdgeFun_eventually_const_of_not_mem α U hstab hy' fun n hn ↦
        have hxnot : x.1 (n + 1) ∉ U' n := hm₂ n ((le_max_right m₁ m₂).trans hn)
        ⟨fun h ↦ hxnot (Or.inl h),
         fun h ↦ hxnot (Or.inr ⟨_, (invLimGraph_adj G f).mp hy' (n + 1), h⟩)⟩)).trans
      (liftEdgeFun_apply ..)
  rw [hfin_sum, Finset.sum_filter, ← finiteVertexSum_def]
  exact hsum0 m (x.1 m)

theorem isCirculation_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (hsumm_bij : Summable
      (fun n ↦ (vertexLevelMeasure V (n + 1) {u | ¬ IsLocalBijAt G f n u}).toReal))
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (hcirc : ∀ n, IsFiniteCirculation (G n) (α n)) :
    (invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij).IsCirculation
      (stabilizedEdgeLimit f α) := by
  let 𝒢 := invLimGraphing_of_summable_nonLocalIso G f hprop hd hsumm_bij
  have hedge : 𝒢.edgeMeasure = invLimEdgeMeasure G f hprop :=
    invLimGraphing_edgeMeasure_eq hprop hd hsumm_bij
  have hmem : MemLp (stabilizedEdgeLimit f α) 2 𝒢.edgeMeasure := by
    rw [hedge]; exact memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2
  refine 𝒢.isCirculation_iff.mpr ⟨hmem.aestronglyMeasurable, hmem.integrable one_le_two, ?_, ?_⟩
  · rw [hedge]
    exact stabilizedEdgeLimit_ae_swap hprop α U hsumm_U hstab
      fun n ↦ (isFiniteCirculation_iff.mp (hcirc n)).1
  · rw [show 𝒢.measure = invLimVertexMeasure G f hprop from
      invLimGraphing_of_summable_nonLocalIso_measure hprop hd hsumm_bij]
    exact vertexSum_stabilizedEdgeLimit_ae_zero hprop hd hsumm_bij α U hsumm_U hstab
      fun n ↦ (isFiniteCirculation_iff.mp (hcirc n)).2

end EdgeStabilization

end BorelCantelliEdgeStabilization

section EdgeConditionalExpectation

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

omit [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)] in
private lemma measurableSet_edgeFiber {f : ∀ n, V (n + 1) → V n} (n : ℕ) (e : V n × V n) :
    MeasurableSet {q : InvLimVert V f × InvLimVert V f | q.1.1 n = e.1 ∧ q.2.1 n = e.2} := by
  rw [show {q : InvLimVert V f × InvLimVert V f | q.1.1 n = e.1 ∧ q.2.1 n = e.2} =
      (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) n ∘ Prod.fst ⁻¹' {e.1}) ∩
        (Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq f) n ∘ Prod.snd ⁻¹' {e.2}) by
    ext; simp]
  exact ((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_fst
    (measurableSet_singleton e.1)).inter
    ((Topology.DirectedInverseLimit.measurable_proj n).comp measurable_snd
      (measurableSet_singleton e.2))

/-- Finite-level conditional expectation `γ_n(e) = |E(G_n)| ∫_{ẽ_n = e} γ(ẽ) dη(ẽ)`
of an edge function `γ` on `InvLimVert V f × InvLimVert V f` (`tex:589-592`). -/
noncomputable def levelCondExp (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ)
    (n : ℕ) (e : V n × V n) : ℝ :=
  (dirEdgeCount (G n) : ℝ) *
    ∫ q in {q : InvLimVert V f × InvLimVert V f | q.1.1 n = e.1 ∧ q.2.1 n = e.2},
      γ q ∂(invLimEdgeMeasure G f hprop)

lemma levelCondExp_def (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ)
    (n : ℕ) (e : V n × V n) :
    levelCondExp G f hprop γ n e = (dirEdgeCount (G n) : ℝ) *
      ∫ q in {q : InvLimVert V f × InvLimVert V f | q.1.1 n = e.1 ∧ q.2.1 n = e.2},
        γ q ∂(invLimEdgeMeasure G f hprop) := by rfl

/-- Lifted `n`-th level conditional expectation `γ_n` as a function on
`InvLimVert V f × InvLimVert V f`. -/
noncomputable def edgeCondExp (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ) (n : ℕ) :
    InvLimVert V f × InvLimVert V f → ℝ :=
  liftEdgeFun f n (levelCondExp G f hprop γ n)

lemma edgeCondExp_def (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ) (n : ℕ) :
    edgeCondExp G f hprop γ n = liftEdgeFun f n (levelCondExp G f hprop γ n) := by rfl

@[simp, grind =] lemma edgeCondExp_apply (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ) (n : ℕ)
    (p : InvLimVert V f × InvLimVert V f) :
    edgeCondExp G f hprop γ n p = levelCondExp G f hprop γ n (p.1.1 n, p.2.1 n) := by
  rw [edgeCondExp_def, liftEdgeFun_apply]

lemma measurable_edgeCondExp (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ) (n : ℕ) :
    Measurable (edgeCondExp G f hprop γ n) := by
  rw [edgeCondExp_def]; exact measurable_liftEdgeFun f n _

lemma memLp_edgeCondExp (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (edgeCondExp G f hprop γ n) p (invLimEdgeMeasure G f hprop) := by
  rw [edgeCondExp_def]; exact memLp_liftEdgeFun G f hprop n _ p

lemma levelCondExp_eq_zero_of_not_adj (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) (γ : InvLimVert V f × InvLimVert V f → ℝ) {n : ℕ}
    {e : V n × V n} (hnadj : ¬ (G n).Adj e.1 e.2) :
    levelCondExp G f hprop γ n e = 0 := by
  have hzero : invLimEdgeMeasure G f hprop
      {q : InvLimVert V f × InvLimVert V f | q.1.1 n = e.1 ∧ q.2.1 n = e.2} = 0 := by
    rw [show {q : InvLimVert V f × InvLimVert V f | q.1.1 n = e.1 ∧ q.2.1 n = e.2} =
        {q | (q.1.1 n, q.2.1 n) ∈ ({e} : Set (V n × V n))} by ext; simp [Prod.ext_iff],
      invLimEdgeMeasure_proj hprop n {e},
      show ({e} : Set (V n × V n)) ∩ {p : V n × V n | (G n).Adj p.1 p.2} = ∅ by
        ext q; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨rfl, hadj⟩; exact hnadj hadj]
    simp
  rw [levelCondExp_def, Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, mul_zero]

lemma levelCondExp_congr_ae (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) {γ₁ γ₂ : InvLimVert V f × InvLimVert V f → ℝ}
    (h : γ₁ =ᵐ[invLimEdgeMeasure G f hprop] γ₂) (n : ℕ) :
    levelCondExp G f hprop γ₁ n = levelCondExp G f hprop γ₂ n := by
  ext e; simp only [levelCondExp_def]
  rw [setIntegral_congr_ae (measurableSet_edgeFiber n e) (h.mono fun _ hx _ ↦ hx)]

lemma edgeCondExp_congr_ae (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) {γ₁ γ₂ : InvLimVert V f × InvLimVert V f → ℝ}
    (h : γ₁ =ᵐ[invLimEdgeMeasure G f hprop] γ₂) (n : ℕ) :
    edgeCondExp G f hprop γ₁ n = edgeCondExp G f hprop γ₂ n := by
  rw [edgeCondExp_def, edgeCondExp_def, levelCondExp_congr_ae G f hprop h n]

theorem finiteEdgeInner_levelCondExp_eq_integral (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d)
    {γ : InvLimVert V f × InvLimVert V f → ℝ} (hγ : Integrable γ (invLimEdgeMeasure G f hprop))
    (n : ℕ) (φ : V n × V n → ℝ) :
    finiteEdgeInner (G n) (levelCondExp G f hprop γ n) φ =
      ∫ p, γ p * liftEdgeFun f n φ p ∂(invLimEdgeMeasure G f hprop) := by
  classical
  by_cases h0 : dirEdgeCount (G n) = 0
  · have hemp : invLimEdgeMeasure G f hprop = 0 := by
      rw [← Measure.measure_univ_eq_zero,
        show (Set.univ : Set (InvLimVert V f × InvLimVert V f)) =
          {p | (p.1.1 n, p.2.1 n) ∈ (Set.univ : Set (V n × V n))} by ext; simp,
        invLimEdgeMeasure_proj hprop n Set.univ, Set.univ_inter, ← dirEdgeCount_eq_ncard_adjSet, h0]
      simp
    simp [finiteEdgeInner_def, h0, hemp]
  · let F : V n × V n → Set (InvLimVert V f × InvLimVert V f) := fun e ↦
      {q | q.1.1 n = e.1 ∧ q.2.1 n = e.2}
    have hmul_int : Integrable (fun q ↦ γ q * liftEdgeFun f n φ q)
        (invLimEdgeMeasure G f hprop) := by
      let C : ℝ := ∑ e : V n × V n, |φ e|
      refine (hγ.norm.const_mul C).mono'
        (hγ.aestronglyMeasurable.mul (measurable_liftEdgeFun f n φ).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, liftEdgeFun_apply, mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun e _ ↦ abs_nonneg (φ e)) (Finset.mem_univ _)) (abs_nonneg _)
    have hLHS : finiteEdgeInner (G n) (levelCondExp G f hprop γ n) φ =
        ∑ e : V n × V n, ∫ q in F e, γ q * liftEdgeFun f n φ q
          ∂(invLimEdgeMeasure G f hprop) := by
      rw [finiteEdgeInner_def, ← Fintype.sum_prod_type']
      have hterm : ∀ e : V n × V n,
          (if (G n).Adj e.1 e.2 then levelCondExp G f hprop γ n e * φ e else 0) =
            (dirEdgeCount (G n) : ℝ) *
              ∫ q in F e, γ q * liftEdgeFun f n φ q ∂(invLimEdgeMeasure G f hprop) := fun e ↦ by
        have hint_eq : ∫ q in F e, γ q * liftEdgeFun f n φ q ∂(invLimEdgeMeasure G f hprop) =
            (∫ q in F e, γ q ∂(invLimEdgeMeasure G f hprop)) * φ e := by
          rw [setIntegral_congr_fun (measurableSet_edgeFiber n e) (fun q hq ↦ by
              rw [liftEdgeFun_apply, hq.1, hq.2]), integral_mul_const]
        rw [hint_eq]
        by_cases hadj : (G n).Adj e.1 e.2
        · rw [ite_eq_left hadj, levelCondExp_def]; ring
        · rw [ite_eq_right hadj]
          have h0e := levelCondExp_eq_zero_of_not_adj G f hprop γ hadj
          rw [levelCondExp_def, mul_eq_zero] at h0e
          rcases h0e with hcast | hint0
          · exact False.elim (h0 (Nat.cast_eq_zero.mp hcast))
          · change ∫ q in F e, γ q ∂(invLimEdgeMeasure G f hprop) = 0 at hint0
            rw [hint0, zero_mul, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h0)
    rw [hLHS, ← integral_iUnion_fintype (fun e ↦ measurableSet_edgeFiber n e)
      (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)))
      (fun _ ↦ hmul_int.integrableOn),
      show (⋃ e : V n × V n, F e) = Set.univ by ext q; simp [F], setIntegral_univ]

theorem inner_toLp_sub_edgeCondExp_liftEdgeFun (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) (n : ℕ) (φ : V n × V n → ℝ) :
    @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
      (γ - (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n))
      ((memLp_liftEdgeFun G f hprop n φ 2).toLp (liftEdgeFun f n φ)) = 0 := by
  have _ := isFiniteMeasure_invLimEdgeMeasure G f hprop
  rw [inner_sub_left, sub_eq_zero]
  have h1 : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
      ((memLp_liftEdgeFun G f hprop n φ 2).toLp (liftEdgeFun f n φ)) =
      ∫ p, γ p * liftEdgeFun f n φ p ∂(invLimEdgeMeasure G f hprop) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_liftEdgeFun G f hprop n φ 2).coeFn_toLp] with p hp
    rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
  have h2 : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
      ((memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n))
      ((memLp_liftEdgeFun G f hprop n φ 2).toLp (liftEdgeFun f n φ)) =
      finiteEdgeInner (G n) (levelCondExp G f hprop γ n) φ := by
    rw [show (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n) =
        (memLp_liftEdgeFun G f hprop n (levelCondExp G f hprop γ n) 2).toLp
          (liftEdgeFun f n (levelCondExp G f hprop γ n)) from
      Lp.ext (ae_of_all _ fun _ ↦ by simp only [edgeCondExp_def])]
    exact inner_toLp_liftEdgeFun_eq_finiteEdgeInner G f hprop n _ φ
  rw [h1, h2]
  exact (finiteEdgeInner_levelCondExp_eq_integral G f hprop
    ((Lp.memLp γ).integrable one_le_two) n φ).symm

theorem norm_toLp_edgeCondExp_le (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) (n : ℕ) :
    ‖(memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)‖ ≤ ‖γ‖ := by
  let γn := (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)
  have horth : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ (γ - γn) γn = 0 := by
    rw [show γn = (memLp_liftEdgeFun G f hprop n (levelCondExp G f hprop γ n) 2).toLp
        (liftEdgeFun f n (levelCondExp G f hprop γ n)) from
      Lp.ext (ae_of_all _ fun _ ↦ by simp only [γn, edgeCondExp_def])]
    exact inner_toLp_sub_edgeCondExp_liftEdgeFun G f hprop γ n (levelCondExp G f hprop γ n)
  have hsq : ‖γ‖ ^ 2 = ‖γ - γn‖ ^ 2 + ‖γn‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel γ γn]
    simp_rw [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖γ - γn‖]) (norm_nonneg γ)

theorem dist_toLp_edgeCondExp_le_liftEdgeFun (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) (n : ℕ) (φ : V n × V n → ℝ) :
    ‖γ - (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)‖ ≤
      ‖γ - (memLp_liftEdgeFun G f hprop n φ 2).toLp (liftEdgeFun f n φ)‖ := by
  let γn := (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)
  let ψ := (memLp_liftEdgeFun G f hprop n φ 2).toLp (liftEdgeFun f n φ)
  have hdiff : γn - ψ = (memLp_liftEdgeFun G f hprop n (levelCondExp G f hprop γ n - φ) 2).toLp
      (liftEdgeFun f n (levelCondExp G f hprop γ n - φ)) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub γn ψ, (memLp_edgeCondExp G f hprop γ n 2).coeFn_toLp,
      (memLp_liftEdgeFun G f hprop n φ 2).coeFn_toLp,
      (memLp_liftEdgeFun G f hprop n (levelCondExp G f hprop γ n - φ) 2).coeFn_toLp]
      with p h1 h2 h3 h4
    rw [h1]
    dsimp only [γn, ψ]
    rw [Pi.sub_apply, h2, h3, h4, liftEdgeFun_sub, Pi.sub_apply, edgeCondExp_apply,
      liftEdgeFun_apply, liftEdgeFun_apply]
  have horth : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ (γ - γn) (γn - ψ) = 0 := by
    rw [hdiff]
    exact inner_toLp_sub_edgeCondExp_liftEdgeFun G f hprop γ n (levelCondExp G f hprop γ n - φ)
  have hsq : ‖γ - ψ‖ ^ 2 = ‖γ - γn‖ ^ 2 + ‖γn - ψ‖ ^ 2 := by
    conv_lhs => rw [show γ - ψ = (γ - γn) + (γn - ψ) by abel]
    simp_rw [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖γn - ψ‖]) (norm_nonneg _)

theorem dist_toLp_edgeCondExp_le (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) (n : ℕ)
    {ψ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)}
    (hψ : ψ ∈ Set.range (Lp.compMeasurePreservingₗᵢ ℝ
      (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n))
      (measurePreserving_proj_edge hprop n))) :
    ‖γ - (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)‖ ≤ ‖γ - ψ‖ := by
  rcases hψ with ⟨g, rfl⟩
  have hmp := measurePreserving_proj_edge hprop n
  have hpsi : Lp.compMeasurePreservingₗᵢ ℝ
      (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n)) hmp g =
      (memLp_liftEdgeFun G f hprop n (g : V n × V n → ℝ) 2).toLp
        (liftEdgeFun f n (g : V n × V n → ℝ)) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving g hmp,
      (memLp_liftEdgeFun G f hprop n (g : V n × V n → ℝ) 2).coeFn_toLp] with p hp1 hp2
    rw [Lp.compMeasurePreservingₗᵢ_apply, hp1, hp2]; rfl
  rw [hpsi]; exact dist_toLp_edgeCondExp_le_liftEdgeFun G f hprop γ n g

private lemma measurePreserving_bond_edge {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) {m n : ℕ} (hmn : m ≤ n) :
    MeasurePreserving (fun q : V n × V n ↦ (bondSeq f hmn q.1, bondSeq f hmn q.2))
      (edgeLevelMeasure G n) (edgeLevelMeasure G m) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  have hcomp : (fun q : V n × V n ↦ (bondSeq f hmn q.1, bondSeq f hmn q.2)) ∘
      (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n)) =
      fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 m, p.2.1 m) := by
    ext p <;> simp [p.1.bond hmn, p.2.bond hmn]
  rw [← (measurePreserving_proj_edge hprop n).map_eq,
    Measure.map_map Measurable.of_discrete (measurePreserving_proj_edge hprop n).measurable,
    hcomp, (measurePreserving_proj_edge hprop m).map_eq]

private lemma compMeasurePreserving_proj_edge_le {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    {m n : ℕ} (hmn : m ≤ n) (g : Lp ℝ 2 (edgeLevelMeasure G m)) :
    Lp.compMeasurePreservingₗᵢ ℝ
        (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 m, p.2.1 m))
        (measurePreserving_proj_edge hprop m) g =
      Lp.compMeasurePreservingₗᵢ ℝ
        (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n))
        (measurePreserving_proj_edge hprop n)
        (Lp.compMeasurePreservingₗᵢ ℝ
          (fun q : V n × V n ↦ (bondSeq f hmn q.1, bondSeq f hmn q.2))
          (measurePreserving_bond_edge hprop hmn) g) := by
  let b : V n × V n → V m × V m := fun q ↦ (bondSeq f hmn q.1, bondSeq f hmn q.2)
  have hcomp : b ∘ (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n)) =
      fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 m, p.2.1 m) := by
    ext p <;> simp [b, p.1.bond hmn, p.2.bond hmn]
  simp only [Lp.compMeasurePreservingₗᵢ_apply]
  rw [← Lp.compMeasurePreserving_comp_apply]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving g (measurePreserving_proj_edge hprop m),
    Lp.coeFn_compMeasurePreserving g ((measurePreserving_bond_edge hprop hmn).comp
      (measurePreserving_proj_edge hprop n))] with p hp1 hp2
  rw [hp1, hp2, Function.comp_apply, hcomp]; rfl

theorem dense_iUnion_range_compMeasurePreserving_proj_edge (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d) :
    Dense (⋃ n : ℕ, Set.range (Lp.compMeasurePreservingₗᵢ ℝ
      (fun p : InvLimVert V f × InvLimVert V f ↦ (p.1.1 n, p.2.1 n))
      (measurePreserving_proj_edge hprop n) :
      Lp ℝ 2 (edgeLevelMeasure G n) → Lp ℝ 2 (invLimEdgeMeasure G f hprop))) := by
  let η := invLimEdgeMeasure G f hprop
  have _ := isFiniteMeasure_invLimEdgeMeasure G f hprop
  have _ : ∀ n, IsFiniteMeasure (edgeLevelMeasure G n) := isFiniteMeasure_edgeLevelMeasure G
  let π : ∀ n : ℕ, InvLimVert V f × InvLimVert V f → V n × V n := fun n p ↦ (p.1.1 n, p.2.1 n)
  let R : ℕ → Submodule ℝ (Lp ℝ 2 η) := fun n ↦ LinearMap.range
    (Lp.compMeasurePreservingₗᵢ ℝ (π n) (measurePreserving_proj_edge hprop n)).toLinearMap
  have hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → R m ≤ R n := fun m n hmn x hx ↦ by
    rcases LinearMap.mem_range.mp hx with ⟨g, rfl⟩
    exact LinearMap.mem_range.mpr ⟨_, (compMeasurePreserving_proj_edge_le hprop hmn g).symm⟩
  let S : Set (Set (InvLimVert V f × InvLimVert V f)) :=
    {E | ∃ (n : ℕ) (Q : Set (V n × V n)), E = π n ⁻¹' Q}
  have hpi : IsPiSystem S := by
    rintro _ ⟨n₁, Q₁, rfl⟩ _ ⟨n₂, Q₂, rfl⟩ _
    refine ⟨max n₁ n₂, {q : V (max n₁ n₂) × V (max n₁ n₂) |
      (bondSeq f (le_max_left n₁ n₂) q.1, bondSeq f (le_max_left n₁ n₂) q.2) ∈ Q₁ ∧
      (bondSeq f (le_max_right n₁ n₂) q.1, bondSeq f (le_max_right n₁ n₂) q.2) ∈ Q₂}, ?_⟩
    ext p; simp [π, p.1.bond (le_max_left n₁ n₂), p.2.bond (le_max_left n₁ n₂),
      p.1.bond (le_max_right n₁ n₂), p.2.bond (le_max_right n₁ n₂)]
  have hgen : (inferInstance : MeasurableSpace (InvLimVert V f × InvLimVert V f)) =
      MeasurableSpace.generateFrom S := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨n, Q, hE⟩ ↦
      hE ▸ (measurePreserving_proj_edge hprop n).measurable MeasurableSet.of_discrete)
    have hV := (generateFrom_cylinderAlgebra_eq V (bondSeq f)).symm
    have hfst : MeasurableSpace.comap (Prod.fst : InvLimVert V f × InvLimVert V f → _)
        inferInstance ≤ MeasurableSpace.generateFrom S := by
      conv_lhs => rw [hV, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨A, hA, rfl⟩
      rcases (mem_cylinderAlgebra_iff V (bondSeq f)).mp hA with ⟨n, A₀, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨n, A₀ ×ˢ Set.univ, by ext p; simp [π]⟩
    have hsnd : MeasurableSpace.comap (Prod.snd : InvLimVert V f × InvLimVert V f → _)
        inferInstance ≤ MeasurableSpace.generateFrom S := by
      conv_lhs => rw [hV, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨B, hB, rfl⟩
      rcases (mem_cylinderAlgebra_iff V (bondSeq f)).mp hB with ⟨n, B₀, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨n, Set.univ ×ˢ B₀, by ext p; simp [π]⟩
    exact sup_le hfst hsnd
  have htop : (⨆ n : ℕ, R n).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro h hh
    have hset : ∀ n : ℕ, ∀ Q : Set (V n × V n), ∫ p in π n ⁻¹' Q, h p ∂η = 0 := fun n Q ↦ by
      let mp := measurePreserving_proj_edge hprop n
      let g : Lp ℝ 2 (edgeLevelMeasure G n) :=
        indicatorConstLp 2 MeasurableSet.of_discrete (measure_ne_top _ Q) (1 : ℝ)
      have horth := (Submodule.mem_orthogonal _ _).mp hh _ (Submodule.mem_iSup_of_mem n ⟨g, rfl⟩)
      have hcomp_eq : Lp.compMeasurePreservingₗᵢ ℝ (π n) mp g =
          indicatorConstLp 2 (mp.measurable (MeasurableSet.of_discrete : MeasurableSet Q))
            (measure_ne_top _ _) (1 : ℝ) := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving g mp,
          mp.quasiMeasurePreserving.ae_eq_comp
            (indicatorConstLp_coeFn (p := 2) (μ := edgeLevelMeasure G n) (s := Q)
              (hs := MeasurableSet.of_discrete) (hμs := measure_ne_top _ Q) (c := (1 : ℝ))),
          indicatorConstLp_coeFn (p := 2) (μ := η) (s := π n ⁻¹' Q)
            (hs := mp.measurable (MeasurableSet.of_discrete : MeasurableSet Q))
            (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with p h1 h2 h3
        rw [Lp.compMeasurePreservingₗᵢ_apply, h1, h2, h3, Function.comp_apply]
        by_cases hp : π n p ∈ Q <;> simp [π, hp]
      change ⟪Lp.compMeasurePreservingₗᵢ ℝ (π n) mp g, h⟫_ℝ = 0 at horth
      rwa [hcomp_eq, L2.inner_indicatorConstLp_one (mp.measurable MeasurableSet.of_discrete)]
        at horth
    have hint : Integrable (h : InvLimVert V f × InvLimVert V f → ℝ) η :=
      (Lp.memLp h).integrable one_le_two
    have hzero : ∀ u, MeasurableSet u → ∫ p in u, h p ∂η = 0 :=
      TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl hgen hpi hint
        (by simpa [Set.preimage_univ] using hset 0 Set.univ) fun _ ⟨n, Q, hu⟩ ↦ hu ▸ hset n Q
    exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero h two_ne_zero ENNReal.ofNat_ne_top
      (fun _ _ _ ↦ hint.integrableOn) fun _ hu _ ↦ hzero _ hu).trans (Lp.coeFn_zero ℝ 2 η).symm)
  have hcarrier : ((⨆ n : ℕ, R n : Submodule ℝ (Lp ℝ 2 η)) : Set (Lp ℝ 2 η)) =
      ⋃ n : ℕ, (R n : Set (Lp ℝ 2 η)) := by
    refine le_antisymm ?_ (Set.iUnion_subset fun n _ hx ↦ Submodule.mem_iSup_of_mem n hx)
    let U : Submodule ℝ (Lp ℝ 2 η) :=
      { carrier := ⋃ n : ℕ, (R n : Set (Lp ℝ 2 η))
        zero_mem' := Set.mem_iUnion.mpr ⟨0, (R 0).zero_mem⟩
        add_mem' := fun ha hb ↦ by
          rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
          rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
          exact Set.mem_iUnion.mpr ⟨max i j, (R (max i j)).add_mem
            (hmono (le_max_left i j) hi) (hmono (le_max_right i j) hj)⟩
        smul_mem' := fun c _ ha ↦ by
          rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
          exact Set.mem_iUnion.mpr ⟨i, (R i).smul_mem c hi⟩ }
    exact iSup_le fun n ↦ show R n ≤ U from fun _ hx ↦ Set.mem_iUnion.mpr ⟨n, hx⟩
  have hdense : Dense ((⨆ n : ℕ, R n : Submodule ℝ (Lp ℝ 2 η)) : Set (Lp ℝ 2 η)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop]; rfl
  rw [hcarrier] at hdense
  exact hdense.mono fun _ hu ↦ by
    rcases Set.mem_iUnion.mp hu with ⟨n, g, rfl⟩; exact Set.mem_iUnion.mpr ⟨n, g, rfl⟩

theorem edgeCondExp_tendsto_L2 (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n)
    {d : ℕ} (hprop : IsDProperSeq G f d) (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) :
    Tendsto (fun n : ℕ ↦
      ‖γ - (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)‖)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ, hdist, hψ_mem⟩ := (Metric.dense_iff.mp
    (dense_iUnion_range_compMeasurePreserving_proj_edge G f hprop)) γ ε hε
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist
  rcases Set.mem_iUnion.mp hψ_mem with ⟨N, g, rfl⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := dist_toLp_edgeCondExp_le G f hprop γ n
    ⟨_, (compMeasurePreserving_proj_edge_le hprop hn g).symm⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hle.trans_lt hdist

theorem integral_sq_sub_edgeCondExp_tendsto_zero (G : ∀ n, SimpleGraph (V n))
    (f : ∀ n, V (n + 1) → V n) {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) :
    Tendsto (fun n : ℕ ↦
      ∫ p, (γ p - edgeCondExp G f hprop γ n p) ^ 2 ∂(invLimEdgeMeasure G f hprop))
      atTop (𝓝 0) := by
  have hsq : (fun n : ℕ ↦
      ∫ p, (γ p - edgeCondExp G f hprop γ n p) ^ 2 ∂(invLimEdgeMeasure G f hprop)) =
      fun n : ℕ ↦
        ‖γ - (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)‖ ^ 2 := by
    ext n
    let γn := (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)
    have hinner := L2.inner_def (𝕜 := ℝ) (γ - γn) (γ - γn)
    rw [real_inner_self_eq_norm_sq] at hinner
    change _ = ‖γ - γn‖ ^ 2
    rw [hinner]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub γ γn,
      (memLp_edgeCondExp G f hprop γ n 2).coeFn_toLp] with p hp1 hp2
    rw [RCLike.inner_apply, conj_trivial, hp1, Pi.sub_apply, hp2, sq]
  rw [hsq]; simpa using (edgeCondExp_tendsto_L2 G f hprop γ).pow 2

theorem levelCondExp_swap (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) {γ : InvLimVert V f × InvLimVert V f → ℝ}
    (_hγ : AEStronglyMeasurable γ (invLimEdgeMeasure G f hprop))
    (hanti : ∀ᵐ p ∂invLimEdgeMeasure G f hprop, γ p.swap = -γ p) (n : ℕ) (e : V n × V n) :
    levelCondExp G f hprop γ n (e.2, e.1) = -levelCondExp G f hprop γ n e := by
  let F : V n × V n → Set (InvLimVert V f × InvLimVert V f) := fun e' ↦
    {q | q.1.1 n = e'.1 ∧ q.2.1 n = e'.2}
  have hpre : Prod.swap ⁻¹' F (e.2, e.1) = F e := by ext ⟨_, _⟩; simp [F, and_comm]
  have hinter : ∫ q in F (e.2, e.1), γ q ∂(invLimEdgeMeasure G f hprop) =
      -∫ q in F e, γ q ∂(invLimEdgeMeasure G f hprop) := by
    rw [← integral_indicator (measurableSet_edgeFiber n (e.2, e.1)),
      ← integral_indicator (measurableSet_edgeFiber n e), ← integral_neg,
      (MeasurePreserving.integral_comp'
        (f := MeasurableEquiv.prodComm (α := InvLimVert V f) (β := InvLimVert V f))
        ⟨measurable_swap, invLimEdgeMeasure_map_swap G f hprop⟩ _).symm]
    refine integral_congr_ae (hanti.mono fun q hq ↦ ?_)
    change (F (e.2, e.1)).indicator γ q.swap = -(F e).indicator γ q
    by_cases hqF : q ∈ F e
    · have hq' : q.swap ∈ F (e.2, e.1) := by simpa [← hpre] using hqF
      rw [Set.indicator_of_mem hq', Set.indicator_of_mem hqF, hq]
    · have hq' : q.swap ∉ F (e.2, e.1) := by simpa [← hpre] using hqF
      rw [Set.indicator_of_notMem hq', Set.indicator_of_notMem hqF, neg_zero]
  rw [levelCondExp_def, levelCondExp_def, hinter, mul_neg]

theorem edgeCondExp_swap (G : ∀ n, SimpleGraph (V n)) (f : ∀ n, V (n + 1) → V n) {d : ℕ}
    (hprop : IsDProperSeq G f d) {γ : InvLimVert V f × InvLimVert V f → ℝ}
    (hγ : AEStronglyMeasurable γ (invLimEdgeMeasure G f hprop))
    (hanti : ∀ᵐ p ∂invLimEdgeMeasure G f hprop, γ p.swap = -γ p) (n : ℕ)
    (p : InvLimVert V f × InvLimVert V f) :
    edgeCondExp G f hprop γ n p.swap = -edgeCondExp G f hprop γ n p := by
  rw [edgeCondExp_apply, edgeCondExp_apply]
  exact levelCondExp_swap G f hprop hγ hanti n (p.1.1 n, p.2.1 n)

end EdgeConditionalExpectation

end Papers.arxiv_2512_17071
