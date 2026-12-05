module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12097.Defs
public import Papers.arxiv_2505_12097.Properties
public import Papers.arxiv_2505_12097.DualityCompact
public import Papers.arxiv_2505_12097.DualityPolish
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Proximal Optimal Transport Divergences: Existence, Uniqueness, and Characterization of Optimizers

This file formalizes Theorem 3.3 and Theorem C.6 of `arXiv:2505.12097`: existence and uniqueness
of the primal minimizer `R*` in `proxKLDiv`, existence of bounded uniformly continuous dual
maximizers for bounded uniformly continuous costs, existence of general `L¹` dual maximizers for
lower semicontinuous costs with separable integrable upper bounds, the primal-dual optimality
characterization relating `R*`, `φ*`, and `ψ*`, and almost-sure uniqueness of dual maximizers.

## Main declarations

- `exists_subseq_tendsto_of_uniformEquicontinuous`: Diagonal Arzelà-Ascoli subsequence extraction.
- `existsUnique_proxKLDiv_minimizer`: Existence and uniqueness of primal minimizer `R*` (3.3(a)).
- `dualObj_le_proxKLDiv_of_ae_admissible`: Weak duality for `L¹` potentials on a full-measure set.
- `proxKLDiv_optimizer_characterization`: Primal-dual optimality relations `T_c(P, R*) = E_P[φ*] +
  E_{R*}[ψ*]` and Gibbs density `dR*/dQ = exp(-ψ*/ε) / E_Q[exp(-ψ*/ε)]` (Theorem 3.3(d)).
- `proxKLDiv_dual_maximizer_unique`: Almost-sure uniqueness of `(φ*, ψ*)` up to shifts (3.3(b-c)).
- `exists_dual_maximizer_uniformContinuous`: Bounded uniformly continuous maximizers (Thm 3.3(b)).
- `exists_dual_maximizer_general`: General `L¹(P) × L¹(Q)` dual maximizers via truncation, `L¹`
  weak compactness, Mazur's lemma, and monotone convergence (Theorem 3.3(c) and Theorem C.6).

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`):
  - Section 3.2, Theorem 3.3 (`\label{thm:duality.optimizers}`), eqs. `\label{eq:optimalR*1}` and
    `\label{eq:optimalR*2}`: `existsUnique_proxKLDiv_minimizer`,
    `exists_dual_maximizer_uniformContinuous`, `exists_dual_maximizer_general`,
    `proxKLDiv_optimizer_characterization`, `proxKLDiv_dual_maximizer_unique`.
  - Appendix C.3, Thm C.6 (`\label{thm:maximizer.generalcase}`): `exists_dual_maximizer_general`.

## Formalization notes

In the proof of Theorem C.6 at `journal.tex:1839`, truncations are printed as `max { f_n, l }`
instead of `min { f_n, l }` despite `0 ≤ f_n^{(l)} ≤ l`; the formalization uses `min`.
See `README.md#formalization-notes` for paper-wide notes.
-/

public section

open scoped ENNReal NNReal BoundedContinuousFunction
open MeasureTheory InformationTheory Filter Topology TopologicalSpace Set

namespace Papers.arxiv_2505_12097

section DiagonalExtraction

private lemma exists_diagonal_subseq {α : ℕ → Type*} [∀ m, TopologicalSpace (α m)]
    (F : ∀ m, ℕ → α m)
    (hstep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ (τ : ℕ → ℕ) (l : α m), StrictMono τ ∧
        Tendsto (fun k ↦ F m (σ (τ k))) atTop (𝓝 l)) :
    ∃ (φ : ℕ → ℕ) (l : ∀ m, α m), StrictMono φ ∧
      ∀ m, Tendsto (fun k ↦ F m (φ k)) atTop (𝓝 (l m)) := by
  let next : ∀ m (p : {σ : ℕ → ℕ // StrictMono σ}),
      {τ : ℕ → ℕ // StrictMono τ ∧ ∃ l : α m, Tendsto (fun k ↦ F m (p.1 (τ k))) atTop (𝓝 l)} :=
    fun m p ↦ let h := hstep m p.1 p.2; ⟨_, (Classical.choose_spec (Classical.choose_spec h)).1,
      _, (Classical.choose_spec (Classical.choose_spec h)).2⟩
  let chain : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m p ↦ ⟨p.1 ∘ (next m p).1, p.2.comp (next m p).2.1⟩
  have hfactor : ∀ d m, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (chain (m + d)).1 = (chain m).1 ∘ ρ := by
    intro d; induction d with
    | zero => exact fun _ ↦ ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      intro m; obtain ⟨ρ, hρ, heq⟩ := ih m
      exact ⟨ρ ∘ (next (m + d) (chain (m + d))).1, hρ.comp (next _ _).2.1,
        congrArg (· ∘ (next (m + d) (chain (m + d))).1) heq⟩
  let φ : ℕ → ℕ := fun k ↦ (chain (k + 1)).1 k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (chain (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((next (k + 1) (chain (k + 1))).2.1.id_le (k + 1)))
  have hlim : ∀ m, ∃ l : α m, Tendsto (fun k ↦ F m (φ k)) atTop (𝓝 l) := fun m ↦ by
    obtain ⟨l, hl⟩ := (next m (chain m)).2.2
    refine ⟨l, Filter.tendsto_def.mpr fun U hU ↦ Filter.mem_atTop_sets.mpr ?_⟩
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (Filter.tendsto_def.mp hl U hU)
    refine ⟨max m N, fun k hk ↦ ?_⟩
    obtain ⟨ρ, hρ, heq⟩ := hfactor (k - m) (m + 1)
    rw [show m + 1 + (k - m) = k + 1 by omega] at heq
    have hφk : φ k = (chain m).1 ((next m (chain m)).1 (ρ k)) := congrFun heq k
    rw [Set.mem_preimage, hφk]; exact hN (ρ k) ((le_trans (le_max_right m N) hk).trans (hρ.id_le k))
  choose l hl using hlim; exact ⟨φ, l, hφ_mono, hl⟩

/-- **Diagonal extraction for uniformly bounded, uniformly equicontinuous sequences** on a
separable pseudometric space: any such sequence admits a subsequence converging pointwise
everywhere to a bounded uniformly continuous function. -/
theorem exists_subseq_tendsto_of_uniformEquicontinuous
    {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    {f : ℕ → X → ℝ} {M : ℝ} (hM : ∀ n x, |f n x| ≤ M)
    (hequi : ∀ δ > 0, ∃ r > 0, ∀ n x x', dist x x' < r → |f n x - f n x'| ≤ δ) :
    ∃ (φ : ℕ → ℕ) (g : X → ℝ),
      StrictMono φ ∧ (∀ x, |g x| ≤ M) ∧ UniformContinuous g ∧
        (∀ x, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x))) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨id, isEmptyElim, strictMono_id, fun x ↦ isEmptyElim x,
      Metric.uniformContinuous_iff.mpr fun _ _ ↦ ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩,
      fun x ↦ isEmptyElim x⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨φ, L, hφ_mono, hL⟩ := exists_diagonal_subseq (fun m n ↦ f n (d m)) fun m σ _ ↦ by
    obtain ⟨l, _, τ, hτ, hlim⟩ := (isCompact_Icc (a := -M) (b := M)).tendsto_subseq
      (x := fun k ↦ f (σ k) (d m)) fun k ↦ abs_le.mp (hM (σ k) (d m))
    exact ⟨τ, l, hτ, hlim⟩
  have hcauchy : ∀ x : X, CauchySeq (fun k ↦ f (φ k) x) := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨r, hr, hmod⟩ := hequi (ε / 3) (by positivity)
      obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hd x r hr
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hL m).cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      have h1 := hmod (φ j) x (d m) hm
      have h2 : |f (φ j) (d m) - f (φ k) (d m)| < ε / 3 := by
        simpa [Real.dist_eq] using hN j hj k hk
      have h3 := hmod (φ k) (d m) x (by rwa [dist_comm])
      rw [Real.dist_eq]
      linarith [abs_sub_le (f (φ j) x) (f (φ j) (d m)) (f (φ k) x),
        abs_sub_le (f (φ j) (d m)) (f (φ k) (d m)) (f (φ k) x)]
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  exact ⟨φ, g, hφ_mono, fun x ↦ le_of_tendsto (hg x).abs (Eventually.of_forall fun k ↦ hM (φ k) x),
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
      obtain ⟨r, hr, hmod⟩ := hequi (ε / 2) (by positivity)
      refine ⟨r, hr, fun x x' hxx' ↦ ?_⟩; rw [Real.dist_eq]
      linarith [le_of_tendsto ((hg x).sub (hg x')).abs
        (Eventually.of_forall fun k ↦ hmod (φ k) x x' hxx')],
    hg⟩

end DiagonalExtraction

section CommonHelpers

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h; rw [not_nonempty_iff] at h
  have h0 : μ univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set α)]
  exact one_ne_zero (measure_univ (μ := μ) ▸ h0)

private lemma integral_exp_pos' {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    [IsProbabilityMeasure Q] {g : Y → ℝ} (hg : Integrable (fun y ↦ Real.exp (g y)) Q) :
    0 < ∫ y, Real.exp (g y) ∂Q := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hg]
  have hsupp : Function.support (fun y ↦ Real.exp (g y)) = Set.univ := by
    ext y; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]; exact zero_lt_one

private lemma integrable_exp_neg_div_of_ae_le {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    [IsProbabilityMeasure Q] {ε : ℝ≥0} {ψ : Y → ℝ} {B : ℝ}
    (hψ : AEStronglyMeasurable ψ Q) (hB : ∀ᵐ y ∂Q, -(ψ y) / (ε : ℝ) ≤ B) :
    Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp_aemeasurable
      (hψ.aemeasurable.neg.div_const (ε : ℝ))).aestronglyMeasurable (Real.exp B) ?_
  filter_upwards [hB] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hy

private lemma coupling_ae_rect {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q R : Measure Y} {π : Measure (X × Y)}
    (hπ : TauCeti.IsCoupling π P R) (hRQ : R ≪ Q)
    {A : Set X} {B : Set Y} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : P Aᶜ = 0) (hB : Q Bᶜ = 0) : ∀ᵐ z ∂π, z.1 ∈ A ∧ z.2 ∈ B := by
  have h1 : π (Prod.fst ⁻¹' Aᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst hAm.compl, show π.map Prod.fst = P from hπ.fst_eq, hA]
  have h2 : π (Prod.snd ⁻¹' Bᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd hBm.compl, show π.map Prod.snd = R from hπ.snd_eq,
      hRQ hB]
  exact (by rw [ae_iff]; simpa [Set.preimage] using h1 : ∀ᵐ z ∂π, z.1 ∈ A).and
    (by rw [ae_iff]; simpa [Set.preimage] using h2)

private lemma coupling_integral_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {R : Measure Y} {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π P R)
    {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ P) (hψ : Integrable ψ R) :
    Integrable (fun z : X × Y ↦ φ z.1 + ψ z.2) π ∧
      ∫ z : X × Y, (φ z.1 + ψ z.2) ∂π = (∫ x, φ x ∂P) + ∫ y, ψ y ∂R := by
  have hfst : π.map Prod.fst = P := hπ.fst_eq; have hsnd : π.map Prod.snd = R := hπ.snd_eq
  have hφ_π : Integrable (fun z : X × Y ↦ φ z.1) π :=
    Integrable.comp_measurable (by rwa [hfst]) measurable_fst
  have hψ_π : Integrable (fun z : X × Y ↦ ψ z.2) π :=
    Integrable.comp_measurable (by rwa [hsnd]) measurable_snd
  refine ⟨hφ_π.add hψ_π, ?_⟩
  rw [integral_add hφ_π hψ_π, ← hfst, integral_map measurable_fst.aemeasurable
    (by rw [hfst]; exact hφ.aestronglyMeasurable), ← hsnd, integral_map measurable_snd.aemeasurable
    (by rw [hsnd]; exact hψ.aestronglyMeasurable)]

private lemma exists_maximizing_seq_bcf {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure Q]
    (hfin : proxKLDiv c ε P Q ≠ ∞) (hdual : proxKLDiv c ε P Q = dualSupBounded c ε P Q) :
    ∃ (φ : ℕ → X →ᵇ ℝ) (ψ : ℕ → Y →ᵇ ℝ),
      (∀ n : ℕ, DualAdmissible c (φ n) (ψ n)) ∧
      (∀ n : ℕ, (proxKLDiv c ε P Q).toReal - 1 / ((n : ℝ) + 1) ≤ dualObj ε P Q (φ n) (ψ n)) := by
  set D : ℝ := (proxKLDiv c ε P Q).toReal
  have hex : ∀ n : ℕ, ∃ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ),
      DualAdmissible c φ ψ ∧ D - 1 / ((n : ℝ) + 1) ≤ dualObj ε P Q φ ψ := fun n ↦ by
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases eq_or_lt_of_le (show 0 ≤ D from ENNReal.toReal_nonneg) with hD0 | hDpos
    · refine ⟨0, 0, (dualAdmissible_iff _ _ _).mpr fun x y ↦ by
        simp [EReal.coe_ennreal_nonneg], ?_⟩
      rw [show dualObj ε P Q (0 : X →ᵇ ℝ) (0 : Y →ᵇ ℝ) = 0 by simp [dualObj_def, probReal_univ],
        ← hD0]; linarith
    · let r : ℝ := max (D - 1 / ((n : ℝ) + 1)) (D / 2)
      have hlt : ENNReal.ofReal r < dualSupBounded c ε P Q := by
        rw [← hdual, ← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff hDpos).mpr (max_lt (by linarith) (by linarith))
      rw [dualSupBounded_def] at hlt
      obtain ⟨φ, hφ⟩ := lt_iSup_iff.mp hlt; obtain ⟨ψ, hψ⟩ := lt_iSup_iff.mp hφ
      obtain ⟨hadm, hval⟩ := lt_iSup_iff.mp hψ
      have hr_lt_val : r < dualObj ε P Q φ ψ := by
        by_contra hle; push Not at hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hval
      exact ⟨φ, ψ, hadm, (le_max_left _ _).trans hr_lt_val.le⟩
  choose φ ψ hadm hval using hex; exact ⟨φ, ψ, hadm, hval⟩

end CommonHelpers

section PrimalMinimizer

private theorem existsUnique_proxKLDiv_minimizer_of_ne_top {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (hfin : proxKLDiv c ε P Q ≠ ∞) :
    ∃! R : ProbabilityMeasure Y,
      TauCeti.transportCost c P (R : Measure Y) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q =
        proxKLDiv c ε P Q := by
  have hT_conv : ∀ (R₁ R₂ : ProbabilityMeasure Y) (a b : ℝ≥0), a + b = 1 →
      TauCeti.transportCost c P (a • (R₁ : Measure Y) + b • (R₂ : Measure Y)) ≤
        (a : ℝ≥0∞) * TauCeti.transportCost c P (R₁ : Measure Y) +
          (b : ℝ≥0∞) * TauCeti.transportCost c P (R₂ : Measure Y) := fun R₁ R₂ a b hab ↦ by
    have hP : (a : ℝ≥0∞) • P + (b : ℝ≥0∞) • P = P :=
      show a • P + b • P = P by rw [← add_smul, hab, one_smul]
    calc TauCeti.transportCost c P (a • (R₁ : Measure Y) + b • (R₂ : Measure Y))
        = TauCeti.transportCost c ((a : ℝ≥0∞) • P + (b : ℝ≥0∞) • P)
            ((a : ℝ≥0∞) • (R₁ : Measure Y) + (b : ℝ≥0∞) • (R₂ : Measure Y)) := by rw [hP]; rfl
      _ ≤ TauCeti.transportCost c ((a : ℝ≥0∞) • P) ((a : ℝ≥0∞) • (R₁ : Measure Y)) +
            TauCeti.transportCost c ((b : ℝ≥0∞) • P) ((b : ℝ≥0∞) • (R₂ : Measure Y)) :=
          TauCeti.transportCost_add_le c _ _ _ _
      _ = _ := by
          rw [TauCeti.transportCost_smul ENNReal.coe_ne_top,
            TauCeti.transportCost_smul ENNReal.coe_ne_top]
  let Pprob : ProbabilityMeasure X := ⟨P, inferInstance⟩
  have hT_lsc : LowerSemicontinuous fun R : ProbabilityMeasure Y ↦
      TauCeti.transportCost c P (R : Measure Y) :=
    (TauCeti.lowerSemicontinuous_transportCost hc).comp
      ((continuous_const (y := Pprob)).prodMk continuous_id)
  rw [proxKLDiv_def, proxCostOTDiv_def] at hfin ⊢
  exact existsUnique_proxOTDiv_minimizer hε hT_conv hT_lsc (klDiv_assumptionAD (Y := Y))
    (Q := ⟨Q, inferInstance⟩) hfin

/-- **Theorem 3.3(a) (`thm:duality.optimizers`)**: On Polish Borel spaces `X, Y`, for a lower
semicontinuous cost `c` dominated by an integrable separable sum `a(x) + b(y)` and `ε > 0`, the
infimal convolution defining `proxKLDiv c ε P Q` admits a unique minimizer
`R* : ProbabilityMeasure Y`. -/
theorem existsUnique_proxKLDiv_minimizer {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {a : X → ℝ} {b : Y → ℝ} (ha : Integrable a P) (hb : Integrable b Q)
    (hcab : ∀ x y, c (x, y) ≤ ENNReal.ofReal (a x + b y)) :
    ∃! R : ProbabilityMeasure Y,
      TauCeti.transportCost c P (R : Measure Y) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q =
        proxKLDiv c ε P Q :=
  existsUnique_proxKLDiv_minimizer_of_ne_top hc hε P Q
    (proxKLDiv_eq_dualSupBounded_of_le_add hc hcab hε P Q ha hb).1

end PrimalMinimizer

section OptimizerCharacterization

private lemma aestronglyMeasurable_of_exp_div {Y : Type*} [MeasurableSpace Y]
    {Q : Measure Y} {ε : ℝ≥0} (hε : 0 < ε) {ψ : Y → ℝ}
    (hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q) :
    AEStronglyMeasurable ψ Q := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hlog : AEStronglyMeasurable
      (fun y ↦ -(ε : ℝ) * Real.log (Real.exp (-(ψ y) / (ε : ℝ)))) Q :=
    ((Real.measurable_log.comp_aemeasurable
      hψ_exp.aestronglyMeasurable.aemeasurable).const_mul (-(ε : ℝ))).aestronglyMeasurable
  rwa [show (fun y ↦ -(ε : ℝ) * Real.log (Real.exp (-(ψ y) / (ε : ℝ)))) = ψ from
    funext fun y ↦ by rw [Real.log_exp]; field_simp [hεr.ne']] at hlog

private lemma integrable_psi_of_coupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε) {P : Measure X} {Q : Measure Y}
    [IsProbabilityMeasure Q] {R : Measure Y} [IsProbabilityMeasure R]
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π P R)
    (hπ_fin : ∫⁻ z, c z ∂π ≠ ∞) (hkl_fin : klDiv R Q ≠ ∞)
    {A : Set X} {B : Set Y} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : P Aᶜ = 0) (hB : Q Bᶜ = 0) {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ P)
    (hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q)
    (hadm : ∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) : Integrable ψ R := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hfst : π.map Prod.fst = P := hπ.fst_eq; have hsnd : π.map Prod.snd = R := hπ.snd_eq
  have hRQ : R ≪ Q := (klDiv_ne_top_iff.mp hkl_fin).1
  have hψ_asmQ := aestronglyMeasurable_of_exp_div hε hψ_exp
  have hψ_asmR := hψ_asmQ.mono_ac hRQ
  have hpos_fin : ∫⁻ y, ENNReal.ofReal (ψ y) ∂R < ∞ := by
    have hmap_ψ : ∫⁻ y, ENNReal.ofReal (ψ y) ∂R = ∫⁻ z, ENNReal.ofReal (ψ z.2) ∂π := by
      rw [← hsnd, lintegral_map' (by rw [hsnd]; exact
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable hψ_asmR.aemeasurable)
        measurable_snd.aemeasurable]
    have hle_ae : ∀ᵐ z ∂π, ENNReal.ofReal (ψ z.2) ≤ c z + ‖φ z.1‖ₑ := by
      filter_upwards [coupling_ae_rect hπ hRQ hAm hBm hA hB] with z ⟨hz1, hz2⟩
      exact (ENNReal.ofReal_le_ofReal (show ψ z.2 ≤ (φ z.1 + ψ z.2) + |φ z.1| by
        linarith [neg_le_abs (φ z.1)])).trans <|
        (ENNReal.ofReal_add_le (p := φ z.1 + ψ z.2) (q := |φ z.1|)).trans <| by
          rw [← Real.eNorm_eq_ofReal_abs]; gcongr; exact hadm z.1 hz1 z.2 hz2
    rw [hmap_ψ]
    calc ∫⁻ z, ENNReal.ofReal (ψ z.2) ∂π ≤ ∫⁻ z, (c z + ‖φ z.1‖ₑ) ∂π := lintegral_mono_ae hle_ae
      _ = (∫⁻ z, c z ∂π) + ∫⁻ x, ‖φ x‖ₑ ∂P := by
          rw [lintegral_add_right' (g := fun z : X × Y ↦ ‖φ z.1‖ₑ) _
            (hφ.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
              ⟨measurable_fst.aemeasurable, by rw [hfst]⟩), ← hfst, lintegral_map'
            (by rw [hfst]; exact hφ.aestronglyMeasurable.eNorm) measurable_fst.aemeasurable]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hπ_fin.lt_top, hφ.hasFiniteIntegral⟩
  have hneg_fin : ∫⁻ y, ENNReal.ofReal (-ψ y) ∂R < ∞ := by
    have hg_fin : ∫⁻ y, ENNReal.ofReal (-(ψ y) / (ε : ℝ)) ∂R < ∞ := by
      rw [← Measure.withDensity_rnDeriv_eq R Q hRQ,
        lintegral_withDensity_eq_lintegral_mul₀ (g := fun y ↦ ENNReal.ofReal (-(ψ y) / (ε : ℝ)))
          (Measure.measurable_rnDeriv R Q).aemeasurable
          (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            (hψ_asmQ.aemeasurable.neg.div_const (ε : ℝ)))]
      have hpt : ∀ᵐ y ∂Q, (R.rnDeriv Q * fun y ↦ ENNReal.ofReal (-(ψ y) / (ε : ℝ))) y ≤
          ENNReal.ofReal (klFun (R.rnDeriv Q y).toReal) +
            ENNReal.ofReal (Real.exp (-(ψ y) / (ε : ℝ))) := by
        filter_upwards [Measure.rnDeriv_lt_top R Q] with y hy
        simp only [Pi.mul_apply]
        by_cases hneg : -(ψ y) / (ε : ℝ) ≤ 0
        · rw [ENNReal.ofReal_of_nonpos hneg, mul_zero]; exact bot_le
        · have hyoung := TauCeti.mul_sub_exp_sub_one_le_klFun
            (x := (R.rnDeriv Q y).toReal) ENNReal.toReal_nonneg (-(ψ y) / (ε : ℝ))
          exact (show R.rnDeriv Q y * ENNReal.ofReal (-(ψ y) / (ε : ℝ)) =
              ENNReal.ofReal ((R.rnDeriv Q y).toReal * (-(ψ y) / (ε : ℝ))) by
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]).trans_le
            ((ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
              (ENNReal.ofReal_add (klFun_nonneg ENNReal.toReal_nonneg) (Real.exp_pos _).le))
      calc ∫⁻ y, (R.rnDeriv Q * fun y ↦ ENNReal.ofReal (-(ψ y) / (ε : ℝ))) y ∂Q
          ≤ ∫⁻ y, (ENNReal.ofReal (klFun (R.rnDeriv Q y).toReal) +
              ENNReal.ofReal (Real.exp (-(ψ y) / (ε : ℝ)))) ∂Q := lintegral_mono_ae hpt
        _ = klDiv R Q + ∫⁻ y, ENNReal.ofReal (Real.exp (-(ψ y) / (ε : ℝ))) ∂Q := by
            rw [lintegral_add_left' (f := fun y ↦ ENNReal.ofReal (klFun (R.rnDeriv Q y).toReal))
              (ENNReal.continuous_ofReal.measurable.comp <| measurable_klFun.comp
                (Measure.measurable_rnDeriv R Q).ennreal_toReal).aemeasurable,
              klDiv_eq_lintegral_klFun_of_ac hRQ]
        _ < ∞ := ENNReal.add_lt_top.mpr ⟨hkl_fin.lt_top, by
            simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using
              hψ_exp.hasFiniteIntegral⟩
    rw [show ∫⁻ y, ENNReal.ofReal (-ψ y) ∂R =
        (ε : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (-(ψ y) / (ε : ℝ)) ∂R by
      simp_rw [fun y ↦ show ENNReal.ofReal (-ψ y) = (ε : ℝ≥0∞) * ENNReal.ofReal (-(ψ y) / (ε : ℝ))
        by rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε),
          mul_div_cancel₀ _ hεr.ne']]
      exact lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hg_fin
  refine ⟨hψ_asmR, ?_⟩
  calc ∫⁻ y, ‖ψ y‖ₑ ∂R
      ≤ ∫⁻ y, (ENNReal.ofReal (ψ y) + ENNReal.ofReal (-ψ y)) ∂R := lintegral_mono fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; rcases le_total 0 (ψ y) with h | h
        · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
        · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
    _ = (∫⁻ y, ENNReal.ofReal (ψ y) ∂R) + ∫⁻ y, ENNReal.ofReal (-ψ y) ∂R :=
        lintegral_add_left'
          (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hψ_asmR.aemeasurable) _
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hpos_fin, hneg_fin⟩

/-- **Weak duality for potentials admissible on a full-measure rectangle**: if `φ ∈ L¹(P)` and
`exp(-ψ / ε) ∈ L¹(Q)` satisfy `ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)` on a measurable full-measure
rectangle `A ×ˢ B`, then `ENNReal.ofReal (dualObj ε P Q φ ψ) ≤ proxKLDiv c ε P Q`. -/
theorem dualObj_le_proxKLDiv_of_ae_admissible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε) {P : Measure X} {Q : Measure Y}
    [IsProbabilityMeasure Q] {A : Set X} {B : Set Y} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : P Aᶜ = 0) (hB : Q Bᶜ = 0) {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ P)
    (hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q)
    (hadm : ∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) :
    ENNReal.ofReal (dualObj ε P Q φ ψ) ≤ proxKLDiv c ε P Q := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  rw [proxKLDiv_def, proxCostOTDiv_def, le_proxOTDiv_iff]
  intro R
  by_cases hkl_top : klDiv (R : Measure Y) Q = ∞
  · have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
    rw [hkl_top, ENNReal.mul_top hε0, add_top]; exact le_top
  rw [TauCeti.transportCost_def, ENNReal.iInf_add]
  refine le_iInf fun π ↦ ?_; rw [ENNReal.iInf_add]; refine le_iInf fun hπ ↦ ?_
  by_cases hπ_top : ∫⁻ z, c z ∂π = ∞
  · rw [hπ_top, top_add]; exact le_top
  have hψR := integrable_psi_of_coupling hε hπ hπ_top hkl_top hAm hBm hA hB hφ hψ_exp hadm
  have hRQ : (R : Measure Y) ≪ Q := (klDiv_ne_top_iff.mp hkl_top).1
  have hsplit : dualObj ε P Q φ ψ = ((∫ x, φ x ∂P) + ∫ y, ψ y ∂(R : Measure Y)) +
      (ε : ℝ) * ((∫ y, -(ψ y) / (ε : ℝ) ∂(R : Measure Y)) -
        Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q)) := by
    rw [dualObj_def, integral_div, integral_neg]; field_simp [hεr.ne']; ring
  rw [hsplit]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · rw [← (coupling_integral_add hπ hφ hψR).2]
    refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono_ae ?_)
    filter_upwards [coupling_ae_rect hπ hRQ hAm hBm hA hB] with z ⟨hz1, hz2⟩
    exact hadm z.1 hz1 z.2 hz2
  · rw [ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hψR.neg.div_const (ε : ℝ)) hψ_exp) _

/-- **Theorem 3.3(d) (`thm:duality.optimizers`, eqs. `optimalR*1`–`optimalR*2`)**: Primal-dual
optimality relations characterizing the unique primal minimizer `R*` and any dual maximizer
`(φ*, ψ*)` admissible on a full-measure rectangle `A ×ˢ B`. -/
theorem proxKLDiv_optimizer_characterization {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    (hfin : proxKLDiv c ε P Q ≠ ∞) {Rstar : ProbabilityMeasure Y}
    (hmin : TauCeti.transportCost c P (Rstar : Measure Y) +
      (ε : ℝ≥0∞) * klDiv (Rstar : Measure Y) Q = proxKLDiv c ε P Q)
    {A : Set X} {B : Set Y} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : P Aᶜ = 0) (hB : Q Bᶜ = 0) {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ P)
    (hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q)
    (hadm : ∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y))
    (hmax : dualObj ε P Q φ ψ = (proxKLDiv c ε P Q).toReal) :
    let Z := ∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q
    0 < Z ∧ Integrable ψ (Rstar : Measure Y) ∧
    TauCeti.transportCost c P (Rstar : Measure Y) =
      ENNReal.ofReal ((∫ x, φ x ∂P) + ∫ y, ψ y ∂(Rstar : Measure Y)) ∧
    (Rstar : Measure Y) =
      Q.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-(ψ y) / (ε : ℝ)) / Z)) ∧
    (Rstar : Measure Y).rnDeriv Q =ᵐ[Q]
      (fun y ↦ ENNReal.ofReal (Real.exp (-(ψ y) / (ε : ℝ)) / Z)) ∧
    ∀ π : Measure (X × Y), TauCeti.IsOptimalCoupling c π P (Rstar : Measure Y) →
      ∀ᵐ z ∂π, φ z.1 + ψ z.2 = (c z).toReal ∧ ENNReal.ofReal (φ z.1 + ψ z.2) = c z := by
  intro Z
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hZ_pos : 0 < Z := integral_exp_pos' hψ_exp
  have hT_fin : TauCeti.transportCost c P (Rstar : Measure Y) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hmin ▸ le_self_add)
  have hkl_fin : klDiv (Rstar : Measure Y) Q ≠ ∞ := fun htop ↦
    hfin (by rw [← hmin, htop, ENNReal.mul_top hε0, add_top])
  have hRQ : (Rstar : Measure Y) ≪ Q := (klDiv_ne_top_iff.mp hkl_fin).1
  have hllr_int : Integrable (llr (Rstar : Measure Y) Q) (Rstar : Measure Y) :=
    (klDiv_ne_top_iff.mp hkl_fin).2
  obtain ⟨π₀, hπ₀⟩ := TauCeti.exists_isOptimalCoupling P (Rstar : Measure Y) hc
  have hπ₀_fin : ∫⁻ z, c z ∂π₀ ≠ ∞ := by rw [hπ₀.lintegral_eq]; exact hT_fin
  have hψR := integrable_psi_of_coupling hε hπ₀.toIsCoupling hπ₀_fin hkl_fin hAm hBm hA hB hφ
    hψ_exp hadm
  let f : Y → ℝ := fun y ↦ -(ψ y) / (ε : ℝ) - Real.log Z
  let Qψ : Measure Y := Q.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-(ψ y) / (ε : ℝ)) / Z))
  have hdiv_int : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ)) / Z) Q := hψ_exp.div_const Z
  have hQψ_prob : IsProbabilityMeasure Qψ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdiv_int
        (Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le),
      integral_div, div_self hZ_pos.ne', ENNReal.ofReal_one]⟩
  have hR_ac_Qψ : (Rstar : Measure Y) ≪ Qψ := hRQ.trans <| Measure.AbsolutelyContinuous.mk
    fun s hs hs0 ↦ by
      rw [withDensity_apply _ hs] at hs0
      have hae0 := (lintegral_eq_zero_iff' (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        hdiv_int.aestronglyMeasurable.aemeasurable).restrict).mp hs0
      simpa [ae_iff, Measure.restrict_apply_univ] using hae0.mono fun _ hy ↦
        (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ_pos)).ne' hy
  have hllr_Qψ : llr Qψ Q =ᵐ[Q] f := by
    have hEq : (fun y ↦ ENNReal.ofReal (Real.exp (-(ψ y) / (ε : ℝ)) / Z)) =
        fun y ↦ ENNReal.ofReal (Real.exp (f y)) :=
      funext fun y ↦ by simp only [f, Real.exp_sub, Real.exp_log hZ_pos]
    change llr (Q.withDensity _) Q =ᵐ[Q] f; rw [hEq]
    exact TauCeti.llr_withDensity_exp
      (((aestronglyMeasurable_of_exp_div hε hψ_exp).aemeasurable.neg.div_const (ε : ℝ)).sub
        aemeasurable_const)
  have hllr_R_Qψ : llr (Rstar : Measure Y) Qψ =ᵐ[(Rstar : Measure Y)]
      fun y ↦ llr (Rstar : Measure Y) Q y - f y := by
    filter_upwards [TauCeti.llr_add_llr hR_ac_Qψ hRQ, hRQ hllr_Qψ] with y h1 h2
    simp only [Pi.add_apply] at h1; linarith
  have hψR_div : Integrable (fun y ↦ -(ψ y) / (ε : ℝ)) (Rstar : Measure Y) :=
    hψR.neg.div_const (ε : ℝ)
  have hf_intR : Integrable f (Rstar : Measure Y) := hψR_div.sub (integrable_const (Real.log Z))
  have hllr_Qψ_int : Integrable (llr (Rstar : Measure Y) Qψ) (Rstar : Measure Y) :=
    (integrable_congr hllr_R_Qψ.symm).mp (hllr_int.sub hf_intR)
  have hkl_Qψ_fin : klDiv (Rstar : Measure Y) Qψ ≠ ∞ := klDiv_ne_top hR_ac_Qψ hllr_Qψ_int
  have hkl_toReal : ∀ {ν : Measure Y} [IsProbabilityMeasure ν] (hac : (Rstar : Measure Y) ≪ ν)
      (hi : Integrable (llr (Rstar : Measure Y) ν) (Rstar : Measure Y)),
      (klDiv (Rstar : Measure Y) ν).toReal =
        ∫ y, llr (Rstar : Measure Y) ν y ∂(Rstar : Measure Y) := fun hac hi ↦ by
    rw [klDiv_of_ac_of_integrable hac hi,
      ENNReal.toReal_ofReal (integral_llr_add_sub_measure_univ_nonneg hac hi)]
    simp [probReal_univ]
  have hkl_decomp : (klDiv (Rstar : Measure Y) Q).toReal = (klDiv (Rstar : Measure Y) Qψ).toReal +
      (∫ y, -(ψ y) / (ε : ℝ) ∂(Rstar : Measure Y)) - Real.log Z := by
    rw [hkl_toReal hRQ hllr_int, hkl_toReal hR_ac_Qψ hllr_Qψ_int,
      integral_congr_ae hllr_R_Qψ, integral_sub hllr_int hf_intR]
    simp only [f]
    rw [integral_sub hψR_div (integrable_const _), integral_const, probReal_univ, one_smul]; ring
  have hgap : ∀ π : Measure (X × Y), TauCeti.IsOptimalCoupling c π P (Rstar : Measure Y) →
      Integrable (fun z ↦ (c z).toReal - (φ z.1 + ψ z.2)) π ∧
      (∀ᵐ z ∂π, 0 ≤ (c z).toReal - (φ z.1 + ψ z.2) ∧ c z ≠ ∞) ∧
      ∫ z, ((c z).toReal - (φ z.1 + ψ z.2)) ∂π =
        (TauCeti.transportCost c P (Rstar : Measure Y)).toReal -
          ((∫ x, φ x ∂P) + ∫ y, ψ y ∂(Rstar : Measure Y)) := fun π hπ ↦ by
    have hπ_fin : ∫⁻ z, c z ∂π ≠ ∞ := by rw [hπ.lintegral_eq]; exact hT_fin
    have hc_fin : ∀ᵐ z ∂π, c z ≠ ∞ := (ae_lt_top hc.measurable hπ_fin).mono fun _ h ↦ h.ne
    have hc_int := integrable_toReal_of_lintegral_ne_top hc.measurable.aemeasurable hπ_fin
    obtain ⟨hsum_π, hsum_eq⟩ := coupling_integral_add hπ.toIsCoupling hφ hψR
    refine ⟨hc_int.sub hsum_π, ?_, ?_⟩
    · filter_upwards [coupling_ae_rect hπ.toIsCoupling hRQ hAm hBm hA hB, hc_fin]
        with z ⟨hz1, hz2⟩ htop
      exact ⟨by linarith [(ENNReal.ofReal_le_iff_le_toReal htop).mp (hadm z.1 hz1 z.2 hz2)], htop⟩
    · rw [integral_sub hc_int hsum_π, ← hπ.lintegral_eq,
        integral_toReal hc.measurable.aemeasurable (hc_fin.mono fun _ h ↦ h.lt_top), hsum_eq]
  obtain ⟨_, hnonneg₀, hgap₀⟩ := hgap π₀ hπ₀
  have hT_ge : 0 ≤ (TauCeti.transportCost c P (Rstar : Measure Y)).toReal -
      ((∫ x, φ x ∂P) + ∫ y, ψ y ∂(Rstar : Measure Y)) :=
    hgap₀ ▸ integral_nonneg_of_ae (hnonneg₀.mono fun _ h ↦ h.1)
  have hsum_zero : ((TauCeti.transportCost c P (Rstar : Measure Y)).toReal -
      ((∫ x, φ x ∂P) + ∫ y, ψ y ∂(Rstar : Measure Y))) +
      (ε : ℝ) * (klDiv (Rstar : Measure Y) Qψ).toReal = 0 := by
    have hprox : (proxKLDiv c ε P Q).toReal = (TauCeti.transportCost c P (Rstar : Measure Y)).toReal
        + (ε : ℝ) * (klDiv (Rstar : Measure Y) Q).toReal := by
      rw [← hmin, ENNReal.toReal_add hT_fin (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_fin),
        ENNReal.toReal_mul, ENNReal.coe_toReal]
    have hψ_div : (ε : ℝ) * (∫ y, -(ψ y) / (ε : ℝ) ∂(Rstar : Measure Y)) =
        -(∫ y, ψ y ∂(Rstar : Measure Y)) := by rw [integral_div, integral_neg]; field_simp [hεr.ne']
    rw [dualObj_def] at hmax; have h1 := hmax.trans hprox; rw [hkl_decomp] at h1; nlinarith
  have hkl_Qψ_zero : (klDiv (Rstar : Measure Y) Qψ).toReal = 0 :=
    (mul_eq_zero.mp (show (ε : ℝ) * (klDiv (Rstar : Measure Y) Qψ).toReal = 0 by
      nlinarith [mul_nonneg hεr.le
        (ENNReal.toReal_nonneg (a := klDiv (Rstar : Measure Y) Qψ))])).resolve_left hεr.ne'
  have hT_eq_real : (TauCeti.transportCost c P (Rstar : Measure Y)).toReal =
      (∫ x, φ x ∂P) + ∫ y, ψ y ∂(Rstar : Measure Y) := by nlinarith
  have hR_eq_Qψ : (Rstar : Measure Y) = Qψ :=
    klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp hkl_Qψ_zero |>.resolve_right hkl_Qψ_fin)
  refine ⟨hZ_pos, hψR, by rw [← hT_eq_real, ENNReal.ofReal_toReal hT_fin], hR_eq_Qψ,
    hR_eq_Qψ ▸ Measure.rnDeriv_withDensity₀ Q
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        hdiv_int.aestronglyMeasurable.aemeasurable),
    fun π hπ ↦ ?_⟩
  obtain ⟨hint_gap, hnonneg_gap, heq_gap⟩ := hgap π hπ
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hnonneg_gap.mono fun _ h ↦ h.1) hint_gap).mp
    (by rw [heq_gap, hT_eq_real, sub_self])
  filter_upwards [hae0, hnonneg_gap] with z hz ⟨_, htop⟩
  have hreal : φ z.1 + ψ z.2 = (c z).toReal := by simp only [Pi.zero_apply] at hz; linarith
  exact ⟨hreal, by rw [hreal, ENNReal.ofReal_toReal htop]⟩

/-- **Uniqueness of dual maximizers (Theorem 3.3(b)-(c))**: Any two dual maximizers `(φ₁, ψ₁)` and
`(φ₂, ψ₂)` admissible on full-measure rectangles differ almost surely by a constant shift
`φ₁ =ᵐ[P] φ₂ - a` and `ψ₁ =ᵐ[Q] ψ₂ + a`. -/
theorem proxKLDiv_dual_maximizer_unique {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    (hfin : proxKLDiv c ε P Q ≠ ∞) {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA₁m : MeasurableSet A₁) (hB₁m : MeasurableSet B₁)
    (hA₂m : MeasurableSet A₂) (hB₂m : MeasurableSet B₂)
    (hA₁ : P A₁ᶜ = 0) (hB₁ : Q B₁ᶜ = 0) (hA₂ : P A₂ᶜ = 0) (hB₂ : Q B₂ᶜ = 0)
    {φ₁ φ₂ : X → ℝ} {ψ₁ ψ₂ : Y → ℝ} (hφ₁ : Integrable φ₁ P) (hφ₂ : Integrable φ₂ P)
    (hψ₁_exp : Integrable (fun y ↦ Real.exp (-(ψ₁ y) / (ε : ℝ))) Q)
    (hψ₂_exp : Integrable (fun y ↦ Real.exp (-(ψ₂ y) / (ε : ℝ))) Q)
    (hadm₁ : ∀ x ∈ A₁, ∀ y ∈ B₁, ENNReal.ofReal (φ₁ x + ψ₁ y) ≤ c (x, y))
    (hadm₂ : ∀ x ∈ A₂, ∀ y ∈ B₂, ENNReal.ofReal (φ₂ x + ψ₂ y) ≤ c (x, y))
    (hmax₁ : dualObj ε P Q φ₁ ψ₁ = (proxKLDiv c ε P Q).toReal)
    (hmax₂ : dualObj ε P Q φ₂ ψ₂ = (proxKLDiv c ε P Q).toReal) :
    ∃ a : ℝ, (φ₁ =ᵐ[P] fun x ↦ φ₂ x - a) ∧ (ψ₁ =ᵐ[Q] fun y ↦ ψ₂ y + a) := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨Rstar, hmin, _⟩ := existsUnique_proxKLDiv_minimizer_of_ne_top hc hε P Q hfin
  obtain ⟨hZ₁_pos, _, _, _, hrn₁, hopt₁⟩ :=
    proxKLDiv_optimizer_characterization hc hε hfin hmin hA₁m hB₁m hA₁ hB₁ hφ₁ hψ₁_exp hadm₁ hmax₁
  obtain ⟨hZ₂_pos, _, _, _, hrn₂, hopt₂⟩ :=
    proxKLDiv_optimizer_characterization hc hε hfin hmin hA₂m hB₂m hA₂ hB₂ hφ₂ hψ₂_exp hadm₂ hmax₂
  set Z₁ := ∫ y, Real.exp (-(ψ₁ y) / (ε : ℝ)) ∂Q
  set Z₂ := ∫ y, Real.exp (-(ψ₂ y) / (ε : ℝ)) ∂Q
  set a : ℝ := (ε : ℝ) * (Real.log Z₂ - Real.log Z₁)
  have hψ_ae : ψ₁ =ᵐ[Q] fun y ↦ ψ₂ y + a := by
    filter_upwards [hrn₁, hrn₂] with y hy₁ hy₂
    have hlog := congrArg Real.log <| (ENNReal.ofReal_eq_ofReal_iff
      (div_nonneg (Real.exp_pos _).le hZ₁_pos.le)
      (div_nonneg (Real.exp_pos _).le hZ₂_pos.le)).mp (hy₁.symm.trans hy₂)
    rw [Real.log_div (Real.exp_pos _).ne' hZ₁_pos.ne',
      Real.log_div (Real.exp_pos _).ne' hZ₂_pos.ne', Real.log_exp, Real.log_exp] at hlog
    have hmul := congrArg ((ε : ℝ) * ·) hlog
    have hmul' : ∀ u v : ℝ, (ε : ℝ) * (-u / (ε : ℝ) - v) = -u - (ε : ℝ) * v :=
      fun _ _ ↦ by field_simp [hεr.ne']
    rw [hmul', hmul'] at hmul; linarith
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hRQ : (Rstar : Measure Y) ≪ Q :=
    (klDiv_ne_top_iff.mp fun htop ↦ hfin (by rw [← hmin, htop, ENNReal.mul_top hε0, add_top])).1
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling P (Rstar : Measure Y) hc
  have hfst : π.map Prod.fst = P := hπ.toIsCoupling.fst_eq
  have hsnd : π.map Prod.snd = (Rstar : Measure Y) := hπ.toIsCoupling.snd_eq
  have hqmp_snd : QuasiMeasurePreserving Prod.snd π (Rstar : Measure Y) :=
    ⟨measurable_snd.aemeasurable, by rw [hsnd]⟩
  have hqmp_fst : QuasiMeasurePreserving Prod.fst π P :=
    ⟨measurable_fst.aemeasurable, by rw [hfst]⟩
  let φ₁' := hφ₁.aestronglyMeasurable.mk φ₁
  let φ₂' := hφ₂.aestronglyMeasurable.mk φ₂
  have hφ'_ae_π : ∀ᵐ z ∂π, φ₁' z.1 = φ₂' z.1 - a := by
    filter_upwards [hopt₁ π hπ, hopt₂ π hπ, hqmp_snd.ae (hRQ hψ_ae),
      hqmp_fst.ae hφ₁.aestronglyMeasurable.ae_eq_mk,
      hqmp_fst.ae hφ₂.aestronglyMeasurable.ae_eq_mk] with z h1 h2 hψz hm1 hm2
    linarith [h1.1, h2.1]
  have hφ'_ae_P : φ₁' =ᵐ[P] fun x ↦ φ₂' x - a := by
    have hs : MeasurableSet {x : X | φ₁' x = φ₂' x - a} :=
      measurableSet_eq_fun hφ₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        (hφ₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable.sub measurable_const)
    rw [EventuallyEq, ae_iff]; change P {x : X | φ₁' x = φ₂' x - a}ᶜ = 0
    rw [← hfst, Measure.map_apply measurable_fst hs.compl]
    simpa [ae_iff, Set.preimage] using hφ'_ae_π
  refine ⟨a, ?_, hψ_ae⟩
  filter_upwards [hφ₁.aestronglyMeasurable.ae_eq_mk, hφ₂.aestronglyMeasurable.ae_eq_mk, hφ'_ae_P]
    with x h1 h2 h3
  dsimp only [φ₁', φ₂'] at h3; rw [h1, h3, ← h2]

end OptimizerCharacterization

section UniformContinuousMaximizer

private lemma modulus_of_eq_iInf_sub {α β : Type*} [PseudoMetricSpace α] [Nonempty β]
    {k : α → β → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, f a = ⨅ b, (k a b - g b)) (hbdd : ∀ a, BddBelow (Set.range fun b ↦ k a b - g b))
    {δ r : ℝ} (hk : ∀ a₁ a₂ b, dist a₁ a₂ < r → |k a₁ b - k a₂ b| ≤ δ)
    {a₁ a₂ : α} (ha : dist a₁ a₂ < r) : |f a₁ - f a₂| ≤ δ := by
  have hstep : ∀ u v, dist u v < r → f u - δ ≤ f v := fun u v huv ↦
    hf v ▸ le_ciInf fun b ↦ by
      have h1 : f u ≤ k u b - g b := hf u ▸ ciInf_le (hbdd u) b
      linarith [(abs_le.mp (hk u v b huv)).2]
  exact abs_le.mpr ⟨by linarith [hstep a₂ a₁ (by rwa [dist_comm])], by linarith [hstep a₁ a₂ ha]⟩

private lemma double_cTransform_normalized {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) {M : ℝ} (hM : ∀ z, 0 ≤ c z ∧ c z ≤ M)
    (x₀ : X) [Nonempty Y] {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {φ₀ : X → ℝ} {ψ₀ : Y → ℝ} (hφ₀_m : Measurable φ₀) (hφ₀_b : ∃ C, ∀ x, |φ₀ x| ≤ C)
    (hψ₀_m : Measurable ψ₀) (hψ₀_b : ∃ C, ∀ y, |ψ₀ y| ≤ C) (hadm₀ : DualAdmissibleReal c φ₀ ψ₀) :
    ∃ (φ₂ : X → ℝ) (ψ₂ : Y → ℝ), (∀ x, |φ₂ x| ≤ M) ∧ (∀ y, |ψ₂ y| ≤ M) ∧
      UniformContinuous φ₂ ∧ UniformContinuous ψ₂ ∧ DualAdmissibleReal c φ₂ ψ₂ ∧
      (∀ y, ψ₂ y = ⨅ x, (c (x, y) - φ₂ x)) ∧ (∀ x, φ₂ x = ⨅ y, (c (x, y) - ψ₂ y)) ∧
      dualObj ε P Q φ₀ ψ₀ ≤ dualObj ε P Q φ₂ ψ₂ := by
  have : Nonempty X := ⟨x₀⟩; rw [dualAdmissibleReal_iff] at hadm₀
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  let ψ₁ : Y → ℝ := fun y ↦ ⨅ x, (c (x, y) - φ₀ x)
  have hbdd_ψ₁ : ∀ y, BddBelow (Set.range fun x ↦ c (x, y) - φ₀ x) :=
    fun y ↦ ⟨ψ₀ y, by rintro _ ⟨x, rfl⟩; linarith [hadm₀ x y]⟩
  have hψ₀_le : ∀ y, ψ₀ y ≤ ψ₁ y := fun y ↦ le_ciInf fun x ↦ by linarith [hadm₀ x y]
  have hadm₁ : ∀ x y, φ₀ x + ψ₁ y ≤ c (x, y) := fun x y ↦ by linarith [ciInf_le (hbdd_ψ₁ y) x]
  let φ₁ : X → ℝ := fun x ↦ ⨅ y, (c (x, y) - ψ₁ y)
  have hbdd_φ₁ : ∀ x, BddBelow (Set.range fun y ↦ c (x, y) - ψ₁ y) :=
    fun x ↦ ⟨φ₀ x, by rintro _ ⟨y, rfl⟩; linarith [hadm₁ x y]⟩
  have hφ₀_le : ∀ x, φ₀ x ≤ φ₁ x := fun x ↦ le_ciInf fun y ↦ by linarith [hadm₁ x y]
  have hadm₁' : ∀ x y, φ₁ x + ψ₁ y ≤ c (x, y) := fun x y ↦ by linarith [ciInf_le (hbdd_φ₁ x) y]
  have hψ₁_conj : ∀ y, ψ₁ y = ⨅ x, (c (x, y) - φ₁ x) := fun y ↦
    le_antisymm (le_ciInf fun x ↦ by linarith [hadm₁' x y])
      (ciInf_mono ⟨ψ₁ y, by rintro _ ⟨x, rfl⟩; linarith [hadm₁' x y]⟩
        fun x ↦ by linarith [hφ₀_le x])
  let a : ℝ := φ₁ x₀; let φ₂ : X → ℝ := fun x ↦ φ₁ x - a; let ψ₂ : Y → ℝ := fun y ↦ ψ₁ y + a
  have hφ₂_x₀ : φ₂ x₀ = 0 := sub_self a
  have hadm₂ : ∀ x y, φ₂ x + ψ₂ y ≤ c (x, y) := fun x y ↦ by
    simp only [φ₂, ψ₂]; linarith [hadm₁' x y]
  have hbdd_φ₂ : ∀ x, BddBelow (Set.range fun y ↦ c (x, y) - ψ₂ y) :=
    fun x ↦ ⟨φ₂ x, by rintro _ ⟨y, rfl⟩; linarith [hadm₂ x y]⟩
  have hbdd_ψ₂ : ∀ y, BddBelow (Set.range fun x ↦ c (x, y) - φ₂ x) :=
    fun y ↦ ⟨ψ₂ y, by rintro _ ⟨x, rfl⟩; linarith [hadm₂ x y]⟩
  have hφ₂_conj : ∀ x, φ₂ x = ⨅ y, (c (x, y) - ψ₂ y) := fun x ↦
    le_antisymm (le_ciInf fun y ↦ by linarith [hadm₂ x y]) <| by
      have hle : (⨅ y, (c (x, y) - ψ₂ y)) + a ≤ ⨅ y, (c (x, y) - ψ₁ y) :=
        le_ciInf fun y ↦ by have := ciInf_le (hbdd_φ₂ x) y; simp only [ψ₂] at this; linarith
      change (⨅ y, (c (x, y) - ψ₂ y)) ≤ (⨅ y, (c (x, y) - ψ₁ y)) - a; linarith
  have hψ₂_conj : ∀ y, ψ₂ y = ⨅ x, (c (x, y) - φ₂ x) := fun y ↦
    le_antisymm (le_ciInf fun x ↦ by linarith [hadm₂ x y]) <| by
      have h1 : (⨅ x, (c (x, y) - φ₂ x)) - a ≤ ψ₁ y := by
        rw [hψ₁_conj y]
        exact le_ciInf fun x ↦ by have := ciInf_le (hbdd_ψ₂ y) x; simp only [φ₂] at this; linarith
      simp only [ψ₂]; linarith
  have hψ₂_le_M : ∀ y, ψ₂ y ≤ M := fun y ↦ by
    have h1 : ψ₂ y ≤ c (x₀, y) - φ₂ x₀ := hψ₂_conj y ▸ ciInf_le (hbdd_ψ₂ y) x₀
    rw [hφ₂_x₀, sub_zero] at h1; exact h1.trans (hM (x₀, y)).2
  have hφ₂_le_M : ∀ x, φ₂ x ≤ M := fun x ↦ by
    have h1 : φ₂ x - M ≤ φ₂ x₀ := hφ₂_conj x₀ ▸
      le_ciInf fun y ↦ by linarith [hadm₂ x y, (hM (x, y)).2, (hM (x₀, y)).1]
    linarith [hφ₂_x₀]
  have hφ₂_abs : ∀ x, |φ₂ x| ≤ M := fun x ↦ abs_le.mpr
    ⟨hφ₂_conj x ▸ le_ciInf fun y ↦ by linarith [(hM (x, y)).1, hψ₂_le_M y], hφ₂_le_M x⟩
  have hψ₂_abs : ∀ y, |ψ₂ y| ≤ M := fun y ↦ abs_le.mpr
    ⟨hψ₂_conj y ▸ le_ciInf fun x ↦ by linarith [(hM (x, y)).1, hφ₂_le_M x], hψ₂_le_M y⟩
  have hφ₂_uc : UniformContinuous φ₂ := Metric.uniformContinuous_iff.mpr fun δ hδ ↦
    let ⟨r, hr, hcr⟩ := Metric.uniformContinuous_iff.mp hc_uc (δ / 2) (by positivity)
    ⟨r, hr, fun x x' hx ↦ by
      rw [Real.dist_eq]; linarith [modulus_of_eq_iInf_sub hφ₂_conj hbdd_φ₂
        (fun x₁ x₂ y h ↦ by simpa [Real.dist_eq] using (hcr (by simpa [Prod.dist_eq] using h)).le)
        hx]⟩
  have hψ₂_uc : UniformContinuous ψ₂ := Metric.uniformContinuous_iff.mpr fun δ hδ ↦
    let ⟨r, hr, hcr⟩ := Metric.uniformContinuous_iff.mp hc_uc (δ / 2) (by positivity)
    ⟨r, hr, fun y y' hy ↦ by
      rw [Real.dist_eq]; linarith [modulus_of_eq_iInf_sub (k := fun y x ↦ c (x, y)) hψ₂_conj hbdd_ψ₂
        (fun y₁ y₂ x h ↦ by simpa [Real.dist_eq] using (hcr (by simpa [Prod.dist_eq] using h)).le)
        hy]⟩
  obtain ⟨Cφ, hCφ⟩ := hφ₀_b; obtain ⟨Cψ, hCψ⟩ := hψ₀_b
  have hφ₁_int : Integrable φ₁ P :=
    (show φ₁ = fun x ↦ φ₂ x + a from funext fun _ ↦ by simp [φ₂]) ▸
      (Integrable.of_bound hφ₂_uc.continuous.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ₂_abs x)).add
        (integrable_const a)
  have hψ₁_exp : Integrable (fun y ↦ Real.exp (-(ψ₁ y) / (ε : ℝ))) Q :=
    (show (fun y ↦ Real.exp (-(ψ₁ y) / (ε : ℝ))) =
      fun y ↦ Real.exp (a / (ε : ℝ)) * Real.exp (-(ψ₂ y) / (ε : ℝ)) from
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; simp only [ψ₂]; ring) ▸
      (integrable_exp_neg_div_of_ae_le (Q := Q) (ε := ε) hψ₂_uc.continuous.aestronglyMeasurable
        (B := M / (ε : ℝ)) (Eventually.of_forall fun y ↦
          div_le_div_of_nonneg_right ((neg_le_abs _).trans (hψ₂_abs y)) hεr.le)).const_mul _
  exact ⟨φ₂, ψ₂, hφ₂_abs, hψ₂_abs, hφ₂_uc, hψ₂_uc, (dualAdmissibleReal_iff _ _ _).mpr hadm₂,
    hψ₂_conj, hφ₂_conj,
    calc dualObj ε P Q φ₀ ψ₀
        ≤ dualObj ε P Q φ₁ ψ₁ := dualObj_mono hε
          (Integrable.of_bound hφ₀_m.aestronglyMeasurable Cφ
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hCφ x))
          hφ₁_int (integrable_exp_neg_div_of_ae_le (Q := Q) (ε := ε) hψ₀_m.aestronglyMeasurable
            (B := Cψ / (ε : ℝ)) (Eventually.of_forall fun y ↦
              div_le_div_of_nonneg_right ((neg_le_abs _).trans (hCψ y)) hεr.le))
          hψ₁_exp hφ₀_le hψ₀_le
      _ = dualObj ε P Q (fun x ↦ φ₁ x + (-a)) (fun y ↦ ψ₁ y - (-a)) :=
          (dualObj_add_const_sub_const hε hφ₁_int hψ₁_exp (-a)).symm
      _ = dualObj ε P Q φ₂ ψ₂ := by simp [φ₂, ψ₂, sub_eq_add_neg]⟩

/-- **Theorem 3.3(b) (`thm:duality.optimizers`, existence)**: On Polish metric Borel spaces `X, Y`,
for a bounded uniformly continuous nonnegative cost `c : X × Y → ℝ` and `ε > 0`, there exists a
conjugate pair of bounded uniformly continuous potentials `(φ*, ψ*)` maximizing `dualObj`. -/
theorem exists_dual_maximizer_uniformContinuous {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) (hc_bdd : ∃ M, ∀ z, 0 ≤ c z ∧ c z ≤ M)
    {ε : ℝ≥0} (hε : 0 < ε) (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    ∃ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ),
      UniformContinuous φ ∧ UniformContinuous ψ ∧ DualAdmissibleReal c φ ψ ∧
      (∀ y, ψ y = ⨅ x, (c (x, y) - φ x)) ∧ (∀ x, φ x = ⨅ y, (c (x, y) - ψ y)) ∧
      dualObj ε P Q φ ψ = (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q).toReal ∧
      ENNReal.ofReal (dualObj ε P Q φ ψ) = proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q := by
  have : Nonempty X := nonempty_of_prob P; have : Nonempty Y := nonempty_of_prob Q
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨M, hM⟩ := hc_bdd
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set cE : X × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c z)
  have hfin : proxKLDiv cE ε P Q ≠ ∞ :=
    (proxKLDiv_eq_dualSupBounded_of_le_add (c := cE)
      (ENNReal.continuous_ofReal.comp hc_uc.continuous).lowerSemicontinuous
      (a := fun _ ↦ M) (b := fun _ ↦ 0)
      (fun x y ↦ by simpa only [add_zero] using ENNReal.ofReal_le_ofReal (hM (x, y)).2)
      hε P Q (integrable_const M) (integrable_const 0)).1
  have hdual := proxKLDiv_eq_dualSupBounded_of_bounded_continuous hc_uc.continuous ⟨M, hM⟩ hε P Q
  set D : ℝ := (proxKLDiv cE ε P Q).toReal
  obtain ⟨φ₀, ψ₀, hadm₀, hval₀⟩ := exists_maximizing_seq_bcf hfin hdual
  choose φn ψn hφnM hψnM hφn_uc hψn_uc hadmn hψn_c hφn_c hobjn using fun n ↦
    double_cTransform_normalized (P := P) (Q := Q) hc_uc hM x₀ hε (φ₀ n).continuous.measurable
      ⟨‖φ₀ n‖, fun x ↦ by simpa [Real.norm_eq_abs] using (φ₀ n).norm_coe_le_norm x⟩
      (ψ₀ n).continuous.measurable
      ⟨‖ψ₀ n‖, fun y ↦ by simpa [Real.norm_eq_abs] using (ψ₀ n).norm_coe_le_norm y⟩
      ((dualAdmissible_ofReal_iff (fun z ↦ (hM z).1) _ _).mp (hadm₀ n))
  have hequi_φ : ∀ δ > 0, ∃ r > 0, ∀ n x x', dist x x' < r → |φn n x - φn n x'| ≤ δ :=
    fun δ hδ ↦ let ⟨r, hr, hcr⟩ := Metric.uniformContinuous_iff.mp hc_uc δ hδ
      ⟨r, hr, fun n x x' h ↦ modulus_of_eq_iInf_sub (hφn_c n) (fun u ↦ ⟨φn n u, by
        rintro _ ⟨y, rfl⟩; linarith [(dualAdmissibleReal_iff _ _ _).mp (hadmn n) u y]⟩)
        (fun x₁ x₂ y h' ↦ by simpa [Real.dist_eq] using (hcr (by simpa [Prod.dist_eq] using h')).le)
        h⟩
  have hequi_ψ : ∀ δ > 0, ∃ r > 0, ∀ n y y', dist y y' < r → |ψn n y - ψn n y'| ≤ δ :=
    fun δ hδ ↦ let ⟨r, hr, hcr⟩ := Metric.uniformContinuous_iff.mp hc_uc δ hδ
      ⟨r, hr, fun n y y' h ↦ modulus_of_eq_iInf_sub (k := fun y x ↦ c (x, y)) (hψn_c n)
        (fun v ↦ ⟨ψn n v, by
          rintro _ ⟨x, rfl⟩; linarith [(dualAdmissibleReal_iff _ _ _).mp (hadmn n) x v]⟩)
        (fun y₁ y₂ x h' ↦ by simpa [Real.dist_eq] using (hcr (by simpa [Prod.dist_eq] using h')).le)
        h⟩
  obtain ⟨σ₁, φ_lim, hσ₁, hφlimM, hφlim_uc, hφ_tend⟩ :=
    exists_subseq_tendsto_of_uniformEquicontinuous hφnM hequi_φ
  obtain ⟨σ₂, ψ_lim, hσ₂, hψlimM, hψlim_uc, hψ_tend⟩ :=
    exists_subseq_tendsto_of_uniformEquicontinuous (fun k ↦ hψnM (σ₁ k))
      (fun δ hδ ↦ let ⟨r, hr, h⟩ := hequi_ψ δ hδ; ⟨r, hr, fun k ↦ h (σ₁ k)⟩)
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hφ_tend' : ∀ x, Tendsto (fun k ↦ φn (σ k) x) atTop (𝓝 (φ_lim x)) :=
    fun x ↦ (hφ_tend x).comp hσ₂.tendsto_atTop
  have hadm_lim : DualAdmissibleReal c φ_lim ψ_lim :=
    (dualAdmissibleReal_iff _ _ _).mpr fun x y ↦ le_of_tendsto ((hφ_tend' x).add (hψ_tend y))
      (Eventually.of_forall fun k ↦ (dualAdmissibleReal_iff _ _ _).mp (hadmn (σ k)) x y)
  have hint_φ_tend : Tendsto (fun k ↦ ∫ x, φn (σ k) x ∂P) atTop (𝓝 (∫ x, φ_lim x ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ (hφn_uc (σ k)).continuous.aestronglyMeasurable) (integrable_const M)
      (fun k ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφnM (σ k) x)
      (Eventually.of_forall hφ_tend')
  have hint_exp_tend : Tendsto (fun k ↦ ∫ y, Real.exp (-(ψn (σ k) y) / (ε : ℝ)) ∂Q) atTop
      (𝓝 (∫ y, Real.exp (-(ψ_lim y) / (ε : ℝ)) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (M / (ε : ℝ)))
      (fun k ↦ (Real.continuous_exp.comp
        ((continuous_neg.comp (hψn_uc (σ k)).continuous).div_const (ε : ℝ))).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          ((neg_le_abs _).trans (hψnM (σ k) y)) hεr.le))
      (Eventually.of_forall fun y ↦
        (Real.continuous_exp.tendsto _).comp (((hψ_tend y).neg).div_const (ε : ℝ)))
  have hψlim_exp : Integrable (fun y ↦ Real.exp (-(ψ_lim y) / (ε : ℝ))) Q :=
    integrable_exp_neg_div_of_ae_le hψlim_uc.continuous.aestronglyMeasurable
      (B := M / (ε : ℝ)) (Eventually.of_forall fun y ↦
        div_le_div_of_nonneg_right ((neg_le_abs _).trans (hψlimM y)) hεr.le)
  have hD_le_lim : D ≤ dualObj ε P Q φ_lim ψ_lim := le_of_tendsto_of_tendsto
    (show Tendsto (fun k : ℕ ↦ D - 1 / ((σ k : ℝ) + 1)) atTop (𝓝 D) by
      simpa [σ] using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hσ₁.comp hσ₂).tendsto_atTop))
    (show Tendsto (fun k ↦ dualObj ε P Q (φn (σ k)) (ψn (σ k))) atTop
        (𝓝 (dualObj ε P Q φ_lim ψ_lim)) by
      simp only [dualObj_def]; exact hint_φ_tend.sub (tendsto_const_nhds.mul
        ((Real.continuousAt_log (integral_exp_pos' hψlim_exp).ne').tendsto.comp hint_exp_tend)))
    (Eventually.of_forall fun k ↦ (hval₀ (σ k)).trans (hobjn (σ k)))
  obtain ⟨φs, ψs, hφsM, hψsM, hφs_uc, hψs_uc, hadms, hψs_conj, hφs_conj, hobj_ge⟩ :=
    double_cTransform_normalized (P := P) (Q := Q) hc_uc hM x₀ hε
      hφlim_uc.continuous.measurable ⟨M, hφlimM⟩
      hψlim_uc.continuous.measurable ⟨M, hψlimM⟩ hadm_lim
  have hobj_eq : dualObj ε P Q φs ψs = D := le_antisymm
    ((ENNReal.ofReal_le_iff_le_toReal hfin).mp (dualObj_le_of_dualAdmissibleReal (fun z ↦ (hM z).1)
      hε hφs_uc.continuous.measurable ⟨M, hφsM⟩ hψs_uc.continuous.measurable ⟨M, hψsM⟩ hadms))
    (hD_le_lim.trans hobj_ge)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup φs hφs_uc.continuous M
      (fun x ↦ by simpa [Real.norm_eq_abs] using hφsM x),
    BoundedContinuousFunction.ofNormedAddCommGroup ψs hψs_uc.continuous M
      (fun y ↦ by simpa [Real.norm_eq_abs] using hψsM y),
    hφs_uc, hψs_uc, hadms, hψs_conj, hφs_conj, hobj_eq, by
    change ENNReal.ofReal (dualObj ε P Q φs ψs) = proxKLDiv cE ε P Q
    rw [hobj_eq, ENNReal.ofReal_toReal hfin]⟩

end UniformContinuousMaximizer

section GeneralMaximizer

private lemma min_add_le_add_min {p q L : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hL : 0 ≤ L) :
    min (p + q) L ≤ min p L + min q L := by
  rcases le_total p L with hpL | hLp <;> rcases le_total q L with hqL | hLq
  · rw [min_eq_left hpL, min_eq_left hqL]; exact min_le_left _ _
  · rw [min_eq_left hpL, min_eq_right hLq]; linarith [min_le_right (p + q) L]
  · rw [min_eq_right hLp, min_eq_left hqL]; linarith [min_le_right (p + q) L]
  · rw [min_eq_right hLp, min_eq_right hLq]; linarith [min_le_right (p + q) L]

private lemma exists_tendsto_sum_smul_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℕ → E} {v : ℕ → F} {x : E} {y : F}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ F (v n)) atTop (𝓝 (toWeakSpace ℝ F y))) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ), (∀ m i, i ∈ s m → 0 ≤ w m i) ∧
      (∀ m, ∑ i ∈ s m, w m i = 1) ∧
      Tendsto (fun m ↦ ∑ i ∈ s m, w m i • u (m + i)) atTop (𝓝 x) ∧
      Tendsto (fun m ↦ ∑ i ∈ s m, w m i • v (m + i)) atTop (𝓝 y) := by
  have hprod : Tendsto (fun n ↦ toWeakSpace ℝ (E × F) (u n, v n)) atTop
      (𝓝 (toWeakSpace ℝ (E × F) (x, y))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu hv ⊢
    intro L
    have heq : ∀ (a : E) (b : F), L (a, b) = L (a, 0) + L (0, b) := fun a b ↦ by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← heq] using
      (hu (L.comp (ContinuousLinearMap.inl ℝ E F))).add
        (hv (L.comp (ContinuousLinearMap.inr ℝ E F)))
  obtain ⟨s, w, hw, hsum, ht⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hprod
  exact ⟨s, w, hw, hsum,
    by simpa [Function.comp_def, Prod.fst_sum] using (continuous_fst.tendsto _).comp ht,
    by simpa [Function.comp_def, Prod.snd_sum] using (continuous_snd.tendsto _).comp ht⟩

private lemma memLp_min_nat {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (l : ℕ) :
    MemLp (fun x ↦ min (f x) (l : ℝ)) 1 μ :=
  memLp_one_iff_integrable.mpr <| Integrable.of_bound
    (hf.aestronglyMeasurable.inf aestronglyMeasurable_const) (l : ℝ)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (hf0 x) (Nat.cast_nonneg l))]; exact min_le_right _ _)

private lemma isCompact_closure_truncated_Lp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {un : ℕ → α → ℝ} (hun_nn : ∀ n x, 0 ≤ un n x) (l : ℕ)
    (huT_mem : ∀ n, MemLp (fun x ↦ min (un n x) (l : ℝ)) 1 μ) :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) ''
      range fun n ↦ (huT_mem n).toLp (fun x ↦ min (un n x) (l : ℝ)))) := by
  refine Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable <|
    MeasureTheory.uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun f ↦ (Lp.stronglyMeasurable f.1).aestronglyMeasurable) fun _ _ ↦ ?_
  let C : ℝ≥0 := ⟨(l : ℝ) + 1, by positivity⟩
  refine ⟨C, fun ⟨_, n, rfl⟩ ↦ ?_⟩
  have hzero : ({x | C ≤ ‖((huT_mem n).toLp _ : α → ℝ) x‖₊}.indicator
      ((huT_mem n).toLp _ : α → ℝ)) =ᵐ[μ] 0 := by
    filter_upwards [(huT_mem n).coeFn_toLp] with x hx
    refine Set.indicator_of_notMem (fun hle ↦ ?_) _
    have hlt : ‖((huT_mem n).toLp _ : α → ℝ) x‖ ≤ (l : ℝ) := by
      rw [hx, Real.norm_of_nonneg (le_min (hun_nn n x) (Nat.cast_nonneg l))]; exact min_le_right _ _
    have hle' : (C : ℝ) ≤ ‖((huT_mem n).toLp _ : α → ℝ) x‖ := by exact_mod_cast hle
    change (l : ℝ) + 1 ≤ _ at hle'; linarith
  rw [eLpNorm_congr_ae hzero, eLpNorm_zero]; exact bot_le

private lemma ae_le_of_forall_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ S, MeasurableSet S → ∫ x in S, f x ∂μ ≤ ∫ x in S, g x ∂μ) : f ≤ᵐ[μ] g := by
  let S : Set α := {x | g x < f x}
  have hSm : MeasurableSet S := measurableSet_lt hgm hfm
  have hsub_nn : 0 ≤ᵐ[μ.restrict S] fun x ↦ f x - g x :=
    (ae_restrict_mem hSm).mono fun _ hx ↦ sub_nonneg.mpr (le_of_lt hx)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hsub_nn (hf.sub hg).integrableOn).mp <|
    le_antisymm (by rw [integral_sub hf.integrableOn hg.integrableOn]; linarith [hle S hSm])
      (integral_nonneg_of_ae hsub_nn)
  have hnull : ∀ᵐ x ∂(μ.restrict S), False := by
    filter_upwards [hae0, ae_restrict_mem hSm] with x hx1 hx2
    simp only [Pi.zero_apply] at hx1; linarith [show g x < f x from hx2]
  rw [Filter.EventuallyLE, ae_iff]
  simpa [S, ae_iff, Measure.restrict_apply_univ] using hnull

private lemma Lp_sum_smul_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → α → ℝ) (hf : ∀ i, MemLp (f i) 1 μ) :
    ((∑ i ∈ s, w i • (hf i).toLp (f i) : Lp ℝ 1 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, w i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx; simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (w a • (hf a).toLp (f a)) (∑ i ∈ s, w i • (hf i).toLp (f i)),
      Lp.coeFn_smul (w a) ((hf a).toLp (f a)), (hf a).coeFn_toLp, ih] with x h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, h3, h4, Finset.sum_insert ha]

private lemma aestronglyMeasurable_finsetSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from funext fun _ ↦ by simp [Finset.sum_apply]]
  exact Finset.aestronglyMeasurable_sum s hf

private lemma dualObj_sum_smul_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ≥0} (hε : 0 < ε) {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure Q]
    (s : Finset ℕ) (w : ℕ → ℝ) (φ : ℕ → X → ℝ) (ψ : ℕ → Y → ℝ) {B c₀ : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hφ : ∀ i ∈ s, Integrable (φ i) P) (hψm : ∀ i ∈ s, AEStronglyMeasurable (ψ i) Q)
    (hψB : ∀ i ∈ s, ∀ y, -(ψ i y) / (ε : ℝ) ≤ B)
    (hobj : ∀ i ∈ s, c₀ ≤ dualObj ε P Q (φ i) (ψ i)) :
    c₀ ≤ dualObj ε P Q (fun x ↦ ∑ i ∈ s, w i * φ i x) (fun y ↦ ∑ i ∈ s, w i * ψ i y) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have hwa_nn := hw a (Finset.mem_insert_self a s)
    have hmem : ∀ {i}, i ∈ s → i ∈ insert a s := Finset.mem_insert_of_mem
    have hws_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (hmem hi)
    have hφs : ∀ i ∈ s, Integrable (φ i) P := fun i hi ↦ hφ i (hmem hi)
    have hψms : ∀ i ∈ s, AEStronglyMeasurable (ψ i) Q := fun i hi ↦ hψm i (hmem hi)
    have hψBs : ∀ i ∈ s, ∀ y, -(ψ i y) / (ε : ℝ) ≤ B := fun i hi ↦ hψB i (hmem hi)
    have hobjs : ∀ i ∈ s, c₀ ≤ dualObj ε P Q (φ i) (ψ i) := fun i hi ↦ hobj i (hmem hi)
    by_cases hwa0 : w a = 0
    · simp only [Finset.sum_insert ha, hwa0, zero_mul, zero_add]
      exact ih w hws_nn (by linarith) hφs hψms hψBs hobjs
    · by_cases hwa1 : w a = 1
      · have hwi0 := (Finset.sum_eq_zero_iff_of_nonneg hws_nn).mp (by linarith)
        have hzero : ∀ f : ℕ → ℝ, ∑ i ∈ insert a s, w i * f i = f a := fun f ↦ by
          rw [Finset.sum_insert ha, hwa1, one_mul,
            Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_mul], add_zero]
        simpa only [hzero] using hobj a (Finset.mem_insert_self a s)
      · have hwa_lt1 : w a < 1 := lt_of_le_of_ne (by linarith [Finset.sum_nonneg hws_nn]) hwa1
        have h1m_pos : 0 < 1 - w a := by linarith
        let w' : ℕ → ℝ := fun i ↦ w i / (1 - w a)
        have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws_nn i hi) h1m_pos.le
        have hw'_sum : ∑ i ∈ s, w' i = 1 := by
          simp only [w', ← Finset.sum_div]
          rw [show ∑ i ∈ s, w i = 1 - w a by linarith, div_self h1m_pos.ne']
        have hih := ih w' hw'_nn hw'_sum hφs hψms hψBs hobjs
        let φs : X → ℝ := fun x ↦ ∑ i ∈ s, w' i * φ i x
        let ψs : Y → ℝ := fun y ↦ ∑ i ∈ s, w' i * ψ i y
        have hψs_exp : Integrable (fun y ↦ Real.exp (-(ψs y) / (ε : ℝ))) Q :=
          integrable_exp_neg_div_of_ae_le
            (aestronglyMeasurable_finsetSum s _ fun i hi ↦ (hψms i hi).const_mul (w' i))
            (B := B) <| Eventually.of_forall fun y ↦ by
              rw [show -(ψs y) / (ε : ℝ) = ∑ i ∈ s, w' i * (-(ψ i y) / (ε : ℝ)) by
                simp only [ψs, ← Finset.sum_neg_distrib, Finset.sum_div]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring]
              calc ∑ i ∈ s, w' i * (-(ψ i y) / (ε : ℝ))
                  ≤ ∑ i ∈ s, w' i * B := Finset.sum_le_sum fun i hi ↦
                    mul_le_mul_of_nonneg_left (hψBs i hi y) (hw'_nn i hi)
                _ = B := by rw [← Finset.sum_mul, hw'_sum, one_mul]
        have hψa_exp := integrable_exp_neg_div_of_ae_le (ε := ε)
          (hψm a (Finset.mem_insert_self a s)) (B := B)
          (Eventually.of_forall fun y ↦ hψB a (Finset.mem_insert_self a s) y)
        have hcomb : ∀ f : ℕ → ℝ,
            ∑ i ∈ insert a s, w i * f i = (1 - w a) * (∑ i ∈ s, w' i * f i) + w a * f a :=
          fun f ↦ by
            rw [Finset.sum_insert ha, add_comm, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by simp only [w']; field_simp [h1m_pos.ne']
        rw [show (fun x ↦ ∑ i ∈ insert a s, w i * φ i x) = (1 - w a) • φs + (w a) • φ a from
            funext fun x ↦ hcomb (fun i ↦ φ i x),
          show (fun y ↦ ∑ i ∈ insert a s, w i * ψ i y) = (1 - w a) • ψs + (w a) • ψ a from
            funext fun y ↦ hcomb (fun i ↦ ψ i y)]
        have hconc := dualObj_concave hε
          (integrable_finsetSum s fun i hi ↦ (hφs i hi).const_mul (w' i))
          (hφ a (Finset.mem_insert_self a s)) hψs_exp hψa_exp hwa_nn hwa_lt1.le
        nlinarith [hobj a (Finset.mem_insert_self a s)]

private lemma truncated_weak_limit_props {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {un : ℕ → α → ℝ}
    (hun_nn : ∀ n x, 0 ≤ un n x) (hun_int : ∀ n, Integrable (un n) μ)
    {K : ℝ} (hK : ∀ n, ∫ x, un n x ∂μ ≤ K) {φ : ℕ → ℕ} {Ulim : ℕ → Lp ℝ 1 μ}
    (huT_mem : ∀ (l n : ℕ), MemLp (fun x ↦ min (un n x) (l : ℝ)) 1 μ)
    (hU_weak : ∀ l : ℕ, Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) ((huT_mem l (φ k)).toLp _)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) (Ulim l)))) :
    let uL : ℕ → α → ℝ := fun l ↦ (Ulim l : α → ℝ)
    (∀ l : ℕ, Measurable (uL l)) ∧ (∀ l : ℕ, Integrable (uL l) μ) ∧
    (∀ l : ℕ, 0 ≤ᵐ[μ] uL l) ∧ (∀ l : ℕ, uL l ≤ᵐ[μ] fun _ ↦ (l : ℝ)) ∧
    (∀ l : ℕ, uL l ≤ᵐ[μ] uL (l + 1)) ∧ (∀ l : ℕ, ∫ x, uL l x ∂μ ≤ K) := by
  intro uL
  have hm : ∀ l, Measurable (uL l) := fun l ↦ (Lp.stronglyMeasurable (Ulim l)).measurable
  have hint : ∀ l, Integrable (uL l) μ := fun l ↦ memLp_one_iff_integrable.mp (Lp.memLp (Ulim l))
  have hsetInt : ∀ (l : ℕ) (S : Set α), MeasurableSet S →
      Tendsto (fun k ↦ ∫ x in S, min (un (φ k) x) (l : ℝ) ∂μ) atTop (𝓝 (∫ x in S, uL l x ∂μ)) :=
    fun l S _ ↦ (Lp.tendsto_setIntegral_of_tendsto_toWeakSpace (hU_weak l) S).congr fun k ↦
      integral_congr_ae (ae_restrict_of_ae (huT_mem l (φ k)).coeFn_toLp)
  refine ⟨hm, hint, fun l ↦ ae_le_of_forall_setIntegral_le (f := fun _ ↦ (0 : ℝ)) measurable_const
      (hm l) (integrable_const 0) (hint l) fun S hSm ↦ by
        rw [integral_zero]; exact ge_of_tendsto (hsetInt l S hSm) (Eventually.of_forall fun k ↦
          integral_nonneg fun x ↦ le_min (hun_nn (φ k) x) (Nat.cast_nonneg l)),
    fun l ↦ ae_le_of_forall_setIntegral_le (hm l) measurable_const (hint l) (integrable_const _)
      fun S hSm ↦ le_of_tendsto (hsetInt l S hSm) (Eventually.of_forall fun k ↦
        integral_mono_ae ((memLp_one_iff_integrable.mp (huT_mem l (φ k))).integrableOn)
          (integrable_const (l : ℝ)).integrableOn (Eventually.of_forall fun _ ↦ min_le_right _ _)),
    fun l ↦ ae_le_of_forall_setIntegral_le (hm l) (hm (l + 1)) (hint l) (hint (l + 1))
      fun S hSm ↦ le_of_tendsto_of_tendsto (hsetInt l S hSm) (hsetInt (l + 1) S hSm)
        (Eventually.of_forall fun k ↦ integral_mono_ae
          ((memLp_one_iff_integrable.mp (huT_mem l (φ k))).integrableOn)
          ((memLp_one_iff_integrable.mp (huT_mem (l + 1) (φ k))).integrableOn)
          (Eventually.of_forall fun _ ↦ min_le_min_left _ (by push_cast; linarith))),
    fun l ↦ le_of_tendsto (by simpa [setIntegral_univ] using hsetInt l univ MeasurableSet.univ)
      (Eventually.of_forall fun k ↦ (integral_mono (memLp_one_iff_integrable.mp (huT_mem l (φ k)))
        (hun_int (φ k)) fun _ ↦ min_le_left _ _).trans (hK (φ k)))⟩

private lemma exists_monotone_ae_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hfm : ∀ l, Measurable (f l)) (hfint : ∀ l, Integrable (f l) μ)
    (hfnn : ∀ l, 0 ≤ᵐ[μ] f l) (hfmono : ∀ l, f l ≤ᵐ[μ] f (l + 1))
    {K : ℝ} (hK : ∀ l, ∫ x, f l x ∂μ ≤ K) :
    ∃ u : α → ℝ, Measurable u ∧ Integrable u μ ∧
      ∀ᵐ x ∂μ, (∀ l, 0 ≤ f l x ∧ f l x ≤ u x) ∧ Tendsto (fun l ↦ f l x) atTop (𝓝 (u x)) := by
  let uE : α → ℝ≥0∞ := fun x ↦ ⨆ l : ℕ, ENNReal.ofReal (f l x)
  have huE_m : Measurable uE :=
    Measurable.iSup fun l ↦ ENNReal.continuous_ofReal.measurable.comp (hfm l)
  have huE_fin : ∫⁻ x, uE x ∂μ < ∞ := by
    rw [show ∫⁻ x, uE x ∂μ = ⨆ l, ∫⁻ x, ENNReal.ofReal (f l x) ∂μ from
      lintegral_iSup_ae (fun l ↦ ENNReal.continuous_ofReal.measurable.comp (hfm l))
        fun l ↦ (hfmono l).mono fun _ h ↦ ENNReal.ofReal_le_ofReal h]
    refine lt_of_le_of_lt (iSup_le fun l ↦ ?_) (ENNReal.ofReal_lt_top (r := K))
    rw [← ofReal_integral_eq_lintegral_ofReal (hfint l) (hfnn l)]
    exact ENNReal.ofReal_le_ofReal (hK l)
  refine ⟨fun x ↦ (uE x).toReal, huE_m.ennreal_toReal,
    integrable_toReal_of_lintegral_ne_top huE_m.aemeasurable huE_fin.ne, ?_⟩
  filter_upwards [ae_lt_top huE_m huE_fin.ne, ae_all_iff.mpr hfnn, ae_all_iff.mpr hfmono]
    with x hlt hnn hmono
  refine ⟨fun l ↦ ⟨hnn l, (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
    (le_iSup (fun j ↦ ENNReal.ofReal (f j x)) l)⟩,
    ((ENNReal.continuousAt_toReal hlt.ne).tendsto.comp (tendsto_atTop_iSup fun _ _ hij ↦
      ENNReal.ofReal_le_ofReal (monotone_nat_of_le_succ hmono hij))).congr
      fun l ↦ ENNReal.toReal_ofReal (hnn l)⟩

private lemma general_mazur_extract {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} {uT : ℕ → X → ℝ} {vT : ℕ → Y → ℝ}
    {φ : ℕ → ℕ} (huT_mem : ∀ n : ℕ, MemLp (uT n) 1 P) (hvT_mem : ∀ n : ℕ, MemLp (vT n) 1 Q)
    {Ulim : Lp ℝ 1 P} {Vlim : Lp ℝ 1 Q}
    (hU_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 P) ((huT_mem (φ k)).toLp _)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 P) Ulim)))
    (hV_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 Q) ((hvT_mem (φ k)).toLp _)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 Q) Vlim))) :
    ∃ (sm : ℕ → Finset ℕ) (wm : ℕ → ℕ → ℝ) (r : ℕ → ℕ),
      (∀ m i, i ∈ sm m → 0 ≤ wm m i) ∧ (∀ m, ∑ i ∈ sm m, wm m i = 1) ∧ StrictMono r ∧
      (∀ᵐ x ∂P, Tendsto (fun k ↦ ∑ i ∈ sm (r k), wm (r k) i * uT (φ (r k + i)) x) atTop
        (𝓝 ((Ulim : X → ℝ) x))) ∧
      (∀ᵐ y ∂Q, Tendsto (fun k ↦ ∑ i ∈ sm (r k), wm (r k) i * vT (φ (r k + i)) y) atTop
        (𝓝 ((Vlim : Y → ℝ) y))) := by
  obtain ⟨sm, wm, hwm_nn, hwm_sum, hU_t, hV_t⟩ := exists_tendsto_sum_smul_prod hU_weak hV_weak
  obtain ⟨r₁, hr₁_m, hr₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU_t).exists_seq_tendsto_ae
  obtain ⟨r₂, hr₂_m, hr₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hV_t.comp hr₁_m.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨sm, wm, r₁ ∘ r₂, hwm_nn, hwm_sum, hr₁_m.comp hr₂_m, ?_, ?_⟩
  · filter_upwards [hr₁_ae, ae_all_iff.mpr fun k ↦
      Lp_sum_smul_ae_eq (sm (r₁ (r₂ k))) (wm (r₁ (r₂ k))) (fun i ↦ uT (φ (r₁ (r₂ k) + i)))
        (fun i ↦ huT_mem (φ (r₁ (r₂ k) + i)))] with x hx heq
    exact (hx.comp hr₂_m.tendsto_atTop).congr fun k ↦ heq k
  · filter_upwards [hr₂_ae, ae_all_iff.mpr fun k ↦
      Lp_sum_smul_ae_eq (sm (r₁ (r₂ k))) (wm (r₁ (r₂ k))) (fun i ↦ vT (φ (r₁ (r₂ k) + i)))
        (fun i ↦ hvT_mem (φ (r₁ (r₂ k) + i)))] with y hy heq
    exact hy.congr fun k ↦ heq k

private lemma general_mazur_dualObj_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ε : ℝ≥0} (hε : 0 < ε) {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y}
    [IsProbabilityMeasure Q] {a : X → ℝ} {b : Y → ℝ} (ha : Integrable a P) (hb : Integrable b Q)
    (hb0 : ∀ y, 0 ≤ b y) {D : ℝ} {un : ℕ → X → ℝ} {vn : ℕ → Y → ℝ}
    (hun_nn : ∀ n x, 0 ≤ un n x) (hun_int : ∀ n, Integrable (un n) P)
    (hvn_exp : ∀ n, Integrable (fun y ↦ Real.exp (-(b y - vn n y) / (ε : ℝ))) Q)
    (hval_uv : ∀ n : ℕ, D - 1 / ((n : ℝ) + 1) ≤
      dualObj ε P Q (fun x ↦ a x - un n x) (fun y ↦ b y - vn n y))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (l : ℕ)
    (huT_mem : ∀ n : ℕ, MemLp (fun x ↦ min (un n x) (l : ℝ)) 1 P)
    (hvT_mem : ∀ n : ℕ, MemLp (fun y ↦ min (vn n y) (l : ℝ)) 1 Q)
    {Ulim : Lp ℝ 1 P} {Vlim : Lp ℝ 1 Q}
    (hvL_le_l : (Vlim : Y → ℝ) ≤ᵐ[Q] fun _ ↦ (l : ℝ))
    {sm : ℕ → Finset ℕ} {wm : ℕ → ℕ → ℝ} {r : ℕ → ℕ}
    (hwm_nn : ∀ m i, i ∈ sm m → 0 ≤ wm m i) (hwm_sum : ∀ m, ∑ i ∈ sm m, wm m i = 1)
    (hr_mono : StrictMono r)
    (hu_ae_tend : ∀ᵐ x ∂P, Tendsto (fun k ↦ ∑ i ∈ sm (r k), wm (r k) i *
      min (un (φ (r k + i)) x) (l : ℝ)) atTop (𝓝 ((Ulim : X → ℝ) x)))
    (hv_ae_tend : ∀ᵐ y ∂Q, Tendsto (fun k ↦ ∑ i ∈ sm (r k), wm (r k) i *
      min (vn (φ (r k + i)) y) (l : ℝ)) atTop (𝓝 ((Vlim : Y → ℝ) y))) :
    D ≤ dualObj ε P Q (fun x ↦ a x - (Ulim : X → ℝ) x) (fun y ↦ b y - (Vlim : Y → ℝ) y) := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  let uT : ℕ → X → ℝ := fun n x ↦ min (un n x) (l : ℝ)
  let vT : ℕ → Y → ℝ := fun n y ↦ min (vn n y) (l : ℝ)
  let ubar : ℕ → X → ℝ := fun m x ↦ ∑ i ∈ sm m, wm m i * uT (φ (m + i)) x
  let vbar : ℕ → Y → ℝ := fun m y ↦ ∑ i ∈ sm m, wm m i * vT (φ (m + i)) y
  have hvT_exp : ∀ n, Integrable (fun y ↦ Real.exp (-(b y - vT n y) / (ε : ℝ))) Q := fun n ↦
    integrable_exp_neg_div_of_ae_le
      (hb.aestronglyMeasurable.sub (memLp_one_iff_integrable.mp (hvT_mem n)).aestronglyMeasurable)
      (B := (l : ℝ) / (ε : ℝ)) (Eventually.of_forall fun y ↦
        div_le_div_of_nonneg_right (by linarith [hb0 y, min_le_right (vn n y) (l : ℝ)]) hεr.le)
  have hcomb_ge : ∀ k, D - 1 / ((φ (r k) : ℝ) + 1) ≤
      dualObj ε P Q (fun x ↦ a x - ubar (r k) x) (fun y ↦ b y - vbar (r k) y) := fun k ↦ by
    have hsub : ∀ (c₀ : ℝ) (g : ℕ → ℝ), c₀ - ∑ i ∈ sm (r k), wm (r k) i * g i =
        ∑ i ∈ sm (r k), wm (r k) i * (c₀ - g i) := fun _ _ ↦ by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwm_sum, one_mul]
    rw [show (fun x ↦ a x - ubar (r k) x) = _ from funext fun x ↦ hsub (a x) _,
      show (fun y ↦ b y - vbar (r k) y) = _ from funext fun y ↦ hsub (b y) _]
    refine dualObj_sum_smul_ge hε (sm (r k)) (wm (r k))
      (fun i x ↦ a x - uT (φ (r k + i)) x) (fun i y ↦ b y - vT (φ (r k + i)) y)
      (B := (l : ℝ) / (ε : ℝ)) (hwm_nn (r k)) (hwm_sum (r k))
      (fun i _ ↦ ha.sub (memLp_one_iff_integrable.mp (huT_mem (φ (r k + i)))))
      (fun i _ ↦ hb.aestronglyMeasurable.sub
        (memLp_one_iff_integrable.mp (hvT_mem (φ (r k + i)))).aestronglyMeasurable)
      (fun i _ y ↦ div_le_div_of_nonneg_right
        (by linarith [hb0 y, min_le_right (vn (φ (r k + i)) y) (l : ℝ)]) hεr.le) fun i _ ↦ ?_
    have hdiv_le : 1 / ((φ (r k + i) : ℝ) + 1) ≤ 1 / ((φ (r k) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ_mono.monotone (Nat.le_add_right _ _)) 1)
    exact (by linarith : D - 1 / ((φ (r k) : ℝ) + 1) ≤ D - 1 / ((φ (r k + i) : ℝ) + 1)).trans <|
      (hval_uv _).trans <| dualObj_mono hε (ha.sub (hun_int _))
        (ha.sub (memLp_one_iff_integrable.mp (huT_mem _))) (hvn_exp _) (hvT_exp _)
        (fun x ↦ by linarith [min_le_left (un (φ (r k + i)) x) (l : ℝ)])
        (fun y ↦ by linarith [min_le_left (vn (φ (r k + i)) y) (l : ℝ)])
  have hubar_asm : ∀ k, AEStronglyMeasurable (ubar (r k)) P := fun k ↦
    aestronglyMeasurable_finsetSum _ _ fun _ _ ↦
      ((memLp_one_iff_integrable.mp (huT_mem _)).aestronglyMeasurable).const_mul _
  have hvbar_asm : ∀ k, AEStronglyMeasurable (vbar (r k)) Q := fun k ↦
    aestronglyMeasurable_finsetSum _ _ fun _ _ ↦
      ((memLp_one_iff_integrable.mp (hvT_mem _)).aestronglyMeasurable).const_mul _
  have hsum_le_l : ∀ (k : ℕ) (g : ℕ → ℝ), (∀ i, g i ≤ (l : ℝ)) →
      ∑ i ∈ sm (r k), wm (r k) i * g i ≤ (l : ℝ) := fun k g hg ↦
    (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hg i) (hwm_nn _ i hi)).trans
      (by rw [← Finset.sum_mul, hwm_sum, one_mul])
  have hubar_b : ∀ k x, ‖ubar (r k) x‖ ≤ (l : ℝ) := fun k x ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hwm_nn (r k) i hi) (le_min (hun_nn _ x) (Nat.cast_nonneg l)))]
    exact hsum_le_l k _ fun _ ↦ min_le_right _ _
  have hint_a_u : Tendsto (fun k ↦ ∫ x, (a x - ubar (r k) x) ∂P) atTop
      (𝓝 (∫ x, (a x - (Ulim : X → ℝ) x) ∂P)) := by
    have hu_t := tendsto_integral_of_dominated_convergence (fun _ ↦ (l : ℝ)) hubar_asm
      (integrable_const _) (fun k ↦ Eventually.of_forall (hubar_b k)) hu_ae_tend
    simp_rw [fun k ↦ integral_sub ha (Integrable.of_bound (hubar_asm k) (l : ℝ)
      (Eventually.of_forall (hubar_b k)))]
    rw [integral_sub ha (memLp_one_iff_integrable.mp (Lp.memLp Ulim))]
    exact tendsto_const_nhds.sub hu_t
  have hint_exp : Tendsto (fun k ↦ ∫ y, Real.exp (-(b y - vbar (r k) y) / (ε : ℝ)) ∂Q) atTop
      (𝓝 (∫ y, Real.exp (-(b y - (Vlim : Y → ℝ) y) / (ε : ℝ)) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp ((l : ℝ) / (ε : ℝ)))
      (fun k ↦ (Real.continuous_exp.measurable.comp_aemeasurable
        ((hb.aestronglyMeasurable.sub (hvbar_asm k)).aemeasurable.neg.div_const (ε : ℝ)))
        |>.aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by linarith [hb0 y, hsum_le_l k (fun i ↦ vT (φ (r k + i)) y) fun _ ↦ min_le_right _ _])
          hεr.le))
      (hv_ae_tend.mono fun _ hy ↦ (Real.continuous_exp.tendsto _).comp
        (((tendsto_const_nhds.sub hy).neg).div_const (ε : ℝ)))
  have hvL_exp : Integrable (fun y ↦ Real.exp (-(b y - (Vlim : Y → ℝ) y) / (ε : ℝ))) Q :=
    integrable_exp_neg_div_of_ae_le
      (hb.aestronglyMeasurable.sub (Lp.stronglyMeasurable Vlim).aestronglyMeasurable)
      (B := (l : ℝ) / (ε : ℝ)) (hvL_le_l.mono fun y hy ↦
        div_le_div_of_nonneg_right (by linarith [hb0 y]) hεr.le)
  exact le_of_tendsto_of_tendsto
    (show Tendsto (fun k : ℕ ↦ D - 1 / ((φ (r k) : ℝ) + 1)) atTop (𝓝 D) by
      simpa using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (hφ_mono.comp hr_mono).tendsto_atTop))
    (show Tendsto (fun k ↦ dualObj ε P Q (fun x ↦ a x - ubar (r k) x)
        (fun y ↦ b y - vbar (r k) y)) atTop
        (𝓝 (dualObj ε P Q (fun x ↦ a x - (Ulim : X → ℝ) x) (fun y ↦ b y - (Vlim : Y → ℝ) y))) by
      simp only [dualObj_def]; exact hint_a_u.sub (tendsto_const_nhds.mul
        ((Real.continuousAt_log (integral_exp_pos' hvL_exp).ne').tendsto.comp hint_exp)))
    (Eventually.of_forall hcomb_ge)

/-- **Theorem 3.3(c) & Theorem C.6 (`thm:duality.optimizers`, `thm:maximizer.generalcase`)**:
On Polish Borel spaces `X, Y`, for a lower semicontinuous cost `c : X × Y → ℝ≥0∞` dominated by
an integrable separable sum `a(x) + b(y)` and `ε > 0`, there exist measurable potentials
`φ* ∈ L¹(P)` and `ψ* ∈ L¹(Q)` with `exp(-ψ* / ε) ∈ L¹(Q)` that are admissible on a full-measure
measurable rectangle `A ×ˢ B` and attain the dual supremum `proxKLDiv c ε P Q`. -/
theorem exists_dual_maximizer_general {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {a : X → ℝ} {b : Y → ℝ} (ha : Integrable a P) (hb : Integrable b Q)
    (hcab : ∀ x y, c (x, y) ≤ ENNReal.ofReal (a x + b y)) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ) (A : Set X) (B : Set Y),
      Measurable φ ∧ Measurable ψ ∧ MeasurableSet A ∧ MeasurableSet B ∧ P Aᶜ = 0 ∧ Q Bᶜ = 0 ∧
      Integrable φ P ∧ Integrable ψ Q ∧ Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q ∧
      (∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) ∧
      dualObj ε P Q φ ψ = (proxKLDiv c ε P Q).toReal ∧
      ENNReal.ofReal (dualObj ε P Q φ ψ) = proxKLDiv c ε P Q := by
  revert ha hb hcab
  suffices ∀ {a : X → ℝ} {b : Y → ℝ}, Integrable a P → Integrable b Q →
      (∀ x, 0 ≤ a x) → (∀ y, 0 ≤ b y) →
      (∀ x y, c (x, y) ≤ ENNReal.ofReal (a x + b y)) →
      ∃ (φ : X → ℝ) (ψ : Y → ℝ) (A : Set X) (B : Set Y),
        Measurable φ ∧ Measurable ψ ∧ MeasurableSet A ∧ MeasurableSet B ∧ P Aᶜ = 0 ∧ Q Bᶜ = 0 ∧
        Integrable φ P ∧ Integrable ψ Q ∧ Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q ∧
        (∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal (φ x + ψ y) ≤ c (x, y)) ∧
        dualObj ε P Q φ ψ = (proxKLDiv c ε P Q).toReal ∧
        ENNReal.ofReal (dualObj ε P Q φ ψ) = proxKLDiv c ε P Q by
    intro ha hb hcab
    exact this ha.abs hb.abs (fun x ↦ abs_nonneg _) (fun y ↦ abs_nonneg _) fun x y ↦
      (hcab x y).trans (ENNReal.ofReal_le_ofReal (add_le_add (le_abs_self _) (le_abs_self _)))
  intro a b ha hb ha0 hb0 hcab
  have : Nonempty X := nonempty_of_prob P; have : Nonempty Y := nonempty_of_prob Q
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨hfin, hdual⟩ := proxKLDiv_eq_dualSupBounded_of_le_add hc hcab hε P Q ha hb
  set D : ℝ := (proxKLDiv c ε P Q).toReal
  obtain ⟨φn, ψn, hadmn, hvaln⟩ := exists_maximizing_seq_bcf hfin hdual
  have hbdd_s : ∀ n, BddBelow (Set.range fun x ↦ a x - φn n x) := fun n ↦
    ⟨-‖φn n‖, by
      rintro _ ⟨x, rfl⟩
      linarith [ha0 x, (le_abs_self (φn n x)).trans
        (by simpa [Real.norm_eq_abs] using (φn n).norm_coe_le_norm x)]⟩
  let s : ℕ → ℝ := fun n ↦ ⨅ x, (a x - φn n x)
  let un : ℕ → X → ℝ := fun n x ↦ a x - (φn n x + s n)
  let vn : ℕ → Y → ℝ := fun n y ↦ b y - (ψn n y - s n)
  have hun_nn : ∀ n x, 0 ≤ un n x := fun n x ↦ by dsimp only [un]; linarith [ciInf_le (hbdd_s n) x]
  have hc_ne_top : ∀ x y, c (x, y) ≠ ∞ := fun x y ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcab x y)
  have hsum_ge : ∀ n x y, a x + b y - (c (x, y)).toReal ≤ un n x + vn n y := fun n x y ↦ by
    have h1 := (dualAdmissible_iff _ _ _).mp (hadmn n) x y
    rw [← EReal.coe_ennreal_toReal (hc_ne_top x y), EReal.coe_le_coe_iff] at h1
    dsimp only [un, vn]; linarith
  have hvn_nn : ∀ n y, 0 ≤ vn n y := fun n y ↦ by
    have hle : s n - vn n y ≤ s n := le_ciInf fun x ↦ by
      have h1 := hsum_ge n x y
      have h2 := ENNReal.toReal_le_of_le_ofReal (add_nonneg (ha0 x) (hb0 y)) (hcab x y)
      dsimp only [un] at h1; linarith
    linarith
  have hun_int : ∀ n, Integrable (un n) P := fun n ↦
    ha.sub (((φn n).integrable P).add (integrable_const (s n)))
  have hvn_int : ∀ n, Integrable (vn n) Q := fun n ↦
    hb.sub (((ψn n).integrable Q).sub (integrable_const (s n)))
  have hψn_exp : ∀ n, Integrable (fun y ↦ Real.exp (-(ψn n y) / (ε : ℝ))) Q := fun n ↦
    integrable_exp_neg_div_of_ae_le (ψn n).continuous.aestronglyMeasurable (B := ‖ψn n‖ / (ε : ℝ))
      (Eventually.of_forall fun y ↦ div_le_div_of_nonneg_right ((neg_le_abs _).trans
        (by simpa [Real.norm_eq_abs] using (ψn n).norm_coe_le_norm y)) hεr.le)
  have hvn_exp : ∀ n, Integrable (fun y ↦ Real.exp (-(b y - vn n y) / (ε : ℝ))) Q := fun n ↦
    (show (fun y ↦ Real.exp (-(b y - vn n y) / (ε : ℝ))) =
      fun y ↦ Real.exp (s n / (ε : ℝ)) * Real.exp (-(ψn n y) / (ε : ℝ)) from
        funext fun y ↦ by rw [← Real.exp_add]; congr 1; simp only [vn]; ring) ▸
      (hψn_exp n).const_mul _
  have hshift_eq : ∀ n, dualObj ε P Q (fun x ↦ a x - un n x) (fun y ↦ b y - vn n y) =
      dualObj ε P Q (φn n) (ψn n) := fun n ↦ by
    rw [show (fun x ↦ a x - un n x) = fun x ↦ φn n x + s n from funext fun _ ↦ by simp [un],
      show (fun y ↦ b y - vn n y) = fun y ↦ ψn n y - s n from funext fun _ ↦ by simp [vn]]
    exact dualObj_add_const_sub_const hε ((φn n).integrable P) (hψn_exp n) (s n)
  set K : ℝ := (∫ x, a x ∂P) + (∫ y, b y ∂Q) - (D - 1)
  have hK_bound : ∀ n, (∫ x, un n x ∂P) ≤ K ∧ (∫ y, vn n y ∂Q) ≤ K := fun n ↦ by
    have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) ((hb.sub (hvn_int n)).neg.div_const (ε : ℝ))
      (hvn_exp n)
    have hlog_le : ∫ y, -(b y - vn n y) / (ε : ℝ) ∂Q ≤
        Real.log (∫ y, Real.exp (-(b y - vn n y) / (ε : ℝ)) ∂Q) := by
      have h := Real.log_le_log (Real.exp_pos _) hjensen; rwa [Real.log_exp] at h
    have hmul : (ε : ℝ) * (∫ y, -(b y - vn n y) / (ε : ℝ) ∂Q) =
        -((∫ y, b y ∂Q) - ∫ y, vn n y ∂Q) := by
      rw [integral_div, integral_neg, integral_sub hb (hvn_int n)]; field_simp [hεr.ne']
    have hval1 : D - 1 ≤ dualObj ε P Q (fun x ↦ a x - un n x) (fun y ↦ b y - vn n y) := by
      rw [hshift_eq n]
      linarith [hvaln n, div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by positivity)]
    rw [dualObj_def, integral_sub ha (hun_int n)] at hval1
    exact ⟨by nlinarith [integral_nonneg (μ := Q) (f := vn n) (hvn_nn n)],
      by nlinarith [integral_nonneg (μ := P) (f := un n) (hun_nn n)]⟩
  have huT_mem : ∀ (l n : ℕ), MemLp (fun x ↦ min (un n x) (l : ℝ)) 1 P :=
    fun l n ↦ memLp_min_nat (hun_int n) (hun_nn n) l
  have hvT_mem : ∀ (l n : ℕ), MemLp (fun y ↦ min (vn n y) (l : ℝ)) 1 Q :=
    fun l n ↦ memLp_min_nat (hvn_int n) (hvn_nn n) l
  let UL : ℕ → ℕ → Lp ℝ 1 P := fun l n ↦ (huT_mem l n).toLp _
  let VL : ℕ → ℕ → Lp ℝ 1 Q := fun l n ↦ (hvT_mem l n).toLp _
  obtain ⟨φ, limPair, hφ_mono, hlimPair⟩ :=
    exists_diagonal_subseq (α := fun _ ↦ WeakSpace ℝ (Lp ℝ 1 P) × WeakSpace ℝ (Lp ℝ 1 Q))
      (fun l n ↦ (toWeakSpace ℝ (Lp ℝ 1 P) (UL l n), toWeakSpace ℝ (Lp ℝ 1 Q) (VL l n)))
      fun l σ _ ↦ by
        obtain ⟨U, τ₁, hτ₁, hU⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
          (isCompact_closure_truncated_Lp hun_nn l (huT_mem l))
          (u := fun k ↦ UL l (σ k)) (fun k ↦ ⟨σ k, rfl⟩)
        obtain ⟨V, τ₂, hτ₂, hV⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
          (isCompact_closure_truncated_Lp hvn_nn l (hvT_mem l))
          (u := fun k ↦ VL l (σ (τ₁ k))) (fun k ↦ ⟨σ (τ₁ k), rfl⟩)
        exact ⟨τ₁ ∘ τ₂, (toWeakSpace ℝ (Lp ℝ 1 P) U, toWeakSpace ℝ (Lp ℝ 1 Q) V), hτ₁.comp hτ₂,
          (hU.comp hτ₂.tendsto_atTop).prodMk_nhds hV⟩
  let Ulim : ℕ → Lp ℝ 1 P := fun l ↦ (toWeakSpace ℝ (Lp ℝ 1 P)).symm (limPair l).1
  let Vlim : ℕ → Lp ℝ 1 Q := fun l ↦ (toWeakSpace ℝ (Lp ℝ 1 Q)).symm (limPair l).2
  have hU_weak : ∀ l : ℕ, Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 P) (UL l (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 P) (Ulim l))) := fun l ↦
    (show (limPair l).1 = toWeakSpace ℝ (Lp ℝ 1 P) (Ulim l) by simp [Ulim]) ▸
      (continuous_fst.tendsto _).comp (hlimPair l)
  have hV_weak : ∀ l : ℕ, Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 Q) (VL l (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 Q) (Vlim l))) := fun l ↦
    (show (limPair l).2 = toWeakSpace ℝ (Lp ℝ 1 Q) (Vlim l) by simp [Vlim]) ▸
      (continuous_snd.tendsto _).comp (hlimPair l)
  obtain ⟨huL_m, huL_int, huL_nn, _, huL_mono, huL_K⟩ :=
    truncated_weak_limit_props hun_nn hun_int (fun n ↦ (hK_bound n).1) huT_mem hU_weak
  obtain ⟨hvL_m, hvL_int, hvL_nn, hvL_le_l, hvL_mono, hvL_K⟩ :=
    truncated_weak_limit_props hvn_nn hvn_int (fun n ↦ (hK_bound n).2) hvT_mem hV_weak
  let uL : ℕ → X → ℝ := fun l ↦ (Ulim l : X → ℝ)
  let vL : ℕ → Y → ℝ := fun l ↦ (Vlim l : Y → ℝ)
  choose sm wm r hwm_nn hwm_sum hr_mono hu_ae hv_ae using fun l ↦
    general_mazur_extract (huT_mem l) (hvT_mem l) (hU_weak l) (hV_weak l)
  have hD_level : ∀ l, D ≤ dualObj ε P Q (fun x ↦ a x - uL l x) (fun y ↦ b y - vL l y) := fun l ↦
    general_mazur_dualObj_ge hε ha hb hb0 hun_nn hun_int hvn_exp
      (fun n : ℕ ↦ hshift_eq n ▸ hvaln n) hφ_mono l (huT_mem l) (hvT_mem l) (hvL_le_l l)
      (hwm_nn l) (hwm_sum l) (hr_mono l) (hu_ae l) (hv_ae l)
  obtain ⟨u, hu_m, hu_int, hu_ae_conv⟩ :=
    exists_monotone_ae_limit huL_m huL_int huL_nn huL_mono huL_K
  obtain ⟨v, hv_m, hv_int, hv_ae_conv⟩ :=
    exists_monotone_ae_limit hvL_m hvL_int hvL_nn hvL_mono hvL_K
  let a' : X → ℝ := fun x ↦ max (ha.aestronglyMeasurable.mk a x) 0
  let b' : Y → ℝ := fun y ↦ max (hb.aestronglyMeasurable.mk b y) 0
  have ha'_ae : a =ᵐ[P] a' := ha.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    simp only [a', ← hx, max_eq_left (ha0 x)]
  have hb'_ae : b =ᵐ[Q] b' := hb.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by
    simp only [b', ← hy, max_eq_left (hb0 y)]
  let φstar : X → ℝ := fun x ↦ a' x - u x; let ψstar : Y → ℝ := fun y ↦ b' y - v y
  have hφstar_m : Measurable φstar :=
    (ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const).sub hu_m
  have hψstar_m : Measurable ψstar :=
    (hb.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const).sub hv_m
  have hφstar_int : Integrable φstar P := (ha.congr ha'_ae).sub hu_int
  have hψstar_int : Integrable ψstar Q := (hb.congr hb'_ae).sub hv_int
  have hvL_exp_int : ∀ l, Integrable (fun y ↦ Real.exp (-(b y - vL l y) / (ε : ℝ))) Q := fun l ↦
    integrable_exp_neg_div_of_ae_le (hb.aestronglyMeasurable.sub (hvL_int l).aestronglyMeasurable)
      (B := (l : ℝ) / (ε : ℝ))
      ((hvL_le_l l).mono fun y hy ↦ div_le_div_of_nonneg_right (by linarith [hb0 y]) hεr.le)
  have hψstar_exp : Integrable (fun y ↦ Real.exp (-(ψstar y) / (ε : ℝ))) Q := by
    refine ⟨(Real.continuous_exp.measurable.comp (hψstar_m.neg.div_const (ε : ℝ)))
      |>.aestronglyMeasurable, ?_⟩
    have hmono_ae : ∀ᵐ y ∂Q,
        Monotone fun l ↦ ENNReal.ofReal (Real.exp (-(b y - vL l y) / (ε : ℝ))) :=
      (ae_all_iff.mpr hvL_mono).mono fun _ hmono ↦ monotone_nat_of_le_succ fun l ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by linarith [hmono l]) hεr.le))
    have hsup_ae : (fun y ↦ ‖Real.exp (-(ψstar y) / (ε : ℝ))‖ₑ) =ᵐ[Q]
        fun y ↦ ⨆ l : ℕ, ENNReal.ofReal (Real.exp (-(b y - vL l y) / (ε : ℝ))) := by
      filter_upwards [hv_ae_conv, hb'_ae, hmono_ae] with y ⟨_, ht⟩ hb' hmon_e
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      exact tendsto_nhds_unique (by
        simp only [ψstar, ← hb']
        exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
          (((tendsto_const_nhds.sub ht).neg).div_const (ε : ℝ)))) (tendsto_atTop_iSup hmon_e)
    change ∫⁻ y, ‖Real.exp (-(ψstar y) / (ε : ℝ))‖ₑ ∂Q < ∞
    rw [lintegral_congr_ae hsup_ae,
      lintegral_iSup' (f := fun l y ↦ ENNReal.ofReal (Real.exp (-(b y - vL l y) / (ε : ℝ))))
        (fun l ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (hvL_exp_int l).aestronglyMeasurable.aemeasurable) hmono_ae]
    refine lt_of_le_of_lt (iSup_le fun l ↦ ?_)
      (ENNReal.ofReal_lt_top (r := Real.exp (((∫ x, a x ∂P) - D) / (ε : ℝ))))
    rw [← ofReal_integral_eq_lintegral_ofReal (hvL_exp_int l)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD_l := hD_level l; rw [dualObj_def, integral_sub ha (huL_int l)] at hD_l
    rw [← Real.exp_log (integral_exp_pos' (hvL_exp_int l))]
    exact Real.exp_le_exp.mpr
      ((le_div_iff₀ hεr).mpr (by nlinarith [integral_nonneg_of_ae (huL_nn l)]))
  have hD_le_star : D ≤ dualObj ε P Q φstar ψstar := by
    have hφ_lim : Tendsto (fun l ↦ ∫ x, (a x - uL l x) ∂P) atTop (𝓝 (∫ x, φstar x ∂P)) := by
      have hu_t := tendsto_integral_of_dominated_convergence u
        (fun l ↦ (huL_m l).aestronglyMeasurable) hu_int
        (fun l ↦ hu_ae_conv.mono fun _ hx ↦ by
          rw [Real.norm_of_nonneg (hx.1 l).1]; exact (hx.1 l).2)
        (hu_ae_conv.mono fun _ hx ↦ hx.2)
      simp_rw [show ∀ l, ∫ x, (a x - uL l x) ∂P = (∫ x, a x ∂P) - ∫ x, uL l x ∂P from
        fun l ↦ integral_sub ha (huL_int l)]
      rw [show ∫ x, φstar x ∂P = (∫ x, a x ∂P) - ∫ x, u x ∂P by
        rw [integral_sub (ha.congr ha'_ae) hu_int, integral_congr_ae ha'_ae.symm]]
      exact tendsto_const_nhds.sub hu_t
    have hψ_exp_lim : Tendsto (fun l ↦ ∫ y, Real.exp (-(b y - vL l y) / (ε : ℝ)) ∂Q) atTop
        (𝓝 (∫ y, Real.exp (-(ψstar y) / (ε : ℝ)) ∂Q)) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ Real.exp (-(ψstar y) / (ε : ℝ)))
        (fun l ↦ (hvL_exp_int l).aestronglyMeasurable) hψstar_exp
        (fun l ↦ by
          filter_upwards [hv_ae_conv, hb'_ae] with y ⟨hle, _⟩ hb'
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hεr.le)
          simp only [ψstar, ← hb']; linarith [(hle l).2])
        (by
          filter_upwards [hv_ae_conv, hb'_ae] with y ⟨_, ht⟩ hb'
          simp only [ψstar, ← hb']
          exact (Real.continuous_exp.tendsto _).comp
            (((tendsto_const_nhds.sub ht).neg).div_const (ε : ℝ)))
    exact ge_of_tendsto (by
      simp only [dualObj_def]
      exact hφ_lim.sub (tendsto_const_nhds.mul
        ((Real.continuousAt_log (integral_exp_pos' hψstar_exp).ne').tendsto.comp hψ_exp_lim)))
      (Eventually.of_forall hD_level)
  obtain ⟨Na, hNa_sub, hNa_m, hNa0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((ae_all_iff.mpr hu_ae).and (ha'_ae.and hu_ae_conv)))
  obtain ⟨Nb, hNb_sub, hNb_m, hNb0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((ae_all_iff.mpr hv_ae).and (hb'_ae.and hv_ae_conv)))
  have hadm_star : ∀ x ∈ Naᶜ, ∀ y ∈ Nbᶜ, ENNReal.ofReal (φstar x + ψstar y) ≤ c (x, y) := by
    intro x hx y hy
    have hx_g := by_contra fun h ↦ hx (hNa_sub h); have hy_g := by_contra fun h ↦ hy (hNb_sub h)
    obtain ⟨l, hl⟩ := exists_nat_ge (a x + b y - (c (x, y)).toReal)
    have hAB : a x + b y - (c (x, y)).toReal ≤ uL l x + vL l y := by
      rw [← min_eq_left hl]
      refine ge_of_tendsto ((hx_g.1 l).add (hy_g.1 l)) (Eventually.of_forall fun k ↦ ?_)
      rw [← Finset.sum_add_distrib, ← one_mul (min _ _), ← hwm_sum l (r l k), Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((min_le_min_right _ (hsum_ge _ x y)).trans
        (min_add_le_add_min (hun_nn _ x) (hvn_nn _ y) (Nat.cast_nonneg l))) (hwm_nn l (r l k) i hi)
    have hreal : φstar x + ψstar y ≤ (c (x, y)).toReal := by
      simp only [φstar, ψstar, ← hx_g.2.1, ← hy_g.2.1]
      linarith [(hx_g.2.2.1 l).2, (hy_g.2.2.1 l).2]
    exact (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_toReal (hc_ne_top x y)).le
  have hstar_eq : dualObj ε P Q φstar ψstar = D := le_antisymm
    ((ENNReal.ofReal_le_iff_le_toReal hfin).mp (dualObj_le_proxKLDiv_of_ae_admissible hε
      hNa_m.compl hNb_m.compl (by simpa using hNa0) (by simpa using hNb0)
      hφstar_int hψstar_exp hadm_star)) hD_le_star
  exact ⟨φstar, ψstar, Naᶜ, Nbᶜ, hφstar_m, hψstar_m, hNa_m.compl, hNb_m.compl,
    by simpa using hNa0, by simpa using hNb0, hφstar_int, hψstar_int,
    hψstar_exp, hadm_star, hstar_eq, by rw [hstar_eq, ENNReal.ofReal_toReal hfin]⟩

end GeneralMaximizer

end Papers.arxiv_2505_12097
