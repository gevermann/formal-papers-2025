module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.Portmanteau

import PaperLib.MeasureTheory.Measure.Atomless
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compactified Half-Line $\mathbb{R}_+$, Vague Convergence, and $\mathbf{H_1}$–$\mathbf{H_2}$

This module sets up the state spaces, vague convergence characterization, triangular-array
hypotheses $\mathbf{H_1}$ and $\mathbf{H_2}$, empirical point processes, and Remark 1 from
Section 2 of Davydov–Rotar (`arXiv:2503.02473`).

## Main declarations

- `Papers.«arxiv-2503.02473».RPlus`: the extended half-line $(0, \infty]$ equipped with the metric
  $\rho(x, y) = |x^{-1} - y^{-1}|$ via `RPlus.invToRealEquiv : RPlus ≃ᵢ Set.Ici (0 : ℝ)`,
  together with `RPlus.top`, `RPlus.ofReal`, `RPlus.tailSet`, compactness, and compact-support
  containment.
- `Papers.«arxiv-2503.02473».tendsto_measure_tailSet_of_vague_tendsto`: direct implication of
  vague convergence on $\mathbb{R}_+$ to tail convergence on $[t, \infty]$ ($t > 0$) for
  non-atomic limit measures.
- `Papers.«arxiv-2503.02473».ConditionH1`, `Papers.«arxiv-2503.02473».ConditionH2`,
  `Papers.«arxiv-2503.02473».empiricalPointProcess`: triangular-array weight and regular-variation
  hypotheses and the empirical point process $\zeta_n = \sum_{j=1}^n \delta_{(j/n, X_{n,j})}$.
- `Papers.«arxiv-2503.02473».tendsto_sum_le_iff_of_nullSingleton`,
  `Papers.«arxiv-2503.02473».exists_conditionH1_atomic`: repaired cumulative-distribution
  equivalence in Remark 1 under `NullSingletonClass` and explicit counterexample showing
  $\mathbf{H_1}$ alone does not force $\mu$ to be atomless.

## Source correspondence

- `main.tex` (`\label{secpointprocesses}`):
  - Equations `\eqref{c}`, `\eqref{h1}`: `ConditionH1`, `rowSum`, `rowMax`,
    `empiricalWeightMeasure`.
  - Remark 1 (lines 211–217): `tendsto_sum_le_iff_of_nullSingleton`, `exists_conditionH1_atomic`.
  - Equations `\eqref{vague1}`, `\eqref{vague2}` (lines 222–239): `RPlus`,
    `tendsto_measure_tailSet_of_vague_tendsto`.
  - Equations `\eqref{h2.1}`, `\eqref{h2.2}`: `ConditionH2`, `uniformVagueError`.
  - Empirical point process (line 256): `empiricalPointProcess`.

## Formalization notes

- Remark 1 (`main.tex:211-217`): the text claims that
  $d_n \to \infty$ and $\max_{j \le n} c_{n,j} / d_n \to 0$ imply $\mu$ is non-atomic.
  `exists_conditionH1_atomic` constructs weights $c_{n,j}$ concentrating on
  $1 \le j \le \lfloor\sqrt{n}\rfloor + 1$ for which $\mathbf{H_1}$ holds with
  $\mu = \delta_{\{0\}}$. Under `NullSingletonClass (μ : Measure I)`,
  `tendsto_sum_le_iff_of_nullSingleton` proves the stated cumulative equivalence.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. The compactified positive half-line $\mathbb{R}_+ = (0, \infty]$ -/

section RPlusSpace

/-- The extended positive half-line $\mathbb{R}_+ = (0, \infty]$, represented as strictly positive
elements of `ℝ≥0∞` (including `⊤ = +∞`). -/
@[ext]
structure RPlus where
  /-- Underlying positive extended nonnegative real value. -/
  val : ℝ≥0∞
  /-- Strict positivity witness (`0 < val`). -/
  pos : 0 < val

namespace RPlus

/-- The point at infinity $+\infty \in \mathbb{R}_+$. -/
def top : RPlus := ⟨⊤, ENNReal.zero_lt_top⟩

@[simp, grind =]
theorem val_top : top.val = ⊤ := rfl

/-- Embed a strictly positive real number `r > 0` into `RPlus`. -/
def ofReal {r : ℝ} (hr : 0 < r) : RPlus :=
  ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr⟩

@[simp, grind =]
theorem val_ofReal {r : ℝ} (hr : 0 < r) : (ofReal hr).val = ENNReal.ofReal r := rfl

/-- Embed a strictly positive `ℝ≥0` into `RPlus`. -/
def ofNNReal {r : ℝ≥0} (hr : 0 < r) : RPlus :=
  ⟨(r : ℝ≥0∞), ENNReal.coe_pos.mpr hr⟩

@[simp, grind =]
theorem val_ofNNReal {r : ℝ≥0} (hr : 0 < r) : (ofNNReal hr).val = (r : ℝ≥0∞) := rfl

instance instInhabited : Inhabited RPlus := ⟨top⟩

/-- Reciprocal coordinate $x \mapsto x^{-1} \in [0, \infty)$ mapping $+\infty$ to $0$. -/
def invToReal (x : RPlus) : Set.Ici (0 : ℝ) :=
  ⟨x.val⁻¹.toReal, ENNReal.toReal_nonneg⟩

theorem invToReal_val (x : RPlus) : (invToReal x : ℝ) = x.val⁻¹.toReal := rfl

@[simp, grind =]
theorem invToReal_top : invToReal top = ⟨0, le_rfl⟩ := by
  ext; simp [invToReal]

@[simp, grind =]
theorem invToReal_ofReal {r : ℝ} (hr : 0 < r) :
    invToReal (ofReal hr) = ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ := by
  ext
  change (ENNReal.ofReal r)⁻¹.toReal = r⁻¹
  rw [← ENNReal.ofReal_inv_of_pos hr, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)]

theorem invToReal_injective : Injective invToReal := by
  intro x y hxy
  have hval : x.val⁻¹.toReal = y.val⁻¹.toReal := congrArg Subtype.val hxy
  have hx_ne : x.val⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr x.pos).ne
  have hy_ne : y.val⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr y.pos).ne
  have hinv : x.val⁻¹ = y.val⁻¹ := (ENNReal.toReal_eq_toReal_iff' hx_ne hy_ne).mp hval
  ext
  simpa using congrArg Inv.inv hinv

theorem invToReal_surjective : Surjective invToReal := by
  intro u
  have hpos : 0 < (ENNReal.ofReal u.1)⁻¹ :=
    ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  refine ⟨⟨(ENNReal.ofReal u.1)⁻¹, hpos⟩, ?_⟩
  ext
  simp [invToReal, ENNReal.toReal_ofReal u.2]

/-- Metric structure on `RPlus` given by $\rho(x, y) = |x^{-1} - y^{-1}|$. -/
instance instMetricSpace : MetricSpace RPlus :=
  MetricSpace.induced invToReal invToReal_injective inferInstance

theorem dist_eq (x y : RPlus) : dist x y = |x.val⁻¹.toReal - y.val⁻¹.toReal| := rfl

theorem dist_ofReal {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    dist (ofReal hr) (ofReal hs) = |r⁻¹ - s⁻¹| := by
  rw [dist_eq, val_ofReal, val_ofReal, ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_inv_of_pos hs, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]

/-- Canonical surjective isometry `RPlus ≃ᵢ Set.Ici (0 : ℝ)` via $x \mapsto x^{-1}$. -/
def invToRealEquiv : RPlus ≃ᵢ Set.Ici (0 : ℝ) where
  toEquiv := Equiv.ofBijective invToReal ⟨invToReal_injective, invToReal_surjective⟩
  isometry_toFun := by
    intro x y
    change edist (invToReal x) (invToReal y) = edist x y
    rw [edist_dist, edist_dist]
    rfl

instance instCompleteSpace : CompleteSpace RPlus := by
  have hcs : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  exact (invToRealEquiv.completeSpace_iff).mpr hcs

instance instSecondCountableTopology : SecondCountableTopology RPlus :=
  invToRealEquiv.toHomeomorph.secondCountableTopology

instance instProperSpace : ProperSpace RPlus where
  isCompact_closedBall x r := by
    have hcb : IsCompact { u : Set.Ici (0 : ℝ) | dist u (invToRealEquiv x) ≤ r } := by
      have heq : { u : Set.Ici (0 : ℝ) | dist u (invToRealEquiv x) ≤ r } =
          (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Metric.closedBall (invToRealEquiv x).1 r := by
        ext u; rfl
      rw [heq]
      exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
    have hcomp :
        IsCompact (invToRealEquiv ⁻¹' { u : Set.Ici (0 : ℝ) | dist u (invToRealEquiv x) ≤ r }) :=
      invToRealEquiv.toHomeomorph.isCompact_preimage.mpr hcb
    convert hcomp using 1
    ext y
    simp [Metric.mem_closedBall, invToRealEquiv.dist_eq]

instance instLocallyCompactSpace : LocallyCompactSpace RPlus :=
  inferInstance

instance instMeasurableSpace : MeasurableSpace RPlus := borel RPlus

instance instBorelSpace : BorelSpace RPlus := ⟨rfl⟩

/-- Upper tail interval $[t, \infty] \subseteq \mathbb{R}_+$ for $t > 0$. -/
def tailSet (t : ℝ) (ht : 0 < t) : Set RPlus :=
  { x : RPlus | (ofReal ht).val ≤ x.val }

@[simp, grind =]
theorem mem_tailSet {t : ℝ} (ht : 0 < t) {x : RPlus} :
    x ∈ tailSet t ht ↔ ENNReal.ofReal t ≤ x.val := Iff.rfl

theorem top_mem_tailSet {t : ℝ} (ht : 0 < t) : top ∈ tailSet t ht := by
  simp [tailSet]

theorem ofReal_mem_tailSet_iff {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ofReal hs ∈ tailSet t ht ↔ t ≤ s := by
  simp [tailSet, ENNReal.ofReal_le_ofReal_iff hs.le]

theorem image_invToReal_tailSet {t : ℝ} (ht : 0 < t) :
    invToReal '' tailSet t ht = { u : Set.Ici (0 : ℝ) | u.1 ≤ t⁻¹ } := by
  ext u
  simp only [mem_image, mem_tailSet, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x.val⁻¹.toReal ≤ t⁻¹
    have hle : x.val⁻¹ ≤ (ENNReal.ofReal t)⁻¹ := ENNReal.inv_le_inv.mpr hx
    have hle' : x.val⁻¹.toReal ≤ (ENNReal.ofReal t)⁻¹.toReal :=
      (ENNReal.toReal_le_toReal (ENNReal.inv_lt_top.mpr x.pos).ne
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr ht)).ne).mpr hle
    have heq : (ENNReal.ofReal t)⁻¹.toReal = t⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos ht, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
    linarith
  · intro hu
    obtain ⟨x, rfl⟩ := invToReal_surjective u
    refine ⟨x, ?_, rfl⟩
    have hle : x.val⁻¹ ≤ (ENNReal.ofReal t)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos ht]
      have h1 : ENNReal.ofReal (invToReal x).1 ≤ ENNReal.ofReal t⁻¹ := ENNReal.ofReal_le_ofReal hu
      rwa [invToReal_val, ENNReal.ofReal_toReal (ENNReal.inv_lt_top.mpr x.pos).ne] at h1
    exact ENNReal.inv_le_inv.mp hle

theorem isCompact_tailSet {t : ℝ} (ht : 0 < t) : IsCompact (tailSet t ht) := by
  have hsub : IsCompact { u : Set.Ici (0 : ℝ) | u.1 ≤ t⁻¹ } := by
    have heq : { u : Set.Ici (0 : ℝ) | u.1 ≤ t⁻¹ } =
        (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc 0 t⁻¹ := by
      ext u
      exact ⟨fun hu ↦ ⟨u.2, hu⟩, fun hu ↦ hu.2⟩
    rw [heq]
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  rw [← invToRealEquiv.toHomeomorph.isCompact_image]
  have himg : (invToRealEquiv.toHomeomorph : RPlus → Set.Ici (0 : ℝ)) '' tailSet t ht =
      invToReal '' tailSet t ht := rfl
  rw [himg, image_invToReal_tailSet]
  exact hsub

theorem isClosed_tailSet {t : ℝ} (ht : 0 < t) : IsClosed (tailSet t ht) :=
  (isCompact_tailSet ht).isClosed

theorem measurableSet_tailSet {t : ℝ} (ht : 0 < t) : MeasurableSet (tailSet t ht) :=
  (isClosed_tailSet ht).measurableSet

theorem frontier_tailSet_subset {t : ℝ} (ht : 0 < t) :
    frontier (tailSet t ht) ⊆ {ofReal ht} := by
  intro x hx
  have hfr : invToReal '' frontier (tailSet t ht) = frontier (invToReal '' tailSet t ht) :=
    invToRealEquiv.toHomeomorph.image_frontier (s := tailSet t ht)
  have h1 : invToReal x ∈ frontier (invToReal '' tailSet t ht) :=
    hfr ▸ mem_image_of_mem invToReal hx
  rw [image_invToReal_tailSet] at h1
  have hsub :
      frontier { u : Set.Ici (0 : ℝ) | u.1 ≤ t⁻¹ } ⊆ {⟨t⁻¹, inv_nonneg.mpr ht.le⟩} := by
    intro u hu
    rw [frontier_eq_closure_inter_closure] at hu
    have hu_le : u.1 ≤ t⁻¹ :=
      (isClosed_le continuous_subtype_val continuous_const).closure_subset hu.1
    have hu_ge : t⁻¹ ≤ u.1 := by
      have hcompl : { u : Set.Ici (0 : ℝ) | u.1 ≤ t⁻¹ }ᶜ = { u : Set.Ici (0 : ℝ) | t⁻¹ < u.1 } := by
        ext v; simp
      rw [hcompl] at hu
      exact (isClosed_le continuous_const continuous_subtype_val).closure_subset
        (closure_mono (fun _ hv ↦ le_of_lt hv) hu.2)
    ext
    exact le_antisymm hu_le hu_ge
  have heq : invToReal x = invToReal (ofReal ht) := by
    rw [invToReal_ofReal]
    exact hsub h1
  exact invToReal_injective heq

/-- Every compact subset of `RPlus` lies inside `[t, ∞]` for some `t > 0`. -/
theorem exists_pos_subset_tailSet_of_isCompact {K : Set RPlus} (hK : IsCompact K) :
    ∃ (t : ℝ) (ht : 0 < t), K ⊆ tailSet t ht := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, zero_lt_one, empty_subset _⟩
  · have hKc : IsCompact ((fun x : RPlus ↦ (invToReal x : ℝ)) '' K) :=
      hK.image (continuous_subtype_val.comp invToRealEquiv.continuous)
    obtain ⟨M, hM⟩ := hKc.bddAbove
    have hM_nonneg : 0 ≤ M := (invToReal x₀).2.trans (hM ⟨x₀, hx₀, rfl⟩)
    let t : ℝ := (M + 1)⁻¹
    have ht : 0 < t := inv_pos.mpr (by linarith)
    refine ⟨t, ht, fun x hx ↦ ?_⟩
    have hxu : (invToReal x : ℝ) ≤ t⁻¹ := by
      have h1 : (invToReal x : ℝ) ≤ M := hM ⟨x, hx, rfl⟩
      have h2 : t⁻¹ = M + 1 := inv_inv (M + 1)
      linarith
    have hmem : invToReal x ∈ invToReal '' tailSet t ht := by
      rw [image_invToReal_tailSet]
      exact hxu
    rcases hmem with ⟨y, hy, hyx⟩
    rwa [← invToReal_injective hyx]

/-- Every compact subset of `I × RPlus` lies inside `univ ×ˢ tailSet t ht` for some `t > 0`. -/
theorem exists_pos_subset_univ_prod_tailSet_of_isCompact {K : Set (I × RPlus)} (hK : IsCompact K) :
    ∃ (t : ℝ) (ht : 0 < t), K ⊆ univ ×ˢ tailSet t ht := by
  obtain ⟨t, ht, hsub⟩ := exists_pos_subset_tailSet_of_isCompact (hK.image continuous_snd)
  exact ⟨t, ht, fun p hp ↦ ⟨trivial, hsub (mem_image_of_mem Prod.snd hp)⟩⟩

end RPlus

end RPlusSpace

/-! ### 2. Vague convergence on $\mathbb{R}_+$ via tail intervals -/

section VagueRPlus

open RPlus

/-- Direct implication in `\eqref{vague2}`: vague convergence on `RPlus` implies convergence on
every tail interval `[t, ∞]` (`t > 0`) whenever the limit measure has no atoms. -/
theorem tendsto_measure_tailSet_of_vague_tendsto {τ : ℕ → LocallyFiniteMeasure RPlus}
    {ν : LocallyFiniteMeasure RPlus} (hvague : Tendsto τ atTop (𝓝 ν))
    [NullSingletonClass (ν : Measure RPlus)] (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n ↦ (τ n : Measure RPlus) (tailSet t ht)) atTop
      (𝓝 ((ν : Measure RPlus) (tailSet t ht))) := by
  refine LocallyFiniteMeasure.tendsto_measure_of_null_frontier hvague
    (measurableSet_tailSet ht)
    (by rw [(isClosed_tailSet ht).closure_eq]; exact isCompact_tailSet ht) ?_
  exact measure_mono_null (frontier_tailSet_subset ht) (measure_singleton _)

end VagueRPlus

/-! ### 3. Triangular array conditions $\mathbf{H_1}$, $\mathbf{H_2}$, Remark 1, and $\zeta_n$ -/

section ArrayHypotheses

open RPlus

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Row sum $d_n = \sum_{j=1}^n c_{n,j}$. -/
def rowSum (c : (n : ℕ) → Fin n → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin n, c n j

theorem rowSum_pos {c : (n : ℕ) → Fin n → ℝ} (hc : ∀ n j, 0 < c n j) {n : ℕ} (hn : 0 < n) :
    0 < rowSum c n :=
  Finset.sum_pos (fun j _ ↦ hc n j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Row maximum $M_n = \max_{j \le n} c_{n,j}$ (defaulting to `0` for `n = 0`). -/
def rowMax (c : (n : ℕ) → Fin n → ℝ) (n : ℕ) : ℝ :=
  if hn : 0 < n then
    (Finset.univ.image (c n)).max' (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)
  else 0

theorem le_rowMax {c : (n : ℕ) → Fin n → ℝ} {n : ℕ} (j : Fin n) :
    c n j ≤ rowMax c n := by
  have hn : 0 < n := j.pos
  simp only [rowMax, hn, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem rowMax_nonneg {c : (n : ℕ) → Fin n → ℝ} (hc : ∀ n j, 0 < c n j) (n : ℕ) :
    0 ≤ rowMax c n := by
  by_cases hn : 0 < n
  · exact (hc n ⟨0, hn⟩).le.trans (le_rowMax ⟨0, hn⟩)
  · simp [rowMax, hn]

theorem rowMax_le_rowSum {c : (n : ℕ) → Fin n → ℝ} (hc : ∀ n j, 0 < c n j) (n : ℕ) :
    rowMax c n ≤ rowSum c n := by
  by_cases hn : 0 < n
  · simp only [rowMax, hn, ↓reduceDIte]
    rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact Finset.single_le_sum (fun i _ ↦ (hc n i).le) (Finset.mem_univ j)
  · simp [rowMax, rowSum, hn, Finset.sum_nonneg fun i _ ↦ (hc n i).le]

/-- Grid point $j / n \in [0, 1]$ for `j : Fin n` (indexing $1 \le j + 1 \le n$). -/
def gridPoint (n : ℕ) (j : Fin n) : I :=
  ⟨((j.1 + 1 : ℕ) : ℝ) / (n : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.succ_le_of_lt j.2)) (Nat.cast_nonneg _)⟩

/-- Normalized weight measure $\mu_n = \sum_{j=1}^n \frac{c_{n,j}}{d_n} \delta_{j/n}$ on $[0, 1]$
(defaulting to $\delta_0$ for $n = 0$). -/
def empiricalWeightMeasure (c : (n : ℕ) → Fin n → ℝ) (hc : ∀ n j, 0 < c n j) (n : ℕ) :
    ProbabilityMeasure I :=
  if hn : 0 < n then
    ⟨∑ j : Fin n, ENNReal.ofReal (c n j / rowSum c n) • Measure.dirac (gridPoint n j), by
      constructor
      rw [finset_sum_measure_apply]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]
      have hsum_nn : ∑ j : Fin n, c n j / rowSum c n = 1 := by
        rw [← Finset.sum_div]
        change rowSum c n / rowSum c n = 1
        exact div_self (rowSum_pos hc hn).ne'
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (hc n j).le (rowSum_pos hc hn).le),
        hsum_nn, ENNReal.ofReal_one]⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- **Condition $\mathbf{H_1}$** (`\eqref{c}`, `\eqref{h1}`): $d_n \to \infty$, $M_n / d_n \to 0$,
and $\mu_n \Longrightarrow \mu$ weakly on $[0, 1]$. -/
def ConditionH1 (c : (n : ℕ) → Fin n → ℝ) (hc : ∀ n j, 0 < c n j)
    (μ : ProbabilityMeasure I) : Prop :=
  Tendsto (rowSum c) atTop atTop ∧
    Tendsto (fun n ↦ rowMax c n / rowSum c n) atTop (𝓝 0) ∧
    Tendsto (empiricalWeightMeasure c hc) atTop (𝓝 μ)

/-- Partial normalized weight sum $\frac{1}{d_n} \sum_{j \le nt} c_{n,j}$ for $t \in [0, 1]$. -/
def partialWeightRatio (c : (n : ℕ) → Fin n → ℝ) (n : ℕ) (t : I) : ℝ :=
  if n = 0 then 0
  else (∑ j : Fin n with (gridPoint n j : ℝ) ≤ (t : ℝ), c n j) / rowSum c n

theorem empiricalWeightMeasure_Iic_eq {c : (n : ℕ) → Fin n → ℝ} (hc : ∀ n j, 0 < c n j)
    {n : ℕ} (hn : 0 < n) (t : I) :
    (empiricalWeightMeasure c hc n : Measure I) (Set.Iic t) =
      ENNReal.ofReal (partialWeightRatio c n t) := by
  simp only [empiricalWeightMeasure, hn, ↓reduceDIte, ProbabilityMeasure.coe_mk,
    finset_sum_measure_apply, partialWeightRatio, hn.ne', ↓reduceIte]
  rw [Finset.sum_div, Finset.sum_filter,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
      split_ifs
      · exact div_nonneg (hc n j).le (rowSum_pos hc hn).le
      · exact le_rfl)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic,
    Subtype.coe_le_coe, smul_eq_mul]
  split_ifs <;> simp

/-- **Repaired Remark 1** (`main.tex:211-217`):
when the limit measure `μ` on `[0, 1]` is non-atomic (`NullSingletonClass (μ : Measure I)`),
weak convergence `μ_n ⇒ μ` is equivalent to pointwise convergence of the partial weight sums
`partialWeightRatio c n t` to `μ([0, t])` for every `t ∈ [0, 1]`. -/
theorem tendsto_sum_le_iff_of_nullSingleton {c : (n : ℕ) → Fin n → ℝ} (hc : ∀ n j, 0 < c n j)
    {μ : ProbabilityMeasure I} [NullSingletonClass (μ : Measure I)] :
    Tendsto (empiricalWeightMeasure c hc) atTop (𝓝 μ) ↔
      ∀ t : I, Tendsto (fun n ↦ partialWeightRatio c n t) atTop
        (𝓝 ((μ : Measure I).real (Set.Iic t))) := by
  constructor
  · intro hweak t
    have hfr : μ (frontier (Set.Iic t)) = 0 := by
      rw [ProbabilityMeasure.coeFn_def]
      ext
      change ((μ : Measure I) (frontier (Set.Iic t))).toReal = 0
      rw [ENNReal.toReal_eq_zero_iff]
      left
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (μ := (μ : Measure I)) t)
      rw [frontier_eq_closure_inter_closure, isClosed_Iic.closure_eq] at hx
      have hle : x ≤ t := hx.1
      have hge : t ≤ x := by
        have hsub : closure (Set.Iic t)ᶜ ⊆ Set.Ici t :=
          isClosed_Ici.closure_subset_iff.mpr fun y hy ↦ le_of_lt (not_le.mp hy)
        exact hsub hx.2
      exact le_antisymm hle hge
    have htend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak hfr
    simp only [ProbabilityMeasure.coeFn_def] at htend
    have htendR : Tendsto (fun n ↦ ((empiricalWeightMeasure c hc n : Measure I) (Set.Iic t)).toReal)
        atTop (𝓝 (((μ : Measure I) (Set.Iic t)).toReal)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp htend
    refine htendR.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [empiricalWeightMeasure_Iic_eq hc hn t]
    have hnn : 0 ≤ partialWeightRatio c n t := by
      simp only [partialWeightRatio, hn.ne', ↓reduceIte]
      exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (hc n j).le) (rowSum_pos hc hn).le
    exact ENNReal.toReal_ofReal hnn
  · intro hcdf
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h_Ioc {a b : I} (hab : a ≤ b) :
        Tendsto (fun n ↦ ((empiricalWeightMeasure c hc n : Measure I) (Set.Ioc a b)).toReal)
          atTop (𝓝 ((μ : Measure I).real (Set.Ioc a b))) := by
      have hdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
        ext x; simp
      have hsub (ν : ProbabilityMeasure I) :
          (ν : Measure I).real (Set.Ioc a b) =
            (ν : Measure I).real (Set.Iic b) - (ν : Measure I).real (Set.Iic a) := by
        rw [← hdiff, measureReal_sdiff (μ := (ν : Measure I)) (Set.Iic_subset_Iic.mpr hab)
          measurableSet_Iic]
      simp_rw [← measureReal_def, hsub]
      refine Tendsto.sub ?_ ?_
      · refine (hcdf b).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [measureReal_def]
        rw [empiricalWeightMeasure_Iic_eq hc hn b]
        have hnn : 0 ≤ partialWeightRatio c n b := by
          simp only [partialWeightRatio, hn.ne', ↓reduceIte]
          exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (hc n j).le) (rowSum_pos hc hn).le
        exact (ENNReal.toReal_ofReal hnn).symm
      · refine (hcdf a).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [measureReal_def]
        rw [empiricalWeightMeasure_Iic_eq hc hn a]
        have hnn : 0 ≤ partialWeightRatio c n a := by
          simp only [partialWeightRatio, hn.ne', ↓reduceIte]
          exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (hc n j).le) (rowSum_pos hc hn).le
        exact (ENNReal.toReal_ofReal hnn).symm
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf_unif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_unif (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hN_pos : 0 < N := by
      by_contra h0
      simp only [not_lt, nonpos_iff_eq_zero] at h0
      subst h0
      have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ_pos
      linarith
    let grid : Fin (N + 1) → I := fun k ↦
      ⟨(k.1 : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)) (Nat.cast_nonneg _)⟩
    have hgrid_mono : Monotone grid := fun k₁ k₂ hk ↦
      Subtype.coe_le_coe.mp (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _))
    let step : I → ℝ := fun x ↦
      f 0 * (Set.Iic (0 : I)).indicator 1 x +
        ∑ k : Fin N, f (grid k.succ) * (Set.Ioc (grid k.castSucc) (grid k.succ)).indicator 1 x
    have hstep_close (x : I) : |f x - step x| ≤ ε / 4 := by
      by_cases hx0 : x = 0
      · subst hx0
        have hsum0 : ∑ k : Fin N,
            f (grid k.succ) *
              (Set.Ioc (grid k.castSucc) (grid k.succ)).indicator 1 (0 : I) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hnot : (0 : I) ∉ Set.Ioc (grid k.castSucc) (grid k.succ) := by
            intro hmem
            exact not_lt_of_ge (grid k.castSucc).2.1 hmem.1
          simp [hnot]
        have hstep0 : step (0 : I) = f 0 := by
          dsimp only [step]
          rw [hsum0]
          simp
        rw [hstep0, sub_self, abs_zero]
        linarith
      · have hx_pos : (0 : ℝ) < (x : ℝ) :=
          lt_of_le_of_ne x.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr hx0))
        have hpart : ∃! k : Fin N, x ∈ Set.Ioc (grid k.castSucc) (grid k.succ) := by
          have hlt_N : (x : ℝ) * (N : ℝ) ≤ (N : ℝ) :=
            mul_le_of_le_one_left (Nat.cast_nonneg _) x.2.2
          let m := Nat.ceil ((x : ℝ) * (N : ℝ)) - 1
          have hm_lt : m < N := by
            have hceil_le : Nat.ceil ((x : ℝ) * (N : ℝ)) ≤ N := Nat.ceil_le.mpr hlt_N
            have hceil_pos : 0 < Nat.ceil ((x : ℝ) * (N : ℝ)) :=
              Nat.ceil_pos.mpr (mul_pos hx_pos (Nat.cast_pos.mpr hN_pos))
            omega
          refine ⟨(⟨m, hm_lt⟩ : Fin N), ⟨?_, ?_⟩, ?_⟩
          · change ((m : ℕ) : ℝ) / (N : ℝ) < (x : ℝ)
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
            have hceil_pos : 1 ≤ Nat.ceil ((x : ℝ) * (N : ℝ)) :=
              Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hx_pos (Nat.cast_pos.mpr hN_pos)))
            have hm_cast : (m : ℝ) = (Nat.ceil ((x : ℝ) * (N : ℝ)) : ℝ) - 1 := by
              simp [m, Nat.cast_sub hceil_pos]
            rw [hm_cast]
            linarith [Nat.ceil_lt_add_one (mul_nonneg x.2.1 (Nat.cast_nonneg N))]
          · change (x : ℝ) ≤ (((m + 1 : ℕ) : ℝ) / (N : ℝ))
            rw [le_div_iff₀ (Nat.cast_pos.mpr hN_pos)]
            have hceil_pos : 1 ≤ Nat.ceil ((x : ℝ) * (N : ℝ)) :=
              Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hx_pos (Nat.cast_pos.mpr hN_pos)))
            rw [show m + 1 = Nat.ceil ((x : ℝ) * (N : ℝ)) from Nat.sub_add_cancel hceil_pos]
            exact Nat.le_ceil _
          · intro k' hk'
            ext
            by_contra hne
            rcases lt_trichotomy k'.1 m with hlt | heq | hgt
            · have h1 : (x : ℝ) ≤ (grid k'.succ : ℝ) := hk'.2
              have h2 : (grid (⟨m, hm_lt⟩ : Fin N).castSucc : ℝ) < (x : ℝ) := by
                change ((m : ℕ) : ℝ) / (N : ℝ) < (x : ℝ)
                rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
                have hceil_pos : 1 ≤ Nat.ceil ((x : ℝ) * (N : ℝ)) :=
                  Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hx_pos (Nat.cast_pos.mpr hN_pos)))
                have hm_cast : (m : ℝ) = (Nat.ceil ((x : ℝ) * (N : ℝ)) : ℝ) - 1 := by
                  simp [m, Nat.cast_sub hceil_pos]
                rw [hm_cast]
                linarith [Nat.ceil_lt_add_one (mul_nonneg x.2.1 (Nat.cast_nonneg N))]
              have h3 : (grid k'.succ : ℝ) ≤ (grid (⟨m, hm_lt⟩ : Fin N).castSucc : ℝ) :=
                div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt))
                  (Nat.cast_nonneg _)
              linarith
            · exact hne heq
            · have h1 : (grid k'.castSucc : ℝ) < (x : ℝ) := hk'.1
              have h2 : (x : ℝ) ≤ (grid (⟨m, hm_lt⟩ : Fin N).succ : ℝ) := by
                change (x : ℝ) ≤ (((m + 1 : ℕ) : ℝ) / (N : ℝ))
                rw [le_div_iff₀ (Nat.cast_pos.mpr hN_pos)]
                have hceil_pos : 1 ≤ Nat.ceil ((x : ℝ) * (N : ℝ)) :=
                  Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hx_pos (Nat.cast_pos.mpr hN_pos)))
                rw [show m + 1 = Nat.ceil ((x : ℝ) * (N : ℝ)) from Nat.sub_add_cancel hceil_pos]
                exact Nat.le_ceil _
              have h3 : (grid (⟨m, hm_lt⟩ : Fin N).succ : ℝ) ≤ (grid k'.castSucc : ℝ) :=
                div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt))
                  (Nat.cast_nonneg _)
              linarith
        obtain ⟨k₀, hk₀, hk₀_uniq⟩ := hpart
        have hstep_val : step x = f (grid k₀.succ) := by
          have h0 : x ∉ Set.Iic (0 : I) := by simp [hx0]
          have hsum : ∑ k : Fin N,
              f (grid k.succ) * (Set.Ioc (grid k.castSucc) (grid k.succ)).indicator 1 x =
                f (grid k₀.succ) := by
            rw [Finset.sum_eq_single k₀]
            · simp [hk₀]
            · intro k _ hkne
              have hnot : x ∉ Set.Ioc (grid k.castSucc) (grid k.succ) :=
                fun hmem ↦ hkne (hk₀_uniq k hmem)
              simp [hnot]
            · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
          simp [step, h0, hsum]
        rw [hstep_val]
        have hdist_lt : dist x (grid k₀.succ) < δ := by
          have hx_val : (x : ℝ) ≤ (grid k₀.succ : ℝ) := hk₀.2
          change |(x : ℝ) - (grid k₀.succ : ℝ)| < δ
          rw [abs_sub_comm (x : ℝ) (grid k₀.succ : ℝ), abs_of_nonneg (sub_nonneg.mpr hx_val)]
          have hlo : (grid k₀.castSucc : ℝ) < (x : ℝ) := hk₀.1
          have hdiff : (grid k₀.succ : ℝ) - (grid k₀.castSucc : ℝ) = 1 / (N : ℝ) := by
            change ((k₀.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (k₀.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ)
            push_cast
            ring
          have h1N : 1 / (N : ℝ) < δ := by
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
            have h1 : 1 < δ * (N : ℝ) := by
              have := (div_lt_iff₀ hδ_pos).mp hN
              linarith
            linarith
          linarith
        exact (hδ hdist_lt).le
    have hstep_int (ν : ProbabilityMeasure I) :
        ∫ x, step x ∂(ν : Measure I) =
          f 0 * (ν : Measure I).real (Set.Iic 0) +
            ∑ k : Fin N, f (grid k.succ) *
              (ν : Measure I).real (Set.Ioc (grid k.castSucc) (grid k.succ)) := by
      have hint0 : Integrable (fun x ↦ f 0 * (Set.Iic (0 : I)).indicator 1 x) (ν : Measure I) :=
        ((integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const)).const_mul _
      have hintk (k : Fin N) :
          Integrable (fun x ↦ f (grid k.succ) *
            (Set.Ioc (grid k.castSucc) (grid k.succ)).indicator 1 x) (ν : Measure I) :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const)).const_mul _
      dsimp only [step]
      rw [integral_add hint0 (integrable_finsetSum _ fun k _ ↦ hintk k),
        integral_finsetSum _ fun k _ ↦ hintk k,
        integral_const_mul, integral_indicator_one measurableSet_Iic]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_indicator_one measurableSet_Ioc]
    have h_step_tendsto :
        Tendsto (fun n ↦ ∫ x, step x ∂(empiricalWeightMeasure c hc n : Measure I))
          atTop (𝓝 (∫ x, step x ∂(μ : Measure I))) := by
      simp_rw [hstep_int]
      refine Tendsto.add ?_ ?_
      · refine Tendsto.const_mul _ ?_
        refine (hcdf 0).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [measureReal_def]
        rw [empiricalWeightMeasure_Iic_eq hc hn 0]
        have hnn : 0 ≤ partialWeightRatio c n 0 := by
          simp only [partialWeightRatio, hn.ne', ↓reduceIte]
          exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (hc n j).le) (rowSum_pos hc hn).le
        exact (ENNReal.toReal_ofReal hnn).symm
      · have hsum_tendsto : ∀ s : Finset (Fin N),
            Tendsto (fun n ↦ ∑ k ∈ s, f (grid k.succ) *
              (empiricalWeightMeasure c hc n : Measure I).real
                (Set.Ioc (grid k.castSucc) (grid k.succ)))
              atTop (𝓝 (∑ k ∈ s, f (grid k.succ) *
                (μ : Measure I).real (Set.Ioc (grid k.castSucc) (grid k.succ)))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s' ha ih =>
            simp only [Finset.sum_insert ha]
            exact (Tendsto.const_mul _ (h_Ioc (hgrid_mono (Fin.castSucc_le_succ a)))).add ih
        exact hsum_tendsto Finset.univ
    have hev := Metric.tendsto_nhds.mp h_step_tendsto (ε / 4) (by positivity)
    filter_upwards [hev] with n hn
    rw [Real.dist_eq] at hn ⊢
    have hdiff_n : |∫ x, f x ∂(empiricalWeightMeasure c hc n : Measure I) -
        ∫ x, step x ∂(empiricalWeightMeasure c hc n : Measure I)| ≤ ε / 4 := by
      rw [← integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (by
          have h0 : Integrable (fun x ↦ f 0 * (Set.Iic (0 : I)).indicator 1 x)
              (empiricalWeightMeasure c hc n : Measure I) :=
            ((integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const)).const_mul _
          have hk (k : Fin N) : Integrable (fun x ↦ f (grid k.succ) *
              (Set.Ioc (grid k.castSucc) (grid k.succ)).indicator 1 x)
              (empiricalWeightMeasure c hc n : Measure I) :=
            ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const)).const_mul _
          exact h0.add (integrable_finsetSum _ fun k _ ↦ hk k))]
      calc |∫ x, (f x - step x) ∂(empiricalWeightMeasure c hc n : Measure I)|
          ≤ ∫ x, |f x - step x| ∂(empiricalWeightMeasure c hc n : Measure I) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : I, (ε / 4) ∂(empiricalWeightMeasure c hc n : Measure I) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
              (ae_of_all _ hstep_close)
        _ = ε / 4 := by simp
    have hdiff_μ : |∫ x, f x ∂(μ : Measure I) - ∫ x, step x ∂(μ : Measure I)| ≤ ε / 4 := by
      rw [← integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (by
          have h0 : Integrable (fun x ↦ f 0 * (Set.Iic (0 : I)).indicator 1 x) (μ : Measure I) :=
            ((integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const)).const_mul _
          have hk (k : Fin N) : Integrable (fun x ↦ f (grid k.succ) *
              (Set.Ioc (grid k.castSucc) (grid k.succ)).indicator 1 x) (μ : Measure I) :=
            ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const)).const_mul _
          exact h0.add (integrable_finsetSum _ fun k _ ↦ hk k))]
      calc |∫ x, (f x - step x) ∂(μ : Measure I)|
          ≤ ∫ x, |f x - step x| ∂(μ : Measure I) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : I, (ε / 4) ∂(μ : Measure I) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
              (ae_of_all _ hstep_close)
        _ = ε / 4 := by simp
    calc |∫ x, f x ∂(empiricalWeightMeasure c hc n : Measure I) - ∫ x, f x ∂(μ : Measure I)|
        ≤ |∫ x, f x ∂(empiricalWeightMeasure c hc n : Measure I) -
            ∫ x, step x ∂(empiricalWeightMeasure c hc n : Measure I)| +
          (|∫ x, step x ∂(empiricalWeightMeasure c hc n : Measure I) -
            ∫ x, step x ∂(μ : Measure I)| +
           |∫ x, step x ∂(μ : Measure I) - ∫ x, f x ∂(μ : Measure I)|) := by
          linarith [abs_sub_le (∫ x, f x ∂(empiricalWeightMeasure c hc n : Measure I))
            (∫ x, step x ∂(empiricalWeightMeasure c hc n : Measure I))
            (∫ x, f x ∂(μ : Measure I)),
            abs_sub_le (∫ x, step x ∂(empiricalWeightMeasure c hc n : Measure I))
            (∫ x, step x ∂(μ : Measure I)) (∫ x, f x ∂(μ : Measure I))]
      _ < ε := by
          rw [abs_sub_comm (∫ x, step x ∂(μ : Measure I))]
          linarith

/-- **Counterexample to Remark 1** (`main.tex:211-217`):
the weights $c_{n,j} = 1$ for $1 \le j \le \lfloor\sqrt{n}\rfloor + 1$ and $c_{n,j} = n^{-2}$
for $j > \lfloor\sqrt{n}\rfloor + 1$ satisfy $\mathbf{H_1}$ with $\mu = \delta_{\{0\}}$, which is
atomic (`¬ NullSingletonClass (μ : Measure I)`), and `partialWeightRatio c n 0 = 0` fails to
converge to `μ([0, 0]) = 1`. -/
theorem exists_conditionH1_atomic :
    ∃ (c : (n : ℕ) → Fin n → ℝ) (hc : ∀ n j, 0 < c n j) (μ : ProbabilityMeasure I),
      ConditionH1 c hc μ ∧ ¬ NullSingletonClass (μ : Measure I) ∧
        ¬ Tendsto (fun n ↦ partialWeightRatio c n 0) atTop
          (𝓝 ((μ : Measure I).real (Set.Iic 0))) := by
  let c : (n : ℕ) → Fin n → ℝ := fun n j ↦
    if j.1 ≤ Nat.sqrt n then 1 else ((n : ℝ) ^ 2)⁻¹
  have hc : ∀ n j, 0 < c n j := by
    intro n j
    dsimp [c]
    split_ifs
    · exact zero_lt_one
    · have hn : 0 < n := j.pos
      positivity
  let δ₀ : ProbabilityMeasure I := ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨c, hc, δ₀, ?_, ?_, ?_⟩
  · have hd_ge (n : ℕ) (hn : 2 ≤ n) : (Nat.sqrt n + 1 : ℝ) ≤ rowSum c n := by
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 ≤ Nat.sqrt n
      have hcard : S.card = Nat.sqrt n + 1 := by
        have hbij : S = (Finset.range (Nat.sqrt n + 1)).attach.image
            (fun m ↦ ⟨m.1,
              Nat.lt_of_lt_of_le (Finset.mem_range.mp m.2)
                (Nat.succ_le_of_lt (Nat.sqrt_lt_self hn))⟩) := by
          ext j
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, Nat.lt_succ_iff]
          exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨m, hm, hmj⟩ ↦ by simpa [← hmj] using hm⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ by
          ext; exact congrArg Fin.val hab), Finset.card_attach, Finset.card_range]
      calc (Nat.sqrt n + 1 : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by simp [hcard]
        _ = ∑ j ∈ S, c n j := Finset.sum_congr rfl fun j hj ↦ by
            have hj' : j.1 ≤ Nat.sqrt n := (Finset.mem_filter.mp hj).2
            simp [c, hj']
        _ ≤ ∑ j : Fin n, c n j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ (hc n j).le
    have hsqrt_top : Tendsto (fun n : ℕ ↦ (Nat.sqrt n + 1 : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨m, hm⟩ := exists_nat_ge (max b 0)
      refine ⟨m ^ 2, fun n hn ↦ ?_⟩
      have h1 : m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
      have h2 : (m : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_le.mpr h1
      linarith [le_max_left b 0]
    have hd_top : Tendsto (rowSum c) atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop 2 |>.mono fun n hn ↦ hd_ge n hn) hsqrt_top
    have hM_le (n : ℕ) : rowMax c n ≤ 1 := by
      by_cases hn : 0 < n
      · simp only [rowMax, hn, ↓reduceDIte, Finset.max'_le_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        dsimp [c]
        split_ifs
        · exact le_rfl
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          exact inv_le_one_of_one_le₀ (by nlinarith)
      · simp [rowMax, hn]
    have hMd : Tendsto (fun n ↦ rowMax c n / rowSum c n) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd_top)
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (div_nonneg (rowMax_nonneg hc n) (rowSum_pos hc (by omega)).le)]
      exact div_le_div_of_nonneg_right (hM_le n) (rowSum_pos hc (by omega)).le
    refine ⟨hd_top, hMd, ?_⟩
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hδ₀_int : ∫ x, f x ∂(δ₀ : Measure I) = f 0 := by
      simp [δ₀]
    rw [hδ₀_int]
    have htail_bound (n : ℕ) (hn : 1 ≤ n) :
        ∑ j : Fin n with ¬ (j.1 ≤ Nat.sqrt n), c n j / rowSum c n ≤ 1 / ((n : ℝ) * rowSum c n) := by
      have hd_pos := rowSum_pos hc (by omega : 0 < n)
      calc ∑ j : Fin n with ¬ (j.1 ≤ Nat.sqrt n), c n j / rowSum c n
          ≤ ∑ _ : Fin n, ((n : ℝ) ^ 2)⁻¹ / rowSum c n := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs with hj
            · exact div_nonneg (by positivity) hd_pos.le
            · simp [c, hj]
        _ = (n : ℝ) * (((n : ℝ) ^ 2)⁻¹ / rowSum c n) := by simp
        _ = 1 / ((n : ℝ) * rowSum c n) := by
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn_ne, hd_pos.ne']
    have hf_cont := f.continuous.continuousAt (x := (0 : I))
    rw [Metric.continuousAt_iff] at hf_cont
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_cont (ε / 2) (by positivity)
    have hsqrt_nat_top : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
    have h_grid_small : ∀ᶠ n : ℕ in atTop,
        ((Nat.sqrt n + 1 : ℕ) : ℝ) / (n : ℝ) < δ := by
      have hlim : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hsqrt_nat_top))
        · filter_upwards [eventually_ge_atTop 1] with n hn
          rw [Real.norm_of_nonneg (by positivity)]
          have hsq_pos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
          have hden : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.sqrt_le n
          have hnum : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
            push_cast
            have h1 : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.one_le_cast.mpr hsq_pos
            linarith
          have hpos1 : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr hsq_pos
          dsimp only [Function.comp_apply]
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hpos1]
          nlinarith
      exact hlim.eventually_lt tendsto_const_nhds hδ_pos
    have h_tail_small : ∀ᶠ n : ℕ in atTop,
        2 * (‖f‖ + 1) * (1 / ((n : ℝ) * rowSum c n)) < ε / 2 := by
      have hlim : Tendsto (fun n : ℕ ↦ 2 * (‖f‖ + 1) * (1 / ((n : ℝ) * rowSum c n)))
          atTop (𝓝 0) := by
        rw [← mul_zero (2 * (‖f‖ + 1))]
        refine Tendsto.const_mul _ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ?_)
        exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hd_top
      exact hlim.eventually_lt tendsto_const_nhds (by positivity)
    filter_upwards [eventually_ge_atTop 1, h_grid_small, h_tail_small] with n hn hgrid htail
    have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
    rw [Real.dist_eq]
    have hsplit : ∫ x, f x ∂(empiricalWeightMeasure c hc n : Measure I) - f 0 =
        ∑ j : Fin n, (c n j / rowSum c n) * (f (gridPoint n j) - f 0) := by
      simp only [empiricalWeightMeasure, hn_pos, ↓reduceDIte, ProbabilityMeasure.coe_mk]
      have hint_j (j : Fin n) : Integrable f
          (ENNReal.ofReal (c n j / rowSum c n) • Measure.dirac (gridPoint n j)) :=
        (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
      have h_int_sum : ∀ s : Finset (Fin n),
          ∫ x, f x ∂(∑ j ∈ s,
            ENNReal.ofReal (c n j / rowSum c n) • Measure.dirac (gridPoint n j)) =
            ∑ j ∈ s, ∫ x, f x ∂(ENNReal.ofReal (c n j / rowSum c n) •
              Measure.dirac (gridPoint n j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            integral_add_measure (hint_j a)
              (integrable_finsetSum_measure.mpr fun j _ ↦ hint_j j), ih]
      rw [h_int_sum Finset.univ]
      have hsum1 : ∑ j : Fin n, c n j / rowSum c n = 1 := by
        rw [← Finset.sum_div]
        change rowSum c n / rowSum c n = 1
        exact div_self (rowSum_pos hc hn_pos).ne'
      calc (∑ j : Fin n,
            ∫ x, f x ∂(ENNReal.ofReal (c n j / rowSum c n) • Measure.dirac (gridPoint n j))) - f 0
          = (∑ j : Fin n, (c n j / rowSum c n) * f (gridPoint n j)) -
              (∑ j : Fin n, c n j / rowSum c n) * f 0 := by
            rw [hsum1, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal
              (div_nonneg (hc n j).le (rowSum_pos hc hn_pos).le)]
        _ = ∑ j : Fin n, (c n j / rowSum c n) * (f (gridPoint n j) - f 0) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    calc |∑ j : Fin n, (c n j / rowSum c n) * (f (gridPoint n j) - f 0)|
        ≤ ∑ j : Fin n, |(c n j / rowSum c n) * (f (gridPoint n j) - f 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (∑ j : Fin n with j.1 ≤ Nat.sqrt n,
            (c n j / rowSum c n) * |f (gridPoint n j) - f 0|) +
          (∑ j : Fin n with ¬ (j.1 ≤ Nat.sqrt n),
            (c n j / rowSum c n) * |f (gridPoint n j) - f 0|) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 ≤ Nat.sqrt n)]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (div_nonneg (hc n j).le (rowSum_pos hc hn_pos).le)]
      _ ≤ (∑ j : Fin n with j.1 ≤ Nat.sqrt n, (c n j / rowSum c n) * (ε / 2)) +
          (∑ j : Fin n with ¬ (j.1 ≤ Nat.sqrt n), (c n j / rowSum c n) * (2 * (‖f‖ + 1))) := by
          refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · have hj' : j.1 ≤ Nat.sqrt n := (Finset.mem_filter.mp hj).2
            have hd0 : dist (gridPoint n j) (0 : I) < δ := by
              change |(gridPoint n j : ℝ) - 0| < δ
              rw [sub_zero, abs_of_nonneg (gridPoint n j).2.1]
              have hle : (gridPoint n j : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hj'))
                  (Nat.cast_nonneg _)
              exact hle.trans_lt hgrid
            have hfd := hδ hd0
            rw [Real.dist_eq] at hfd
            exact mul_le_mul_of_nonneg_left hfd.le
              (div_nonneg (hc n j).le (rowSum_pos hc hn_pos).le)
          · have hfb : |f (gridPoint n j) - f 0| ≤ 2 * (‖f‖ + 1) := by
              calc |f (gridPoint n j) - f 0|
                  ≤ |f (gridPoint n j)| + |f 0| := abs_sub _ _
                _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
                _ ≤ 2 * (‖f‖ + 1) := by linarith
            exact mul_le_mul_of_nonneg_left hfb
              (div_nonneg (hc n j).le (rowSum_pos hc hn_pos).le)
      _ ≤ 1 * (ε / 2) + (1 / ((n : ℝ) * rowSum c n)) * (2 * (‖f‖ + 1)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ∑ j : Fin n with j.1 ≤ Nat.sqrt n, c n j / rowSum c n
                ≤ ∑ j : Fin n, c n j / rowSum c n :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun j _ _ ↦ div_nonneg (hc n j).le (rowSum_pos hc hn_pos).le
              _ = 1 := by
                  rw [← Finset.sum_div]
                  change rowSum c n / rowSum c n = 1
                  exact div_self (rowSum_pos hc hn_pos).ne'
          · exact mul_le_mul_of_nonneg_right (htail_bound n hn) (by positivity)
      _ < ε := by linarith
  · intro hno
    have h0 : (δ₀ : Measure I) {(0 : I)} = 0 := hno.measure_singleton 0
    simp [δ₀] at h0
  · intro htend
    have hev : ∀ᶠ n : ℕ in atTop, partialWeightRatio c n 0 = 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hemp : (Finset.univ.filter fun j : Fin n ↦ (gridPoint n j : ℝ) ≤ ((0 : I) : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        simp only [gridPoint, Set.Icc.coe_zero, not_le]
        exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr hn)
      simp only [partialWeightRatio, hn.ne', ↓reduceIte, hemp, Finset.sum_empty, zero_div]
    have h0 : Tendsto (fun n ↦ partialWeightRatio c n 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have h1 := tendsto_nhds_unique htend h0
    have hdir : (δ₀ : Measure I).real (Set.Iic (0 : I)) = 1 := by
      simp [δ₀, measureReal_def]
    linarith

/-- Uniform vague discrepancy $\Delta_n(t)$ (`\eqref{h2.2}`) over compactly supported continuous
functions $f \in C_c(\mathbb{R}_+, \mathbb{R})$ with $\mathrm{tsupport}(f) \subseteq [t, \infty]$
and $\|f\|_\infty \le 1$. -/
def uniformVagueError (c : (n : ℕ) → Fin n → ℝ) (P : (n : ℕ) → Fin n → Measure RPlus)
    (γ : LocallyFiniteMeasure RPlus) (t : ℝ) (ht : 0 < t) (n : ℕ) : ℝ :=
  ⨆ (f : C_c(RPlus, ℝ)) (_ : tsupport f ⊆ tailSet t ht ∧ ∀ x, |f x| ≤ 1),
    ⨆ j : Fin n,
      |(rowSum c n / c n j) * ∫ x, f x ∂(P n j) - ∫ x, f x ∂(γ : Measure RPlus)|

/-- Helper scaling a locally finite measure on `RPlus` by `Real.toNNReal r`. -/
def scaledLocallyFiniteMeasure (r : ℝ) (μ : LocallyFiniteMeasure RPlus) :
    LocallyFiniteMeasure RPlus :=
  Real.toNNReal r • μ

/-- **Condition $\mathbf{H_2}$** (`\eqref{h2.1}`, `\eqref{h2.2}`): $\gamma$ is a non-atomic locally
finite measure on $\mathbb{R}_+$ without mass at $+\infty$, and
$(d_n / c_{n,j}) \mathcal{P}_{n,j} \to \gamma$ vaguely and uniformly in $j \le n$ on every tail
interval $[t, \infty]$ ($t > 0$). -/
def ConditionH2 (c : (n : ℕ) → Fin n → ℝ)
    (P : (n : ℕ) → Fin n → Measure RPlus) [∀ n j, IsLocallyFiniteMeasure (P n j)]
    (γ : LocallyFiniteMeasure RPlus) : Prop :=
  NullSingletonClass (γ : Measure RPlus) ∧
    (γ : Measure RPlus) {RPlus.top} = 0 ∧
    (∀ j : ℕ, Tendsto
      (fun n ↦ if hj : j < n then
        scaledLocallyFiniteMeasure (rowSum c n / c n ⟨j, hj⟩) ⟨P n ⟨j, hj⟩, inferInstance⟩
      else 0)
      atTop (𝓝 γ)) ∧
    ∀ (t : ℝ) (ht : 0 < t), Tendsto (uniformVagueError c P γ t ht) atTop (𝓝 0)

/-- Empirical point process $\zeta_n = \sum_{j=1}^n \delta_{(j/n, X_{n,j})}$ (`\eqref{th1}`) valued
in `LocallyFiniteMeasure (I × RPlus)`. -/
def empiricalPointProcess {Ω : ℕ → Type*} (n : ℕ) (X : (n : ℕ) → Fin n → Ω n → RPlus)
    (ω : Ω n) : LocallyFiniteMeasure (I × RPlus) :=
  ∑ j : Fin n, LocallyFiniteMeasure.dirac (gridPoint n j, X n j ω)

@[simp]
theorem toMeasure_empiricalPointProcess {Ω : ℕ → Type*} (n : ℕ)
    (X : (n : ℕ) → Fin n → Ω n → RPlus) (ω : Ω n) :
    ((empiricalPointProcess n X ω : LocallyFiniteMeasure (I × RPlus)) : Measure (I × RPlus)) =
      ∑ j : Fin n, Measure.dirac (gridPoint n j, X n j ω) := by
  simp [empiricalPointProcess]

@[fun_prop]
theorem measurable_empiricalPointProcess {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (n : ℕ)
    {X : (n : ℕ) → Fin n → Ω n → RPlus} (hX : ∀ j, Measurable (X n j)) :
    Measurable (empiricalPointProcess n X) := by
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  simp only [toMeasure_empiricalPointProcess]
  refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
  exact Measure.measurable_dirac.comp (measurable_const.prodMk (hX j))

end ArrayHypotheses

end Papers.arxiv_2503_02473
