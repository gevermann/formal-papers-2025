module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira, "The Change
   of Variable Formula Integrals, do they have equal value?", arXiv:2502.12679,
   https://arxiv.org/abs/2502.12679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira,
"The Change of Variable Formula Integrals, do they have equal value?",
arXiv:2502.12679 (v5), https://arxiv.org/abs/2502.12679.
Original paper copyright (c) 2025 Oswaldo Rio Branco de Oliveira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2502_12679/README.md.
-/

public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Primitives, Darboux Sums, Null Covers, and Piecewise-Linear Interpolation

This module develops the real-variable notation and background tools from Section 2 of Oswaldo Rio
Branco de Oliveira, *The Change of Variable Formula Integrals, do they have equal value?*
(`arXiv:2502.12679v5`), proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_12679.IsPrimitiveOn`, `Papers.arxiv_2502_12679.HasPrimitiveOn`:
  primitives $F' = f$ on $I \subseteq \mathbb{R}$ understood via within-set derivatives
  (`HasDerivWithinAt`), with continuity (`IsPrimitiveOn.continuousOn`), interior
  differentiability (`IsPrimitiveOn.hasDerivAt_interior`), existence of primitives for continuous
  functions on closed intervals (`hasPrimitiveOn_of_continuousOn_Icc`), and the interior chain
  rule (`IsPrimitiveOn.hasDerivAt_comp`).
* `Papers.arxiv_2502_12679.lowerDarbouxSum`, `Papers.arxiv_2502_12679.partitionNorm`,
  `Papers.arxiv_2502_12679.lowerDarbouxSum_le_integral`,
  `Papers.arxiv_2502_12679.tendsto_lowerDarbouxSum_of_isRiemannIntegrableOn`: lower Darboux sums,
  partition mesh norm, and convergence to the Riemann integral as mesh tends to zero.
* `Papers.arxiv_2502_12679.ae_continuousAt_Ioo_of_isRiemannIntegrableOn`,
  `Papers.arxiv_2502_12679.ae_continuousWithinAt_Icc_of_isRiemannIntegrableOn`: Lebesgue's
  criterion showing every Riemann integrable function on $[a, b]$ is almost everywhere continuous.
* `Papers.arxiv_2502_12679.volume_eq_zero_iff_open_interval_cover`: characterization of Lebesgue
  null sets $N \subseteq \mathbb{R}$ by countable open-interval covers $\bigcup_n (a_n, b_n)$ of
  arbitrarily small total length $\sum_n (b_n - a_n) < \varepsilon$.
* `Papers.arxiv_2502_12679.IsAffineOn`, `Papers.arxiv_2502_12679.affineInterp`,
  `Papers.arxiv_2502_12679.IsPiecewiseLinearContinuousOn`: affine functions on subsets of
  $\mathbb{R}$, unique affine interpolation through two distinct abscissas
  (`eqOn_affineInterp_of_isAffineOn`) with endpoint values, range bounds, and monotonicity
  trichotomy, and piecewise-linear continuous functions on $[a, b]$.

## Source correspondence

`ChangeVariableTotal-ArXiv-V5.tex`:
* Section 2, lower Darboux sums, partition norm, and mesh-zero convergence (lines 96–102) →
  `lowerDarbouxSum`, `partitionNorm`, `lowerDarbouxSum_le_integral`,
  `tendsto_lowerDarbouxSum_of_isRiemannIntegrableOn`
* Section 2, primitives on an interval $I$ with lateral derivatives at endpoints (line 111) →
  `IsPrimitiveOn`, `HasPrimitiveOn`, `hasPrimitiveOn_of_continuousOn_Icc`,
  `IsPrimitiveOn.hasDerivAt_comp`
* Section 2, open-interval cover definition of null sets in $\mathbb{R}$ (lines 115–117) →
  `volume_eq_zero_iff_open_interval_cover`
* Section 2, piecewise-linear continuous functions and unique linear interpolation (lines 119–122) →
  `IsAffineOn`, `affineInterp`, `eqOn_affineInterp_of_isAffineOn`,
  `IsPiecewiseLinearContinuousOn`
-/

public section

namespace Papers.arxiv_2502_12679

open BoxIntegral Filter Finset MeasureTheory Set
open scoped BoxIntegral ENNReal NNReal Topology

/-! ### Primitives on Real Intervals -/

/-- A function `F : ℝ → ℝ` is a primitive of `f : ℝ → ℝ` on a set `I ⊆ ℝ` if `F` has within-set
derivative `f x` at every point `x ∈ I` (capturing lateral derivatives at interval endpoints and
two-sided derivatives in the interior). -/
def IsPrimitiveOn (F f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt F (f x) I x

theorem isPrimitiveOn_def (F f : ℝ → ℝ) (I : Set ℝ) :
    IsPrimitiveOn F f I = ∀ x ∈ I, HasDerivWithinAt F (f x) I x := (rfl)

@[simp, grind =]
theorem isPrimitiveOn_iff {F f : ℝ → ℝ} {I : Set ℝ} :
    IsPrimitiveOn F f I ↔ ∀ x ∈ I, HasDerivWithinAt F (f x) I x := Iff.rfl

/-- A function `f : ℝ → ℝ` has a primitive on `I ⊆ ℝ` if some `F : ℝ → ℝ` satisfies
`IsPrimitiveOn F f I`. -/
def HasPrimitiveOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ F : ℝ → ℝ, IsPrimitiveOn F f I

theorem hasPrimitiveOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    HasPrimitiveOn f I = ∃ F : ℝ → ℝ, IsPrimitiveOn F f I := (rfl)

@[simp, grind =]
theorem hasPrimitiveOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    HasPrimitiveOn f I ↔ ∃ F : ℝ → ℝ, IsPrimitiveOn F f I := Iff.rfl

/-- Restricting a primitive `F` of `f` on `I` to a subset `J ⊆ I` yields a primitive on `J`. -/
theorem IsPrimitiveOn.mono {F f : ℝ → ℝ} {I J : Set ℝ} (hF : IsPrimitiveOn F f I) (hJI : J ⊆ I) :
    IsPrimitiveOn F f J :=
  fun x hx ↦ (hF x (hJI hx)).mono hJI

/-- Any primitive `F` of `f` on `I` is continuous on `I`. -/
theorem IsPrimitiveOn.continuousOn {F f : ℝ → ℝ} {I : Set ℝ} (hF : IsPrimitiveOn F f I) :
    ContinuousOn F I :=
  fun x hx ↦ (hF x hx).continuousWithinAt

/-- At any interior point `x ∈ interior I`, a primitive `F` of `f` on `I` has two-sided derivative
`f x`. -/
theorem IsPrimitiveOn.hasDerivAt_interior {F f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hF : IsPrimitiveOn F f I) (hx : x ∈ interior I) :
    HasDerivAt F (f x) x :=
  (hF x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)

/-- Every real function continuous on a closed interval `[a, b]` admits a primitive on `[a, b]`. -/
theorem hasPrimitiveOn_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    HasPrimitiveOn f (Icc a b) := by
  obtain ⟨F, -, hdF, -⟩ := TauCeti.intervalIntegral.exists_continuous_primitive_Icc hf
  exact ⟨F, fun x hx ↦ (hdF x hx).hasDerivWithinAt⟩

/-- Chain rule for composing a primitive `F` of `f` on `I` with a map `φ` mapping `(α, β)` into `I`
and differentiable on `(α, β)`. Even if `φ t` hits a boundary point of `I`, the within-set
derivative of `F` along `I` combines with `MapsTo φ (Ioo α β) I` to yield a two-sided derivative at
every `t ∈ (α, β)`. -/
theorem IsPrimitiveOn.hasDerivAt_comp {F f φ φ' : ℝ → ℝ} {I : Set ℝ} {α β : ℝ}
    (hF : IsPrimitiveOn F f I) (hmap : MapsTo φ (Ioo α β) I)
    (hφ : ∀ t ∈ Ioo α β, HasDerivAt φ (φ' t) t) :
    ∀ t ∈ Ioo α β, HasDerivAt (F ∘ φ) (f (φ t) * φ' t) t :=
  fun t ht ↦ ((hF (φ t) (hmap ht)).comp t (hφ t ht).hasDerivWithinAt hmap).hasDerivAt
    (Ioo_mem_nhds ht.1 ht.2)

/-! ### Lower Darboux Sums, Partition Norm, and Lebesgue's Continuity Criterion -/

/-- The lower Darboux sum $s(f, \mathcal{P}) = \sum_{i=1}^n m_i (x_i - x_{i-1})$ of `f : ℝ → ℝ`
over a partition `pts : Fin (n + 1) → ℝ`, where $m_i = \inf \{f(x) : x \in [x_{i-1}, x_i]\}$. -/
noncomputable def lowerDarbouxSum (f : ℝ → ℝ) {n : ℕ} (pts : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, sInf (f '' Icc (pts i.castSucc) (pts i.succ)) * (pts i.succ - pts i.castSucc)

theorem lowerDarbouxSum_def (f : ℝ → ℝ) {n : ℕ} (pts : Fin (n + 1) → ℝ) :
    lowerDarbouxSum f pts =
      ∑ i : Fin n,
        sInf (f '' Icc (pts i.castSucc) (pts i.succ)) * (pts i.succ - pts i.castSucc) := (rfl)

/-- The mesh norm $|\mathcal{P}| = \max_{1 \le i \le n} (x_i - x_{i-1})$ of a nonempty partition
`pts : Fin (n + 1) → ℝ` (`1 ≤ n`). -/
noncomputable def partitionNorm {n : ℕ} (hn : 1 ≤ n) (pts : Fin (n + 1) → ℝ) : ℝ :=
  Finset.sup' Finset.univ
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    (fun i : Fin n ↦ pts i.succ - pts i.castSucc)

theorem partitionNorm_def {n : ℕ} (hn : 1 ≤ n) (pts : Fin (n + 1) → ℝ) :
    partitionNorm hn pts =
      Finset.sup' Finset.univ
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ pts i.succ - pts i.castSucc) := (rfl)

/-- Each subinterval length `pts i.succ - pts i.castSucc` is bounded above by `partitionNorm`. -/
theorem sub_le_partitionNorm {n : ℕ} (hn : 1 ≤ n) (pts : Fin (n + 1) → ℝ) (i : Fin n) :
    pts i.succ - pts i.castSucc ≤ partitionNorm hn pts :=
  Finset.le_sup' (fun j : Fin n ↦ pts j.succ - pts j.castSucc) (Finset.mem_univ i)

/-- Every lower Darboux sum of a Riemann integrable function on `[a, b]` (`a ≤ b`) is bounded above
by the Riemann integral `∫ x in a..b, f x`. -/
theorem lowerDarbouxSum_le_integral {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : IsRiemannIntegrableOn f a b) {n : ℕ} {pts : Fin (n + 1) → ℝ}
    (hmono : Monotone pts) (h0 : pts 0 = a) (hlast : pts (Fin.last n) = b) :
    lowerDarbouxSum f pts ≤ ∫ x in a..b, f x := by
  have hsum_int :
      ∑ i : Fin n, ∫ x in pts i.castSucc..pts i.succ, f x = ∫ x in a..b, f x := by
    rw [← h0, ← hlast]
    have htel : ∀ (m : ℕ) (hm : m ≤ n),
        ∑ i : Fin m, ∫ x in pts ⟨i.1, by omega⟩..pts ⟨i.1 + 1, by omega⟩, f x =
          ∫ x in pts 0..pts ⟨m, Nat.lt_succ_of_le hm⟩, f x := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        refine (congr_arg₂ (· + ·) (ih (Nat.le_of_succ_le hm)) rfl).trans ?_
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hf.mono (h0 ▸ hmono (Fin.zero_le _)) (hlast ▸ hmono (Fin.le_last _))).intervalIntegrable
            (hmono (Fin.zero_le _)))
          ((hf.mono (h0 ▸ hmono (Fin.zero_le _)) (hlast ▸ hmono (Fin.le_last _))).intervalIntegrable
            (hmono (Fin.mk_le_mk.mpr (Nat.le_succ m))))
    exact htel n le_rfl
  rw [lowerDarbouxSum, ← hsum_int]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : pts i.castSucc ≤ pts i.succ := hmono i.castSucc_le_succ
  rcases hle.eq_or_lt with heq | hlt
  · simp [heq]
  · have hfi : IsRiemannIntegrableOn f (pts i.castSucc) (pts i.succ) :=
      hf.mono (h0 ▸ hmono (Fin.zero_le _)) (hlast ▸ hmono (Fin.le_last _))
    obtain ⟨C, _, hC⟩ := hfi.exists_bound_Icc hlt
    have hbdd : BddBelow (f '' Icc (pts i.castSucc) (pts i.succ)) :=
      ⟨-C, by rintro _ ⟨x, hx, rfl⟩; linarith [neg_abs_le (f x), hC x hx]⟩
    have hconst_int :
        sInf (f '' Icc (pts i.castSucc) (pts i.succ)) * (pts i.succ - pts i.castSucc) =
          ∫ _ in pts i.castSucc..pts i.succ, sInf (f '' Icc (pts i.castSucc) (pts i.succ)) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst_int]
    exact intervalIntegral.integral_mono_on hlt.le
      intervalIntegrable_const (hfi.intervalIntegrable hlt.le) fun x hx ↦
        csInf_le hbdd ⟨x, hx, rfl⟩

private noncomputable def retagBoxPartition {ι : Type*} {I : Box ι} (π₀ : TaggedPrepartition I)
    (u : Box ι → (ι → ℝ)) (hu : ∀ J ∈ π₀, u J ∈ Box.Icc J) : TaggedPrepartition I := by
  classical
  exact ⟨π₀.toPrepartition, fun J ↦ if J ∈ π₀ then u J else I.upper, fun J ↦ by
    split_ifs with hJ
    · exact Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hu J hJ)
    · exact I.upper_mem_Icc⟩

private lemma retagBoxPartition_memBaseSet {ι : Type*} [Fintype ι] {I : Box ι} {δ : ℝ} (hδ : 0 < δ)
    {r₀ : (ι → ℝ) → Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : TaggedPrepartition I} (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {u : Box ι → (ι → ℝ)} (hu : ∀ J ∈ π₀, u J ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I 0 r₀ (retagBoxPartition π₀ u hu) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ π₀ := hJ
    simp only [retagBoxPartition, ite_eq_left hmem, Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (u J) (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ (hu J hJ))
    linarith [dist_triangle_right z (u J) (π₀.tag J)]
  · have hmem : J ∈ π₀ := hJ
    simp only [retagBoxPartition, ite_eq_left hmem]
    exact hu J hJ

private lemma exists_darboux_box_osc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ π₀ : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox a b hab), π₀.IsPartition ∧
      ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) *
        (sSup (f '' Icc (J.lower 0) (J.upper 0)) -
          sInf (f '' Icc (J.lower 0) (J.upper 0))) ≤ ε := by
  classical
  obtain ⟨Y, hY⟩ := hf hab
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hY (ε / 4) (by linarith)
  set δ : ℝ := (r 0 0 : ℝ); have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hba : 0 < b - a := sub_pos.mpr hab
  set η : ℝ := ε / (4 * (b - a)); have hη : 0 < η := div_pos hε (by positivity)
  let m (J : Box (Fin 1)) : ℝ := sInf (f '' Icc (J.lower 0) (J.upper 0))
  let M (J : Box (Fin 1)) : ℝ := sSup (f '' Icc (J.lower 0) (J.upper 0))
  have hJ_ne (J : Box (Fin 1)) : (f '' Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨f (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have h_pick_hi (J : Box (Fin 1)) : ∃ u ∈ Box.Icc J, J ∈ π₀ → M J - η < f (u 0) := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ_ne J) (sub_lt_self (M J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  have h_pick_lo (J : Box (Fin 1)) : ∃ v ∈ Box.Icc J, J ∈ π₀ → f (v 0) < m J + η := by
    by_cases hJ : J ∈ π₀
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (hJ_ne J) (lt_add_of_pos_right (m J) hη)
      exact ⟨fun _ ↦ x, ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩, fun _ ↦ hlt⟩
    · exact ⟨J.upper, J.upper_mem_Icc, fun h ↦ absurd h hJ⟩
  choose u hu_Icc hu_lt using h_pick_hi; choose v hv_Icc hv_lt using h_pick_lo
  let πHi := retagBoxPartition π₀ u fun J _ ↦ hu_Icc J
  let πLo := retagBoxPartition π₀ v fun J _ ↦ hv_Icc J
  have hVolJ (J : Box (Fin 1)) :
      (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) = J.upper 0 - J.lower 0 := by
    rw [measureReal_def, J.volume_apply', Fin.prod_univ_one]
  have hSumVol : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) = b - a := by
    calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) :=
          Finset.sum_congr rfl fun J _ ↦ (hVolJ J).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) := by
          rw [← π₀.toPrepartition.measure_iUnion_toReal volume, hπ₀p.iUnion_eq]
      _ = b - a := by rw [hVolJ I]; simp [I]
  have hDist : integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi -
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo ≤ ε / 2 := by
    have h1 := hr 0 πHi (retagBoxPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have h2 := hr 0 πLo (retagBoxPartition_memBaseSet hδ hr₀_eq hπ₀_base.isSubordinate _) hπ₀p
    have htri := dist_triangle_right (integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi)
      (integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo) Y
    rw [Real.dist_eq] at htri
    linarith [le_abs_self (integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi -
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo)]
  have hDiffEq : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) =
      integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πHi -
        integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume πLo := by
    simp only [integralSum, πHi, πLo, retagBoxPartition, BoxAdditiveMap.volume,
      BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hmem : J ∈ π₀ := hJ; simp only [hVolJ J, ite_eq_left hmem]
  refine ⟨π₀, hπ₀p, ?_⟩
  calc ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (M J - m J)
      ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0) + 2 * η) :=
        Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
          (by linarith [hu_lt J hJ, hv_lt J hJ]) (sub_nonneg.mpr (J.lower_lt_upper 0).le)
    _ = ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (f (u J 0) - f (v J 0)) +
          (∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0)) * (2 * η) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ε / 2 + (b - a) * (2 * η) := by rw [hDiffEq, hSumVol]; linarith
    _ = ε := by dsimp only [η]; field_simp [hba.ne']; ring

/-- For any sequence of partitions of `[a, b]` (`a < b`) whose mesh norm converges to `0`, the
lower Darboux sums of a Riemann integrable function `f` on `[a, b]` converge to
`∫ x in a..b, f x`. -/
theorem tendsto_lowerDarbouxSum_of_isRiemannIntegrableOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    {pts : ∀ k, Fin (n k + 1) → ℝ} (hmono : ∀ k, Monotone (pts k))
    (h0 : ∀ k, pts k 0 = a) (hlast : ∀ k, pts k (Fin.last (n k)) = b)
    (hmesh : Tendsto (fun k ↦ partitionNorm (hn k) (pts k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ lowerDarbouxSum f (pts k)) atTop (𝓝 (∫ x in a..b, f x)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound_Icc hab
  obtain ⟨π₀, hπ₀p, hSumOsc⟩ := exists_darboux_box_osc hab hf (half_pos hε)
  let I := TauCeti.BoxIntegral.intervalBox a b hab
  let mJ (J : Box (Fin 1)) : ℝ := sInf (f '' Icc (J.lower 0) (J.upper 0))
  let MJ (J : Box (Fin 1)) : ℝ := sSup (f '' Icc (J.lower 0) (J.upper 0))
  have hJ_sub (J : Box (Fin 1)) (hJ : J ∈ π₀) : Icc (J.lower 0) (J.upper 0) ⊆ Icc a b :=
    fun _ hx ↦ TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ)
      ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩)
  have hJ_ne (J : Box (Fin 1)) : (f '' Icc (J.lower 0) (J.upper 0)).Nonempty :=
    ⟨f (J.upper 0), J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩
  have hJ_bddBelow (J : Box (Fin 1)) (hJ : J ∈ π₀) :
      BddBelow (f '' Icc (J.lower 0) (J.upper 0)) :=
    ⟨-C, by rintro _ ⟨x, hx, rfl⟩; linarith [neg_abs_le (f x), hC x (hJ_sub J hJ hx)]⟩
  have hJ_bddAbove (J : Box (Fin 1)) (hJ : J ∈ π₀) :
      BddAbove (f '' Icc (J.lower 0) (J.upper 0)) :=
    ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hC x (hJ_sub J hJ hx))⟩
  have hJ_bound (J : Box (Fin 1)) (hJ : J ∈ π₀) : |mJ J| ≤ C := by
    have hmem : J ∈ π₀ := hJ
    refine abs_le.mpr ⟨le_csInf (hJ_ne J) ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; linarith [neg_abs_le (f x), hC x (hJ_sub J hmem hx)]
    · exact (csInf_le (hJ_bddBelow J hmem)
          ⟨J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩).trans
        ((le_abs_self _).trans (hC _ (hJ_sub J hmem ⟨(J.lower_lt_upper 0).le, le_rfl⟩)))
  have hBoxes_eq :
      ∑ J ∈ π₀.boxes, ∫ x in J.lower 0..J.upper 0, f x = ∫ x in a..b, f x := by
    rw [Finset.sum_congr rfl fun J _ ↦ intervalIntegral.integral_of_le (J.lower_lt_upper 0).le]
    have hmeas : ∀ J ∈ π₀.boxes, MeasurableSet (Ioc (J.lower 0) (J.upper 0)) :=
      fun _ _ ↦ measurableSet_Ioc
    have hdisj : (π₀.boxes : Set (Box (Fin 1))).PairwiseDisjoint
        (fun J ↦ Ioc (J.lower 0) (J.upper 0)) := by
      intro J₁ hJ₁ J₂ hJ₂ hne
      change Disjoint (Ioc (J₁.lower 0) (J₁.upper 0)) (Ioc (J₂.lower 0) (J₂.upper 0))
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ₁ hJ₂ hne)
        ((Box.mem_def _).mpr fun i ↦ Fin.eq_zero i ▸ hx₁)
        ((Box.mem_def _).mpr fun i ↦ Fin.eq_zero i ▸ hx₂)
    have hunion : ⋃ J ∈ π₀.boxes, Ioc (J.lower 0) (J.upper 0) = Ioc a b := by
      ext x
      have hx_iff : x ∈ Ioc a b ↔ (fun _ : Fin 1 ↦ x) ∈ (I : Set (Fin 1 → ℝ)) :=
        (TauCeti.BoxIntegral.mem_intervalBox (x := fun _ : Fin 1 ↦ x)).symm
      rw [hx_iff, ← hπ₀p.iUnion_eq, Prepartition.mem_iUnion]
      simp only [Set.mem_iUnion, exists_prop, Box.mem_def, Fin.forall_fin_one, Set.mem_Ioc]
      rfl
    rw [← integral_biUnion_finset π₀.boxes hmeas hdisj
      (fun J hJ ↦ (hf.mono (hJ_sub J hJ ⟨le_rfl, (J.lower_lt_upper 0).le⟩).1
        (hJ_sub J hJ ⟨(J.lower_lt_upper 0).le, le_rfl⟩).2).integrableOn_Ioc), hunion,
      intervalIntegral.integral_of_le hab.le]
  have hLowerBoxes :
      (∫ x in a..b, f x) - ε / 2 ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * mJ J := by
    have hUp : ∫ x in a..b, f x ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * MJ J := by
      rw [← hBoxes_eq]
      refine Finset.sum_le_sum fun J hJ ↦ ?_
      have hmem : J ∈ π₀ := hJ
      have hle : J.lower 0 ≤ J.upper 0 := (J.lower_lt_upper 0).le
      have hconst : (J.upper 0 - J.lower 0) * MJ J = ∫ _ in J.lower 0..J.upper 0, MJ J := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      exact intervalIntegral.integral_mono_on hle
        ((hf.mono (hJ_sub J hmem ⟨le_rfl, hle⟩).1
          (hJ_sub J hmem ⟨hle, le_rfl⟩).2).intervalIntegrable hle)
        intervalIntegrable_const fun x hx ↦ le_csSup (hJ_bddAbove J hmem) ⟨x, hx, rfl⟩
    have hDiff : ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * MJ J -
        ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * mJ J ≤ ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      exact hSumOsc
    have hSub : (∫ x in a..b, f x) - ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * mJ J ≤ ε / 2 :=
      (sub_le_sub_right hUp _).trans hDiff
    linarith
  let S_end : Finset ℝ := π₀.boxes.biUnion fun J ↦ {J.lower 0, J.upper 0}
  let δ : ℝ := (ε / 4) / ((2 * C + 1) * ((S_end.card : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hmesh δ hδ_pos
  refine ⟨N₀, fun k hk ↦ ?_⟩
  have hnorm_lt : partitionNorm (hn k) (pts k) < δ := by
    let i₀ : Fin (n k) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hn k)⟩
    have h0' : 0 ≤ partitionNorm (hn k) (pts k) :=
      le_trans (sub_nonneg.mpr ((hmono k) i₀.castSucc_le_succ))
        (sub_le_partitionNorm (hn k) (pts k) i₀)
    simpa [Real.dist_eq, abs_of_nonneg h0'] using hN₀ k hk
  have hUpBound : lowerDarbouxSum f (pts k) ≤ ∫ x in a..b, f x :=
    lowerDarbouxSum_le_integral hab.le hf (hmono k) (h0 k) (hlast k)
  let bad : Finset (Fin (n k)) :=
    Finset.univ.filter fun i ↦ ∃ e ∈ S_end, e ∈ Ioo (pts k i.castSucc) (pts k i.succ)
  have hbad_card : bad.card ≤ S_end.card := by
    have hex : ∀ i ∈ bad, ∃ e ∈ S_end, e ∈ Ioo (pts k i.castSucc) (pts k i.succ) :=
      fun i hi ↦ (Finset.mem_filter.mp hi).2
    choose e heS heIoo using hex
    refine Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ bad then e i hi else a)
      (fun i hi ↦ by
        have hi' : i ∈ bad := Finset.mem_coe.mp hi
        dsimp only
        rw [dite_eq_left hi']
        exact heS i hi') ?_
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ ∈ bad := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ bad := Finset.mem_coe.mp hi₂
    dsimp only at heq
    rw [dite_eq_left hi₁', dite_eq_left hi₂'] at heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : pts k i₁.succ ≤ pts k i₂.castSucc :=
        (hmono k) (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
      have h2' := heq ▸ (heIoo i₂ hi₂').1
      linarith [(heIoo i₁ hi₁').2]
    · have hle : pts k i₂.succ ≤ pts k i₁.castSucc :=
        (hmono k) (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
      have h1' := heq ▸ (heIoo i₁ hi₁').1
      linarith [(heIoo i₂ hi₂').2]
  have hx_iUnion {x : ℝ} (hx : x ∈ Ioc a b) :
      (fun _ : Fin 1 ↦ x) ∈ π₀.toPrepartition.iUnion := by
    change (fun _ : Fin 1 ↦ x) ∈ (π₀.toPrepartition.iUnion : Set (Fin 1 → ℝ))
    rw [hπ₀p.iUnion_eq]
    exact (TauCeti.BoxIntegral.mem_intervalBox (x := fun _ : Fin 1 ↦ x)).mpr hx
  let idxOf (x : ℝ) : Box (Fin 1) :=
    if hx : x ∈ Ioc a b then ((Prepartition.mem_iUnion _).mp (hx_iUnion hx)).choose else I
  have hidxOf_mem {x : ℝ} (hx : x ∈ Ioc a b) :
      idxOf x ∈ π₀.boxes ∧ x ∈ Ioc ((idxOf x).lower 0) ((idxOf x).upper 0) := by
    have hspec := ((Prepartition.mem_iUnion _).mp (hx_iUnion hx)).choose_spec
    simp only [idxOf, dite_eq_left hx]
    exact ⟨hspec.1, ⟨((Box.mem_def _).mp hspec.2 0).1, ((Box.mem_def _).mp hspec.2 0).2⟩⟩
  have hLenDecomp (J : Box (Fin 1)) (hJ : J ∈ π₀.boxes) :
      J.upper 0 - J.lower 0 =
        ∑ i : Fin (n k),
          max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 := by
    have hJ_le : J.lower 0 ≤ J.upper 0 := (J.lower_lt_upper 0).le
    have hJ_ab := hJ_sub J hJ ⟨le_rfl, hJ_le⟩
    have hJ_ab' := hJ_sub J hJ ⟨hJ_le, le_rfl⟩
    let g : ℝ → ℝ := fun x ↦ min (J.upper 0) (max (J.lower 0) x)
    have hg_term (i : Fin (n k)) :
        g (pts k i.succ) - g (pts k i.castSucc) =
          max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 := by
      have hle : pts k i.castSucc ≤ pts k i.succ := (hmono k) i.castSucc_le_succ
      dsimp only [g]
      by_cases h1 : pts k i.succ ≤ J.lower 0
      · have h0 : pts k i.castSucc ≤ J.lower 0 := hle.trans h1
        rw [max_eq_left h1, max_eq_left h0, min_eq_right hJ_le, sub_self, eq_comm, max_eq_right]
        linarith [min_le_right (J.upper 0) (pts k i.succ),
          le_max_left (J.lower 0) (pts k i.castSucc)]
      · push Not at h1
        by_cases h2 : J.upper 0 ≤ pts k i.castSucc
        · have h3 : J.upper 0 ≤ pts k i.succ := h2.trans hle
          rw [max_eq_right (hJ_le.trans h2), max_eq_right (hJ_le.trans h3),
            min_eq_left h2, min_eq_left h3, sub_self, eq_comm, max_eq_right]
          linarith [min_le_left (J.upper 0) (pts k i.succ),
            le_max_right (J.lower 0) (pts k i.castSucc)]
        · push Not at h2
          rw [min_eq_right (max_le hJ_le h2.le),
            eq_comm, max_eq_left (sub_nonneg.mpr (max_le (le_min hJ_le h1.le) (le_min h2.le hle))),
            max_eq_right h1.le]
    simp_rw [← hg_term]
    have htel : ∀ (m : ℕ) (hm : m ≤ n k),
        ∑ i : Fin m, (g (pts k ⟨i.1 + 1, by omega⟩) - g (pts k ⟨i.1, by omega⟩)) =
        g (pts k ⟨m, by omega⟩) - g (pts k 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        refine (congr_arg₂ (· + ·) (ih (Nat.le_of_succ_le hm)) rfl).trans ?_
        simp [Fin.last]
    have htel_n : ∑ i : Fin (n k), (g (pts k i.succ) - g (pts k i.castSucc)) =
        g (pts k (Fin.last (n k))) - g (pts k 0) := htel (n k) le_rfl
    rw [htel_n, h0 k, hlast k]
    dsimp only [g]
    rw [max_eq_left hJ_ab.1, min_eq_right hJ_le, max_eq_right (hJ_le.trans hJ_ab'.2),
      min_eq_left hJ_ab'.2]
  have hPieceBound (i : Fin (n k)) (hi : i ∉ bad) :
      ∑ J ∈ π₀.boxes,
          max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 * mJ J ≤
        sInf (f '' Icc (pts k i.castSucc) (pts k i.succ)) * (pts k i.succ - pts k i.castSucc) := by
    have hle : pts k i.castSucc ≤ pts k i.succ := (hmono k) i.castSucc_le_succ
    rcases hle.eq_or_lt with heq | hlt
    · have hzero : ∀ J ∈ π₀.boxes,
          max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.succ)) 0 = 0 := by
        intro J _
        rw [max_eq_right]
        linarith [min_le_right (J.upper 0) (pts k i.succ), le_max_right (J.lower 0) (pts k i.succ)]
      simp only [heq, sub_self, mul_zero]
      exact (Finset.sum_eq_zero fun J hJ ↦ by rw [hzero J hJ, zero_mul]).le
    · let mid : ℝ := (pts k i.castSucc + pts k i.succ) / 2
      have hmid_Ioo : mid ∈ Ioo (pts k i.castSucc) (pts k i.succ) := by
        dsimp only [mid]
        exact ⟨by linarith, by linarith⟩
      have ha_le : a ≤ pts k i.castSucc := h0 k ▸ (hmono k) (Fin.zero_le _)
      have hb_ge : pts k i.succ ≤ b := hlast k ▸ (hmono k) (Fin.le_last _)
      have hmid_Ioc : mid ∈ Ioc a b := ⟨by linarith [hmid_Ioo.1], by linarith [hmid_Ioo.2]⟩
      set J₀ := idxOf mid
      obtain ⟨hJ₀_mem, hmid_J₀⟩ := hidxOf_mem hmid_Ioc
      have hJ₀_mem' : J₀ ∈ π₀ := hJ₀_mem
      have hnot_bad : ¬ ∃ e ∈ S_end, e ∈ Ioo (pts k i.castSucc) (pts k i.succ) := by
        simpa [bad] using hi
      have hJ₀_lo : J₀.lower 0 ≤ pts k i.castSucc := by
        by_contra hgt
        push Not at hgt
        refine hnot_bad ⟨J₀.lower 0, ?_, hgt, hmid_J₀.1.trans hmid_Ioo.2⟩
        exact Finset.mem_biUnion.mpr ⟨J₀, hJ₀_mem, by simp⟩
      have hJ₀_hi : pts k i.succ ≤ J₀.upper 0 := by
        by_contra hlt'
        push Not at hlt'
        refine hnot_bad ⟨J₀.upper 0, ?_, hmid_Ioo.1.trans_le hmid_J₀.2, hlt'⟩
        exact Finset.mem_biUnion.mpr ⟨J₀, hJ₀_mem, by simp⟩
      have hother (J : Box (Fin 1)) (hJ : J ∈ π₀.boxes) (hne : J ≠ J₀) :
          max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 = 0 := by
        rw [max_eq_right]
        by_contra hpos
        push Not at hpos
        have hpos' : max (J.lower 0) (pts k i.castSucc) < min (J.upper 0) (pts k i.succ) :=
          sub_pos.mp hpos
        have h1 : pts k i.castSucc < J.upper 0 :=
          (le_max_right _ _).trans_lt (hpos'.trans_le (min_le_left _ _))
        have h2 : J.lower 0 < pts k i.succ :=
          (le_max_left _ _).trans_lt (hpos'.trans_le (min_le_right _ _))
        have hdisj := π₀.pairwiseDisjoint hJ hJ₀_mem hne
        have hex_pt : ∃ z,
            z ∈ Ioc (J.lower 0) (J.upper 0) ∩ Ioo (pts k i.castSucc) (pts k i.succ) := by
          refine ⟨(max (J.lower 0) (pts k i.castSucc) + min (J.upper 0) (pts k i.succ)) / 2,
            ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · linarith [le_max_left (J.lower 0) (pts k i.castSucc),
              lt_min (J.lower_lt_upper 0) h2]
          · linarith [max_lt h1 (J.lower_lt_upper 0),
              min_le_left (J.upper 0) (pts k i.succ)]
          · linarith [le_max_right (J.lower 0) (pts k i.castSucc),
              lt_min h1 hlt]
          · linarith [max_lt h2 hlt, min_le_right (J.upper 0) (pts k i.succ)]
        obtain ⟨z, hzJ, hzi⟩ := hex_pt
        have hzJ₀ : z ∈ Ioc (J₀.lower 0) (J₀.upper 0) :=
          ⟨hJ₀_lo.trans_lt hzi.1, hzi.2.le.trans hJ₀_hi⟩
        exact Set.disjoint_left.mp hdisj
          ((Box.mem_def _).mpr fun i ↦ Fin.eq_zero i ▸ hzJ)
          ((Box.mem_def _).mpr fun i ↦ Fin.eq_zero i ▸ hzJ₀)
      rw [Finset.sum_eq_single J₀ (fun J hJ hne ↦ by rw [hother J hJ hne, zero_mul])
        (fun h ↦ absurd hJ₀_mem h)]
      rw [min_eq_right hJ₀_hi, max_eq_right hJ₀_lo, max_eq_left (sub_nonneg.mpr hlt.le), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hlt.le)
      refine csInf_le_csInf (hJ_bddBelow J₀ hJ₀_mem')
        ⟨f (pts k i.succ), pts k i.succ, ⟨hle, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hJ₀_lo.trans hx.1, hx.2.trans hJ₀_hi⟩, rfl⟩
  have hLowBound : (∫ x in a..b, f x) - ε < lowerDarbouxSum f (pts k) := by
    have hboxes_split :
        ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * mJ J =
          ∑ i : Fin (n k), ∑ J ∈ π₀.boxes,
            max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 * mJ J := by
      rw [Finset.sum_congr rfl fun J hJ ↦ by rw [hLenDecomp J hJ, Finset.sum_mul]]
      exact Finset.sum_comm
    have hsplit_boxes := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (n k) ↦ ∃ e ∈ S_end, e ∈ Ioo (pts k i.castSucc) (pts k i.succ))
      (fun i : Fin (n k) ↦ ∑ J ∈ π₀.boxes,
        max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 * mJ J)).symm
    have hsplit_darboux := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (n k) ↦ ∃ e ∈ S_end, e ∈ Ioo (pts k i.castSucc) (pts k i.succ))
      (fun i : Fin (n k) ↦
        sInf (f '' Icc (pts k i.castSucc) (pts k i.succ)) * (pts k i.succ - pts k i.castSucc))).symm
    have hgood :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n k) ↦
            ¬ ∃ e ∈ S_end, e ∈ Ioo (pts k i.castSucc) (pts k i.succ)),
          ∑ J ∈ π₀.boxes,
            max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 * mJ J ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n k) ↦
            ¬ ∃ e ∈ S_end, e ∈ Ioo (pts k i.castSucc) (pts k i.succ)),
          sInf (f '' Icc (pts k i.castSucc) (pts k i.succ)) * (pts k i.succ - pts k i.castSucc) :=
      Finset.sum_le_sum fun i hi ↦ hPieceBound i (by simpa [bad] using hi)
    have hbad_diff :
        ∑ i ∈ bad, (∑ J ∈ π₀.boxes,
          max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 * mJ J -
          sInf (f '' Icc (pts k i.castSucc) (pts k i.succ)) * (pts k i.succ - pts k i.castSucc)) <
        ε / 2 := by
      have hterm_le : ∀ i ∈ bad,
          (∑ J ∈ π₀.boxes,
            max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 * mJ J -
            sInf (f '' Icc (pts k i.castSucc) (pts k i.succ)) * (pts k i.succ - pts k i.castSucc)) ≤
          (2 * C + 1) * δ := by
        intro i _
        have hlen_i : pts k i.succ - pts k i.castSucc ≤ δ :=
          (sub_le_partitionNorm (hn k) (pts k) i).trans hnorm_lt.le
        have hlen_nn : 0 ≤ pts k i.succ - pts k i.castSucc :=
          sub_nonneg.mpr ((hmono k) i.castSucc_le_succ)
        have h1 : ∑ J ∈ π₀.boxes,
            max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 * mJ J ≤
            C * (pts k i.succ - pts k i.castSucc) := by
          calc ∑ J ∈ π₀.boxes,
                max (min (J.upper 0) (pts k i.succ) -
                  max (J.lower 0) (pts k i.castSucc)) 0 * mJ J
              ≤ ∑ J ∈ π₀.boxes,
                  max (min (J.upper 0) (pts k i.succ) -
                    max (J.lower 0) (pts k i.castSucc)) 0 * C := by
                refine Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
                  ((le_abs_self _).trans (hJ_bound J hJ)) (le_max_right _ _)
            _ = (∑ J ∈ π₀.boxes,
                  max (min (J.upper 0) (pts k i.succ) -
                    max (J.lower 0) (pts k i.castSucc)) 0) * C := by
                rw [← Finset.sum_mul]
            _ ≤ (pts k i.succ - pts k i.castSucc) * C := by
                refine mul_le_mul_of_nonneg_right ?_ hC0
                have hsum_eq : ∑ J ∈ π₀.boxes,
                    max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 =
                    pts k i.succ - pts k i.castSucc := by
                  have ha_i : a ≤ pts k i.castSucc := h0 k ▸ (hmono k) (Fin.zero_le _)
                  have hb_i : pts k i.succ ≤ b := hlast k ▸ (hmono k) (Fin.le_last _)
                  have hlen_J (J : Box (Fin 1)) :
                      max (min (J.upper 0) (pts k i.succ) - max (J.lower 0) (pts k i.castSucc)) 0 =
                        (volume : Measure ℝ).real
                          (Ioc (J.lower 0) (J.upper 0) ∩
                            Ioc (pts k i.castSucc) (pts k i.succ)) := by
                    rw [Set.Ioc_inter_Ioc, measureReal_def, Real.volume_Ioc,
                      ENNReal.toReal_ofReal']
                  simp_rw [hlen_J]
                  have hmeas : ∀ J ∈ π₀.boxes, MeasurableSet (Ioc (J.lower 0) (J.upper 0)) :=
                    fun _ _ ↦ measurableSet_Ioc
                  have hdisj : (π₀.boxes : Set (Box (Fin 1))).PairwiseDisjoint
                      (fun J ↦ Ioc (J.lower 0) (J.upper 0)) := by
                    intro J₁ hJ₁ J₂ hJ₂ hne
                    change Disjoint (Ioc (J₁.lower 0) (J₁.upper 0)) (Ioc (J₂.lower 0) (J₂.upper 0))
                    rw [Set.disjoint_left]
                    intro x hx₁ hx₂
                    exact Set.disjoint_left.mp (π₀.pairwiseDisjoint hJ₁ hJ₂ hne)
                      ((Box.mem_def _).mpr fun i ↦ Fin.eq_zero i ▸ hx₁)
                      ((Box.mem_def _).mpr fun i ↦ Fin.eq_zero i ▸ hx₂)
                  have hunion : ⋃ J ∈ π₀.boxes, Ioc (J.lower 0) (J.upper 0) = Ioc a b := by
                    ext x
                    have hx_iff : x ∈ Ioc a b ↔ (fun _ : Fin 1 ↦ x) ∈ (I : Set (Fin 1 → ℝ)) :=
                      (TauCeti.BoxIntegral.mem_intervalBox (x := fun _ : Fin 1 ↦ x)).symm
                    rw [hx_iff, ← hπ₀p.iUnion_eq, Prepartition.mem_iUnion]
                    simp only [Set.mem_iUnion, exists_prop, Box.mem_def, Fin.forall_fin_one,
                      Set.mem_Ioc]
                    rfl
                  have hfin : ∀ J ∈ π₀.boxes,
                      volume (Ioc (J.lower 0) (J.upper 0) ∩
                        Ioc (pts k i.castSucc) (pts k i.succ)) ≠ ⊤ :=
                    fun J _ ↦ ne_top_of_le_ne_top
                      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
                      (measure_mono inter_subset_right)
                  have hunion_inter :
                      (⋃ J ∈ π₀.boxes,
                        (Ioc (J.lower 0) (J.upper 0) ∩ Ioc (pts k i.castSucc) (pts k i.succ))) =
                      (⋃ J ∈ π₀.boxes, Ioc (J.lower 0) (J.upper 0)) ∩
                        Ioc (pts k i.castSucc) (pts k i.succ) := by
                    ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff]; tauto
                  rw [← measureReal_biUnion_finset (hdisj.mono fun _ ↦ inter_subset_left)
                      (fun J hJ ↦ (hmeas J hJ).inter measurableSet_Ioc) hfin,
                    hunion_inter, hunion,
                    inter_eq_right.mpr (Ioc_subset_Ioc ha_i hb_i),
                    measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hlen_nn]
                exact hsum_eq.le
            _ = C * (pts k i.succ - pts k i.castSucc) := mul_comm _ _
        have h2 : -C * (pts k i.succ - pts k i.castSucc) ≤
            sInf (f '' Icc (pts k i.castSucc) (pts k i.succ)) *
              (pts k i.succ - pts k i.castSucc) := by
          refine mul_le_mul_of_nonneg_right ?_ hlen_nn
          have hsub_ab : Icc (pts k i.castSucc) (pts k i.succ) ⊆ Icc a b :=
            Icc_subset_Icc (h0 k ▸ (hmono k) (Fin.zero_le _)) (hlast k ▸ (hmono k) (Fin.le_last _))
          refine le_csInf
            ⟨f (pts k i.succ), pts k i.succ, ⟨(hmono k) i.castSucc_le_succ, le_rfl⟩, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          linarith [neg_abs_le (f x), hC x (hsub_ab hx)]
        nlinarith
      calc ∑ i ∈ bad, _
          ≤ ∑ _ ∈ bad, (2 * C + 1) * δ := Finset.sum_le_sum hterm_le
        _ = (bad.card : ℝ) * ((2 * C + 1) * δ) := by simp
        _ ≤ (S_end.card : ℝ) * ((2 * C + 1) * δ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad_card) (by positivity)
        _ < ((S_end.card : ℝ) + 1) * ((2 * C + 1) * δ) := by
            have : 0 < (2 * C + 1) * δ := by positivity
            linarith
        _ = ε / 4 := by
            dsimp only [δ]
            have hne : (2 * C + 1) * ((S_end.card : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]
        _ < ε / 2 := by linarith
    rw [Finset.sum_sub_distrib] at hbad_diff
    rw [lowerDarbouxSum, hsplit_darboux]
    rw [hboxes_split, hsplit_boxes] at hLowerBoxes
    dsimp only [bad] at hbad_diff
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Lebesgue's criterion (necessity)**: every Riemann integrable function `f` on `[a, b]`
(`a < b`) is continuous almost everywhere on `(a, b)`. -/
theorem ae_continuousAt_Ioo_of_isRiemannIntegrableOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsRiemannIntegrableOn f a b) :
    ∀ᵐ x ∂volume, x ∈ Ioo a b → ContinuousAt f x := by
  classical
  have hnull_k : ∀ k : ℕ, 1 ≤ k →
      volume {x ∈ Ioo a b | ∀ δ > 0, ∃ y₁ ∈ Ioo (x - δ) (x + δ),
        ∃ y₂ ∈ Ioo (x - δ) (x + δ), 1 / (k : ℝ) < |f y₁ - f y₂|} = 0 := by
    intro k hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε : ℝ))
    have hm_pos : (0 : ℝ) < m := lt_trans (one_div_pos.mpr (NNReal.coe_pos.mpr hε)) hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hm_pos.ne')
    obtain ⟨π₀, hπ₀p, hSumOsc⟩ :=
      exists_darboux_box_osc hab hf (by positivity : (0 : ℝ) < 1 / ((k : ℝ) * (m : ℝ)))
    let mJ (J : Box (Fin 1)) : ℝ := sInf (f '' Icc (J.lower 0) (J.upper 0))
    let MJ (J : Box (Fin 1)) : ℝ := sSup (f '' Icc (J.lower 0) (J.upper 0))
    obtain ⟨C, _, hC⟩ := hf.exists_bound_Icc hab
    have hJ_sub (J : Box (Fin 1)) (hJ : J ∈ π₀) : Icc (J.lower 0) (J.upper 0) ⊆ Icc a b :=
      fun _ hx ↦ TauCeti.BoxIntegral.mem_Icc_intervalBox.mp (Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ)
        ⟨fun i ↦ Fin.eq_zero i ▸ hx.1, fun i ↦ Fin.eq_zero i ▸ hx.2⟩)
    have hJ_bddBelow (J : Box (Fin 1)) (hJ : J ∈ π₀) :
        BddBelow (f '' Icc (J.lower 0) (J.upper 0)) :=
      ⟨-C, by rintro _ ⟨x, hx, rfl⟩; linarith [neg_abs_le (f x), hC x (hJ_sub J hJ hx)]⟩
    have hJ_bddAbove (J : Box (Fin 1)) (hJ : J ∈ π₀) :
        BddAbove (f '' Icc (J.lower 0) (J.upper 0)) :=
      ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hC x (hJ_sub J hJ hx))⟩
    let S_end : Set ℝ := ↑(π₀.boxes.biUnion fun J ↦ {J.lower 0, J.upper 0})
    let B_bad : Finset (Box (Fin 1)) :=
      π₀.boxes.filter fun J ↦ 1 / (k : ℝ) ≤ MJ J - mJ J
    have hcov : {x ∈ Ioo a b | ∀ δ > 0, ∃ y₁ ∈ Ioo (x - δ) (x + δ),
        ∃ y₂ ∈ Ioo (x - δ) (x + δ), 1 / (k : ℝ) < |f y₁ - f y₂|} ⊆
        S_end ∪ ⋃ J ∈ B_bad, Ioo (J.lower 0) (J.upper 0) := by
      rintro x ⟨hxIoo, hosc⟩
      by_cases hxS : x ∈ S_end
      · exact Or.inl hxS
      · refine Or.inr ?_
        have hxIoc : x ∈ Ioc a b := ⟨hxIoo.1, hxIoo.2.le⟩
        have hxI : (fun _ : Fin 1 ↦ x) ∈ π₀.toPrepartition.iUnion :=
          hπ₀p.iUnion_eq.symm ▸
            ((TauCeti.BoxIntegral.mem_intervalBox (x := fun _ : Fin 1 ↦ x)).mpr hxIoc :
              (fun _ : Fin 1 ↦ x) ∈ (TauCeti.BoxIntegral.intervalBox a b hab : Set (Fin 1 → ℝ)))
        obtain ⟨J, hJ, hxJ⟩ := (Prepartition.mem_iUnion _).mp hxI
        have hxJ_Ioc : x ∈ Ioc (J.lower 0) (J.upper 0) :=
          ⟨((Box.mem_def _).mp hxJ 0).1, ((Box.mem_def _).mp hxJ 0).2⟩
        have hx_ne_hi : x ≠ J.upper 0 := fun heq ↦
          hxS (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨J, hJ, by simp [heq]⟩))
        have hxJ_Ioo : x ∈ Ioo (J.lower 0) (J.upper 0) :=
          ⟨hxJ_Ioc.1, lt_of_le_of_ne hxJ_Ioc.2 hx_ne_hi⟩
        have hnhds : Ioo (J.lower 0) (J.upper 0) ∈ 𝓝 x :=
          Ioo_mem_nhds hxJ_Ioo.1 hxJ_Ioo.2
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
        obtain ⟨y₁, hy₁, y₂, hy₂, hgt⟩ := hosc δ hδ_pos
        have hy₁_Icc : y₁ ∈ Icc (J.lower 0) (J.upper 0) :=
          Ioo_subset_Icc_self (hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩))
        have hy₂_Icc : y₂ ∈ Icc (J.lower 0) (J.upper 0) :=
          Ioo_subset_Icc_self (hδ_sub (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩))
        have hoscJ : 1 / (k : ℝ) ≤ MJ J - mJ J := by
          have h1 := le_csSup (hJ_bddAbove J hJ) ⟨y₁, hy₁_Icc, rfl⟩
          have h2 := csInf_le (hJ_bddBelow J hJ) ⟨y₂, hy₂_Icc, rfl⟩
          have h3 := le_csSup (hJ_bddAbove J hJ) ⟨y₂, hy₂_Icc, rfl⟩
          have h4 := csInf_le (hJ_bddBelow J hJ) ⟨y₁, hy₁_Icc, rfl⟩
          rcases abs_cases (f y₁ - f y₂) with ⟨hpos, _⟩ | ⟨hneg, _⟩ <;> linarith
        exact mem_iUnion₂.mpr ⟨J, Finset.mem_filter.mpr ⟨hJ, hoscJ⟩, hxJ_Ioo⟩
    have hS_null : volume S_end = 0 := (Finset.finite_toSet _).countable.measure_zero volume
    have hB_len : ∑ J ∈ B_bad, (J.upper 0 - J.lower 0) ≤ 1 / (m : ℝ) := by
      have hmul : (1 / (k : ℝ)) * ∑ J ∈ B_bad, (J.upper 0 - J.lower 0) ≤
          1 / ((k : ℝ) * (m : ℝ)) := by
        rw [Finset.mul_sum]
        calc ∑ J ∈ B_bad, (1 / (k : ℝ)) * (J.upper 0 - J.lower 0)
            ≤ ∑ J ∈ B_bad, (J.upper 0 - J.lower 0) * (MJ J - mJ J) := by
              refine Finset.sum_le_sum fun J hJ ↦ ?_
              have hle := (Finset.mem_filter.mp hJ).2
              nlinarith [sub_nonneg.mpr (J.lower_lt_upper 0).le]
          _ ≤ ∑ J ∈ π₀.boxes, (J.upper 0 - J.lower 0) * (MJ J - mJ J) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun J hJ _ ↦ ?_
              have hmem : J ∈ π₀ := hJ
              have hle : mJ J ≤ MJ J :=
                (csInf_le (hJ_bddBelow J hmem)
                    ⟨J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩).trans
                  (le_csSup (hJ_bddAbove J hmem)
                    ⟨J.upper 0, ⟨(J.lower_lt_upper 0).le, le_rfl⟩, rfl⟩)
              exact mul_nonneg (sub_nonneg.mpr (J.lower_lt_upper 0).le) (sub_nonneg.mpr hle)
          _ ≤ 1 / ((k : ℝ) * (m : ℝ)) := hSumOsc
      have h1k : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
      have hdiv : ∑ J ∈ B_bad, (J.upper 0 - J.lower 0) ≤
          (1 / ((k : ℝ) * (m : ℝ))) / (1 / (k : ℝ)) :=
        (le_div_iff₀' h1k).mpr hmul
      have hsimp : (1 / ((k : ℝ) * (m : ℝ))) / (1 / (k : ℝ)) = 1 / (m : ℝ) := by
        field_simp [hk_pos.ne', hm_pos.ne']
      rwa [hsimp] at hdiv
    calc volume {x ∈ Ioo a b | ∀ δ > 0, ∃ y₁ ∈ Ioo (x - δ) (x + δ),
            ∃ y₂ ∈ Ioo (x - δ) (x + δ), 1 / (k : ℝ) < |f y₁ - f y₂|}
        ≤ volume (S_end ∪ ⋃ J ∈ B_bad, Ioo (J.lower 0) (J.upper 0)) := measure_mono hcov
      _ ≤ volume S_end + volume (⋃ J ∈ B_bad, Ioo (J.lower 0) (J.upper 0)) := measure_union_le _ _
      _ ≤ 0 + ∑ J ∈ B_bad, volume (Ioo (J.lower 0) (J.upper 0)) := by
          rw [hS_null]
          gcongr
          exact measure_biUnion_finset_le _ _
      _ = ∑ J ∈ B_bad, ENNReal.ofReal (J.upper 0 - J.lower 0) := by
          simp only [zero_add, Real.volume_Ioo]
      _ = ENNReal.ofReal (∑ J ∈ B_bad, (J.upper 0 - J.lower 0)) :=
          (ENNReal.ofReal_sum_of_nonneg fun J _ ↦ sub_nonneg.mpr (J.lower_lt_upper 0).le).symm
      _ ≤ ENNReal.ofReal (1 / (m : ℝ)) := ENNReal.ofReal_le_ofReal hB_len
      _ ≤ ENNReal.ofReal (ε : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact ((one_div_lt hm_pos (NNReal.coe_pos.mpr hε)).mpr hm).le
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  rw [ae_iff]
  have hsub : {x | ¬ (x ∈ Ioo a b → ContinuousAt f x)} ⊆
      ⋃ k : ℕ, ⋃ (_ : 1 ≤ k), {x ∈ Ioo a b | ∀ δ > 0, ∃ y₁ ∈ Ioo (x - δ) (x + δ),
        ∃ y₂ ∈ Ioo (x - δ) (x + δ), 1 / (k : ℝ) < |f y₁ - f y₂|} := by
    intro x hx
    simp only [mem_ofPred_eq, not_imp] at hx
    rw [Metric.continuousAt_iff] at hx
    push Not at hx
    obtain ⟨η, hη_pos, hη⟩ := hx.2
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / η)
    have hk_pos : (0 : ℝ) < k := lt_trans (div_pos zero_lt_two hη_pos) hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hk_pos.ne')
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk1, hx.1, fun δ hδ ↦ ?_⟩⟩
    obtain ⟨y, hy_dist, hy_gt⟩ := hη δ hδ
    have hy_mem : y ∈ Ioo (x - δ) (x + δ) := by
      rw [Real.dist_eq, abs_lt] at hy_dist
      exact ⟨by linarith [hy_dist.1], by linarith [hy_dist.2]⟩
    have hx_mem : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
    refine ⟨y, hy_mem, x, hx_mem, ?_⟩
    rw [Real.dist_eq] at hy_gt
    have h1k : 1 / (k : ℝ) < η / 2 := by
      rw [div_lt_div_iff₀ hk_pos zero_lt_two, one_mul]
      have hmul : 2 < (k : ℝ) * η := (div_lt_iff₀ hη_pos).mp hk
      linarith
    linarith
  exact measure_mono_null hsub
    (measure_iUnion_null fun k ↦ measure_iUnion_null fun hk ↦ hnull_k k hk)

/-- Every Riemann integrable function `f` on `[a, b]` is continuous within `[a, b]` almost
everywhere on `[a, b]`. -/
theorem ae_continuousWithinAt_Icc_of_isRiemannIntegrableOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsRiemannIntegrableOn f a b) :
    ∀ᵐ x ∂volume, x ∈ Icc a b → ContinuousWithinAt f (Icc a b) x := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hnot_a : ∀ᵐ x ∂volume, x ≠ a := ae_iff.mpr (by simp)
    have hnot_b : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simp)
    filter_upwards [ae_continuousAt_Ioo_of_isRiemannIntegrableOn hlt hf, hnot_a, hnot_b] with
      x hx hxa hxb hxIcc
    exact (hx ⟨lt_of_le_of_ne hxIcc.1 hxa.symm, lt_of_le_of_ne hxIcc.2 hxb⟩).continuousWithinAt
  · have hnot_a : ∀ᵐ x ∂volume, x ≠ a := ae_iff.mpr (by simp)
    filter_upwards [hnot_a] with x hxa hxIcc
    exact absurd (le_antisymm hxIcc.2 hxIcc.1) hxa
  · filter_upwards with x hxIcc
    exact absurd (hxIcc.1.trans hxIcc.2) (not_le.mpr hgt)

/-! ### Open-Interval Cover Characterization of Null Sets -/

/-- Open-interval cover characterization of Lebesgue null sets in `ℝ`: a subset `N ⊆ ℝ` has
Lebesgue measure zero if and only if for every `ε > 0` there exists a sequence of nonempty open
intervals `(a n, b n)` covering `N` whose lengths are summable with total sum strictly less than
`ε`. -/
theorem volume_eq_zero_iff_open_interval_cover {N : Set ℝ} :
    volume N = 0 ↔
      ∀ ε > 0, ∃ a b : ℕ → ℝ, (∀ n, a n < b n) ∧ N ⊆ ⋃ n, Ioo (a n) (b n) ∧
        Summable (fun n ↦ b n - a n) ∧ ∑' n, (b n - a n) < ε := by
  constructor
  · intro hN ε hε
    have hH : μH[1] N = 0 := by rwa [hausdorffMeasure_real]
    rw [Measure.hausdorffMeasure_apply] at hH
    have h1 : (⨅ (t : ℕ → Set ℝ) (_ : N ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ 1),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) = 0 :=
      nonpos_iff_eq_zero.mp ((le_iSup₂ (1 : ℝ≥0∞) zero_lt_one).trans_eq hH)
    have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    have hlt := h1.trans_lt hε2_pos
    simp only [iInf_lt_iff, ENNReal.rpow_one] at hlt
    obtain ⟨t, hcover, hdiam, htsum⟩ := hlt
    obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable hε2_pos.ne' ℕ
    classical
    let a : ℕ → ℝ := fun n ↦
      if (t n).Nonempty then sInf (t n) - (η n : ℝ) / 3 else 0
    let b : ℕ → ℝ := fun n ↦
      if (t n).Nonempty then sSup (t n) + (η n : ℝ) / 3 else (η n : ℝ) / 2
    have hab : ∀ n, a n < b n := by
      intro n
      have hηn : (0 : ℝ) < η n := hη_pos n
      by_cases hne : (t n).Nonempty
      · simp only [a, b, hne, ↓reduceIte]
        have hbdd : Bornology.IsBounded (t n) :=
          Metric.isBounded_iff_ediam_ne_top.mpr ((hdiam n).trans_lt ENNReal.one_lt_top).ne
        have hle : sInf (t n) ≤ sSup (t n) :=
          (csInf_le hbdd.bddBelow hne.some_mem).trans (le_csSup hbdd.bddAbove hne.some_mem)
        linarith
      · simp only [a, b, hne, ↓reduceIte]
        linarith
    have hsub : ∀ n, t n ⊆ Ioo (a n) (b n) := by
      intro n x hx
      have hne : (t n).Nonempty := ⟨x, hx⟩
      have hηn : (0 : ℝ) < η n := hη_pos n
      have hbdd : Bornology.IsBounded (t n) :=
        Metric.isBounded_iff_ediam_ne_top.mpr ((hdiam n).trans_lt ENNReal.one_lt_top).ne
      simp only [a, b, hne, ↓reduceIte, Set.mem_Ioo]
      exact ⟨by linarith [csInf_le hbdd.bddBelow hx], by linarith [le_csSup hbdd.bddAbove hx]⟩
    have hlen : ∀ n, ENNReal.ofReal (b n - a n) ≤
        (⨆ _ : (t n).Nonempty, Metric.ediam (t n)) + (η n : ℝ≥0∞) := by
      intro n
      have hηn : (0 : ℝ) < η n := hη_pos n
      by_cases hne : (t n).Nonempty
      · have hbdd : Bornology.IsBounded (t n) :=
          Metric.isBounded_iff_ediam_ne_top.mpr ((hdiam n).trans_lt ENNReal.one_lt_top).ne
        have hba : b n - a n = (sSup (t n) - sInf (t n)) + 2 * (η n : ℝ) / 3 := by
          simp only [a, b, hne, ↓reduceIte]
          ring
        have hdiff_nonneg : 0 ≤ sSup (t n) - sInf (t n) :=
          sub_nonneg.mpr ((csInf_le hbdd.bddBelow hne.some_mem).trans
            (le_csSup hbdd.bddAbove hne.some_mem))
        rw [hba, iSup_pos hne, Real.ediam_eq hbdd]
        calc ENNReal.ofReal ((sSup (t n) - sInf (t n)) + 2 * (η n : ℝ) / 3)
            ≤ ENNReal.ofReal (sSup (t n) - sInf (t n)) + ENNReal.ofReal (η n : ℝ) := by
              rw [← ENNReal.ofReal_add hdiff_nonneg (η n).coe_nonneg]
              exact ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (sSup (t n) - sInf (t n)) + (η n : ℝ≥0∞) := by
              rw [ENNReal.ofReal_coe_nnreal]
      · simp only [a, b, hne, ↓reduceIte, sub_zero, iSup_false, bot_eq_zero, zero_add]
        calc ENNReal.ofReal ((η n : ℝ) / 2)
            ≤ ENNReal.ofReal (η n : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = (η n : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have htsum_lt : (∑' n, ENNReal.ofReal (b n - a n)) < ENNReal.ofReal ε := by
      calc ∑' n, ENNReal.ofReal (b n - a n)
          ≤ ∑' n, ((⨆ _ : (t n).Nonempty, Metric.ediam (t n)) + (η n : ℝ≥0∞)) :=
            tsum_le_tsum hlen
        _ = (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n)) + ∑' n, (η n : ℝ≥0∞) :=
            tsum_add
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add htsum hη_sum
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    have hnonneg : ∀ n, 0 ≤ b n - a n := fun n ↦ (sub_pos.mpr (hab n)).le
    have hsumm : Summable (fun n ↦ b n - a n) := by
      have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp
        (tsum_congr (fun n ↦ (ENNReal.ofReal_eq_coe_nnreal (hnonneg n)).symm) ▸ htsum_lt.ne_top)
      simpa [Real.coe_toNNReal _ (hnonneg _)] using NNReal.summable_coe.mpr hnn
    have hreal_lt : (∑' n, (b n - a n)) < ε := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm] at htsum_lt
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp htsum_lt
    exact ⟨a, b, hab, hcover.trans (iUnion_mono hsub), hsumm, hreal_lt⟩
  · intro hcover
    refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add]
    obtain ⟨a, b, hab, hsub, hsumm, hlt⟩ := hcover (ε : ℝ) (NNReal.coe_pos.mpr hε)
    have hnonneg : ∀ n, 0 ≤ b n - a n := fun n ↦ (sub_pos.mpr (hab n)).le
    calc volume N
        ≤ volume (⋃ n, Ioo (a n) (b n)) := measure_mono hsub
      _ ≤ ∑' n, volume (Ioo (a n) (b n)) := measure_iUnion_le _
      _ = ∑' n, ENNReal.ofReal (b n - a n) := by simp only [Real.volume_Ioo]
      _ = ENNReal.ofReal (∑' n, (b n - a n)) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm).symm
      _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hlt.le
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-! ### Affine Functions, Linear Interpolation, and Piecewise-Linear Continuous Functions -/

/-- A function `g : ℝ → ℝ` is affine on a set `s ⊆ ℝ` if there exist constants `m, c : ℝ` such that
`g x = m * x + c` for all `x ∈ s`. -/
def IsAffineOn (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ m c : ℝ, ∀ x ∈ s, g x = m * x + c

theorem isAffineOn_def (g : ℝ → ℝ) (s : Set ℝ) :
    IsAffineOn g s = ∃ m c : ℝ, ∀ x ∈ s, g x = m * x + c := (rfl)

@[simp, grind =]
theorem isAffineOn_iff {g : ℝ → ℝ} {s : Set ℝ} :
    IsAffineOn g s ↔ ∃ m c : ℝ, ∀ x ∈ s, g x = m * x + c := Iff.rfl

/-- Every constant function on `ℝ` is affine on every subset `s ⊆ ℝ`. -/
theorem isAffineOn_const (c : ℝ) (s : Set ℝ) : IsAffineOn (fun _ ↦ c) s :=
  ⟨0, c, fun _ _ ↦ by ring⟩

/-- Restricting an affine function on `s` to a subset `t ⊆ s` preserves `IsAffineOn`. -/
theorem IsAffineOn.mono {g : ℝ → ℝ} {s t : Set ℝ} (hg : IsAffineOn g s) (hts : t ⊆ s) :
    IsAffineOn g t := by
  obtain ⟨m, c, hmc⟩ := hg
  exact ⟨m, c, fun x hx ↦ hmc x (hts hx)⟩

/-- Every function affine on `s` is continuous on `s`. -/
theorem IsAffineOn.continuousOn {g : ℝ → ℝ} {s : Set ℝ} (hg : IsAffineOn g s) :
    ContinuousOn g s := by
  obtain ⟨m, c, hmc⟩ := hg
  exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.congr hmc

/-- Unique affine interpolant connecting `(x₁, y₁)` and `(x₂, y₂)` when `x₁ ≠ x₂`. -/
noncomputable def affineInterp (x₁ y₁ x₂ y₂ x : ℝ) : ℝ :=
  y₁ + ((y₂ - y₁) / (x₂ - x₁)) * (x - x₁)

theorem affineInterp_def (x₁ y₁ x₂ y₂ x : ℝ) :
    affineInterp x₁ y₁ x₂ y₂ x = y₁ + ((y₂ - y₁) / (x₂ - x₁)) * (x - x₁) := (rfl)

@[simp, grind =]
theorem affineInterp_left (x₁ y₁ x₂ y₂ : ℝ) :
    affineInterp x₁ y₁ x₂ y₂ x₁ = y₁ := by
  simp [affineInterp]

@[simp, grind =]
theorem affineInterp_right {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    affineInterp x₁ y₁ x₂ y₂ x₂ = y₂ := by
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [affineInterp, div_mul_cancel₀ _ hsub, add_sub_cancel]

/-- The affine interpolant `affineInterp x₁ y₁ x₂ y₂` is affine on every subset `s ⊆ ℝ`. -/
theorem isAffineOn_affineInterp (x₁ y₁ x₂ y₂ : ℝ) (s : Set ℝ) :
    IsAffineOn (affineInterp x₁ y₁ x₂ y₂) s :=
  ⟨(y₂ - y₁) / (x₂ - x₁), y₁ - ((y₂ - y₁) / (x₂ - x₁)) * x₁, fun _ _ ↦ by
    simp only [affineInterp]
    ring⟩

/-- The affine interpolant `affineInterp x₁ y₁ x₂ y₂` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_affineInterp (x₁ y₁ x₂ y₂ : ℝ) :
    Continuous (affineInterp x₁ y₁ x₂ y₂) := by
  unfold affineInterp
  fun_prop

/-- When `y₁ = y₂`, `affineInterp x₁ y₁ x₂ y₂` is the constant function `y₁`. -/
theorem affineInterp_eq_const_of_eq {x₁ y₁ x₂ y₂ : ℝ} (hy : y₁ = y₂) (x : ℝ) :
    affineInterp x₁ y₁ x₂ y₂ x = y₁ := by
  simp [affineInterp, hy]

@[simp, grind =]
theorem affineInterp_self_val (x₁ y x₂ x : ℝ) :
    affineInterp x₁ y x₂ y x = y :=
  affineInterp_eq_const_of_eq rfl x

/-- When `x₁ < x₂` and `y₁ < y₂`, `affineInterp x₁ y₁ x₂ y₂` is strictly increasing on
`[x₁, x₂]`. -/
theorem strictMonoOn_affineInterp {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    StrictMonoOn (affineInterp x₁ y₁ x₂ y₂) (Icc x₁ x₂) := by
  intro a _ b _ hab
  have hslope : 0 < (y₂ - y₁) / (x₂ - x₁) := div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)
  simp only [affineInterp]
  nlinarith

/-- When `x₁ < x₂` and `y₂ < y₁`, `affineInterp x₁ y₁ x₂ y₂` is strictly decreasing on
`[x₁, x₂]`. -/
theorem strictAntiOn_affineInterp {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₂ < y₁) :
    StrictAntiOn (affineInterp x₁ y₁ x₂ y₂) (Icc x₁ x₂) := by
  intro a _ b _ hab
  have hslope : (y₂ - y₁) / (x₂ - x₁) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy) (sub_pos.mpr hx)
  simp only [affineInterp]
  nlinarith

/-- On `[x₁, x₂]` with `x₁ < x₂`, `affineInterp x₁ y₁ x₂ y₂ x` is bounded below by `min y₁ y₂`. -/
theorem min_le_affineInterp {x₁ y₁ x₂ y₂ x : ℝ} (hx : x₁ < x₂) (hmem : x ∈ Icc x₁ x₂) :
    min y₁ y₂ ≤ affineInterp x₁ y₁ x₂ y₂ x := by
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx
  have ht0 : 0 ≤ (x - x₁) / (x₂ - x₁) := div_nonneg (sub_nonneg.mpr hmem.1) hdx.le
  have ht1 : (x - x₁) / (x₂ - x₁) ≤ 1 := (div_le_one hdx).mpr (by linarith [hmem.2])
  have hconv : affineInterp x₁ y₁ x₂ y₂ x =
      (1 - (x - x₁) / (x₂ - x₁)) * y₁ + ((x - x₁) / (x₂ - x₁)) * y₂ := by
    simp only [affineInterp]
    field_simp [hdx.ne']
    ring
  rw [hconv]
  have hm1 : min y₁ y₂ ≤ y₁ := min_le_left _ _
  have hm2 : min y₁ y₂ ≤ y₂ := min_le_right _ _
  nlinarith

/-- On `[x₁, x₂]` with `x₁ < x₂`, `affineInterp x₁ y₁ x₂ y₂ x` is bounded above by `max y₁ y₂`. -/
theorem affineInterp_le_max {x₁ y₁ x₂ y₂ x : ℝ} (hx : x₁ < x₂) (hmem : x ∈ Icc x₁ x₂) :
    affineInterp x₁ y₁ x₂ y₂ x ≤ max y₁ y₂ := by
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx
  have ht0 : 0 ≤ (x - x₁) / (x₂ - x₁) := div_nonneg (sub_nonneg.mpr hmem.1) hdx.le
  have ht1 : (x - x₁) / (x₂ - x₁) ≤ 1 := (div_le_one hdx).mpr (by linarith [hmem.2])
  have hconv : affineInterp x₁ y₁ x₂ y₂ x =
      (1 - (x - x₁) / (x₂ - x₁)) * y₁ + ((x - x₁) / (x₂ - x₁)) * y₂ := by
    simp only [affineInterp]
    field_simp [hdx.ne']
    ring
  rw [hconv]
  have hm1 : y₁ ≤ max y₁ y₂ := le_max_left _ _
  have hm2 : y₂ ≤ max y₁ y₂ := le_max_right _ _
  nlinarith

/-- Uniqueness of affine interpolation on `[x₁, x₂]` (`x₁ < x₂`): any function `g` that is affine
on `[x₁, x₂]` and takes values `g x₁ = y₁` and `g x₂ = y₂` agrees with `affineInterp x₁ y₁ x₂ y₂`
throughout `[x₁, x₂]`. -/
theorem eqOn_affineInterp_of_isAffineOn {g : ℝ → ℝ} {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ < x₂)
    (hg : IsAffineOn g (Icc x₁ x₂)) (h₁ : g x₁ = y₁) (h₂ : g x₂ = y₂) :
    EqOn g (affineInterp x₁ y₁ x₂ y₂) (Icc x₁ x₂) := by
  obtain ⟨m, c, hmc⟩ := hg
  have hx₁ : m * x₁ + c = y₁ := (hmc x₁ (left_mem_Icc.mpr hx.le)).symm.trans h₁
  have hx₂ : m * x₂ + c = y₂ := (hmc x₂ (right_mem_Icc.mpr hx.le)).symm.trans h₂
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hm : m = (y₂ - y₁) / (x₂ - x₁) := by
    apply eq_div_of_mul_eq hdx
    linarith
  intro x hmem
  rw [hmc x hmem, affineInterp]
  have hc : c = y₁ - m * x₁ := by linarith
  rw [hc, hm]
  ring

/-- A function `g : ℝ → ℝ` is piecewise-linear continuous on `[a, b]` if `g` is continuous on
`[a, b]` and there exists a monotone finite partition `a = pts 0 ≤ pts 1 ≤ ⋯ ≤ pts n = b` (`n ≥ 1`)
such that `g` is affine on each closed subinterval `[pts i, pts (i + 1)]`. -/
def IsPiecewiseLinearContinuousOn (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn g (Icc a b) ∧
    ∃ (n : ℕ) (_ : 1 ≤ n) (pts : Fin (n + 1) → ℝ),
      Monotone pts ∧ pts 0 = a ∧ pts (Fin.last n) = b ∧
        ∀ i : Fin n, IsAffineOn g (Icc (pts i.castSucc) (pts i.succ))

theorem isPiecewiseLinearContinuousOn_def (g : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseLinearContinuousOn g a b =
      (ContinuousOn g (Icc a b) ∧
        ∃ (n : ℕ) (_ : 1 ≤ n) (pts : Fin (n + 1) → ℝ),
          Monotone pts ∧ pts 0 = a ∧ pts (Fin.last n) = b ∧
            ∀ i : Fin n, IsAffineOn g (Icc (pts i.castSucc) (pts i.succ))) := (rfl)

@[simp, grind =]
theorem isPiecewiseLinearContinuousOn_iff {g : ℝ → ℝ} {a b : ℝ} :
    IsPiecewiseLinearContinuousOn g a b ↔
      ContinuousOn g (Icc a b) ∧
        ∃ (n : ℕ) (_ : 1 ≤ n) (pts : Fin (n + 1) → ℝ),
          Monotone pts ∧ pts 0 = a ∧ pts (Fin.last n) = b ∧
            ∀ i : Fin n, IsAffineOn g (Icc (pts i.castSucc) (pts i.succ)) := Iff.rfl

/-- Every function affine on `[a, b]` (`a ≤ b`) is piecewise-linear continuous on `[a, b]`. -/
theorem IsAffineOn.isPiecewiseLinearContinuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IsAffineOn g (Icc a b)) :
    IsPiecewiseLinearContinuousOn g a b := by
  refine ⟨hg.continuousOn, 1, le_rfl, ![a, b], ?_, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    exact hg

/-- Every constant function on `[a, b]` (`a ≤ b`) is piecewise-linear continuous on `[a, b]`. -/
theorem isPiecewiseLinearContinuousOn_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    IsPiecewiseLinearContinuousOn (fun _ ↦ c) a b :=
  (isAffineOn_const c (Icc a b)).isPiecewiseLinearContinuousOn hab

end Papers.arxiv_2502_12679
