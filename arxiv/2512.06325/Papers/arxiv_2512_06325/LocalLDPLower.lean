module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import Papers.arxiv_2512_06325.ResettingProcess
public import Papers.arxiv_2512_06325.ResettingRate

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Monotone
import TauCeti.Data.EReal.Operations

/-!
# Bounded-Variation Closure Regularization and Local LDP Lower Bound (§3.1.3)

This module proves two foundational components of the proof of Theorem 1 in `wr1.tex`:

1. **Helly selection & càdlàg regularization on the BV closure**
   (`exists_cadlag_of_mem_closure_boundedVariationCadlagSet`): every `u` in the $L^1([0, 1])$
   closure of `boundedVariationCadlagSet 1 M` (`M ≥ 0`) admits a càdlàg representative
   `f : CadlagUnitInterval` continuous at $t = 1$ with `cadlagToLpOne f = u`.
2. **Local LDP lower bound (§3.1.3, `wr1.tex` lines 694–854)**
   (`le_liminf_ball_rescaledWienerResetting`): for any reset rate `0 < r`, any Wiener process `B`
   independent of a homogeneous rate-`r` Poisson process `ν`, any `u : Lp ℝ 1 unitLebesgue`, and
   any radius `ε > 0`,
   `-I(u) ≤ liminf_{n → ∞} n⁻¹ log P(dist(ξ_n, u) < ε)`.

## Main declarations

- `Papers.«arxiv-2512.06325».CadlagUnitInterval.sub`: pointwise difference in `CadlagUnitInterval`.
- `Papers.«arxiv-2512.06325».exists_cadlag_of_mem_closure_boundedVariationCadlagSet`: càdlàg
  representative continuous at `1` for any element of `closure (boundedVariationCadlagSet 1 M)`.
- `Papers.«arxiv-2512.06325».indepFun_rescaledBrownianPath_nu_measure_inter`: independence between
  `rescaledBrownianPath` and events in the Poisson process $\sigma$-algebra.
- `Papers.«arxiv-2512.06325».le_liminf_ball_rescaledWienerResetting`: local LDP lower bound
  (§3.1.3).

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Section 3.1.2, bounded-variation closure representative (lines 539–556):
    `exists_cadlag_of_mem_closure_boundedVariationCadlagSet`.
  - Section 3.1.3, Proof of the lower bound in Definition 1 (lines 694–854):
    `le_liminf_ball_rescaledWienerResetting`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Helly Selection and Càdlàg Representatives on the BV Closure -/

namespace CadlagUnitInterval

/-- Pointwise difference of two càdlàg paths on `[0, 1]`. -/
@[expose] noncomputable def sub (f g : CadlagUnitInterval) : CadlagUnitInterval where
  toFun t := f t - g t
  isCadlag := ⟨fun t ht ↦ (f.isCadlag.tendsto_nhdsGT ht).sub (g.isCadlag.tendsto_nhdsGT ht),
    fun t ht ↦ by
      obtain ⟨Lf, hLf⟩ := f.isCadlag.exists_tendsto_nhdsLT ht
      obtain ⟨Lg, hLg⟩ := g.isCadlag.exists_tendsto_nhdsLT ht
      exact ⟨Lf - Lg, hLf.sub hLg⟩⟩

@[simp]
theorem sub_apply (f g : CadlagUnitInterval) (t : unitInterval) :
    sub f g t = f t - g t := rfl

end CadlagUnitInterval

private lemma exists_subseq_tendsto_of_countable_abs_le {D : Set ℝ} (hD : D.Countable)
    {g : ℕ → ℝ → ℝ} {B : ℝ} (hB : ∀ n, ∀ x ∈ D, |g n x| ≤ B) :
    ∃ (ψ : ℕ → ℕ) (l : ℝ → ℝ), StrictMono ψ ∧
      ∀ x ∈ D, Tendsto (fun k ↦ g (ψ k) x) atTop (𝓝 (l x)) := by
  classical
  have : Countable D := hD.to_subtype
  let P : Set (D → ℝ) := Set.pi Set.univ fun _ : D ↦ Set.Icc (-B) B
  have hP_seq : IsSeqCompact P := (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact
  have hmem : ∀ n, (fun d : D ↦ g n d.1) ∈ P := fun n d _ ↦ abs_le.mp (hB n d.1 d.2)
  obtain ⟨l₀, -, ψ, hψ_mono, hψ_tendsto⟩ := hP_seq hmem
  refine ⟨ψ, fun x ↦ if hx : x ∈ D then l₀ ⟨x, hx⟩ else 0, hψ_mono, fun x hx ↦ ?_⟩
  simp only [hx, ↓reduceDIte]
  exact (tendsto_pi_nhds.mp hψ_tendsto) ⟨x, hx⟩

private lemma helly_monotone_real {f : ℕ → ℝ → ℝ} {M : ℝ}
    (hmono : ∀ n, Monotone (f n)) (hM : ∀ n x, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Monotone g ∧ (∀ x, |g x| ≤ M) ∧
      ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  classical
  obtain ⟨ψ, l₀, hψ_mono, hl₀⟩ := exists_subseq_tendsto_of_countable_abs_le
    (Set.countable_range (Rat.cast : ℚ → ℝ)) (fun n x _ ↦ hM n x)
  let u : ℕ → ℝ → ℝ := fun k ↦ f (ψ k)
  have hu_mono : ∀ k, Monotone (u k) := fun k ↦ hmono (ψ k)
  have hu_B : ∀ k x, |u k x| ≤ M := fun k x ↦ hM (ψ k) x
  have hrat_ord : ∀ {x y : ℝ}, x < y →
      limsup (fun k ↦ u k x) atTop ≤ liminf (fun k ↦ u k y) atTop := by
    intro x y hxy
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    have hq_tend : Tendsto (fun k ↦ u k q) atTop (𝓝 (l₀ q)) := hl₀ q ⟨q, rfl⟩
    have hsup_le : limsup (fun k ↦ u k x) atTop ≤ limsup (fun k ↦ u k q) atTop :=
      limsup_le_limsup (Eventually.of_forall fun k ↦ hu_mono k hxq.le)
        (isBoundedUnder_of ⟨-M, fun k ↦ (abs_le.mp (hu_B k x)).1⟩).isCobounded_le
        (isBoundedUnder_of ⟨M, fun k ↦ (abs_le.mp (hu_B k q)).2⟩)
    have hinf_le : liminf (fun k ↦ u k q) atTop ≤ liminf (fun k ↦ u k y) atTop :=
      liminf_le_liminf (Eventually.of_forall fun k ↦ hu_mono k hqy.le)
        (isBoundedUnder_of ⟨-M, fun k ↦ (abs_le.mp (hu_B k q)).1⟩)
        (isBoundedUnder_of ⟨M, fun k ↦ (abs_le.mp (hu_B k y)).2⟩).isCobounded_ge
    rw [hq_tend.limsup_eq] at hsup_le
    rw [hq_tend.liminf_eq] at hinf_le
    exact hsup_le.trans hinf_le
  let S : Set ℝ := {x : ℝ | liminf (fun k ↦ u k x) atTop < limsup (fun k ↦ u k x) atTop}
  have hS_count : S.Countable := by
    have hx_lt (x : S) : liminf (fun k ↦ u k x.1) atTop < limsup (fun k ↦ u k x.1) atTop := x.2
    let r_map : S → ℚ := fun x ↦ (exists_rat_btwn (hx_lt x)).choose
    have hr_spec : ∀ x : S,
        liminf (fun k ↦ u k x.1) atTop < r_map x ∧
          (r_map x : ℝ) < limsup (fun k ↦ u k x.1) atTop :=
      fun x ↦ (exists_rat_btwn (hx_lt x)).choose_spec
    have hstrict : StrictMono r_map := fun x y hxy ↦
      Rat.cast_lt.mp <| (hr_spec x).2.trans <| (hrat_ord hxy).trans_lt (hr_spec y).1
    have : Countable S := hstrict.injective.countable
    exact Set.to_countable S
  obtain ⟨χ, l₁, hχ_mono, hl₁⟩ := exists_subseq_tendsto_of_countable_abs_le hS_count
    (fun k x _ ↦ hu_B k x)
  let g : ℝ → ℝ := fun x ↦ if x ∈ S then l₁ x else liminf (fun k ↦ u k x) atTop
  have hconv : ∀ x : ℝ, Tendsto (fun k ↦ f (ψ (χ k)) x) atTop (𝓝 (g x)) := by
    intro x
    dsimp only [g]
    split_ifs with hxS
    · exact hl₁ x hxS
    · have hle : limsup (fun k ↦ u k x) atTop ≤ liminf (fun k ↦ u k x) atTop := not_lt.mp hxS
      have hut : Tendsto (fun k ↦ u k x) atTop (𝓝 (liminf (fun k ↦ u k x) atTop)) :=
        tendsto_of_le_liminf_of_limsup_le le_rfl hle
          (isBoundedUnder_of ⟨M, fun k ↦ (abs_le.mp (hu_B k x)).2⟩)
          (isBoundedUnder_of ⟨-M, fun k ↦ (abs_le.mp (hu_B k x)).1⟩)
      exact hut.comp hχ_mono.tendsto_atTop
  refine ⟨ψ ∘ χ, g, hψ_mono.comp hχ_mono,
    fun x y hxy ↦ le_of_tendsto_of_tendsto (hconv x) (hconv y)
      (Eventually.of_forall fun k ↦ hmono (ψ (χ k)) hxy),
    fun x ↦ le_of_tendsto (hconv x).abs (Eventually.of_forall fun k ↦ hM (ψ (χ k)) x),
    hconv⟩

private noncomputable def monoToCadlag (F : ℝ → ℝ) (hF : Monotone F) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) : CadlagUnitInterval where
  toFun t := if t < 1 then sInf (F '' Set.Ioi t.1) else F 1
  isCadlag := by
    have hbdd (x : ℝ) : BddBelow (F '' Set.Ioi x) := by
      refine ⟨-B, ?_⟩
      rintro _ ⟨y, _, rfl⟩
      exact (abs_le.mp (hB y)).1
    have hmono_fn : Monotone (fun t : unitInterval ↦
        if t < 1 then sInf (F '' Set.Ioi t.1) else F 1) := by
      intro s t hst
      dsimp only
      split_ifs with hs1 ht1 ht1'
      · refine csInf_le_csInf (hbdd s.1) ⟨F 1, 1, Subtype.coe_lt_coe.mpr ht1, rfl⟩ ?_
        exact Set.image_mono (Set.Ioi_subset_Ioi (Subtype.coe_le_coe.mpr hst))
      · exact csInf_le (hbdd s.1) ⟨1, Subtype.coe_lt_coe.mpr hs1, rfl⟩
      · exact absurd (lt_of_le_of_lt hst ht1') hs1
      · exact le_rfl
    refine isCadlagOnIcc_of_monotone_of_rightContinuous hmono_fn fun t ht1 ↦ ?_
    simp only [ht1, ↓reduceIte]
    let L : ℝ := sInf (F '' Set.Ioi t.1)
    have hgt : Tendsto F (𝓝[>] t.1) (𝓝 L) := hF.tendsto_nhdsGT t.1
    rw [Metric.tendsto_nhdsWithin_nhds] at hgt ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hgt (ε / 2) (half_pos hε)
    let δ' : ℝ := min (δ / 2) ((1 - t.1) / 2)
    have ht1R : t.1 < 1 := Subtype.coe_lt_coe.mpr ht1
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht1R))
    refine ⟨δ', hδ', fun s hts hds ↦ ?_⟩
    have htsR : t.1 < s.1 := Subtype.coe_lt_coe.mpr hts
    have hdsR : s.1 - t.1 < δ' := by
      change |s.1 - t.1| < δ' at hds
      rwa [abs_of_pos (sub_pos.mpr htsR)] at hds
    have hs1 : s < 1 := by
      change s.1 < 1
      linarith [min_le_right (δ / 2) ((1 - t.1) / 2)]
    simp only [hs1, ↓reduceIte]
    have hge : L ≤ sInf (F '' Set.Ioi s.1) :=
      csInf_le_csInf (hbdd t.1) ⟨F 1, 1, Subtype.coe_lt_coe.mpr hs1, rfl⟩
        (Set.image_mono (Set.Ioi_subset_Ioi htsR.le))
    let z : ℝ := s.1 + δ' / 2
    have hsz : s.1 < z := by dsimp only [z]; linarith
    have htz : t.1 < z := htsR.trans hsz
    have hdz : dist z t.1 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htz)]
      dsimp only [z]
      linarith [min_le_left (δ / 2) ((1 - t.1) / 2)]
    have hFz : |F z - L| < ε / 2 := by simpa [Real.dist_eq] using hball htz hdz
    have hle : sInf (F '' Set.Ioi s.1) ≤ F z := csInf_le (hbdd s.1) ⟨z, hsz, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith [abs_lt.mp hFz]

private lemma monoToCadlag_eq_of_continuousAt {F : ℝ → ℝ} (hF : Monotone F) {B : ℝ}
    (hB : ∀ x, |F x| ≤ B) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hc : ContinuousAt F x) :
    monoToCadlag F hF hB ⟨x, hx.1.le, hx.2.le⟩ = F x := by
  have hlt1 : (⟨x, hx.1.le, hx.2.le⟩ : unitInterval) < 1 := hx.2
  change (if (⟨x, hx.1.le, hx.2.le⟩ : unitInterval) < 1 then sInf (F '' Set.Ioi x) else F 1) = F x
  simp only [hlt1, ↓reduceIte]
  have hne : NeBot (𝓝[>] x) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hF.tendsto_nhdsGT x) (hc.tendsto.mono_left nhdsWithin_le_nhds)

/-- Every element `u ∈ closure (boundedVariationCadlagSet 1 M)` (`0 ≤ M`) is represented by a
càdlàg function `f : CadlagUnitInterval` that is continuous at $t = 1$ (`wr1.tex` Section 3.1.2,
lines 539–556). -/
theorem exists_cadlag_of_mem_closure_boundedVariationCadlagSet {M : ℝ} (hM : 0 ≤ M)
    {u : Lp ℝ 1 unitLebesgue} (hu : u ∈ closure (boundedVariationCadlagSet 1 M)) :
    ∃ f : CadlagUnitInterval, ContinuousAt f 1 ∧ cadlagToLpOne f = u := by
  obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hu
  choose g_seq hg0 hg_var hg_eq using hu_mem
  let h_seq (n : ℕ) (x : ℝ) : ℝ := g_seq n (clampUnit x)
  have hh0 (n : ℕ) : h_seq n 0 = 0 := by simp [h_seq, hg0 n]
  have hh_var_univ (n : ℕ) : eVariationOn (h_seq n) Set.univ ≤ ENNReal.ofReal M := by
    let cl (x : ℝ) : ℝ := max 0 (min 1 x)
    have hcl_mono : MonotoneOn cl Set.univ := fun _ _ _ _ hxy ↦
      max_le_max le_rfl (min_le_min le_rfl hxy)
    have hcl_maps : MapsTo cl Set.univ (Set.Icc (0 : ℝ) 1) := fun _ _ ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have heq : h_seq n = h_seq n ∘ cl := by
      ext x
      simp only [h_seq, Function.comp_apply]
      congr 1
      ext
      simp [cl]
    calc eVariationOn (h_seq n) Set.univ
        = eVariationOn (h_seq n ∘ cl) Set.univ := by rw [← heq]
      _ ≤ eVariationOn (h_seq n) (Set.Icc (0 : ℝ) 1) :=
          eVariationOn.comp_le_of_monotoneOn (h_seq n) cl hcl_mono hcl_maps
      _ ≤ ENNReal.ofReal M := hg_var n
  have hbv (n : ℕ) : BoundedVariationOn (h_seq n) Set.univ :=
    ((hh_var_univ n).trans_lt ENNReal.ofReal_lt_top).ne
  have htoReal (n : ℕ) : (eVariationOn (h_seq n) Set.univ).toReal ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh_var_univ n)).trans_eq (ENNReal.toReal_ofReal hM)
  let q_seq (n : ℕ) : ℝ → ℝ := variationOnFromTo (h_seq n) Set.univ 0
  let p_seq (n : ℕ) : ℝ → ℝ := q_seq n + h_seq n
  have hq_mono (n : ℕ) : Monotone (q_seq n) :=
    monotoneOn_univ.mp
      (variationOnFromTo.monotoneOn (hbv n).locallyBoundedVariationOn (Set.mem_univ 0))
  have hp_mono (n : ℕ) : Monotone (p_seq n) :=
    monotoneOn_univ.mp
      (variationOnFromTo.add_self_monotoneOn (hbv n).locallyBoundedVariationOn (Set.mem_univ 0))
  have hh_B (n : ℕ) (x : ℝ) : |h_seq n x| ≤ M := by
    have hd := (hbv n).dist_le (Set.mem_univ x) (Set.mem_univ 0)
    rw [Real.dist_eq, hh0 n, sub_zero] at hd
    exact hd.trans (htoReal n)
  have hq_B (n : ℕ) (x : ℝ) : |q_seq n x| ≤ M :=
    (variationOnFromTo.abs_le_eVariationOn (hbv n)).trans (htoReal n)
  have hp_B (n : ℕ) (x : ℝ) : |p_seq n x| ≤ 2 * M := by
    calc |q_seq n x + h_seq n x|
        ≤ |q_seq n x| + |h_seq n x| := abs_add_le _ _
      _ ≤ M + M := add_le_add (hq_B n x) (hh_B n x)
      _ = 2 * M := by ring
  obtain ⟨φ₁, P_lim, hφ₁, hP_mono, hP_B, hP_conv⟩ := helly_monotone_real hp_mono hp_B
  obtain ⟨φ₂, Q_lim, hφ₂, hQ_mono, hQ_B, hQ_conv⟩ := helly_monotone_real
    (f := fun k ↦ q_seq (φ₁ k)) (fun k ↦ hq_mono (φ₁ k)) (fun k x ↦ hq_B (φ₁ k) x)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁.comp hφ₂
  have hh_conv (x : ℝ) : Tendsto (fun k ↦ h_seq (φ k) x) atTop (𝓝 (P_lim x - Q_lim x)) := by
    have hp_sub : Tendsto (fun k ↦ p_seq (φ k) x) atTop (𝓝 (P_lim x)) :=
      (hP_conv x).comp hφ₂.tendsto_atTop
    simpa only [p_seq, φ, Function.comp_apply, Pi.add_apply, add_sub_cancel_left] using
      hp_sub.sub (hQ_conv x)
  let f_raw : CadlagUnitInterval :=
    CadlagUnitInterval.sub (monoToCadlag P_lim hP_mono hP_B) (monoToCadlag Q_lim hQ_mono hQ_B)
  let f : CadlagUnitInterval := normalizeAtOne f_raw
  refine ⟨f, continuousAt_one_normalizeAtOne f_raw, ?_⟩
  have hbad_null : unitLebesgue ({(0 : ℝ), 1} ∪ {x | ¬ ContinuousAt P_lim x} ∪
      {x | ¬ ContinuousAt Q_lim x}) = 0 := by
    have hc : ({(0 : ℝ), 1} ∪ {x | ¬ ContinuousAt P_lim x} ∪
        {x | ¬ ContinuousAt Q_lim x}).Countable :=
      ((Set.countable_singleton (1 : ℝ) |>.insert 0).union hP_mono.countable_not_continuousAt).union
        hQ_mono.countable_not_continuousAt
    rw [unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
    exact (hc.mono Set.inter_subset_left).measure_zero volume
  have hae_good : ∀ᵐ x ∂unitLebesgue, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      ContinuousAt P_lim x ∧ ContinuousAt Q_lim x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr hbad_null] with
      x hxIcc hx_not
    have hx0 : x ≠ 0 := fun h0 ↦ hx_not (Or.inl (Or.inl (Or.inl h0)))
    have hx1 : x ≠ 1 := fun h1 ↦ hx_not (Or.inl (Or.inl (Or.inr h1)))
    have hcP : ContinuousAt P_lim x := by
      by_contra hnc; exact hx_not (Or.inl (Or.inr hnc))
    have hcQ : ContinuousAt Q_lim x := by
      by_contra hnc; exact hx_not (Or.inr hnc)
    exact ⟨⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx1⟩, hcP, hcQ⟩
  have hf_ae : ∀ᵐ x ∂unitLebesgue, f (clampUnit x) = P_lim x - Q_lim x := by
    filter_upwards [hae_good] with x ⟨hxIoo, hcP, hcQ⟩
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxIoo.1.le, hxIoo.2.le⟩
    rw [clampUnit_of_mem hxIcc]
    have hlt1 : (⟨x, hxIcc⟩ : unitInterval) < 1 := hxIoo.2
    rw [normalizeAtOne_apply_of_lt_one f_raw hlt1, CadlagUnitInterval.sub_apply,
      monoToCadlag_eq_of_continuousAt hP_mono hP_B hxIoo hcP,
      monoToCadlag_eq_of_continuousAt hQ_mono hQ_B hxIoo hcQ]
  obtain ⟨Bf, hBf⟩ := f.isCadlag.exists_abs_le
  have hdist_tend : Tendsto (fun k ↦ dist (cadlagToLpOne (g_seq (φ k))) (cadlagToLpOne f))
      atTop (𝓝 0) := by
    have heq_int (k : ℕ) : dist (cadlagToLpOne (g_seq (φ k))) (cadlagToLpOne f) =
        ∫ x, |h_seq (φ k) x - f (clampUnit x)| ∂unitLebesgue := by
      rw [dist_lpOne_eq_integral_abs_sub, ← unitLebesgue_def]
      refine integral_congr_ae ?_
      filter_upwards [cadlagToLpOne_coeFn (g_seq (φ k)), cadlagToLpOne_coeFn f] with x h1 h2
      rw [h1, h2]
    simp_rw [heq_int]
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ |h_seq (φ k) x - f (clampUnit x)|)
      (fun _ : ℝ ↦ M + max Bf 0)
      (fun k ↦ continuous_abs.comp_aestronglyMeasurable
        ((memLp_extendClamp (g_seq (φ k)) 1).aestronglyMeasurable.sub
          (memLp_extendClamp f 1).aestronglyMeasurable))
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hh_B (φ k) x)
          ((hBf (clampUnit x)).trans (le_max_left Bf 0))))
      (by
        filter_upwards [hf_ae] with x hx
        rw [hx]
        simpa using ((hh_conv x).sub tendsto_const_nhds).abs)
    simpa using hlim
  have hsub_u : Tendsto (fun k ↦ cadlagToLpOne (g_seq (φ k))) atTop (𝓝 u) := by
    have heq_sub : (fun k ↦ cadlagToLpOne (g_seq (φ k))) = fun k ↦ u_seq (φ k) :=
      funext fun k ↦ hg_eq (φ k)
    rw [heq_sub]
    exact hu_tend.comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr hdist_tend) hsub_u

/-! ### Process Independence Helper -/

/-- Any increment event `(fun ω ↦ ν s ω - ν t ω) ⁻¹' S` is measurable in the cylindrical
$\sigma$-algebra generated by `ν`. -/
theorem measurableSet_comap_nu_sub {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} (s t : ℝ≥0) {S : Set ℕ}
    (hS : MeasurableSet S) :
    MeasurableSet[MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ ν u ω) MeasurableSpace.pi]
      ((fun ω ↦ ν s ω - ν t ω) ⁻¹' S) := by
  let mN : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ ν u ω) MeasurableSpace.pi
  have hev (u : ℝ≥0) : Measurable[mN] (ν u) :=
    (measurable_pi_apply u).comp (comap_measurable (m := MeasurableSpace.pi) fun ω v ↦ ν v ω)
  exact ((hev s).sub (hev t)) hS

/-- For any measurable set `A` in `C(unitInterval, ℝ)` and any event `E` measurable with respect to
the cylindrical $\sigma$-algebra of `ν`, `{w_n ∈ A}` and `E` are independent under `P` whenever `B`
and `ν` are independent processes. -/
theorem indepFun_rescaledBrownianPath_nu_measure_inter {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    (n : ℕ) {A : Set C(unitInterval, ℝ)} (hA : MeasurableSet A)
    {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ ν t ω) MeasurableSpace.pi] E) :
    P ((rescaledBrownianPath B hB_cont n ⁻¹' A) ∩ E) =
      P (rescaledBrownianPath B hB_cont n ⁻¹' A) * P E := by
  have hmA : MeasurableSet[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B t ω) MeasurableSpace.pi]
      (rescaledBrownianPath B hB_cont n ⁻¹' A) :=
    (measurable_iff_comap_le.mpr (comap_rescaledBrownianPath_le hB_cont n)) hA
  exact hindep.meas_inter hmA hE

/-! ### Section 3.1.3: Proof of the Local LDP Lower Bound -/

private lemma mem_nonzeroIoo_of_lt_one_abs_ge {f : CadlagUnitInterval} (hf0 : f 0 = 0)
    {t : unitInterval} (ht1 : t < 1) {θ : ℝ} (hθ : 0 < θ) (hft : θ ≤ |f t|) :
    t.1 ∈ nonzeroIoo f := by
  have hne : f t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hft; linarith
  have ht0 : 0 < t := lt_of_le_of_ne (unitInterval.nonneg t) fun h0 ↦ hne (h0 ▸ hf0)
  exact ⟨⟨Subtype.coe_lt_coe.mpr ht0, Subtype.coe_lt_coe.mpr ht1⟩, hne⟩

private lemma finite_big_excursions {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {g : ℝ → ℝ} (hrep : IsResettingL2Rep f g) {θ : ℝ} (hθ : 0 < θ) :
    ({p : ℝ × ℝ | ∃ t : unitInterval, t < 1 ∧ θ ≤ |f t| ∧
      p = (excursionLeft f t, excursionRight f t)} : Set (ℝ × ℝ)).Finite := by
  let Big : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | ∃ t : unitInterval, t < 1 ∧ θ ≤ |f t| ∧
      p = (excursionLeft f t, excursionRight f t)}
  have hg_sq := integrableOn_sq_of_memLp hrep.1
  have hg1 := integrableOn_of_memLp_two hrep.1
  let E : ℝ := ∫ x in Set.Icc (0 : ℝ) 1, g x ^ 2
  have hE_nn : 0 ≤ E := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  let η_len : ℝ := θ ^ 2 / (E + 1)
  have hη_pos : 0 < η_len := by positivity
  have hlen_ge : ∀ p ∈ Big, η_len ≤ p.2 - p.1 := by
    rintro ⟨a, b⟩ ⟨t, ht1, hft, hab⟩
    have htU := mem_nonzeroIoo_of_lt_one_abs_ge hf0 ht1 hθ hft
    obtain ⟨ha0, hat, htb, hb1, _, _, _, _⟩ := excursion_interval_props hf0 hjump htU
    rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
    have hft_eq := excursion_integral_eq_apply hf0 hjump hrep htU hat.le htb
    let L : ℝ := excursionRight f t - excursionLeft f t
    have hab_pos : 0 < L := by dsimp only [L]; linarith
    let c : ℝ := Real.sqrt (L / (E + 1))
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hsub_ab : Set.Ioc (excursionLeft f t) t.1 ⊆ Set.Icc (0 : ℝ) 1 :=
      fun x hx ↦ ⟨ha0.trans hx.1.le, hx.2.trans t.2.2⟩
    have h1 : |f t| ≤ ∫ x in Set.Ioc (excursionLeft f t) t.1, |g x| := by
      rw [hft_eq, intervalIntegral.integral_of_le hat.le]
      exact abs_integral_le_integral_abs
    have hint_am : ∫ x in Set.Ioc (excursionLeft f t) t.1, |g x| ≤
        (c / 2) * (E + 1) + L / (2 * c) := by
      let maj_fn (x : ℝ) : ℝ := (c / 2) * g x ^ 2 + 1 / (2 * c)
      have hmaj1 : IntegrableOn (fun x ↦ (c / 2) * g x ^ 2) (Set.Ioc (excursionLeft f t) t.1)
          volume := (hg_sq.mono_set hsub_ab).const_mul (c / 2)
      have hmaj2 : IntegrableOn (fun _ : ℝ ↦ 1 / (2 * c)) (Set.Ioc (excursionLeft f t) t.1)
          volume := integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hle : ∫ x in Set.Ioc (excursionLeft f t) t.1, |g x| ≤
          ∫ x in Set.Ioc (excursionLeft f t) t.1, maj_fn x := by
        refine setIntegral_mono_on (hg1.mono_set hsub_ab).abs (hmaj1.add hmaj2)
          measurableSet_Ioc fun x _ ↦ ?_
        dsimp only [maj_fn]
        have hlin : 2 * c * |g x| ≤ c ^ 2 * g x ^ 2 + 1 := by
          nlinarith [sq_nonneg (c * |g x| - 1), sq_abs (g x)]
        exact ((le_div_iff₀' (by positivity : 0 < 2 * c)).mpr hlin).trans_eq
          (by field_simp [hc.ne'])
      dsimp only [maj_fn] at hle
      rw [integral_add hmaj1 hmaj2, integral_const_mul, setIntegral_const,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hat.le),
        smul_eq_mul] at hle
      have hmono_sq : ∫ x in Set.Ioc (excursionLeft f t) t.1, g x ^ 2 ≤ E :=
        setIntegral_mono_set hg_sq (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub_ab)
      have h2_le : (t.1 - excursionLeft f t) * (1 / (2 * c)) ≤ L / (2 * c) := by
        rw [div_eq_mul_one_div L (2 * c)]
        exact mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith [htb]) (by positivity)
      exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h2_le)
    have hE1_pos : 0 < E + 1 := by linarith [hE_nn]
    have hid : (c / 2) * (E + 1) + L / (2 * c) = Real.sqrt (L * (E + 1)) := by
      have hstep : (c / 2) * (E + 1) + L / (2 * c) = c * (E + 1) := by
        field_simp [hc.ne']
        nlinarith [Real.sq_sqrt (div_nonneg hab_pos.le hE1_pos.le),
          mul_div_cancel₀ L hE1_pos.ne']
      rw [hstep, show c * (E + 1) = Real.sqrt (L / (E + 1) * (E + 1) ^ 2) by
        rw [Real.sqrt_mul (div_nonneg hab_pos.le hE1_pos.le), Real.sqrt_sq hE1_pos.le]]
      congr 1; field_simp [hE1_pos.ne']
    have hθ_sq : θ ^ 2 ≤ L * (E + 1) :=
      (pow_le_pow_left₀ hθ.le (hft.trans (h1.trans (hint_am.trans_eq hid))) 2).trans_eq
        (Real.sq_sqrt (mul_nonneg hab_pos.le hE1_pos.le))
    exact (div_le_iff₀ hE1_pos).mpr hθ_sq
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊1 / η_len⌋₊ + 2)
  have hdisj : PairwiseDisjoint (s : Set (ℝ × ℝ)) (fun p ↦ Set.Ioo p.1 p.2) := by
    rintro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨t₁, ht₁1, hft₁, hp₁_eq⟩ := hs_sub hp₁
    obtain ⟨t₂, ht₂1, hft₂, hp₂_eq⟩ := hs_sub hp₂
    rcases excursion_eq_or_disjoint hf0 hjump (mem_nonzeroIoo_of_lt_one_abs_ge hf0 ht₁1 hθ hft₁)
        (mem_nonzeroIoo_of_lt_one_abs_ge hf0 ht₂1 hθ hft₂) with heq | hd
    · exact absurd (hp₁_eq.trans (heq.trans hp₂_eq.symm)) hne
    · rw [hp₁_eq, hp₂_eq]; exact hd
  have hsub_Icc : (⋃ p ∈ s, Set.Ioo p.1 p.2) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t, ht1, hft, hp_eq⟩ := hs_sub hp
    obtain ⟨ha0, _, _, hb1, _, _, _, _⟩ :=
      excursion_interval_props hf0 hjump (mem_nonzeroIoo_of_lt_one_abs_ge hf0 ht1 hθ hft)
    rw [hp_eq] at hxp
    exact ⟨ha0.trans hxp.1.le, hxp.2.le.trans hb1⟩
  have hvol_le : volume (⋃ p ∈ s, Set.Ioo p.1 p.2) ≤ 1 :=
    (measure_mono hsub_Icc).trans_eq (by simp [Real.volume_Icc])
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)] at hvol_le
  have hsum_enn : ∑ p ∈ s, ENNReal.ofReal η_len ≤ 1 := by
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans hvol_le
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (hlen_ge p (hs_sub hp))
  rw [Finset.sum_const, hs_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one] at hsum_enn
  have hreal_le : ((⌊1 / η_len⌋₊ + 2 : ℕ) : ℝ) * η_len ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hsum_enn
  have hgt1 : 1 < ((⌊1 / η_len⌋₊ + 2 : ℕ) : ℝ) * η_len := by
    have h1 := Nat.lt_floor_add_one (1 / η_len)
    have hmul := mul_lt_mul_of_pos_right h1 hη_pos
    rw [div_mul_cancel₀ 1 hη_pos.ne'] at hmul
    push_cast
    linarith
  linarith

private lemma tendsto_invSpeed_log_prod_exp_reset {r : ℝ≥0} (hr : 0 < r) {K : ℕ}
    {η : ℝ} (hη_pos : 0 < η) (len : Fin K → ℝ) {v_seq : ℕ → ℝ≥0∞}
    (hv_eq : ∀ n : ℕ, 1 ≤ n → v_seq n = ∏ j : Fin K,
      (ENNReal.ofReal (Real.exp (-(r : ℝ) * (n : ℝ) * len j)) *
        ENNReal.ofReal (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)))) :
    Tendsto (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (v_seq n))
      atTop (𝓝 ((-((r : ℝ) * ∑ j : Fin K, len j) : ℝ) : EReal)) := by
  obtain ⟨N_exp, hN_exp⟩ := exists_nat_gt (Real.log 2 / ((r : ℝ) * η))
  have hrR : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have h1_sub_pos (n : ℕ) (hn : max 1 (N_exp + 1) ≤ n) :
      (1 / 2 : ℝ) ≤ 1 - Real.exp (-(r : ℝ) * (n : ℝ) * η) := by
    have hn_gt : Real.log 2 / ((r : ℝ) * η) < (n : ℝ) := hN_exp.trans (by
      have : (N_exp : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
      linarith)
    have hmul : Real.log 2 < (r : ℝ) * (n : ℝ) * η := by
      linarith [(div_lt_iff₀ (mul_pos hrR hη_pos)).mp hn_gt]
    have hexp_lt : Real.exp (-(r : ℝ) * (n : ℝ) * η) < (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  let S_len : ℝ := ∑ j : Fin K, len j
  have hreal_tend : Tendsto (fun n : ℕ ↦
      -(r : ℝ) * S_len + (K : ℝ) * (n : ℝ)⁻¹ *
        Real.log (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)))
      atTop (𝓝 (-(r : ℝ) * S_len)) := by
    suffices h0 : Tendsto (fun n : ℕ ↦
        (K : ℝ) * (n : ℝ)⁻¹ * Real.log (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)))
        atTop (𝓝 0) by simpa using tendsto_const_nhds.add h0
    have hmaj_tend : Tendsto (fun n : ℕ ↦ ((K : ℝ) * Real.log 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine squeeze_zero_norm' ((eventually_ge_atTop (max 1 (N_exp + 1))).mono fun n hn ↦ ?_)
      hmaj_tend
    have hhalf := h1_sub_pos n hn
    have hle1 : 1 - Real.exp (-(r : ℝ) * (n : ℝ) * η) ≤ 1 := by
      linarith [Real.exp_pos (-(r : ℝ) * (n : ℝ) * η)]
    have hlog_le0 : Real.log (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)) ≤ 0 :=
      Real.log_nonpos (by linarith) hle1
    have hlog_ge : -Real.log 2 ≤ Real.log (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)) := by
      rw [← show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
      exact Real.log_le_log (by positivity) hhalf
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg K),
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), abs_of_nonpos hlog_le0]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (by ring)
  rw [show -((r : ℝ) * ∑ j : Fin K, len j) = -(r : ℝ) * S_len by dsimp only [S_len]; ring]
  refine (EReal.tendsto_coe.mpr hreal_tend).congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (N_exp + 1))] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1_pos : 0 < 1 - Real.exp (-(r : ℝ) * (n : ℝ) * η) := by linarith [h1_sub_pos n hn]
  rw [hv_eq n hn1]
  have hprod_real : (∏ j : Fin K,
      (ENNReal.ofReal (Real.exp (-(r : ℝ) * (n : ℝ) * len j)) *
        ENNReal.ofReal (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)))) =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (r : ℝ) * S_len) *
        (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)) ^ K) := by
    simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le h1_pos.le,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 3; dsimp only [S_len]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hval_pos : 0 < Real.exp (-(n : ℝ) * (r : ℝ) * S_len) *
      (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η)) ^ K :=
    mul_pos (Real.exp_pos _) (pow_pos h1_pos K)
  rw [hprod_real, invSpeed_mul_log_eq_of_pos hnpos,
    ENNReal.log_pos_real (ENNReal.ofReal_pos.mpr hval_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hval_pos.le, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    Real.log_mul (Real.exp_pos _).ne' (pow_pos h1_pos K).ne', Real.log_exp, Real.log_pow]
  field_simp [hnpos.ne']

private lemma le_liminf_of_rate_ge_and_mul_le {u_seq v_seq w_seq : ℕ → ℝ≥0∞}
    (hu_top : ∀ n, u_seq n ≠ ⊤) (hv_top : ∀ n, v_seq n ≠ ⊤)
    (hw_ge : ∀ᶠ n in atTop, u_seq n * v_seq n ≤ w_seq n)
    {c_pen : ℝ} {I_B I_tot : ℝ≥0∞}
    (hrate_ge : -(I_tot : EReal) ≤ (c_pen : EReal) + -(I_B : EReal))
    (hlow_B : -(I_B : EReal) ≤ liminf (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (u_seq n)) atTop)
    (hv_tend : Tendsto (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (v_seq n))
      atTop (𝓝 (c_pen : EReal))) :
    -(I_tot : EReal) ≤ liminf (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (w_seq n)) atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.mp fun z hz ↦ ?_
  have hz' := lt_of_lt_of_le hz hrate_ge
  let z_B : ℝ := z - c_pen
  have hzB_lt : (z_B : EReal) < liminf (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (u_seq n)) atTop := by
    refine lt_of_lt_of_le ?_ hlow_B
    by_contra hge
    have hle := add_le_add (le_refl (c_pen : EReal)) (not_lt.mp hge)
    rw [← EReal.coe_add, show c_pen + z_B = z by dsimp only [z_B]; ring] at hle
    exact not_lt_of_ge hle hz'
  obtain ⟨z_mid, hz_lt_mid, hz_mid_lt⟩ := EReal.exists_between_coe_real hzB_lt
  let δ_gap : ℝ := (z_mid - z_B) / 2
  have hδ_gap : 0 < δ_gap := by dsimp only [δ_gap]; linarith [EReal.coe_lt_coe_iff.mp hz_lt_mid]
  have hev_v := (tendsto_order.mp hv_tend).1 ((c_pen - δ_gap : ℝ) : EReal)
    (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [← liminf_const (f := (atTop : Filter ℕ)) (z : EReal)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1, hw_ge, hev_v, eventually_lt_of_lt_liminf hz_mid_lt]
    with n hn1 hmap_ball hp_n hB_n
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hB_pos : u_seq n ≠ 0 := fun h0 ↦ by
    rw [invSpeed_mul_log_eq_of_pos hnpos, h0, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hnpos))] at hB_n
    exact not_lt_bot hB_n
  have hP_pos : v_seq n ≠ 0 := fun h0 ↦ by
    rw [invSpeed_mul_log_eq_of_pos hnpos, h0, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hnpos))] at hp_n
    exact not_lt_bot hp_n
  have hlog_mul : ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
      ENNReal.log (u_seq n * v_seq n) =
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (u_seq n) +
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (v_seq n) := by
    rw [ENNReal.log_pos_real (mul_ne_zero hB_pos hP_pos) (ENNReal.mul_ne_top (hu_top n) (hv_top n)),
      ENNReal.log_pos_real hB_pos (hu_top n), ENNReal.log_pos_real hP_pos (hv_top n),
      ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hB_pos (hu_top n)).ne'
        (ENNReal.toReal_pos hP_pos (hv_top n)).ne',
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]
  have hsum_gt : (z : EReal) ≤ ((c_pen - δ_gap : ℝ) : EReal) + (z_mid : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [δ_gap, z_B]
    linarith [EReal.coe_lt_coe_iff.mp hz_lt_mid]
  calc (z : EReal) ≤ ((c_pen - δ_gap : ℝ) : EReal) + (z_mid : EReal) := hsum_gt
    _ ≤ ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (v_seq n) +
          ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (u_seq n) :=
        add_le_add hp_n.le hB_n.le
    _ = ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (u_seq n * v_seq n) := by
        rw [add_comm, hlog_mul]
    _ ≤ ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (w_seq n) :=
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmap_ball)
          (EReal.coe_nonneg.mpr (invSpeed _ n).2)

private lemma prob_poisson_excursion_reset_eq {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0}
    {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω} (hν : IsPoissonProcess r ν P) {K : ℕ}
    {a b : Fin K → ℝ} {η : ℝ} (ha_nonneg : ∀ j, 0 ≤ a j)
    (hab'_lt : ∀ j, a j < b j - η) (hb'_lt_b : ∀ j, b j - η < b j)
    (hba_ord : ∀ {i j : Fin K}, i < j → b i ≤ a j) (n : ℕ) :
    P (⋂ j : Fin K, ({ω | ν ⟨(n : ℝ) * (b j - η),
          mul_nonneg (Nat.cast_nonneg n) ((ha_nonneg j).trans (hab'_lt j).le)⟩ ω -
        ν ⟨(n : ℝ) * a j, mul_nonneg (Nat.cast_nonneg n) (ha_nonneg j)⟩ ω = 0} ∩
      {ω | 1 ≤ ν ⟨(n : ℝ) * b j, mul_nonneg (Nat.cast_nonneg n)
          ((ha_nonneg j).trans ((hab'_lt j).trans (hb'_lt_b j)).le)⟩ ω -
        ν ⟨(n : ℝ) * (b j - η),
          mul_nonneg (Nat.cast_nonneg n) ((ha_nonneg j).trans (hab'_lt j).le)⟩ ω})) =
      ∏ j : Fin K, (ENNReal.ofReal (Real.exp (-(r : ℝ) * (n : ℝ) * (b j - η - a j))) *
        ENNReal.ofReal (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η))) := by
  let b' : Fin K → ℝ := fun j ↦ b j - η
  let tA (j : Fin K) : ℝ≥0 := ⟨(n : ℝ) * a j, mul_nonneg (Nat.cast_nonneg n) (ha_nonneg j)⟩
  let tB' (j : Fin K) : ℝ≥0 :=
    ⟨(n : ℝ) * b' j, mul_nonneg (Nat.cast_nonneg n) ((ha_nonneg j).trans (hab'_lt j).le)⟩
  let tB (j : Fin K) : ℝ≥0 := ⟨(n : ℝ) * b j,
    mul_nonneg (Nat.cast_nonneg n) ((ha_nonneg j).trans ((hab'_lt j).trans (hb'_lt_b j)).le)⟩
  let T : Fin (3 * K + 1) → ℝ≥0 := fun idx ↦
    if idx.1 = 0 then 0
    else
      let q := (idx.1 - 1) / 3
      let rem := (idx.1 - 1) % 3
      if hq : q < K then
        if rem = 0 then tA ⟨q, hq⟩ else if rem = 1 then tB' ⟨q, hq⟩ else tB ⟨q, hq⟩
      else 0
  have hT_0 : T ⟨0, Nat.zero_lt_succ _⟩ = 0 := by simp [T]
  have hT_1 (j : Fin K) : T ⟨3 * j.1 + 1, by omega⟩ = tA j := by simp [T, j.2]
  have hT_2 (j : Fin K) : T ⟨3 * j.1 + 2, by omega⟩ = tB' j := by
    have h : (3 * j.1 + 1) / 3 = j.1 := by omega
    simp [T, h, j.2]
  have hT_3 (j : Fin K) : T ⟨3 * j.1 + 3, by omega⟩ = tB j := by
    have h : (3 * j.1 + 2) / 3 = j.1 := by omega
    simp [T, h, j.2]
  have hT_mono : Monotone T := by
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    rcases eq_or_ne i.1 0 with hi0 | hi_pos
    · rw [show i.castSucc = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hi0, hT_0]; exact zero_le
    · let q := (i.1 - 1) / 3
      let rem := (i.1 - 1) % 3
      have hi_eq : i.1 - 1 = 3 * q + rem := by dsimp only [q, rem]; omega
      have hq_lt : q < K := by have := i.2; omega
      have hrem_cases : rem = 0 ∨ rem = 1 ∨ rem = 2 := by dsimp only [rem]; omega
      rcases hrem_cases with hr0 | hr1 | hr2
      · rw [show i.castSucc = ⟨3 * q + 1, by omega⟩ from
            Fin.ext (by simp only [Fin.val_castSucc]; omega),
          show i.succ = ⟨3 * q + 2, by omega⟩ from Fin.ext (by simp [Fin.val_succ]; omega),
          hT_1 ⟨q, hq_lt⟩, hT_2 ⟨q, hq_lt⟩]
        exact Subtype.coe_le_coe.mp
          (mul_le_mul_of_nonneg_left (hab'_lt ⟨q, hq_lt⟩).le (Nat.cast_nonneg n))
      · rw [show i.castSucc = ⟨3 * q + 2, by omega⟩ from
            Fin.ext (by simp only [Fin.val_castSucc]; omega),
          show i.succ = ⟨3 * q + 3, by omega⟩ from Fin.ext (by simp [Fin.val_succ]; omega),
          hT_2 ⟨q, hq_lt⟩, hT_3 ⟨q, hq_lt⟩]
        exact Subtype.coe_le_coe.mp
          (mul_le_mul_of_nonneg_left (hb'_lt_b ⟨q, hq_lt⟩).le (Nat.cast_nonneg n))
      · have hq1_lt : q + 1 < K := by have := i.2; omega
        rw [show i.castSucc = ⟨3 * q + 3, by omega⟩ from
            Fin.ext (by simp only [Fin.val_castSucc]; omega),
          show i.succ = ⟨3 * (q + 1) + 1, by omega⟩ from Fin.ext (by simp [Fin.val_succ]; omega),
          hT_3 ⟨q, hq_lt⟩, hT_1 ⟨q + 1, hq1_lt⟩]
        exact Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left
          (hba_ord (show (⟨q, hq_lt⟩ : Fin K) < ⟨q + 1, hq1_lt⟩ from Nat.lt_succ_self q))
          (Nat.cast_nonneg n))
  have hind_T := hν.hasIndepIncrements (3 * K) T hT_mono
  let idx1 (j : Fin K) : Fin (3 * K) := ⟨3 * j.1 + 1, by omega⟩
  let idx2 (j : Fin K) : Fin (3 * K) := ⟨3 * j.1 + 2, by omega⟩
  let S1 : Finset (Fin (3 * K)) := Finset.univ.image idx1
  let S2 : Finset (Fin (3 * K)) := Finset.univ.image idx2
  have hdisj_S12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j2, _, heq⟩ := Finset.mem_image.mp hx2
    have hval := congrArg Fin.val heq; dsimp only [idx1, idx2] at hval; omega
  let S_all : Finset (Fin (3 * K)) := S1 ∪ S2
  let target_set (i : Fin (3 * K)) : Set ℕ := if i.1 % 3 = 1 then {0} else Set.Ici 1
  have hidx1_ev (j : Fin K) :
      (fun ω ↦ ν (T (idx1 j).succ) ω - ν (T (idx1 j).castSucc) ω) ⁻¹' target_set (idx1 j) =
        {ω | ν (tB' j) ω - ν (tA j) ω = 0} := by
    have hs : (idx1 j).succ = ⟨3 * j.1 + 2, by omega⟩ := Fin.ext (by simp [idx1])
    have hrem : (idx1 j).1 % 3 = 1 := by dsimp only [idx1]; omega
    rw [show (idx1 j).castSucc = ⟨3 * j.1 + 1, by omega⟩ from rfl, hs, hT_1 j, hT_2 j]
    ext ω; simp [target_set, hrem]
  have hidx2_ev (j : Fin K) :
      (fun ω ↦ ν (T (idx2 j).succ) ω - ν (T (idx2 j).castSucc) ω) ⁻¹' target_set (idx2 j) =
        {ω | 1 ≤ ν (tB j) ω - ν (tB' j) ω} := by
    have hs : (idx2 j).succ = ⟨3 * j.1 + 3, by omega⟩ := Fin.ext (by simp [idx2])
    have hrem : (idx2 j).1 % 3 ≠ 1 := by dsimp only [idx2]; omega
    rw [show (idx2 j).castSucc = ⟨3 * j.1 + 2, by omega⟩ from rfl, hs, hT_2 j, hT_3 j]
    ext ω; simp [target_set, hrem]
  have hE_eq : (⋂ j : Fin K, ({ω | ν (tB' j) ω - ν (tA j) ω = 0} ∩
      {ω | 1 ≤ ν (tB j) ω - ν (tB' j) ω})) = ⋂ i ∈ S_all,
      (fun ω ↦ ν (T i.succ) ω - ν (T i.castSucc) ω) ⁻¹' target_set i := by
    ext ω; simp only [S_all, Finset.mem_union, Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun hω i hi ↦ ?_, fun hω j ↦ ?_⟩
    · rcases hi with hi1 | hi2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi1; rw [hidx1_ev j]; exact (hω j).1
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi2; rw [hidx2_ev j]; exact (hω j).2
    · have h1 := hω (idx1 j) (Or.inl (Finset.mem_image_of_mem idx1 (Finset.mem_univ j)))
      have h2 := hω (idx2 j) (Or.inr (Finset.mem_image_of_mem idx2 (Finset.mem_univ j)))
      rw [hidx1_ev j] at h1; rw [hidx2_ev j] at h2; exact ⟨h1, h2⟩
  rw [hE_eq, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_T S_all
    (sets := target_set) (fun _ _ ↦ .of_discrete), Finset.prod_union hdisj_S12]
  have hinj1 : Function.Injective idx1 := fun _ _ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [idx1] at hv; omega)
  have hinj2 : Function.Injective idx2 := fun _ _ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [idx2] at hv; omega)
  rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj1 h),
    Finset.prod_image (fun _ _ _ _ h ↦ hinj2 h), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  · rw [hidx1_ev j]
    have hst1 : tA j ≤ tB' j :=
      Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left (hab'_lt j).le (Nat.cast_nonneg n))
    change P ((fun ω ↦ ν (tB' j) ω - ν (tA j) ω) ⁻¹' {(0 : ℕ)}) = _
    have hlaw1 : P ((fun ω ↦ ν (tB' j) ω - ν (tA j) ω) ⁻¹' {(0 : ℕ)}) =
        poissonMeasure (r * (tB' j - tA j)) {0} :=
      (hν.hasLaw_sub hst1).measure_eq (measurableSet_singleton 0)
    have htA_coe : (tA j : ℝ) = (n : ℝ) * a j := rfl
    have htB'_coe : (tB' j : ℝ) = (n : ℝ) * (b j - η) := rfl
    rw [hlaw1, ProbabilityTheory.poissonMeasure_singleton]
    congr 1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      NNReal.coe_mul, NNReal.coe_sub hst1, htA_coe, htB'_coe]
    congr 1; ring
  · rw [hidx2_ev j]
    have hst2 : tB' j ≤ tB j :=
      Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left (hb'_lt_b j).le (Nat.cast_nonneg n))
    have hcompl_0 : ({ω | 1 ≤ ν (tB j) ω - ν (tB' j) ω} : Set Ω) =
        (fun ω ↦ ν (tB j) ω - ν (tB' j) ω) ⁻¹' ({0} : Set ℕ)ᶜ := by ext ω; simp; omega
    have hlaw2 : P ((fun ω ↦ ν (tB j) ω - ν (tB' j) ω) ⁻¹' ({0} : Set ℕ)ᶜ) =
        poissonMeasure (r * (tB j - tB' j)) ({0} : Set ℕ)ᶜ :=
      (hν.hasLaw_sub hst2).measure_eq .of_discrete
    have htB_coe : (tB j : ℝ) = (n : ℝ) * b j := rfl
    have htB'_coe : (tB' j : ℝ) = (n : ℝ) * (b j - η) := rfl
    rw [hcompl_0, hlaw2,
      measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
      ProbabilityTheory.poissonMeasure_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      NNReal.coe_mul, NNReal.coe_sub hst2, htB_coe, htB'_coe]
    rw [show -((r : ℝ) * ((n : ℝ) * b j - (n : ℝ) * (b j - η))) = -(r : ℝ) * (n : ℝ) * η by ring,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos _).le]

/-- **Local LDP Lower Bound (§3.1.3, `wr1.tex` lines 694–854)**:
for `0 < r`, any Wiener process `B` independent of a rate-`r` Poisson process `ν`, any
`u : Lp ℝ 1 unitLebesgue`, and any `ε > 0`,
`-(resettingRate r u : EReal) ≤ liminf_{n → ∞} n⁻¹ log P(dist(ξ_n, u) < ε)`. -/
theorem le_liminf_ball_rescaledWienerResetting {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    (u : Lp ℝ 1 unitLebesgue) {ε : ℝ} (hε : 0 < ε) :
    -(resettingRate r u : EReal) ≤
      liminf (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log
          ((P.map (rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous n))
            (Metric.ball u ε))) atTop := by
  have := hν.isProbabilityMeasure
  let ξ_lp := rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous
  let ξ_cad := rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous
  have hspeed_congr :
      liminf (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((P.map (ξ_lp n)) (Metric.ball u ε))) atTop =
      liminf (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log ((P.map (ξ_lp n)) (Metric.ball u ε))) atTop :=
    liminf_congr ((eventually_gt_atTop 0).mono fun n hn ↦
      (invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn) _).symm)
  rw [hspeed_congr]
  rcases eq_top_or_lt_top (resettingRate r u) with htop | hlt_top
  · simp [htop]
  rw [resettingRate_def, contractedRate_apply] at hlt_top ⊢
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  refine le_iInf fun f_orig ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hf_orig_eq ↦ EReal.neg_le.mp ?_
  rcases eq_top_or_lt_top (resettingRateCadlag r f_orig) with htop_f | hlt_f
  · simp [htop_f]
  have hf_ac0 := isResettingAC0_of_resettingRateCadlag_lt_top hlt_f
  let f : CadlagUnitInterval := normalizeAtOne f_orig
  have hf_eq_u : cadlagToLpOne f = u := (cadlagToLpOne_normalizeAtOne f_orig).trans hf_orig_eq
  have hrate_f_eq : resettingRateCadlag r f = resettingRateCadlag r f_orig :=
    resettingRateCadlag_normalizeAtOne_of_jump r hf_ac0.1 hf_ac0.2.1
  rw [← hrate_f_eq]
  have hf_lt : resettingRateCadlag r f < ⊤ := hrate_f_eq.trans_lt hlt_f
  obtain ⟨hf0, hjump⟩ := normalizeAtOne_jump_zero hf_ac0.1 hf_ac0.2.1
  have hcond_f : f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) := ⟨hf0, hjump⟩
  have hex_g : ∃ g : ℝ → ℝ, IsResettingL2Rep f g := by
    rw [resettingRateCadlag_def] at hf_lt
    split_ifs at hf_lt
    obtain ⟨g, hlt1⟩ := iInf_lt_iff.mp hf_lt
    obtain ⟨hg, _⟩ := iInf_lt_iff.mp hlt1
    exact ⟨g, hg⟩
  obtain ⟨g, hrep⟩ := hex_g
  have hrate_val := resettingRateCadlag_eq_of_isResettingL2Rep r hf0 hjump hrep
  have hLDP_B := hasLDP_rescaledBrownian_continuous hB hB_meas hB_cont
  let hfin_big := finite_big_excursions hf0 hjump hrep (show 0 < ε / 4 by positivity)
  let S : Finset (ℝ × ℝ) := hfin_big.toFinset
  have hmem_S {p : ℝ × ℝ} : p ∈ S ↔
      ∃ t : unitInterval, t < 1 ∧ ε / 4 ≤ |f t| ∧
        p = (excursionLeft f t, excursionRight f t) := hfin_big.mem_toFinset
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · -- Case `S = ∅`: `|f t| < ε / 4` everywhere on `[0, 1)`, so `{w_n ∈ ball 0 (ε / 4)}` suffices!
    have hnorm_u : dist (0 : Lp ℝ 1 unitLebesgue) u ≤ ε / 4 := by
      rw [← hf_eq_u, dist_lpOne_eq_integral_abs_sub]
      have hae : ∀ᵐ x ∂unitLebesgue,
          |((0 : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
            ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| ≤ ε / 4 := by
        have hnot1 : ∀ᵐ x ∂unitLebesgue, x ≠ 1 := by
          rw [ae_iff, unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
          have hsub : {x : ℝ | ¬ x ≠ 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} :=
            fun x hx ↦ not_not.mp hx.1
          exact le_antisymm ((measure_mono hsub).trans_eq (measure_singleton 1)) bot_le
        filter_upwards [Lp.coeFn_zero ℝ 1 unitLebesgue, cadlagToLpOne_coeFn f,
          ae_restrict_mem measurableSet_Icc, hnot1] with x h0x hfx hxIcc hxne1
        rw [h0x, hfx, Pi.zero_apply, zero_sub, abs_neg]
        have hlt1 : clampUnit x < 1 := by
          rw [clampUnit_of_mem hxIcc]
          exact Subtype.coe_lt_coe.mp (lt_of_le_of_ne hxIcc.2 hxne1)
        by_contra hgt
        have hge : ε / 4 ≤ |f (clampUnit x)| := le_of_lt (not_le.mp hgt)
        have hmem : (excursionLeft f (clampUnit x), excursionRight f (clampUnit x)) ∈ S :=
          hmem_S.mpr ⟨clampUnit x, hlt1, hge, rfl⟩
        exact Finset.notMem_empty _ (hS_empty ▸ hmem)
      calc ∫ x in Set.Icc (0 : ℝ) 1,
            |((0 : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
              ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x|
          ≤ ∫ _ : ℝ, (ε / 4 : ℝ) ∂unitLebesgue :=
            integral_mono_ae
              (((memLp_one_iff_integrable.mp (Lp.memLp _)).sub
                (memLp_one_iff_integrable.mp (Lp.memLp _))).abs)
              (integrable_const _) hae
        _ = ε / 4 := by simp
    have hlow0 := hLDP_B.lower_bound (Metric.ball (0 : C(unitInterval, ℝ)) (ε / 4))
      Metric.isOpen_ball
    have hinf0 : (⨅ w ∈ Metric.ball (0 : C(unitInterval, ℝ)) (ε / 4), cameronMartinRate w) = 0 :=
      le_antisymm ((iInf₂_le 0 (Metric.mem_ball_self (by positivity))).trans_eq
        cameronMartinRate_zero) bot_le
    rw [hinf0] at hlow0
    have h0_ge : -(resettingRateCadlag r f : EReal) ≤ -((0 : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr bot_le)
    refine h0_ge.trans (hlow0.trans (liminf_le_liminf ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)))
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.mpr (invSpeed _ n).2)
    rw [Measure.map_apply (measurable_rescaledBrownianPath hB_meas hB_cont n)
      Metric.isOpen_ball.measurableSet,
      Measure.map_apply (measurable_rescaledWienerResettingLpOne hB_meas hB_cont hν.measurable
        hν.monotone hν.right_continuous n) Metric.isOpen_ball.measurableSet]
    refine measure_mono fun ω hω ↦ ?_
    have hd_zero : dist (ξ_lp n ω) 0 ≤ ε / 2 := by
      have h0_cad : (0 : Lp ℝ 1 unitLebesgue) = cadlagToLpOne 0 := by
        ext1
        filter_upwards [Lp.coeFn_zero ℝ 1 unitLebesgue, cadlagToLpOne_coeFn 0] with x hx1 hx2
        rw [hx1, hx2]; rfl
      rw [h0_cad]
      refine (dist_cadlagToLpOne_le_dist _ _).trans ?_
      have h0_tr : (0 : CadlagUnitInterval) = resetTransformCadlag 0
          (monotone_rescaledLastResetTime (hν.monotone ω) (hν.right_continuous ω) n)
          (rightContinuous_rescaledLastResetTime (hν.right_continuous ω) n) :=
        DFunLike.ext _ _ fun t ↦ by simp
      rw [h0_tr]
      exact (dist_resetTransformCadlag_le _ 0 _ _).trans (by
        have hw : dist (rescaledBrownianPath B hB_cont n ω) 0 < ε / 4 := hω
        linarith)
    rw [Set.mem_preimage, Metric.mem_ball]
    linarith [dist_triangle (ξ_lp n ω) 0 u]
  · -- Case `S.Nonempty`: sort the `K ≥ 1` pairwise-disjoint excursion intervals
    have hθ4 : 0 < ε / 4 := by positivity
    have hp_props : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧
        Set.Ioo p.1 p.2 ⊆ nonzeroIoo f ∧
        ∀ s : unitInterval, p.1 ≤ s.1 → s.1 < p.2 → f s = ∫ x in p.1..s.1, g x := by
      intro p hp
      obtain ⟨t, ht1, hft, hp_eq⟩ := hmem_S.mp hp
      have htU := mem_nonzeroIoo_of_lt_one_abs_ge hf0 ht1 hθ4 hft
      obtain ⟨ha0, hat, htb, hb1, hsub, _, _, _⟩ := excursion_interval_props hf0 hjump htU
      rw [hp_eq]
      exact ⟨ha0, hat.trans htb, hb1, hsub,
        fun s has hsb ↦ excursion_integral_eq_apply hf0 hjump hrep htU has hsb⟩
    have hp_disj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
        Disjoint (Set.Ioo p₁.1 p₁.2) (Set.Ioo p₂.1 p₂.2) := by
      intro p₁ hp₁ p₂ hp₂ hne
      obtain ⟨t₁, ht₁1, hft₁, hp₁_eq⟩ := hmem_S.mp hp₁
      obtain ⟨t₂, ht₂1, hft₂, hp₂_eq⟩ := hmem_S.mp hp₂
      rcases excursion_eq_or_disjoint hf0 hjump
          (mem_nonzeroIoo_of_lt_one_abs_ge hf0 ht₁1 hθ4 hft₁)
          (mem_nonzeroIoo_of_lt_one_abs_ge hf0 ht₂1 hθ4 hft₂) with heq | hd
      · exact absurd (hp₁_eq.trans (heq.trans hp₂_eq.symm)) hne
      · rw [hp₁_eq, hp₂_eq]; exact hd
    have hfst_inj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
      intro p₁ hp₁ p₂ hp₂ heq_fst
      by_contra hne
      have hd := hp_disj p₁ hp₁ p₂ hp₂ hne
      have h1 := (hp_props p₁ hp₁).2.1
      have h2 := (hp_props p₂ hp₂).2.1
      let mid : ℝ := (p₁.1 + min p₁.2 p₂.2) / 2
      have hlt_min : p₁.1 < min p₁.2 p₂.2 := lt_min h1 (heq_fst ▸ h2)
      have hm1 : mid ∈ Set.Ioo p₁.1 p₁.2 :=
        ⟨by dsimp only [mid]; linarith,
          by dsimp only [mid]; linarith [min_le_left p₁.2 p₂.2]⟩
      have hm2 : mid ∈ Set.Ioo p₂.1 p₂.2 :=
        ⟨by dsimp only [mid]; rw [← heq_fst]; linarith,
          by dsimp only [mid]; linarith [min_le_right p₁.2 p₂.2]⟩
      exact Set.disjoint_left.mp hd hm1 hm2
    let S_fst : Finset ℝ := S.image Prod.fst
    let K : ℕ := S_fst.card
    have hK_eq : K = S.card := Finset.card_image_of_injOn hfst_inj
    have hK_pos : 0 < K := by rw [hK_eq]; exact Finset.card_pos.mpr hS_ne
    let a_emb : Fin K ↪o ℝ := S_fst.orderEmbOfFin rfl
    let a : Fin K → ℝ := fun j ↦ a_emb j
    have ha_mem_img (j : Fin K) : ∃ p ∈ S, p.1 = a j :=
      Finset.mem_image.mp (S_fst.orderEmbOfFin_mem rfl j)
    let p_of (j : Fin K) : ℝ × ℝ := (ha_mem_img j).choose
    have hp_of_mem (j : Fin K) : p_of j ∈ S := (ha_mem_img j).choose_spec.1
    have hp_of_fst (j : Fin K) : (p_of j).1 = a j := (ha_mem_img j).choose_spec.2
    let b : Fin K → ℝ := fun j ↦ (p_of j).2
    have hab_lt (j : Fin K) : a j < b j := by
      rw [← hp_of_fst j]; exact (hp_props _ (hp_of_mem j)).2.1
    have ha_nonneg (j : Fin K) : 0 ≤ a j := by
      rw [← hp_of_fst j]; exact (hp_props _ (hp_of_mem j)).1
    have hb_le_one (j : Fin K) : b j ≤ 1 := (hp_props _ (hp_of_mem j)).2.2.1
    have hIoo_sub (j : Fin K) : Set.Ioo (a j) (b j) ⊆ nonzeroIoo f := by
      rw [← hp_of_fst j]; exact (hp_props _ (hp_of_mem j)).2.2.2.1
    have hf_on_exc (j : Fin K) (s : unitInterval) (has : a j ≤ s.1) (hsb : s.1 < b j) :
        f s = ∫ x in (a j)..s.1, g x := by
      have hp := (hp_props _ (hp_of_mem j)).2.2.2.2 s
      rw [hp_of_fst j] at hp
      exact hp has hsb
    have hS_surj : ∀ p ∈ S, ∃ j : Fin K, a j = p.1 ∧ b j = p.2 := by
      intro p hp
      have hp_fst : p.1 ∈ (S_fst : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hp)
      rw [← Finset.range_orderEmbOfFin S_fst rfl] at hp_fst
      obtain ⟨j, hj⟩ := hp_fst
      have heq_p : p_of j = p := hfst_inj (hp_of_mem j) hp ((hp_of_fst j).trans hj)
      exact ⟨j, hj, congrArg Prod.snd heq_p⟩
    have hba_ord {i j : Fin K} (hij : i < j) : b i ≤ a j := by
      have hai_lt : a i < a j := a_emb.strictMono hij
      have hne_p : p_of i ≠ p_of j := fun h ↦
        hai_lt.ne ((hp_of_fst i).symm.trans ((congrArg Prod.fst h).trans (hp_of_fst j)))
      have hd := hp_disj (p_of i) (hp_of_mem i) (p_of j) (hp_of_mem j) hne_p
      rw [hp_of_fst i, hp_of_fst j] at hd
      by_contra hgt
      have hlt_bi : a j < b i := not_le.mp hgt
      let mid : ℝ := (a j + min (b i) (b j)) / 2
      have hmin : a j < min (b i) (b j) := lt_min hlt_bi (hab_lt j)
      have hm1 : mid ∈ Set.Ioo (a i) (b i) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_left (b i) (b j)]⟩
      have hm2 : mid ∈ Set.Ioo (a j) (b j) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_right (b i) (b j)]⟩
      exact Set.disjoint_left.mp hd hm1 hm2
    -- Choose buffer width `η > 0`
    obtain ⟨M_f, hMf⟩ := f.isCadlag.exists_abs_le
    have hg1 := integrableOn_of_memLp_two hrep.1
    let G_norm : ℝ := ∫ x in Set.Icc (0 : ℝ) 1, |g x|
    have hG_nn : 0 ≤ G_norm := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
    have hne_univ : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hK_pos⟩⟩
    let min_len : ℝ := Finset.univ.inf' hne_univ fun j ↦ (b j - a j) / 2
    have hmin_pos : 0 < min_len :=
      (Finset.lt_inf'_iff hne_univ).mpr fun j _ ↦ half_pos (sub_pos.mpr (hab_lt j))
    let C_buf : ℝ := 2 * G_norm + ε + max M_f 0 + 1
    have hCbuf_pos : 0 < C_buf := by dsimp only [C_buf]; linarith [hG_nn, le_max_right M_f 0]
    let η : ℝ := min min_len (ε / (8 * (K : ℝ) * C_buf))
    have hη_pos : 0 < η := lt_min hmin_pos
      (div_pos hε (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hK_pos)) hCbuf_pos))
    let b' : Fin K → ℝ := fun j ↦ b j - η
    have hab'_lt (j : Fin K) : a j < b' j := by
      have hle : η ≤ (b j - a j) / 2 :=
        (min_le_left _ _).trans (Finset.inf'_le (fun i ↦ (b i - a i) / 2) (Finset.mem_univ j))
      dsimp only [b']; linarith [hab_lt j]
    have hb'_lt_b (j : Fin K) : b' j < b j := by dsimp only [b']; linarith
    -- Construct `w_target` with derivative `g_tar := ∑ j, 1_{(a j, b' j]} g`
    let g_tar (x : ℝ) : ℝ := ∑ j : Fin K, (Set.Ioc (a j) (b' j)).indicator g x
    have hdisj_ab' : PairwiseDisjoint ((Finset.univ : Finset (Fin K)) : Set (Fin K))
        (fun j ↦ Set.Ioc (a j) (b' j)) := by
      intro i _ j _ hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
        linarith [hxi.2, hb'_lt_b i, hba_ord hlt, hxj.1]
      · exact absurd rfl hij
      · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
        linarith [hxj.2, hb'_lt_b j, hba_ord hgt, hxi.1]
    have hg_tar_eq_ind (x : ℝ) :
        g_tar x = (⋃ j : Fin K, Set.Ioc (a j) (b' j)).indicator g x := by
      by_cases hx : x ∈ ⋃ j : Fin K, Set.Ioc (a j) (b' j)
      · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hx
        rw [Set.indicator_of_mem hx]
        dsimp only [g_tar]
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hj₀ g
        · intro j _ hne
          exact Set.indicator_of_notMem
            (Set.disjoint_left.mp
              (hdisj_ab' (Finset.mem_coe.mpr (Finset.mem_univ j₀))
                (Finset.mem_coe.mpr (Finset.mem_univ j)) hne.symm) hj₀) g
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      · rw [Set.indicator_of_notMem hx]
        dsimp only [g_tar]
        refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hxj ↦ hx ?_) g
        exact Set.mem_iUnion.mpr ⟨j, hxj⟩
    have hmeas_U_ab' : MeasurableSet (⋃ j : Fin K, Set.Ioc (a j) (b' j)) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
    have hg_tar_lp : MemLp g_tar 2 unitLebesgue := by
      have heq_fn : g_tar = (⋃ j : Fin K, Set.Ioc (a j) (b' j)).indicator g :=
        funext hg_tar_eq_ind
      rw [heq_fn]
      exact MemLp.indicator hmeas_U_ab'.nullMeasurableSet hrep.1
    have hg_tar_int1 : IntegrableOn g_tar (Set.Icc (0 : ℝ) 1) volume :=
      integrableOn_of_memLp_two hg_tar_lp
    have hw_cont : Continuous (fun t : unitInterval ↦ ∫ x in (0 : ℝ)..t.1, g_tar x) := by
      have hint01 : IntervalIntegrable g_tar volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (hg_tar_int1.mono_set Set.Ioc_subset_Icc_self)
      have hcont0 := intervalIntegral.continuousOn_primitive_interval' hint01
        (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 1)
      rw [Set.uIcc_of_le zero_le_one] at hcont0
      exact hcont0.comp_continuous continuous_subtype_val fun t ↦ t.2
    let w_target : C(unitInterval, ℝ) := ⟨fun t ↦ ∫ x in (0 : ℝ)..t.1, g_tar x, hw_cont⟩
    have hw_norm_le : ‖w_target‖ ≤ G_norm := by
      rw [ContinuousMap.norm_le _ hG_nn]
      intro t
      change |∫ x in (0 : ℝ)..t.1, g_tar x| ≤ G_norm
      rw [intervalIntegral.integral_of_le t.2.1]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ x in Set.Ioc (0 : ℝ) t.1, |g_tar x|
          ≤ ∫ x in Set.Ioc (0 : ℝ) t.1, |g x| := by
            refine setIntegral_mono_on
              (hg_tar_int1.mono_set (Set.Ioc_subset_Icc_self.trans
                (Set.Icc_subset_Icc_right t.2.2))).abs
              (hg1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right t.2.2))).abs
              measurableSet_Ioc fun x _ ↦ ?_
            rw [hg_tar_eq_ind]
            by_cases hx : x ∈ ⋃ j : Fin K, Set.Ioc (a j) (b' j) <;> simp [hx]
        _ ≤ G_norm := setIntegral_mono_set hg1.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hx ↦ ⟨hx.1.le, hx.2.trans t.2.2⟩)
    have hcm_le : cameronMartinRate w_target ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, g x ^ 2) := by
      refine (cameronMartinRate_le_of_memLp hg_tar_lp fun _ ↦ rfl).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [setIntegral_nonzeroIcc_eq_nonzeroIoo]
      have hsub_tar : (⋃ j : Fin K, Set.Ioc (a j) (b' j)) ⊆ nonzeroIoo f := by
        intro x hx
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        exact hIoo_sub j ⟨hxj.1, hxj.2.trans_lt (hb'_lt_b j)⟩
      calc ∫ x in Set.Icc (0 : ℝ) 1, g_tar x ^ 2
          = ∫ x in (⋃ j : Fin K, Set.Ioc (a j) (b' j)) ∩ Set.Icc (0 : ℝ) 1, g x ^ 2 := by
            have heq_sq : (fun x ↦ g_tar x ^ 2) =
                (⋃ j : Fin K, Set.Ioc (a j) (b' j)).indicator (fun x ↦ g x ^ 2) := by
              ext x; rw [hg_tar_eq_ind]
              by_cases hx : x ∈ ⋃ j : Fin K, Set.Ioc (a j) (b' j) <;> simp [hx]
            rw [heq_sq, ← Measure.restrict_restrict hmeas_U_ab',
              setIntegral_indicator hmeas_U_ab', Measure.restrict_restrict hmeas_U_ab',
              Set.inter_comm]
        _ ≤ ∫ x in nonzeroIoo f, g x ^ 2 := by
            refine setIntegral_mono_set
              ((integrableOn_sq_of_memLp hrep.1).mono_set
                ((nonzeroIoo_subset_Ioo f).trans Set.Ioo_subset_Icc_self))
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun x hx ↦ hsub_tar hx.1)
    have hvol_sum_le : ∑ j : Fin K, (b' j - a j) ≤ (volume (nonzeroIcc f)).toReal := by
      rw [volume_nonzeroIcc_eq_volume_nonzeroIoo]
      have hsub_u : (⋃ j ∈ (Finset.univ : Finset (Fin K)), Set.Ioc (a j) (b' j)) ⊆
          nonzeroIoo f := by
        intro x hx
        obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hx
        exact hIoo_sub j ⟨hxj.1, hxj.2.trans_lt (hb'_lt_b j)⟩
      have hfin_vol : volume (nonzeroIoo f) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Icc])
          (measure_mono ((nonzeroIoo_subset_Ioo f).trans Set.Ioo_subset_Icc_self))
      have hmeas_le :
          volume (⋃ j ∈ (Finset.univ : Finset (Fin K)), Set.Ioc (a j) (b' j)) ≤
            volume (nonzeroIoo f) :=
        measure_mono hsub_u
      rw [measure_biUnion_finset hdisj_ab' (fun _ _ ↦ measurableSet_Ioc)] at hmeas_le
      have hto := ENNReal.toReal_mono hfin_vol hmeas_le
      rw [ENNReal.toReal_sum fun _ _ ↦ by simp [Real.volume_Ioc]] at hto
      refine le_trans ?_ hto
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab'_lt j).le)]
    -- Difference formula for `w_target`
    have hw_diff {u₁ u₂ : unitInterval} (hu12 : u₁ ≤ u₂) :
        w_target u₂ - w_target u₁ = ∫ x in Set.Ioc u₁.1 u₂.1, g_tar x := by
      change (∫ x in (0 : ℝ)..u₂.1, g_tar x) - (∫ x in (0 : ℝ)..u₁.1, g_tar x) = _
      have hi1 : IntervalIntegrable g_tar volume 0 u₁.1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le u₁.2.1).mpr
          (hg_tar_int1.mono_set (Set.Ioc_subset_Icc_self.trans
            (Set.Icc_subset_Icc_right u₁.2.2)))
      have hi2 : IntervalIntegrable g_tar volume u₁.1 u₂.1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Subtype.coe_le_coe.mpr hu12)).mpr
          (hg_tar_int1.mono_set (Set.Ioc_subset_Icc_self.trans
            (Set.Icc_subset_Icc u₁.2.1 u₂.2.2)))
      rw [sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm,
        intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr hu12)]
    -- Define the Poisson reset event `E_pois n`
    let tA (n : ℕ) (j : Fin K) : ℝ≥0 :=
      ⟨(n : ℝ) * a j, mul_nonneg (Nat.cast_nonneg n) (ha_nonneg j)⟩
    let tB' (n : ℕ) (j : Fin K) : ℝ≥0 :=
      ⟨(n : ℝ) * b' j, mul_nonneg (Nat.cast_nonneg n) ((ha_nonneg j).trans (hab'_lt j).le)⟩
    let tB (n : ℕ) (j : Fin K) : ℝ≥0 :=
      ⟨(n : ℝ) * b j, mul_nonneg (Nat.cast_nonneg n) ((ha_nonneg j).trans (hab_lt j).le)⟩
    let E_pois (n : ℕ) : Set Ω :=
      ⋂ j : Fin K, ({ω | ν (tB' n j) ω - ν (tA n j) ω = 0} ∩
        {ω | 1 ≤ ν (tB n j) ω - ν (tB' n j) ω})
    have hE_pois_comap (n : ℕ) :
        MeasurableSet[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ ν t ω) MeasurableSpace.pi]
          (E_pois n) :=
      MeasurableSet.iInter fun j ↦
        (measurableSet_comap_nu_sub (tB' n j) (tA n j) (measurableSet_singleton 0)).inter
          (measurableSet_comap_nu_sub (tB n j) (tB' n j) measurableSet_Ici)
    have hP_pois (n : ℕ) (_hn : 1 ≤ n) :
        P (E_pois n) = ∏ j : Fin K,
          (ENNReal.ofReal (Real.exp (-(r : ℝ) * (n : ℝ) * (b' j - a j))) *
            ENNReal.ofReal (1 - Real.exp (-(r : ℝ) * (n : ℝ) * η))) :=
      prob_poisson_excursion_reset_eq hν ha_nonneg hab'_lt hb'_lt_b hba_ord n
    --Deterministic trajectory approximation on `{w_n ∈ ball w_target (ε / 16)} ∩ E_pois n`
    let δ_w : ℝ := ε / 16
    have hδ_w : 0 < δ_w := by positivity
    have hevent_sub (n : ℕ) (hn : 1 ≤ n) :
        (rescaledBrownianPath B hB_cont n ⁻¹' Metric.ball w_target δ_w) ∩ E_pois n ⊆
          ξ_lp n ⁻¹' Metric.ball u ε := by
      rintro ω ⟨hw_ball, hω_pois⟩
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Set.mem_preimage, Metric.mem_ball, ← hf_eq_u]
      change dist (cadlagToLpOne (ξ_cad n ω)) (cadlagToLpOne f) < ε
      rw [dist_lpOne_eq_integral_abs_sub, ← unitLebesgue_def]
      let τ := rescaledLastResetTime ν n ω
      let w_ω := rescaledBrownianPath B hB_cont n ω
      have hw_dist : dist w_ω w_target < δ_w := hw_ball
      -- Key reset bounds on `τ s` for `ω ∈ E_pois n`
      have hτ_le_of_in (j : Fin K) (s : unitInterval) (has : a j < s.1) (hsb : s.1 ≤ b' j) :
          (τ s : ℝ) ≤ a j := by
        rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n s]
        have hnu0 : ν (tB' n j) ω - ν (tA n j) ω = 0 := (Set.mem_iInter.mp hω_pois j).1
        have hst_nu : ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω ≤ ν (tA n j) ω := by
          have hle_b' : ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω ≤ ν (tB' n j) ω :=
            hν.monotone ω (Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left hsb hnpos.le))
          omega
        have hlast_le : lastResetTime ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω ≤ tA n j :=
          (lastResetTime_le_iff (hν.monotone ω) (hν.right_continuous ω) _ _).mpr hst_nu
        have hlastR : (lastResetTime ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω : ℝ) ≤
            (n : ℝ) * a j := hlast_le
        calc (n : ℝ)⁻¹ * (lastResetTime ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω : ℝ)
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * a j) :=
              mul_le_mul_of_nonneg_left hlastR (inv_nonneg.mpr hnpos.le)
          _ = a j := inv_mul_cancel_left₀ hnpos.ne' (a j)
      have hτ_gt_of_past (j : Fin K) (s : unitInterval) (hbs : b j ≤ s.1) :
          b' j < (τ s : ℝ) := by
        rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n s]
        have hnu1 : 1 ≤ ν (tB n j) ω - ν (tB' n j) ω := (Set.mem_iInter.mp hω_pois j).2
        have hle_bs : ν (tB n j) ω ≤ ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω :=
          hν.monotone ω (Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left hbs hnpos.le))
        have hlt_nu : ν (tB' n j) ω < ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω := by omega
        have hlt_last : tB' n j < lastResetTime ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω :=
          (lt_lastResetTime_iff (hν.monotone ω) (hν.right_continuous ω) _ _).mpr hlt_nu
        have hltR : (n : ℝ) * b' j <
            (lastResetTime ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω : ℝ) := hlt_last
        calc b' j = (n : ℝ)⁻¹ * ((n : ℝ) * b' j) := (inv_mul_cancel_left₀ hnpos.ne' (b' j)).symm
          _ < (n : ℝ)⁻¹ * (lastResetTime ν ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩ ω : ℝ) :=
              mul_lt_mul_of_pos_left hltR (inv_pos.mpr hnpos)
      -- Pointwise comparison on `Ioo 0 1`
      let Buf : Set ℝ := ⋃ j : Fin K, Set.Ioc (b' j) (b j)
      have hBuf_meas : MeasurableSet Buf := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc
      let maj (x : ℝ) : ℝ := Buf.indicator (fun _ ↦ C_buf) x + 3 * ε / 8
      have hpt_bound : ∀ x (hx : x ∈ Set.Ioo (0 : ℝ) 1),
          |ξ_cad n ω ⟨x, hx.1.le, hx.2.le⟩ - f ⟨x, hx.1.le, hx.2.le⟩| ≤ maj x := by
        intro x hxIoo
        let s : unitInterval := ⟨x, hxIoo.1.le, hxIoo.2.le⟩
        have hξ_def : ξ_cad n ω s = w_ω s - w_ω (τ s) := rfl
        have hτ_le_s : τ s ≤ s := by
          change (τ s : ℝ) ≤ x
          rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n s]
          have hle : (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le hxIoo.1.le⟩ ω : ℝ) ≤
              (n : ℝ) * x :=
            lastResetTime_le_self (hν.monotone ω) (hν.right_continuous ω) _
          calc (n : ℝ)⁻¹ * (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le hxIoo.1.le⟩ ω : ℝ)
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * x) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnpos.le)
            _ = x := inv_mul_cancel_left₀ hnpos.ne' x
        by_cases hxBuf : x ∈ Buf
        · simp only [maj, Set.indicator_of_mem hxBuf]
          have hw_s : |w_ω s| ≤ G_norm + δ_w := by
            have h1 : |w_ω s - w_target s| ≤ δ_w :=
              (ContinuousMap.dist_apply_le_dist s).trans hw_dist.le
            have h2 : |w_target s| ≤ G_norm := (w_target.norm_coe_le_norm s).trans hw_norm_le
            linarith [abs_sub_abs_le_abs_sub (w_ω s) (w_target s)]
          have hw_τ : |w_ω (τ s)| ≤ G_norm + δ_w := by
            have h1 : |w_ω (τ s) - w_target (τ s)| ≤ δ_w :=
              (ContinuousMap.dist_apply_le_dist (τ s)).trans hw_dist.le
            have h2 : |w_target (τ s)| ≤ G_norm :=
              (w_target.norm_coe_le_norm (τ s)).trans hw_norm_le
            linarith [abs_sub_abs_le_abs_sub (w_ω (τ s)) (w_target (τ s))]
          have hf_s : |f s| ≤ max M_f 0 := (hMf s).trans (le_max_left M_f 0)
          rw [hξ_def]
          have htri1 := abs_sub (w_ω s - w_ω (τ s)) (f s)
          have htri2 := abs_sub (w_ω s) (w_ω (τ s))
          dsimp only [C_buf, δ_w] at *
          linarith
        · simp only [maj, Set.indicator_of_notMem hxBuf, zero_add]
          by_cases hxExc : ∃ j : Fin K, x ∈ Set.Ioc (a j) (b' j)
          · obtain ⟨j, hxj⟩ := hxExc
            have hτ_le_aj : (τ s : ℝ) ≤ a j := hτ_le_of_in j s hxj.1 hxj.2
            let aPt : unitInterval := ⟨a j, ha_nonneg j, (hab_lt j).le.trans (hb_le_one j)⟩
            have htar_gap : w_target aPt - w_target (τ s) = 0 := by
              rw [hw_diff (Subtype.coe_le_coe.mp hτ_le_aj)]
              have h0_on : ∀ y ∈ Set.Ioc (τ s : ℝ) (a j), g_tar y = 0 := by
                intro y hy
                rw [hg_tar_eq_ind]
                refine Set.indicator_of_notMem (fun hyU ↦ ?_) g
                obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hyU
                rcases lt_trichotomy i j with hlt | rfl | hgt
                · have hbi_le : b i ≤ s.1 := (hba_ord hlt).trans hxj.1.le
                  have hgt_b' := hτ_gt_of_past i s hbi_le
                  linarith [hy.1, hyi.2]
                · linarith [hy.2, hyi.1]
                · linarith [hy.2, hab_lt j, hba_ord hgt, hyi.1]
              exact (setIntegral_congr_fun measurableSet_Ioc h0_on).trans (by simp)
            have htar_exc : w_target s - w_target aPt = f s := by
              rw [hw_diff (Subtype.coe_le_coe.mp hxj.1.le),
                hf_on_exc j s hxj.1.le (hxj.2.trans_lt (hb'_lt_b j)),
                intervalIntegral.integral_of_le hxj.1.le]
              refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
              rw [hg_tar_eq_ind]
              have hy_mem : y ∈ ⋃ i : Fin K, Set.Ioc (a i) (b' i) :=
                Set.mem_iUnion.mpr ⟨j, ⟨hy.1, hy.2.trans hxj.2⟩⟩
              exact Set.indicator_of_mem hy_mem g
            have htar_tot : w_target s - w_target (τ s) = f s := by linarith
            rw [hξ_def, ← htar_tot]
            have h1 : |w_ω s - w_target s| ≤ δ_w :=
              (ContinuousMap.dist_apply_le_dist s).trans hw_dist.le
            have h2 : |w_ω (τ s) - w_target (τ s)| ≤ δ_w :=
              (ContinuousMap.dist_apply_le_dist (τ s)).trans hw_dist.le
            have htri : |(w_ω s - w_ω (τ s)) - (w_target s - w_target (τ s))| ≤
                |w_ω s - w_target s| + |w_ω (τ s) - w_target (τ s)| := by
              calc |(w_ω s - w_ω (τ s)) - (w_target s - w_target (τ s))|
                  = |(w_ω s - w_target s) - (w_ω (τ s) - w_target (τ s))| := by ring_nf
                _ ≤ |w_ω s - w_target s| + |w_ω (τ s) - w_target (τ s)| := abs_sub _ _
            dsimp only [δ_w] at *
            linarith
          · -- `x` is outside `⋃ Ioc (a j) (b j)`
            have hx_out : ∀ j : Fin K, x ∉ Set.Ioc (a j) (b j) := by
              intro j hxj
              rcases le_or_gt x (b' j) with hle | hgt
              · exact hxExc ⟨j, hxj.1, hle⟩
              · exact hxBuf (Set.mem_iUnion.mpr ⟨j, hgt, hxj.2⟩)
            have hfs_small : |f s| < ε / 4 := by
              by_contra hge
              have hge' : ε / 4 ≤ |f s| := not_lt.mp hge
              have hs_lt1 : s < 1 := hxIoo.2
              have hp_mem : (excursionLeft f s, excursionRight f s) ∈ S :=
                hmem_S.mpr ⟨s, hs_lt1, hge', rfl⟩
              obtain ⟨j, haj, hbj⟩ := hS_surj _ hp_mem
              have hsU : s.1 ∈ nonzeroIoo f :=
                ⟨hxIoo, fun h0 ↦ by rw [h0, abs_zero] at hge'; linarith⟩
              obtain ⟨_, hat, htb, _, _, _, _, _⟩ := excursion_interval_props hf0 hjump hsU
              dsimp only at haj hbj
              have hl_lt_s : excursionLeft f s < s.1 := hat
              have hs_lt_r : s.1 < excursionRight f s := htb
              exact hx_out j ⟨by linarith, by linarith⟩
            have htar_zero : w_target s - w_target (τ s) = 0 := by
              rw [hw_diff hτ_le_s]
              have h0_on : ∀ y ∈ Set.Ioc (τ s : ℝ) x, g_tar y = 0 := by
                intro y hy
                rw [hg_tar_eq_ind]
                refine Set.indicator_of_notMem (fun hyU ↦ ?_) g
                obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hyU
                have hx_not_i := hx_out i
                rcases le_or_gt x (a i) with hle_a | hgt_a
                · linarith [hy.2, hyi.1]
                · have hbi_lt_x : b i < x := by
                    by_contra hle_b
                    exact hx_not_i ⟨hgt_a, not_lt.mp hle_b⟩
                  have hgt_b' := hτ_gt_of_past i s hbi_lt_x.le
                  linarith [hy.1, hyi.2]
              exact (setIntegral_congr_fun measurableSet_Ioc h0_on).trans (by simp)
            rw [hξ_def]
            have hξ_small : |w_ω s - w_ω (τ s)| ≤ 2 * δ_w := by
              have h1 : |w_ω s - w_target s| ≤ δ_w :=
                (ContinuousMap.dist_apply_le_dist s).trans hw_dist.le
              have h2 : |w_ω (τ s) - w_target (τ s)| ≤ δ_w :=
                (ContinuousMap.dist_apply_le_dist (τ s)).trans hw_dist.le
              calc |w_ω s - w_ω (τ s)|
                  = |(w_ω s - w_target s) - (w_ω (τ s) - w_target (τ s)) +
                      (w_target s - w_target (τ s))| := by ring_nf
                _ = |(w_ω s - w_target s) - (w_ω (τ s) - w_target (τ s))| := by
                    rw [htar_zero, add_zero]
                _ ≤ |w_ω s - w_target s| + |w_ω (τ s) - w_target (τ s)| := abs_sub _ _
                _ ≤ 2 * δ_w := by linarith
            have htri := abs_sub (w_ω s - w_ω (τ s)) (f s)
            dsimp only [δ_w] at *
            linarith
      -- Integrate the pointwise bound over `unitLebesgue`
      have hmaj_int : Integrable maj unitLebesgue :=
        ((integrable_const C_buf).indicator hBuf_meas).add (integrable_const _)
      have hae_maj : ∀ᵐ x ∂unitLebesgue,
          |((cadlagToLpOne (ξ_cad n ω) : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
            ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| ≤ maj x := by
        have hIoo_ae : ∀ᵐ x ∂unitLebesgue, x ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [ae_iff, unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
          have hsub : {x : ℝ | x ∉ Set.Ioo (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ)} ∪ {1} := by
            intro x ⟨hnot, hx0, hx1⟩
            rcases eq_or_lt_of_le hx0 with rfl | hpos
            · exact Or.inl rfl
            · rcases eq_or_lt_of_le hx1 with rfl | hlt1
              · exact Or.inr rfl
              · exact absurd ⟨hpos, hlt1⟩ hnot
          exact le_antisymm ((measure_mono hsub).trans
            ((measure_union_le _ _).trans_eq (by simp))) bot_le
        filter_upwards [cadlagToLpOne_coeFn (ξ_cad n ω), cadlagToLpOne_coeFn f,
          hIoo_ae] with x h1 h2 hxIoo
        rw [h1, h2, clampUnit_of_mem ⟨hxIoo.1.le, hxIoo.2.le⟩]
        exact hpt_bound x hxIoo
      have hint_le := integral_mono_ae
        (((memLp_one_iff_integrable.mp (Lp.memLp _)).sub
          (memLp_one_iff_integrable.mp (Lp.memLp _))).abs)
        hmaj_int hae_maj
      have hBuf_vol : unitLebesgue.real Buf ≤ (K : ℝ) * η := by
        rw [Measure.real, unitLebesgue_def, Measure.restrict_apply hBuf_meas]
        have hle_sum : volume (Buf ∩ Set.Icc (0 : ℝ) 1) ≤
            ∑ j : Fin K, volume (Set.Ioc (b' j) (b j)) :=
          (measure_mono Set.inter_subset_left).trans
            ((measure_iUnion_le _).trans (by rw [tsum_fintype]))
        have hsum_val : ∑ j : Fin K, volume (Set.Ioc (b' j) (b j)) =
            ENNReal.ofReal ((K : ℝ) * η) := by
          have heach (j : Fin K) : volume (Set.Ioc (b' j) (b j)) = ENNReal.ofReal η := by
            rw [Real.volume_Ioc]; dsimp only [b']; ring_nf
          simp_rw [heach]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_sum.trans_eq hsum_val)).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg K) hη_pos.le))
      have hmaj_val : ∫ x, maj x ∂unitLebesgue < ε := by
        dsimp only [maj]
        have huniv_real : unitLebesgue.real Set.univ = 1 := by
          rw [Measure.real, unitLebesgue_univ, ENNReal.toReal_one]
        rw [integral_add ((integrable_const C_buf).indicator hBuf_meas) (integrable_const _),
          integral_indicator hBuf_meas, setIntegral_const, integral_const, huniv_real,
          smul_eq_mul, smul_eq_mul, one_mul]
        have hbuf_small : unitLebesgue.real Buf * C_buf ≤ ε / 8 := by
          calc unitLebesgue.real Buf * C_buf
              ≤ ((K : ℝ) * η) * C_buf := mul_le_mul_of_nonneg_right hBuf_vol hCbuf_pos.le
            _ ≤ ((K : ℝ) * (ε / (8 * (K : ℝ) * C_buf))) * C_buf :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg K)) hCbuf_pos.le
            _ = ε / 8 := by
                have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
                field_simp [hKne, hCbuf_pos.ne']
        linarith
      exact hint_le.trans_lt hmaj_val
    -- Combine Schilder's lower bound on `Metric.ball w_target δ_w` with `P (E_pois n)`
    have hlow_B := hLDP_B.lower_bound (Metric.ball w_target δ_w) Metric.isOpen_ball
    have hinf_B_le : (⨅ w ∈ Metric.ball w_target δ_w, cameronMartinRate w) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, g x ^ 2) :=
      (iInf₂_le w_target (Metric.mem_ball_self hδ_w)).trans hcm_le
    have hpois_log_tend := tendsto_invSpeed_log_prod_exp_reset hr hη_pos (fun j ↦ b' j - a j)
      hP_pois
    have hrate_ge :
        -(resettingRateCadlag r f : EReal) ≤
          ((-((r : ℝ) * ∑ j : Fin K, (b' j - a j)) : ℝ) : EReal) +
            -((⨅ w ∈ Metric.ball w_target δ_w, cameronMartinRate w : ℝ≥0∞) : EReal) := by
      rw [hrate_val]
      have hfin_vol : volume (nonzeroIcc f) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (nonzeroIcc_subset_Icc f))
      have hvol_eq : (r : ℝ≥0∞) * volume (nonzeroIcc f) =
          ENNReal.ofReal ((r : ℝ) * (volume (nonzeroIcc f)).toReal) := by
        rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hfin_vol]
      have hpen_le : ENNReal.ofReal ((r : ℝ) * ∑ j : Fin K, (b' j - a j)) ≤
          (r : ℝ≥0∞) * volume (nonzeroIcc f) := by
        rw [hvol_eq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvol_sum_le r.coe_nonneg)
      have hsum_enn := add_le_add hpen_le hinf_B_le
      have hnn_pen : 0 ≤ (r : ℝ) * ∑ j : Fin K, (b' j - a j) :=
        mul_nonneg r.coe_nonneg (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hab'_lt j).le)
      have hc := EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum_enn)
      have hrhs : -(((ENNReal.ofReal ((r : ℝ) * ∑ j : Fin K, (b' j - a j)) +
            ⨅ w ∈ Metric.ball w_target δ_w, cameronMartinRate w) : ℝ≥0∞) : EReal) =
          ((-((r : ℝ) * ∑ j : Fin K, (b' j - a j)) : ℝ) : EReal) +
            -((⨅ w ∈ Metric.ball w_target δ_w, cameronMartinRate w : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_add, EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot _))
          (Or.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg, EReal.coe_ennreal_ofReal,
          max_eq_left hnn_pen, ← EReal.coe_neg]
      exact hc.trans_eq hrhs
    refine le_liminf_of_rate_ge_and_mul_le (fun _ ↦ measure_ne_top _ _)
      (fun _ ↦ measure_ne_top _ _) ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
      hrate_ge hlow_B hpois_log_tend
    rw [Measure.map_apply (measurable_rescaledWienerResettingLpOne hB_meas hB_cont hν.measurable
      hν.monotone hν.right_continuous n) Metric.isOpen_ball.measurableSet,
      Measure.map_apply (measurable_rescaledBrownianPath hB_meas hB_cont n)
        Metric.isOpen_ball.measurableSet,
      ← indepFun_rescaledBrownianPath_nu_measure_inter hB_cont hindep n
        Metric.isOpen_ball.measurableSet (hE_pois_comap n)]
    exact measure_mono (hevent_sub n hn1)

end Papers.arxiv_2512_06325
