module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Expansiveness for
   flows on noncompact spaces", arXiv:2510.13224, https://arxiv.org/abs/2510.13224. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13224.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Dowker's Insertion Lemma and Preliminary Flow Lemmas

Formalization of Section 2 of *Expansiveness for flows on noncompact spaces* (`arXiv:2510.13224`):
- Dowker's insertion theorem on metric spaces (`dowker_insertion`) and its consequences for
  separating closed sets and constructing strongly dominated positive gauges (`StronglyLt`).
- Isolation of singularities, restriction of rescaling-expansive flows to regular orbits,
  decomposition over closed invariant clopen unions, local triviality of balls, uniform local
  orbit continuity, discrete bi-infinite shadowing, and variable-scale separating/spanning
  cardinality comparisons.

## Main declarations

- `Papers.arxiv_2510_13224.dowker_insertion`: Dowker's insertion lemma on metric spaces.
- `Papers.arxiv_2510_13224.exists_posCont_disjoint_closed`: positive continuous separation of
  disjoint closed sets.
- `Papers.arxiv_2510_13224.exists_posCont_stronglyLt`: existence of `γ ≪ ρ` in `C^+(X)`.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_singSet_isolated`: singularities of a
  topological expansive flow are isolated points.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_restrict_compl_singSet`: restriction of a
  rescaling expansive flow to regular points is topological expansive.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_iff_union`: topological expansivity on a
  disjoint union of two closed invariant sets.
- `Papers.arxiv_2510_13224.exists_posCont_iInter_ball_subset_singleton`: positive gauge
  `r ∈ C^+(X)` with `⋂ t, ϕ t '' ball x (r x) ⊆ {x}` when singularities are isolated.
- `Papers.arxiv_2510_13224.exists_posCont_sup_dist_lt`: uniform short-time displacement bound for
  topological expansive flows.
- `Papers.arxiv_2510_13224.exists_posCont_sSup_dist_lt`: explicit supremum form of Lemma 2.6
  (`sup_{|η| ≤ α(x)} d(ϕ_η(x), x) < δ(x)`).
- `Papers.arxiv_2510_13224.exists_posCont_piecewise_orbit_close`: bi-infinite discrete shadowing
  criterion for topological expansive flows.
- `Papers.arxiv_2510_13224.exists_posCont_varSep_div_le_varSpan_div`: comparison
  `S(t, δ, K) / β(t, δ, K) ≤ R(t, δ', K) / β(t, δ', K)`.
- `Papers.arxiv_2510_13224.exists_posCont_varSpan_div_le_varSep_div`: comparison
  `R(t, δ, K) / β(t, δ, K) ≤ S(t, δ', K) / β(t, δ', K)`.

## Source correspondence

Corresponds to Section 2 of `expansiveness_flows_noncompact_spaces_arXiv1.tex` (`arXiv:2510.13224`):
- `\label{alacran}`: `isTopologicalExpansiveFlow_singSet_isolated`.
- `\label{meta}`: `isTopologicalExpansiveFlow_restrict_compl_singSet`.
- `\label{chuzo}`: `isTopologicalExpansiveFlow_iff_union`.
- `\label{dl}`: `dowker_insertion`.
- `\label{pura}`: `exists_posCont_iInter_ball_subset_singleton`.
- `\label{mcoy}`: `exists_posCont_sup_dist_lt`.
- `\label{power}`: `exists_posCont_stronglyLt`.
- `\label{p1}`: `exists_posCont_piecewise_orbit_close`.
- `\label{le2}`: `exists_posCont_varSep_div_le_varSpan_div`.
- `\label{le1}`: `exists_posCont_varSpan_div_le_varSep_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13224

open Set Filter Topology ENNReal

/-! ### Dowker's insertion lemma on metric spaces -/

section Dowker

private noncomputable def squashReal (t : ℝ) : ℝ :=
  t / (1 + |t|)

private noncomputable def unsquashReal (s : ℝ) : ℝ :=
  s / (1 - |s|)

private lemma squashReal_continuous : Continuous squashReal := by
  unfold squashReal
  refine continuous_id.div (continuous_const.add continuous_abs) fun t ↦ ?_
  positivity

private lemma abs_squashReal_lt_one (t : ℝ) : |squashReal t| < 1 := by
  rw [squashReal, abs_div, abs_of_pos (by positivity : 0 < 1 + |t|),
    div_lt_one (by positivity)]
  linarith [abs_nonneg t]

private lemma squashReal_strictMono : StrictMono squashReal := by
  intro a b hab
  unfold squashReal
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
  · linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith

private lemma unsquashReal_squashReal (t : ℝ) : unsquashReal (squashReal t) = t := by
  have h1 : 0 < 1 + |t| := by positivity
  have h2 : |squashReal t| = |t| / (1 + |t|) := by
    rw [squashReal, abs_div, abs_of_pos h1]
  rw [unsquashReal, h2, squashReal]
  have h3 : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by
    field_simp [h1.ne']
    ring
  rw [h3]
  field_simp [h1.ne']

private lemma unsquashReal_continuousAt {s : ℝ} (hs : |s| < 1) :
    ContinuousAt unsquashReal s := by
  have hpos : 0 < 1 - |s| := sub_pos.mpr hs
  unfold unsquashReal
  exact continuousAt_id.div (continuousAt_const.sub continuous_abs.continuousAt) hpos.ne'

private lemma unsquashReal_lt_of_lt_squash {s a : ℝ} (hs : |s| < 1) (hsa : s < squashReal a) :
    unsquashReal s < a := by
  rw [← unsquashReal_squashReal a]
  have h1 : 0 < 1 - |s| := sub_pos.mpr hs
  have h2 : 0 < 1 - |squashReal a| := sub_pos.mpr (abs_squashReal_lt_one a)
  unfold unsquashReal
  rw [div_lt_div_iff₀ h1 h2]
  rcases le_total 0 s with hs0 | hs0 <;> rcases le_total 0 (squashReal a) with ha0 | ha0
  · rw [abs_of_nonneg hs0, abs_of_nonneg ha0]; nlinarith
  · linarith
  · rw [abs_of_nonpos hs0] at h1
    rw [abs_of_nonneg ha0] at h2
    rw [abs_of_nonpos hs0, abs_of_nonneg ha0]
    nlinarith [mul_nonneg ha0 h1.le, mul_nonpos_of_nonpos_of_nonneg hs0 h2.le]
  · rw [abs_of_nonpos hs0, abs_of_nonpos ha0]; nlinarith

private lemma lt_unsquashReal_of_squash_lt {s a : ℝ} (hs : |s| < 1) (has : squashReal a < s) :
    a < unsquashReal s := by
  rw [← unsquashReal_squashReal a]
  have h1 : 0 < 1 - |squashReal a| := sub_pos.mpr (abs_squashReal_lt_one a)
  have h2 : 0 < 1 - |s| := sub_pos.mpr hs
  unfold unsquashReal
  rw [div_lt_div_iff₀ h1 h2]
  rcases le_total 0 (squashReal a) with ha0 | ha0 <;> rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonneg ha0, abs_of_nonneg hs0]; nlinarith
  · linarith
  · rw [abs_of_nonpos ha0] at h1
    rw [abs_of_nonneg hs0] at h2
    rw [abs_of_nonpos ha0, abs_of_nonneg hs0]
    nlinarith [mul_nonneg hs0 h1.le, mul_nonpos_of_nonpos_of_nonneg ha0 h2.le]
  · rw [abs_of_nonpos ha0, abs_of_nonpos hs0]; nlinarith

/-- Dowker's insertion lemma on a metric space `X`: if `γ` is upper semicontinuous, `β` is lower
semicontinuous, and `γ x < β x` for all `x : X`, then there exists a continuous `α : C(X, ℝ)`
such that `γ x < α x` and `α x < β x` for all `x : X`. -/
theorem dowker_insertion {X : Type*} [MetricSpace X] {γ β : X → ℝ}
    (hγ : UpperSemicontinuous γ) (hβ : LowerSemicontinuous β) (hlt : ∀ x : X, γ x < β x) :
    ∃ α : C(X, ℝ), ∀ x : X, γ x < α x ∧ α x < β x := by
  classical
  let q : ℕ → ℝ := fun n ↦ match Encodable.decode₂ ℚ n with
    | some r => (r : ℝ)
    | none => 0
  let U : ℕ → Set X := fun n ↦ {x : X | γ x < q n ∧ q n < β x}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    have heq : U n = (γ ⁻¹' Set.Iio (q n)) ∩ (β ⁻¹' Set.Ioi (q n)) := by
      ext x; simp [U]
    rw [heq]
    exact (upperSemicontinuous_iff_isOpen_preimage.mp hγ (q n)).inter
      (lowerSemicontinuous_iff_isOpen_preimage.mp hβ (q n))
  have hU_cover : ∀ x : X, ∃ n : ℕ, x ∈ U n := fun x ↦ by
    obtain ⟨r, hγr, hrβ⟩ := exists_rat_btwn (hlt x)
    refine ⟨Encodable.encode r, ?_⟩
    simp [U, q, Encodable.decode₂_encode, hγr, hrβ]
  let w : ℕ → X → ℝ := fun n x ↦
    if (U n)ᶜ = ∅ then 1 else min 1 (Metric.infDist x (U n)ᶜ)
  have hw_cont : ∀ n : ℕ, Continuous (w n) := fun n ↦ by
    dsimp [w]
    split_ifs
    · exact continuous_const
    · exact continuous_const.min (Metric.continuous_infDist_pt _)
  have hw_nonneg : ∀ n x, 0 ≤ w n x := fun n x ↦ by
    dsimp [w]
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one Metric.infDist_nonneg
  have hw_le_one : ∀ n x, w n x ≤ 1 := fun n x ↦ by
    dsimp [w]
    split_ifs
    · exact le_rfl
    · exact min_le_left 1 _
  have hw_pos_iff : ∀ n x, 0 < w n x ↔ x ∈ U n := fun n x ↦ by
    dsimp [w]
    split_ifs with hempty
    · have huniv : U n = Set.univ := compl_empty_iff.mp hempty
      simp [huniv]
    · have hne : (U n)ᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
      rw [lt_min_iff, and_iff_right zero_lt_one,
        ← (hU_open n).isClosed_compl.notMem_iff_infDist_pos hne, Set.notMem_compl_iff]
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hnum_sum : ∀ x : X, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * w n x * squashReal (q n)) :=
    fun x ↦ Summable.of_norm_bounded hgeom fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (pow_pos (by positivity) n), abs_of_nonneg (hw_nonneg n x)]
      calc (1 / 2 : ℝ) ^ n * w n x * |squashReal (q n)|
          ≤ (1 / 2 : ℝ) ^ n * 1 * 1 := by
            gcongr
            · exact hw_le_one n x
            · exact (abs_squashReal_lt_one (q n)).le
        _ = (1 / 2 : ℝ) ^ n := by ring
  have hden_sum : ∀ x : X, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * w n x) :=
    fun x ↦ Summable.of_norm_bounded hgeom fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (pow_pos (by positivity) n), abs_of_nonneg (hw_nonneg n x)]
      calc (1 / 2 : ℝ) ^ n * w n x ≤ (1 / 2 : ℝ) ^ n * 1 := by gcongr; exact hw_le_one n x
        _ = (1 / 2 : ℝ) ^ n := mul_one _
  let num : X → ℝ := fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * w n x * squashReal (q n)
  let den : X → ℝ := fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * w n x
  have hnum_cont : Continuous num := by
    refine continuous_tsum (fun n ↦ ((continuous_const.mul (hw_cont n)).mul continuous_const))
      hgeom fun n x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (pow_pos (by positivity) n), abs_of_nonneg (hw_nonneg n x)]
    calc (1 / 2 : ℝ) ^ n * w n x * |squashReal (q n)|
        ≤ (1 / 2 : ℝ) ^ n * 1 * 1 := by
          gcongr
          · exact hw_le_one n x
          · exact (abs_squashReal_lt_one (q n)).le
      _ = (1 / 2 : ℝ) ^ n := by ring
  have hden_cont : Continuous den := by
    refine continuous_tsum (fun n ↦ continuous_const.mul (hw_cont n)) hgeom fun n x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos (by positivity) n), abs_of_nonneg (hw_nonneg n x)]
    calc (1 / 2 : ℝ) ^ n * w n x ≤ (1 / 2 : ℝ) ^ n * 1 := by gcongr; exact hw_le_one n x
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  have hden_pos : ∀ x : X, 0 < den x := fun x ↦ by
    obtain ⟨n₀, hn₀⟩ := hU_cover x
    have hterm : 0 < (1 / 2 : ℝ) ^ n₀ * w n₀ x :=
      mul_pos (pow_pos (by positivity) n₀) ((hw_pos_iff n₀ x).mpr hn₀)
    exact lt_of_lt_of_le hterm ((hden_sum x).le_tsum n₀ fun k _ ↦
      mul_nonneg (pow_nonneg (by positivity) k) (hw_nonneg k x))
  have hratio_btwn : ∀ x : X, squashReal (γ x) < num x / den x ∧
      num x / den x < squashReal (β x) := fun x ↦ by
    obtain ⟨n₀, hn₀⟩ := hU_cover x
    rw [lt_div_iff₀ (hden_pos x), div_lt_iff₀ (hden_pos x)]
    have hmul_lo : squashReal (γ x) * den x =
        ∑' n : ℕ, (1 / 2 : ℝ) ^ n * w n x * squashReal (γ x) := by
      dsimp [den]
      rw [← tsum_mul_left]
      congr 1 with n
      ring
    have hmul_hi : squashReal (β x) * den x =
        ∑' n : ℕ, (1 / 2 : ℝ) ^ n * w n x * squashReal (β x) := by
      dsimp [den]
      rw [← tsum_mul_left]
      congr 1 with n
      ring
    refine ⟨?_, ?_⟩
    · rw [hmul_lo]
      refine ((hden_sum x).mul_right (squashReal (γ x))).tsum_lt_tsum (i := n₀) (fun n ↦ ?_) ?_
        (hnum_sum x)
      · rcases eq_or_lt_of_le (hw_nonneg n x) with h0 | hpos
        · simp [← h0]
        · have hxU : x ∈ U n := (hw_pos_iff n x).mp hpos
          exact mul_le_mul_of_nonneg_left (squashReal_strictMono hxU.1).le
            (mul_nonneg (pow_nonneg (by positivity) n) (hw_nonneg n x))
      · exact mul_lt_mul_of_pos_left (squashReal_strictMono hn₀.1)
          (mul_pos (pow_pos (by positivity) n₀) ((hw_pos_iff n₀ x).mpr hn₀))
    · rw [hmul_hi]
      refine (hnum_sum x).tsum_lt_tsum (i := n₀) (fun n ↦ ?_) ?_
        ((hden_sum x).mul_right (squashReal (β x)))
      · rcases eq_or_lt_of_le (hw_nonneg n x) with h0 | hpos
        · simp [← h0]
        · have hxU : x ∈ U n := (hw_pos_iff n x).mp hpos
          exact mul_le_mul_of_nonneg_left (squashReal_strictMono hxU.2).le
            (mul_nonneg (pow_nonneg (by positivity) n) (hw_nonneg n x))
      · exact mul_lt_mul_of_pos_left (squashReal_strictMono hn₀.2)
          (mul_pos (pow_pos (by positivity) n₀) ((hw_pos_iff n₀ x).mpr hn₀))
  have hratio_abs : ∀ x : X, |num x / den x| < 1 := fun x ↦ by
    obtain ⟨hlo, hhi⟩ := hratio_btwn x
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · linarith [(abs_lt.mp (abs_squashReal_lt_one (γ x))).1]
    · linarith [(abs_lt.mp (abs_squashReal_lt_one (β x))).2]
  have hα_cont : Continuous (fun x : X ↦ unsquashReal (num x / den x)) := by
    have hdiv_cont : Continuous (fun x : X ↦ num x / den x) :=
      hnum_cont.div hden_cont fun z ↦ (hden_pos z).ne'
    rw [continuous_iff_continuousAt]
    intro x
    exact ContinuousAt.comp (g := unsquashReal) (f := fun z ↦ num z / den z)
      (unsquashReal_continuousAt (hratio_abs x)) (hdiv_cont.continuousAt (x := x))
  refine ⟨⟨fun x ↦ unsquashReal (num x / den x), hα_cont⟩, fun x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hratio_btwn x
  exact ⟨lt_unsquashReal_of_squash_lt (hratio_abs x) hlo,
    unsquashReal_lt_of_lt_squash (hratio_abs x) hhi⟩

/-- Disjoint closed subsets `A` and `B` of a metric space `X` admit a separating positive
continuous gauge `δ̂ ∈ C^+(X)` whose open balls around `A` avoid `B` and vice versa. -/
theorem exists_posCont_disjoint_closed {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hdisj : Disjoint A B) :
    ∃ δ : PosContMap X,
      (∀ a ∈ A, Disjoint (Metric.ball a (δ.1 a)) B) ∧
      (∀ b ∈ B, Disjoint (Metric.ball b (δ.1 b)) A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨posContConst 1 zero_lt_one, by simp, fun b _ ↦ by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨posContConst 1 zero_lt_one, fun a _ ↦ by simp, by simp⟩
  refine ⟨⟨⟨fun x ↦ (Metric.infDist x A + Metric.infDist x B) / 2,
    ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B)).div_const 2⟩,
    fun x ↦ ?_⟩, ?_, ?_⟩
  · have hpos : 0 < Metric.infDist x A + Metric.infDist x B := by
      by_contra! hle
      have hA0 : Metric.infDist x A = 0 :=
        le_antisymm (by linarith [Metric.infDist_nonneg (x := x) (s := B)]) Metric.infDist_nonneg
      have hB0 : Metric.infDist x B = 0 :=
        le_antisymm (by linarith [Metric.infDist_nonneg (x := x) (s := A)]) Metric.infDist_nonneg
      have hxA : x ∈ A := hA.mem_iff_infDist_zero hAne |>.mpr hA0
      have hxB : x ∈ B := hB.mem_iff_infDist_zero hBne |>.mpr hB0
      exact Set.disjoint_left.mp hdisj hxA hxB
    exact half_pos hpos
  · intro a ha
    rw [Set.disjoint_left]
    intro y hy hyB
    rw [Metric.mem_ball, dist_comm] at hy
    have ha0 : Metric.infDist a A = 0 := Metric.infDist_zero_of_mem ha
    have hinfB : 0 < Metric.infDist a B :=
      (hB.notMem_iff_infDist_pos hBne).mp (Set.disjoint_left.mp hdisj ha)
    have hlt : dist a y < Metric.infDist a B := by
      change dist a y < (Metric.infDist a A + Metric.infDist a B) / 2 at hy
      rw [ha0, zero_add] at hy
      linarith
    exact not_le_of_gt hlt (Metric.infDist_le_dist_of_mem hyB)
  · intro b hb
    rw [Set.disjoint_left]
    intro y hy hyA
    rw [Metric.mem_ball, dist_comm] at hy
    have hb0 : Metric.infDist b B = 0 := Metric.infDist_zero_of_mem hb
    have hinfA : 0 < Metric.infDist b A :=
      (hA.notMem_iff_infDist_pos hAne).mp (Set.disjoint_right.mp hdisj hb)
    have hlt : dist b y < Metric.infDist b A := by
      change dist b y < (Metric.infDist b A + Metric.infDist b B) / 2 at hy
      rw [hb0, add_zero] at hy
      linarith
    exact not_le_of_gt hlt (Metric.infDist_le_dist_of_mem hyA)

/-- Lemma 2.7 (strong domination): for every metric space `X` and `ρ ∈ C^+(X)`, there exists
`γ ∈ C^+(X)` such that `γ ≪ ρ`, i.e., `dist x y < γ x → γ x < ρ y`. -/
theorem exists_posCont_stronglyLt {X : Type*} [MetricSpace X] (ρ : PosContMap X) :
    ∃ γ : PosContMap X, StronglyLt γ ρ := by
  let S : X → Set ℝ := fun x ↦
    {r : ℝ | 0 < r ∧ r ≤ ρ.1 x ∧ ∀ y : X, dist x y < r → r < ρ.1 y}
  have hS_ne : ∀ x : X, (S x).Nonempty := fun x ↦ by
    obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.mp (ρ.1.continuousAt x)
      (ρ.1 x / 2) (half_pos (ρ.2 x))
    let r := min (r₀ / 2) (ρ.1 x / 2)
    refine ⟨r, lt_min (half_pos hr₀) (half_pos (ρ.2 x)),
      (min_le_right _ _).trans (half_lt_self (ρ.2 x)).le, fun y hy ↦ ?_⟩
    have hy0 : dist y x < r₀ := by
      rw [dist_comm]
      exact lt_of_lt_of_le hy ((min_le_left _ _).trans (half_lt_self hr₀).le)
    have hdist : dist (ρ.1 y) (ρ.1 x) < ρ.1 x / 2 := hball hy0
    rw [Real.dist_eq, abs_lt] at hdist
    have hr_le : r ≤ ρ.1 x / 2 := min_le_right _ _
    linarith
  have hS_bdd : ∀ x : X, BddAbove (S x) := fun x ↦ ⟨ρ.1 x, fun _ hr ↦ hr.2.1⟩
  let β : X → ℝ := fun x ↦ sSup (S x)
  have hβ_pos : ∀ x : X, 0 < β x := fun x ↦ by
    obtain ⟨r, hr⟩ := hS_ne x
    exact lt_of_lt_of_le hr.1 (le_csSup (hS_bdd x) hr)
  have hβ_lsc : LowerSemicontinuous β := by
    intro x c hc
    obtain ⟨r, hrS, hcr⟩ := exists_lt_of_lt_csSup (hS_ne x) hc
    let ε := min r ((r - c) / 2)
    have hε : 0 < ε := lt_min hrS.1 (half_pos (sub_pos.mpr hcr))
    filter_upwards [Metric.ball_mem_nhds x hε] with x' hx'
    rw [Metric.mem_ball] at hx'
    let r' := r - dist x' x
    have hcr' : c < r' := by
      have hx'1 : dist x' x < (r - c) / 2 := lt_of_lt_of_le hx' (min_le_right _ _)
      change c < r - dist x' x
      linarith
    have hr'_pos : 0 < r' := by
      have hx'r : dist x' x < r := lt_of_lt_of_le hx' (min_le_left _ _)
      change 0 < r - dist x' x
      linarith
    have hr'_S : r' ∈ S x' := by
      refine ⟨hr'_pos, ?_, fun y hy ↦ ?_⟩
      · have hx'x : dist x x' < r := by
          rw [dist_comm]
          exact lt_of_lt_of_le hx' (min_le_left _ _)
        have hr_lt := hrS.2.2 x' hx'x
        change r - dist x' x ≤ ρ.1 x'
        linarith [dist_nonneg (x := x') (y := x)]
      · have hxy : dist x y < r := by
          calc dist x y ≤ dist x x' + dist x' y := dist_triangle x x' y
            _ = dist x' x + dist x' y := by rw [dist_comm x x']
            _ < dist x' x + r' := add_lt_add_right hy _
            _ = r := by dsimp [r']; ring
        have hr_lt := hrS.2.2 y hxy
        dsimp [r']
        linarith [dist_nonneg (x := x') (y := x)]
    exact lt_of_lt_of_le hcr' (le_csSup (hS_bdd x') hr'_S)
  obtain ⟨α, hα⟩ := dowker_insertion continuous_const.upperSemicontinuous hβ_lsc hβ_pos
  refine ⟨⟨α, fun x ↦ (hα x).1⟩, fun x y hxy ↦ ?_⟩
  obtain ⟨r, hrS, hαr⟩ := exists_lt_of_lt_csSup (hS_ne x) (hα x).2
  exact lt_trans hαr (hrS.2.2 y (lt_trans hxy hαr))

end Dowker

/-! ### Section 2 lemmas on topological expansivity and variable-scale counts -/

section Section2Lemmas

variable {X : Type*} [MetricSpace X]

/-- Lemma 2.1: Every singularity of a topological expansive flow `ϕ` on a metric space `X` is an
isolated point of `X`. -/
theorem isTopologicalExpansiveFlow_singSet_isolated {ϕ : Flow ℝ X}
    (hϕ : IsTopologicalExpansiveFlow ϕ) {σ : X} (hσ : σ ∈ singSet ϕ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball σ r = {σ} := by
  obtain ⟨δ, hδ⟩ := hϕ 1 zero_lt_one
  refine ⟨δ.1 σ, δ.2 σ, ?_⟩
  ext x
  simp only [Metric.mem_ball, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx, δ.2 σ]⟩
  have hmem := hδ σ x (fun _ ↦ 0) continuous_const rfl fun t ↦ by
    rw [hσ t, ϕ.map_zero_apply, dist_comm]
    exact hx
  obtain ⟨t, _, htx⟩ := hmem
  rw [hσ t] at htx
  exact htx.symm

/-- Lemma 2.2: If `ϕ` is rescaling expansive on `X`, then its restriction `ϕ|_{X \ Sing(ϕ)}` to
regular orbits is topological expansive. -/
theorem isTopologicalExpansiveFlow_restrict_compl_singSet {ϕ : Flow ℝ X}
    (hϕ : IsRescalingExpansiveFlow ϕ) :
    IsTopologicalExpansiveFlow (ϕ.restrict (isInvariant_compl_singSet ϕ)) := by
  intro ε hε
  obtain ⟨δ, hδ⟩ := hϕ ε hε
  have hpos : ∀ x : {z : X // z ∈ (singSet ϕ)ᶜ}, 0 < δ.1 x.1 := fun x ↦ by
    have hnonneg := δ.2.1 x.1
    have hne : δ.1 x.1 ≠ 0 := fun h0 ↦ x.2 ((δ.2.2 x.1).mp h0)
    exact lt_of_le_of_ne hnonneg hne.symm
  refine ⟨⟨δ.1.comp ⟨Subtype.val, continuous_subtype_val⟩, hpos⟩, fun x y α hα h0 hdist ↦ ?_⟩
  obtain ⟨t, ht, htx⟩ := hδ x.1 y.1 α hα h0 fun t ↦ (hdist t).le
  exact ⟨t, ht, Subtype.ext htx⟩

/-- Lemma 2.3: If `X = A ∪ B` is a disjoint union of closed invariant subsets, then `ϕ` is
topological expansive if and only if `ϕ|_A` and `ϕ|_B` are topological expansive. -/
theorem isTopologicalExpansiveFlow_iff_union {ϕ : Flow ℝ X} {A B : Set X}
    (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hA_inv : IsInvariant (fun t x ↦ ϕ t x) A) (hB_inv : IsInvariant (fun t x ↦ ϕ t x) B)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Set.univ) :
    IsTopologicalExpansiveFlow ϕ ↔
      IsTopologicalExpansiveFlow (ϕ.restrict hA_inv) ∧
      IsTopologicalExpansiveFlow (ϕ.restrict hB_inv) := by
  classical
  refine ⟨fun h ↦ ⟨h.restrict hA_inv, h.restrict hB_inv⟩, fun ⟨hA, hB⟩ ε hε ↦ ?_⟩
  obtain ⟨δA, hδA⟩ := hA ε hε
  obtain ⟨δB, hδB⟩ := hB ε hε
  obtain ⟨δsep, hsepA, hsepB⟩ := exists_posCont_disjoint_closed hA_closed hB_closed hdisj
  let f : X → ℝ := fun x ↦
    if hxA : x ∈ A then min (δA.1 ⟨x, hxA⟩) (δsep.1 x)
    else if hxB : x ∈ B then min (δB.1 ⟨x, hxB⟩) (δsep.1 x)
    else 1
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    have hxAB : x ∈ A ∪ B := by rw [hunion]; trivial
    rcases hxAB with hxA | hxB
    · have hnotB : x ∉ B := Set.disjoint_left.mp hdisj hxA
      have hopenA : A ∈ 𝓝 x := by
        have hcompl : Bᶜ = A := by
          ext z
          simp only [Set.mem_compl_iff]
          refine ⟨fun hz ↦ ?_, fun hz ↦ Set.disjoint_left.mp hdisj hz⟩
          have hzAB : z ∈ A ∪ B := by rw [hunion]; trivial
          exact hzAB.resolve_right hz
        rw [← hcompl]
        exact hB_closed.isOpen_compl.mem_nhds hnotB
      have hcontA : ContinuousAt (fun z : A ↦ min (δA.1 z) (δsep.1 z.1)) ⟨x, hxA⟩ :=
        (δA.1.continuousAt ⟨x, hxA⟩).min ((δsep.1.continuousAt x).comp continuousAt_subtype_val)
      rw [Metric.continuousAt_iff] at hcontA ⊢
      intro r hr
      obtain ⟨d, hd, hball⟩ := hcontA r hr
      obtain ⟨d', hd', hsub⟩ := Metric.mem_nhds_iff.mp hopenA
      refine ⟨min d d', lt_min hd hd', fun y hy ↦ ?_⟩
      have hyA : y ∈ A := hsub (lt_of_lt_of_le hy (min_le_right _ _))
      have hyd : dist (⟨y, hyA⟩ : A) ⟨x, hxA⟩ < d :=
        lt_of_lt_of_le hy (min_le_left _ _)
      have h1 := hball hyd
      dsimp only at h1
      simpa [f, hxA, hyA] using h1
    · have hnotA : x ∉ A := Set.disjoint_right.mp hdisj hxB
      have hopenB : B ∈ 𝓝 x := by
        have hcompl : Aᶜ = B := by
          ext z
          simp only [Set.mem_compl_iff]
          refine ⟨fun hz ↦ ?_, fun hz ↦ Set.disjoint_right.mp hdisj hz⟩
          have hzAB : z ∈ A ∪ B := by rw [hunion]; trivial
          exact hzAB.resolve_left hz
        rw [← hcompl]
        exact hA_closed.isOpen_compl.mem_nhds hnotA
      have hcontB : ContinuousAt (fun z : B ↦ min (δB.1 z) (δsep.1 z.1)) ⟨x, hxB⟩ :=
        (δB.1.continuousAt ⟨x, hxB⟩).min ((δsep.1.continuousAt x).comp continuousAt_subtype_val)
      rw [Metric.continuousAt_iff] at hcontB ⊢
      intro r hr
      obtain ⟨d, hd, hball⟩ := hcontB r hr
      obtain ⟨d', hd', hsub⟩ := Metric.mem_nhds_iff.mp hopenB
      refine ⟨min d d', lt_min hd hd', fun y hy ↦ ?_⟩
      have hyB : y ∈ B := hsub (lt_of_lt_of_le hy (min_le_right _ _))
      have hyd : dist (⟨y, hyB⟩ : B) ⟨x, hxB⟩ < d :=
        lt_of_lt_of_le hy (min_le_left _ _)
      have hy_notA : y ∉ A := Set.disjoint_right.mp hdisj hyB
      have h1 := hball hyd
      dsimp only at h1
      simpa [f, hnotA, hxB, hy_notA, hyB] using h1
  have hf_pos : ∀ x : X, 0 < f x := fun x ↦ by
    dsimp [f]
    split_ifs with hxA hxB
    · exact lt_min (δA.2 _) (δsep.2 x)
    · exact lt_min (δB.2 _) (δsep.2 x)
    · exact zero_lt_one
  refine ⟨⟨⟨f, hf_cont⟩, hf_pos⟩, fun x y α hα h0 hdist ↦ ?_⟩
  have hxAB : x ∈ A ∪ B := by rw [hunion]; trivial
  rcases hxAB with hxA | hxB
  · have hy_mem : ∀ t : ℝ, ϕ (α t) y ∈ A := fun t ↦ by
      have hxt : ϕ t x ∈ A := hA_inv t hxA
      have hd := hdist t
      have hle : f (ϕ t x) ≤ δsep.1 (ϕ t x) := by
        simp only [f, hxt, dite_true, min_le_right]
      have hball : ϕ (α t) y ∈ Metric.ball (ϕ t x) (δsep.1 (ϕ t x)) := by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le hd hle
      have hnotB : ϕ (α t) y ∉ B := Set.disjoint_left.mp (hsepA (ϕ t x) hxt) hball
      have hAB : ϕ (α t) y ∈ A ∪ B := by rw [hunion]; trivial
      exact hAB.resolve_right hnotB
    have hyA : y ∈ A := by
      have := hy_mem 0
      rwa [h0, ϕ.map_zero_apply] at this
    obtain ⟨t, ht, htx⟩ := hδA ⟨x, hxA⟩ ⟨y, hyA⟩ α hα h0 fun t ↦ by
      have hxt : ϕ t x ∈ A := hA_inv t hxA
      have hd := hdist t
      have hle : f (ϕ t x) ≤ δA.1 ⟨ϕ t x, hxt⟩ := by
        simp only [f, hxt, dite_true, min_le_left]
      exact lt_of_lt_of_le hd hle
    exact ⟨t, ht, congrArg Subtype.val htx⟩
  · have hy_mem : ∀ t : ℝ, ϕ (α t) y ∈ B := fun t ↦ by
      have hxt : ϕ t x ∈ B := hB_inv t hxB
      have hnotA : ϕ t x ∉ A := Set.disjoint_right.mp hdisj hxt
      have hd := hdist t
      have hle : f (ϕ t x) ≤ δsep.1 (ϕ t x) := by
        simp only [f, hnotA, hxt, dite_false, dite_true, min_le_right]
      have hball : ϕ (α t) y ∈ Metric.ball (ϕ t x) (δsep.1 (ϕ t x)) := by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le hd hle
      have hnotA' : ϕ (α t) y ∉ A := Set.disjoint_left.mp (hsepB (ϕ t x) hxt) hball
      have hAB : ϕ (α t) y ∈ A ∪ B := by rw [hunion]; trivial
      exact hAB.resolve_left hnotA'
    have hyB : y ∈ B := by
      have := hy_mem 0
      rwa [h0, ϕ.map_zero_apply] at this
    obtain ⟨t, ht, htx⟩ := hδB ⟨x, hxB⟩ ⟨y, hyB⟩ α hα h0 fun t ↦ by
      have hxt : ϕ t x ∈ B := hB_inv t hxB
      have hnotA : ϕ t x ∉ A := Set.disjoint_right.mp hdisj hxt
      have hd := hdist t
      have hle : f (ϕ t x) ≤ δB.1 ⟨ϕ t x, hxt⟩ := by
        simp only [f, hnotA, hxt, dite_false, dite_true, min_le_left]
      exact lt_of_lt_of_le hd hle
    exact ⟨t, ht, congrArg Subtype.val htx⟩

/-- Lemma 2.5: If all singularities of `ϕ` are isolated points of `X`, then there exists
`r ∈ C^+(X)` such that `⋂ t : ℝ, ϕ t '' Metric.ball x (r x) ⊆ {x}` for all `x : X`. -/
theorem exists_posCont_iInter_ball_subset_singleton {ϕ : Flow ℝ X}
    (hiso : ∀ σ ∈ singSet ϕ, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball σ ρ = {σ}) :
    ∃ r : PosContMap X, ∀ x : X, (⋂ t : ℝ, ϕ t '' Metric.ball x (r.1 x)) ⊆ {x} := by
  classical
  by_cases hglob : ∃ x₀ : X, (⋂ t : ℝ, ϕ t '' Metric.ball x₀ 1).Nonempty
  · obtain ⟨x₀, z₀, hz₀⟩ := hglob
    choose ρ hρ_pos hρ_ball using hiso
    let S : X → Set ℝ := fun x ↦ {r : ℝ | 0 < r ∧ (⋂ t : ℝ, ϕ t '' Metric.ball x r).Nonempty}
    have hS_ne : ∀ x : X, (S x).Nonempty := fun x ↦ by
      refine ⟨dist x x₀ + 1, by positivity, z₀, ?_⟩
      rw [Set.mem_iInter] at hz₀ ⊢
      intro t
      obtain ⟨w, hw, rfl⟩ := hz₀ t
      refine ⟨w, ?_, rfl⟩
      rw [Metric.mem_ball] at hw ⊢
      calc dist w x ≤ dist w x₀ + dist x₀ x := dist_triangle w x₀ x
        _ < 1 + dist x x₀ := by rw [dist_comm x₀ x]; linarith
        _ = dist x x₀ + 1 := add_comm _ _
    have hS_bdd : ∀ x : X, BddBelow (S x) := fun _ ↦ ⟨0, fun _ hr ↦ hr.1.le⟩
    let β : X → ℝ := fun x ↦
      if hx : x ∈ singSet ϕ then ρ x hx else sInf (S x)
    have hβ_pos : ∀ x : X, 0 < β x := fun x ↦ by
      dsimp [β]
      split_ifs with hx
      · exact hρ_pos x hx
      · have hnonneg : 0 ≤ sInf (S x) := le_csInf (hS_ne x) fun _ hr ↦ hr.1.le
        refine lt_of_le_of_ne hnonneg fun h0 ↦ hx fun t ↦ ?_
        have hseq : ∀ n : ℕ, ∃ y : X, ∀ s : ℝ, dist (ϕ s y) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
          have hlt : sInf (S x) < 1 / ((n : ℝ) + 1) := by
            rw [← h0]; positivity
          obtain ⟨r, hrS, hr_lt⟩ := (csInf_lt_iff (hS_bdd x) (hS_ne x)).mp hlt
          obtain ⟨y, hy⟩ := hrS.2
          refine ⟨y, fun s ↦ ?_⟩
          rw [Set.mem_iInter] at hy
          obtain ⟨w, hw, hws⟩ := hy (-s)
          have hys : ϕ s y = w := by
            have := congrArg (ϕ s) hws
            rw [← ϕ.map_add, add_neg_cancel, ϕ.map_zero_apply] at this
            exact this.symm
          rw [hys]
          exact lt_trans (Metric.mem_ball.mp hw) hr_lt
        choose y hy using hseq
        have hy_lim0 : Tendsto y atTop (𝓝 x) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn ↦ ?_⟩
          have h1 := hy n 0
          rw [ϕ.map_zero_apply] at h1
          have hN' : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
            rw [div_lt_iff₀ hε] at this
            nlinarith
          exact lt_trans h1 hN'
        have hy_limt : Tendsto (fun n ↦ ϕ t (y n)) atTop (𝓝 x) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn ↦ ?_⟩
          have h1 := hy n t
          have hN' : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
            rw [div_lt_iff₀ hε] at this
            nlinarith
          exact lt_trans h1 hN'
        exact tendsto_nhds_unique ((ϕ.continuous_toFun t).continuousAt.tendsto.comp hy_lim0) hy_limt
    have hβ_lsc : LowerSemicontinuous β := by
      intro x c hc
      by_cases hx : x ∈ singSet ϕ
      · have hopen : {x} ∈ 𝓝 x := by
          rw [← hρ_ball x hx]
          exact Metric.ball_mem_nhds x (hρ_pos x hx)
        filter_upwards [hopen] with x' hx'
        rw [Set.mem_singleton_iff.mp hx']
        exact hc
      · have hopen_reg : (singSet ϕ)ᶜ ∈ 𝓝 x := (isClosed_singSet ϕ).isOpen_compl.mem_nhds hx
        let ε := β x - c
        have hε : 0 < ε := sub_pos.mpr hc
        filter_upwards [hopen_reg, Metric.ball_mem_nhds x (half_pos hε)] with x' hx' hx'_ball
        rw [Metric.mem_ball] at hx'_ball
        have hβx : β x = sInf (S x) := dite_eq_right hx
        have hβx' : β x' = sInf (S x') := dite_eq_right hx'
        rw [hβx']
        refine lt_of_lt_of_le (by change c < β x - ε / 2; dsimp [ε]; linarith)
          (le_csInf (hS_ne x') fun r hrS' ↦ ?_)
        have hrS : r + ε / 2 ∈ S x := by
          refine ⟨by linarith [hrS'.1], ?_⟩
          obtain ⟨y, hy⟩ := hrS'.2
          refine ⟨y, ?_⟩
          rw [Set.mem_iInter] at hy ⊢
          intro t
          obtain ⟨w, hw, hwt⟩ := hy t
          refine ⟨w, ?_, hwt⟩
          rw [Metric.mem_ball] at hw ⊢
          calc dist w x ≤ dist w x' + dist x' x := dist_triangle w x' x
            _ < r + ε / 2 := add_lt_add hw hx'_ball
        have hle := csInf_le (hS_bdd x) hrS
        rw [← hβx] at hle
        linarith
    obtain ⟨r, hr⟩ := dowker_insertion continuous_const.upperSemicontinuous hβ_lsc hβ_pos
    refine ⟨⟨r, fun x ↦ (hr x).1⟩, fun x y hy ↦ ?_⟩
    by_cases hx : x ∈ singSet ϕ
    · have hr_lt : r x < ρ x hx := by
        have h := (hr x).2
        simp only [β, dite_eq_left hx] at h
        exact h
      rw [Set.mem_iInter] at hy
      obtain ⟨w, hw, hw0⟩ := hy 0
      rw [ϕ.map_zero_apply] at hw0
      subst hw0
      rw [← hρ_ball x hx]
      exact Metric.ball_subset_ball hr_lt.le hw
    · exfalso
      have hr_lt : r x < sInf (S x) := by
        have h := (hr x).2
        simp only [β, dite_eq_right hx] at h
        exact h
      have hrS : r x ∈ S x := ⟨(hr x).1, y, hy⟩
      exact not_le_of_gt hr_lt (csInf_le (hS_bdd x) hrS)
  · have hempty : ∀ x₀ : X, (⋂ t : ℝ, ϕ t '' Metric.ball x₀ 1) = ∅ := fun x₀ ↦
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hglob ⟨x₀, hne⟩
    refine ⟨posContConst 1 zero_lt_one, fun x y hy ↦ ?_⟩
    exfalso
    rw [posContConst_apply, hempty x] at hy
    exact hy

/-- Lemma 2.6: If `ϕ` is a topological expansive flow on `X`, then for every `δ ∈ C^+(X)` there
exists `α ∈ C^+(X)` such that `dist (ϕ η x) x < δ x` whenever `|η| ≤ α x`. -/
theorem exists_posCont_sup_dist_lt {ϕ : Flow ℝ X} (hϕ : IsTopologicalExpansiveFlow ϕ)
    (δ : PosContMap X) :
    ∃ α : PosContMap X, ∀ (x : X) (η : ℝ), |η| ≤ α.1 x → dist (ϕ η x) x < δ.1 x := by
  classical
  have hiso := fun (σ : X) (hσ : σ ∈ singSet ϕ) ↦
    isTopologicalExpansiveFlow_singSet_isolated hϕ hσ
  obtain ⟨r, hr⟩ := exists_posCont_iInter_ball_subset_singleton hiso
  let δhat : PosContMap X := posContMin r δ
  choose ρ hρ_pos hρ_ball using hiso
  let S : X → Set ℝ := fun x ↦
    {γ : ℝ | 0 < γ ∧ ∀ η : ℝ, |η| ≤ γ → dist (ϕ η x) x < δhat.1 x}
  have hS_ne : ∀ x : X, (S x).Nonempty := fun x ↦ by
    have hcont : ContinuousAt (fun η : ℝ ↦ ϕ η x) 0 := by fun_prop
    obtain ⟨γ, hγ_pos, hγ_ball⟩ := Metric.continuousAt_iff.mp hcont (δhat.1 x) (δhat.2 x)
    refine ⟨γ / 2, half_pos hγ_pos, fun η hη ↦ ?_⟩
    have h1 : dist η 0 < γ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hη (half_lt_self hγ_pos)
    simpa [ϕ.map_zero_apply] using hγ_ball h1
  have hS_bdd : ∀ x : X, x ∉ singSet ϕ → BddAbove (S x) := fun x hx ↦ by
    let T : Set ℝ := {γ' : ℝ | 0 < γ' ∧ ∀ t : ℝ, |t| ≤ γ' → ϕ t x ∈ Metric.ball x (r.1 x)}
    have hT_bdd : BddAbove T := by
      by_contra hnot'
      rw [not_bddAbove_iff] at hnot'
      have hsing : x ∈ singSet ϕ := fun t ↦ by
        have ht_mem : ϕ t x ∈ ⋂ s : ℝ, ϕ s '' Metric.ball x (r.1 x) := by
          rw [Set.mem_iInter]
          intro s
          obtain ⟨γ', hγ', hγ'_gt⟩ := hnot' |t - s|
          refine ⟨ϕ (t - s) x, hγ'.2 (t - s) hγ'_gt.le, ?_⟩
          rw [← ϕ.map_add, add_sub_cancel]
        exact Set.mem_singleton_iff.mp (hr x ht_mem)
      exact hx hsing
    refine ⟨sSup T, fun γ hγS ↦ ?_⟩
    have hγT : γ ∈ T := ⟨hγS.1, fun t ht ↦
      Metric.mem_ball.mpr (lt_of_lt_of_le (hγS.2 t ht) (min_le_left _ _))⟩
    exact le_csSup hT_bdd hγT
  let β : X → ℝ := fun x ↦
    if hx : x ∈ singSet ϕ then ρ x hx else sSup (S x)
  have hβ_pos : ∀ x : X, 0 < β x := fun x ↦ by
    dsimp [β]
    split_ifs with hx
    · exact hρ_pos x hx
    · obtain ⟨γ, hγ⟩ := hS_ne x
      exact lt_of_lt_of_le hγ.1 (le_csSup (hS_bdd x hx) hγ)
  have hβ_lsc : LowerSemicontinuous β := by
    intro x c hc
    by_cases hx : x ∈ singSet ϕ
    · have hopen : {x} ∈ 𝓝 x := by
        rw [← hρ_ball x hx]
        exact Metric.ball_mem_nhds x (hρ_pos x hx)
      filter_upwards [hopen] with x' hx'
      rw [Set.mem_singleton_iff.mp hx']
      exact hc
    · have hopen_reg : (singSet ϕ)ᶜ ∈ 𝓝 x := (isClosed_singSet ϕ).isOpen_compl.mem_nhds hx
      have hβx : β x = sSup (S x) := dite_eq_right hx
      let γ₀ := max 0 c
      have hγ₀_lt : γ₀ < sSup (S x) := by
        rw [← hβx]
        exact max_lt (hβ_pos x) hc
      obtain ⟨γ, hγS, hγ₀γ⟩ := exists_lt_of_lt_csSup (hS_ne x) hγ₀_lt
      have hcγ : c < γ := lt_of_le_of_lt (le_max_right 0 c) hγ₀γ
      have hcomp_Icc : IsCompact (Set.Icc (-γ) γ) := isCompact_Icc
      have hne_Icc : (Set.Icc (-γ) γ).Nonempty := ⟨0, by simp [hγS.1.le]⟩
      let gap : ℝ → ℝ := fun η ↦ δhat.1 x - dist (ϕ η x) x
      have hgap_cont : Continuous gap := by
        dsimp [gap]
        fun_prop
      obtain ⟨η₀, hη₀_mem, hη₀_min⟩ := hcomp_Icc.exists_isMinOn hne_Icc hgap_cont.continuousOn
      let m := gap η₀
      have hm_pos : 0 < m := sub_pos.mpr (hγS.2 η₀ (abs_le.mpr hη₀_mem))
      have hdiff_cont : Continuous (fun p : X × ℝ ↦ dist (ϕ p.2 p.1) p.1 - dist (ϕ p.2 x) x) := by
        fun_prop
      have htube : ∀ᶠ x' in 𝓝 x, ∀ η ∈ Set.Icc (-γ) γ,
          dist (ϕ η x') x' - dist (ϕ η x) x < m / 2 := by
        have hopen_prod : IsOpen {p : X × ℝ | dist (ϕ p.2 p.1) p.1 - dist (ϕ p.2 x) x < m / 2} :=
          isOpen_lt hdiff_cont continuous_const
        have hsub : ({x} : Set X) ×ˢ Set.Icc (-γ) γ ⊆
            {p : X × ℝ | dist (ϕ p.2 p.1) p.1 - dist (ϕ p.2 x) x < m / 2} := by
          rintro ⟨z, η⟩ ⟨hz, _⟩
          have hz_eq : z = x := Set.mem_singleton_iff.mp hz
          subst hz_eq
          simp [half_pos hm_pos]
        obtain ⟨U, V, hU_open, _, hxU, hV_sub, hUV_sub⟩ :=
          generalized_tube_lemma isCompact_singleton hcomp_Icc hopen_prod hsub
        filter_upwards [hU_open.mem_nhds (hxU rfl)] with x' hx' η hη
        exact hUV_sub (Set.mk_mem_prod hx' (hV_sub hη))
      have hδ_nhds : ∀ᶠ x' in 𝓝 x, δhat.1 x - m / 2 < δhat.1 x' :=
        (δhat.1.continuousAt x).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hm_pos)))
      filter_upwards [hopen_reg, htube, hδ_nhds] with x' hx' hdist' hδ'
      have hγ_S' : γ ∈ S x' := by
        refine ⟨hγS.1, fun η hη ↦ ?_⟩
        have hη_mem : η ∈ Set.Icc (-γ) γ := abs_le.mp hη
        have hm_le : m ≤ gap η := hη₀_min hη_mem
        have h1 := hdist' η hη_mem
        dsimp [m, gap] at hm_le h1
        linarith
      have hβx' : β x' = sSup (S x') := dite_eq_right hx'
      rw [hβx']
      exact lt_of_lt_of_le hcγ (le_csSup (hS_bdd x' hx') hγ_S')
  obtain ⟨α, hα⟩ := dowker_insertion continuous_const.upperSemicontinuous hβ_lsc hβ_pos
  refine ⟨⟨α, fun x ↦ (hα x).1⟩, fun x η hη ↦ ?_⟩
  by_cases hx : x ∈ singSet ϕ
  · rw [hx η, dist_self]
    exact δ.2 x
  · have hα_lt : α x < sSup (S x) := by
      have h := (hα x).2
      simp only [β, dite_eq_right hx] at h
      exact h
    obtain ⟨γ, hγS, hαγ⟩ := exists_lt_of_lt_csSup (hS_ne x) hα_lt
    exact lt_of_lt_of_le (hγS.2 η (le_trans hη hαγ.le)) (min_le_right _ _)

/-- Lemma 2.6 (`\label{mcoy}`, explicit supremum form): for every `δ ∈ C^+(X)` there exists
`α ∈ C^+(X)` such that `sup_{|η| ≤ α(x)} d(ϕ_η(x), x) < δ(x)` for all `x : X`. -/
theorem exists_posCont_sSup_dist_lt {ϕ : Flow ℝ X} (hϕ : IsTopologicalExpansiveFlow ϕ)
    (δ : PosContMap X) :
    ∃ α : PosContMap X, ∀ x : X,
      sSup ((fun η : ℝ ↦ dist (ϕ η x) x) '' Set.Icc (-α.1 x) (α.1 x)) < δ.1 x := by
  obtain ⟨α, hα⟩ := exists_posCont_sup_dist_lt hϕ δ
  refine ⟨α, fun x ↦ ?_⟩
  have hne : (Set.Icc (-α.1 x) (α.1 x)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith [α.2 x])
  have hcont : Continuous (fun η : ℝ ↦ dist (ϕ η x) x) := by fun_prop
  obtain ⟨η₀, hη₀_mem, hη₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hle : sSup ((fun η : ℝ ↦ dist (ϕ η x) x) '' Set.Icc (-α.1 x) (α.1 x)) ≤
      dist (ϕ η₀ x) x :=
    csSup_le (hne.image _) fun _ ⟨η, hη, hη_eq⟩ ↦ hη_eq ▸ hη₀_max hη
  exact lt_of_le_of_lt hle (hα x η₀ (abs_le.mpr hη₀_mem))

/-! ### Piecewise-linear reparametrization and discrete shadowing (Lemma 2.8) -/

private noncomputable def pwLinearReparam (t u : ℤ → ℝ) (s : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ i : ℤ, s ∈ Set.Ico (t i) (t (i + 1)) then
      let i := Classical.choose h
      u i + (s - t i) / (t (i + 1) - t i) * (u (i + 1) - u i)
    else 0

private lemma exists_unique_Ico_of_strictMono_tendsto {t : ℤ → ℝ}
    (hstep : ∀ i : ℤ, 0 < t (i + 1) - t i)
    (ht_pos : Tendsto t atTop atTop) (ht_neg : Tendsto t atBot atBot) (s : ℝ) :
    ∃! i : ℤ, s ∈ Set.Ico (t i) (t (i + 1)) := by
  have ht_mono : StrictMono t := strictMono_int_of_lt_succ fun i ↦ sub_pos.mp (hstep i)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_pos.eventually (eventually_gt_atTop s))
  obtain ⟨N₂, hN₂⟩ := eventually_atBot.mp (ht_neg.eventually (eventually_le_atBot s))
  let S : Finset ℤ := Finset.Icc N₂ N₁
  have hS_ne : (S.filter fun i ↦ t i ≤ s).Nonempty :=
    ⟨N₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by
      by_contra! hlt
      have := hN₁ N₂ (le_of_lt hlt)
      linarith [hN₂ N₂ le_rfl]⟩, hN₂ N₂ le_rfl⟩⟩
  let i := (S.filter fun j ↦ t j ≤ s).max' hS_ne
  have hi_mem := Finset.max'_mem (S.filter fun j ↦ t j ≤ s) hS_ne
  rw [Finset.mem_filter, Finset.mem_Icc] at hi_mem
  have hi_lt : s < t (i + 1) := by
    by_contra! hle
    have hi1_le_N₁ : i + 1 ≤ N₁ := by
      by_contra! hgt
      have := hN₁ (i + 1) (le_of_lt hgt)
      linarith
    have hi1_mem : i + 1 ∈ S.filter fun j ↦ t j ≤ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi1_le_N₁⟩, hle⟩
    have := Finset.le_max' _ _ hi1_mem
    omega
  refine ⟨i, ⟨hi_mem.2, hi_lt⟩, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have h1 : j + 1 ≤ i := by omega
    have h2 : t (j + 1) ≤ t i := ht_mono.monotone h1
    linarith [hj.2, hi_mem.2]
  · exact hne rfl
  · have h1 : i + 1 ≤ j := by omega
    have h2 : t (i + 1) ≤ t j := ht_mono.monotone h1
    linarith [hj.1, hi_lt]

private lemma pwLinearReparam_eq_on_Icc {t u : ℤ → ℝ}
    (hstep : ∀ i : ℤ, 0 < t (i + 1) - t i)
    (ht_pos : Tendsto t atTop atTop) (ht_neg : Tendsto t atBot atBot)
    (i : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (t i) (t (i + 1))) :
    pwLinearReparam t u s = u i + (s - t i) / (t (i + 1) - t i) * (u (i + 1) - u i) := by
  have huniq := exists_unique_Ico_of_strictMono_tendsto hstep ht_pos ht_neg s
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have hlt_next : t (i + 1) < t (i + 1 + 1) := sub_pos.mp (hstep (i + 1))
    have hex : ∃ j : ℤ, t (i + 1) ∈ Set.Ico (t j) (t (j + 1)) := ⟨i + 1, le_rfl, hlt_next⟩
    dsimp [pwLinearReparam]
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = i + 1 :=
      (exists_unique_Ico_of_strictMono_tendsto hstep ht_pos ht_neg (t (i + 1))).unique
        (Classical.choose_spec hex) ⟨le_rfl, hlt_next⟩
    rw [hch, sub_self, zero_div, zero_mul, add_zero,
      div_self (hstep i).ne', one_mul, add_sub_cancel]
  · have hex : ∃ j : ℤ, s ∈ Set.Ico (t j) (t (j + 1)) := ⟨i, hs.1, hlt⟩
    dsimp [pwLinearReparam]
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = i := huniq.unique (Classical.choose_spec hex) ⟨hs.1, hlt⟩
    rw [hch]

private lemma pwLinearReparam_continuous {t u : ℤ → ℝ}
    (hstep : ∀ i : ℤ, 0 < t (i + 1) - t i)
    (ht_pos : Tendsto t atTop atTop) (ht_neg : Tendsto t atBot atBot) :
    Continuous (pwLinearReparam t u) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨i, hi, _⟩ := exists_unique_Ico_of_strictMono_tendsto hstep ht_pos ht_neg s
  have hprev : t (i - 1) < t i := by
    have := sub_pos.mp (hstep (i - 1))
    rwa [sub_add_cancel] at this
  have hnext : t i < t (i + 1) := sub_pos.mp (hstep i)
  have hcover : Set.Icc (t (i - 1)) (t i) ∪ Set.Icc (t i) (t (i + 1)) ∈ 𝓝 s := by
    have heq : Set.Icc (t (i - 1)) (t i) ∪ Set.Icc (t i) (t (i + 1)) =
        Set.Icc (t (i - 1)) (t (i + 1)) := by
      ext z
      simp only [Set.mem_union, Set.mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 hnext.le⟩
        · exact ⟨le_trans hprev.le h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_total z (t i) with hzi | hiz
        · exact Or.inl ⟨h1, hzi⟩
        · exact Or.inr ⟨hiz, h2⟩
    rw [heq]
    exact Icc_mem_nhds (lt_of_lt_of_le hprev hi.1) hi.2
  have h1 : ContinuousOn (pwLinearReparam t u) (Set.Icc (t (i - 1)) (t i)) := by
    have hcongr : Set.EqOn (pwLinearReparam t u)
        (fun z ↦ u (i - 1) + (z - t (i - 1)) / (t i - t (i - 1)) * (u i - u (i - 1)))
        (Set.Icc (t (i - 1)) (t i)) := fun z hz ↦ by
      have hz' : z ∈ Set.Icc (t (i - 1)) (t (i - 1 + 1)) := by
        rwa [sub_add_cancel]
      have h := pwLinearReparam_eq_on_Icc (u := u) hstep ht_pos ht_neg (i - 1) hz'
      rwa [sub_add_cancel] at h
    exact (by fun_prop : Continuous fun z : ℝ ↦
      u (i - 1) + (z - t (i - 1)) / (t i - t (i - 1)) * (u i - u (i - 1))).continuousOn.congr hcongr
  have h2 : ContinuousOn (pwLinearReparam t u) (Set.Icc (t i) (t (i + 1))) := by
    have hcongr : Set.EqOn (pwLinearReparam t u)
        (fun z ↦ u i + (z - t i) / (t (i + 1) - t i) * (u (i + 1) - u i))
        (Set.Icc (t i) (t (i + 1))) := fun z hz ↦
      pwLinearReparam_eq_on_Icc (u := u) hstep ht_pos ht_neg i hz
    exact (by fun_prop : Continuous fun z : ℝ ↦
      u i + (z - t i) / (t (i + 1) - t i) * (u (i + 1) - u i)).continuousOn.congr hcongr
  exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).continuousAt hcover

/-- Lemma 2.8: Discrete bi-infinite shadowing criterion for topological expansive flows. -/
theorem exists_posCont_piecewise_orbit_close {ϕ : Flow ℝ X}
    (hϕ : IsTopologicalExpansiveFlow ϕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : PosContMap X,
      ∀ (t u : ℤ → ℝ), t 0 = 0 → u 0 = 0 →
        Tendsto t atTop atTop → Tendsto t atBot atBot →
        ∀ x y : X,
          (∀ i : ℤ, 0 < t (i + 1) - t i ∧ t (i + 1) - t i ≤ α.1 (ϕ (t i) x)) →
          (∀ i : ℤ, |u (i + 1) - u i| ≤ α.1 (ϕ (u i) y)) →
          (∀ i : ℤ, dist (ϕ (t i) x) (ϕ (u i) y) ≤ α.1 (ϕ (t i) x)) →
          y ∈ orbitSegment ϕ x ε := by
  obtain ⟨δ, hδ⟩ := hϕ ε hε
  obtain ⟨δhat, hδhat⟩ := exists_posCont_stronglyLt (posContScale (1 / 3) (by norm_num) δ)
  obtain ⟨αhat_raw, hαhat_str⟩ :=
    exists_posCont_stronglyLt (posContScale (1 / 2) (by norm_num) δhat)
  obtain ⟨αhat_disp, hαhat_disp⟩ := exists_posCont_sup_dist_lt hϕ δhat
  let αhat : PosContMap X := posContMin αhat_raw αhat_disp
  obtain ⟨δchk, hδchk⟩ := exists_posCont_stronglyLt (posContScale (1 / 2) (by norm_num) δhat)
  obtain ⟨αchk_disp, hαchk_disp⟩ := exists_posCont_sup_dist_lt hϕ δchk
  let αchk : PosContMap X := posContMin δchk αchk_disp
  obtain ⟨α, hα_str⟩ := exists_posCont_stronglyLt (posContMin αhat αchk)
  refine ⟨α, fun t u ht0 hu0 ht_pos ht_neg x y ht_step hu_step hdist_tu ↦ ?_⟩
  have hstep_pos : ∀ i : ℤ, 0 < t (i + 1) - t i := fun i ↦ (ht_step i).1
  let s : ℝ → ℝ := pwLinearReparam t u
  have hs_cont : Continuous s := pwLinearReparam_continuous hstep_pos ht_pos ht_neg
  have hs0 : s 0 = 0 := by
    have h0_lt : t 0 < t (0 + 1) := sub_pos.mp (hstep_pos 0)
    have h := pwLinearReparam_eq_on_Icc (u := u) hstep_pos ht_pos ht_neg 0 ⟨le_rfl, h0_lt.le⟩
    simpa [s, ht0, hu0] using h
  refine hδ x y s hs_cont hs0 fun r ↦ ?_
  obtain ⟨i, hi, _⟩ := exists_unique_Ico_of_strictMono_tendsto hstep_pos ht_pos ht_neg r
  have hr_Icc : r ∈ Set.Icc (t i) (t (i + 1)) := ⟨hi.1, hi.2.le⟩
  have hsr : s r = u i + (r - t i) / (t (i + 1) - t i) * (u (i + 1) - u i) :=
    pwLinearReparam_eq_on_Icc (u := u) hstep_pos ht_pos ht_neg i hr_Icc
  have hr_ti : |r - t i| ≤ α.1 (ϕ (t i) x) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
    exact le_trans (sub_le_sub_right hi.2.le (t i)) (ht_step i).2
  have hsr_ui : |s r - u i| ≤ α.1 (ϕ (u i) y) := by
    rw [hsr, add_sub_cancel_left, abs_mul, abs_div,
      abs_of_nonneg (sub_nonneg.mpr hi.1), abs_of_pos (hstep_pos i)]
    have hfrac : (r - t i) / (t (i + 1) - t i) ≤ 1 :=
      (div_le_one (hstep_pos i)).mpr (sub_le_sub_right hi.2.le (t i))
    calc (r - t i) / (t (i + 1) - t i) * |u (i + 1) - u i|
        ≤ 1 * |u (i + 1) - u i| :=
          mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
      _ = |u (i + 1) - u i| := one_mul _
      _ ≤ α.1 (ϕ (u i) y) := hu_step i
  have hα_lt_αhat : ∀ z : X, α.1 z < αhat.1 z := fun z ↦
    lt_of_lt_of_le (hα_str.lt z) (min_le_left _ _)
  have hα_lt_αchk : ∀ z : X, α.1 z < αchk.1 z := fun z ↦
    lt_of_lt_of_le (hα_str.lt z) (min_le_right _ _)
  have hd1 : dist (ϕ r x) (ϕ (t i) x) < δhat.1 (ϕ (t i) x) := by
    have hrewrite : ϕ r x = ϕ (r - t i) (ϕ (t i) x) := by
      rw [← ϕ.map_add, sub_add_cancel]
    rw [hrewrite]
    exact hαhat_disp (ϕ (t i) x) (r - t i)
      (le_trans hr_ti (le_trans (hα_lt_αhat _).le (min_le_right _ _)))
  have hd2 : dist (ϕ (s r) y) (ϕ (u i) y) < δhat.1 (ϕ (u i) y) := by
    have hrewrite : ϕ (s r) y = ϕ (s r - u i) (ϕ (u i) y) := by
      rw [← ϕ.map_add, sub_add_cancel]
    rw [hrewrite]
    exact hαhat_disp (ϕ (u i) y) (s r - u i)
      (le_trans hsr_ui (le_trans (hα_lt_αhat _).le (min_le_right _ _)))
  have hterm1 : δhat.1 (ϕ (t i) x) < (1 / 3) * δ.1 (ϕ r x) := by
    have h := hδhat (ϕ (t i) x) (ϕ r x) (by rwa [dist_comm])
    rw [posContScale_apply] at h
    exact h
  have hterm2 : δhat.1 (ϕ (u i) y) < (1 / 3) * δ.1 (ϕ r x) := by
    have htu_αhat : dist (ϕ (t i) x) (ϕ (u i) y) < αhat_raw.1 (ϕ (t i) x) :=
      lt_of_le_of_lt (hdist_tu i)
        (lt_of_lt_of_le (hα_lt_αhat _) (min_le_left _ _))
    have htu_half : dist (ϕ (t i) x) (ϕ (u i) y) < (1 / 2) * δhat.1 (ϕ (u i) y) := by
      have h := hαhat_str (ϕ (t i) x) (ϕ (u i) y) htu_αhat
      rw [posContScale_apply] at h
      exact lt_trans htu_αhat h
    have hrt_δchk : dist (ϕ r x) (ϕ (t i) x) < δchk.1 (ϕ (t i) x) := by
      have hrewrite : ϕ r x = ϕ (r - t i) (ϕ (t i) x) := by
        rw [← ϕ.map_add, sub_add_cancel]
      rw [hrewrite]
      exact hαchk_disp (ϕ (t i) x) (r - t i)
        (le_trans hr_ti (le_trans (hα_lt_αchk _).le (min_le_right _ _)))
    have htu_δchk : dist (ϕ (t i) x) (ϕ (u i) y) < δchk.1 (ϕ (t i) x) :=
      lt_of_le_of_lt (hdist_tu i)
        (lt_of_lt_of_le (hα_lt_αchk _) (min_le_left _ _))
    have hδchk_half : δchk.1 (ϕ (t i) x) < (1 / 2) * δhat.1 (ϕ (u i) y) := by
      have h1 := hδchk (ϕ (t i) x) (ϕ (u i) y) htu_δchk
      rw [posContScale_apply] at h1
      exact h1
    have hru : dist (ϕ r x) (ϕ (u i) y) < δhat.1 (ϕ (u i) y) := by
      calc dist (ϕ r x) (ϕ (u i) y)
          ≤ dist (ϕ r x) (ϕ (t i) x) + dist (ϕ (t i) x) (ϕ (u i) y) := dist_triangle _ _ _
        _ < δchk.1 (ϕ (t i) x) + (1 / 2) * δhat.1 (ϕ (u i) y) := add_lt_add hrt_δchk htu_half
        _ < (1 / 2) * δhat.1 (ϕ (u i) y) + (1 / 2) * δhat.1 (ϕ (u i) y) := by linarith
        _ = δhat.1 (ϕ (u i) y) := by ring
    have h := hδhat (ϕ (u i) y) (ϕ r x) (by rwa [dist_comm])
    rw [posContScale_apply] at h
    exact h
  have hterm3 : α.1 (ϕ (t i) x) < (1 / 3) * δ.1 (ϕ r x) := by
    have hα_lt_δhat : α.1 (ϕ (t i) x) < δhat.1 (ϕ (t i) x) := by
      have h1 := hα_lt_αhat (ϕ (t i) x)
      have h2 : αhat.1 (ϕ (t i) x) ≤ αhat_raw.1 (ϕ (t i) x) := min_le_left _ _
      have h3 := hαhat_str.lt (ϕ (t i) x)
      rw [posContScale_apply] at h3
      linarith [δhat.2 (ϕ (t i) x)]
    exact lt_trans hα_lt_δhat hterm1
  calc dist (ϕ r x) (ϕ (s r) y)
      ≤ dist (ϕ r x) (ϕ (t i) x) + dist (ϕ (t i) x) (ϕ (s r) y) := dist_triangle _ _ _
    _ ≤ dist (ϕ r x) (ϕ (t i) x) +
          (dist (ϕ (t i) x) (ϕ (u i) y) + dist (ϕ (u i) y) (ϕ (s r) y)) :=
        add_le_add_right (dist_triangle _ _ _) _
    _ < δhat.1 (ϕ (t i) x) + (α.1 (ϕ (t i) x) + δhat.1 (ϕ (u i) y)) := by
        rw [dist_comm (ϕ (u i) y) (ϕ (s r) y)]
        exact add_lt_add hd1 (add_lt_add_of_le_of_lt (hdist_tu i) hd2)
    _ < (1 / 3) * δ.1 (ϕ r x) + ((1 / 3) * δ.1 (ϕ r x) + (1 / 3) * δ.1 (ϕ r x)) := by
        linarith
    _ = δ.1 (ϕ r x) := by ring

/-! ### Variable-scale separating vs spanning cardinality inequalities (Lemmas 2.9 and 2.10) -/

/-- Finiteness of `varSepMaxcard ϕ t δ K` on compact sets `K` for `t ≥ 0`. -/
theorem varSepMaxcard_lt_top (ϕ : Flow ℝ X) {t : ℝ} (ht : 0 ≤ t) (δ : PosContMap X)
    {K : Set X} (hK : IsCompact K) :
    varSepMaxcard ϕ t δ K < ⊤ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hzero : varSepMaxcard ϕ t δ ∅ = 0 := by
      rw [varSepMaxcard_def]
      refine le_antisymm (iSup₂_le fun E hE ↦ ?_) bot_le
      have hE0 : E = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hE.1)
      simp [hE0]
    rw [hzero]
    exact ENat.natCast_lt_top 0
  have hβ_pos : 0 < varMinScale ϕ t δ K := varMinScale_pos ht δ hK hKne
  have hcomp_prod : IsCompact (K ×ˢ Set.Icc (0 : ℝ) t) := hK.prod isCompact_Icc
  have hcont_flow : ContinuousOn (fun p : X × ℝ ↦ ϕ p.2 p.1) (K ×ˢ Set.Icc (0 : ℝ) t) := by
    fun_prop
  have hunif := hcomp_prod.uniformContinuousOn_of_continuous hcont_flow
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη_pos, hη_dist⟩ := hunif (varMinScale ϕ t δ K) hβ_pos
  obtain ⟨C, hC_fin, hC_cov⟩ :=
    (Metric.totallyBounded_iff.mp hK.totallyBounded) (η / 2) (half_pos hη_pos)
  let N : Finset X := hC_fin.toFinset
  rw [varSepMaxcard_def]
  refine lt_of_le_of_lt (iSup₂_le fun E hE ↦ ?_) (ENat.natCast_lt_top N.card)
  rw [ENat.natCast_le_natCast]
  have hmap : ∀ x ∈ E, ∃ c ∈ N, x ∈ Metric.ball c (η / 2) := fun x hx ↦ by
    have hxK : x ∈ K := hE.1 (Finset.mem_coe.mpr hx)
    have hmem := hC_cov hxK
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨c, hcC, hball⟩ := hmem
    exact ⟨c, hC_fin.mem_toFinset.mpr hcC, hball⟩
  choose f hfN hfball using hmap
  obtain ⟨x₀, _⟩ := hKne
  refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ E then f x hx else x₀)
    (fun x hx ↦ by dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hx)]; exact hfN x _)
    (fun x hx y hy hfeq ↦ ?_)
  dsimp only at hfeq
  rw [dite_eq_left (Finset.mem_coe.mp hx), dite_eq_left (Finset.mem_coe.mp hy)] at hfeq
  by_contra hne
  obtain ⟨s, hs, hsep⟩ := hE.2 (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) hne
  have hxy_η : dist x y < η := by
    have h1 := Metric.mem_ball.mp (hfball x (Finset.mem_coe.mp hx))
    have h2 := Metric.mem_ball.mp (hfball y (Finset.mem_coe.mp hy))
    rw [hfeq] at h1
    calc dist x y ≤ dist x (f y _) + dist (f y _) y := dist_triangle _ _ _
      _ = dist x (f y _) + dist y (f y _) := by rw [dist_comm (f y _) y]
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  have hprod_dist : dist (x, s) (y, s) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hxy_η
  have hflow_lt : dist (ϕ s x) (ϕ s y) < varMinScale ϕ t δ K :=
    hη_dist (x, s) ⟨hE.1 (Finset.mem_coe.mp hx), hs⟩
      (y, s) ⟨hE.1 (Finset.mem_coe.mp hy), hs⟩ hprod_dist
  have hβ_le := varMinScale_le (ϕ := ϕ) δ (hE.1 (Finset.mem_coe.mpr hx)) hs
  linarith

/-- Lemma 2.9: For every flow `ϕ` on a metric space `X` and every `δ ∈ C^+(X)`, there exists
`δ' ∈ C^+(X)` such that `S(t, δ, K) / β(t, δ, K) ≤ R(t, δ', K) / β(t, δ', K)` for all compact
`K ⊆ X` and `t > 0`. -/
theorem exists_posCont_varSep_div_le_varSpan_div {ϕ : Flow ℝ X} (δ : PosContMap X) :
    ∃ δ' : PosContMap X, ∀ {K : Set X}, IsCompact K → ∀ {t : ℝ}, 0 < t →
      (varSepMaxcard ϕ t δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ K) ≤
      (varSpanMincard ϕ t δ' K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ' K) := by
  classical
  obtain ⟨γ, hγ⟩ := exists_posCont_stronglyLt δ
  obtain ⟨δtilde, hδtilde⟩ := exists_posCont_stronglyLt (posContScale (1 / 4) (by norm_num) γ)
  let δ' : PosContMap X := posContScale (1 / 2) (by norm_num) δtilde
  refine ⟨δ', fun {K} hK {t} ht ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hzero : varSepMaxcard ϕ t δ ∅ = 0 := by
      rw [varSepMaxcard_def]
      refine le_antisymm (iSup₂_le fun E hE ↦ ?_) bot_le
      have hE0 : E = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hE.1)
      simp [hE0]
    simp [hzero]
  have hδ'_lt_δ : ∀ x : X, δ'.1 x < δ.1 x := fun x ↦ by
    have h1 : δ'.1 x < δtilde.1 x := by
      simp only [δ', posContScale_apply]
      linarith [δtilde.2 x]
    have h2 : δtilde.1 x < (1 / 4) * γ.1 x := by
      simpa using hδtilde.lt x
    have h3 : (1 / 4) * γ.1 x < γ.1 x := by linarith [γ.2 x]
    exact lt_trans h1 (lt_trans h2 (lt_trans h3 (hγ.lt x)))
  have hβ_le : varMinScale ϕ t δ' K ≤ varMinScale ϕ t δ K := by
    refine le_csInf ((hKne.prod ⟨0, left_mem_Icc.mpr ht.le⟩).image _) fun _ ⟨p, hp, hpeq⟩ ↦ ?_
    rw [← hpeq]
    exact le_trans (varMinScale_le δ' hp.1 hp.2) (hδ'_lt_δ (ϕ p.2 p.1)).le
  have hcard_le : varSepMaxcard ϕ t δ K ≤ varSpanMincard ϕ t δ' K := by
    refine iSup₂_le fun E hE ↦ le_iInf₂ fun F hF ↦ ?_
    rw [ENat.natCast_le_natCast]
    have hmap : ∀ x ∈ E, ∃ y ∈ F, ∀ s ∈ Set.Icc (0 : ℝ) t,
        dist (ϕ s x) (ϕ s y) ≤ δ'.1 (ϕ s y) := fun x hx ↦ by
      obtain ⟨y, hyF, hdist⟩ := hF x (hE.1 (Finset.mem_coe.mpr hx))
      exact ⟨y, hyF, fun s hs ↦ by rw [dist_comm]; exact hdist s hs⟩
    choose f hfF hfdist using hmap
    obtain ⟨x₀, _⟩ := hKne
    refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ E then f x hx else x₀)
      (fun x hx ↦ by dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hx)]; exact hfF x _)
      (fun x hx y hy hfeq ↦ ?_)
    dsimp only at hfeq
    rw [dite_eq_left (Finset.mem_coe.mp hx), dite_eq_left (Finset.mem_coe.mp hy)] at hfeq
    by_contra hne
    obtain ⟨s, hs, hsep⟩ := hE.2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hne
    have hγx : dist (ϕ s x) (ϕ s (f y (Finset.mem_coe.mp hy))) ≤ (1 / 4) * γ.1 (ϕ s x) := by
      have h1 := hfdist x (Finset.mem_coe.mp hx) s hs
      rw [hfeq] at h1
      have h2 := hδtilde (ϕ s (f y (Finset.mem_coe.mp hy))) (ϕ s x) (by
        have h3 : δ'.1 (ϕ s (f y (Finset.mem_coe.mp hy))) <
            δtilde.1 (ϕ s (f y (Finset.mem_coe.mp hy))) := by
          simp only [δ', posContScale_apply]
          linarith [δtilde.2 (ϕ s (f y (Finset.mem_coe.mp hy)))]
        rw [dist_comm]
        exact lt_of_le_of_lt h1 h3)
      simp only [posContScale_apply] at h2
      have h3 : δ'.1 (ϕ s (f y (Finset.mem_coe.mp hy))) <
          δtilde.1 (ϕ s (f y (Finset.mem_coe.mp hy))) := by
        simp only [δ', posContScale_apply]
        linarith [δtilde.2 (ϕ s (f y (Finset.mem_coe.mp hy)))]
      linarith
    have hγy : dist (ϕ s y) (ϕ s (f y (Finset.mem_coe.mp hy))) ≤ (1 / 4) * γ.1 (ϕ s y) := by
      have h1 := hfdist y (Finset.mem_coe.mp hy) s hs
      have h2 := hδtilde (ϕ s (f y (Finset.mem_coe.mp hy))) (ϕ s y) (by
        have h3 : δ'.1 (ϕ s (f y (Finset.mem_coe.mp hy))) <
            δtilde.1 (ϕ s (f y (Finset.mem_coe.mp hy))) := by
          simp only [δ', posContScale_apply]
          linarith [δtilde.2 (ϕ s (f y (Finset.mem_coe.mp hy)))]
        rw [dist_comm]
        exact lt_of_le_of_lt h1 h3)
      simp only [posContScale_apply] at h2
      have h3 : δ'.1 (ϕ s (f y (Finset.mem_coe.mp hy))) <
          δtilde.1 (ϕ s (f y (Finset.mem_coe.mp hy))) := by
        simp only [δ', posContScale_apply]
        linarith [δtilde.2 (ϕ s (f y (Finset.mem_coe.mp hy)))]
      linarith
    have hxy_γ : dist (ϕ s x) (ϕ s y) < γ.1 (ϕ s x) := by
      have hmax : (1 / 4) * γ.1 (ϕ s x) + (1 / 4) * γ.1 (ϕ s y) <
          max (γ.1 (ϕ s x)) (γ.1 (ϕ s y)) := by
        rcases le_total (γ.1 (ϕ s x)) (γ.1 (ϕ s y)) with hle | hle
        · rw [max_eq_right hle]; linarith [γ.2 (ϕ s y)]
        · rw [max_eq_left hle]; linarith [γ.2 (ϕ s x)]
      have hsum : dist (ϕ s x) (ϕ s y) < max (γ.1 (ϕ s x)) (γ.1 (ϕ s y)) := by
        calc dist (ϕ s x) (ϕ s y)
            ≤ dist (ϕ s x) (ϕ s (f y (Finset.mem_coe.mp hy))) +
                dist (ϕ s y) (ϕ s (f y (Finset.mem_coe.mp hy))) :=
              dist_triangle_right _ _ _
          _ ≤ (1 / 4) * γ.1 (ϕ s x) + (1 / 4) * γ.1 (ϕ s y) := add_le_add hγx hγy
          _ < max (γ.1 (ϕ s x)) (γ.1 (ϕ s y)) := hmax
      rcases lt_max_iff.mp hsum with hlt1 | hlt2
      · exact hlt1
      · have hlt2' : dist (ϕ s y) (ϕ s x) < γ.1 (ϕ s y) := by rwa [dist_comm]
        have := hγ (ϕ s y) (ϕ s x) hlt2'
        linarith
    have hxy_δ : dist (ϕ s x) (ϕ s y) < δ.1 (ϕ s x) :=
      lt_trans hxy_γ (hγ.lt (ϕ s x))
    linarith
  calc (varSepMaxcard ϕ t δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ K)
      ≤ (varSpanMincard ϕ t δ' K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ K) := by
        gcongr
    _ ≤ (varSpanMincard ϕ t δ' K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ' K) :=
        ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hβ_le) _

/-- Lemma 2.10: For every flow `ϕ` on a metric space `X` and every `δ ∈ C^+(X)`, there exists
`δ' ∈ C^+(X)` such that `R(t, δ, K) / β(t, δ, K) ≤ S(t, δ', K) / β(t, δ', K)` for all compact
`K ⊆ X` and `t > 0`. -/
theorem exists_posCont_varSpan_div_le_varSep_div {ϕ : Flow ℝ X} (δ : PosContMap X) :
    ∃ δ' : PosContMap X, ∀ {K : Set X}, IsCompact K → ∀ {t : ℝ}, 0 < t →
      (varSpanMincard ϕ t δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ K) ≤
      (varSepMaxcard ϕ t δ' K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ' K) := by
  classical
  obtain ⟨δ', hδ'⟩ := exists_posCont_stronglyLt δ
  refine ⟨δ', fun {K} hK {t} ht ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hzero : varSpanMincard ϕ t δ ∅ = 0 := by
      rw [varSpanMincard_def]
      exact le_antisymm (iInf₂_le ∅ (by simp)) bot_le
    simp [hzero]
  have hβ_le : varMinScale ϕ t δ' K ≤ varMinScale ϕ t δ K := by
    refine le_csInf ((hKne.prod ⟨0, left_mem_Icc.mpr ht.le⟩).image _) fun _ ⟨p, hp, hpeq⟩ ↦ ?_
    rw [← hpeq]
    exact le_trans (varMinScale_le δ' hp.1 hp.2) (hδ'.lt (ϕ p.2 p.1)).le
  have hfin := varSepMaxcard_lt_top ϕ ht.le δ' hK
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  let C : Set ℕ := Finset.card '' {E : Finset X | IsVarSeparated ϕ t δ' K E}
  have hC_ne : C.Nonempty := ⟨0, ∅, by simp, Finset.card_empty⟩
  have hC_bdd : BddAbove C := ⟨m, fun _ ⟨E, hE, hcard⟩ ↦ by
    rw [← hcard, ← ENat.natCast_le_natCast, hm]
    exact le_iSup₂ (f := fun (E : Finset X) (_ : IsVarSeparated ϕ t δ' K E) ↦ (E.card : ℕ∞)) E hE⟩
  obtain ⟨E, hE, hE_card⟩ := Nat.sSup_mem hC_ne hC_bdd
  have hE_span : IsVarSpanning ϕ t δ K E := by
    intro y hyK
    by_cases hyE : y ∈ E
    · refine ⟨y, hyE, fun s _ ↦ ?_⟩
      rw [dist_self]
      exact (δ.2 (ϕ s y)).le
    · by_contra! hfar
      have hins : IsVarSeparated ϕ t δ' K (insert y E : Finset X) := by
        rw [Finset.coe_insert]
        refine ⟨Set.insert_subset hyK hE.1, fun a ha b hb hab ↦ ?_⟩
        rcases Set.mem_insert_iff.mp ha with rfl | haE <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hbE
        · exact absurd rfl hab
        · obtain ⟨s, hs, hgt⟩ := hfar b hbE
          refine ⟨s, hs, ?_⟩
          by_contra! hlt'
          have hstr := hδ' (ϕ s a) (ϕ s b) hlt'
          rw [dist_comm] at hgt
          linarith
        · obtain ⟨s, hs, hgt⟩ := hfar a haE
          refine ⟨s, hs, ?_⟩
          have hlt := hδ'.lt (ϕ s a)
          linarith
        · exact hE.2 haE hbE hab
      have hle_sup := le_csSup hC_bdd ⟨insert y E, hins, rfl⟩
      rw [← hE_card, Finset.card_insert_of_notMem hyE] at hle_sup
      omega
  have hcard_le : varSpanMincard ϕ t δ K ≤ varSepMaxcard ϕ t δ' K := by
    have h1 : varSpanMincard ϕ t δ K ≤ (E.card : ℕ∞) := iInf₂_le E hE_span
    have h2 : (E.card : ℕ∞) ≤ varSepMaxcard ϕ t δ' K :=
      le_iSup₂ (f := fun (E : Finset X) (_ : IsVarSeparated ϕ t δ' K E) ↦ (E.card : ℕ∞)) E hE
    exact le_trans h1 h2
  calc (varSpanMincard ϕ t δ K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ K)
      ≤ (varSepMaxcard ϕ t δ' K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ K) := by
        gcongr
    _ ≤ (varSepMaxcard ϕ t δ' K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t δ' K) :=
        ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hβ_le) _

end Section2Lemmas

end Papers.arxiv_2510_13224
