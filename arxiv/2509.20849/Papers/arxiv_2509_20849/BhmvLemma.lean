module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, "Classification of Lipschitz derivatives in terms
of semicontinuity and the Baire limit functions", arXiv:2509.20849 (v1),
https://arxiv.org/abs/2509.20849v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_20849.Defs

/-!
# Automatic Continuity and the Buczolich–Hanson–Maga–Vértesy Lemma

This module formalizes automatic continuity of maps with finite little Lipschitz derivative together
with the Buczolich–Hanson–Maga–Vértesy measure estimate and its unit-interval corollary from the
opening part of Section 6 of Maslyuchenko and Wójcicki, *Classification of Lipschitz derivatives in
terms of semicontinuity and the Baire limit functions* (`arXiv:2509.20849v1`).

We first prove that finiteness of $\mathrm{lip}\, f(x)$ forces continuity of $f$ at $x$, so every
weakly pointwise Lipschitz map between pseudometric spaces is continuous. Using outer regularity of
Lebesgue measure and a continuous-induction supremum argument on compact intervals, we then prove
that if $f : \mathbb{R} \to Y$ satisfies $\mathrm{lip}\, f \le \gamma \mathbf{1}_E$ for some
$\gamma \ge 0$ and $E \subseteq \mathbb{R}$, then $d(f(a), f(b)) \le \gamma \mu([a, b] \cap E)$ for
all $a \le b$. Specializing to $\gamma = 1$ yields the Buczolich–Hanson–Maga–Vértesy lemma
(`dist` / `edist` / `|f a - f b|` bounds, global $1$-Lipschitzness, and absolute continuity on
compact intervals together with the explicit $\varepsilon$-$\delta$ disjoint-interval sum bound),
and extending a map on $[0, 1]$ by clamping yields the global $\gamma$-Lipschitz corollary on
`Set.Icc (0 : ℝ) 1`.

## Main declarations

- `Papers.arxiv_2509_20849.continuousAt_of_littleLipschitzDeriv_lt_top`,
  `Papers.arxiv_2509_20849.IsWeaklyPointwiseLipschitz.continuous`: finiteness of
  `Papers.arxiv_2509_20849.littleLipschitzDeriv` at a point implies continuity there, and weakly
  pointwise Lipschitz maps are continuous.
- `Papers.arxiv_2509_20849.edist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator`,
  `Papers.arxiv_2509_20849.dist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator`:
  general weighted Buczolich–Hanson–Maga–Vértesy measure bound for maps `ℝ → Y` into any
  pseudometric space.
- `Papers.arxiv_2509_20849.edist_le_volume_inter_of_littleLipschitzDeriv_le_indicator`,
  `Papers.arxiv_2509_20849.dist_le_volume_inter_of_littleLipschitzDeriv_le_indicator`,
  `Papers.arxiv_2509_20849.abs_sub_le_volume_inter_of_littleLipschitzDeriv_le_indicator`,
  `Papers.arxiv_2509_20849.lipschitzWith_one_of_littleLipschitzDeriv_le_indicator`,
  `Papers.arxiv_2509_20849.absolutelyContinuousOnInterval_of_littleLipschitzDeriv_le_indicator`,
  `Papers.arxiv_2509_20849.exists_forall_sum_abs_sub_lt_of_littleLipschitzDeriv_le_indicator`:
  the unweighted measure estimate, global $1$-Lipschitz consequence, and interval absolute
  continuity.
- `Papers.arxiv_2509_20849.lipschitzWith_of_littleLipschitzDeriv_Icc_le`,
  `Papers.arxiv_2509_20849.lipschitzConst_Icc_le_of_littleLipschitzDeriv_le`,
  `Papers.arxiv_2509_20849.abs_sub_le_mul_of_littleLipschitzDeriv_Icc_le`: a map on
  `Set.Icc (0 : ℝ) 1` whose little Lipschitz derivative is bounded above by $\gamma$ is
  $\gamma$-Lipschitz.

## Source correspondence

- Paper: `arXiv:2509.20849v1`, Section 6 ("Characterization of Lipschitz functions on a convex
  subset of a normed space", lines 907--936).
- Lemma and corollary: `\label{lem:BHMV}`, `\label{cor:BHMV}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_20849

open Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal

/-! ### Automatic continuity from finite little Lipschitz derivative -/

section AutomaticContinuity

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- If the little Lipschitz derivative `Papers.arxiv_2509_20849.littleLipschitzDeriv f x` is
finite, then `f` is continuous at `x`. -/
theorem continuousAt_of_littleLipschitzDeriv_lt_top {f : X → Y} {x : X}
    (hf : littleLipschitzDeriv f x < ⊤) : ContinuousAt f x := by
  by_contra hnc
  rw [Metric.continuousAt_iff] at hnc
  push Not at hnc
  rcases hnc with ⟨ε, hε, hfar⟩
  have htop : littleLipschitzDeriv f x = ⊤ := by
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    rw [littleLipschitzDeriv_def, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
    have hM_top : M ≠ ⊤ := ne_top_of_lt hM
    by_cases hM0 : M = 0
    · simp [hM0]
    have hMr_pos : 0 < ε / M.toReal := div_pos hε (ENNReal.toReal_pos hM0 hM_top)
    refine le_liminf_of_le (h := ?_)
    filter_upwards [Ioo_mem_nhdsGT hMr_pos] with r ⟨hr0, hr_lt⟩
    rcases hfar r hr0 with ⟨u, hu_ball, hdist⟩
    rw [bigLipRadius_def]
    refine le_iSup₂_of_le u hu_ball ?_
    have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
    refine (ENNReal.le_div_iff_mul_le (Or.inl hr_ne0) (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    have hmul_real : M.toReal * r ≤ dist (f u) (f x) := by
      have h1 : r * M.toReal ≤ ε := (lt_div_iff₀ (ENNReal.toReal_pos hM0 hM_top)).1 hr_lt |>.le
      linarith
    calc
      M * ENNReal.ofReal r
        = ENNReal.ofReal (M.toReal * r) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM_top]
      _ ≤ ENNReal.ofReal (dist (f u) (f x)) := ENNReal.ofReal_le_ofReal hmul_real
      _ = edist (f u) (f x) := (edist_dist (f u) (f x)).symm
  exact hf.ne htop

/-- Every weakly pointwise Lipschitz map between pseudometric spaces is continuous. -/
theorem IsWeaklyPointwiseLipschitz.continuous {f : X → Y} (hf : IsWeaklyPointwiseLipschitz f) :
    Continuous f := by
  rw [isWeaklyPointwiseLipschitz_iff] at hf
  exact continuous_iff_continuousAt.2 fun x ↦ continuousAt_of_littleLipschitzDeriv_lt_top (hf x)

end AutomaticContinuity

/-! ### Weighted and unweighted Buczolich–Hanson–Maga–Vértesy lemma -/

section BhmvGeneral

variable {Y : Type*} [PseudoMetricSpace Y]

private lemma volume_inter_Icc_ne_top (U : Set ℝ) (a c : ℝ) :
    volume (U ∩ Icc a c) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono inter_subset_right)

private lemma volume_Icc_inter_ne_top (E : Set ℝ) (a b : ℝ) :
    volume (Icc a b ∩ E) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono inter_subset_left)

private lemma lipschitzWith_toReal_volume_inter_Icc (U : Set ℝ) (a : ℝ) :
    LipschitzWith 1 (fun c : ℝ ↦ (volume (U ∩ Icc a c)).toReal) := by
  refine LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ ?_
  wlog hc : c₁ ≤ c₂ generalizing c₁ c₂
  · simpa [dist_comm] using this c₂ c₁ (le_of_not_ge hc)
  have hmono : (volume (U ∩ Icc a c₁)).toReal ≤ (volume (U ∩ Icc a c₂)).toReal :=
    ENNReal.toReal_mono (volume_inter_Icc_ne_top U a c₂)
      (measure_mono (inter_subset_inter_right U (Icc_subset_Icc_right hc)))
  have hsub : U ∩ Icc a c₂ ⊆ (U ∩ Icc a c₁) ∪ Ioc c₁ c₂ := by
    rintro x ⟨hxU, hax, hxc₂⟩
    by_cases hxc₁ : x ≤ c₁
    · exact Or.inl ⟨hxU, hax, hxc₁⟩
    · exact Or.inr ⟨not_le.1 hxc₁, hxc₂⟩
  have hvol_le : volume (U ∩ Icc a c₂) ≤ volume (U ∩ Icc a c₁) + ENNReal.ofReal (c₂ - c₁) := by
    calc
      volume (U ∩ Icc a c₂)
        ≤ volume ((U ∩ Icc a c₁) ∪ Ioc c₁ c₂) := measure_mono hsub
      _ ≤ volume (U ∩ Icc a c₁) + volume (Ioc c₁ c₂) := measure_union_le _ _
      _ = volume (U ∩ Icc a c₁) + ENNReal.ofReal (c₂ - c₁) := by rw [Real.volume_Ioc]
  have hreal_le :
      (volume (U ∩ Icc a c₂)).toReal ≤ (volume (U ∩ Icc a c₁)).toReal + (c₂ - c₁) := by
    have hfin : volume (U ∩ Icc a c₁) + ENNReal.ofReal (c₂ - c₁) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨volume_inter_Icc_ne_top U a c₁, ENNReal.ofReal_ne_top⟩
    calc
      (volume (U ∩ Icc a c₂)).toReal
        ≤ (volume (U ∩ Icc a c₁) + ENNReal.ofReal (c₂ - c₁)).toReal :=
            ENNReal.toReal_mono hfin hvol_le
      _ = (volume (U ∩ Icc a c₁)).toReal + (c₂ - c₁) := by
            rw [ENNReal.toReal_add (volume_inter_Icc_ne_top U a c₁) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (sub_nonneg.2 hc)]
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.2 hmono), abs_of_nonpos (sub_nonpos.2 hc)]
  linarith

private lemma exists_radius_bigLipRadius_lt {f : ℝ → Y} {s B r₀ : ℝ}
    (hr₀ : 0 < r₀) (hlip : littleLipschitzDeriv f s < ENNReal.ofReal B) :
    ∃ r ∈ Ioo 0 r₀, bigLipRadius f r s < ENNReal.ofReal B := by
  by_contra! hall
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  have hge : ENNReal.ofReal B ≤ littleLipschitzDeriv f s := by
    rw [littleLipschitzDeriv_def]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr using hall r hr
  exact not_lt_of_ge hge hlip

private lemma dist_le_open_cover_of_littleLipschitzDeriv_le_mul_indicator
    {E U : Set ℝ} {γ : ℝ≥0} {f : ℝ → Y} {a b δ η : ℝ}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ (γ : ℝ≥0∞) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    (hab : a < b) (hU : IsOpen U) (hEU : Icc a b ∩ E ⊆ U) (hδ : 0 < δ) (hη : 0 < η) :
    dist (f a) (f b) ≤ ((γ : ℝ) + δ) * (volume (U ∩ Icc a b)).toReal + η * (b - a) := by
  have hf_cont : Continuous f := by
    refine IsWeaklyPointwiseLipschitz.continuous ?_
    rw [isWeaklyPointwiseLipschitz_iff]
    intro x
    refine (hf x).trans_lt ?_
    by_cases hx : x ∈ E <;> simp [hx]
  let φ : ℝ → ℝ := fun c ↦ ((γ : ℝ) + δ) * (volume (U ∩ Icc a c)).toReal + η * (c - a)
  let S : Set ℝ := Icc a b ∩ {c : ℝ | dist (f a) (f c) ≤ φ c}
  have haS : a ∈ S := by
    refine ⟨left_mem_Icc.2 hab.le, ?_⟩
    rw [mem_ofPred_eq, dist_self]
    exact add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (by rw [sub_self, mul_zero])
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun c hc ↦ hc.1.2⟩
  have hφ_cont : Continuous φ :=
    (continuous_const.mul (lipschitzWith_toReal_volume_inter_Icc U a).continuous).add
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_const.dist hf_cont) hφ_cont)
  let s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  suffices hsb : s = b by
    rw [← hsb]
    exact hs_mem.2
  refine eq_of_le_of_not_lt hs_mem.1.2 fun hsb ↦ ?_
  by_cases hsU : s ∈ U
  · rcases Metric.isOpen_iff.1 hU s hsU with ⟨r₁, hr₁, hball₁⟩
    let r₀ : ℝ := min r₁ (b - s)
    have hr₀ : 0 < r₀ := lt_min hr₁ (sub_pos.2 hsb)
    let ε : ℝ := δ / 3
    let q : ℝ := ((γ : ℝ) + δ / 2) / ((γ : ℝ) + δ)
    have hγδ_pos : 0 < (γ : ℝ) + δ := by positivity
    have hq_pos : 0 < q := div_pos (by positivity) hγδ_pos
    have hq_lt_one : q < 1 := (div_lt_one hγδ_pos).2 (by linarith)
    have hlip_s : littleLipschitzDeriv f s < ENNReal.ofReal ((γ : ℝ) + ε) := by
      have hle_γ : littleLipschitzDeriv f s ≤ γ := by
        refine (hf s).trans ?_
        by_cases hsE : s ∈ E <;> simp [hsE]
      refine hle_γ.trans_lt ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by dsimp [ε]; linarith)
    obtain ⟨r, ⟨hr_pos, hrr₀⟩, hbig⟩ := exists_radius_bigLipRadius_lt hr₀ hlip_s
    let c : ℝ := s + q * r
    have hqr_pos : 0 < q * r := mul_pos hq_pos hr_pos
    have hqr_lt_r : q * r < r := mul_lt_of_lt_one_left hr_pos hq_lt_one
    have hsc : s < c := lt_add_of_pos_right s hqr_pos
    have hcb : c ≤ b := by
      have hr_le : r ≤ b - s := hrr₀.le.trans (min_le_right _ _)
      linarith
    have hc_ball : c ∈ Metric.ball s r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hqr_pos]
      exact hqr_lt_r
    have hdist_sc : dist (f s) (f c) ≤ ((γ : ℝ) + δ) * (c - s) := by
      rw [bigLipRadius_def] at hbig
      have hdiv_le : edist (f c) (f s) / ENNReal.ofReal r ≤ ENNReal.ofReal ((γ : ℝ) + ε) :=
        (le_iSup₂_of_le c hc_ball le_rfl).trans hbig.le
      have hmul_le : edist (f c) (f s) ≤ ENNReal.ofReal ((γ : ℝ) + ε) * ENNReal.ofReal r :=
        (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hr_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).1 hdiv_le
      rw [edist_dist, dist_comm, ← ENNReal.ofReal_mul (by positivity)] at hmul_le
      have hreal : dist (f s) (f c) ≤ ((γ : ℝ) + ε) * r :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmul_le
      have hslope : ((γ : ℝ) + ε) * r ≤ ((γ : ℝ) + δ) * (q * r) := by
        have h1 : ((γ : ℝ) + δ) * q = (γ : ℝ) + δ / 2 := mul_div_cancel₀ _ hγδ_pos.ne'
        have h2 : (γ : ℝ) + ε ≤ (γ : ℝ) + δ / 2 := by dsimp [ε]; linarith
        nlinarith
      simpa [c] using hreal.trans hslope
    have hIoc_sub : Ioc s c ⊆ U := by
      intro x ⟨hsx, hxc⟩
      apply hball₁
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hsx)]
      have h1 : x - s ≤ q * r := by dsimp [c] at hxc; linarith
      exact h1.trans_lt (hqr_lt_r.trans (hrr₀.trans_le (min_le_left _ _)))
    have hunion : U ∩ Icc a c = (U ∩ Icc a s) ∪ Ioc s c := by
      ext x
      constructor
      · rintro ⟨hxU, hax, hxc⟩
        by_cases hxs : x ≤ s
        · exact Or.inl ⟨hxU, hax, hxs⟩
        · exact Or.inr ⟨not_le.1 hxs, hxc⟩
      · rintro (⟨hxU, hax, hxs⟩ | ⟨hsx, hxc⟩)
        · exact ⟨hxU, hax, hxs.trans hsc.le⟩
        · exact ⟨hIoc_sub ⟨hsx, hxc⟩, hs_mem.1.1.trans hsx.le, hxc⟩
    have hdisj : Disjoint (U ∩ Icc a s) (Ioc s c) :=
      disjoint_left.2 fun x ⟨_, _, hxs⟩ ⟨hsx, _⟩ ↦ not_lt_of_ge hxs hsx
    have hvol_eq : (volume (U ∩ Icc a c)).toReal = (volume (U ∩ Icc a s)).toReal + (c - s) := by
      have hmeas_eq : volume (U ∩ Icc a c) = volume (U ∩ Icc a s) + ENNReal.ofReal (c - s) := by
        rw [hunion, measure_union hdisj measurableSet_Ioc, Real.volume_Ioc]
      rw [hmeas_eq, ENNReal.toReal_add (volume_inter_Icc_ne_top U a s) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (sub_nonneg.2 hsc.le)]
    have hcS : c ∈ S := by
      refine ⟨⟨hs_mem.1.1.trans hsc.le, hcb⟩, ?_⟩
      calc
        dist (f a) (f c)
          ≤ dist (f a) (f s) + dist (f s) (f c) := dist_triangle _ _ _
        _ ≤ φ s + ((γ : ℝ) + δ) * (c - s) := add_le_add hs_mem.2 hdist_sc
        _ ≤ φ c := by
              dsimp [φ]
              rw [hvol_eq]
              nlinarith
    exact not_le_of_gt hsc (le_csSup hS_bdd hcS)
  · have hsE : s ∉ E := fun hsE ↦ hsU (hEU ⟨hs_mem.1, hsE⟩)
    have hlip_zero : littleLipschitzDeriv f s = 0 :=
      nonpos_iff_eq_zero.1 ((hf s).trans (by simp [hsE]))
    have hlip_lt : littleLipschitzDeriv f s < ENNReal.ofReal (η / 2) := by
      rw [hlip_zero]
      exact ENNReal.ofReal_pos.2 (half_pos hη)
    obtain ⟨r, ⟨hr_pos, hrb⟩, hbig⟩ := exists_radius_bigLipRadius_lt (sub_pos.2 hsb) hlip_lt
    let c : ℝ := s + r / 2
    have hsc : s < c := lt_add_of_pos_right s (half_pos hr_pos)
    have hcb : c ≤ b := by dsimp [c]; linarith
    have hc_ball : c ∈ Metric.ball s r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    have hdist_sc : dist (f s) (f c) ≤ η * (c - s) := by
      rw [bigLipRadius_def] at hbig
      have hdiv_le : edist (f c) (f s) / ENNReal.ofReal r ≤ ENNReal.ofReal (η / 2) :=
        (le_iSup₂_of_le c hc_ball le_rfl).trans hbig.le
      have hmul_le : edist (f c) (f s) ≤ ENNReal.ofReal (η / 2) * ENNReal.ofReal r :=
        (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hr_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).1 hdiv_le
      rw [edist_dist, dist_comm, ← ENNReal.ofReal_mul (half_pos hη).le] at hmul_le
      have hreal : dist (f s) (f c) ≤ η / 2 * r :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmul_le
      have heq : η / 2 * r = η * (c - s) := by dsimp [c]; ring
      exact hreal.trans_eq heq
    have hvol_mono : (volume (U ∩ Icc a s)).toReal ≤ (volume (U ∩ Icc a c)).toReal :=
      ENNReal.toReal_mono (volume_inter_Icc_ne_top U a c)
        (measure_mono (inter_subset_inter_right U (Icc_subset_Icc_right hsc.le)))
    have hcS : c ∈ S := by
      refine ⟨⟨hs_mem.1.1.trans hsc.le, hcb⟩, ?_⟩
      calc
        dist (f a) (f c)
          ≤ dist (f a) (f s) + dist (f s) (f c) := dist_triangle _ _ _
        _ ≤ φ s + η * (c - s) := add_le_add hs_mem.2 hdist_sc
        _ ≤ φ c := by
              dsimp [φ]
              have hγδ_nonneg : 0 ≤ (γ : ℝ) + δ := by positivity
              nlinarith
    exact not_le_of_gt hsc (le_csSup hS_bdd hcS)

/-- Weighted Buczolich–Hanson–Maga–Vértesy lemma (real distance form): if `f : ℝ → Y` into a
pseudometric space satisfies `lip f x ≤ γ · 1_E(x)` everywhere for `γ : ℝ≥0` and `E : Set ℝ`, then
`dist (f a) (f b) ≤ γ * (volume (Icc a b ∩ E)).toReal` for all `a ≤ b`. -/
theorem dist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator
    {E : Set ℝ} {γ : ℝ≥0} {f : ℝ → Y}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ (γ : ℝ≥0∞) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    {a b : ℝ} (hab : a ≤ b) :
    dist (f a) (f b) ≤ (γ : ℝ) * (volume (Icc a b ∩ E)).toReal := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [dist_self]
    positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₁ : ℝ := ε / (3 * ((γ : ℝ) + 1))
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  have hfin : volume (Icc a b ∩ E) ≠ ⊤ := volume_Icc_inter_ne_top E a b
  obtain ⟨U, hEU, hU_open, hU_vol⟩ :=
    (Icc a b ∩ E).exists_isOpen_lt_add hfin (ENNReal.ofReal_pos.2 hε₁_pos).ne'
  have hU_inter_toReal :
      (volume (U ∩ Icc a b)).toReal ≤ (volume (Icc a b ∩ E)).toReal + ε₁ := by
    have hsum_ne_top : volume (Icc a b ∩ E) + ENNReal.ofReal ε₁ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
    have hle : volume (U ∩ Icc a b) ≤ volume (Icc a b ∩ E) + ENNReal.ofReal ε₁ :=
      (measure_mono inter_subset_left).trans hU_vol.le
    calc
      (volume (U ∩ Icc a b)).toReal
        ≤ (volume (Icc a b ∩ E) + ENNReal.ofReal ε₁).toReal :=
            ENNReal.toReal_mono hsum_ne_top hle
      _ = (volume (Icc a b ∩ E)).toReal + ε₁ := by
            rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hε₁_pos.le]
  have hU_inter_le_len : (volume (U ∩ Icc a b)).toReal ≤ b - a := by
    have hle : volume (U ∩ Icc a b) ≤ ENNReal.ofReal (b - a) :=
      (measure_mono inter_subset_right).trans_eq Real.volume_Icc
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.2 hab_lt.le))
  let δ : ℝ := ε / (3 * (b - a))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hcov := dist_le_open_cover_of_littleLipschitzDeriv_le_mul_indicator
    hf hab_lt hU_open hEU hδ_pos hδ_pos
  have hterm1 : (γ : ℝ) * ε₁ ≤ ε / 3 := by
    have hγ_le : (γ : ℝ) ≤ (γ : ℝ) + 1 := by linarith
    have h1 : ((γ : ℝ) + 1) * ε₁ = ε / 3 := by
      dsimp [ε₁]
      field_simp
    nlinarith
  have hterm2 : δ * (volume (U ∩ Icc a b)).toReal ≤ ε / 3 := by
    have h1 : δ * (b - a) = ε / 3 := by
      dsimp [δ]
      have hba : b - a ≠ 0 := (sub_pos.2 hab_lt).ne'
      field_simp
    nlinarith
  have hterm3 : δ * (b - a) = ε / 3 := by
    dsimp [δ]
    have hba : b - a ≠ 0 := (sub_pos.2 hab_lt).ne'
    field_simp
  have hexpand :
      ((γ : ℝ) + δ) * (volume (U ∩ Icc a b)).toReal + δ * (b - a) ≤
        (γ : ℝ) * (volume (Icc a b ∩ E)).toReal + ε := by
    have hγ_nonneg : (0 : ℝ) ≤ γ := NNReal.coe_nonneg γ
    nlinarith
  exact hcov.trans hexpand

/-- Weighted Buczolich–Hanson–Maga–Vértesy lemma (extended distance form): if `f : ℝ → Y` into a
pseudometric space satisfies `lip f x ≤ γ · 1_E(x)` everywhere for `γ : ℝ≥0` and `E : Set ℝ`, then
`edist (f a) (f b) ≤ γ * volume (Icc a b ∩ E)` for all `a ≤ b`. -/
theorem edist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator
    {E : Set ℝ} {γ : ℝ≥0} {f : ℝ → Y}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ (γ : ℝ≥0∞) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    {a b : ℝ} (hab : a ≤ b) :
    edist (f a) (f b) ≤ (γ : ℝ≥0∞) * volume (Icc a b ∩ E) := by
  have hreal := dist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator hf hab
  rw [edist_dist]
  calc
    ENNReal.ofReal (dist (f a) (f b))
      ≤ ENNReal.ofReal ((γ : ℝ) * (volume (Icc a b ∩ E)).toReal) :=
          ENNReal.ofReal_le_ofReal hreal
    _ = (γ : ℝ≥0∞) * volume (Icc a b ∩ E) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg γ), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal (volume_Icc_inter_ne_top E a b)]

/-- Buczolich–Hanson–Maga–Vértesy lemma (extended distance form): if `f : ℝ → Y` into a
pseudometric space satisfies `lip f ≤ 1_E` for `E : Set ℝ`, then
`edist (f a) (f b) ≤ volume (Icc a b ∩ E)` for all `a ≤ b`. -/
theorem edist_le_volume_inter_of_littleLipschitzDeriv_le_indicator
    {E : Set ℝ} {f : ℝ → Y}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    {a b : ℝ} (hab : a ≤ b) :
    edist (f a) (f b) ≤ volume (Icc a b ∩ E) := by
  have hf1 : ∀ x : ℝ,
      littleLipschitzDeriv f x ≤ ((1 : ℝ≥0) : ℝ≥0∞) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro x
    simpa using hf x
  simpa using edist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator hf1 hab

/-- Buczolich–Hanson–Maga–Vértesy lemma (real distance form): if `f : ℝ → Y` into a pseudometric
space satisfies `lip f ≤ 1_E` for `E : Set ℝ`, then
`dist (f a) (f b) ≤ (volume (Icc a b ∩ E)).toReal` for all `a ≤ b`. -/
theorem dist_le_volume_inter_of_littleLipschitzDeriv_le_indicator
    {E : Set ℝ} {f : ℝ → Y}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    {a b : ℝ} (hab : a ≤ b) :
    dist (f a) (f b) ≤ (volume (Icc a b ∩ E)).toReal := by
  have hf1 : ∀ x : ℝ,
      littleLipschitzDeriv f x ≤ ((1 : ℝ≥0) : ℝ≥0∞) * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro x
    simpa using hf x
  simpa using dist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator hf1 hab

/-- If `f : ℝ → Y` satisfies `lip f ≤ 1_E` for some `E : Set ℝ`, then `f` is globally
`1`-Lipschitz. -/
theorem lipschitzWith_one_of_littleLipschitzDeriv_le_indicator
    {E : Set ℝ} {f : ℝ → Y}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) :
    LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  wlog hab : a ≤ b generalizing a b
  · simpa [dist_comm] using this b a (le_of_not_ge hab)
  have hdist := dist_le_volume_inter_of_littleLipschitzDeriv_le_indicator hf hab
  have hvol : (volume (Icc a b ∩ E)).toReal ≤ b - a := by
    have hle : volume (Icc a b ∩ E) ≤ ENNReal.ofReal (b - a) :=
      (measure_mono inter_subset_left).trans_eq Real.volume_Icc
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.2 hab))
  rw [NNReal.coe_one, one_mul, dist_comm a b, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)]
  exact hdist.trans hvol

/-- If `f : ℝ → Y` satisfies `lip f ≤ 1_E` for some `E : Set ℝ`, then `f` is absolutely continuous
on `uIcc a b` for every `a b : ℝ`. -/
theorem absolutelyContinuousOnInterval_of_littleLipschitzDeriv_le_indicator
    {E : Set ℝ} {f : ℝ → Y}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b :=
  (lipschitzWith_one_of_littleLipschitzDeriv_le_indicator hf).lipschitzOnWith
    |>.absolutelyContinuousOnInterval

end BhmvGeneral

section BhmvReal

/-- Real-valued Buczolich–Hanson–Maga–Vértesy lemma: if `E : Set ℝ` and `f : ℝ → ℝ` satisfies
`lip f ≤ 1_E`, then `|f a - f b| ≤ (volume (Icc a b ∩ E)).toReal` for all `a ≤ b`. -/
theorem abs_sub_le_volume_inter_of_littleLipschitzDeriv_le_indicator
    {E : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    {a b : ℝ} (hab : a ≤ b) :
    |f a - f b| ≤ (volume (Icc a b ∩ E)).toReal := by
  simpa [Real.dist_eq] using dist_le_volume_inter_of_littleLipschitzDeriv_le_indicator hf hab

/-- Classical `ε`-`δ` absolute continuity consequence of the Buczolich–Hanson–Maga–Vértesy lemma:
if `f : ℝ → ℝ` satisfies `lip f ≤ 1_E`, then for every `ε > 0` there exists `δ > 0` such that for
any finite collection of pairwise disjoint open intervals `(a i, b i)` (`i ∈ s`) with `a i ≤ b i`
and `∑ i ∈ s, (b i - a i) < δ`, one has `∑ i ∈ s, |f (b i) - f (a i)| < ε`. -/
theorem exists_forall_sum_abs_sub_lt_of_littleLipschitzDeriv_le_indicator
    {E : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, littleLipschitzDeriv f x ≤ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ι : Type*} (s : Finset ι) (a b : ι → ℝ),
      (∀ i ∈ s, a i ≤ b i) →
      (s : Set ι).PairwiseDisjoint (fun i ↦ Ioo (a i) (b i)) →
      ∑ i ∈ s, (b i - a i) < δ →
      ∑ i ∈ s, |f (b i) - f (a i)| < ε := by
  refine ⟨ε, hε, fun s a b hab hdisj hsum ↦ ?_⟩
  have hmeas_union :
      volume (⋃ i ∈ s, Ioo (a i) (b i)) = ∑ i ∈ s, ENNReal.ofReal (b i - a i) := by
    rw [measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo]
    exact Finset.sum_congr rfl fun i _ ↦ Real.volume_Ioo
  have hsum_eq :
      (volume (⋃ i ∈ s, Ioo (a i) (b i))).toReal = ∑ i ∈ s, (b i - a i) := by
    rw [hmeas_union, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun i hi ↦ ENNReal.toReal_ofReal (sub_nonneg.2 (hab i hi))
  have hlip := lipschitzWith_one_of_littleLipschitzDeriv_le_indicator hf
  refine lt_of_le_of_lt ?_ (hsum_eq.trans_lt hsum)
  rw [hsum_eq]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 := hlip.dist_le_mul (b i) (a i)
  simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hab i hi))] using h1

end BhmvReal

/-! ### Unit-interval global Lipschitz corollary -/

section UnitIntervalCorollary

variable {Y : Type*} [PseudoMetricSpace Y]

private def clampUnitInterval (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma clampUnitInterval_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clampUnitInterval t = ⟨t, ht⟩ := by
  ext
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma lipschitzWith_clampUnitInterval : LipschitzWith 1 clampUnitInterval := by
  have hmin : LipschitzWith 1 (fun t : ℝ ↦ min (1 : ℝ) t) := by
    simpa [max_eq_right (zero_le_one : (0 : ℝ≥0) ≤ 1)] using
      (LipschitzWith.const (1 : ℝ)).min LipschitzWith.id
  have hmax : LipschitzWith 1 (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) := by
    simpa [max_eq_right (zero_le_one : (0 : ℝ≥0) ≤ 1)] using
      (LipschitzWith.const (0 : ℝ)).max hmin
  intro x y
  exact hmax x y

private lemma littleLipschitzDeriv_comp_clampUnitInterval_le
    {γ : ℝ≥0} {f : Icc (0 : ℝ) 1 → Y}
    (hf : ∀ x : Icc (0 : ℝ) 1, littleLipschitzDeriv f x ≤ γ) (t : ℝ) :
    littleLipschitzDeriv (f ∘ clampUnitInterval) t ≤
      (γ : ℝ≥0∞) * (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht, mul_one]
    refine le_trans ?_ (hf ⟨t, ht⟩)
    rw [littleLipschitzDeriv_def, littleLipschitzDeriv_def]
    refine liminf_le_liminf (Eventually.of_forall fun r ↦ ?_)
    rw [bigLipRadius_def, bigLipRadius_def]
    refine iSup₂_le fun u hu ↦ ?_
    have hclamp_t : clampUnitInterval t = ⟨t, ht⟩ := clampUnitInterval_of_mem ht
    have hclamp_ball : clampUnitInterval u ∈ Metric.ball (⟨t, ht⟩ : Icc (0 : ℝ) 1) r := by
      rw [Metric.mem_ball, ← hclamp_t]
      exact (lipschitzWith_clampUnitInterval.dist_le_mul u t).trans_lt
        (by simpa using Metric.mem_ball.1 hu)
    have hval : edist ((f ∘ clampUnitInterval) u) ((f ∘ clampUnitInterval) t) / ENNReal.ofReal r =
        edist (f (clampUnitInterval u)) (f ⟨t, ht⟩) / ENNReal.ofReal r := by
      simp [Function.comp_apply, hclamp_t]
    rw [hval]
    exact le_iSup₂_of_le (clampUnitInterval u) hclamp_ball le_rfl
  · rw [indicator_of_notMem ht, mul_zero, nonpos_iff_eq_zero]
    have hconst : (f ∘ clampUnitInterval) =ᶠ[𝓝 t] fun _ ↦ f (clampUnitInterval t) := by
      by_cases ht0 : t < 0
      · filter_upwards [Iio_mem_nhds ht0] with u (hu : u < 0)
        have h1 : clampUnitInterval u = ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
          ext; exact max_eq_left ((min_le_right 1 u).trans hu.le)
        have h2 : clampUnitInterval t = ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
          ext; exact max_eq_left ((min_le_right 1 t).trans ht0.le)
        simp [h1, h2]
      · have ht1 : 1 < t := lt_of_not_ge fun hle1 ↦ ht ⟨not_lt.1 ht0, hle1⟩
        filter_upwards [Ioi_mem_nhds ht1] with u (hu : 1 < u)
        have h1 : clampUnitInterval u = ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
          ext; change max 0 (min 1 u) = 1; rw [min_eq_left hu.le, max_eq_right zero_le_one]
        have h2 : clampUnitInterval t = ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
          ext; change max 0 (min 1 t) = 1; rw [min_eq_left ht1.le, max_eq_right zero_le_one]
        simp [h1, h2]
    rw [littleLipschitzDeriv_congr hconst, littleLipschitzDeriv_const]

/-- If `f : Set.Icc (0 : ℝ) 1 → Y` into a pseudometric space satisfies
`Papers.arxiv_2509_20849.littleLipschitzDeriv f x ≤ γ` for all `x ∈ Set.Icc (0 : ℝ) 1`, then
`f` is `γ`-Lipschitz. -/
theorem lipschitzWith_of_littleLipschitzDeriv_Icc_le
    {γ : ℝ≥0} {f : Icc (0 : ℝ) 1 → Y}
    (hf : ∀ x : Icc (0 : ℝ) 1, littleLipschitzDeriv f x ≤ γ) :
    LipschitzWith γ f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · simpa [dist_comm] using this y x (le_of_not_ge hxy)
  have hxy_val : x.1 ≤ y.1 := hxy
  have hbound := dist_le_mul_volume_inter_of_littleLipschitzDeriv_le_mul_indicator
    (littleLipschitzDeriv_comp_clampUnitInterval_le hf) hxy_val
  have hinter : Icc x.1 y.1 ∩ Icc (0 : ℝ) 1 = Icc x.1 y.1 :=
    inter_eq_left.2 (Icc_subset_Icc x.2.1 y.2.2)
  have hvol : (volume (Icc x.1 y.1 ∩ Icc (0 : ℝ) 1)).toReal = y.1 - x.1 := by
    rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hxy_val)]
  have hfx : (f ∘ clampUnitInterval) x.1 = f x := by
    simp [clampUnitInterval_of_mem x.2]
  have hfy : (f ∘ clampUnitInterval) y.1 = f y := by
    simp [clampUnitInterval_of_mem y.2]
  rw [hfx, hfy, hvol] at hbound
  have hdist_xy : dist x y = y.1 - x.1 := by
    rw [Subtype.dist_eq, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy_val)]
  rwa [← hdist_xy] at hbound

/-- Real-parameter global Lipschitz constant bound on `Set.Icc (0 : ℝ) 1`: if `γ > 0` and
`f : Set.Icc (0 : ℝ) 1 → Y` satisfies `lip f x ≤ ENNReal.ofReal γ` on `[0, 1]`, then
`Papers.arxiv_2509_20849.lipschitzConst f ≤ ENNReal.ofReal γ`. -/
theorem lipschitzConst_Icc_le_of_littleLipschitzDeriv_le
    {γ : ℝ} (hγ : 0 < γ) {f : Icc (0 : ℝ) 1 → Y}
    (hf : ∀ x : Icc (0 : ℝ) 1, littleLipschitzDeriv f x ≤ ENNReal.ofReal γ) :
    lipschitzConst f ≤ ENNReal.ofReal γ := by
  let γ₀ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hcoe : ENNReal.ofReal γ = (γ₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hγ.le
  rw [hcoe]
  refine lipschitzConst_le_of_lipschitzWith
    (lipschitzWith_of_littleLipschitzDeriv_Icc_le fun x ↦ ?_)
  rw [← hcoe]
  exact hf x

end UnitIntervalCorollary

/-- Real-valued unit-interval Lipschitz corollary: if `γ > 0` and `f : Set.Icc (0 : ℝ) 1 → ℝ`
satisfies `lip f x ≤ ENNReal.ofReal γ` for all `x ∈ Set.Icc (0 : ℝ) 1`, then `f` is `γ`-Lipschitz
(`|f x - f y| ≤ γ * |x.1 - y.1|`). -/
theorem abs_sub_le_mul_of_littleLipschitzDeriv_Icc_le
    {γ : ℝ} (hγ : 0 < γ) {f : Icc (0 : ℝ) 1 → ℝ}
    (hf : ∀ x : Icc (0 : ℝ) 1, littleLipschitzDeriv f x ≤ ENNReal.ofReal γ)
    (x y : Icc (0 : ℝ) 1) :
    |f x - f y| ≤ γ * |x.1 - y.1| := by
  let γ₀ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hcoe : ENNReal.ofReal γ = (γ₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hγ.le
  have hlip : LipschitzWith γ₀ f := by
    refine lipschitzWith_of_littleLipschitzDeriv_Icc_le fun z ↦ ?_
    rw [← hcoe]
    exact hf z
  have h := hlip.dist_le_mul x y
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at h
  exact h

end Papers.arxiv_2509_20849
