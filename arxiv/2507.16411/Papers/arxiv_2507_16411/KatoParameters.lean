module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.KatoSpace

/-!
# Kato Scaling Exponents, Nemytskii Maps, and Fractional Source Estimates

Formalizes the dispersive $L^q \to L^r$ semigroup operators, power-Lipschitz Nemytskii maps,
fractional Riemann–Liouville $L^{q/p_1}$ source bounds, and existence of admissible Kato scaling
parameters $(q, \beta, a_1, a_2)$ on the balanced line $p_2 = \tilde{p}_2(\gamma, p_1)$
(`arXiv:2507.16411`, Section 3).

## Main declarations

* `Papers.arxiv_2507_16411.katoDispConst`, `Papers.arxiv_2507_16411.nemytskiiLpGeneral`,
  `Papers.arxiv_2507_16411.nemytskiiLp`, `Papers.arxiv_2507_16411.katoNonlocalSrcGeneral`,
  `Papers.arxiv_2507_16411.katoNonlocalSrc`, `Papers.arxiv_2507_16411.freeHeatKatoFiber`:
  bundled $L^p$ semigroup, Nemytskii, and fractional time-memory operators.
* `Papers.arxiv_2507_16411.KatoParams`, `Papers.arxiv_2507_16411.exists_katoParams`:
  existence of admissible Kato scaling parameters $(q, \beta, a_1, a_2)$ for $p_1 > p_1^*(\gamma)$
  and $p_2 = \tilde{p}_2(\gamma, p_1)$.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 3 (`\label{sec3}`, lines 426–470) & Remark 1.1(c) (line 228).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

section KatoParameters

variable {n : ℕ}

theorem heisenbergHeatSemigroup_congr_ae {n : ℕ} (t : ℝ)
    {f g : HeisenbergGroupN n → ℝ} (hfg : f =ᵐ[volume] g) :
    heisenbergHeatSemigroup n t f =ᵐ[volume] heisenbergHeatSemigroup n t g := by
  rcases le_or_gt t 0 with ht | ht
  · filter_upwards [hfg] with η hη
    rw [heisenbergHeatSemigroup_of_nonpos ht, heisenbergHeatSemigroup_of_nonpos ht, hη]
  · refine Eventually.of_forall fun η ↦ ?_
    rw [heisenbergHeatSemigroup_of_pos ht, heisenbergHeatSemigroup_of_pos ht]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with ζ hζ; rw [hζ]

/-- Choice of dispersive $L^q \to L^r$ constant $C_n > 0$ from
`exists_eLpNorm_heisenbergHeatSemigroup_rpow_le`. -/
noncomputable def katoDispConst (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  (exists_eLpNorm_heisenbergHeatSemigroup_rpow_le hn).choose

theorem katoDispConst_pos (n : ℕ) (hn : 1 ≤ n) : 0 < katoDispConst n hn :=
  (exists_eLpNorm_heisenbergHeatSemigroup_rpow_le hn).choose_spec.1

theorem coeFn_heisenbergHeatSemigroupToLp_of_pos (hn : 1 ≤ n) {q r : ℝ} (hq : 1 ≤ q)
    (hqr : q ≤ r) {t : ℝ} (ht : 0 < t)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    (heisenbergHeatSemigroupToLp hn hq hqr t φ : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      heisenbergHeatSemigroup n t φ := by
  rw [heisenbergHeatSemigroupToLp_def]
  split_ifs
  exact ((exists_eLpNorm_heisenbergHeatSemigroup_rpow_le hn).choose_spec.2 hq hqr
    (Lp.memLp φ) ht).1.coeFn_toLp

theorem norm_heisenbergHeatSemigroupToLp_le (hn : 1 ≤ n) {q r : ℝ} (hq : 1 ≤ q)
    (hqr : q ≤ r) {t : ℝ} (ht : 0 < t)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    ‖heisenbergHeatSemigroupToLp hn hq hqr t φ‖ ≤
      katoDispConst n hn * t ^ (-((homDimNat n : ℝ) / 2) * (1 / q - 1 / r)) * ‖φ‖ := by
  rw [heisenbergHeatSemigroupToLp_def]
  split_ifs
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ((exists_eLpNorm_heisenbergHeatSemigroup_rpow_le hn).choose_spec.2 hq hqr
    (Lp.memLp φ) ht).2

theorem heisenbergHeatSemigroupToLp_add (hn : 1 ≤ n) {p r : ℝ} (hp : 1 ≤ p) (hpr : p ≤ r)
    {t : ℝ} (ht : 0 < t) (x y : Lp ℝ (ENNReal.ofReal p) volume) :
    heisenbergHeatSemigroupToLp hn hp hpr t (x + y) =
      heisenbergHeatSemigroupToLp hn hp hpr t x + heisenbergHeatSemigroupToLp hn hp hpr t y := by
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (heisenbergHeatSemigroupToLp hn hp hpr t x)
      (heisenbergHeatSemigroupToLp hn hp hpr t y),
    coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr ht x,
    coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr ht y,
    coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr ht (x + y),
    heisenbergHeatSemigroup_congr_ae t (Lp.coeFn_add x y)] with η h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, h4, h5,
    heisenbergHeatSemigroup_add_of_memLp hn hp_enn (Lp.memLp x) (Lp.memLp y) t η]

theorem heisenbergHeatSemigroupToLp_sub (hn : 1 ≤ n) {p r : ℝ} (hp : 1 ≤ p) (hpr : p ≤ r)
    {t : ℝ} (ht : 0 < t) (x y : Lp ℝ (ENNReal.ofReal p) volume) :
    heisenbergHeatSemigroupToLp hn hp hpr t x - heisenbergHeatSemigroupToLp hn hp hpr t y =
      heisenbergHeatSemigroupToLp hn hp hpr t (x - y) := by
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (heisenbergHeatSemigroupToLp hn hp hpr t x)
      (heisenbergHeatSemigroupToLp hn hp hpr t y),
    coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr ht x,
    coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr ht y,
    coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr ht (x - y),
    heisenbergHeatSemigroup_congr_ae t (Lp.coeFn_sub x y)] with η h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, h5,
    heisenbergHeatSemigroup_sub_of_memLp hn hp_enn (Lp.memLp x) (Lp.memLp y) t η]

theorem aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp (hn : 1 ≤ n)
    {p r : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal r)]
    (hp : 1 ≤ p) (hpr : p ≤ r) {S : Set ℝ} {t : ℝ} (hS : Ioo 0 t ⊆ S)
    {M : ℝ → Lp ℝ (ENNReal.ofReal p) volume}
    (hM : AEStronglyMeasurable M (volume.restrict S)) :
    AEStronglyMeasurable (fun s : ℝ ↦ heisenbergHeatSemigroupToLp hn hp hpr (t - s) (M s))
      (volume.restrict (Ioo 0 t)) := by
  classical
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let T := heisenbergHeatSemigroupToLp hn hp hpr
  let Sem := heisenbergHeatSemigroupLp n hn (ENNReal.ofReal r)
  have hsemi : ∀ (c : Lp ℝ (ENNReal.ofReal p) volume) {r₀ h₀ : ℝ},
      0 < r₀ → 0 < h₀ → T (r₀ + h₀) c = Sem r₀ (T h₀ c) := by
    intro c r₀ h₀ hr₀ hh₀
    apply Lp.ext
    filter_upwards [coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr (add_pos hr₀ hh₀) c,
      coeFn_heisenbergHeatSemigroupLp hn r₀ (T h₀ c),
      heisenbergHeatSemigroup_congr_ae (n := n) r₀
        (coeFn_heisenbergHeatSemigroupToLp_of_pos hn hp hpr hh₀ c)] with η h1 h2 h3
    rw [h1, h2, h3, heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp hn hp_enn
      (Lp.memLp c) hr₀.le hh₀.le η]
  have hcont : ∀ c : Lp ℝ (ENNReal.ofReal p) volume,
      ContinuousOn (fun s : ℝ ↦ T (t - s) c) (Ioo 0 t) := by
    intro c; rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
    let th : ℝ := (t - s₀) / 2; have hth : 0 < th := half_pos (sub_pos.mpr hs₀.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (((continuous_heisenbergHeatSemigroupLp hn ENNReal.ofReal_ne_top (T th c)).comp
        ((continuous_const (y := t - th)).sub continuous_id)).continuousAt (x := s₀)) ε hε
    refine ⟨min th δ, lt_min hth hδ, fun s _ hd ↦ ?_⟩
    have hgt : th < t - s := by
      have h1 := lt_of_lt_of_le hd (min_le_left _ _)
      rw [Real.dist_eq, abs_lt] at h1; dsimp [th] at h1 ⊢; linarith
    have heq : ∀ s' : ℝ, th < t - s' → T (t - s') c = Sem (t - th - s') (T th c) := by
      intro s' hs'
      conv_lhs => rw [show t - s' = (t - th - s') + th by ring]
      exact hsemi c (by linarith) hth
    rw [heq s hgt, heq s₀ (by dsimp only [th]; linarith [hs₀.2])]
    exact hball (lt_of_lt_of_le hd (min_le_right _ _))
  have hM' := hM.mono_measure (Measure.restrict_mono hS le_rfl)
  let M₀ := hM'.stronglyMeasurable_mk
  have happrox : ∀ k : ℕ,
      AEStronglyMeasurable (fun s : ℝ ↦ T (t - s) (M₀.approx k s)) (volume.restrict (Ioo 0 t)) := by
    intro k; induction M₀.approx k using SimpleFunc.induction with
    | @const c s₀ hs₀ =>
      have heq : (fun s : ℝ ↦ T (t - s)
          ((SimpleFunc.piecewise s₀ hs₀ (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) s)) =
          s₀.piecewise (fun s : ℝ ↦ T (t - s) c) (fun s : ℝ ↦ T (t - s) 0) := by
        funext s; by_cases hs : s ∈ s₀ <;> simp [hs]
      rw [heq]
      exact (((hcont c).aestronglyMeasurable measurableSet_Ioo).mono_measure
        Measure.restrict_le_self).piecewise hs₀.nullMeasurableSet
        (((hcont 0).aestronglyMeasurable measurableSet_Ioo).mono_measure Measure.restrict_le_self)
    | @add f₁ f₂ _ ih₁ ih₂ =>
      have heq : (fun s : ℝ ↦ T (t - s) ((f₁ + f₂) s)) =
          (fun s : ℝ ↦ T (t - s) (f₁ s)) + (fun s : ℝ ↦ T (t - s) (f₂ s)) := by
        funext s; simp only [add_apply, Pi.add_apply]
        by_cases hs : s < t
        · exact heisenbergHeatSemigroupToLp_add hn hp hpr (sub_pos.mpr hs) (f₁ s) (f₂ s)
        · have hle : t - s ≤ 0 := sub_nonpos.mpr (not_lt.mp hs)
          simp [T, heisenbergHeatSemigroupToLp_of_nonpos hn hp hpr hle]
      rw [heq]; exact ih₁.add ih₂
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hM'.ae_eq_mk] with s hs hmk
  dsimp only [T]
  rw [tendsto_iff_norm_sub_tendsto_zero, hmk]
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hlim := Tendsto.const_mul
    (katoDispConst n hn * (t - s) ^ (-((homDimNat n : ℝ) / 2) * (1 / p - 1 / r)))
    (tendsto_iff_norm_sub_tendsto_zero.mp (M₀.tendsto_approx s))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [heisenbergHeatSemigroupToLp_sub hn hp hpr hts]
  exact norm_heisenbergHeatSemigroupToLp_le hn hp hpr hts _

/-- Nemytskii composition $u \mapsto f \circ u$ from $L^q(\mathbf{H}_n)$ to
$L^{q/p}(\mathbf{H}_n)$ for `IsPowerLipschitz c p f` with $1 < p \le q$ and $f(0) = 0$. -/
noncomputable def nemytskiiLpGeneral {c p q : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hpq : p ≤ q) (hf₀ : f 0 = 0)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    Lp ℝ (ENNReal.ofReal (q / p)) (volume : Measure (HeisenbergGroupN n)) :=
  (hf.memLp_comp hp hpq hf₀ (Lp.memLp φ)).toLp (fun η ↦ f (φ η))

/-- Pure-power Nemytskii composition $u \mapsto |u|^{p - 1} u$ from $L^q(\mathbf{H}_n)$ to
$L^{q/p}(\mathbf{H}_n)$. -/
noncomputable abbrev nemytskiiLp {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    Lp ℝ (ENNReal.ofReal (q / p)) (volume : Measure (HeisenbergGroupN n)) :=
  nemytskiiLpGeneral (isPowerLipschitz_signedPower hp) hp hpq (signedPower_zero p) φ

theorem coeFn_nemytskiiLpGeneral {c p q : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hpq : p ≤ q) (hf₀ : f 0 = 0)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    (nemytskiiLpGeneral hf hp hpq hf₀ φ : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      fun η ↦ f (φ η) :=
  (hf.memLp_comp hp hpq hf₀ (Lp.memLp φ)).coeFn_toLp

theorem coeFn_nemytskiiLp {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    (nemytskiiLp hp hpq φ : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      fun η ↦ signedPower p (φ η) :=
  coeFn_nemytskiiLpGeneral (isPowerLipschitz_signedPower hp) hp hpq (signedPower_zero p) φ

theorem norm_nemytskiiLpGeneral_le {c p q : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hpq : p ≤ q) (hf₀ : f 0 = 0)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    ‖nemytskiiLpGeneral hf hp hpq hf₀ φ‖ ≤ c * ‖φ‖ ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rw [nemytskiiLpGeneral, Lp.norm_toLp, Lp.norm_def,
    ENNReal.toReal_rpow (eLpNorm (⇑φ) (ENNReal.ofReal q) volume) p,
    ← ENNReal.toReal_ofReal hf.1, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hp₀.le (Lp.eLpNorm_ne_top φ)).ne)
    (hf.eLpNorm_comp_le hp hpq hf₀ (Lp.aestronglyMeasurable φ))

theorem norm_nemytskiiLpGeneral_sub_le {c p q : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hpq : p ≤ q) (hf₀ : f 0 = 0)
    (φ₁ φ₂ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    ‖nemytskiiLpGeneral hf hp hpq hf₀ φ₁ - nemytskiiLpGeneral hf hp hpq hf₀ φ₂‖ ≤
      c * ‖φ₁ - φ₂‖ * (‖φ₁‖ ^ (p - 1) + ‖φ₂‖ ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hae : (↑(nemytskiiLpGeneral hf hp hpq hf₀ φ₁ - nemytskiiLpGeneral hf hp hpq hf₀ φ₂) :
      HeisenbergGroupN n → ℝ) =ᵐ[volume] fun η ↦ f (φ₁ η) - f (φ₂ η) := by
    filter_upwards [Lp.coeFn_sub (nemytskiiLpGeneral hf hp hpq hf₀ φ₁)
        (nemytskiiLpGeneral hf hp hpq hf₀ φ₂),
      MemLp.coeFn_toLp (hf.memLp_comp hp hpq hf₀ (Lp.memLp φ₁)),
      MemLp.coeFn_toLp (hf.memLp_comp hp hpq hf₀ (Lp.memLp φ₂))] with η h1 h2 h3
    rw [h1, Pi.sub_apply]
    dsimp only [nemytskiiLpGeneral]
    rw [h2, h3]
  rw [Lp.norm_def, eLpNorm_congr_ae hae, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub φ₁ φ₂),
    Lp.norm_def, Lp.norm_def,
    ENNReal.toReal_rpow (eLpNorm (⇑φ₁) (ENNReal.ofReal q) volume) (p - 1),
    ENNReal.toReal_rpow (eLpNorm (⇑φ₂) (ENNReal.ofReal q) volume) (p - 1),
    ← ENNReal.toReal_add
      (ENNReal.rpow_lt_top_of_nonneg hp1.le (Lp.eLpNorm_ne_top φ₁)).ne
      (ENNReal.rpow_lt_top_of_nonneg hp1.le (Lp.eLpNorm_ne_top φ₂)).ne,
    ← ENNReal.toReal_ofReal hf.1, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (eLpNorm_congr_ae (Lp.coeFn_sub φ₁ φ₂) ▸ Lp.eLpNorm_ne_top (φ₁ - φ₂)))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hp1.le (Lp.eLpNorm_ne_top φ₁),
        ENNReal.rpow_lt_top_of_nonneg hp1.le (Lp.eLpNorm_ne_top φ₂)⟩).ne)
    (hf.eLpNorm_comp_sub_le hp hpq (Lp.aestronglyMeasurable φ₁) (Lp.aestronglyMeasurable φ₂))

theorem continuous_nemytskiiLpGeneral {c p q : ℝ} {f : ℝ → ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (q / p))]
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hpq : p ≤ q) (hf₀ : f 0 = 0) :
    Continuous (nemytskiiLpGeneral (n := n) hf hp hpq hf₀) := by
  rw [Metric.continuous_iff]; intro φ₀ ε hε
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hc1 : 0 < c + 1 := by linarith [hf.1]
  let M : ℝ := 2 * (c + 1) * (‖φ₀‖ + 1) ^ (p - 1); have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun φ hφ ↦ ?_⟩
  rw [dist_eq_norm] at hφ ⊢
  have hnφ : ‖φ‖ ≤ ‖φ₀‖ + 1 := by
    have htri := norm_add_le φ₀ (φ - φ₀); rw [add_sub_cancel] at htri
    linarith [lt_of_lt_of_le hφ (min_le_left _ _)]
  calc ‖nemytskiiLpGeneral hf hp hpq hf₀ φ - nemytskiiLpGeneral hf hp hpq hf₀ φ₀‖
      ≤ c * ‖φ - φ₀‖ * (‖φ‖ ^ (p - 1) + ‖φ₀‖ ^ (p - 1)) :=
        norm_nemytskiiLpGeneral_sub_le hf hp hpq hf₀ φ φ₀
    _ ≤ (c + 1) * ‖φ - φ₀‖ * (2 * (‖φ₀‖ + 1) ^ (p - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          (by linarith [Real.rpow_le_rpow (norm_nonneg φ) hnφ hp1,
            Real.rpow_le_rpow (norm_nonneg φ₀) (by linarith : ‖φ₀‖ ≤ ‖φ₀‖ + 1) hp1])
          (by positivity) (by positivity)
    _ = M * ‖φ - φ₀‖ := by dsimp [M]; ring
    _ < ε := (mul_lt_mul_of_pos_left (lt_of_lt_of_le hφ (min_le_right _ _)) hM).trans_eq
        (mul_div_cancel₀ ε hM.ne')

theorem norm_nemytskiiLp_le {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    ‖nemytskiiLp hp hpq φ‖ ≤ p * ‖φ‖ ^ p :=
  norm_nemytskiiLpGeneral_le (isPowerLipschitz_signedPower hp) hp hpq (signedPower_zero p) φ

theorem norm_nemytskiiLp_sub_le {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (φ₁ φ₂ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    ‖nemytskiiLp hp hpq φ₁ - nemytskiiLp hp hpq φ₂‖ ≤
      p * ‖φ₁ - φ₂‖ * (‖φ₁‖ ^ (p - 1) + ‖φ₂‖ ^ (p - 1)) :=
  norm_nemytskiiLpGeneral_sub_le (isPowerLipschitz_signedPower hp) hp hpq (signedPower_zero p) φ₁ φ₂

theorem continuous_nemytskiiLp {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (q / p))]
    (hp : 1 < p) (hpq : p ≤ q) :
    Continuous (nemytskiiLp (n := n) hp hpq) :=
  continuous_nemytskiiLpGeneral (isPowerLipschitz_signedPower hp) hp hpq (signedPower_zero p)

/-- Nonlocal time-memory source $s \mapsto \int_0^s (s - \tau)^{-\gamma} f(u(\tau))\,d\tau$ in
$L^{q/p_1}(\mathbf{H}_n)$ for `IsPowerLipschitz c₁ p₁ f`. -/
noncomputable def katoNonlocalSrcGeneral {c₁ q p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁q : p₁ ≤ q) (hf₀ : f 0 = 0)
    (γ : ℝ) (uQ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) (s : ℝ) :
    Lp ℝ (ENNReal.ofReal (q / p₁)) (volume : Measure (HeisenbergGroupN n)) :=
  have : Fact (1 ≤ ENNReal.ofReal (q / p₁)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal ((one_le_div (zero_lt_one.trans hp₁)).mpr hp₁q)⟩
  ∫ τ in Ioo 0 s, ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (uQ τ)

/-- Pure-power nonlocal time-memory source in $L^{q/p_1}(\mathbf{H}_n)$. -/
noncomputable abbrev katoNonlocalSrc {q p₁ : ℝ} (hp₁ : 1 < p₁) (hp₁q : p₁ ≤ q)
    (γ : ℝ) (uQ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) (s : ℝ) :
    Lp ℝ (ENNReal.ofReal (q / p₁)) (volume : Measure (HeisenbergGroupN n)) :=
  katoNonlocalSrcGeneral (isPowerLipschitz_signedPower hp₁) hp₁ hp₁q (signedPower_zero p₁) γ uQ s

theorem katoNonlocalSrcGeneral_eq {c₁ q p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁q : p₁ ≤ q) (hf₀ : f 0 = 0)
    [Fact (1 ≤ ENNReal.ofReal (q / p₁))] (γ : ℝ)
    (uQ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) (s : ℝ) :
    katoNonlocalSrcGeneral hf hp₁ hp₁q hf₀ γ uQ s =
      ∫ τ in Ioo 0 s, ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (uQ τ) := by
  rw [katoNonlocalSrcGeneral]

theorem weighted_rpow_le {q β δ r τ : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hτ : 0 < τ)
    {φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))}
    (hb : τ ^ β * ‖φ‖ ≤ δ) : ‖φ‖ ^ r ≤ δ ^ r * τ ^ (-(β * r)) := by
  have h1 := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hτ.le (-β))
  rw [← mul_assoc, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, one_mul, mul_comm] at h1
  have hφ_nonneg : 0 ≤ ‖φ‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  calc ‖φ‖ ^ r ≤ (δ * τ ^ (-β)) ^ r := Real.rpow_le_rpow hφ_nonneg h1 hr
    _ = δ ^ r * τ ^ (-(β * r)) := by
        rw [Real.mul_rpow hδ (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
          show -β * r = -(β * r) by ring]

theorem katoNonlocalSrcGeneral_integrable_of_bound {c₁ q p₁ γ M s : ℝ} {f : ℝ → ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (q / p₁))]
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁q : p₁ ≤ q) (hf₀ : f 0 = 0)
    (hγ : γ < 1) (_hM : 0 ≤ M) (hs : 0 ≤ s)
    {uQ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))}
    (hu_m : AEStronglyMeasurable uQ (volume.restrict (Ioo 0 s)))
    (hu_b : ∀ τ ∈ Ioo 0 s, ‖uQ τ‖ ≤ M) :
    IntegrableOn
      (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (uQ τ)) (Ioo 0 s) := by
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans hp₁
  have hdom : IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (-γ) * (c₁ * M ^ p₁)) (Ioo 0 s) := by
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp
    · exact IntegrableOn.congr_fun
        (g := fun τ : ℝ ↦ (s - τ) ^ (-γ) * (c₁ * M ^ p₁))
        ((integrableOn_Ioo_sub_rpow_mul_rpow hγ zero_lt_one hs_pos).const_mul (c₁ * M ^ p₁))
        (fun _ _ ↦ by simp [Real.rpow_zero]; ring) measurableSet_Ioo
  have hker_cont : ContinuousOn (fun τ : ℝ ↦ (s - τ) ^ (-γ)) (Ioo 0 s) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ hτ ↦
      Or.inl (sub_pos.mpr hτ.2).ne'
  refine hdom.mono' ((hker_cont.aestronglyMeasurable measurableSet_Ioo).smul
      ((continuous_nemytskiiLpGeneral hf hp₁ hp₁q hf₀).comp_aestronglyMeasurable hu_m))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
  refine mul_le_mul_of_nonneg_left ((norm_nemytskiiLpGeneral_le _ _ _ _ _).trans ?_)
    (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (hu_b τ hτ) hp₁₀.le) hf.1

theorem katoNonlocalSrcGeneral_integrable_and_diff_bounds {c₁ q β p₁ γ δ R s : ℝ} {f : ℝ → ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (q / p₁))]
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁q : p₁ ≤ q) (hf₀ : f 0 = 0)
    (hγ : γ < 1) (hp₁β : p₁ * β < 1)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hs : 0 < s)
    {uQ vQ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))}
    (hu_m : AEStronglyMeasurable uQ (volume.restrict (Ioo 0 s)))
    (hv_m : AEStronglyMeasurable vQ (volume.restrict (Ioo 0 s)))
    (hu_b : ∀ τ ∈ Ioo 0 s, τ ^ β * ‖uQ τ‖ ≤ δ) (hv_b : ∀ τ ∈ Ioo 0 s, τ ^ β * ‖vQ τ‖ ≤ δ)
    (huv_b : ∀ τ ∈ Ioo 0 s, τ ^ β * ‖uQ τ - vQ τ‖ ≤ R) :
    IntegrableOn
      (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (uQ τ)) (Ioo 0 s) ∧
    IntegrableOn
      (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (vQ τ)) (Ioo 0 s) ∧
    ‖katoNonlocalSrcGeneral hf hp₁ hp₁q hf₀ γ uQ s -
        katoNonlocalSrcGeneral hf hp₁ hp₁q hf₀ γ vQ s‖ ≤
      2 * c₁ * ProbabilityTheory.beta (1 - γ) (1 - β * p₁) * δ ^ (p₁ - 1) * R *
        s ^ (1 - γ - β * p₁) := by
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans hp₁; have hp₁_1 : 0 ≤ p₁ - 1 := sub_nonneg.mpr hp₁.le
  have hβp₁ : β * p₁ < 1 := by linarith
  have hint_dom : ∀ C : ℝ, IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (-γ) * (C * τ ^ (-(β * p₁))))
      (Ioo 0 s) := fun C ↦
    IntegrableOn.congr_fun ((integrableOn_Ioo_sub_rpow_mul_rpow hγ hβp₁ hs).const_mul C)
      (fun _ _ ↦ by ring) measurableSet_Ioo
  have hker_cont : ContinuousOn (fun τ : ℝ ↦ (s - τ) ^ (-γ)) (Ioo 0 s) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ hτ ↦
      Or.inl (sub_pos.mpr hτ.2).ne'
  have hint_w : ∀ w : ℝ → Lp ℝ (ENNReal.ofReal q) volume,
      AEStronglyMeasurable w (volume.restrict (Ioo 0 s)) →
      (∀ τ ∈ Ioo 0 s, τ ^ β * ‖w τ‖ ≤ δ) →
      IntegrableOn
        (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • nemytskiiLpGeneral (n := n) hf hp₁ hp₁q hf₀ (w τ))
        (Ioo 0 s) := by
    intro w hw hwb
    refine (hint_dom (c₁ * δ ^ p₁)).mono'
      ((hker_cont.aestronglyMeasurable measurableSet_Ioo).smul
        ((continuous_nemytskiiLpGeneral hf hp₁ hp₁q hf₀).comp_aestronglyMeasurable hw))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
    have hpow := weighted_rpow_le hδ hp₁₀.le hτ.1 (hwb τ hτ)
    calc (s - τ) ^ (-γ) * ‖nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (w τ)‖
        ≤ (s - τ) ^ (-γ) * (c₁ * ‖w τ‖ ^ p₁) :=
          mul_le_mul_of_nonneg_left (norm_nemytskiiLpGeneral_le hf hp₁ hp₁q hf₀ _)
            (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
      _ ≤ (s - τ) ^ (-γ) * (c₁ * δ ^ p₁ * τ ^ (-(β * p₁))) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hpow hf.1).trans_eq (by ring))
            (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
  have hiu := hint_w uQ hu_m hu_b; have hiv := hint_w vQ hv_m hv_b
  refine ⟨hiu, hiv, ?_⟩
  let C_d : ℝ := 2 * c₁ * δ ^ (p₁ - 1) * R
  rw [katoNonlocalSrcGeneral, katoNonlocalSrcGeneral, ← integral_sub hiu hiv]
  have hdom_d : ∀ τ ∈ Ioo 0 s,
      ‖((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (uQ τ) -
        ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (vQ τ)‖ ≤
        (s - τ) ^ (-γ) * (C_d * τ ^ (-(β * p₁))) := by
    intro τ hτ
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
    have h12 : ‖uQ τ - vQ τ‖ ≤ R * τ ^ (-β) := by
      simpa using weighted_rpow_le hR zero_le_one hτ.1 (huv_b τ hτ)
    have hpu := weighted_rpow_le hδ hp₁_1 hτ.1 (hu_b τ hτ)
    have hpv := weighted_rpow_le hδ hp₁_1 hτ.1 (hv_b τ hτ)
    calc ‖nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (uQ τ) -
            nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (vQ τ)‖
        ≤ c₁ * ‖uQ τ - vQ τ‖ * (‖uQ τ‖ ^ (p₁ - 1) + ‖vQ τ‖ ^ (p₁ - 1)) :=
          norm_nemytskiiLpGeneral_sub_le hf hp₁ hp₁q hf₀ _ _
      _ ≤ c₁ * (R * τ ^ (-β)) * (2 * (δ ^ (p₁ - 1) * τ ^ (-(β * (p₁ - 1))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h12 hf.1) (by linarith)
            (by positivity) (mul_nonneg hf.1 (mul_nonneg hR (Real.rpow_nonneg hτ.1.le _)))
      _ = C_d * τ ^ (-(β * p₁)) := by
          rw [show -(β * p₁) = -β + -(β * (p₁ - 1)) by ring, Real.rpow_add hτ.1]
          dsimp [C_d]; ring
  calc ‖∫ τ in Ioo 0 s, _‖
      ≤ ∫ τ in Ioo 0 s, (s - τ) ^ (-γ) * (C_d * τ ^ (-(β * p₁))) :=
        norm_integral_le_of_norm_le (hint_dom C_d)
          (ae_restrict_of_forall_mem measurableSet_Ioo hdom_d)
    _ = C_d * ∫ τ in Ioo 0 s, (s - τ) ^ (-γ) * τ ^ (-(β * p₁)) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    _ = 2 * c₁ * ProbabilityTheory.beta (1 - γ) (1 - β * p₁) * δ ^ (p₁ - 1) * R *
          s ^ (1 - γ - β * p₁) := by
        rw [integral_Ioo_sub_rpow_mul_rpow hγ hβp₁ hs]; dsimp [C_d]; ring

theorem aestronglyMeasurable_katoNonlocalSrcGeneral {c₁ q p₁ : ℝ} {f : ℝ → ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (q / p₁))]
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁q : p₁ ≤ q) (hf₀ : f 0 = 0)
    (γ : ℝ) {S : Set ℝ} (hS_sub : S ⊆ Ioi 0) (hS_ioo : ∀ s ∈ S, Ioo 0 s ⊆ S)
    (hS_meas : MeasurableSet S)
    {w : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))}
    (hw : AEStronglyMeasurable w (volume.restrict S)) :
    AEStronglyMeasurable (katoNonlocalSrcGeneral hf hp₁ hp₁q hf₀ γ w) (volume.restrict S) := by
  classical
  let w' := hw.mk w
  let G : ℝ × ℝ → Lp ℝ (ENNReal.ofReal (q / p₁)) volume := fun p ↦
    if p.2 ∈ S ∧ p.2 < p.1 then
      ((p.1 - p.2) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (w' p.2)
    else 0
  have hG_sm : StronglyMeasurable G :=
    StronglyMeasurable.ite
      ((hS_meas.preimage measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst))
      (((measurable_fst.sub measurable_snd).pow_const (-γ)).stronglyMeasurable.smul
        ((continuous_nemytskiiLpGeneral hf hp₁ hp₁q hf₀).comp_stronglyMeasurable
          (hw.stronglyMeasurable_mk.comp_measurable measurable_snd)))
      stronglyMeasurable_const
  refine (hG_sm.integral_prod_right' (ν := (volume : Measure ℝ))).aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem hS_meas fun s hs ↦ ?_)
  have hiff : ∀ τ : ℝ, (τ ∈ S ∧ τ < s) ↔ τ ∈ Ioo 0 s := fun τ ↦
    ⟨fun h ↦ ⟨hS_sub h.1, h.2⟩, fun h ↦ ⟨hS_ioo s hs h, h.2⟩⟩
  have heq_w' : ∫ τ in Ioo 0 s,
        ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (w τ) =
      ∫ τ in Ioo 0 s,
        ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁q hf₀ (w' τ) :=
    setIntegral_congr_ae measurableSet_Ioo
      (((ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset (hS_ioo s hs) hw.ae_eq_mk)).mono
        fun _ h hτ ↦ by rw [h hτ])
  rw [katoNonlocalSrcGeneral, heq_w', ← integral_indicator measurableSet_Ioo]
  dsimp only [G]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Ioo 0 s
  · have hτ' : τ ∈ S ∧ τ < s := (hiff τ).mpr hτ
    simp [hτ, hτ']
  · have hτ' : ¬(τ ∈ S ∧ τ < s) := fun h ↦ hτ ((hiff τ).mp h)
    simp [hτ, hτ']

@[simp] theorem nemytskiiLpGeneral_zero {c p q : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hpq : p ≤ q) (hf₀ : f 0 = 0) :
    nemytskiiLpGeneral (n := n) hf hp hpq hf₀ 0 = 0 := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have : Fact (1 ≤ ENNReal.ofReal (q / p)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_le_ofReal
      ((one_le_div (zero_lt_one.trans hp)).mpr hpq))⟩
  have h0 : ‖nemytskiiLpGeneral (n := n) hf hp hpq hf₀ 0‖ ≤ 0 := by
    calc ‖nemytskiiLpGeneral (n := n) hf hp hpq hf₀ 0‖
        ≤ c * ‖(0 : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)))‖ ^ p :=
          norm_nemytskiiLpGeneral_le hf hp hpq hf₀ 0
      _ = 0 := by simp [Real.zero_rpow hp₀.ne']
  exact norm_le_zero_iff.mp h0

@[simp] theorem katoNonlocalSrcGeneral_zero {c₁ q p₁ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁q : p₁ ≤ q) (hf₀ : f 0 = 0)
    (γ s : ℝ) :
    katoNonlocalSrcGeneral (n := n) hf hp₁ hp₁q hf₀ γ 0 s = 0 := by
  have : Fact (1 ≤ ENNReal.ofReal (q / p₁)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_le_ofReal
      ((one_le_div (zero_lt_one.trans hp₁)).mpr hp₁q))⟩
  rw [katoNonlocalSrcGeneral]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ _ ↦ ?_
  simp

/-- Free heat semigroup curve $t \mapsto S_{\mathbf{H}}(t) u_0$ valued in `KatoFiber n q qsc`. -/
@[expose] noncomputable def freeHeatKatoFiber (hn : 1 ≤ n) {q qsc : ℝ}
    (hqsc : 1 ≤ qsc) (hq : qsc ≤ q)
    (u₀ : Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)))
    (t : ℝ) : KatoFiber n q qsc :=
  KatoFiber.mk (heisenbergHeatSemigroupToLp hn hqsc hq t u₀)
    (heisenbergHeatSemigroupToLp hn hqsc le_rfl t u₀) <| by
    by_cases ht : 0 < t
    · exact (coeFn_heisenbergHeatSemigroupToLp_of_pos hn hqsc hq ht u₀).trans
        (coeFn_heisenbergHeatSemigroupToLp_of_pos hn hqsc le_rfl ht u₀).symm
    · rw [heisenbergHeatSemigroupToLp_of_nonpos hn hqsc hq (not_lt.mp ht),
        heisenbergHeatSemigroupToLp_of_nonpos hn hqsc le_rfl (not_lt.mp ht)]
      exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm

@[simp, grind =] theorem freeHeatKatoFiber_toLpQ (hn : 1 ≤ n) {q qsc : ℝ}
    (hqsc : 1 ≤ qsc) (hq : qsc ≤ q)
    (u₀ : Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n))) (t : ℝ) :
    (freeHeatKatoFiber hn hqsc hq u₀ t).toLpQ = heisenbergHeatSemigroupToLp hn hqsc hq t u₀ := by
  rw [freeHeatKatoFiber, KatoFiber.toLpQ_mk]

@[simp, grind =] theorem freeHeatKatoFiber_toLpQsc (hn : 1 ≤ n) {q qsc : ℝ}
    (hqsc : 1 ≤ qsc) (hq : qsc ≤ q)
    (u₀ : Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n))) (t : ℝ) :
    (freeHeatKatoFiber hn hqsc hq u₀ t).toLpQsc =
      heisenbergHeatSemigroupToLp hn hqsc le_rfl t u₀ := by
  rw [freeHeatKatoFiber, KatoFiber.toLpQsc_mk]

/-- Admissible Kato scaling parameters $(q, \beta, a_1, a_2)$ on the balanced line
$p_2 = \tilde{p}_2(\gamma, p_1)$ for $p_1 > p_1^*(\gamma)$ (`FK22072025.tex`, Section 3). -/
structure KatoParams (n : ℕ) (γ p₁ : ℝ) where
  /-- Spatial Lebesgue exponent $q$. -/
  q : ℝ
  /-- Algebraic time-weight exponent $\beta$. -/
  β : ℝ
  /-- First $L^{q/p_1} \to L^{q_{\mathrm{sc}}}$ dispersion exponent $a_1$ (Section 3). -/
  a₁ : ℝ
  /-- Second $L^{q/\tilde{p}_2} \to L^{q_{\mathrm{sc}}}$ dispersion exponent $a_2$ (Section 3). -/
  a₂ : ℝ
  hp₁_one : 1 < p₁
  hp₂_one : 1 < p2Tilde γ p₁
  hqsc_one : 1 < qScaled n γ p₁ (p2Tilde γ p₁)
  hp₁_le_q : p₁ ≤ q
  hp₂_lt_q : p2Tilde γ p₁ < q
  hqsc_lt_q : qScaled n γ p₁ (p2Tilde γ p₁) < q
  hQp₁_lt_q : (homDimNat n : ℝ) * (p₁ - 1) / 2 < q
  hq_lt_p₂qsc : q < p2Tilde γ p₁ * qScaled n γ p₁ (p2Tilde γ p₁)
  hq_lt_p₁qsc : q < p₁ * qScaled n γ p₁ (p2Tilde γ p₁)
  hq₁_div : 1 ≤ q / p₁
  hq₂_div : 1 ≤ q / p2Tilde γ p₁
  hq₁ : q / p₁ ≤ q
  hq₂ : q / p2Tilde γ p₁ ≤ q
  hqsc₁ : q / p₁ ≤ qScaled n γ p₁ (p2Tilde γ p₁)
  hqsc₂ : q / p2Tilde γ p₁ ≤ qScaled n γ p₁ (p2Tilde γ p₁)
  hbq₁_lt : ((homDimNat n : ℝ) / 2) * (1 / (q / p₁) - 1 / q) < 1
  hbq₂_lt : ((homDimNat n : ℝ) / 2) * (1 / (q / p2Tilde γ p₁) - 1 / q) < 1
  hβ_pos : 0 < β
  hp₁β : p₁ * β < 1
  hp₂β : p2Tilde γ p₁ * β < 1
  hbal₁ : (homDimNat n : ℝ) * (p₁ - 1) / (2 * q) + (p₁ - 1) * β + γ = 2
  hbal₂ : (homDimNat n : ℝ) * (p2Tilde γ p₁ - 1) / (2 * q) + (p2Tilde γ p₁ - 1) * β = 1
  ha₁_pos : 0 < a₁
  ha₁_lt : a₁ < 1
  ha₂_pos : 0 < a₂
  ha₂_lt : a₂ < 1
  hbal_a₁ : 2 - a₁ - γ - β * p₁ = 0
  hbal_a₂ : 1 - a₂ - β * p2Tilde γ p₁ = 0
  ha₁_eq : a₁ = ((homDimNat n : ℝ) / 2) * (p₁ / q - 1 / qScaled n γ p₁ (p2Tilde γ p₁))
  ha₂_eq : a₂ = ((homDimNat n : ℝ) / 2) * (p2Tilde γ p₁ / q - 1 / qScaled n γ p₁ (p2Tilde γ p₁))
  hinv_lt_γβp₁ : 1 / p₁ < γ + β * p₁ - 1

/-- Existence of admissible Kato scaling parameters $(q, \beta, a_1, a_2)$ for $0 < \gamma < 1$,
$p_1 > p_1^*(\gamma)$, and $p_2 = \tilde{p}_2(\gamma, p_1)$ (`FK22072025.tex`, Section 3). -/
theorem exists_katoParams {n : ℕ} (hn : 1 ≤ n) {γ p₁ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : p1Star n γ < p₁) : Nonempty (KatoParams n γ p₁) := by
  let Q : ℝ := homDimNat n
  let p₂ := p2Tilde γ p₁
  let qsc := qScaled n γ p₁ p₂
  have hQ : 0 < Q := by
    dsimp [Q]; change 0 < ((2 * n + 2 : ℕ) : ℝ); positivity
  have hγ₂ : γ < 2 := by linarith only [hγ₁]
  have h2γ : 0 < 2 - γ := by linarith only [hγ₁]
  have hp₁_one : 1 < p₁ := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁_one
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁_one
  have hp₂_one : 1 < p₂ := one_lt_p2Tilde hγ₂ hp₁_one
  have hp₂_pos : 0 < p₂ := zero_lt_one.trans hp₂_one
  have hp₂_sub : 0 < p₂ - 1 := sub_pos.mpr hp₂_one
  have hp₂_lt_p₁ : p₂ < p₁ := p2Tilde_lt_self hγ₁ hp₁_one
  have hqsc_one : 1 < qsc :=
    one_lt_qScaled hn hγ₀ hγ₁ hp₁ ((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁)
  let lo : ℝ := max 0 ((2 - γ) / (p₁ - 1) - 1 / p₁)
  let hi : ℝ := min (1 / (p₁ - 1)) (Q / (2 * p₁))
  have hγp₁ : 1 < γ * p₁ := by
    have h1 : 1 / γ < p₁ := (le_max_left _ _).trans_lt hp₁
    rw [div_lt_iff₀' hγ₀] at h1
    linarith only [h1]
  have hlo_lt_u1 : (2 - γ) / (p₁ - 1) - 1 / p₁ < 1 / (p₁ - 1) := by
    have h1 : (1 - γ) / (p₁ - 1) < 1 / p₁ := by
      rw [div_lt_div_iff₀ hp₁_sub hp₁_pos]; nlinarith only [hγp₁, hγ₁]
    have h2 : (2 - γ) / (p₁ - 1) - 1 / (p₁ - 1) = (1 - γ) / (p₁ - 1) := by
      rw [← sub_div]; ring
    linarith only [h1, h2]
  have hlo_lt_u2 : (2 - γ) / (p₁ - 1) - 1 / p₁ < Q / (2 * p₁) := by
    have hden : 0 < Q - 2 + 2 * γ := by
      dsimp [Q]; change 0 < ((2 * n + 2 : ℕ) : ℝ) - 2 + 2 * γ; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) n, hγ₀]
    have h_pG : pGamma n γ < p₁ := (le_max_right _ _).trans_lt hp₁
    rw [pGamma_def] at h_pG
    have hmul := (div_lt_iff₀ hden).mp
      (by linarith only [h_pG] : 2 * (2 - γ) / (Q - 2 + 2 * γ) < p₁ - 1)
    have hrhs : Q / (2 * p₁) + 1 / p₁ = (Q + 2) / (2 * p₁) := by field_simp [hp₁_pos.ne']
    rw [sub_lt_iff_lt_add, hrhs, div_lt_div_iff₀ hp₁_sub (by positivity : 0 < 2 * p₁)]
    nlinarith only [hmul, hγ₀]
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by positivity, by positivity⟩, ⟨hlo_lt_u1, hlo_lt_u2⟩⟩
  let U₃ : ℝ := (2 - γ) / (p₁ - 1) - (1 - γ + 1 / p₁) / p₁
  have hlo_lt_U₃ : lo < U₃ := by
    dsimp [lo, U₃]; rw [max_lt_iff]; refine ⟨?_, ?_⟩
    · have h1 : 0 < 1 / p₁ := by positivity
      have h2 : (1 / p₁) * p₁ = 1 := one_div_mul_cancel hp₁_pos.ne'
      have hnum : 0 < (2 - γ) * p₁ - (1 - γ + 1 / p₁) * (p₁ - 1) := by
        nlinarith only [hγ₁, hp₁_sub, h1, h2]
      rw [sub_pos, div_lt_div_iff₀ hp₁_pos hp₁_sub]; linarith only [hnum]
    · have h1 : (1 / p₁) * p₁ = 1 := one_div_mul_cancel hp₁_pos.ne'
      rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hp₁_pos hp₁_pos]
      nlinarith only [hγp₁, hp₁_pos, h1]
  let hi' : ℝ := min hi U₃
  have hlo_lt_hi' : lo < hi' := lt_min hlo_lt_hi hlo_lt_U₃
  let x : ℝ := (lo + hi') / 2
  have hx_gt_lo : lo < x := by dsimp [x]; linarith only [hlo_lt_hi']
  have hx_lt_hi' : x < hi' := by dsimp [x]; linarith only [hlo_lt_hi']
  have hx_lt_hi : x < hi := hx_lt_hi'.trans_le (min_le_left _ _)
  have hx_lt_U₃ : x < U₃ := hx_lt_hi'.trans_le (min_le_right _ _)
  have hx_pos : 0 < x := (le_max_left _ _).trans_lt hx_gt_lo
  have hx_gt_L1 : (2 - γ) / (p₁ - 1) - 1 / p₁ < x := (le_max_right _ _).trans_lt hx_gt_lo
  have hx_lt_U1 : x < 1 / (p₁ - 1) := hx_lt_hi.trans_le (min_le_left _ _)
  have hx_lt_U2 : x < Q / (2 * p₁) := hx_lt_hi.trans_le (min_le_right _ _)
  let q : ℝ := Q / (2 * x)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hQ_div_2q : Q / (2 * q) = x := by dsimp [q]; field_simp [hQ.ne', hx_pos.ne']
  have hqsc_eq : qsc = Q * (p₁ - 1) / (2 * (2 - γ)) := qScaled_of_ge le_rfl
  have hqsc_pos : 0 < qsc := by rw [hqsc_eq]; positivity
  have hQ_div_2qsc : Q / (2 * qsc) = (2 - γ) / (p₁ - 1) := by
    rw [hqsc_eq]; field_simp [hQ.ne', hp₁_sub.ne', h2γ.ne']
  have hp₂_inv : 1 / (p₂ - 1) = (2 - γ) / (p₁ - 1) := by
    dsimp [p₂]; rw [p2Tilde_sub_one hγ₂]; field_simp [hp₁_sub.ne', h2γ.ne']
  let β : ℝ := Q / (2 * qsc) - Q / (2 * q)
  let a₁ : ℝ := (Q / 2) * (p₁ / q - 1 / qsc)
  let a₂ : ℝ := (Q / 2) * (p₂ / q - 1 / qsc)
  have h_p₁_lt_q : p₁ < q := by
    have h1 := (lt_div_iff₀' (by positivity : 0 < 2 * p₁)).mp hx_lt_U2
    dsimp [q]; rw [lt_div_iff₀ (by positivity : 0 < 2 * x)]; linarith only [h1]
  have h_Qp₁_lt_q : Q * (p₁ - 1) / 2 < q := by
    have h1 := (lt_div_iff₀' hp₁_sub).mp hx_lt_U1
    dsimp [q]; rw [div_lt_div_iff₀ zero_lt_two (by positivity : 0 < 2 * x)]; nlinarith only [h1, hQ]
  have h_qsc_lt_q : qsc < q := by
    have hlt : qsc < Q * (p₁ - 1) / 2 := by
      rw [hqsc_eq]
      exact div_lt_div_of_pos_left (by positivity) zero_lt_two
        (by linarith only [hγ₁] : (2 : ℝ) < 2 * (2 - γ))
    exact hlt.trans h_Qp₁_lt_q
  have hβ1 : β = (2 - γ) / (p₁ - 1) - Q / (2 * q) := by dsimp [β]; rw [hQ_div_2qsc]
  have hβ2 : β = 1 / (p₂ - 1) - Q / (2 * q) := by rw [hβ1, hp₂_inv]
  have hβ_gt : (1 - γ) / (p₁ - 1) < β := by
    rw [hβ1, hQ_div_2q]
    linarith only [hx_lt_U1, show (2 - γ) / (p₁ - 1) - 1 / (p₁ - 1) = (1 - γ) / (p₁ - 1) by ring]
  have hβ_pos : 0 < β := (div_pos (by linarith only [hγ₁]) hp₁_sub).trans hβ_gt
  have hp₁β : p₁ * β < 1 :=
    (lt_div_iff₀' hp₁_pos).mp (by rw [hβ1, hQ_div_2q]; linarith only [hx_gt_L1])
  have hp₂β : p₂ * β < 1 := (mul_lt_mul_of_pos_right hp₂_lt_p₁ hβ_pos).trans hp₁β
  have hbal1 : Q * (p₁ - 1) / (2 * q) + (p₁ - 1) * β + γ = 2 := by
    rw [hβ1]; field_simp [hq_pos.ne', hp₁_sub.ne']; ring
  have hbal2 : Q * (p₂ - 1) / (2 * q) + (p₂ - 1) * β = 1 := by
    rw [hβ2]; field_simp [hq_pos.ne', hp₂_sub.ne']; ring
  have hbal_a1 : 2 - a₁ - γ - β * p₁ = 0 := by
    dsimp [a₁, β]
    have h1 : (Q / 2) * (p₁ / q - 1 / qsc) + (Q / (2 * qsc) - Q / (2 * q)) * p₁ =
        (p₁ - 1) * (Q / (2 * qsc)) := by field_simp [hq_pos.ne', hqsc_pos.ne']; ring
    linarith only [h1, show (p₁ - 1) * (Q / (2 * qsc)) = 2 - γ by
      rw [hQ_div_2qsc, mul_div_cancel₀ _ hp₁_sub.ne']]
  have hbal_a2 : 1 - a₂ - β * p₂ = 0 := by
    dsimp [a₂, β]
    have h1 : (Q / 2) * (p₂ / q - 1 / qsc) + (Q / (2 * qsc) - Q / (2 * q)) * p₂ =
        (p₂ - 1) * (Q / (2 * qsc)) := by field_simp [hq_pos.ne', hqsc_pos.ne']; ring
    linarith only [h1, show (p₂ - 1) * (Q / (2 * qsc)) = 1 by
      rw [hQ_div_2qsc, ← hp₂_inv, mul_div_cancel₀ _ hp₂_sub.ne']]
  have ha2_bounds : 0 < a₂ ∧ a₂ < 1 :=
    ⟨by linarith only [hbal_a2, hp₂β, show β * p₂ = p₂ * β by ring],
     by linarith only [hbal_a2, mul_pos hβ_pos hp₂_pos]⟩
  have h_q_lt_p₂qsc : q < p₂ * qsc := by
    have hdiv := sub_pos.mp ((mul_pos_iff_of_pos_left (half_pos hQ)).mp
      (ha2_bounds.1 : 0 < (Q / 2) * (p₂ / q - 1 / qsc)))
    rw [div_lt_div_iff₀ hqsc_pos hq_pos, one_mul] at hdiv; linarith only [hdiv]
  have h_q_lt_p₁qsc : q < p₁ * qsc :=
    h_q_lt_p₂qsc.trans (mul_lt_mul_of_pos_right hp₂_lt_p₁ hqsc_pos)
  have ha1_pos : 0 < a₁ :=
    mul_pos (half_pos hQ)
      (sub_pos.mpr (by rw [div_lt_div_iff₀ hqsc_pos hq_pos, one_mul]; linarith only [h_q_lt_p₁qsc]))
  have ha1_lt : a₁ < 1 := by
    have h1 := (div_lt_iff₀ hp₁_sub).mp hβ_gt
    nlinarith only [h1, hbal_a1, hβ_pos]
  have hb1 : Q * (p₁ - 1) / (2 * q) < 1 := by
    rw [div_lt_one (by positivity)]; linarith only [(div_lt_iff₀ zero_lt_two).mp h_Qp₁_lt_q]
  have hinv_lt_γβp₁ : 1 / p₁ < γ + β * p₁ - 1 := by
    have hβ_low : (1 - γ + 1 / p₁) / p₁ < β := by
      rw [hβ1, hQ_div_2q]; dsimp [U₃] at hx_lt_U₃; linarith only [hx_lt_U₃]
    have hmul := (div_lt_iff₀ hp₁_pos).mp hβ_low
    linarith only [hmul]
  exact ⟨⟨q, β, a₁, a₂, hp₁_one, hp₂_one, hqsc_one, h_p₁_lt_q.le, hp₂_lt_p₁.trans h_p₁_lt_q,
    h_qsc_lt_q, h_Qp₁_lt_q, h_q_lt_p₂qsc, h_q_lt_p₁qsc,
    (one_le_div hp₁_pos).mpr h_p₁_lt_q.le,
    (one_le_div hp₂_pos).mpr (hp₂_lt_p₁.trans h_p₁_lt_q).le,
    div_le_self (by positivity) hp₁_one.le, div_le_self (by positivity) hp₂_one.le,
    (div_le_iff₀ hp₁_pos).mpr (by linarith only [h_q_lt_p₁qsc]),
    (div_le_iff₀ hp₂_pos).mpr (by linarith only [h_q_lt_p₂qsc]),
    by convert hb1 using 1; dsimp [Q]; field_simp [hq_pos.ne', hp₁_pos.ne'],
    by
      have heq : (Q / 2) * (1 / (q / p₂) - 1 / q) = Q * (p₂ - 1) / (2 * q) := by
        field_simp [hq_pos.ne', hp₂_pos.ne']
      rw [heq]
      exact (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (by linarith only [hp₂_lt_p₁]) hQ) (by positivity)).trans hb1,
    hβ_pos, hp₁β, hp₂β, hbal1, hbal2, ha1_pos, ha1_lt, ha2_bounds.1, ha2_bounds.2,
    hbal_a1, hbal_a2, rfl, rfl, hinv_lt_γβp₁⟩⟩

end KatoParameters

end Papers.arxiv_2507_16411
