module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Bühler, Daniel Hug, Christoph
   Thäle, "High-dimensional limits arising from hyperbolic Poisson k-plane processes",
   arXiv:2511.20519, https://arxiv.org/abs/2511.20519, DOI: https://doi.org/10.1214/26-ecp794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20519.Defs
public import Papers.arxiv_2511_20519.InfinitelyDivisibleCLT
public import Papers.arxiv_2511_20519.BetaGammaBounds
public import Papers.arxiv_2511_20519.VarianceAndRatioCLT
public import Papers.arxiv_2511_20519.CriticalScaleAsymptotics

/-!
# High-Dimensional Central Limit Theorem for Hyperbolic Poisson $k$-Plane Processes

Formalizes Proposition `prop:k/d_to_1/2` (Gaussian and degenerate regimes for `k_n / d_n → 1/2`)
and Main Theorem `thm:CLT` (both law-level convergence and `TendstoInDistribution` for random
variables) from `arXiv:2511.20519`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20519.tendsto_tailSecondMoment_zero_of_limsup_lt`,
  `Papers.arxiv_2511_20519.tendsto_tailSecondMoment_one_of_lt_liminf`:
  Proposition `prop:k/d_to_1/2`.
* `Papers.arxiv_2511_20519.thm_CLT_gaussian`,
  `Papers.arxiv_2511_20519.thm_CLT_gaussian_tendstoInDistribution`,
  `Papers.arxiv_2511_20519.thm_CLT_zero`,
  `Papers.arxiv_2511_20519.thm_CLT_zero_tendstoInDistribution`: Theorem `thm:CLT`.

## Source correspondence

* `main.tex`: Section 1 (`thm:CLT`, L176–183) and Section 4.1
  (`prop:k/d_to_1/2`, L557–611).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Private `EReal`, subsequence, and Beta-ratio helpers -/

private lemma eventually_lt_of_coe_lt_liminf'' {u : ℕ → ℝ} {a : ℝ}
    (h : (a : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop) :
    ∃ b : ℝ, a < b ∧ ∀ᶠ n in Filter.atTop, b < u n := by
  have hb : ∀ L : EReal, (a : EReal) < L → ∃ b : ℝ, a < b ∧ (b : EReal) < L := by
    intro L hL
    induction L using EReal.rec with
    | bot => exact False.elim (not_lt_bot hL)
    | top => exact ⟨a + 1, lt_add_one a, EReal.coe_lt_top (a + 1)⟩
    | coe r =>
      have har : a < r := EReal.coe_lt_coe_iff.mp hL
      exact ⟨(a + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨b, hab, hbL⟩ := hb _ h
  exact ⟨b, hab, (Filter.eventually_lt_of_lt_liminf hbL).mono fun _ hn ↦
    EReal.coe_lt_coe_iff.mp hn⟩

private lemma eventually_lt_of_limsup_lt_coe'' {u : ℕ → ℝ} {a : ℝ}
    (h : Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop < (a : EReal)) :
    ∃ b : ℝ, b < a ∧ ∀ᶠ n in Filter.atTop, u n < b := by
  have hb : ∀ L : EReal, L < (a : EReal) → ∃ b : ℝ, b < a ∧ L < (b : EReal) := by
    intro L hL
    induction L using EReal.rec with
    | top => exact False.elim (not_top_lt hL)
    | bot => exact ⟨a - 1, sub_one_lt a, EReal.bot_lt_coe (a - 1)⟩
    | coe r =>
      have hra : r < a := EReal.coe_lt_coe_iff.mp hL
      exact ⟨(r + a) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨b, hba, hLb⟩ := hb _ h
  exact ⟨b, hba, (Filter.eventually_lt_of_limsup_lt hLb).mono fun _ hn ↦
    EReal.coe_lt_coe_iff.mp hn⟩

private lemma coe_lt_liminf_of_eventually_lt' {u : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ᶠ n in Filter.atTop, b < u n) :
    (a : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop := by
  have hle : (b : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (f := Filter.atTop) (by isBoundedDefault)
      (hu.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hab) hle

private lemma limsup_lt_coe_of_eventually_lt' {u : ℕ → ℝ} {a b : ℝ} (hba : b < a)
    (hu : ∀ᶠ n in Filter.atTop, u n < b) :
    Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop < (a : EReal) := by
  have hle : Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop ≤ (b : EReal) :=
    Filter.limsup_le_of_le (f := Filter.atTop) (by isBoundedDefault)
      (hu.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hba)

private lemma tendsto_sqrt_atTop_real' : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (fun x ↦ (Real.sqrt_eq_rpow x).symm)

private lemma exists_strictMono_tendsto_atTop_of_unbounded {u : ℕ → ℕ}
    (hu : ¬ ∃ M : ℕ, ∀ m, u m ≤ M) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ Filter.Tendsto (u ∘ ms) Filter.atTop Filter.atTop := by
  have hstep : ∀ N M : ℕ, ∃ m, N ≤ m ∧ M < u m := by
    intro N M
    set B : ℕ := (Finset.range N).sup u
    have hnot : ∃ m, max B M < u m := by
      by_contra hcon; push Not at hcon; exact hu ⟨max B M, hcon⟩
    obtain ⟨m, hm⟩ := hnot
    refine ⟨m, ?_, (le_max_right B M).trans_lt hm⟩
    by_contra hm_lt
    exact absurd hm (not_lt.mpr
      ((Finset.le_sup (Finset.mem_range.mpr (not_le.mp hm_lt))).trans (le_max_left B M)))
  let ms : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    fun j prev ↦ Classical.choose (hstep (prev + 1) (j + 1))
  refine ⟨ms, strictMono_nat_of_lt_succ fun j ↦
    (Classical.choose_spec (hstep (ms j + 1) (j + 1))).1, tendsto_atTop_mono (fun j ↦ ?_)
    tendsto_id⟩
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact (Classical.choose_spec (hstep (ms j + 1) (j + 1))).2.le

private lemma tailSecondMoment_eq_one_sub_beta_r {d k : ℕ} (h : IsAdmissible d k)
    {ε : ℝ} (hε : 0 < ε) :
    tailSecondMoment d k ε =
      1 - TauCeti.regularizedIncompleteBeta (((2 * k - d - 1 : ℕ) : ℝ) / 2)
        (((d : ℝ) - (k : ℝ)) / 2) ((sigma d k * ε) ^ ((2 : ℝ) / ((k : ℝ) - 1))) := by
  rw [h.r_cast_eq]; exact tailSecondMoment_eq_one_sub_incompleteBeta h hε

private lemma incompleteBeta_ratio_eq_x_mul_ratio {d k : ℕ} (h : IsAdmissible d k) (ε : ℝ) :
    let p : ℝ := ((2 * k - d - 1 : ℕ) : ℝ) / 2
    let q : ℝ := ((d : ℝ) - (k : ℝ)) / 2
    let x : ℝ := (sigma d k * ε) ^ ((2 : ℝ) / ((k : ℝ) - 1))
    x / (p / (p + q)) = x * ((k : ℝ) - 1) / ((2 * k - d - 1 : ℕ) : ℝ) := by
  intro p q x
  have hpq : p + q = ((k : ℝ) - 1) / 2 := by dsimp [p, q]; rw [h.r_cast_eq]; ring
  rw [div_div_eq_mul_div, hpq]; dsimp [p]; field_simp [h.r_pos_real.ne', h.sub_one_pos_real.ne']

/-! ### Proposition `prop:k/d_to_1/2` -/

/-- Proposition `prop:k/d_to_1/2`(a): if `(d_n, k_n)` is admissible with `d_n → ∞`,
`k_n / d_n → 1 / 2`, and `limsup (d_n^{-1} r_n^{d_n/k_n}) < e π`, then
`J(d_n, k_n, ε) → 0` for every `ε > 0`. -/
theorem tendsto_tailSecondMoment_zero_of_limsup_lt {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)))
    (hr : Filter.limsup (fun n ↦
      (((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) : ℝ) : EReal))
      Filter.atTop < ((Real.exp 1 * Real.pi : ℝ) : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) Filter.atTop (𝓝 0) := by
  rw [show (fun n ↦ tailSecondMoment (d n) (k n) ε) = fun n ↦
      1 - TauCeti.regularizedIncompleteBeta (((2 * k n - d n - 1 : ℕ) : ℝ) / 2)
        (((d n : ℝ) - (k n : ℝ)) / 2) ((sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1)))
    from funext fun n ↦ tailSecondMoment_eq_one_sub_beta_r (hadm n) hε]
  suffices hbeta : Filter.Tendsto (fun n ↦
      TauCeti.regularizedIncompleteBeta (((2 * k n - d n - 1 : ℕ) : ℝ) / 2)
        (((d n : ℝ) - (k n : ℝ)) / 2) ((sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1))))
      Filter.atTop (𝓝 1) by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbeta
  obtain ⟨b, hb_lt, hb_ev⟩ := eventually_lt_of_limsup_lt_coe'' hr
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  set d' : ℕ → ℕ := d ∘ ns; set k' : ℕ → ℕ := k ∘ ns
  set r' : ℕ → ℕ := fun m ↦ 2 * k' m - d' m - 1
  have hadm' : ∀ m, IsAdmissible (d' m) (k' m) := fun m ↦ hadm (ns m)
  have hd' := hd.comp hns; have hk' := hk.comp hns
  by_cases hbdd : ∃ M : ℕ, ∀ m, r' m ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    refine ⟨id, ?_⟩
    set p : ℕ → ℝ := fun m ↦ ((r' m : ℕ) : ℝ) / 2
    set q : ℕ → ℝ := fun m ↦ ((d' m : ℝ) - (k' m : ℝ)) / 2
    set x : ℕ → ℝ := fun m ↦ (sigma (d' m) (k' m) * ε) ^ ((2 : ℝ) / ((k' m : ℝ) - 1))
    have hp_pos : ∀ m, 0 < p m := fun m ↦ div_pos (hadm' m).r_pos_real two_pos
    have hq_pos : ∀ m, 0 < q m := fun m ↦ div_pos (hadm' m).sub_pos_real two_pos
    have hp_liminf : (0 : EReal) < Filter.liminf (fun m ↦ (p m : EReal)) Filter.atTop :=
      coe_lt_liminf_of_eventually_lt' (by norm_num : (0 : ℝ) < 1 / 4)
        (Eventually.of_forall fun m ↦ by
          have : (1 : ℝ) ≤ (r' m : ℝ) := by exact_mod_cast (hadm' m).one_le_two_mul_sub
          dsimp [p]; linarith)
    have hlat_top : Filter.Tendsto (fun m ↦
        Real.exp 1 * Real.pi * (d' m : ℝ) / (r' m : ℝ) ^ ((d' m : ℝ) / (k' m : ℝ)))
        Filter.atTop Filter.atTop := by
      refine tendsto_atTop_mono (fun m ↦ ?_) ((tendsto_natCast_atTop_atTop.comp hd').const_mul_atTop
        (by positivity : 0 < Real.exp 1 * Real.pi / (max (M : ℝ) 1) ^ 2))
      have hr1 : (1 : ℝ) ≤ (r' m : ℝ) := by exact_mod_cast (hadm' m).one_le_two_mul_sub
      have hdk_le : (d' m : ℝ) / (k' m : ℝ) ≤ 2 := (div_le_iff₀ (hadm' m).k_pos_real).mpr
        (by exact_mod_cast (by have := (hadm' m).two_mul_gt; omega : d' m ≤ 2 * k' m))
      have hrpow_le : (r' m : ℝ) ^ ((d' m : ℝ) / (k' m : ℝ)) ≤ (max (M : ℝ) 1) ^ 2 := by
        calc (r' m : ℝ) ^ ((d' m : ℝ) / (k' m : ℝ)) ≤ (r' m : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hr1 hdk_le
          _ = (r' m : ℝ) ^ (2 : ℕ) := by norm_cast
          _ ≤ (max (M : ℝ) 1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr (hM m)).trans (le_max_left _ _)) 2
      dsimp only [Function.comp_def]
      change Real.exp 1 * Real.pi / (max (M : ℝ) 1) ^ 2 * (d' m : ℝ) ≤ _
      rw [show (Real.exp 1 * Real.pi / (max (M : ℝ) 1) ^ 2) * (d' m : ℝ) =
        Real.exp 1 * Real.pi * (d' m : ℝ) / (max (M : ℝ) 1) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
        hrpow_le
    have hsq_top : Filter.Tendsto (fun m ↦ (x m / (p m / (p m + q m))) ^ 2)
        Filter.atTop Filter.atTop := by
      refine ((tendsto_x_mul_ratio_sq_div_later hadm' hd' hk' hε).pos_mul_atTop zero_lt_one
        hlat_top).congr (fun m ↦ ?_)
      have hd_ne := (hadm' m).d_pos_real.ne'
      have hr_ne := (hadm' m).r_pos_real.ne'
      have hrpow_ne : ((2 * k' m - d' m - 1 : ℕ) : ℝ) ^ ((d' m : ℝ) / (k' m : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos (hadm' m).r_pos_real _).ne'
      rw [incompleteBeta_ratio_eq_x_mul_ratio (hadm' m) ε]
      dsimp only [p, q, x, r']
      field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hd_ne, hr_ne, hrpow_ne]
    have hdiv_top : Filter.Tendsto (fun m ↦ x m / (p m / (p m + q m)))
        Filter.atTop Filter.atTop :=
      (tendsto_sqrt_atTop_real'.comp hsq_top).congr (fun m ↦ Real.sqrt_sq
        (div_nonneg (Real.rpow_pos_of_pos (mul_pos (sigma_pos (hadm' m)) hε) _).le
          (div_nonneg (hp_pos m).le (add_pos (hp_pos m) (hq_pos m)).le)))
    exact tendsto_regularizedIncompleteBeta_one_of_tendsto_div_atTop
      hp_pos hq_pos hdiv_top hp_liminf
  · obtain ⟨ms, hms_mono, hms_top⟩ := exists_strictMono_tendsto_atTop_of_unbounded hbdd
    refine ⟨ms, ?_⟩
    set d'' : ℕ → ℕ := fun j ↦ d' (ms j); set k'' : ℕ → ℕ := fun j ↦ k' (ms j)
    set r'' : ℕ → ℕ := fun j ↦ 2 * k'' j - d'' j - 1
    have hadm'' : ∀ j, IsAdmissible (d'' j) (k'' j) := fun j ↦ hadm' (ms j)
    have hsub_top := hns.comp hms_mono.tendsto_atTop
    set p : ℕ → ℝ := fun j ↦ ((r'' j : ℕ) : ℝ) / 2
    set q : ℕ → ℝ := fun j ↦ ((d'' j : ℝ) - (k'' j : ℝ)) / 2
    set x : ℕ → ℝ := fun j ↦ (sigma (d'' j) (k'' j) * ε) ^ ((2 : ℝ) / ((k'' j : ℝ) - 1))
    have hp_pos : ∀ j, 0 < p j := fun j ↦ div_pos (hadm'' j).r_pos_real two_pos
    have hq_pos : ∀ j, 0 < q j := fun j ↦ div_pos (hadm'' j).sub_pos_real two_pos
    have hp_top : Filter.Tendsto p Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp hms_top).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    have hb_sub : ∀ᶠ j in Filter.atTop,
        (d'' j : ℝ)⁻¹ * (r'' j : ℝ) ^ ((d'' j : ℝ) / (k'' j : ℝ)) < b := hsub_top.eventually hb_ev
    have hb_pos : 0 < b := by
      obtain ⟨j, hj⟩ := hb_sub.exists
      have := (hadm'' j).d_pos_real; have := (hadm'' j).r_pos_real
      exact (mul_pos (inv_pos.mpr ‹_›) (Real.rpow_pos_of_pos ‹_› _)).trans hj
    set c : ℝ := Real.exp 1 * Real.pi / b
    have hc_gt : 1 < c := (one_lt_div hb_pos).mpr hb_lt
    set m0 : ℝ := (1 + c) / 2
    have hm0_div : m0 / c < 1 := (div_lt_one (by linarith)).mpr (by dsimp [m0]; linarith)
    have hQ := tendsto_x_mul_ratio_sq_div_later hadm'' (hd.comp hsub_top) (hk.comp hsub_top) hε
    have hev_sqrt : ∀ᶠ j in Filter.atTop, Real.sqrt m0 < x j / (p j / (p j + q j)) := by
      filter_upwards [hb_sub, hQ.eventually (lt_mem_nhds hm0_div)] with j hbj hQj
      have hd_pos := (hadm'' j).d_pos_real; have hr_pos := (hadm'' j).r_pos_real
      have hlat_lt : c < Real.exp 1 * Real.pi * (d'' j : ℝ) /
          (r'' j : ℝ) ^ ((d'' j : ℝ) / (k'' j : ℝ)) := by
        rw [show Real.exp 1 * Real.pi * (d'' j : ℝ) / (r'' j : ℝ) ^ ((d'' j : ℝ) / (k'' j : ℝ)) =
          (Real.exp 1 * Real.pi) / ((d'' j : ℝ)⁻¹ * (r'' j : ℝ) ^ ((d'' j : ℝ) / (k'' j : ℝ)))
          by field_simp [hd_pos.ne']]
        exact div_lt_div_of_pos_left (by positivity) (by positivity) hbj
      have hlat_pos : 0 < Real.exp 1 * Real.pi * (d'' j : ℝ) /
          (r'' j : ℝ) ^ ((d'' j : ℝ) / (k'' j : ℝ)) := by positivity
      have hsq : m0 < (x j / (p j / (p j + q j))) ^ 2 := by
        dsimp only [p, q, x]; rw [incompleteBeta_ratio_eq_x_mul_ratio (hadm'' j) ε]
        calc m0 = (m0 / c) * c := by field_simp [(zero_lt_one.trans hc_gt).ne']
          _ < ((x j * ((k'' j : ℝ) - 1) / (r'' j : ℝ)) ^ 2 /
                (Real.exp 1 * Real.pi * (d'' j : ℝ) / (r'' j : ℝ) ^ ((d'' j : ℝ) / (k'' j : ℝ)))) *
              (Real.exp 1 * Real.pi * (d'' j : ℝ) / (r'' j : ℝ) ^ ((d'' j : ℝ) / (k'' j : ℝ))) :=
              mul_lt_mul'' hQj hlat_lt (by dsimp [m0]; positivity) (by positivity)
          _ = (x j * ((k'' j : ℝ) - 1) / (r'' j : ℝ)) ^ 2 := div_mul_cancel₀ _ hlat_pos.ne'
      have hnn : 0 ≤ x j / (p j / (p j + q j)) :=
        div_nonneg (Real.rpow_nonneg (mul_pos (sigma_pos (hadm'' j)) hε).le _)
          (div_nonneg (hp_pos j).le (add_pos (hp_pos j) (hq_pos j)).le)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (by dsimp [m0]; positivity) hsq
    have hsqrt_gt : 1 < Real.sqrt m0 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by dsimp [m0]; linarith)
    exact tendsto_regularizedIncompleteBeta_one_of_one_lt_liminf hp_pos hq_pos
      (coe_lt_liminf_of_eventually_lt' hsqrt_gt hev_sqrt) hp_top

/-- Proposition `prop:k/d_to_1/2`(b): if `(d_n, k_n)` is admissible with `d_n → ∞`,
`k_n / d_n → 1 / 2`, and `liminf (d_n^{-1} r_n^{d_n/k_n}) > e π`, then
`J(d_n, k_n, ε) → 1` for every `ε > 0`. -/
theorem tendsto_tailSecondMoment_one_of_lt_liminf {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)))
    (hr : ((Real.exp 1 * Real.pi : ℝ) : EReal) < Filter.liminf (fun n ↦
      (((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) : ℝ) : EReal))
      Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n ↦ tailSecondMoment (d n) (k n) ε) Filter.atTop (𝓝 1) := by
  rw [show (fun n ↦ tailSecondMoment (d n) (k n) ε) = fun n ↦
      1 - TauCeti.regularizedIncompleteBeta (((2 * k n - d n - 1 : ℕ) : ℝ) / 2)
        (((d n : ℝ) - (k n : ℝ)) / 2) ((sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1)))
    from funext fun n ↦ tailSecondMoment_eq_one_sub_beta_r (hadm n) hε]
  suffices hbeta : Filter.Tendsto (fun n ↦
      TauCeti.regularizedIncompleteBeta (((2 * k n - d n - 1 : ℕ) : ℝ) / 2)
        (((d n : ℝ) - (k n : ℝ)) / 2) ((sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1))))
      Filter.atTop (𝓝 0) by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbeta
  obtain ⟨b, hb_gt, hb_ev⟩ := eventually_lt_of_coe_lt_liminf'' hr
  have hb_pos : 0 < b := lt_trans (by positivity) hb_gt
  set p : ℕ → ℝ := fun n ↦ ((2 * k n - d n - 1 : ℕ) : ℝ) / 2
  set q : ℕ → ℝ := fun n ↦ ((d n : ℝ) - (k n : ℝ)) / 2
  set x : ℕ → ℝ := fun n ↦ (sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1))
  have hp_pos : ∀ n, 0 < p n := fun n ↦ div_pos (hadm n).r_pos_real two_pos
  have hq_pos : ∀ n, 0 < q n := fun n ↦ div_pos (hadm n).sub_pos_real two_pos
  have hp_top : Filter.Tendsto p Filter.atTop Filter.atTop := by
    have hr_sq_top : Filter.Tendsto (fun n ↦ ((2 * k n - d n - 1 : ℕ) : ℝ) ^ 2)
        Filter.atTop Filter.atTop := by
      refine tendsto_atTop_mono' _ ?_
        ((tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop hb_pos)
      filter_upwards [hb_ev] with n hn
      have hd_pos := (hadm n).d_pos_real
      have hdk_le : (d n : ℝ) / (k n : ℝ) ≤ 2 := (div_le_iff₀ (hadm n).k_pos_real).mpr
        (by exact_mod_cast (by have := (hadm n).two_mul_gt; omega : d n ≤ 2 * k n))
      have hpow_le : ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) ≤
          ((2 * k n - d n - 1 : ℕ) : ℝ) ^ 2 := by
        calc _ ≤ ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (hadm n).one_le_two_mul_sub) hdk_le
          _ = ((2 * k n - d n - 1 : ℕ) : ℝ) ^ 2 := by norm_cast
      have hbd : b * (d n : ℝ) < ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) := by
        rwa [← lt_div_iff₀ hd_pos, div_eq_inv_mul]
      exact hbd.le.trans hpow_le
    exact ((tendsto_sqrt_atTop_real'.comp hr_sq_top).congr
      (fun n ↦ Real.sqrt_sq (by positivity))).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  set c : ℝ := Real.exp 1 * Real.pi / b
  have hc_lt : c < 1 := (div_lt_one hb_pos).mpr hb_gt
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set m0 : ℝ := (c + 1) / 2
  have hm0_div : 1 < m0 / c := (one_lt_div hc_pos).mpr (by dsimp [m0]; linarith)
  have hQ := tendsto_x_mul_ratio_sq_div_later hadm hd hk hε
  have hev_sqrt : ∀ᶠ n in Filter.atTop, x n / (p n / (p n + q n)) < Real.sqrt m0 := by
    filter_upwards [hb_ev, hQ.eventually (gt_mem_nhds hm0_div)] with n hbn hQn
    have hd_pos := (hadm n).d_pos_real; have hr_pos := (hadm n).r_pos_real
    have hlat_lt : Real.exp 1 * Real.pi * (d n : ℝ) /
        ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) < c := by
      rw [show Real.exp 1 * Real.pi * (d n : ℝ) /
          ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) =
          (Real.exp 1 * Real.pi) /
            ((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
        by field_simp [hd_pos.ne']]
      exact div_lt_div_of_pos_left (by positivity) hb_pos hbn
    have hlat_pos : 0 < Real.exp 1 * Real.pi * (d n : ℝ) /
        ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) := by positivity
    have hsq : (x n / (p n / (p n + q n))) ^ 2 < m0 := by
      dsimp only [p, q, x]; rw [incompleteBeta_ratio_eq_x_mul_ratio (hadm n) ε]
      calc (x n * ((k n : ℝ) - 1) / ((2 * k n - d n - 1 : ℕ) : ℝ)) ^ 2
          = ((x n * ((k n : ℝ) - 1) / ((2 * k n - d n - 1 : ℕ) : ℝ)) ^ 2 /
              (Real.exp 1 * Real.pi * (d n : ℝ) /
                ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))) *
            (Real.exp 1 * Real.pi * (d n : ℝ) /
              ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ))) :=
            (div_mul_cancel₀ _ hlat_pos.ne').symm
        _ < (m0 / c) * c := mul_lt_mul hQn hlat_lt.le hlat_pos (by positivity)
        _ = m0 := div_mul_cancel₀ _ hc_pos.ne'
    have hnn : 0 ≤ x n / (p n / (p n + q n)) :=
      div_nonneg (Real.rpow_nonneg (mul_pos (sigma_pos (hadm n)) hε).le _)
        (div_nonneg (hp_pos n).le (add_pos (hp_pos n) (hq_pos n)).le)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hsqrt_lt : Real.sqrt m0 < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by dsimp [m0]; positivity) (by dsimp [m0]; linarith)
  exact tendsto_regularizedIncompleteBeta_zero_of_limsup_lt_one hp_pos hq_pos
    (limsup_lt_coe_of_eventually_lt' hsqrt_lt hev_sqrt) hp_top

/-! ### Main Theorem `thm:CLT` (`main.tex:176-183`) -/

/-- Theorem `thm:CLT`(a), law-level: if `(d_n, k_n)` is admissible with `d_n → ∞`,
`k_n / d_n → 1 / 2`, and `limsup (d_n^{-1} r_n^{d_n / k_n}) < e π`, then
`Z^*_{d_n, k_n} → 𝒩(0, 1)` in law. -/
theorem thm_CLT_gaussian {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)))
    (hr : Filter.limsup (fun n ↦
      (((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) : ℝ) : EReal))
      Filter.atTop < ((Real.exp 1 * Real.pi : ℝ) : EReal)) :
    Filter.Tendsto (fun n ↦ (zStarLaw (d n) (k n) (hadm n)).toProbabilityMeasure)
      Filter.atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure)) :=
  cor_CLT_gaussian hadm (fun _ hε ↦ tendsto_tailSecondMoment_zero_of_limsup_lt hadm hd hk hr hε)

/-- Theorem `thm:CLT`(a), random-variable version: under the same assumptions, for any
sequence of random variables `Z_n` with laws `zLaw (d_n) (k_n)`, `Z_n / σ_{d_n, k_n}`
converges in distribution to a standard Gaussian random variable. -/
theorem thm_CLT_gaussian_tendstoInDistribution {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)))
    (hr : Filter.limsup (fun n ↦
      (((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) : ℝ) : EReal))
      Filter.atTop < ((Real.exp 1 * Real.pi : ℝ) : EReal))
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} (hZ : ∀ n, HasLaw (Z n) (zLaw (d n) (k n) (hadm n)) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (ProbabilityTheory.gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ Z n ω / sigma (d n) (k n)) Filter.atTop W P P' :=
  cor_CLT_gaussian_tendstoInDistribution hadm
    (fun _ hε ↦ tendsto_tailSecondMoment_zero_of_limsup_lt hadm hd hk hr hε) hZ hW

/-- Theorem `thm:CLT`(b), law-level: if `(d_n, k_n)` is admissible with `d_n → ∞`, and either
`k_n / d_n → 1 / 2` with `liminf (d_n^{-1} r_n^{d_n / k_n}) > e π` or
`liminf (k_n / d_n) > 1 / 2`, then `Z^*_{d_n, k_n} → δ_0` in law. -/
theorem thm_CLT_zero {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hcond :
      (Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)) ∧
        ((Real.exp 1 * Real.pi : ℝ) : EReal) < Filter.liminf (fun n ↦
          (((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) : ℝ) : EReal))
          Filter.atTop) ∨
      (1 / 2 : EReal) < Filter.liminf (fun n ↦ (((k n : ℝ) / (d n : ℝ)) : EReal))
        Filter.atTop) :
    Filter.Tendsto (fun n ↦ (zStarLaw (d n) (k n) (hadm n)).toProbabilityMeasure)
      Filter.atTop (𝓝 ((Measure.dirac (0 : ℝ)).toProbabilityMeasure)) := by
  refine cor_CLT_zero hadm (fun _ hε ↦ ?_)
  rcases hcond with ⟨hk, hr⟩ | hk
  · exact tendsto_tailSecondMoment_one_of_lt_liminf hadm hd hk hr hε
  · exact tendsto_tailSecondMoment_one_of_one_half_lt_liminf hadm hd hk hε

/-- Theorem `thm:CLT`(b), random-variable version: under the same assumptions, `Z_n / σ_{d_n, k_n}`
converges in distribution to `0`. -/
theorem thm_CLT_zero_tendstoInDistribution {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hcond :
      (Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)) ∧
        ((Real.exp 1 * Real.pi : ℝ) : EReal) < Filter.liminf (fun n ↦
          (((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) : ℝ) : EReal))
          Filter.atTop) ∨
      (1 / 2 : EReal) < Filter.liminf (fun n ↦ (((k n : ℝ) / (d n : ℝ)) : EReal))
        Filter.atTop)
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} (hZ : ∀ n, HasLaw (Z n) (zLaw (d n) (k n) (hadm n)) (P n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (Measure.dirac (0 : ℝ)) P') :
    TendstoInDistribution (fun n ω ↦ Z n ω / sigma (d n) (k n)) Filter.atTop W P P' := by
  refine cor_CLT_zero_tendstoInDistribution hadm (fun _ hε ↦ ?_) hZ hW
  rcases hcond with ⟨hk, hr⟩ | hk
  · exact tendsto_tailSecondMoment_one_of_lt_liminf hadm hd hk hr hε
  · exact tendsto_tailSecondMoment_one_of_one_half_lt_liminf hadm hd hk hε

end Papers.arxiv_2511_20519
