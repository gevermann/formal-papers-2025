module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Papers.arxiv_2506_10354.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Geometry of $\ell_p$ Balls and Explicit Projections for $p \in \{0, \infty\}$

Establishes norm comparison inequalities, Hölder's inequality, triangle and quasi-triangle
inequalities, closedness, compactness, convexity, central symmetry, radii, and explicit projection
formulas onto $\ell_\infty$ and $\ell_0$ balls in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.«arxiv-2506.10354».lpNorm_le_lpNorm_of_le`
- `Papers.«arxiv-2506.10354».lpNorm_le_mul_lpNorm_of_le`
- `Papers.«arxiv-2506.10354».norm_le_lpNorm_of_le_two`
- `Papers.«arxiv-2506.10354».norm_le_d_rpow_mul_lpNorm_of_two_le`
- `Papers.«arxiv-2506.10354».lpNorm_rpow_add_le`
- `Papers.«arxiv-2506.10354».inner_le_lpNorm_mul_lpNorm`
- `Papers.«arxiv-2506.10354».isClosed_lpBall`, `isCompact_lpBall`, `convex_lpBall`
- `Papers.«arxiv-2506.10354».symmetral_lpBall`, `lpBall_smul_eq`
- `Papers.«arxiv-2506.10354».setRad_unitLpBall_of_le_two`, `setRad_unitLpBall_of_two_le`
- `Papers.«arxiv-2506.10354».clipProj`, `mleProj_lpBall_top`
- `Papers.«arxiv-2506.10354».hardSparseRestrict`, `isMinOn_hardSparseRestrict`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`), Section 1.3
(Notation), Section 3.4 (`sec:computing-the-MLE`), and radius/polarity calculations in
Sections 4.1 and B.1.
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2506_10354

open Convex (lpNorm lpNorm_def lpNorm_nonneg lpNorm_zero lpNorm_neg lpNorm_smul lpNorm_add_le
  lpNorm_two_eq lpNorm_top_eq lpNorm_ofReal_rpow_eq_sum abs_apply_le_lpNorm)

public section

/-! ### Coordinatewise and Monotonicity Bounds for `lpNorm` -/

lemma abs_le_lpNorm_top {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ lpNorm ∞ x :=
  abs_apply_le_lpNorm ENNReal.zero_lt_top x i

lemma lpNorm_top_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    lpNorm ∞ x ≤ r ↔ ∀ i : Fin d, |x i| ≤ r := by
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · simp [hr]
  · rw [lpNorm_top_eq]
    exact ciSup_le_iff (Set.finite_range _).bddAbove

lemma abs_le_lpNorm {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ lpNorm p x :=
  abs_apply_le_lpNorm (pos_iff_ne_zero.mpr hp0) x i

lemma lpNorm_top_le_lpNorm {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm ∞ x ≤ lpNorm p x :=
  (lpNorm_top_le_iff (lpNorm_nonneg p x)).mpr (abs_le_lpNorm hp0 x)

/-- Monotonicity of $\ell_p$ (quasi)norms: $\|x\|_q \le \|x\|_p$ for $0 < p \le q \le \infty$. -/
theorem lpNorm_le_lpNorm_of_le {d : ℕ} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q)
    (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm q x ≤ lpNorm p x := by
  by_cases hqtop : q = ∞
  · subst hqtop; exact lpNorm_top_le_lpNorm hp0 x
  · have hptop : p ≠ ∞ := ne_top_of_le_ne_top hqtop hpq
    have hq0 : q ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp0) hpq).ne'
    have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop hpq
    by_cases hx : lpNorm p x = 0
    · have hzero : ∀ i : Fin d, x i = 0 := fun i ↦ by
        have hi := abs_le_lpNorm hp0 x i
        rw [hx] at hi
        exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
      have hx0 : x = 0 := by ext i; exact hzero i
      subst hx0; simp
    · have hxpos : 0 < lpNorm p x := lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm hx)
      rw [lpNorm_of_pos_of_ne_top hq0 hqtop]
      have hterm : ∀ i : Fin d, (|x i| / lpNorm p x) ^ q.toReal ≤
          (|x i| / lpNorm p x) ^ p.toReal := fun i ↦ by
        have hle1 : |x i| / lpNorm p x ≤ 1 := (div_le_one hxpos).mpr (abs_le_lpNorm hp0 x i)
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hxpos.le) hle1 hp.le hle
      have hsum_le1 : ∑ i : Fin d, (|x i| / lpNorm p x) ^ q.toReal ≤ 1 := by
        calc ∑ i : Fin d, (|x i| / lpNorm p x) ^ q.toReal
            ≤ ∑ i : Fin d, (|x i| / lpNorm p x) ^ p.toReal :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (∑ i : Fin d, |x i| ^ p.toReal) / (lpNorm p x) ^ p.toReal := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.div_rpow (abs_nonneg _) hxpos.le]
          _ = 1 := by
              rw [lpNorm_of_pos_of_ne_top hp0 hptop,
                ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
                inv_mul_cancel₀ hp.ne', Real.rpow_one]
              have hne : ∑ i : Fin d, |x i| ^ p.toReal ≠ 0 := by
                intro h0
                apply hx
                rw [lpNorm_of_pos_of_ne_top hp0 hptop, h0, Real.zero_rpow (inv_ne_zero hp.ne')]
              exact div_self hne
      have hsum_q : ∑ i : Fin d, |x i| ^ q.toReal ≤ (lpNorm p x) ^ q.toReal := by
        have hmul := mul_le_mul_of_nonneg_right hsum_le1 (Real.rpow_nonneg hxpos.le q.toReal)
        rw [one_mul, Finset.sum_mul] at hmul
        refine le_trans (le_of_eq ?_) hmul
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.div_rpow (abs_nonneg _) hxpos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hxpos _).ne']
      calc (∑ i : Fin d, |x i| ^ q.toReal) ^ (q.toReal)⁻¹
          ≤ ((lpNorm p x) ^ q.toReal) ^ (q.toReal)⁻¹ :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hsum_q (inv_nonneg.mpr hq.le)
        _ = lpNorm p x := by
            rw [← Real.rpow_mul hxpos.le, mul_inv_cancel₀ hq.ne', Real.rpow_one]

/-- Reverse Hölder comparison: $\|x\|_p \le d^{1/p - 1/q} \|x\|_q$ for $0 < p \le q < \infty$. -/
theorem lpNorm_le_mul_lpNorm_of_le {d : ℕ} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q)
    (hqtop : q ≠ ∞) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x ≤ (d : ℝ) ^ ((p.toReal)⁻¹ - (q.toReal)⁻¹) * lpNorm q x := by
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top hqtop hpq
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp0) hpq).ne'
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rcases eq_or_lt_of_le (ENNReal.toReal_mono hqtop hpq) with heq | hlt
  · have hpq_eq : p = q := (ENNReal.toReal_eq_toReal_iff' hptop hqtop).mp heq
    subst hpq_eq; simp
  · by_cases hd : d = 0
    · subst hd
      rw [lpNorm_of_pos_of_ne_top hp0 hptop, lpNorm_of_pos_of_ne_top hq0 hqtop]
      simp [Real.zero_rpow (inv_ne_zero hp.ne'), Real.zero_rpow (inv_ne_zero hq.ne')]
    · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      set r : ℝ := q.toReal / p.toReal
      have hr : 1 < r := (one_lt_div hp).mpr hlt
      set r' : ℝ := r / (r - 1)
      have hconj : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr, by
        dsimp [r']
        have hr0 : r ≠ 0 := by linarith
        field_simp [hr0]; ring⟩
      have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
        (fun i ↦ |x i| ^ p.toReal) (fun _ ↦ (1 : ℝ)) hconj
      simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hholder
      have hpow_eq : ∀ i : Fin d, |(|x i| ^ p.toReal)| ^ r = |x i| ^ q.toReal := fun i ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
          mul_div_cancel₀ _ hp.ne']
      simp_rw [hpow_eq] at hholder
      have hr'inv : (1 : ℝ) / r' = 1 - p.toReal / q.toReal := by
        have hr1 : r - 1 ≠ 0 := by linarith
        have hr0 : r ≠ 0 := by linarith
        dsimp [r', r]
        field_simp [hp.ne', hq.ne']
      have hsum_nn : 0 ≤ ∑ i : Fin d, |x i| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hqsum_nn : 0 ≤ ∑ i : Fin d, |x i| ^ q.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hstep := Real.rpow_le_rpow hsum_nn hholder (inv_nonneg.mpr hp.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hqsum_nn _) (Real.rpow_nonneg hdpos.le _),
        ← Real.rpow_mul hqsum_nn, ← Real.rpow_mul hdpos.le] at hstep
      rw [lpNorm_of_pos_of_ne_top hp0 hptop, lpNorm_of_pos_of_ne_top hq0 hqtop]
      have hexp1 : 1 / r * p.toReal⁻¹ = q.toReal⁻¹ := by
        dsimp [r]; field_simp [hp.ne', hq.ne']
      have hexp2 : 1 / r' * p.toReal⁻¹ = p.toReal⁻¹ - q.toReal⁻¹ := by
        rw [hr'inv]; field_simp [hp.ne', hq.ne']
      rw [hexp1, hexp2, mul_comm] at hstep
      exact hstep

/-- Reverse comparison against $\ell_\infty$:
$\|x\|_p \le d^{1/p} \|x\|_\infty$ for $0 < p < \infty$. -/
theorem lpNorm_le_d_rpow_mul_lpNorm_top {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x ≤ (d : ℝ) ^ (p.toReal)⁻¹ * lpNorm ∞ x := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [lpNorm_of_pos_of_ne_top hp0 hptop]
  have hsum : ∑ i : Fin d, |x i| ^ p.toReal ≤ (d : ℝ) * (lpNorm ∞ x) ^ p.toReal := by
    calc ∑ i : Fin d, |x i| ^ p.toReal
        ≤ ∑ _i : Fin d, (lpNorm ∞ x) ^ p.toReal :=
          Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (abs_nonneg _) (abs_le_lpNorm_top x i) hp.le
      _ = (d : ℝ) * (lpNorm ∞ x) ^ p.toReal := by simp
  calc (∑ i : Fin d, |x i| ^ p.toReal) ^ (p.toReal)⁻¹
      ≤ ((d : ℝ) * (lpNorm ∞ x) ^ p.toReal) ^ (p.toReal)⁻¹ :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum (inv_nonneg.mpr hp.le)
    _ = (d : ℝ) ^ (p.toReal)⁻¹ * lpNorm ∞ x := by
        rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (lpNorm_nonneg ∞ x) _),
          ← Real.rpow_mul (lpNorm_nonneg ∞ x), mul_inv_cancel₀ hp.ne', Real.rpow_one]

lemma norm_le_lpNorm_of_le_two {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp2 : p ≤ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ lpNorm p x := by
  rw [← lpNorm_two_eq]
  exact lpNorm_le_lpNorm_of_le hp0 hp2 x

lemma norm_le_d_rpow_mul_lpNorm_of_two_le {d : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ∞)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ (d : ℝ) ^ ((2 : ℝ)⁻¹ - (p.toReal)⁻¹) * lpNorm p x := by
  rw [← lpNorm_two_eq]
  simpa using lpNorm_le_mul_lpNorm_of_le (p := 2) (q := p) (by norm_num) hp2 hptop x

lemma norm_le_sqrt_d_mul_lpNorm_top {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * lpNorm ∞ x := by
  rw [← lpNorm_two_eq, Real.sqrt_eq_rpow]
  have h := lpNorm_le_d_rpow_mul_lpNorm_top (p := 2) (by norm_num) (by norm_num) x
  simpa [one_div] using h

/-! ### Hölder's Inequality, Triangle Inequality, and Quasi-Triangle Inequality -/

/-- Hölder's inequality for conjugate exponents $p \in (1, \infty)$ and $q = p / (p - 1)$. -/
theorem inner_le_lpNorm_mul_lpNorm {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ ≤ lpNorm (ENNReal.ofReal p) x * lpNorm (ENNReal.ofReal (holderConjReal p)) y := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < holderConjReal p := holderConjReal_pos hp
  have hconj : p.HolderConjugate (holderConjReal p) :=
    Real.holderConjugate_iff.mpr ⟨hp, inv_add_inv_holderConjReal (by linarith) hp.ne'⟩
  have h := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d)) (fun i ↦ x i) (fun i ↦ y i) hconj
  rw [PiLp.inner_apply]
  have hlhs : ∑ i : Fin d, ⟪x i, y i⟫ = ∑ i : Fin d, x i * y i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hlhs, lpNorm_ofReal hp_pos, lpNorm_ofReal hq_pos]
  simpa only [one_div] using h

/-- Hölder's inequality for the $(1, \infty)$ conjugate pair. -/
theorem inner_le_lpNorm_one_mul_lpNorm_top {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ ≤ lpNorm 1 x * lpNorm ∞ y := by
  rw [PiLp.inner_apply, lpNorm_of_pos_of_ne_top one_ne_zero ENNReal.one_ne_top,
    ENNReal.toReal_one, inv_one, Real.rpow_one]
  calc ∑ i : Fin d, ⟪x i, y i⟫
      ≤ ∑ i : Fin d, |x i| * lpNorm ∞ y := Finset.sum_le_sum fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        calc y i * x i ≤ |y i * x i| := le_abs_self _
          _ = |x i| * |y i| := by rw [abs_mul, mul_comm]
          _ ≤ |x i| * lpNorm ∞ y :=
              mul_le_mul_of_nonneg_left (abs_le_lpNorm_top y i) (abs_nonneg _)
    _ = (∑ i : Fin d, |x i| ^ (1 : ℝ)) * lpNorm ∞ y := by
        simp [Finset.sum_mul]

/-- Quasi-triangle inequality for `lpNorm p` when $p \in (0, 1]$:
$\|x + y\|_p^p \le \|x\|_p^p + \|y\|_p^p$. -/
theorem lpNorm_rpow_add_le {d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm (ENNReal.ofReal p) (x + y) ^ p ≤
      lpNorm (ENNReal.ofReal p) x ^ p + lpNorm (ENNReal.ofReal p) y ^ p := by
  rw [lpNorm_ofReal_rpow_eq_sum hp0, lpNorm_ofReal_rpow_eq_sum hp0, lpNorm_ofReal_rpow_eq_sum hp0,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |(x + y) i| ^ p = |x i + y i| ^ p := rfl
    _ ≤ (|x i| + |y i|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0.le
    _ ≤ |x i| ^ p + |y i| ^ p := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0.le hp1

/-! ### Topological, Convexity, Symmetry, and Scaling Properties of `lpBall` -/

lemma continuous_lpNorm {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    Continuous (lpNorm (d := d) p) := by
  by_cases htop : p = ∞
  · subst htop
    have heq : (lpNorm (d := d) ∞) = fun x ↦ ‖WithLp.toLp ⊤ x.ofLp‖ := funext (lpNorm_def ∞)
    rw [heq]
    exact ((PiLp.continuous_toLp ⊤ (fun _ : Fin d ↦ ℝ)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).norm
  · have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    have heq : lpNorm (d := d) p = fun x ↦ (∑ i : Fin d, |x i| ^ p.toReal) ^ (p.toReal)⁻¹ := by
      ext x; exact lpNorm_of_pos_of_ne_top hp0 htop x
    rw [heq]
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (inv_nonneg.mpr hp.le))
    fun_prop

/-- Every $\ell_p$ ball is closed in $\mathbb{R}^d$, for all $p \in [0, \infty]$
(including $p = 0$). -/
theorem isClosed_lpBall (d : ℕ) (p : ℝ≥0∞) (r : ℝ) : IsClosed (lpBall d p r) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hset : lpBall d 0 r =
        ⋃ S ∈ (Finset.univ.powerset.filter fun S : Finset (Fin d) ↦ (S.card : ℝ) ≤ r),
          {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, i ∉ S → x i = 0} := by
      ext x
      simp only [mem_lpBall_iff, lpNorm_zero_eq_card, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_powerset, Finset.subset_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨Finset.univ.filter fun i : Fin d ↦ x i ≠ 0, hx, fun i hi ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      · rintro ⟨S, hSr, hS⟩
        have hsub : (Finset.univ.filter fun i : Fin d ↦ x i ≠ 0) ⊆ S := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_contra hiS
          exact hi (hS i hiS)
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hSr
    rw [hset]
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun S _ ↦ ?_
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, i ∉ S → x i = 0} =
        ⋂ i ∈ Sᶜ, {x : EuclideanSpace ℝ (Fin d) | x i = 0} := by
      ext x; simp
    rw [heq]
    exact isClosed_biInter fun i _ ↦
      isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i) continuous_const
  · rw [lpBall_def]
    exact isClosed_le (continuous_lpNorm hp0) continuous_const

/-- Every $\ell_p$ ball with $p > 0$ is compact in $\mathbb{R}^d$. -/
theorem isCompact_lpBall (d : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (r : ℝ) : IsCompact (lpBall d p r) := by
  have hbd : Bornology.IsBounded (lpBall d p r) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    refine ⟨max 0 (Real.sqrt d * r), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_lpBall_iff] at hx
    have hxtop : lpNorm ∞ x ≤ r := (lpNorm_top_le_lpNorm hp0 x).trans hx
    calc ‖x‖ ≤ Real.sqrt d * lpNorm ∞ x := norm_le_sqrt_d_mul_lpNorm_top x
      _ ≤ Real.sqrt d * r := mul_le_mul_of_nonneg_left hxtop (Real.sqrt_nonneg d)
      _ ≤ max 0 (Real.sqrt d * r) := le_max_right _ _
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_lpBall d p r) hbd

/-- Every $\ell_p$ ball with $p \in [1, \infty]$ is convex. -/
theorem convex_lpBall (d : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) : Convex ℝ (lpBall d p r) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_lpBall_iff] at hx hy ⊢
  calc lpNorm p (a • x + b • y)
      ≤ lpNorm p (a • x) + lpNorm p (b • y) := lpNorm_add_le hp _ _
    _ = |a| * lpNorm p x + |b| * lpNorm p y := by rw [lpNorm_smul hp, lpNorm_smul hp]
    _ = a * lpNorm p x + b * lpNorm p y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Every $\ell_p$ ball is centrally symmetric: $-\mathsf{B}_p^d(r) = \mathsf{B}_p^d(r)$. -/
theorem neg_lpBall (d : ℕ) (p : ℝ≥0∞) (r : ℝ) : -lpBall d p r = lpBall d p r := by
  ext x
  simp [Set.mem_neg]

/-- The symmetral of a convex $\ell_p$ ball ($p \ge 1$) equals the ball itself. -/
theorem symmetral_lpBall (d : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) :
    symmetral (lpBall d p r) = lpBall d p r := by
  ext x
  rw [mem_symmetral_iff]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    simp only [mem_lpBall_iff] at hu hv ⊢
    calc lpNorm p ((2⁻¹ : ℝ) • (u - v))
        = |(2⁻¹ : ℝ)| * lpNorm p (u + -v) := by rw [lpNorm_smul hp, sub_eq_add_neg]
      _ ≤ (2⁻¹ : ℝ) * (lpNorm p u + lpNorm p (-v)) := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (lpNorm_add_le hp _ _) (by positivity)
      _ = (2⁻¹ : ℝ) * (lpNorm p u + lpNorm p v) := by rw [lpNorm_neg]
      _ ≤ (2⁻¹ : ℝ) * (r + r) := by linarith
      _ = r := by ring
  · intro hx
    refine ⟨x, hx, -x, ?_, ?_⟩
    · simpa [mem_lpBall_iff] using hx
    · rw [sub_neg_eq_add, ← two_smul ℝ x, smul_smul]; norm_num

/-- Scaling law for $\ell_p$ balls ($p > 0$, $r > 0$): $r \mathsf{B}_p^d = \mathsf{B}_p^d(r)$. -/
theorem smul_unitLpBall_eq {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    r • unitLpBall d p = lpBall d p r := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [mem_unitLpBall_iff] at hu
    simp only [mem_lpBall_iff, lpNorm_smul_of_ne_zero hp0, abs_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left hu hr.le]
  · intro hx
    simp only [mem_lpBall_iff] at hx
    refine ⟨r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    simp only [mem_unitLpBall_iff, lpNorm_smul_of_ne_zero hp0, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_one₀ hr).mpr hx

/-! ### Radii of Unit $\ell_p$ Balls -/

/-- For $d \ge 1$ and $p \in (0, 2]$, $\mathrm{rad}(\mathsf{B}_p^d) = 1$. -/
theorem setRad_unitLpBall_of_le_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp2 : p ≤ 2) :
    setRad (unitLpBall d p) = 1 := by
  rw [setRad_def]
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ?_
    rw [mem_unitLpBall_iff] at hx
    have hnorm : ‖x‖ ≤ 1 := (norm_le_lpNorm_of_le_two hp0 hp2 x).trans hx
    exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq ENNReal.ofReal_one
  · let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0_mem : e0 ∈ unitLpBall d p := by
      have hptop : p ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hp2
      have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [mem_unitLpBall_iff, lpNorm_of_pos_of_ne_top hp0 hptop]
      have hsum : ∑ i : Fin d, |e0 i| ^ p.toReal = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro j _ hj
          simp [e0, hj, Real.zero_rpow hp.ne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Real.one_rpow]
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal ‖e0‖ := by rw [he0_norm, ENNReal.ofReal_one]
      _ ≤ ⨆ x ∈ unitLpBall d p, ENNReal.ofReal ‖x‖ :=
          le_iSup₂ (f := fun x (_ : x ∈ unitLpBall d p) ↦ ENNReal.ofReal ‖x‖) e0 he0_mem

/-- For $d \ge 1$ and $p \in [2, \infty)$, $\mathrm{rad}(\mathsf{B}_p^d) = d^{1/2 - 1/p}$. -/
theorem setRad_unitLpBall_of_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ∞) :
    setRad (unitLpBall d p) = ENNReal.ofReal ((d : ℝ) ^ ((2 : ℝ)⁻¹ - (p.toReal)⁻¹)) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp2).ne'
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [setRad_def]
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [mem_unitLpBall_iff] at hx
    calc ‖x‖ ≤ (d : ℝ) ^ ((2 : ℝ)⁻¹ - (p.toReal)⁻¹) * lpNorm p x :=
          norm_le_d_rpow_mul_lpNorm_of_two_le hp2 hptop x
      _ ≤ (d : ℝ) ^ ((2 : ℝ)⁻¹ - (p.toReal)⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hdpos.le _)
      _ = (d : ℝ) ^ ((2 : ℝ)⁻¹ - (p.toReal)⁻¹) := mul_one _
  · let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (d : ℝ) ^ (-(p.toReal)⁻¹)
    have hu_mem : u ∈ unitLpBall d p := by
      rw [mem_unitLpBall_iff, lpNorm_of_pos_of_ne_top hp0 hptop]
      have hterm : ∀ i : Fin d, |u i| ^ p.toReal = (d : ℝ)⁻¹ := fun i ↦ by
        change |(d : ℝ) ^ (-(p.toReal)⁻¹)| ^ p.toReal = _
        rw [abs_of_pos (Real.rpow_pos_of_pos hdpos _), ← Real.rpow_mul hdpos.le,
          neg_mul, inv_mul_cancel₀ hp.ne', Real.rpow_neg_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hdpos.ne', Real.one_rpow]
      exact le_rfl
    have hu_norm : ‖u‖ = (d : ℝ) ^ ((2 : ℝ)⁻¹ - (p.toReal)⁻¹) := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
      have hterm : ∀ i : Fin d, ‖u i‖ ^ 2 = (d : ℝ) ^ (-(2 * (p.toReal)⁻¹)) := fun i ↦ by
        change |(d : ℝ) ^ (-(p.toReal)⁻¹)| ^ 2 = _
        rw [abs_of_pos (Real.rpow_pos_of_pos hdpos _), ← Real.rpow_natCast,
          ← Real.rpow_mul hdpos.le, Nat.cast_ofNat]
        congr 1; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : (d : ℝ) * (d : ℝ) ^ (-(2 * (p.toReal)⁻¹)) =
          (d : ℝ) ^ (1 + -(2 * (p.toReal)⁻¹)) := by
        rw [Real.rpow_add hdpos, Real.rpow_one]
      rw [hmul, ← Real.rpow_mul hdpos.le]
      congr 1; ring
    calc ENNReal.ofReal ((d : ℝ) ^ ((2 : ℝ)⁻¹ - (p.toReal)⁻¹))
        = ENNReal.ofReal ‖u‖ := by rw [hu_norm]
      _ ≤ ⨆ x ∈ unitLpBall d p, ENNReal.ofReal ‖x‖ :=
          le_iSup₂ (f := fun x (_ : x ∈ unitLpBall d p) ↦ ENNReal.ofReal ‖x‖) u hu_mem

/-- For $d \ge 1$ and $p = \infty$, $\mathrm{rad}(\mathsf{B}_\infty^d) = \sqrt{d}$. -/
theorem setRad_unitLpBall_top (d : ℕ) :
    setRad (unitLpBall d ∞) = ENNReal.ofReal (Real.sqrt d) := by
  rw [setRad_def]
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [mem_unitLpBall_iff] at hx
    calc ‖x‖ ≤ Real.sqrt d * lpNorm ∞ x := norm_le_sqrt_d_mul_lpNorm_top x
      _ ≤ Real.sqrt d * 1 := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg d)
      _ = Real.sqrt d := mul_one _
  · let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
    have hu_mem : u ∈ unitLpBall d ∞ := by
      rw [mem_unitLpBall_iff, lpNorm_top_le_iff zero_le_one]
      intro i
      change |(1 : ℝ)| ≤ 1
      simp
    have hu_norm : ‖u‖ = Real.sqrt d := by
      rw [EuclideanSpace.norm_eq]
      simp [u]
    calc ENNReal.ofReal (Real.sqrt d) = ENNReal.ofReal ‖u‖ := by rw [hu_norm]
      _ ≤ ⨆ x ∈ unitLpBall d ∞, ENNReal.ofReal ‖x‖ :=
          le_iSup₂ (f := fun x (_ : x ∈ unitLpBall d ∞) ↦ ENNReal.ofReal ‖x‖) u hu_mem

/-! ### Explicit Projections for $p = \infty$ and $p = 0$ (Section 3.4) -/

/-- Coordinatewise clipping onto $[-r, r]^d$:
$\Pi_{r\mathsf{B}_\infty^d}(y)_i = \max(-r, \min(y_i, r))$. -/
noncomputable def clipProj {d : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ max (-r) (min (y i) r)

lemma clipProj_apply {d : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    clipProj r y i = max (-r) (min (y i) r) := by
  rfl

/-- Explicit Euclidean projection onto $r \mathsf{B}_\infty^d$ (Section 3.4):
$\Pi_{r \mathsf{B}_\infty^d}(y)_i = \max(-r, \min(y_i, r))$. -/
theorem mleProj_lpBall_top {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin d)) :
    mleProj (lpBall d ∞ r) y = clipProj r y := by
  symm
  rw [eq_mleProj_iff_inner_le_zero ⟨0, zero_mem_lpBall ∞ hr⟩ (isClosed_lpBall d ∞ r)
    (convex_lpBall d (by simp) r)]
  refine ⟨?_, fun θ hθ ↦ ?_⟩
  · rw [mem_lpBall_iff, lpNorm_top_le_iff hr]
    intro i
    rw [clipProj_apply, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · rw [mem_lpBall_iff] at hθ
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hθi : -r ≤ θ i ∧ θ i ≤ r := abs_le.mp ((lpNorm_top_le_iff hr).mp hθ i)
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, clipProj_apply]
    rcases le_total (y i) (-r) with hlo | hlo
    · have hmin : min (y i) r = y i := min_eq_left (by linarith)
      have hmax : max (-r) (y i) = -r := max_eq_left hlo
      rw [hmin, hmax]
      nlinarith
    · rcases le_total (y i) r with hmid | hhi
      · have hmin : min (y i) r = y i := min_eq_left hmid
        have hmax : max (-r) (y i) = y i := max_eq_right hlo
        rw [hmin, hmax, sub_self, mul_zero]
      · have hmin : min (y i) r = r := min_eq_right hhi
        have hmax : max (-r) r = r := max_eq_right (by linarith)
        rw [hmin, hmax]
        nlinarith

/-- Restriction of $y \in \mathbb{R}^d$ to a coordinate subset $S \subset [d]$. -/
def hardSparseRestrict {d : ℕ} (S : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i ∈ S then y i else 0

lemma hardSparseRestrict_mem {d s : ℕ} {S : Finset (Fin d)} (hS : S.card ≤ s)
    (y : EuclideanSpace ℝ (Fin d)) :
    hardSparseRestrict S y ∈ hardSparseBall d s := by
  rw [mem_hardSparseBall_iff]
  refine le_trans (Finset.card_le_card ?_) hS
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hiS
  apply hi
  change (if i ∈ S then y i else 0) = 0
  simp [hiS]

/-- Explicit characterization of the $\ell_0$-ball projection (Section 3.4): restricting $y$ to any
subset $\hat{S}$ of size $s$ maximizing $\sum_{i \in S} y_i^2$ minimizes $\|y - \theta\|_2^2$ over
$\mathsf{B}_0^d(s)$. -/
theorem isMinOn_hardSparseRestrict {d s : ℕ} (hs : s ≤ d) (y : EuclideanSpace ℝ (Fin d))
    {Shat : Finset (Fin d)}
    (hShat_max : ∀ S : Finset (Fin d), S.card = s →
      ∑ i ∈ S, (y i) ^ 2 ≤ ∑ i ∈ Shat, (y i) ^ 2) :
    ∀ θ ∈ hardSparseBall d s,
      ‖y - hardSparseRestrict Shat y‖ ^ 2 ≤ ‖y - θ‖ ^ 2 := by
  intro θ hθ
  rw [mem_hardSparseBall_iff] at hθ
  set T := Finset.univ.filter fun i : Fin d ↦ θ i ≠ 0
  have hT_le : T.card ≤ s := hθ
  obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq hT_le (by simpa using hs)
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖y - z‖ ^ 2 = ∑ i : Fin d, (y i - z i) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, hnorm_sq]
  have hlhs : ∑ i : Fin d, (y i - hardSparseRestrict Shat y i) ^ 2 =
      (∑ i : Fin d, (y i) ^ 2) - ∑ i ∈ Shat, (y i) ^ 2 := by
    rw [eq_sub_iff_add_eq]
    have h1 : ∑ i : Fin d, (y i - hardSparseRestrict Shat y i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (· ∉ Shat), (y i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Shat)]
      have hzero : ∑ i ∈ Finset.univ.filter (· ∈ Shat),
          (y i - hardSparseRestrict Shat y i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          change (y i - if i ∈ Shat then y i else 0) ^ 2 = 0
          simp [hi]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      change (y i - if i ∈ Shat then y i else 0) ^ 2 = (y i) ^ 2
      simp [hi]
    rw [h1, add_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Shat)
      (fun i : Fin d ↦ (y i) ^ 2)]
    congr 1
    simp
  have hrhs : (∑ i : Fin d, (y i) ^ 2) - ∑ i ∈ S, (y i) ^ 2 ≤
      ∑ i : Fin d, (y i - θ i) ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ.filter (· ∉ S), (y i) ^ 2 ≤ ∑ i : Fin d, (y i - θ i) ^ 2 := by
      calc ∑ i ∈ Finset.univ.filter (· ∉ S), (y i) ^ 2
          = ∑ i ∈ Finset.univ.filter (· ∉ S), (y i - θ i) ^ 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hθ0 : θ i = 0 := by
              by_contra hne
              exact hi (hTS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
            simp [hθ0]
        _ ≤ ∑ i : Fin d, (y i - θ i) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h2 : ∑ i ∈ Finset.univ.filter (· ∉ S), (y i) ^ 2 =
        (∑ i : Fin d, (y i) ^ 2) - ∑ i ∈ S, (y i) ^ 2 := by
      rw [eq_sub_iff_add_eq, add_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
        (fun i : Fin d ↦ (y i) ^ 2)]
      congr 1
      simp
    linarith
  linarith [hShat_max S hScard]

end

end Papers.arxiv_2506_10354
