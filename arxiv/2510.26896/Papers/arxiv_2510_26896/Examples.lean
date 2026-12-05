module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, "Admissible
   perturbations of a multivalued Picard operator: Ćirić contraction condition; fixed point
   and stability results", arXiv:2510.26896, https://arxiv.org/abs/2510.26896. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26896.Section2

/-!
# Worked Examples from Sections 1, 2, and 3.2

This module formalizes the three worked examples in Cristina Gheorghe, "Admissible perturbations of
a multivalued Picard operator: Ćirić contraction condition; fixed point and stability results"
(`arXiv:2510.26896`, `main.tex`).

## Main declarations

- **Example 1 (`main.tex:189–208`)**:
  `Papers.«arxiv-2510.26896».Example1Space`, `Papers.«arxiv-2510.26896».example1Op`,
  `Papers.«arxiv-2510.26896».example1Op_fixedPoints_eq`,
  `Papers.«arxiv-2510.26896».example1Op_strictFixedPoints_eq`,
  `Papers.«arxiv-2510.26896».example1Op_setValuedIter_eq`,
  `Papers.«arxiv-2510.26896».example1Op_tendsto_setValuedIter`,
  `Papers.«arxiv-2510.26896».example1Op_infDist_of_neg`,
  `Papers.«arxiv-2510.26896».example1Op_infDist_of_nonneg`,
  `Papers.«arxiv-2510.26896».example1Op_retraction_displacement`,
  `Papers.«arxiv-2510.26896».example1Op_restricted_isCiric`.
- **Example 2 (`main.tex:328–359`)**:
  `Papers.«arxiv-2510.26896».Example2Space`, `Papers.«arxiv-2510.26896».example2Op`,
  `Papers.«arxiv-2510.26896».example2Op_fixedPoints_eq`,
  `Papers.«arxiv-2510.26896».example2Op_strictFixedPoints_eq`,
  `Papers.«arxiv-2510.26896».example2Op_not_ciric`,
  `Papers.«arxiv-2510.26896».example2PerturbMap`,
  `Papers.«arxiv-2510.26896».example2PerturbMap_isAdmissible`,
  `Papers.«arxiv-2510.26896».example2Perturb_eq`,
  `Papers.«arxiv-2510.26896».example2Perturb_isCiric`,
  `Papers.«arxiv-2510.26896».example2Op_gap_comparison`,
  `Papers.«arxiv-2510.26896».example2Op_tendsto_setValuedIter`.
- **Example 3 (`main.tex:796–827`)**:
  `Papers.«arxiv-2510.26896».example3Takahashi`,
  `Papers.«arxiv-2510.26896».example3Perturb_eq`,
  `Papers.«arxiv-2510.26896».example3Perturb_isCiric`,
  `Papers.«arxiv-2510.26896».example3Op_gap_comparison`.

## Source correspondence

- Example 1 (`main.tex:189–208`): `Example1Space`, `example1Op`, `example1Op_fixedPoints_eq`,
  `example1Op_strictFixedPoints_eq`, `example1Op_setValuedIter_eq`,
  `example1Op_tendsto_setValuedIter`, `example1Op_infDist_of_neg`, `example1Op_infDist_of_nonneg`,
  `example1Op_retraction_displacement`, `example1Op_restricted_isCiric`.
- Example 2 (`main.tex:328–359`): `Example2Space`, `example2Op`, `example2Op_fixedPoints_eq`,
  `example2Op_strictFixedPoints_eq`, `example2Op_not_ciric`, `example2PerturbMap`,
  `example2PerturbMap_isAdmissible`, `example2Perturb_eq`, `example2Perturb_isCiric`,
  `example2Op_gap_comparison`, `example2Op_tendsto_setValuedIter`.
- Example 3 (`main.tex:796–827`): `example3Takahashi`, `example3Perturb_eq`,
  `example3Perturb_isCiric`, `example3Op_gap_comparison`.

## Formalization notes

- In Example 1 (`main.tex:190–202`), $T(x) = [-x^2, x^2]$ on $[-8/9, 8/9]$ is not a Ćirić
  contraction (its sharp Ćirić domain is $[-5/9, 5/9]$, formalized in
  `example1Op_restricted_isCiric`), item `(ii)` writes $T^n(x) = [-x^{2n}, x^{2n}]$ in place of
  $[-x^{2^n}, x^{2^n}]$ (`example1Op_setValuedIter_eq`), and item `(iii)` swaps $|x - x^2|$ and
  $|x + x^2|$ between $[-8/9, 0)$ and $[0, 8/9]$ (`example1Op_infDist_of_neg`,
  `example1Op_infDist_of_nonneg`).
- In Examples 2 and 3 (`main.tex:350–352`, `main.tex:820–822`), item `(ii)` asserts
  $H(T(x), \{1\}) \le l H(T_W(x), \{1\})$ for some $l \in (0, 1)$, which fails at $x = 1/4$;
  convergence $T^n(x) \xrightarrow{H} \{1\}$ holds directly (`example2Op_tendsto_setValuedIter`).
- In Example 3 (`main.tex:815`), $\alpha + \beta + \gamma < 0$ is a typographical slip for
  $\alpha + \beta + \gamma < 1$ (`example3Perturb_isCiric`).
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2510_26896

/-! ### Shared Interval Subtype Helpers -/

private lemma iccSub_nonempty {lo hi u v : ℝ} (hlo : lo ≤ u) (huv : u ≤ v) (hhi : v ≤ hi) :
    ({y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v}).Nonempty :=
  ⟨⟨u, hlo, huv.trans hhi⟩, le_rfl, huv⟩

private lemma iccSub_isClosed {lo hi u v : ℝ} :
    IsClosed {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v} :=
  isClosed_Icc.preimage continuous_subtype_val

private lemma infDist_iccSub_of_le {lo hi u v : ℝ} (hlo : lo ≤ u) (huv : u ≤ v) (hhi : v ≤ hi)
    {x : Set.Icc lo hi} (hx : (x : ℝ) ≤ u) :
    Metric.infDist x {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v} = u - (x : ℝ) := by
  have hne : ({y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v}).Nonempty :=
    iccSub_nonempty hlo huv hhi
  refine le_antisymm ?_ ((Metric.le_infDist hne).mpr fun z hz ↦ ?_)
  · calc Metric.infDist x {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v}
        ≤ dist x ⟨u, hlo, huv.trans hhi⟩ := Metric.infDist_le_dist_of_mem ⟨le_rfl, huv⟩
      _ = u - (x : ℝ) := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
          ring
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hz.1])]
    linarith [hz.1]

private lemma infDist_iccSub_of_lt {lo hi u v : ℝ} (hlo : lo ≤ u) (huv : u ≤ v) (hhi : v ≤ hi)
    {x : Set.Icc lo hi} (hx : (x : ℝ) < u) :
    Metric.infDist x {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v} = u - (x : ℝ) :=
  infDist_iccSub_of_le hlo huv hhi hx.le

private lemma infDist_iccSub_of_gt {lo hi u v : ℝ} (hlo : lo ≤ u) (huv : u ≤ v) (hhi : v ≤ hi)
    {x : Set.Icc lo hi} (hx : v < (x : ℝ)) :
    Metric.infDist x {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v} = (x : ℝ) - v := by
  have hne : ({y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v}).Nonempty :=
    iccSub_nonempty hlo huv hhi
  refine le_antisymm ?_ ((Metric.le_infDist hne).mpr fun z hz ↦ ?_)
  · calc Metric.infDist x {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u v}
        ≤ dist x ⟨v, hlo.trans huv, hhi⟩ := Metric.infDist_le_dist_of_mem ⟨huv, le_rfl⟩
      _ = (x : ℝ) - v := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hz.2])]
    linarith [hz.2]

private lemma dist_proj_icc_le {lo hi u₁ v₁ u₂ v₂ : ℝ} (hlo₂ : lo ≤ u₂) (huv₂ : u₂ ≤ v₂)
    (hhi₂ : v₂ ≤ hi) {z : Set.Icc lo hi} (hz : (z : ℝ) ∈ Set.Icc u₁ v₁) :
    ∃ w ∈ ({y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u₂ v₂}),
      dist z w ≤ max |u₁ - u₂| |v₁ - v₂| := by
  set r : ℝ := min v₂ (max u₂ (z : ℝ))
  have hr_lo : u₂ ≤ r := le_min huv₂ (le_max_left _ _)
  have hr_hi : r ≤ v₂ := min_le_left _ _
  refine ⟨⟨r, hlo₂.trans hr_lo, hr_hi.trans hhi₂⟩, ⟨hr_lo, hr_hi⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  dsimp [r]
  rcases le_total u₂ (z : ℝ) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total (z : ℝ) v₂ with h2 | h2
    · rw [min_eq_right h2, sub_self, abs_zero]
      exact le_max_of_le_left (abs_nonneg _)
    · rw [min_eq_left h2, abs_of_nonneg (sub_nonneg.mpr h2)]
      refine le_max_of_le_right ?_
      rw [abs_of_nonneg (by linarith [hz.2])]
      linarith [hz.2]
  · rw [max_eq_left h1, min_eq_right huv₂, abs_of_nonpos (sub_nonpos.mpr h1)]
    refine le_max_of_le_left ?_
    rw [abs_of_nonpos (by linarith [hz.1])]
    linarith [hz.1]

private lemma hausdorffDist_iccSub_le {lo hi u₁ v₁ u₂ v₂ : ℝ}
    (hlo₁ : lo ≤ u₁) (huv₁ : u₁ ≤ v₁) (hhi₁ : v₁ ≤ hi)
    (hlo₂ : lo ≤ u₂) (huv₂ : u₂ ≤ v₂) (hhi₂ : v₂ ≤ hi) :
    Metric.hausdorffDist
        {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u₁ v₁}
        {y : Set.Icc lo hi | (y : ℝ) ∈ Set.Icc u₂ v₂} ≤
      max |u₁ - u₂| |v₁ - v₂| := by
  refine Metric.hausdorffDist_le_of_mem_dist (le_max_of_le_left (abs_nonneg _))
    (fun z hz ↦ dist_proj_icc_le hlo₂ huv₂ hhi₂ hz) fun w hw ↦ ?_
  rcases dist_proj_icc_le hlo₁ huv₁ hhi₁ hw with ⟨z, hz, hdist⟩
  rw [abs_sub_comm u₂ u₁, abs_sub_comm v₂ v₁] at hdist
  exact ⟨z, hz, by simpa only [dist_comm w z] using hdist⟩

/-! ### Part A: Example 1 (`main.tex:189–208`) -/

/-- Ambient metric space $X = [-8/9, 8/9] \subseteq \mathbb{R}$ for Example 1. -/
noncomputable abbrev Example1Space := Set.Icc (-8 / 9 : ℝ) (8 / 9)

/-- Multivalued quadratic interval operator $T_1(x) = [-x^2, x^2]$ on $[-8/9, 8/9]$. -/
noncomputable def example1Op (x : Example1Space) : Set Example1Space :=
  {y | (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2)}

/-- Membership characterization for `example1Op`. -/
@[simp, grind =]
lemma mem_example1Op_iff {x y : Example1Space} :
    y ∈ example1Op x ↔ (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2) := Iff.rfl

private lemma example1_sq_le {x : ℝ} (hx : x ∈ Set.Icc (-8 / 9 : ℝ) (8 / 9)) :
    x ^ 2 ≤ 8 / 9 := by
  nlinarith [hx.1, hx.2]

/-- Every value $T_1(x) = [-x^2, x^2]$ is nonempty and closed in $[-8/9, 8/9]$. -/
theorem example1Op_nonempty_isClosed :
    ∀ x : Example1Space, (example1Op x).Nonempty ∧ IsClosed (example1Op x) := by
  intro x
  refine ⟨iccSub_nonempty ?_ ?_ (example1_sq_le x.2), iccSub_isClosed⟩
  · linarith [example1_sq_le x.2]
  · linarith [sq_nonneg (x : ℝ)]

/-- Fixed-point locus of $T_1$: $\mathrm{Fix}(T_1) = \{0\}$. -/
theorem example1Op_fixedPoints_eq :
    Function.multivaluedFixedPoints example1Op = {⟨0, by norm_num⟩} := by
  ext x
  rw [Function.mem_multivaluedFixedPoints,
    mem_example1Op_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hx1 : -8 / 9 ≤ (x : ℝ) := x.2.1
    have hx2 : (x : ℝ) ≤ 8 / 9 := x.2.2
    nlinarith
  · intro hx
    simp [hx]

/-- Strict fixed-point locus of $T_1$: $\mathrm{SFix}(T_1) = \{0\}$. -/
theorem example1Op_strictFixedPoints_eq :
    Function.strictMultivaluedFixedPoints example1Op = {⟨0, by norm_num⟩} := by
  ext x
  rw [Function.mem_strictMultivaluedFixedPoints, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hmem : x ∈ Function.multivaluedFixedPoints example1Op :=
      Function.IsStrictMultivaluedFixedPt.isMultivaluedFixedPt hx
    rwa [example1Op_fixedPoints_eq, Set.mem_singleton_iff] at hmem
  · intro hx
    subst hx
    ext y
    rw [mem_example1Op_iff, Set.mem_Icc, Set.mem_singleton_iff, Subtype.ext_iff]
    dsimp only
    norm_num
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Exact formula for the $n$-fold set-valued iterate of $T_1$ ($n \ge 1$):
$T_1^n(x) = [-x^{2^n}, x^{2^n}]$. -/
theorem example1Op_setValuedIter_eq (n : ℕ) (hn : 1 ≤ n) (x : Example1Space) :
    Function.setValuedIter example1Op n x =
      {y : Example1Space | (y : ℝ) ∈ Set.Icc (-((x : ℝ) ^ (2 ^ n))) ((x : ℝ) ^ (2 ^ n))} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    rw [Nat.add_zero, pow_one, Function.setValuedIter_one]
    rfl
  | succ m ih =>
    have hm : 1 ≤ 1 + m := by omega
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.setValuedIter_succ, ih hm]
    have hx_abs : |(x : ℝ)| ≤ 8 / 9 := abs_le.mpr ⟨by linarith [x.2.1], x.2.2⟩
    have hpow_nonneg : 0 ≤ (x : ℝ) ^ (2 ^ (1 + m)) := by
      have heven : Even (2 ^ (1 + m)) := even_two.pow_of_ne_zero (by omega)
      exact heven.pow_nonneg (x : ℝ)
    have hpow_le : (x : ℝ) ^ (2 ^ (1 + m)) ≤ 8 / 9 := by
      calc (x : ℝ) ^ (2 ^ (1 + m))
          ≤ |(x : ℝ) ^ (2 ^ (1 + m))| := le_abs_self _
        _ = |(x : ℝ)| ^ (2 ^ (1 + m)) := abs_pow _ _
        _ ≤ (8 / 9 : ℝ) ^ (2 ^ (1 + m)) := pow_le_pow_left₀ (abs_nonneg _) hx_abs _
        _ ≤ (8 / 9 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
            Nat.one_le_two_pow
        _ = 8 / 9 := pow_one _
    have hpow_sq : ((x : ℝ) ^ (2 ^ (1 + m))) ^ 2 = (x : ℝ) ^ (2 ^ (1 + m + 1)) := by
      rw [← pow_mul, ← pow_succ]
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_example1Op_iff]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, hz1, hz2⟩
      have hysq : (y : ℝ) ^ 2 ≤ ((x : ℝ) ^ (2 ^ (1 + m))) ^ 2 := by nlinarith
      rw [hpow_sq] at hysq
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hz1, hz2⟩
      let y : Example1Space := ⟨(x : ℝ) ^ (2 ^ (1 + m)), by linarith, hpow_le⟩
      refine ⟨y, ⟨by dsimp [y]; linarith, le_rfl⟩, ?_, ?_⟩
      · dsimp [y]; rw [hpow_sq]; exact hz1
      · dsimp [y]; rw [hpow_sq]; exact hz2

/-- Convergence of the set-valued iterates $T_1^n(x) \xrightarrow{H} \{0\}$ on $[-8/9, 8/9]$. -/
theorem example1Op_tendsto_setValuedIter (x : Example1Space) :
    Filter.Tendsto
      (fun n ↦ Metric.hausdorffEDist (Function.setValuedIter example1Op n x) {⟨0, by norm_num⟩})
      Filter.atTop (nhds 0) := by
  have hx_abs : |(x : ℝ)| ≤ 8 / 9 := abs_le.mpr ⟨by linarith [x.2.1], x.2.2⟩
  have hbound : ∀ᶠ n in Filter.atTop,
      Metric.hausdorffEDist (Function.setValuedIter example1Op n x) {⟨0, by norm_num⟩} ≤
        ENNReal.ofReal ((8 / 9 : ℝ) ^ (2 ^ n)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hne : (Function.setValuedIter example1Op n x).Nonempty :=
      Function.setValuedIter_nonempty (fun y ↦ (example1Op_nonempty_isClosed y).1) n x
    refine (Metric.hausdorffEDist_singleton_right_le_iff hne).mpr fun y hy ↦ ?_
    rw [example1Op_setValuedIter_eq n hn x] at hy
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy_abs : |(y : ℝ)| ≤ (x : ℝ) ^ (2 ^ n) := abs_le.mpr hy
    calc |(y : ℝ)|
        ≤ (x : ℝ) ^ (2 ^ n) := hy_abs
      _ ≤ |(x : ℝ) ^ (2 ^ n)| := le_abs_self _
      _ = |(x : ℝ)| ^ (2 ^ n) := abs_pow _ _
      _ ≤ (8 / 9 : ℝ) ^ (2 ^ n) := pow_le_pow_left₀ (abs_nonneg _) hx_abs _
  have hpow2 : Filter.Tendsto (fun n : ℕ ↦ 2 ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (8 / 9 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hpow2
  have henn : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((8 / 9 : ℝ) ^ (2 ^ n)))
      Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn
    (Filter.Eventually.of_forall fun _ ↦ zero_le) hbound

/-- Exact point-to-set gap $D(x, T_1(x)) = |x + x^2|$ for $x \in [-8/9, 0)$. -/
theorem example1Op_infDist_of_neg {x : Example1Space} (hx : (x : ℝ) < 0) :
    Metric.infDist x (example1Op x) = |(x : ℝ) + (x : ℝ) ^ 2| := by
  have hx1 : -8 / 9 ≤ (x : ℝ) := x.2.1
  have hlt : (x : ℝ) < -(x : ℝ) ^ 2 := by nlinarith
  have h := infDist_iccSub_of_lt (lo := -8 / 9) (hi := 8 / 9) (by linarith [example1_sq_le x.2])
    (by linarith [sq_nonneg (x : ℝ)]) (example1_sq_le x.2) hlt
  change Metric.infDist x {y : Example1Space | (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2)} = _
  rw [h, abs_of_nonpos (by linarith)]
  ring

/-- Exact point-to-set gap $D(x, T_1(x)) = |x - x^2|$ for $x \in [0, 8/9]$. -/
theorem example1Op_infDist_of_nonneg {x : Example1Space} (hx : 0 ≤ (x : ℝ)) :
    Metric.infDist x (example1Op x) = |(x : ℝ) - (x : ℝ) ^ 2| := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · have hx0' : x = ⟨0, by norm_num⟩ := Subtype.ext hx0.symm
    subst hx0'
    rw [Metric.infDist_zero_of_mem] <;> simp [example1Op]
  · have hx2 : (x : ℝ) ≤ 8 / 9 := x.2.2
    have hgt : (x : ℝ) ^ 2 < (x : ℝ) := by nlinarith
    have h := infDist_iccSub_of_gt (lo := -8 / 9) (hi := 8 / 9) (u := -(x : ℝ) ^ 2)
      (v := (x : ℝ) ^ 2) (by linarith [example1_sq_le x.2])
      (by linarith [sq_nonneg (x : ℝ)]) (example1_sq_le x.2) hgt
    change Metric.infDist x {y : Example1Space | (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2)} = _
    rw [h, abs_of_nonneg (by linarith)]

/-- Retraction–displacement inequality for $T_1$ on $[-8/9, 8/9]$ (`main.tex:195–202`). -/
theorem example1Op_retraction_displacement {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : α + β + γ < 1) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Example1Space,
      dist x ⟨0, by norm_num⟩ ≤
        (1 + γ) / ((1 - α - β) * ξ) * Metric.infDist x (example1Op x) := by
  refine ⟨1 / 9, ⟨by norm_num, by norm_num⟩, fun x ↦ ?_⟩
  have h1ab : 0 < 1 - α - β := by linarith
  have hratio : 1 ≤ (1 + γ) / (1 - α - β) := (one_le_div h1ab).mpr (by linarith)
  have hgap : (1 / 9 : ℝ) * dist x ⟨0, by norm_num⟩ ≤ Metric.infDist x (example1Op x) := by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero]
    rcases lt_or_ge (x : ℝ) 0 with hx | hx
    · rw [example1Op_infDist_of_neg hx, abs_of_neg hx, abs_of_nonpos (by nlinarith [x.2.1])]
      nlinarith [x.2.1]
    · rw [example1Op_infDist_of_nonneg hx, abs_of_nonneg hx, abs_of_nonneg (by nlinarith [x.2.2])]
      nlinarith [x.2.2]
  have hstep : dist x ⟨0, by norm_num⟩ ≤ (1 / (1 / 9 : ℝ)) * Metric.infDist x (example1Op x) := by
    linarith
  have heq : (1 + γ) / ((1 - α - β) * (1 / 9 : ℝ)) = ((1 + γ) / (1 - α - β)) / (1 / 9 : ℝ) := by
    field_simp [h1ab.ne']
  have hconst : 1 / (1 / 9 : ℝ) ≤ (1 + γ) / ((1 - α - β) * (1 / 9)) := by
    rw [heq]
    exact div_le_div_of_nonneg_right hratio (by norm_num : (0 : ℝ) ≤ 1 / 9)
  exact hstep.trans (mul_le_mul_of_nonneg_right hconst Metric.infDist_nonneg)

/-- Sharp domain repair for Example 1: on $[-5/9, 5/9]$, the quadratic operator $T(x) = [-x^2, x^2]$
satisfies the multivalued Ćirić contraction condition with $(\alpha, \beta, \gamma) =
(3/4, 1/10, 1/10)$. -/
theorem example1Op_restricted_isCiric :
    Metric.IsMultivaluedCiricWith (3 / 4) (1 / 10) (1 / 10) Metric.ciricSqWitnessMap :=
  Metric.isMultivaluedCiricWith_ciricSqWitnessMap

/-! ### Part B: Example 2 (`main.tex:328–359`) -/

/-- Ambient metric space $X = [1/4, 4] \subseteq \mathbb{R}$ for Examples 2 and 3. -/
noncomputable abbrev Example2Space := Set.Icc (1 / 4 : ℝ) 4

private noncomputable def ex2Right (x : ℝ) : ℝ :=
  if x < 1 then 1 / Real.sqrt x else Real.sqrt x

private lemma ex2Right_of_lt {x : ℝ} (hx : x < 1) : ex2Right x = 1 / Real.sqrt x := by
  simp [ex2Right, hx]

private lemma ex2Right_of_ge {x : ℝ} (hx : 1 ≤ x) : ex2Right x = Real.sqrt x := by
  simp [ex2Right, not_lt.mpr hx]

private lemma ex2Right_one : ex2Right 1 = 1 := by simp [ex2Right]

private lemma one_le_ex2Right {x : ℝ} (hx : x ∈ Example2Space) : 1 ≤ ex2Right x := by
  rcases lt_or_ge x 1 with hlt | hge
  · rw [ex2Right_of_lt hlt]
    have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith [hx.1])
    have hlt1 : Real.sqrt x < 1 := by simpa using Real.sqrt_lt_sqrt (by linarith [hx.1]) hlt
    exact (one_le_div hpos).mpr hlt1.le
  · rw [ex2Right_of_ge hge]
    simpa using Real.sqrt_le_sqrt hge

private lemma ex2Right_le_two {x : ℝ} (hx : x ∈ Example2Space) : ex2Right x ≤ 2 := by
  rcases lt_or_ge x 1 with hlt | hge
  · rw [ex2Right_of_lt hlt]
    have hge_half : (1 / 2 : ℝ) ≤ Real.sqrt x := by
      have h : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [ex2Right_of_ge hge]
    have h : Real.sqrt x ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hx.2
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h

private lemma ex2Right_le_four {x : ℝ} (hx : x ∈ Example2Space) : ex2Right x ≤ 4 :=
  (ex2Right_le_two hx).trans (by norm_num)

/-- Piecewise square-root interval operator $T_2$ on $[1/4, 4]$ (`main.tex:330–337`). -/
noncomputable def example2Op (x : Example2Space) : Set Example2Space :=
  {y | (y : ℝ) ∈ Set.Icc 1 (if (x : ℝ) < 1 then 1 / Real.sqrt (x : ℝ) else Real.sqrt (x : ℝ))}

private lemma example2Op_eq_ex2Right (x : Example2Space) :
    example2Op x = {y : Example2Space | (y : ℝ) ∈ Set.Icc 1 (ex2Right (x : ℝ))} := rfl

/-- Membership characterization for `example2Op`. -/
@[simp, grind =]
lemma mem_example2Op_iff {x y : Example2Space} :
    y ∈ example2Op x ↔
      (y : ℝ) ∈ Set.Icc 1 (if (x : ℝ) < 1 then 1 / Real.sqrt (x : ℝ) else Real.sqrt (x : ℝ)) :=
  Iff.rfl

/-- Every value $T_2(x)$ is nonempty and closed in $[1/4, 4]$. -/
theorem example2Op_nonempty_isClosed :
    ∀ x : Example2Space, (example2Op x).Nonempty ∧ IsClosed (example2Op x) := by
  intro x
  rw [example2Op_eq_ex2Right]
  exact ⟨iccSub_nonempty (by norm_num) (one_le_ex2Right x.2) (ex2Right_le_four x.2),
    iccSub_isClosed⟩

/-- Fixed-point locus of $T_2$: $\mathrm{Fix}(T_2) = \{1\}$. -/
theorem example2Op_fixedPoints_eq :
    Function.multivaluedFixedPoints example2Op = {⟨1, by norm_num⟩} := by
  ext x
  rw [Function.mem_multivaluedFixedPoints,
    example2Op_eq_ex2Right, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
  constructor
  · rintro ⟨hx1, hx2⟩
    rw [ex2Right_of_ge hx1] at hx2
    have hsq : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt (by linarith)
    nlinarith
  · intro hx
    simp [hx, ex2Right_one]

/-- Strict fixed-point locus of $T_2$: $\mathrm{SFix}(T_2) = \{1\}$. -/
theorem example2Op_strictFixedPoints_eq :
    Function.strictMultivaluedFixedPoints example2Op = {⟨1, by norm_num⟩} := by
  ext x
  rw [Function.mem_strictMultivaluedFixedPoints, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hmem : x ∈ Function.multivaluedFixedPoints example2Op :=
      Function.IsStrictMultivaluedFixedPt.isMultivaluedFixedPt hx
    rwa [example2Op_fixedPoints_eq, Set.mem_singleton_iff] at hmem
  · intro hx
    subst hx
    ext y
    rw [example2Op_eq_ex2Right, Set.mem_ofPred_eq, ex2Right_one, Set.mem_Icc,
      Set.mem_singleton_iff, Subtype.ext_iff]
    dsimp only
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- $T_2$ does not satisfy the multivalued Ćirić contraction condition on $[1/4, 4]$
(evaluated at $x = 1/4$, $y = 1$, forcing $\alpha + \beta \ge 4/3 > 1$). -/
theorem example2Op_not_ciric :
    ¬ ∃ α β γ : ℝ, Metric.IsMultivaluedCiricWith α β γ example2Op := by
  rintro ⟨α, β, γ, hT⟩
  let x : Example2Space := ⟨1 / 4, by norm_num⟩
  let y : Example2Space := ⟨1, by norm_num⟩
  let z : Example2Space := ⟨2, by norm_num⟩
  have hy_eq : example2Op y = {y} := by
    have hy_sfix : y ∈ Function.strictMultivaluedFixedPoints example2Op := by
      rw [example2Op_strictFixedPoints_eq]; exact Set.mem_singleton y
    exact Function.isStrictMultivaluedFixedPt_iff.mp hy_sfix
  have hz_mem : z ∈ example2Op x := by
    rw [example2Op_eq_ex2Right, Set.mem_ofPred_eq, ex2Right_of_lt (by norm_num)]
    dsimp [x, z]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hfin : Metric.hausdorffEDist (example2Op x) (example2Op y) ≠ ⊤ :=
    hT.hausdorffEDist_ne_top x y
  have hDxy : Metric.infDist x (example2Op y) = 3 / 4 := by
    rw [hy_eq, Metric.infDist_singleton, Subtype.dist_eq, Real.dist_eq]
    dsimp [x, y]; norm_num
  have hDyx : Metric.infDist y (example2Op x) = 0 := by
    refine Metric.infDist_zero_of_mem ?_
    rw [example2Op_eq_ex2Right]
    exact ⟨le_rfl, one_le_ex2Right x.2⟩
  have hH : 1 ≤ Metric.hausdorffDist (example2Op x) (example2Op y) := by
    calc (1 : ℝ)
        = dist z y := by rw [Subtype.dist_eq, Real.dist_eq]; dsimp [z, y]; norm_num
      _ = Metric.infDist z (example2Op y) := by rw [hy_eq, Metric.infDist_singleton]
      _ ≤ Metric.hausdorffDist (example2Op x) (example2Op y) :=
          Metric.infDist_le_hausdorffDist_of_mem hz_mem hfin
  have hc := hT.hausdorffDist_le x y
  have hd : dist x y = 3 / 4 := by
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp [x, y]; norm_num
  rw [hd, hDxy, hDyx] at hc
  linarith [hT.alpha_nonneg, hT.beta_nonneg, hT.gamma_nonneg, hT.sum_lt_one]

/-- Admissible perturbation map $G_2(x, y) = \frac{3}{4} x + \frac{1}{4} y$ on $[1/4, 4]$. -/
noncomputable def example2PerturbMap (x y : Example2Space) : Example2Space :=
  ⟨(3 / 4 : ℝ) * (x : ℝ) + (1 / 4 : ℝ) * (y : ℝ), by
    have hmem : (3 / 4 : ℝ) • (x : ℝ) + (1 / 4 : ℝ) • (y : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 4 :=
      (convex_Icc (1 / 4 : ℝ) 4) x.2 y.2 (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_eq_mul] using hmem⟩

/-- Coercion of `example2PerturbMap` to `ℝ`. -/
@[simp, grind =]
lemma coe_example2PerturbMap (x y : Example2Space) :
    (example2PerturbMap x y : ℝ) = (3 / 4 : ℝ) * (x : ℝ) + (1 / 4 : ℝ) * (y : ℝ) := rfl

/-- $G_2$ is an admissible perturbation map on $[1/4, 4]$. -/
theorem example2PerturbMap_isAdmissible :
    Function.IsAdmissiblePerturbMap example2PerturbMap := by
  have h := (convex_Icc (1 / 4 : ℝ) 4).isAdmissiblePerturbMap_affine
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  convert h using 2
  ext x
  simp only [smul_eq_mul]
  norm_num

/-! ### Part C Setup and Shared Takahashi/Affine Analysis for Examples 2 and 3 -/

/-- Canonical affine Takahashi convex structure on $X = [1/4, 4]$ for Example 3. -/
noncomputable def example3Takahashi : Metric.TakahashiConvexStructure Example2Space :=
  Metric.TakahashiConvexStructure.ofConvex (convex_Icc (1 / 4 : ℝ) 4)

private def ex3Weight {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1) : unitInterval :=
  ⟨lam, by linarith [hlam.1], hlam.2.le⟩

private noncomputable def ex3Left (lam x : ℝ) : ℝ := lam * x + (1 - lam)

private noncomputable def ex3Right (lam x : ℝ) : ℝ := lam * x + (1 - lam) * ex2Right x

private lemma ex3_endpoints_bounds {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {x : ℝ} (hx : x ∈ Example2Space) :
    1 / 4 ≤ ex3Left lam x ∧ ex3Left lam x ≤ ex3Right lam x ∧ ex3Right lam x ≤ 4 := by
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hr1 : 1 ≤ ex2Right x := one_le_ex2Right hx
  have hr4 : ex2Right x ≤ 4 := ex2Right_le_four hx
  refine ⟨?_, ?_, ?_⟩
  · dsimp [ex3Left]; nlinarith [hx.1]
  · dsimp [ex3Left, ex3Right]; nlinarith
  · dsimp [ex3Right]; nlinarith [hx.2]

private lemma ex3Perturb_eq_ex3Endpoints {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (x : Example2Space) :
    Function.admissiblePerturb
        (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x =
      {z : Example2Space | (z : ℝ) ∈ Set.Icc (ex3Left lam (x : ℝ)) (ex3Right lam (x : ℝ))} := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  ext z
  rw [Function.mem_admissiblePerturb_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [example2Op_eq_ex2Right] at hy
    have hval : (example3Takahashi.combo x y (ex3Weight hlam) : ℝ) =
        lam * (x : ℝ) + (1 - lam) * (y : ℝ) := rfl
    rw [hval]
    dsimp [ex3Left, ex3Right]
    refine ⟨?_, ?_⟩ <;> nlinarith [hy.1, hy.2]
  · rintro ⟨hz1, hz2⟩
    set u : ℝ := ((z : ℝ) - lam * (x : ℝ)) / (1 - lam)
    have hu1 : 1 ≤ u := (le_div_iff₀ h1lam).mpr (by dsimp [ex3Left] at hz1; linarith)
    have hu2 : u ≤ ex2Right (x : ℝ) :=
      (div_le_iff₀ h1lam).mpr (by dsimp [ex3Right] at hz2; linarith)
    let y : Example2Space := ⟨u, by linarith, hu2.trans (ex2Right_le_four x.2)⟩
    refine ⟨y, ?_, Subtype.ext ?_⟩
    · rw [example2Op_eq_ex2Right]; exact ⟨hu1, hu2⟩
    · have hval : (example3Takahashi.combo x y (ex3Weight hlam) : ℝ) =
          lam * (x : ℝ) + (1 - lam) * u := rfl
      rw [hval]
      dsimp [u]
      field_simp [h1lam.ne']
      ring

private lemma example2PerturbMap_eq_ex3Combo :
    example2PerturbMap =
      fun a b ↦ example3Takahashi.combo a b ⟨3 / 4, by norm_num, by norm_num⟩ := by
  ext a b
  change (3 / 4 : ℝ) * (a : ℝ) + (1 / 4 : ℝ) * (b : ℝ) =
    (3 / 4 : ℝ) • (a : ℝ) + (1 - (3 / 4 : ℝ)) • (b : ℝ)
  simp only [smul_eq_mul]
  norm_num

/-- Explicit interval formula for the Takahashi admissible perturbation $T_W(x)$ in Example 3
(`main.tex:808–814`). -/
theorem example3Perturb_eq {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1) (x : Example2Space) :
    Function.admissiblePerturb
        (fun a b ↦ example3Takahashi.combo a b ⟨lam, by linarith [hlam.1], hlam.2.le⟩)
        example2Op x =
      {z : Example2Space | (z : ℝ) ∈ Set.Icc (lam * (x : ℝ) + (1 - lam))
        (if (x : ℝ) < 1 then lam * (x : ℝ) + (1 - lam) * (1 / Real.sqrt (x : ℝ))
         else lam * (x : ℝ) + (1 - lam) * Real.sqrt (x : ℝ))} := by
  change Function.admissiblePerturb
      (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x = _
  rw [ex3Perturb_eq_ex3Endpoints hlam x]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, ex3Left, ex3Right, ex2Right]
  split_ifs <;> rfl

/-- Explicit interval formula for the admissible perturbation $T_G(x)$ in Example 2
(`main.tex:340–346`). -/
theorem example2Perturb_eq (x : Example2Space) :
    Function.admissiblePerturb example2PerturbMap example2Op x =
      {z : Example2Space | (z : ℝ) ∈ Set.Icc ((3 / 4 : ℝ) * (x : ℝ) + 1 / 4)
        (if (x : ℝ) < 1 then (3 / 4 : ℝ) * (x : ℝ) + 1 / 4 * (1 / Real.sqrt (x : ℝ))
         else (3 / 4 : ℝ) * (x : ℝ) + 1 / 4 * Real.sqrt (x : ℝ))} := by
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2) 1 := by norm_num
  rw [example2PerturbMap_eq_ex3Combo, example3Perturb_eq h34 x]
  norm_num

private lemma inv_sqrt_sub_inv_sqrt_le {c x y : ℝ} (hc : 0 < c) (hcx : c ≤ x) (hxy : x ≤ y)
    {M : ℝ} (hM : 0 < M) (hprod : M ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) :
    0 ≤ 1 / Real.sqrt x - 1 / Real.sqrt y ∧
      1 / Real.sqrt x - 1 / Real.sqrt y ≤ (1 / M) * (y - x) := by
  have hx0 : 0 < x := hc.trans_le hcx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hdiff_sq : (Real.sqrt y - Real.sqrt x) * (Real.sqrt x + Real.sqrt y) = y - x := by
    have h1 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    nlinarith
  have hpos_prod : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by positivity
  have hid : 1 / Real.sqrt x - 1 / Real.sqrt y =
      (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have h1 : 1 / Real.sqrt x - 1 / Real.sqrt y =
        (Real.sqrt y - Real.sqrt x) / (Real.sqrt x * Real.sqrt y) := by
      field_simp [hsx.ne', hsy.ne']
    rw [h1, ← hdiff_sq]
    field_simp [hsx.ne', hsy.ne', (add_pos hsx hsy).ne']
  rw [hid]
  refine ⟨div_nonneg (sub_nonneg.mpr hxy) hpos_prod.le, ?_⟩
  rw [div_le_iff₀ hpos_prod]
  calc y - x
      = (1 / M) * M * (y - x) := by field_simp [hM.ne']
    _ ≤ (1 / M) * (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) * (y - x) := by
        gcongr
    _ = (1 / M) * (y - x) * (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by ring

private lemma ex3Right_lipschitz_lower_of_prod {lam : ℝ} (hlam1 : lam ≤ 1)
    {c x y : ℝ} (hc : 0 < c) (hcx : c ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    {M : ℝ} (hM : 0 < M) (hprod : M ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) :
    |ex3Right lam y - ex3Right lam x| ≤ max lam ((1 - lam) / M - lam) * |y - x| := by
  have hinv := inv_sqrt_sub_inv_sqrt_le hc hcx hxy hM hprod
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hdiff : ex3Right lam y - ex3Right lam x =
      lam * (y - x) - (1 - lam) * (1 / Real.sqrt x - 1 / Real.sqrt y) := by
    rcases eq_or_lt_of_le hy1 with rfl | hylt
    · rcases eq_or_lt_of_le hxy with rfl | hxlt
      · simp
      · rw [ex3Right, ex3Right, ex2Right_one, ex2Right_of_lt hxlt]
        simp only [Real.sqrt_one, div_one]
        ring
    · rw [ex3Right, ex3Right, ex2Right_of_lt hylt, ex2Right_of_lt (hxy.trans_lt hylt)]
      ring
  have hup : ex3Right lam y - ex3Right lam x ≤ max lam ((1 - lam) / M - lam) * (y - x) := by
    have h1 : ex3Right lam y - ex3Right lam x ≤ lam * (y - x) := by
      nlinarith [hinv.1, h1lam]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hxy))
  have hlo : -(max lam ((1 - lam) / M - lam) * (y - x)) ≤ ex3Right lam y - ex3Right lam x := by
    have h1 : (1 - lam) * (1 / Real.sqrt x - 1 / Real.sqrt y) ≤ ((1 - lam) / M) * (y - x) := by
      calc (1 - lam) * (1 / Real.sqrt x - 1 / Real.sqrt y)
          ≤ (1 - lam) * ((1 / M) * (y - x)) := mul_le_mul_of_nonneg_left hinv.2 h1lam
        _ = ((1 - lam) / M) * (y - x) := by ring
    have h2 : -(((1 - lam) / M - lam) * (y - x)) ≤ ex3Right lam y - ex3Right lam x := by linarith
    have h3 : ((1 - lam) / M - lam) * (y - x) ≤ max lam ((1 - lam) / M - lam) * (y - x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hxy)
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma ex3Right_lipschitz_upper {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    |ex3Right lam y - ex3Right lam x| ≤ ((1 + lam) / 2) * |y - x| := by
  have hsx : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
  have hsy : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt (hx1.trans hxy)
  have hdiff_sq : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    have h1 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    nlinarith
  have hsub0 : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)
  have hsub_le : Real.sqrt y - Real.sqrt x ≤ (1 / 2) * (y - x) := by nlinarith
  have hdiff : ex3Right lam y - ex3Right lam x =
      lam * (y - x) + (1 - lam) * (Real.sqrt y - Real.sqrt x) := by
    rw [ex3Right, ex3Right, ex2Right_of_ge (hx1.trans hxy), ex2Right_of_ge hx1]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
  refine ⟨?_, ?_⟩ <;> nlinarith [sub_nonneg.mpr hxy]

private lemma ex3Right_lipschitz_all {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (x y : Example2Space) :
    |ex3Right lam (y : ℝ) - ex3Right lam (x : ℝ)| ≤
      max (max lam (4 - 5 * lam)) ((1 + lam) / 2) * dist x y := by
  set L : ℝ := max (max lam (4 - 5 * lam)) ((1 + lam) / 2)
  have hL_lower : max lam ((1 - lam) / (1 / 4) - lam) ≤ L := by
    have heq : (1 - lam) / (1 / 4) - lam = 4 - 5 * lam := by ring
    rw [heq]
    exact le_max_left _ _
  have hL_upper : (1 + lam) / 2 ≤ L := le_max_right _ _
  have hprod_quarter : ∀ {u v : ℝ}, 1 / 4 ≤ u → u ≤ v →
      (1 / 4 : ℝ) ≤ Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by
    intro u v hu huv
    have hsu : (1 / 2 : ℝ) ≤ Real.sqrt u := by
      have h : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hsv : (1 / 2 : ℝ) ≤ Real.sqrt v := hsu.trans (Real.sqrt_le_sqrt huv)
    have hp : (1 / 4 : ℝ) ≤ Real.sqrt u * Real.sqrt v := by nlinarith
    have hs : (1 : ℝ) ≤ Real.sqrt u + Real.sqrt v := by linarith
    nlinarith
  have hordered : ∀ {u v : ℝ}, 1 / 4 ≤ u → u ≤ v → v ≤ 4 →
      |ex3Right lam v - ex3Right lam u| ≤ L * (v - u) := by
    intro u v hu huv hv
    rcases le_total v 1 with hv1 | hv1
    · have h := ex3Right_lipschitz_lower_of_prod hlam1 (by norm_num) hu huv hv1
        (by norm_num) (hprod_quarter hu huv)
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
      exact h.trans (mul_le_mul_of_nonneg_right hL_lower (sub_nonneg.mpr huv))
    · rcases le_total 1 u with hu1 | hu1
      · have h := ex3Right_lipschitz_upper hlam0 hlam1 hu1 huv
        rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
        exact h.trans (mul_le_mul_of_nonneg_right hL_upper (sub_nonneg.mpr huv))
      · have h1 := ex3Right_lipschitz_lower_of_prod hlam1 (by norm_num) hu hu1 le_rfl
          (by norm_num) (hprod_quarter hu hu1)
        rw [abs_of_nonneg (sub_nonneg.mpr hu1)] at h1
        have h1' := h1.trans (mul_le_mul_of_nonneg_right hL_lower (sub_nonneg.mpr hu1))
        have h2 := ex3Right_lipschitz_upper hlam0 hlam1 le_rfl hv1
        rw [abs_of_nonneg (sub_nonneg.mpr hv1)] at h2
        have h2' := h2.trans (mul_le_mul_of_nonneg_right hL_upper (sub_nonneg.mpr hv1))
        calc |ex3Right lam v - ex3Right lam u|
            = |(ex3Right lam v - ex3Right lam 1) + (ex3Right lam 1 - ex3Right lam u)| := by ring_nf
          _ ≤ |ex3Right lam v - ex3Right lam 1| + |ex3Right lam 1 - ex3Right lam u| :=
              abs_add_le _ _
          _ ≤ L * (v - 1) + L * (1 - u) := add_le_add h2' h1'
          _ = L * (v - u) := by ring
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [abs_sub_comm (x : ℝ) (y : ℝ), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered x.2.1 hxy y.2.2
  · rw [abs_sub_comm (ex3Right lam (y : ℝ)) (ex3Right lam (x : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered y.2.1 hyx x.2.2

private lemma ex3Perturb_hausdorffDist_le_of_lip {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {L : ℝ} (hlamL : lam ≤ L) {x y : Example2Space}
    (hright : |ex3Right lam (y : ℝ) - ex3Right lam (x : ℝ)| ≤ L * dist x y) :
    Metric.hausdorffDist
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x)
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op y) ≤
      L * dist x y := by
  rw [ex3Perturb_eq_ex3Endpoints hlam x, ex3Perturb_eq_ex3Endpoints hlam y]
  have hx := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le x.2
  have hy := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le y.2
  have hright' : |ex3Right lam (x : ℝ) - ex3Right lam (y : ℝ)| ≤ L * dist x y := by
    rwa [abs_sub_comm]
  refine (hausdorffDist_iccSub_le hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2).trans (max_le ?_ hright')
  have hleft : |ex3Left lam (x : ℝ) - ex3Left lam (y : ℝ)| = lam * dist x y := by
    rw [ex3Left, ex3Left, Subtype.dist_eq, Real.dist_eq]
    have heq : lam * (x : ℝ) + (1 - lam) - (lam * (y : ℝ) + (1 - lam)) =
        lam * ((x : ℝ) - (y : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_pos (by linarith [hlam.1])]
  rw [hleft]
  exact mul_le_mul_of_nonneg_right hlamL dist_nonneg

private lemma ex3Right_lipschitz_ge_split {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlam35 : lam ≤ 3 / 5) {x y : Example2Space} (hx : 9 / 25 ≤ (x : ℝ))
    (hy : 9 / 25 ≤ (y : ℝ)) :
    |ex3Right lam (y : ℝ) - ex3Right lam (x : ℝ)| ≤ (4 / 5 : ℝ) * dist x y := by
  have hlam0 : 0 ≤ lam := by linarith [hlam.1]
  have hlam1 : lam ≤ 1 := hlam.2.le
  have hprod : ∀ {u v : ℝ}, 9 / 25 ≤ u → u ≤ v →
      (54 / 125 : ℝ) ≤ Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by
    intro u v hu huv
    have hsu : (3 / 5 : ℝ) ≤ Real.sqrt u := by
      have h : Real.sqrt ((3 / 5 : ℝ) ^ 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsv : (3 / 5 : ℝ) ≤ Real.sqrt v := hsu.trans (Real.sqrt_le_sqrt huv)
    have hp : (9 / 25 : ℝ) ≤ Real.sqrt u * Real.sqrt v := by nlinarith
    have hs : (6 / 5 : ℝ) ≤ Real.sqrt u + Real.sqrt v := by linarith
    nlinarith
  have hlo_const : max lam ((1 - lam) / (54 / 125) - lam) ≤ 4 / 5 := by
    refine max_le (by linarith) ?_
    linarith [hlam.1]
  have hup_const : (1 + lam) / 2 ≤ 4 / 5 := by linarith
  have hordered : ∀ {u v : ℝ}, 9 / 25 ≤ u → u ≤ v → v ≤ 4 →
      |ex3Right lam v - ex3Right lam u| ≤ (4 / 5 : ℝ) * (v - u) := by
    intro u v hu huv hv
    rcases le_total v 1 with hv1 | hv1
    · have h := ex3Right_lipschitz_lower_of_prod hlam1 (by norm_num) hu huv hv1
        (by norm_num) (hprod hu huv)
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
      exact h.trans (mul_le_mul_of_nonneg_right hlo_const (sub_nonneg.mpr huv))
    · rcases le_total 1 u with hu1 | hu1
      · have h := ex3Right_lipschitz_upper hlam0 hlam1 hu1 huv
        rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
        exact h.trans (mul_le_mul_of_nonneg_right hup_const (sub_nonneg.mpr huv))
      · have h1 := ex3Right_lipschitz_lower_of_prod hlam1 (by norm_num) hu hu1 le_rfl
          (by norm_num) (hprod hu hu1)
        rw [abs_of_nonneg (sub_nonneg.mpr hu1)] at h1
        have h1' := h1.trans (mul_le_mul_of_nonneg_right hlo_const (sub_nonneg.mpr hu1))
        have h2 := ex3Right_lipschitz_upper hlam0 hlam1 le_rfl hv1
        rw [abs_of_nonneg (sub_nonneg.mpr hv1)] at h2
        have h2' := h2.trans (mul_le_mul_of_nonneg_right hup_const (sub_nonneg.mpr hv1))
        calc |ex3Right lam v - ex3Right lam u|
            = |(ex3Right lam v - ex3Right lam 1) + (ex3Right lam 1 - ex3Right lam u)| := by ring_nf
          _ ≤ |ex3Right lam v - ex3Right lam 1| + |ex3Right lam 1 - ex3Right lam u| :=
              abs_add_le _ _
          _ ≤ (4 / 5 : ℝ) * (v - 1) + (4 / 5 : ℝ) * (1 - u) := add_le_add h2' h1'
          _ = (4 / 5 : ℝ) * (v - u) := by ring
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [abs_sub_comm (x : ℝ) (y : ℝ), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered hx hxy y.2.2
  · rw [abs_sub_comm (ex3Right lam (y : ℝ)) (ex3Right lam (x : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered hy hyx x.2.2

private lemma ex3Right_glue {lam a b c E₁ E₂ : ℝ}
    (h1 : |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + E₁)
    (h2 : |ex3Right lam c - ex3Right lam b| ≤ (81 / 100 : ℝ) * (c - b) + E₂) :
    |ex3Right lam c - ex3Right lam a| ≤ (81 / 100 : ℝ) * (c - a) + (E₁ + E₂) := by
  calc |ex3Right lam c - ex3Right lam a|
      = |(ex3Right lam c - ex3Right lam b) + (ex3Right lam b - ex3Right lam a)| := by ring_nf
    _ ≤ |ex3Right lam c - ex3Right lam b| + |ex3Right lam b - ex3Right lam a| := abs_add_le _ _
    _ ≤ ((81 / 100 : ℝ) * (c - b) + E₂) + ((81 / 100 : ℝ) * (b - a) + E₁) := add_le_add h2 h1
    _ = (81 / 100 : ℝ) * (c - a) + (E₁ + E₂) := by ring

private lemma ex3Right_subint_bound {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {a b s M K E : ℝ} (ha0 : 1 / 4 ≤ a) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hsa : s ^ 2 ≤ a) (hM0 : 0 < M) (hMprod : M ≤ 2 * s ^ 3)
    (hK81 : 81 / 100 ≤ K) (hK : (1 / 2 : ℝ) / M - 1 / 2 ≤ K) (hlamK : lam ≤ K)
    (hE : (K - 81 / 100) * (b - a) ≤ E)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + E := by
  have h1 := ex3Right_lipschitz_lower_of_prod hlam.2.le (by norm_num) (ha0.trans hu) huv
    (hv.trans hb1) (M := M) hM0 (by
      have hsu : s ≤ Real.sqrt u := by
        have h : Real.sqrt (s ^ 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (hsa.trans hu)
        rwa [Real.sqrt_sq hs0] at h
      have hsv : s ≤ Real.sqrt v := hsu.trans (Real.sqrt_le_sqrt huv)
      have hp : s * s ≤ Real.sqrt u * Real.sqrt v := by nlinarith
      have hs : 2 * s ≤ Real.sqrt u + Real.sqrt v := by linarith
      nlinarith [mul_nonneg hs0 hs0])
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h1
  have hK' : max lam ((1 - lam) / M - lam) ≤ K := by
    refine max_le hlamK ?_
    have hinv : (1 - lam) / M ≤ (1 / 2 : ℝ) / M :=
      div_le_div_of_nonneg_right (by linarith [hlam.1]) hM0.le
    linarith [hlam.1]
  have h2 : |ex3Right lam v - ex3Right lam u| ≤ K * (v - u) :=
    h1.trans (mul_le_mul_of_nonneg_right hK' (sub_nonneg.mpr huv))
  have hrem : (K - 81 / 100) * (v - u) ≤ E :=
    (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hK81)).trans hE
  linarith

private lemma ex3Right_lipschitz_mid {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlam35 : lam ≤ 3 / 5) {x y : Example2Space}
    (hxlo : 9 / 25 ≤ (x : ℝ)) (hxhi : (x : ℝ) ≤ 1)
    (hylo : 9 / 25 ≤ (y : ℝ)) (hyhi : (y : ℝ) ≤ 1) :
    |ex3Right lam (y : ℝ) - ex3Right lam (x : ℝ)| ≤ (2 / 3 : ℝ) * dist x y := by
  have hprod : ∀ {u v : ℝ}, 9 / 25 ≤ u → u ≤ v →
      (54 / 125 : ℝ) ≤ Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by
    intro u v hu huv
    have hsu : (3 / 5 : ℝ) ≤ Real.sqrt u := by
      have h : Real.sqrt ((3 / 5 : ℝ) ^ 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsv : (3 / 5 : ℝ) ≤ Real.sqrt v := hsu.trans (Real.sqrt_le_sqrt huv)
    have hp : (9 / 25 : ℝ) ≤ Real.sqrt u * Real.sqrt v := by nlinarith
    have hs : (6 / 5 : ℝ) ≤ Real.sqrt u + Real.sqrt v := by linarith
    nlinarith
  have hconst : max lam ((1 - lam) / (54 / 125) - lam) ≤ 2 / 3 := by
    refine max_le (by linarith) ?_
    linarith [hlam.1]
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [abs_sub_comm (x : ℝ) (y : ℝ), abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h := ex3Right_lipschitz_lower_of_prod hlam.2.le (by norm_num) hxlo hxy hyhi
      (by norm_num) (hprod hxlo hxy)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hconst (sub_nonneg.mpr hxy))
  · rw [abs_sub_comm (ex3Right lam (y : ℝ)) (ex3Right lam (x : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h := ex3Right_lipschitz_lower_of_prod hlam.2.le (by norm_num) hylo hyx hxhi
      (by norm_num) (hprod hylo hyx)
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hconst (sub_nonneg.mpr hyx))

private lemma ex3_infDist_ge_of_le_split {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlam35 : lam ≤ 3 / 5) {x y : Example2Space} (hx : (x : ℝ) ≤ 9 / 25) :
    (33 / 200 : ℝ) ≤
      Metric.infDist x
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op y) := by
  rw [ex3Perturb_eq_ex3Endpoints hlam y]
  have hyb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le y.2
  have hlt : (x : ℝ) < ex3Left lam (y : ℝ) := by
    dsimp [ex3Left]; nlinarith [hlam.1, hlam35, y.2.1]
  rw [infDist_iccSub_of_lt hyb.1 hyb.2.1 hyb.2.2 hlt]
  dsimp [ex3Left]
  nlinarith [hlam.1, hlam35, y.2.1]

private lemma ex3Perturb_ciric_le_split {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlam35 : lam ≤ 3 / 5) {x y : Example2Space} (hx : (x : ℝ) ≤ 9 / 25)
    (hy : (y : ℝ) ≤ 9 / 25) :
    Metric.hausdorffDist
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x)
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op y) ≤
      (81 / 100 : ℝ) * dist x y +
        (9 / 100 : ℝ) * Metric.infDist x
          (Function.admissiblePerturb
            (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op y) +
        (9 / 100 : ℝ) * Metric.infDist y
          (Function.admissiblePerturb
            (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x) := by
  have hDx := ex3_infDist_ge_of_le_split hlam hlam35 (y := y) hx
  have hDy := ex3_infDist_ge_of_le_split hlam hlam35 (y := x) hy
  have hb0a : ∀ {u v : ℝ}, 100 / 400 ≤ u → u ≤ v → v ≤ 103 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 2070 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 500 / 1000) (by norm_num)
      (by norm_num) (M := 250 / 1000) (by norm_num) (by norm_num) (K := 1500 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb0b : ∀ {u v : ℝ}, 103 / 400 ≤ u → u ≤ v → v ≤ 106 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 1845 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 507 / 1000) (by norm_num)
      (by norm_num) (M := 260 / 1000) (by norm_num) (by norm_num) (K := 1425 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb1a : ∀ {u v : ℝ}, 106 / 400 ≤ u → u ≤ v → v ≤ 109 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 1608 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 514 / 1000) (by norm_num)
      (by norm_num) (M := 271 / 1000) (by norm_num) (by norm_num) (K := 1346 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb1b : ∀ {u v : ℝ}, 109 / 400 ≤ u → u ≤ v → v ≤ 112 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 1353 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 522 / 1000) (by norm_num)
      (by norm_num) (M := 284 / 1000) (by norm_num) (by norm_num) (K := 1261 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb2a : ∀ {u v : ℝ}, 112 / 400 ≤ u → u ≤ v → v ≤ 115 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 1140 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 529 / 1000) (by norm_num)
      (by norm_num) (M := 296 / 1000) (by norm_num) (by norm_num) (K := 1190 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb2b : ∀ {u v : ℝ}, 115 / 400 ≤ u → u ≤ v → v ≤ 118 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 957 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 536 / 1000) (by norm_num)
      (by norm_num) (M := 307 / 1000) (by norm_num) (by norm_num) (K := 1129 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb3 : ∀ {u v : ℝ}, 118 / 400 ≤ u → u ≤ v → v ≤ 124 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 1518 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 543 / 1000) (by norm_num)
      (by norm_num) (M := 320 / 1000) (by norm_num) (by norm_num) (K := 1063 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb4 : ∀ {u v : ℝ}, 124 / 400 ≤ u → u ≤ v → v ≤ 131 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 1036 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 556 / 1000) (by norm_num)
      (by norm_num) (M := 343 / 1000) (by norm_num) (by norm_num) (K := 958 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb5 : ∀ {u v : ℝ}, 131 / 400 ≤ u → u ≤ v → v ≤ 138 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 189 / 400000 :=
    ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 572 / 1000) (by norm_num)
      (by norm_num) (M := 374 / 1000) (by norm_num) (by norm_num) (K := 837 / 1000)
      (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num)
  have hb6 : ∀ {u v : ℝ}, 138 / 400 ≤ u → u ≤ v → v ≤ 144 / 400 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) := by
    intro u v hu huv hv
    have h := ex3Right_subint_bound hlam (by norm_num) (by norm_num) (s := 587 / 1000) (by norm_num)
      (by norm_num) (M := 404 / 1000) (by norm_num) (by norm_num) (K := 81 / 100)
      (E := 0) (by norm_num) (by norm_num) (by linarith [hlam35]) (by norm_num) hu huv hv
    linarith
  have hall_ord : ∀ {u v : ℝ}, 1 / 4 ≤ u → u ≤ v → v ≤ 9 / 25 →
      |ex3Right lam v - ex3Right lam u| ≤ (81 / 100 : ℝ) * (v - u) + 11716 / 400000 := by
    intro u v hu huv hv
    have hu' : (100 / 400 : ℝ) ≤ u := by linarith
    have hv' : v ≤ (144 / 400 : ℝ) := by linarith
    have h01 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 106 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 3915 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (103 / 400) with hb' | hb'
      · exact (hb0a ha hab hb').trans (by norm_num)
      · rcases le_total (103 / 400) a with ha' | ha'
        · exact (hb0b ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (hb0a ha ha' le_rfl)
          (hb0b le_rfl hb' hb)).trans (by norm_num)
    have h02 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 109 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 5523 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (106 / 400) with hb' | hb'
      · exact (h01 ha hab hb').trans (by norm_num)
      · rcases le_total (106 / 400) a with ha' | ha'
        · exact (hb1a ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (h01 ha ha' le_rfl) (hb1a le_rfl hb' hb)).trans (by norm_num)
    have h03 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 112 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 6876 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (109 / 400) with hb' | hb'
      · exact (h02 ha hab hb').trans (by norm_num)
      · rcases le_total (109 / 400) a with ha' | ha'
        · exact (hb1b ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (h02 ha ha' le_rfl) (hb1b le_rfl hb' hb)).trans (by norm_num)
    have h04 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 115 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 8016 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (112 / 400) with hb' | hb'
      · exact (h03 ha hab hb').trans (by norm_num)
      · rcases le_total (112 / 400) a with ha' | ha'
        · exact (hb2a ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (h03 ha ha' le_rfl) (hb2a le_rfl hb' hb)).trans (by norm_num)
    have h05 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 118 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 8973 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (115 / 400) with hb' | hb'
      · exact (h04 ha hab hb').trans (by norm_num)
      · rcases le_total (115 / 400) a with ha' | ha'
        · exact (hb2b ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (h04 ha ha' le_rfl) (hb2b le_rfl hb' hb)).trans (by norm_num)
    have h06 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 124 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 10491 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (118 / 400) with hb' | hb'
      · exact (h05 ha hab hb').trans (by norm_num)
      · rcases le_total (118 / 400) a with ha' | ha'
        · exact (hb3 ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (h05 ha ha' le_rfl) (hb3 le_rfl hb' hb)).trans (by norm_num)
    have h07 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 131 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 11527 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (124 / 400) with hb' | hb'
      · exact (h06 ha hab hb').trans (by norm_num)
      · rcases le_total (124 / 400) a with ha' | ha'
        · exact (hb4 ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (h06 ha ha' le_rfl) (hb4 le_rfl hb' hb)).trans (by norm_num)
    have h08 : ∀ {a b : ℝ}, 100 / 400 ≤ a → a ≤ b → b ≤ 138 / 400 →
        |ex3Right lam b - ex3Right lam a| ≤ (81 / 100 : ℝ) * (b - a) + 11716 / 400000 := by
      intro a b ha hab hb
      rcases le_total b (131 / 400) with hb' | hb'
      · exact (h07 ha hab hb').trans (by norm_num)
      · rcases le_total (131 / 400) a with ha' | ha'
        · exact (hb5 ha' hab hb).trans (by norm_num)
        · exact (ex3Right_glue (h07 ha ha' le_rfl) (hb5 le_rfl hb' hb)).trans (by norm_num)
    rcases le_total v (138 / 400) with hv'' | hv''
    · exact h08 hu' huv hv''
    · rcases le_total (138 / 400) u with hu'' | hu''
      · exact (hb6 hu'' huv hv').trans (by linarith)
      · have hzero : |ex3Right lam v - ex3Right lam (138 / 400)| ≤
            (81 / 100 : ℝ) * (v - 138 / 400) + 0 := by
          simpa only [add_zero] using hb6 le_rfl hv'' hv'
        have hg := ex3Right_glue (h08 hu' hu'' le_rfl) hzero
        linarith
  have hright_bound : |ex3Right lam (y : ℝ) - ex3Right lam (x : ℝ)| ≤
      (81 / 100 : ℝ) * dist x y + (11716 / 400000 : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
    · rw [abs_sub_comm (x : ℝ) (y : ℝ), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hall_ord x.2.1 hxy hy
    · rw [abs_sub_comm (ex3Right lam (y : ℝ)) (ex3Right lam (x : ℝ)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hall_ord y.2.1 hyx hx
  rw [ex3Perturb_eq_ex3Endpoints hlam x, ex3Perturb_eq_ex3Endpoints hlam y]
  have hxb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le x.2
  have hyb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le y.2
  have hleft : |ex3Left lam (x : ℝ) - ex3Left lam (y : ℝ)| ≤ (81 / 100 : ℝ) * dist x y := by
    rw [ex3Left, ex3Left, Subtype.dist_eq, Real.dist_eq]
    have heq : lam * (x : ℝ) + (1 - lam) - (lam * (y : ℝ) + (1 - lam)) =
        lam * ((x : ℝ) - (y : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_pos (by linarith [hlam.1])]
    exact mul_le_mul_of_nonneg_right (by linarith [hlam35]) (abs_nonneg _)
  have hright' : |ex3Right lam (x : ℝ) - ex3Right lam (y : ℝ)| ≤
      (81 / 100 : ℝ) * dist x y + (11716 / 400000 : ℝ) := by
    rwa [abs_sub_comm]
  have hH : Metric.hausdorffDist
      {z : Example2Space | (z : ℝ) ∈ Set.Icc (ex3Left lam (x : ℝ)) (ex3Right lam (x : ℝ))}
      {z : Example2Space | (z : ℝ) ∈ Set.Icc (ex3Left lam (y : ℝ)) (ex3Right lam (y : ℝ))} ≤
      (81 / 100 : ℝ) * dist x y + (11716 / 400000 : ℝ) :=
    (hausdorffDist_iccSub_le hxb.1 hxb.2.1 hxb.2.2 hyb.1 hyb.2.1 hyb.2.2).trans
      (max_le (by linarith [hleft]) hright')
  rw [ex3Perturb_eq_ex3Endpoints hlam y] at hDx
  rw [ex3Perturb_eq_ex3Endpoints hlam x] at hDy
  linarith [hH, hDx, hDy]

private lemma ex3Perturb_ciric_mid_regime {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hlam35 : lam ≤ 3 / 5) (x y : Example2Space) :
    Metric.hausdorffDist
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x)
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op y) ≤
      (81 / 100 : ℝ) * dist x y +
        (9 / 100 : ℝ) * Metric.infDist x
          (Function.admissiblePerturb
            (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op y) +
        (9 / 100 : ℝ) * Metric.infDist y
          (Function.admissiblePerturb
            (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x) := by
  let TW := Function.admissiblePerturb
    (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op
  change Metric.hausdorffDist (TW x) (TW y) ≤
    (81 / 100 : ℝ) * dist x y + (9 / 100 : ℝ) * Metric.infDist x (TW y) +
      (9 / 100 : ℝ) * Metric.infDist y (TW x)
  have hne : ∀ u : Example2Space, (TW u).Nonempty :=
    Function.admissiblePerturb_nonempty _ fun u ↦ (example2Op_nonempty_isClosed u).1
  have hfin : ∀ u v : Example2Space, Metric.hausdorffEDist (TW u) (TW v) ≠ ⊤ := fun u v ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne u) (hne v)
      Metric.isBounded_of_compactSpace Metric.isBounded_of_compactSpace
  have hcross_mid : ∀ {u v : Example2Space},
      (u : ℝ) ≤ 9 / 25 → 9 / 25 ≤ (v : ℝ) → (v : ℝ) ≤ 1 →
      Metric.hausdorffDist (TW u) (TW v) ≤
        (81 / 100 : ℝ) * dist u v + (9 / 100 : ℝ) * Metric.infDist u (TW v) +
          (9 / 100 : ℝ) * Metric.infDist v (TW u) := by
    intro u v hu hv hv1
    let m : Example2Space := ⟨9 / 25, by norm_num⟩
    have hm_le : (m : ℝ) ≤ 9 / 25 := le_rfl
    have hm_ge : 9 / 25 ≤ (m : ℝ) := le_rfl
    have hm_one : (m : ℝ) ≤ 1 := by dsimp [m]; norm_num
    have h1 : Metric.hausdorffDist (TW u) (TW m) ≤
        (81 / 100 : ℝ) * dist u m + (9 / 100 : ℝ) * Metric.infDist u (TW m) +
          (9 / 100 : ℝ) * Metric.infDist m (TW u) :=
      ex3Perturb_ciric_le_split hlam hlam35 hu hm_le
    have h2 : Metric.hausdorffDist (TW m) (TW v) ≤ (2 / 3 : ℝ) * dist m v :=
      ex3Perturb_hausdorffDist_le_of_lip hlam (by linarith)
        (ex3Right_lipschitz_mid hlam hlam35 hm_ge hm_one hv hv1)
    have hdist_mv : dist m v = (v : ℝ) - (m : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by dsimp [m]; linarith)]
      ring
    have hdist_split : dist u m + dist m v = dist u v := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
        Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by dsimp [m]; linarith),
        abs_of_nonpos (by dsimp [m]; linarith),
        abs_of_nonpos (by linarith)]
      dsimp [m]; ring
    have htri : Metric.hausdorffDist (TW u) (TW v) ≤
        Metric.hausdorffDist (TW u) (TW m) + Metric.hausdorffDist (TW m) (TW v) :=
      Metric.hausdorffDist_triangle (hfin u m)
    have hA : Metric.hausdorffDist (TW u) (TW v) ≤
        (81 / 100 : ℝ) * dist u v - (43 / 300 : ℝ) * ((v : ℝ) - (m : ℝ)) +
          (9 / 100 : ℝ) * Metric.infDist u (TW m) +
          (9 / 100 : ℝ) * Metric.infDist m (TW u) := by
      calc Metric.hausdorffDist (TW u) (TW v)
          ≤ Metric.hausdorffDist (TW u) (TW m) + Metric.hausdorffDist (TW m) (TW v) := htri
        _ ≤ ((81 / 100 : ℝ) * dist u m + (9 / 100 : ℝ) * Metric.infDist u (TW m) +
              (9 / 100 : ℝ) * Metric.infDist m (TW u)) + (2 / 3 : ℝ) * dist m v :=
            add_le_add h1 h2
        _ = (81 / 100 : ℝ) * (dist u m + dist m v) - (43 / 300 : ℝ) * dist m v +
              (9 / 100 : ℝ) * Metric.infDist u (TW m) +
              (9 / 100 : ℝ) * Metric.infDist m (TW u) := by ring
        _ = (81 / 100 : ℝ) * dist u v - (43 / 300 : ℝ) * ((v : ℝ) - (m : ℝ)) +
              (9 / 100 : ℝ) * Metric.infDist u (TW m) +
              (9 / 100 : ℝ) * Metric.infDist m (TW u) := by rw [hdist_split, hdist_mv]
    have hmb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le m.2
    have hvb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le v.2
    have hu_lt_m : (u : ℝ) < ex3Left lam (m : ℝ) := by
      dsimp [ex3Left, m]; nlinarith [hlam.1, hlam.2]
    have hu_lt_v : (u : ℝ) < ex3Left lam (v : ℝ) := by
      dsimp [ex3Left]; nlinarith [hlam.1, hlam.2]
    have hDu_m_eq : Metric.infDist u (TW m) = ex3Left lam (m : ℝ) - (u : ℝ) := by
      dsimp [TW]
      rw [ex3Perturb_eq_ex3Endpoints hlam m, infDist_iccSub_of_lt hmb.1 hmb.2.1 hmb.2.2 hu_lt_m]
    have hDu_v_eq : Metric.infDist u (TW v) = ex3Left lam (v : ℝ) - (u : ℝ) := by
      dsimp [TW]
      rw [ex3Perturb_eq_ex3Endpoints hlam v, infDist_iccSub_of_lt hvb.1 hvb.2.1 hvb.2.2 hu_lt_v]
    have hvm0 : 0 ≤ (v : ℝ) - (m : ℝ) := by dsimp [m]; linarith
    have hvm_half : (1 / 2 : ℝ) * ((v : ℝ) - (m : ℝ)) ≤ lam * ((v : ℝ) - (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hlam.1.le hvm0
    have hDu_half : Metric.infDist u (TW m) ≤
        Metric.infDist u (TW v) - (1 / 2 : ℝ) * ((v : ℝ) - (m : ℝ)) := by
      rw [hDu_m_eq, hDu_v_eq]
      dsimp [ex3Left]
      linarith [hvm_half]
    have hDm_tri : Metric.infDist m (TW u) ≤ Metric.infDist v (TW u) + ((v : ℝ) - (m : ℝ)) := by
      have htr := Metric.infDist_le_infDist_add_dist (x := m) (y := v) (s := TW u)
      linarith [htr, hdist_mv]
    linarith [hA, hDu_half, hDm_tri]
  have hcross : ∀ {u v : Example2Space}, (u : ℝ) ≤ 9 / 25 → 9 / 25 ≤ (v : ℝ) →
      Metric.hausdorffDist (TW u) (TW v) ≤
        (81 / 100 : ℝ) * dist u v + (9 / 100 : ℝ) * Metric.infDist u (TW v) +
          (9 / 100 : ℝ) * Metric.infDist v (TW u) := by
    intro u v hu hv
    rcases le_total (v : ℝ) 1 with hv1 | hv1
    · exact hcross_mid hu hv hv1
    · let p : Example2Space := ⟨1, by norm_num⟩
      have hp_ge : 9 / 25 ≤ (p : ℝ) := by dsimp [p]; norm_num
      have hp_le : (p : ℝ) ≤ 1 := le_rfl
      have h1 : Metric.hausdorffDist (TW u) (TW p) ≤
          (81 / 100 : ℝ) * dist u p + (9 / 100 : ℝ) * Metric.infDist u (TW p) +
            (9 / 100 : ℝ) * Metric.infDist p (TW u) :=
        hcross_mid hu hp_ge hp_le
      have h2 : Metric.hausdorffDist (TW p) (TW v) ≤ (4 / 5 : ℝ) * dist p v :=
        ex3Perturb_hausdorffDist_le_of_lip hlam (by linarith)
          (ex3Right_lipschitz_ge_split hlam hlam35 hp_ge hv)
      have hdist_split : dist u p + dist p v = dist u v := by
        rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
          Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (by dsimp [p]; linarith),
          abs_of_nonpos (by dsimp [p]; linarith),
          abs_of_nonpos (by linarith)]
        dsimp [p]; ring
      have htri : Metric.hausdorffDist (TW u) (TW v) ≤
          Metric.hausdorffDist (TW u) (TW p) + Metric.hausdorffDist (TW p) (TW v) :=
        Metric.hausdorffDist_triangle (hfin u p)
      have hpb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le p.2
      have hvb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le v.2
      have hub := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le u.2
      have hu_lt_p : (u : ℝ) < ex3Left lam (p : ℝ) := by
        dsimp [ex3Left, p]; nlinarith [hlam.1, hlam.2]
      have hu_lt_v : (u : ℝ) < ex3Left lam (v : ℝ) := by
        dsimp [ex3Left]; nlinarith [hlam.1, hlam.2]
      have hDu_le : Metric.infDist u (TW p) ≤ Metric.infDist u (TW v) := by
        dsimp [TW]
        rw [ex3Perturb_eq_ex3Endpoints hlam p, infDist_iccSub_of_lt hpb.1 hpb.2.1 hpb.2.2 hu_lt_p,
          ex3Perturb_eq_ex3Endpoints hlam v, infDist_iccSub_of_lt hvb.1 hvb.2.1 hvb.2.2 hu_lt_v]
        dsimp [ex3Left, p]
        nlinarith [hlam.1]
      have hDp_le : Metric.infDist p (TW u) ≤ Metric.infDist v (TW u) := by
        rcases le_total (p : ℝ) (ex3Right lam (u : ℝ)) with hpR | hpR
        · have hp_mem : p ∈ TW u := by
            dsimp [TW]
            rw [ex3Perturb_eq_ex3Endpoints hlam u]
            refine ⟨?_, hpR⟩
            dsimp [ex3Left, p]
            nlinarith [hlam.1]
          rw [Metric.infDist_zero_of_mem hp_mem]
          exact Metric.infDist_nonneg
        · rcases eq_or_lt_of_le hpR with hpEq | hpGt
          · have hp_mem : p ∈ TW u := by
              dsimp [TW]
              rw [ex3Perturb_eq_ex3Endpoints hlam u]
              refine ⟨?_, hpEq.ge⟩
              dsimp [ex3Left, p]
              nlinarith [hlam.1]
            rw [Metric.infDist_zero_of_mem hp_mem]
            exact Metric.infDist_nonneg
          · have hvGt : ex3Right lam (u : ℝ) < (v : ℝ) := hpGt.trans_le hv1
            dsimp [TW]
            rw [ex3Perturb_eq_ex3Endpoints hlam u,
              infDist_iccSub_of_gt hub.1 hub.2.1 hub.2.2 hpGt,
              infDist_iccSub_of_gt hub.1 hub.2.1 hub.2.2 hvGt]
            linarith
      linarith [dist_nonneg (x := p) (y := v)]
  rcases le_total (x : ℝ) (9 / 25) with hx | hx <;>
    rcases le_total (y : ℝ) (9 / 25) with hy | hy
  · exact ex3Perturb_ciric_le_split hlam hlam35 hx hy
  · exact hcross hx hy
  · have hc := hcross hy hx
    rw [Metric.hausdorffDist_comm] at hc
    rw [dist_comm y x] at hc
    linarith
  · have h : Metric.hausdorffDist (TW x) (TW y) ≤ (4 / 5 : ℝ) * dist x y :=
      ex3Perturb_hausdorffDist_le_of_lip hlam (by linarith)
        (ex3Right_lipschitz_ge_split hlam hlam35 hx hy)
    have hDx0 : (0 : ℝ) ≤ (9 / 100 : ℝ) * Metric.infDist x (TW y) :=
      mul_nonneg (by norm_num) Metric.infDist_nonneg
    have hDy0 : (0 : ℝ) ≤ (9 / 100 : ℝ) * Metric.infDist y (TW x) :=
      mul_nonneg (by norm_num) Metric.infDist_nonneg
    linarith [dist_nonneg (x := x) (y := y)]

/-- For every $\lambda \in (1/2, 1)$, the Takahashi admissible perturbation $T_W$ of $T_2$ on
$[1/4, 4]$ satisfies the multivalued Ćirić contraction condition (`main.tex:815–816`). -/
theorem example3Perturb_isCiric {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ > (0 : ℝ), α + β + γ < 1 ∧
      Metric.IsMultivaluedCiricWith α β γ
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b ⟨lam, by linarith [hlam.1], hlam.2.le⟩)
          example2Op) := by
  let TW := Function.admissiblePerturb
    (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op
  have hne : ∀ x : Example2Space, (TW x).Nonempty :=
    Function.admissiblePerturb_nonempty _ fun x ↦ (example2Op_nonempty_isClosed x).1
  have hfin : ∀ x y : Example2Space, Metric.hausdorffEDist (TW x) (TW y) ≠ ⊤ := fun x y ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne x) (hne y)
      Metric.isBounded_of_compactSpace Metric.isBounded_of_compactSpace
  by_cases hlam35 : 3 / 5 < lam
  · set c : ℝ := max (4 - 5 * lam) ((1 + lam) / 2)
    have hc_pos : 0 < c := lt_of_lt_of_le (by linarith [hlam.1]) (le_max_right _ _)
    have hc_lt : c < 1 := max_lt (by linarith) (by linarith [hlam.2])
    have hlam_le_c : lam ≤ c :=
      (by linarith [hlam.2] : lam ≤ (1 + lam) / 2).trans (le_max_right _ _)
    refine ⟨c, hc_pos, (1 - c) / 4, by linarith, (1 - c) / 4, by linarith, by linarith,
      Metric.isMultivaluedCiricWith_of_hausdorffDist hne hfin hc_pos.le (by linarith)
        (by linarith) (by linarith) fun x y ↦ ?_⟩
    have hlip : Metric.hausdorffDist (TW x) (TW y) ≤ c * dist x y := by
      refine ex3Perturb_hausdorffDist_le_of_lip hlam hlam_le_c ?_
      refine (ex3Right_lipschitz_all (by linarith [hlam.1]) hlam.2.le x y).trans
        (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact max_le (max_le hlam_le_c (le_max_left _ _)) (le_max_right _ _)
    have hD1 : 0 ≤ (1 - c) / 4 * Metric.infDist x (TW y) :=
      mul_nonneg (by linarith) Metric.infDist_nonneg
    have hD2 : 0 ≤ (1 - c) / 4 * Metric.infDist y (TW x) :=
      mul_nonneg (by linarith) Metric.infDist_nonneg
    change Metric.hausdorffDist (TW x) (TW y) ≤
      c * dist x y + (1 - c) / 4 * Metric.infDist x (TW y) +
        (1 - c) / 4 * Metric.infDist y (TW x)
    linarith
  · push Not at hlam35
    refine ⟨81 / 100, by norm_num, 9 / 100, by norm_num, 9 / 100, by norm_num, by norm_num,
      Metric.isMultivaluedCiricWith_of_hausdorffDist hne hfin (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (ex3Perturb_ciric_mid_regime hlam hlam35)⟩

/-- For $\lambda = 3/4$, the admissible perturbation $T_G$ in Example 2 satisfies the multivalued
Ćirić contraction condition (`main.tex:347`). -/
theorem example2Perturb_isCiric :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ > (0 : ℝ), α + β + γ < 1 ∧
      Metric.IsMultivaluedCiricWith α β γ
        (Function.admissiblePerturb example2PerturbMap example2Op) := by
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2) 1 := by norm_num
  rw [example2PerturbMap_eq_ex3Combo]
  exact example3Perturb_isCiric h34

/-- Sharp point-to-set gap comparison $D(x, T_W(x)) \le (1 - \lambda) \, D(x, T_2(x))$ in
Example 3 (`main.tex:823`). -/
theorem example3Op_gap_comparison {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (x : Example2Space) :
    Metric.infDist x
        (Function.admissiblePerturb
          (fun a b ↦ example3Takahashi.combo a b ⟨lam, by linarith [hlam.1], hlam.2.le⟩)
          example2Op x) ≤
      (1 - lam) * Metric.infDist x (example2Op x) := by
  change Metric.infDist x
      (Function.admissiblePerturb
        (fun a b ↦ example3Takahashi.combo a b (ex3Weight hlam)) example2Op x) ≤
    (1 - lam) * Metric.infDist x (example2Op x)
  rw [ex3Perturb_eq_ex3Endpoints hlam x]
  have hxb := ex3_endpoints_bounds (by linarith [hlam.1]) hlam.2.le x.2
  rcases lt_or_ge (x : ℝ) 1 with hxlt | hxge
  · have hx_lt_l : (x : ℝ) < ex3Left lam (x : ℝ) := by
      dsimp [ex3Left]; nlinarith [hlam.2, hxlt]
    have hD_TW : Metric.infDist x
        {z : Example2Space | (z : ℝ) ∈ Set.Icc (ex3Left lam (x : ℝ)) (ex3Right lam (x : ℝ))} =
        (1 - lam) * (1 - (x : ℝ)) := by
      rw [infDist_iccSub_of_lt hxb.1 hxb.2.1 hxb.2.2 hx_lt_l]
      dsimp [ex3Left]; ring
    have hD_T : Metric.infDist x (example2Op x) = 1 - (x : ℝ) := by
      rw [example2Op_eq_ex2Right]
      exact infDist_iccSub_of_lt (by norm_num) (one_le_ex2Right x.2) (ex2Right_le_four x.2) hxlt
    rw [hD_TW, hD_T]
  · have hsqrt_ge : 1 ≤ Real.sqrt (x : ℝ) := by simpa using Real.sqrt_le_sqrt hxge
    have hsq : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt (by linarith)
    have hsqrt_le : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by nlinarith
    rcases eq_or_lt_of_le hsqrt_le with hsqrt_eq | hsqrt_lt
    · have hx_mem_T : x ∈ example2Op x := by
        rw [example2Op_eq_ex2Right, Set.mem_ofPred_eq, Set.mem_Icc, ex2Right_of_ge hxge]
        exact ⟨hxge, hsqrt_eq.ge⟩
      have hx_mem_TW : x ∈ {z : Example2Space |
          (z : ℝ) ∈ Set.Icc (ex3Left lam (x : ℝ)) (ex3Right lam (x : ℝ))} := by
        refine ⟨?_, ?_⟩
        · dsimp [ex3Left]; nlinarith [hlam.2, hxge]
        · dsimp [ex3Right]
          rw [ex2Right_of_ge hxge, hsqrt_eq]
          nlinarith [hlam.2]
      rw [Metric.infDist_zero_of_mem hx_mem_TW, Metric.infDist_zero_of_mem hx_mem_T, mul_zero]
    · have hgt_TW : ex3Right lam (x : ℝ) < (x : ℝ) := by
        dsimp [ex3Right]
        rw [ex2Right_of_ge hxge]
        nlinarith [hlam.2]
      have hD_TW : Metric.infDist x
          {z : Example2Space | (z : ℝ) ∈ Set.Icc (ex3Left lam (x : ℝ)) (ex3Right lam (x : ℝ))} =
          (1 - lam) * ((x : ℝ) - Real.sqrt (x : ℝ)) := by
        rw [infDist_iccSub_of_gt hxb.1 hxb.2.1 hxb.2.2 hgt_TW]
        dsimp [ex3Right]
        rw [ex2Right_of_ge hxge]
        ring
      have hD_T : Metric.infDist x (example2Op x) = (x : ℝ) - Real.sqrt (x : ℝ) := by
        rw [example2Op_eq_ex2Right, ← ex2Right_of_ge hxge]
        exact infDist_iccSub_of_gt (by norm_num) (one_le_ex2Right x.2) (ex2Right_le_four x.2)
          (by rwa [ex2Right_of_ge hxge])
      rw [hD_TW, hD_T]

/-- Existential point-to-set gap comparison: there exists $L \ge 1 - \lambda$ such that
$D(x, T_W(x)) \le L \, D(x, T_2(x))$ for all $x \in [1/4, 4]$ (`main.tex:823`). -/
theorem example3Op_gap_comparison_exists {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ L ≥ 1 - lam, ∀ x : Example2Space,
      Metric.infDist x
          (Function.admissiblePerturb
            (fun a b ↦ example3Takahashi.combo a b ⟨lam, by linarith [hlam.1], hlam.2.le⟩)
            example2Op x) ≤
        L * Metric.infDist x (example2Op x) :=
  ⟨1 - lam, le_rfl, example3Op_gap_comparison hlam⟩

/-- Sharp point-to-set gap comparison $D(x, T_G(x)) \le \frac{1}{4} D(x, T_2(x))$ in Example 2
(`main.tex:354–355`). -/
theorem example2Op_gap_comparison (x : Example2Space) :
    Metric.infDist x (Function.admissiblePerturb example2PerturbMap example2Op x) ≤
      (1 / 4 : ℝ) * Metric.infDist x (example2Op x) := by
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2) 1 := by norm_num
  rw [example2PerturbMap_eq_ex3Combo]
  simpa only [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using example3Op_gap_comparison h34 x

/-- Existential point-to-set gap comparison: there exists $L \ge 1 / 4$ such that
$D(x, T_G(x)) \le L \, D(x, T_2(x))$ for all $x \in [1/4, 4]$ (`main.tex:354–355`). -/
theorem example2Op_gap_comparison_exists :
    ∃ L ≥ (1 / 4 : ℝ), ∀ x : Example2Space,
      Metric.infDist x (Function.admissiblePerturb example2PerturbMap example2Op x) ≤
        L * Metric.infDist x (example2Op x) :=
  ⟨1 / 4, le_rfl, example2Op_gap_comparison⟩

private lemma sqrt_iter_sub_one_le (n : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ Real.sqrt^[n] u ∧ Real.sqrt^[n] u - 1 ≤ (u - 1) / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [hu]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hge1 : 1 ≤ Real.sqrt (Real.sqrt^[m] u) := by
      simpa using Real.sqrt_le_sqrt ih.1
    have hsq : Real.sqrt (Real.sqrt^[m] u) ^ 2 = Real.sqrt^[m] u :=
      Real.sq_sqrt (by linarith [ih.1])
    have hhalf : Real.sqrt (Real.sqrt^[m] u) - 1 ≤ (Real.sqrt^[m] u - 1) / 2 := by
      nlinarith
    refine ⟨hge1, ?_⟩
    calc Real.sqrt (Real.sqrt^[m] u) - 1
        ≤ (Real.sqrt^[m] u - 1) / 2 := hhalf
      _ ≤ ((u - 1) / (2 : ℝ) ^ m) / 2 := by gcongr; exact ih.2
      _ = (u - 1) / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Direct convergence of the set-valued iterates $T_2^n(x) \xrightarrow{H} \{1\}$ for every
$x \in [1/4, 4]$ (`main.tex:353`, `main.tex:822`). -/
theorem example2Op_tendsto_setValuedIter (x : Example2Space) :
    Filter.Tendsto
      (fun n ↦ Metric.hausdorffEDist (Function.setValuedIter example2Op n x) {⟨1, by norm_num⟩})
      Filter.atTop (nhds 0) := by
  let M : ℝ := max (x : ℝ) (1 / (x : ℝ))
  have hM1 : 1 ≤ M := by
    rcases le_total 1 (x : ℝ) with hx1 | hx1
    · exact hx1.trans (le_max_left _ _)
    · exact ((one_le_div (by linarith [x.2.1])).mpr hx1).trans (le_max_right _ _)
  have hM4 : M ≤ 4 := by
    refine max_le x.2.2 ?_
    rw [div_le_iff₀ (by linarith [x.2.1])]
    linarith [x.2.1]
  have hstep_le : ∀ y : Example2Space,
      ex2Right (y : ℝ) ≤ Real.sqrt (max (y : ℝ) (1 / (y : ℝ))) := by
    intro y
    rcases lt_or_ge (y : ℝ) 1 with hlt | hge
    · have hdiv : (1 : ℝ) / Real.sqrt (y : ℝ) = Real.sqrt (1 / (y : ℝ)) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [ex2Right_of_lt hlt, hdiv]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    · rw [ex2Right_of_ge hge]
      exact Real.sqrt_le_sqrt (le_max_left _ _)
  have hiter : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Function.setValuedIter example2Op n x,
      1 ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.sqrt^[n] M := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero =>
      intro z hz
      rw [Function.setValuedIter_one, example2Op_eq_ex2Right, Set.mem_ofPred_eq, Set.mem_Icc] at hz
      exact ⟨hz.1, hz.2.trans (hstep_le x)⟩
    | succ m ih =>
      intro z hz
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.mem_setValuedIter_succ_iff] at hz
      rcases hz with ⟨y, hy, hzy⟩
      have ihy := ih (by omega) y hy
      rw [example2Op_eq_ex2Right, Set.mem_ofPred_eq, Set.mem_Icc] at hzy
      have hMy : max (y : ℝ) (1 / (y : ℝ)) = (y : ℝ) := by
        refine max_eq_left ?_
        rw [div_le_iff₀ (by linarith [ihy.1])]
        nlinarith [ihy.1]
      refine ⟨hzy.1, ?_⟩
      calc (z : ℝ)
          ≤ ex2Right (y : ℝ) := hzy.2
        _ ≤ Real.sqrt (max (y : ℝ) (1 / (y : ℝ))) := hstep_le y
        _ = Real.sqrt (y : ℝ) := by rw [hMy]
        _ ≤ Real.sqrt (Real.sqrt^[1 + m] M) := Real.sqrt_le_sqrt ihy.2
        _ = Real.sqrt^[1 + (m + 1)] M := by
            rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.iterate_succ_apply']
  have hbound : ∀ᶠ n in Filter.atTop,
      Metric.hausdorffEDist (Function.setValuedIter example2Op n x) {⟨1, by norm_num⟩} ≤
        ENNReal.ofReal ((3 : ℝ) / (2 : ℝ) ^ n) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hne : (Function.setValuedIter example2Op n x).Nonempty :=
      Function.setValuedIter_nonempty (fun y ↦ (example2Op_nonempty_isClosed y).1) n x
    refine (Metric.hausdorffEDist_singleton_right_le_iff hne).mpr fun z hz ↦ ?_
    have hz_b := hiter n hn z hz
    have hsqrt_b := sqrt_iter_sub_one_le n hM1
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hz_b.1])]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (z : ℝ) - 1 ≤ (M - 1) / (2 : ℝ) ^ n := by linarith [hz_b.2, hsqrt_b.2]
    have h2 : (M - 1) / (2 : ℝ) ^ n ≤ (3 : ℝ) / (2 : ℝ) ^ n := by gcongr; linarith
    exact h1.trans h2
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) * ((1 / 2 : ℝ)) ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    convert hmul using 2 with n
    rw [div_eq_mul_inv, one_div, inv_pow]
  have henn : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((3 : ℝ) / (2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn
    (Filter.Eventually.of_forall fun _ ↦ zero_le) hbound

end Papers.arxiv_2510_26896
