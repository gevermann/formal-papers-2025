module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import Papers.arxiv_2509_23069.ScalingTriplets

/-!
# Piecewise-Affine Cutoff Profiles and Uniform Density in $\mathcal{D}$

This module formalizes the countable family $\mathcal{L} = \bigcup_{k \ge 1} \mathcal{L}_k$ of
piecewise-affine continuous cutoff profiles with rational knots $\mathcal{E}_k$, the guarded
uniform metric $d_\infty(f, g) = \sup_{x \in \mathbb{R}} |f(x) - g(x)|$, the uniform density of
$\mathcal{L}$ in the space $\mathcal{D}$ of continuous cutoff profiles, and a canonical countable
enumeration $(a_m)_{m \in \mathbb{N}}$ of $\mathcal{L}$.

## Main declarations

* `ratIncreasingTuples`, `ratPiecewiseAffineProfile`, `ratPiecewiseAffineProfile_of_lt`,
  `ratPiecewiseAffineProfile_of_ge`, `ratPiecewiseAffineProfile_of_mem_Ico`,
  `ratPiecewiseAffineProfile_knot`, `isContCutoffProfile_ratPiecewiseAffineProfile`,
  `inLiteralPiecewiseCases`, `not_inLiteralPiecewiseCases_of_mem_first_Ico`,
  `not_inLiteralPiecewiseCases_knot_zero`, `literalOmittedZeroPiecewiseAffineProfile`,
  `not_continuous_literalOmittedZeroPiecewiseAffineProfile`,
  `not_isContCutoffProfile_literalOmittedZeroPiecewiseAffineProfile`:
  rational strictly increasing knot tuples $\mathcal{E}_k$, piecewise-affine profiles
  $a : \mathbb{R} \to [0, 1]$, their three-branch piecewise characterization and knot values,
  membership in $\mathcal{D}$, and compiling disproofs showing that omitting $i = 0$ leaves
  $[q_0, q_1)$ uncovered and breaks continuity at $q_0$.
* `ratPiecewiseAffineSet`, `ratPiecewiseAffineUnion`,
  `isContCutoffProfile_of_mem_ratPiecewiseAffineUnion`, `nonempty_ratPiecewiseAffineSet`,
  `nonempty_ratPiecewiseAffineUnion`, `countable_ratPiecewiseAffineSet`,
  `countable_ratPiecewiseAffineUnion`:
  level-$k$ sets $\mathcal{L}_k$ and countable union $\mathcal{L} = \bigcup_{k \ge 1} \mathcal{L}_k$
  inside $\mathcal{D}$.
* `supProfileDist`, `bddAbove_range_abs_sub_of_mem_Icc`, `supProfileDist_eq_iSup_of_mem_Icc`,
  `supProfileDist_nonneg`, `abs_sub_le_supProfileDist_of_mem_Icc`,
  `supProfileDist_le_iff_of_mem_Icc`, `supProfileDist_self`, `supProfileDist_comm`,
  `supProfileDist_triangle_of_mem_Icc`:
  guarded uniform distance $d_\infty$ and its metric properties on $[0, 1]$-valued functions.
* `exists_mem_ratPiecewiseAffineUnion_supProfileDist_lt`, `denseContCutoffProfileSeq`,
  `range_denseContCutoffProfileSeq`, `isContCutoffProfile_denseContCutoffProfileSeq`,
  `exists_supProfileDist_denseContCutoffProfileSeq_lt`,
  `exists_supProfileDist_denseContCutoffProfileSeq_logisticCutoffProfile_lt`:
  uniform density of $\mathcal{L}$ in $\mathcal{D}$, canonical enumeration
  $(a_m)_{m \in \mathbb{N}}$, and intended-domain witness on `logisticCutoffProfile`.

## Source correspondence

`main.tex`:
* Section 4.4, Eq. (4.4) (`main.tex:876-884`): `ratIncreasingTuples`,
  `ratPiecewiseAffineProfile`, `ratPiecewiseAffineProfile_of_lt`,
  `ratPiecewiseAffineProfile_of_ge`, `ratPiecewiseAffineProfile_of_mem_Ico`,
  `ratPiecewiseAffineProfile_knot`, `isContCutoffProfile_ratPiecewiseAffineProfile`,
  `inLiteralPiecewiseCases`, `not_inLiteralPiecewiseCases_of_mem_first_Ico`,
  `not_inLiteralPiecewiseCases_knot_zero`, `literalOmittedZeroPiecewiseAffineProfile`,
  `not_continuous_literalOmittedZeroPiecewiseAffineProfile`,
  `not_isContCutoffProfile_literalOmittedZeroPiecewiseAffineProfile`.
* Section 4.4 (`main.tex:884-888`): `ratPiecewiseAffineSet`, `ratPiecewiseAffineUnion`,
  `isContCutoffProfile_of_mem_ratPiecewiseAffineUnion`, `nonempty_ratPiecewiseAffineSet`,
  `nonempty_ratPiecewiseAffineUnion`, `countable_ratPiecewiseAffineSet`,
  `countable_ratPiecewiseAffineUnion`.
* Section 4.4, Eq. (4.5) (`main.tex:885-887`): `supProfileDist`,
  `bddAbove_range_abs_sub_of_mem_Icc`, `supProfileDist_eq_iSup_of_mem_Icc`,
  `supProfileDist_nonneg`, `abs_sub_le_supProfileDist_of_mem_Icc`,
  `supProfileDist_le_iff_of_mem_Icc`, `supProfileDist_self`, `supProfileDist_comm`,
  `supProfileDist_triangle_of_mem_Icc`.
* Section 4.4 (`main.tex:884-889`): `exists_mem_ratPiecewiseAffineUnion_supProfileDist_lt`,
  `denseContCutoffProfileSeq`, `range_denseContCutoffProfileSeq`,
  `isContCutoffProfile_denseContCutoffProfileSeq`,
  `exists_supProfileDist_denseContCutoffProfileSeq_lt`,
  `exists_supProfileDist_denseContCutoffProfileSeq_logisticCutoffProfile_lt`.

## Formalization notes

* In Section 4.4, Eq. (4.4) (`main.tex:881` and `main.tex:884`), the third case of $a(x)$ writes
  $q_i \le x < q_{i+1}$ for "$1 \le i \le k - 1$" (and "$1 \le i \le k$" for $a(q_i) = 1 - i / k$),
  omitting the first subinterval $[q_0, q_1)$ (and $i = 0$ in $a(q_0) = 1$). Both the uncovered
  domain on $[q_0, q_1)$ (`not_inLiteralPiecewiseCases_of_mem_first_Ico`,
  `not_inLiteralPiecewiseCases_knot_zero`) and the resulting discontinuity at $q_0$ of the literal
  $1 \le i \le k - 1$ branch sum (`not_continuous_literalOmittedZeroPiecewiseAffineProfile`,
  `not_isContCutoffProfile_literalOmittedZeroPiecewiseAffineProfile`) are proved below. Indexing
  subintervals by `i : Fin k` ($0 \le i \le k - 1$) in `ratPiecewiseAffineProfile_of_mem_Ico` and
  knots by `j : Fin (k + 1)` ($0 \le j \le k$) in `ratPiecewiseAffineProfile_knot` covers the entire
  partition $[q_0, q_k) = \bigcup_{i=0}^{k-1} [q_i, q_{i+1})$ required for continuity on
  $\mathbb{R}$.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset Set ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Rational knot tuples and piecewise-affine cutoff profiles -/

section PiecewiseAffineProfiles

/-- Set $\mathcal{E}_k$ of strictly increasing $(k + 1)$-tuples of rational numbers. -/
def ratIncreasingTuples (k : ℕ) : Set (Fin (k + 1) → ℚ) := {q | StrictMono q}

lemma ratIncreasingTuples_def (k : ℕ) : ratIncreasingTuples k = {q | StrictMono q} := rfl

@[simp, grind =]
lemma mem_ratIncreasingTuples_iff {k : ℕ} {q : Fin (k + 1) → ℚ} :
    q ∈ ratIncreasingTuples k ↔ StrictMono q := Iff.rfl

/-- Piecewise-affine continuous cutoff profile $a : \mathbb{R} \to \mathbb{R}$ associated with a
rational $(k + 1)$-tuple $q$, defined via clamped affine ramps on $[q_i, q_{i+1}]$ (and $0$ when
$k = 0$). -/
noncomputable def ratPiecewiseAffineProfile (k : ℕ) (q : Fin (k + 1) → ℚ) (x : ℝ) : ℝ :=
  if k = 0 then 0
  else
    1 - (1 / (k : ℝ)) *
      ∑ i : Fin k, max 0 (min 1 ((x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ))))

lemma ratPiecewiseAffineProfile_def (k : ℕ) (q : Fin (k + 1) → ℚ) (x : ℝ) :
    ratPiecewiseAffineProfile k q x =
      if k = 0 then 0
      else
        1 - (1 / (k : ℝ)) *
          ∑ i : Fin k,
            max 0 (min 1 ((x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)))) := rfl

private noncomputable def knotRamp {k : ℕ} (q : Fin (k + 1) → ℚ) (i : Fin k) (x : ℝ) : ℝ :=
  max 0 (min 1 ((x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ))))

private lemma ratPiecewiseAffineProfile_eq_sub_sum_knotRamp {k : ℕ} (hk : 1 ≤ k)
    (q : Fin (k + 1) → ℚ) (x : ℝ) :
    ratPiecewiseAffineProfile k q x = 1 - (1 / (k : ℝ)) * ∑ i : Fin k, knotRamp q i x := by
  rw [ratPiecewiseAffineProfile_def, ite_eq_right (by omega)]; rfl

private lemma knot_sub_pos {k : ℕ} {q : Fin (k + 1) → ℚ} (hq : StrictMono q) (i : Fin k) :
    0 < (q i.succ : ℝ) - (q i.castSucc : ℝ) :=
  sub_pos.mpr (Rat.cast_lt.mpr (hq Fin.castSucc_lt_succ))

private lemma knotRamp_mem_Icc {k : ℕ} (q : Fin (k + 1) → ℚ) (i : Fin k) (x : ℝ) :
    knotRamp q i x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma knotRamp_eq_zero_of_le {k : ℕ} {q : Fin (k + 1) → ℚ} (hq : StrictMono q) (i : Fin k)
    {x : ℝ} (hx : x ≤ (q i.castSucc : ℝ)) : knotRamp q i x = 0 := by
  have hu : (x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (knot_sub_pos hq i).le
  dsimp only [knotRamp]
  rw [min_eq_right (hu.trans zero_le_one), max_eq_left hu]

private lemma knotRamp_eq_one_of_ge {k : ℕ} {q : Fin (k + 1) → ℚ} (hq : StrictMono q) (i : Fin k)
    {x : ℝ} (hx : (q i.succ : ℝ) ≤ x) : knotRamp q i x = 1 := by
  have hu : 1 ≤ (x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)) :=
    (one_le_div (knot_sub_pos hq i)).mpr (by linarith)
  dsimp only [knotRamp]
  rw [min_eq_left hu, max_eq_right zero_le_one]

private lemma knotRamp_eq_div_of_mem_Icc {k : ℕ} {q : Fin (k + 1) → ℚ} (hq : StrictMono q)
    (i : Fin k) {x : ℝ} (hx0 : (q i.castSucc : ℝ) ≤ x) (hx1 : x ≤ (q i.succ : ℝ)) :
    knotRamp q i x = (x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)) := by
  have hd := knot_sub_pos hq i
  have hu0 : 0 ≤ (x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hx0) hd.le
  have hu1 : (x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)) ≤ 1 :=
    (div_le_one hd).mpr (by linarith)
  dsimp only [knotRamp]
  rw [min_eq_right hu1, max_eq_right hu0]

/-- Below the leftmost knot $q_0$, `ratPiecewiseAffineProfile` equals $1$. -/
theorem ratPiecewiseAffineProfile_of_lt {k : ℕ} {q : Fin (k + 1) → ℚ} (hk : 1 ≤ k)
    (hq : StrictMono q) {x : ℝ} (hx : x < (q 0 : ℝ)) :
    ratPiecewiseAffineProfile k q x = 1 := by
  rw [ratPiecewiseAffineProfile_eq_sub_sum_knotRamp hk, Finset.sum_eq_zero fun i _ ↦ ?_]
  · ring
  · exact knotRamp_eq_zero_of_le hq i
      (hx.le.trans (Rat.cast_le.mpr (hq.monotone (Fin.zero_le i.castSucc))))

/-- At and above the rightmost knot $q_k$, `ratPiecewiseAffineProfile` equals $0$. -/
theorem ratPiecewiseAffineProfile_of_ge {k : ℕ} {q : Fin (k + 1) → ℚ} (hk : 1 ≤ k)
    (hq : StrictMono q) {x : ℝ} (hx : (q (Fin.last k) : ℝ) ≤ x) :
    ratPiecewiseAffineProfile k q x = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ratPiecewiseAffineProfile_eq_sub_sum_knotRamp hk,
    Finset.sum_congr rfl fun i _ ↦ knotRamp_eq_one_of_ge hq i
      ((Rat.cast_le.mpr (hq.monotone (Fin.le_last i.succ))).trans hx)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp; ring

/-- On each subinterval $[q_i, q_{i+1})$ ($0 \le i \le k - 1$), `ratPiecewiseAffineProfile` is
given by the affine interpolation $1 - i / k - (1 / k)(x - q_i) / (q_{i+1} - q_i)$. -/
theorem ratPiecewiseAffineProfile_of_mem_Ico {k : ℕ} {q : Fin (k + 1) → ℚ} (hk : 1 ≤ k)
    (hq : StrictMono q) (i : Fin k) {x : ℝ} (hx : x ∈ Set.Ico (q i.castSucc : ℝ) (q i.succ : ℝ)) :
    ratPiecewiseAffineProfile k q x =
      1 - (i : ℝ) / (k : ℝ) -
        (1 / (k : ℝ)) * ((x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ))) := by
  rw [ratPiecewiseAffineProfile_eq_sub_sum_knotRamp hk]
  set u : ℝ := (x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ))
  have hterm (j : Fin k) :
      knotRamp q j x = (if j < i then (1 : ℝ) else 0) + (if j = i then u else 0) := by
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hji
      rw [knotRamp_eq_one_of_ge hq j ((Rat.cast_le.mpr (hq.monotone hle)).trans hx.1),
        ite_eq_left hji, ite_eq_right hji.ne, add_zero]
    · rw [knotRamp_eq_div_of_mem_Icc hq j hx.1 hx.2.le, ite_eq_right (lt_irrefl j),
        ite_eq_left rfl, zero_add]
    · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
      rw [knotRamp_eq_zero_of_le hq j (hx.2.le.trans (Rat.cast_le.mpr (hq.monotone hle))),
        ite_eq_right (not_lt_of_gt hij), ite_eq_right hij.ne', add_zero]
  have hsum_lt : (∑ j : Fin k, if j < i then (1 : ℝ) else 0) = (i : ℝ) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (· < i) = Finset.Iio i by ext; simp]
    simp [Fin.card_Iio]
  simp only [hterm, Finset.sum_add_distrib, hsum_lt, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- At each knot $q_j$ ($0 \le j \le k$), `ratPiecewiseAffineProfile` equals $1 - j / k$. -/
theorem ratPiecewiseAffineProfile_knot {k : ℕ} {q : Fin (k + 1) → ℚ} (hk : 1 ≤ k)
    (hq : StrictMono q) (j : Fin (k + 1)) :
    ratPiecewiseAffineProfile k q (q j : ℝ) = 1 - (j : ℝ) / (k : ℝ) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ratPiecewiseAffineProfile_of_ge hk hq le_rfl, Fin.val_last, div_self hk_ne, sub_self]
  · rw [ratPiecewiseAffineProfile_of_mem_Ico hk hq i
      ⟨le_rfl, Rat.cast_lt.mpr (hq Fin.castSucc_lt_succ)⟩]
    simp

private lemma continuous_sum_fin : ∀ (m : ℕ) (f : Fin m → ℝ → ℝ),
    (∀ i, Continuous (f i)) → Continuous (fun x ↦ ∑ i : Fin m, f i x)
  | 0, _, _ => by simpa using continuous_const
  | m + 1, f, hf => by
      have heq : (fun x ↦ ∑ i : Fin (m + 1), f i x) =
          (fun x ↦ ∑ i : Fin m, f i.castSucc x) + f (Fin.last m) :=
        funext fun x ↦ Fin.sum_univ_castSucc (f · x)
      rw [heq]
      exact (continuous_sum_fin m (fun i ↦ f i.castSucc) fun i ↦ hf i.castSucc).add
        (hf (Fin.last m))

/-- For $k \ge 1$ and strictly increasing rational knots $q \in \mathcal{E}_k$,
`ratPiecewiseAffineProfile k q` is a continuous cutoff profile in $\mathcal{D}$. -/
theorem isContCutoffProfile_ratPiecewiseAffineProfile {k : ℕ} {q : Fin (k + 1) → ℚ}
    (hk : 1 ≤ k) (hq : StrictMono q) :
    IsContCutoffProfile (ratPiecewiseAffineProfile k q) := by
  have heq : ratPiecewiseAffineProfile k q =
      fun x ↦ 1 - (1 / (k : ℝ)) * ∑ i : Fin k, knotRamp q i x :=
    funext (ratPiecewiseAffineProfile_eq_sub_sum_knotRamp hk q)
  rw [isContCutoffProfile_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    refine continuous_const.sub (continuous_const.mul (continuous_sum_fin k _ fun i ↦ ?_))
    exact continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const _))
  · intro x y hxy
    rw [ratPiecewiseAffineProfile_eq_sub_sum_knotRamp hk,
      ratPiecewiseAffineProfile_eq_sub_sum_knotRamp hk]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (by positivity)) 1
    exact max_le_max_left 0 (min_le_min_left 1
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (knot_sub_pos hq i).le))
  · intro x
    rw [ratPiecewiseAffineProfile_eq_sub_sum_knotRamp hk]
    have hsum0 : 0 ≤ ∑ i : Fin k, knotRamp q i x :=
      Finset.sum_nonneg fun i _ ↦ (knotRamp_mem_Icc q i x).1
    have hsum_k : ∑ i : Fin k, knotRamp q i x ≤ (k : ℝ) := by
      calc ∑ i : Fin k, knotRamp q i x
          ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (knotRamp_mem_Icc q i x).2
        _ = (k : ℝ) := by simp
    have hmul0 : 0 ≤ (1 / (k : ℝ)) * ∑ i : Fin k, knotRamp q i x :=
      mul_nonneg (by positivity) hsum0
    have hmul1 : (1 / (k : ℝ)) * ∑ i : Fin k, knotRamp q i x ≤ 1 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (1 / (k : ℝ)) * ∑ i : Fin k, knotRamp q i x
          ≤ (1 / (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_k (by positivity)
        _ = 1 := one_div_mul_cancel hk_pos.ne'
    exact ⟨by linarith, by linarith⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (q 0 : ℝ)] with x hx
    exact (ratPiecewiseAffineProfile_of_lt hk hq hx).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (q (Fin.last k) : ℝ)] with x hx
    exact (ratPiecewiseAffineProfile_of_ge hk hq hx).symm

/-- Domain-coverage predicate of the literal three-branch piecewise specification when the affine
subinterval condition restricts to indices $1 \le i \le k - 1$: either $x < q_0$, $x \ge q_k$, or
$q_i \le x < q_{i+1}$ for some $i \in \{1, \dots, k - 1\}$. -/
def inLiteralPiecewiseCases (k : ℕ) (q : Fin (k + 1) → ℚ) (x : ℝ) : Prop :=
  x < (q 0 : ℝ) ∨ (q (Fin.last k) : ℝ) ≤ x ∨
    ∃ i : Fin k, 1 ≤ (i : ℕ) ∧ x ∈ Set.Ico (q i.castSucc : ℝ) (q i.succ : ℝ)

lemma inLiteralPiecewiseCases_def (k : ℕ) (q : Fin (k + 1) → ℚ) (x : ℝ) :
    inLiteralPiecewiseCases k q x =
      (x < (q 0 : ℝ) ∨ (q (Fin.last k) : ℝ) ≤ x ∨
        ∃ i : Fin k, 1 ≤ (i : ℕ) ∧ x ∈ Set.Ico (q i.castSucc : ℝ) (q i.succ : ℝ)) := rfl

@[simp, grind =]
lemma inLiteralPiecewiseCases_iff {k : ℕ} {q : Fin (k + 1) → ℚ} {x : ℝ} :
    inLiteralPiecewiseCases k q x ↔
      x < (q 0 : ℝ) ∨ (q (Fin.last k) : ℝ) ≤ x ∨
        ∃ i : Fin k, 1 ≤ (i : ℕ) ∧ x ∈ Set.Ico (q i.castSucc : ℝ) (q i.succ : ℝ) := Iff.rfl

/-- Restricting the affine branch to $1 \le i \le k - 1$ leaves every point of the first
subinterval $[q_0, q_1)$ uncovered by all three piecewise case conditions. -/
theorem not_inLiteralPiecewiseCases_of_mem_first_Ico {k : ℕ} {q : Fin (k + 1) → ℚ} (hk : 1 ≤ k)
    (hq : StrictMono q) {x : ℝ}
    (hx : x ∈ Set.Ico (q 0 : ℝ) (q (⟨1, Nat.succ_lt_succ hk⟩ : Fin (k + 1)) : ℝ)) :
    ¬ inLiteralPiecewiseCases k q x := by
  let j₁ : Fin (k + 1) := ⟨1, Nat.succ_lt_succ hk⟩
  rintro (h0 | hk_le | ⟨i, hi1, hxi⟩)
  · exact not_lt_of_ge hx.1 h0
  · exact not_le_of_gt
      (hx.2.trans_le (Rat.cast_le.mpr (hq.monotone (Fin.le_last j₁)))) hk_le
  · have hj₁_le : j₁ ≤ i.castSucc := Fin.le_def.mpr hi1
    exact not_le_of_gt hx.2 ((Rat.cast_le.mpr (hq.monotone hj₁_le)).trans hxi.1)

/-- For every $k \ge 1$ and $q \in \mathcal{E}_k$, the leftmost knot $x = q_0$ is uncovered by the
literal $1 \le i \le k - 1$ piecewise case conditions. -/
theorem not_inLiteralPiecewiseCases_knot_zero {k : ℕ} {q : Fin (k + 1) → ℚ} (hk : 1 ≤ k)
    (hq : StrictMono q) : ¬ inLiteralPiecewiseCases k q (q 0 : ℝ) := by
  have hlt : (0 : Fin (k + 1)) < ⟨1, Nat.succ_lt_succ hk⟩ := Fin.lt_def.mpr Nat.zero_lt_one
  exact not_inLiteralPiecewiseCases_of_mem_first_Ico hk hq ⟨le_rfl, Rat.cast_lt.mpr (hq hlt)⟩

/-- Literal three-branch piecewise profile obtained when the affine branch sums only over
subinterval indices $1 \le i \le k - 1$, omitting the $i = 0$ ramp on $[q_0, q_1)$. -/
noncomputable def literalOmittedZeroPiecewiseAffineProfile (k : ℕ) (q : Fin (k + 1) → ℚ)
    (x : ℝ) : ℝ :=
  if x < (q 0 : ℝ) then 1
  else if (q (Fin.last k) : ℝ) ≤ x then 0
  else ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 1 ≤ (i : ℕ)),
    if x ∈ Set.Ico (q i.castSucc : ℝ) (q i.succ : ℝ) then
      1 - (i : ℝ) / (k : ℝ) -
        (1 / (k : ℝ)) * ((x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)))
    else 0

lemma literalOmittedZeroPiecewiseAffineProfile_def (k : ℕ) (q : Fin (k + 1) → ℚ) (x : ℝ) :
    literalOmittedZeroPiecewiseAffineProfile k q x =
      if x < (q 0 : ℝ) then 1
      else if (q (Fin.last k) : ℝ) ≤ x then 0
      else ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 1 ≤ (i : ℕ)),
        if x ∈ Set.Ico (q i.castSucc : ℝ) (q i.succ : ℝ) then
          1 - (i : ℝ) / (k : ℝ) -
            (1 / (k : ℝ)) * ((x - (q i.castSucc : ℝ)) / ((q i.succ : ℝ) - (q i.castSucc : ℝ)))
        else 0 := rfl

/-- Omitting the $i = 0$ subinterval $[q_0, q_1)$ destroys continuity at $x = q_0$ for every
$k \ge 1$ and every strictly increasing rational tuple $q \in \mathcal{E}_k$. -/
theorem not_continuous_literalOmittedZeroPiecewiseAffineProfile {k : ℕ} {q : Fin (k + 1) → ℚ}
    (hk : 1 ≤ k) (hq : StrictMono q) :
    ¬ Continuous (literalOmittedZeroPiecewiseAffineProfile k q) := by
  intro hcont
  have h0_lt_last : (q 0 : ℝ) < (q (Fin.last k) : ℝ) :=
    Rat.cast_lt.mpr (hq (Fin.lt_def.mpr (by simp; omega)))
  have hat_q0 : literalOmittedZeroPiecewiseAffineProfile k q (q 0 : ℝ) = 0 := by
    rw [literalOmittedZeroPiecewiseAffineProfile_def, ite_eq_right (lt_irrefl _),
      ite_eq_right (not_le_of_gt h0_lt_last)]
    refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hx ↦ ?_
    have hi1 : 1 ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
    have h0_lt_i : (0 : Fin (k + 1)) < i.castSucc := Fin.lt_def.mpr (by simp; omega)
    exact not_le_of_gt (Rat.cast_lt.mpr (hq h0_lt_i)) hx.1
  let u : ℕ → ℝ := fun n ↦ (q 0 : ℝ) - 1 / ((n : ℝ) + 1)
  have hu_lim : Tendsto u atTop (𝓝 (q 0 : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (q 0 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_val (n : ℕ) : literalOmittedZeroPiecewiseAffineProfile k q (u n) = 1 := by
    have hlt : u n < (q 0 : ℝ) := sub_lt_self _ (by positivity)
    rw [literalOmittedZeroPiecewiseAffineProfile_def, ite_eq_left hlt]
  have hlim1 :
      Tendsto (fun n ↦ literalOmittedZeroPiecewiseAffineProfile k q (u n)) atTop (𝓝 1) := by
    simpa only [hu_val] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  have hlim0 :
      Tendsto (fun n ↦ literalOmittedZeroPiecewiseAffineProfile k q (u n)) atTop (𝓝 0) :=
    hat_q0 ▸ hcont.continuousAt.tendsto.comp hu_lim
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

/-- Omitting the $i = 0$ subinterval $[q_0, q_1)$ never yields a continuous cutoff profile in
$\mathcal{D}$ for any $k \ge 1$ and $q \in \mathcal{E}_k$. -/
theorem not_isContCutoffProfile_literalOmittedZeroPiecewiseAffineProfile {k : ℕ}
    {q : Fin (k + 1) → ℚ} (hk : 1 ≤ k) (hq : StrictMono q) :
    ¬ IsContCutoffProfile (literalOmittedZeroPiecewiseAffineProfile k q) :=
  fun h ↦ not_continuous_literalOmittedZeroPiecewiseAffineProfile hk hq h.continuous

end PiecewiseAffineProfiles

/-! ### 2. Families $\mathcal{L}_k$, $\mathcal{L} = \bigcup_{k \ge 1} \mathcal{L}_k$, and
countability -/

section CountableFamilies

/-- Set $\mathcal{L}_k$ of piecewise-affine profiles associated with $q \in \mathcal{E}_k$. -/
def ratPiecewiseAffineSet (k : ℕ) : Set (ℝ → ℝ) :=
  {a | ∃ q ∈ ratIncreasingTuples k, a = ratPiecewiseAffineProfile k q}

lemma ratPiecewiseAffineSet_def (k : ℕ) :
    ratPiecewiseAffineSet k =
      {a | ∃ q ∈ ratIncreasingTuples k, a = ratPiecewiseAffineProfile k q} := rfl

@[simp, grind =]
lemma mem_ratPiecewiseAffineSet_iff {k : ℕ} {a : ℝ → ℝ} :
    a ∈ ratPiecewiseAffineSet k ↔ ∃ q ∈ ratIncreasingTuples k, a = ratPiecewiseAffineProfile k q :=
  Iff.rfl

/-- Union $\mathcal{L} = \bigcup_{k \ge 1} \mathcal{L}_k$ of rational piecewise-affine cutoff
profiles across all $k \ge 1$. -/
def ratPiecewiseAffineUnion : Set (ℝ → ℝ) :=
  ⋃ k ≥ 1, ratPiecewiseAffineSet k

lemma ratPiecewiseAffineUnion_def :
    ratPiecewiseAffineUnion = ⋃ k ≥ 1, ratPiecewiseAffineSet k := rfl

@[simp, grind =]
lemma mem_ratPiecewiseAffineUnion_iff {a : ℝ → ℝ} :
    a ∈ ratPiecewiseAffineUnion ↔ ∃ k ≥ 1, a ∈ ratPiecewiseAffineSet k := by
  simp [ratPiecewiseAffineUnion_def]

/-- Every function in $\mathcal{L}$ belongs to $\mathcal{D}$ (`IsContCutoffProfile`). -/
theorem isContCutoffProfile_of_mem_ratPiecewiseAffineUnion {a : ℝ → ℝ}
    (ha : a ∈ ratPiecewiseAffineUnion) : IsContCutoffProfile a := by
  obtain ⟨k, hk, q, hq, rfl⟩ := mem_ratPiecewiseAffineUnion_iff.mp ha
  exact isContCutoffProfile_ratPiecewiseAffineProfile hk hq

/-- Each family $\mathcal{L}_k$ is nonempty (witnessed by $q_i = i$). -/
theorem nonempty_ratPiecewiseAffineSet (k : ℕ) : (ratPiecewiseAffineSet k).Nonempty :=
  ⟨ratPiecewiseAffineProfile k (fun i ↦ (i : ℚ)), fun i ↦ (i : ℚ),
    fun _ _ hij ↦ Nat.cast_lt.mpr hij, rfl⟩

/-- The union $\mathcal{L} = \bigcup_{k \ge 1} \mathcal{L}_k$ is nonempty. -/
theorem nonempty_ratPiecewiseAffineUnion : ratPiecewiseAffineUnion.Nonempty := by
  obtain ⟨a, ha⟩ := nonempty_ratPiecewiseAffineSet 1
  exact ⟨a, mem_ratPiecewiseAffineUnion_iff.mpr ⟨1, le_rfl, ha⟩⟩

/-- Each family $\mathcal{L}_k$ is countable. -/
theorem countable_ratPiecewiseAffineSet (k : ℕ) : (ratPiecewiseAffineSet k).Countable :=
  (Set.countable_range (ratPiecewiseAffineProfile k)).mono fun _ ha ↦ by
    obtain ⟨q, _, rfl⟩ := ha; exact ⟨q, rfl⟩

/-- The union $\mathcal{L} = \bigcup_{k \ge 1} \mathcal{L}_k$ is countable. -/
theorem countable_ratPiecewiseAffineUnion : ratPiecewiseAffineUnion.Countable :=
  Set.countable_iUnion fun k ↦ Set.countable_iUnion fun _ ↦ countable_ratPiecewiseAffineSet k

end CountableFamilies

/-! ### 3. Guarded uniform metric $d_\infty(f, g)$ -/

section UniformMetric

/-- Guarded uniform profile distance $d_\infty(f, g) = \sup_{x \in \mathbb{R}} |f(x) - g(x)|$
(defaulting to $0$ if $\{|f(x) - g(x)| : x \in \mathbb{R}\}$ is not bounded above). -/
noncomputable def supProfileDist (f g : ℝ → ℝ) : ℝ := by
  classical
  exact if BddAbove (Set.range fun x : ℝ ↦ |f x - g x|) then ⨆ x : ℝ, |f x - g x| else 0

lemma supProfileDist_def (f g : ℝ → ℝ) :
    supProfileDist f g = by
      classical
      exact if BddAbove (Set.range fun x : ℝ ↦ |f x - g x|) then ⨆ x : ℝ, |f x - g x| else 0 := rfl

/-- For $[0, 1]$-valued functions $f$ and $g$, $\{|f(x) - g(x)| : x \in \mathbb{R}\}$ is bounded
above. -/
theorem bddAbove_range_abs_sub_of_mem_Icc {f g : ℝ → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove (Set.range fun x : ℝ ↦ |f x - g x|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [(hf x).2, (hg x).1], by linarith [(hg x).2, (hf x).1]⟩

/-- For $[0, 1]$-valued functions $f$ and $g$, `supProfileDist f g` equals
$\sup_{x \in \mathbb{R}} |f(x) - g(x)|$. -/
theorem supProfileDist_eq_iSup_of_mem_Icc {f g : ℝ → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    supProfileDist f g = ⨆ x : ℝ, |f x - g x| := by
  classical
  rw [supProfileDist_def, ite_eq_left (bddAbove_range_abs_sub_of_mem_Icc hf hg)]

/-- `supProfileDist` is nonnegative everywhere. -/
theorem supProfileDist_nonneg (f g : ℝ → ℝ) : 0 ≤ supProfileDist f g := by
  classical
  rw [supProfileDist_def]
  split_ifs with hb
  · exact (abs_nonneg (f 0 - g 0)).trans (le_ciSup hb 0)
  · exact le_rfl

/-- Pointwise bound $|f(x) - g(x)| \le d_\infty(f, g)$ for $[0, 1]$-valued functions. -/
theorem abs_sub_le_supProfileDist_of_mem_Icc {f g : ℝ → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |f x - g x| ≤ supProfileDist f g := by
  rw [supProfileDist_eq_iSup_of_mem_Icc hf hg]
  exact le_ciSup (bddAbove_range_abs_sub_of_mem_Icc hf hg) x

/-- Characterization $d_\infty(f, g) \le \varepsilon \iff \forall x, |f(x) - g(x)| \le \varepsilon$
for $[0, 1]$-valued functions. -/
theorem supProfileDist_le_iff_of_mem_Icc {f g : ℝ → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} :
    supProfileDist f g ≤ ε ↔ ∀ x : ℝ, |f x - g x| ≤ ε := by
  rw [supProfileDist_eq_iSup_of_mem_Icc hf hg]
  exact ⟨fun h x ↦ (le_ciSup (bddAbove_range_abs_sub_of_mem_Icc hf hg) x).trans h,
    fun h ↦ ciSup_le h⟩

@[simp, grind =]
theorem supProfileDist_self (f : ℝ → ℝ) : supProfileDist f f = 0 := by
  classical
  have hb : BddAbove (Set.range fun x : ℝ ↦ |f x - f x|) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩
  rw [supProfileDist_def, ite_eq_left hb]
  simp

/-- Symmetry $d_\infty(f, g) = d_\infty(g, f)$. -/
theorem supProfileDist_comm (f g : ℝ → ℝ) : supProfileDist f g = supProfileDist g f := by
  classical
  have hfun : (fun x : ℝ ↦ |f x - g x|) = (fun x : ℝ ↦ |g x - f x|) :=
    funext fun x ↦ abs_sub_comm (f x) (g x)
  simp only [supProfileDist_def, hfun]

/-- Triangle inequality for `supProfileDist` on $[0, 1]$-valued functions. -/
theorem supProfileDist_triangle_of_mem_Icc {f g h : ℝ → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    supProfileDist f h ≤ supProfileDist f g + supProfileDist g h :=
  (supProfileDist_le_iff_of_mem_Icc hf hh).mpr fun x ↦
    (abs_sub_le (f x) (g x) (h x)).trans
      (add_le_add (abs_sub_le_supProfileDist_of_mem_Icc hf hg x)
        (abs_sub_le_supProfileDist_of_mem_Icc hg hh x))

end UniformMetric

/-! ### 4. Uniform density of $\mathcal{L}$ in $\mathcal{D}$ and countable enumeration -/

section UniformDensity

private lemma exists_mem_Ico :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {v : Fin (k + 1) → ℝ} {x : ℝ},
      v 0 ≤ x → x < v (Fin.last k) → ∃ i : Fin k, x ∈ Set.Ico (v i.castSucc) (v i.succ)
  | 1, _, v, x, hx0, hxk => ⟨0, hx0, hxk⟩
  | k + 2, _, v, x, hx0, hxk => by
      by_cases hlt : x < v (Fin.last (k + 1)).castSucc
      · obtain ⟨i, hi⟩ := exists_mem_Ico (Nat.succ_pos k) (v := fun j ↦ v j.castSucc) hx0 hlt
        exact ⟨i.castSucc, by simpa only [Fin.castSucc_succ] using hi⟩
      · exact ⟨Fin.last (k + 1), not_lt.mp hlt, by simpa only [Fin.succ_last] using hxk⟩

private lemma exists_rat_approx_level {p : ℝ → ℝ} (hp : IsContCutoffProfile p)
    {k : ℕ} (hk2 : 2 ≤ k) (j : Fin (k + 1)) :
    ∃ q : ℚ, |p (q : ℝ) - (1 - (j : ℝ) / (k : ℝ))| < 1 / (3 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη : 0 < 1 / (3 * (k : ℝ)) := by positivity
  let U : Set ℝ := {y : ℝ | |p y - (1 - (j : ℝ) / (k : ℝ))| < 1 / (3 * (k : ℝ))}
  have hU_open : IsOpen U :=
    isOpen_lt (hp.continuous.sub continuous_const).abs continuous_const
  have hU_ne : U.Nonempty := by
    by_cases hj0 : (j : ℕ) = 0
    · obtain ⟨B, hB⟩ := eventually_atBot.mp
        (hp.tendsto_atBot.eventually (lt_mem_nhds (by linarith : 1 - 1 / (3 * (k : ℝ)) < 1)))
      refine ⟨B, ?_⟩
      have hpB := hB B le_rfl
      have hle1 := hp.le_one B
      change |p B - (1 - (j : ℝ) / (k : ℝ))| < 1 / (3 * (k : ℝ))
      simp only [hj0, Nat.cast_zero, zero_div, sub_zero, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · by_cases hjk : (j : ℕ) = k
      · obtain ⟨B, hB⟩ := eventually_atTop.mp
          (hp.tendsto_atTop.eventually (gt_mem_nhds hη))
        refine ⟨B, ?_⟩
        have hpB := hB B le_rfl
        have hnn := hp.nonneg B
        change |p B - (1 - (j : ℝ) / (k : ℝ))| < 1 / (3 * (k : ℝ))
        simp only [hjk, div_self hk_pos.ne', sub_self, sub_zero, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · have hj_lt : (j : ℕ) < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hjk
        have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        set y : ℝ := 1 - (j : ℝ) / (k : ℝ)
        have hy0 : 0 < y := sub_pos.mpr ((div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hj_lt))
        have hy1 : y < 1 := sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hj_pos) hk_pos)
        obtain ⟨a, ha⟩ := eventually_atBot.mp (hp.tendsto_atBot.eventually (lt_mem_nhds hy1))
        obtain ⟨b, hb⟩ := eventually_atTop.mp (hp.tendsto_atTop.eventually (gt_mem_nhds hy0))
        have hLR : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
        obtain ⟨c, -, hc⟩ := intermediate_value_Icc' hLR hp.continuous.continuousOn
          ⟨(hb _ (le_max_right a b)).le, (ha _ (min_le_left a b)).le⟩
        refine ⟨c, ?_⟩
        change |p c - y| < 1 / (3 * (k : ℝ))
        rw [hc, sub_self, abs_zero]
        exact hη
  exact (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hU_open hU_ne

/-- **Uniform density of $\mathcal{L}$ in $\mathcal{D}$**: for every continuous cutoff profile
$p \in \mathcal{D}$ and every $\varepsilon > 0$, there exists $a \in \mathcal{L}$ with
$d_\infty(a, p) < \varepsilon$. -/
theorem exists_mem_ratPiecewiseAffineUnion_supProfileDist_lt {p : ℝ → ℝ}
    (hp : IsContCutoffProfile p) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ ratPiecewiseAffineUnion, supProfileDist a p < ε := by
  classical
  let k : ℕ := max 2 (⌊2 / ε⌋₊ + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt : 2 / ε < (k : ℝ) :=
    (Nat.lt_floor_add_one (2 / ε)).trans_le
      (by exact_mod_cast le_max_right 2 (⌊2 / ε⌋₊ + 1))
  have h2k_lt : 2 / (k : ℝ) < ε := (div_lt_iff₀ hk_pos).mpr
    (by have := (div_lt_iff₀ hε).mp hk_gt; linarith)
  choose q hq_err using fun j : Fin (k + 1) ↦ exists_rat_approx_level hp hk2 j
  have hq_mono : StrictMono q := by
    intro i j hij
    have hij_nat : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have hgap : (1 : ℝ) / (k : ℝ) ≤ ((j : ℝ) - (i : ℝ)) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij_nat
      linarith
    have hi := abs_lt.mp (hq_err i)
    have hj := abs_lt.mp (hq_err j)
    have hp_lt : p (q j : ℝ) < p (q i : ℝ) := by
      have hdiff : (1 - (i : ℝ) / (k : ℝ)) - (1 - (j : ℝ) / (k : ℝ)) =
          ((j : ℝ) - (i : ℝ)) / (k : ℝ) := by ring
      have h3 : 2 * (1 / (3 * (k : ℝ))) < 1 / (k : ℝ) := by
        have heq3 : 2 * (1 / (3 * (k : ℝ))) = 2 / (3 * (k : ℝ)) := by ring
        rw [heq3, div_lt_div_iff₀ (by positivity) hk_pos]; linarith
      linarith
    by_contra hge
    exact hp_lt.not_ge (hp.antitone (Rat.cast_le.mpr (not_lt.mp hge)))
  let a := ratPiecewiseAffineProfile k q
  have ha_mem : a ∈ ratPiecewiseAffineUnion :=
    mem_ratPiecewiseAffineUnion_iff.mpr ⟨k, hk1, q, hq_mono, rfl⟩
  have ha_prof : IsContCutoffProfile a := isContCutoffProfile_ratPiecewiseAffineProfile hk1 hq_mono
  refine ⟨a, ha_mem, lt_of_le_of_lt ?_ h2k_lt⟩
  rw [supProfileDist_le_iff_of_mem_Icc ha_prof.mem_Icc hp.mem_Icc]
  intro x
  by_cases hx0 : x < (q 0 : ℝ)
  · have ha_eq : a x = 1 := ratPiecewiseAffineProfile_of_lt hk1 hq_mono hx0
    have hq0 := (abs_lt.mp (hq_err 0)).1
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero] at hq0
    have hpx_lo : p (q 0 : ℝ) ≤ p x := hp.antitone hx0.le
    have hpx_hi : p x ≤ 1 := hp.le_one x
    have hbound : 1 / (3 * (k : ℝ)) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith
    rw [ha_eq, abs_le]; constructor <;> linarith
  · by_cases hxk : (q (Fin.last k) : ℝ) ≤ x
    · have ha_eq : a x = 0 := ratPiecewiseAffineProfile_of_ge hk1 hq_mono hxk
      have hqk := (abs_lt.mp (hq_err (Fin.last k))).2
      simp only [Fin.val_last, div_self hk_pos.ne', sub_self, sub_zero] at hqk
      have hpx_hi : p x ≤ p (q (Fin.last k) : ℝ) := hp.antitone hxk
      have hpx_lo : 0 ≤ p x := hp.nonneg x
      have hbound : 1 / (3 * (k : ℝ)) ≤ 2 / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith
      rw [ha_eq, zero_sub, abs_neg, abs_of_nonneg hpx_lo]; linarith
    · obtain ⟨i, hxi⟩ := exists_mem_Ico hk1
        (v := fun j ↦ (q j : ℝ)) (not_lt.mp hx0) (not_le.mp hxk)
      have ha_lo : 1 - (i.succ : ℝ) / (k : ℝ) ≤ a x := by
        rw [← ratPiecewiseAffineProfile_knot hk1 hq_mono i.succ]
        exact ha_prof.antitone hxi.2.le
      have ha_hi : a x ≤ 1 - (i.castSucc : ℝ) / (k : ℝ) := by
        rw [← ratPiecewiseAffineProfile_knot hk1 hq_mono i.castSucc]
        exact ha_prof.antitone hxi.1
      have hp_lo : p (q i.succ : ℝ) ≤ p x := hp.antitone hxi.2.le
      have hp_hi : p x ≤ p (q i.castSucc : ℝ) := hp.antitone hxi.1
      have hqi := abs_lt.mp (hq_err i.castSucc)
      have hqi1 := abs_lt.mp (hq_err i.succ)
      have hstep : (1 - (i.castSucc : ℝ) / (k : ℝ)) - (1 - (i.succ : ℝ) / (k : ℝ)) =
          1 / (k : ℝ) := by
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      have h53 : 1 / (k : ℝ) + 2 * (1 / (3 * (k : ℝ))) ≤ 2 / (k : ℝ) := by
        have h1 : 1 / (k : ℝ) + 2 * (1 / (3 * (k : ℝ))) = 5 / (3 * (k : ℝ)) := by
          field_simp; ring
        rw [h1, div_le_div_iff₀ (by positivity) hk_pos]; linarith
      rw [abs_le]; constructor <;> linarith

/-- Canonical sequence $(a_m)_{m \in \mathbb{N}}$ enumerating the countable dense family
$\mathcal{L} = \bigcup_{k \ge 1} \mathcal{L}_k$. -/
noncomputable def denseContCutoffProfileSeq : ℕ → ℝ → ℝ :=
  Classical.choose
    (countable_ratPiecewiseAffineUnion.exists_eq_range nonempty_ratPiecewiseAffineUnion)

lemma denseContCutoffProfileSeq_def :
    denseContCutoffProfileSeq =
      Classical.choose
        (countable_ratPiecewiseAffineUnion.exists_eq_range nonempty_ratPiecewiseAffineUnion) := rfl

/-- The range of `denseContCutoffProfileSeq` is $\mathcal{L}$. -/
@[simp, grind =]
theorem range_denseContCutoffProfileSeq :
    Set.range denseContCutoffProfileSeq = ratPiecewiseAffineUnion :=
  (Classical.choose_spec
    (countable_ratPiecewiseAffineUnion.exists_eq_range nonempty_ratPiecewiseAffineUnion)).symm

/-- Every profile $a_m$ in `denseContCutoffProfileSeq` belongs to $\mathcal{L}$. -/
theorem denseContCutoffProfileSeq_mem_ratPiecewiseAffineUnion (m : ℕ) :
    denseContCutoffProfileSeq m ∈ ratPiecewiseAffineUnion := by
  rw [← range_denseContCutoffProfileSeq]; exact Set.mem_range_self m

/-- Every profile $a_m$ in `denseContCutoffProfileSeq` belongs to $\mathcal{D}$. -/
theorem isContCutoffProfile_denseContCutoffProfileSeq (m : ℕ) :
    IsContCutoffProfile (denseContCutoffProfileSeq m) :=
  isContCutoffProfile_of_mem_ratPiecewiseAffineUnion
    (denseContCutoffProfileSeq_mem_ratPiecewiseAffineUnion m)

/-- Uniform density of $(a_m)_{m \in \mathbb{N}}$ in $\mathcal{D}$: every $p \in \mathcal{D}$ is
approximated within any $\varepsilon > 0$ in $d_\infty$ by some $a_m$. -/
theorem exists_supProfileDist_denseContCutoffProfileSeq_lt {p : ℝ → ℝ}
    (hp : IsContCutoffProfile p) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, supProfileDist (denseContCutoffProfileSeq m) p < ε := by
  obtain ⟨a, ha, hlt⟩ := exists_mem_ratPiecewiseAffineUnion_supProfileDist_lt hp hε
  obtain ⟨m, rfl⟩ := range_denseContCutoffProfileSeq ▸ ha
  exact ⟨m, hlt⟩

/-- Intended-domain witness: `logisticCutoffProfile` is uniformly approximated by $(a_m)$. -/
theorem exists_supProfileDist_denseContCutoffProfileSeq_logisticCutoffProfile_lt {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m : ℕ, supProfileDist (denseContCutoffProfileSeq m) logisticCutoffProfile < ε :=
  exists_supProfileDist_denseContCutoffProfileSeq_lt isContCutoffProfile_logisticCutoffProfile hε

end UniformDensity

end Papers.arxiv_2509_23069
