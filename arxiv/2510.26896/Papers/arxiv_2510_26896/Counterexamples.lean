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
# Counterexamples for Source Discrepancies (`arXiv:2510.26896v1`)

This module formalizes compiling genuine-carrier counterexamples for the five mathematical
notes in Cristina Gheorghe, "Admissible perturbations of a multivalued Picard operator:
Ćirić contraction condition; fixed point and stability results" (`arXiv:2510.26896v1`), documented
under `## Formalization Notes` in `Papers/arxiv-2510.26896/README.md`.

## Main declarations

- `Papers.«arxiv-2510.26896».counterexample_example1_not_ciric`:
  $T(x) = [-x^2, x^2]$ on $[-8/9, 8/9] \subseteq \mathbb{R}$ is not a multivalued Ćirić
  contraction.
- `Papers.«arxiv-2510.26896».counterexample_example3_no_singleton_hausdorff_ratio`,
  `Papers.«arxiv-2510.26896».counterexample_example2_no_singleton_hausdorff_ratio`:
  for the piecewise square-root correspondence on $[1/4, 4]$ and any $\lambda \in (1/2, 1)$
  (in particular $\lambda = 3/4$), no $l \in (0, 1)$ satisfies
  $H(T(x), \{1\}) \le l H(T_W(x), \{1\})$ at $x = 1/4$.
- `Papers.«arxiv-2510.26896».counterexample_ostrowski_off_diagonal_gap`:
  diagonal gap comparison $D(x, T_G(x)) \le L D(x, T(x))$ does not imply the off-diagonal bound
  $D(y, T_G(x)) \le L D(y, T(x))$ for $y \neq x$.
- `Papers.«arxiv-2510.26896».counterexample_takahashi_quasiContraction_of_iii`:
  condition `(iii)` ($D(x, T_W(x)) \le L D(x, T(x))$) together with $T_W$ being Ćirić and
  $\mathrm{SFix}(T) \neq \emptyset$ does not imply that $T$ is a multivalued quasi-contraction.
- `Papers.«arxiv-2510.26896».counterexample_combined_ciric_reich_rus`:
  the combined Ćirić–Reich–Rus contraction condition under $\alpha + 2\beta < 1$ alone does not
  force $\mathrm{SFix}(T)$ to be a singleton (sharpened to $\alpha + 2\beta + 2\gamma < 1$ in
  `remark_combined_ciric_reich_rus`).

## Source correspondence

- Note 1 (`main.tex:190–194`, Example 1): `counterexample_example1_not_ciric`.
- Note 2 (`main.tex:350–352` and `main.tex:820–822`, Examples 2 and 3):
  `counterexample_example3_no_singleton_hausdorff_ratio`,
  `counterexample_example2_no_singleton_hausdorff_ratio`.
- Note 3 (`main.tex:547`, Ostrowski stability proof):
  `counterexample_ostrowski_off_diagonal_gap`.
- Note 4 (`main.tex:769–783`, Takahashi quasi-contraction theorem):
  `counterexample_takahashi_quasiContraction_of_iii`.
- Note 5 (`main.tex:607–614`, Combined Ćirić–Reich–Rus remark):
  `counterexample_combined_ciric_reich_rus`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2510.26896/README.md` for detailed discussion of
each note and links to the repaired results in `Section2.lean`, `Section3.lean`, and
`Examples.lean`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2510_26896

/-! ### Note 1: Quadratic Interval Correspondence on $[-8/9, 8/9]$ -/

/-- On $X = [-8/9, 8/9] \subseteq \mathbb{R}$, the multivalued operator $T(x) = [-x^2, x^2]$ is
not a multivalued Ćirić contraction for any $\alpha, \beta, \gamma \ge 0$ with
$\alpha + \beta + \gamma < 1$. -/
theorem counterexample_example1_not_ciric :
    ¬ ∃ α β γ : ℝ,
      Metric.IsMultivaluedCiricWith α β γ
        (fun x : Set.Icc (-8 / 9 : ℝ) (8 / 9) ↦
          {y : Set.Icc (-8 / 9 : ℝ) (8 / 9) | (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2)}) := by
  rintro ⟨α, β, γ, hT⟩
  let X := Set.Icc (-8 / 9 : ℝ) (8 / 9)
  let T : X → Set X := fun x ↦
    {y : X | (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2)}
  have hfin : ∀ a b : X, Metric.hausdorffEDist (T a) (T b) ≠ ⊤ := fun a b ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hT.nonempty a) (hT.nonempty b)
      Metric.isBounded_of_compactSpace Metric.isBounded_of_compactSpace
  let x0 : X := ⟨0, by dsimp [X]; constructor <;> norm_num⟩
  let x8 : X := ⟨8 / 9, by dsimp [X]; constructor <;> norm_num⟩
  let x7 : X := ⟨7 / 9, by dsimp [X]; constructor <;> norm_num⟩
  let p64 : X := ⟨64 / 81, by dsimp [X]; constructor <;> norm_num⟩
  let p49 : X := ⟨49 / 81, by dsimp [X]; constructor <;> norm_num⟩
  have hx0_mem0 : x0 ∈ T x0 := by dsimp [T, x0]; constructor <;> norm_num
  have hx0_mem8 : x0 ∈ T x8 := by dsimp [T, x0, x8]; constructor <;> norm_num
  have hp64_mem8 : p64 ∈ T x8 := by dsimp [T, p64, x8]; constructor <;> norm_num
  have hp49_mem7 : p49 ∈ T x7 := by dsimp [T, p49, x7]; constructor <;> norm_num
  have hx7_mem8 : x7 ∈ T x8 := by dsimp [T, x7, x8]; constructor <;> norm_num
  have hD_p64_0 : (64 / 81 : ℝ) ≤ Metric.infDist p64 (T x0) := by
    refine (Metric.le_infDist (hT.nonempty x0)).mpr fun z hz ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    have hz0 : (z : ℝ) = 0 := by
      have hlo : (0 : ℝ) ≤ (z : ℝ) := by simpa [x0] using hz.1
      have hhi : (z : ℝ) ≤ 0 := by simpa [x0] using hz.2
      linarith
    rw [hz0, sub_zero, abs_of_nonneg (by dsimp [p64]; norm_num)]
  have hH_08 : (64 / 81 : ℝ) ≤ Metric.hausdorffDist (T x0) (T x8) := by
    rw [Metric.hausdorffDist_comm]
    exact hD_p64_0.trans (Metric.infDist_le_hausdorffDist_of_mem hp64_mem8 (hfin x8 x0))
  have hd_08 : dist x0 x8 = 8 / 9 := by
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp [x0, x8]; norm_num
  have hD_0_T8 : Metric.infDist x0 (T x8) ≤ 0 := by
    simpa using Metric.infDist_le_dist_of_mem (x := x0) hx0_mem8
  have hD_8_T0 : Metric.infDist x8 (T x0) ≤ 8 / 9 := by
    calc Metric.infDist x8 (T x0) ≤ dist x8 x0 := Metric.infDist_le_dist_of_mem hx0_mem0
      _ = 8 / 9 := by rw [dist_comm, hd_08]
  have hc_08 : Metric.hausdorffDist (T x0) (T x8) ≤
      α * dist x0 x8 + β * Metric.infDist x0 (T x8) + γ * Metric.infDist x8 (T x0) :=
    hT.hausdorffDist_le x0 x8
  rw [hd_08] at hc_08
  have hα := hT.alpha_nonneg
  have hβ := hT.beta_nonneg
  have hγ := hT.gamma_nonneg
  have hsum := hT.sum_lt_one
  have hαγ : 8 / 9 ≤ α + γ := by nlinarith
  have hD_p64_7 : (15 / 81 : ℝ) ≤ Metric.infDist p64 (T x7) := by
    refine (Metric.le_infDist (hT.nonempty x7)).mpr fun z hz ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    have hz_hi : (z : ℝ) ≤ 49 / 81 := by
      have h := hz.2
      dsimp [x7] at h
      linarith
    rw [abs_of_nonneg (by dsimp [p64]; linarith)]
    dsimp [p64]; linarith
  have hH_87 : (15 / 81 : ℝ) ≤ Metric.hausdorffDist (T x8) (T x7) :=
    hD_p64_7.trans (Metric.infDist_le_hausdorffDist_of_mem hp64_mem8 (hfin x8 x7))
  have hd_87 : dist x8 x7 = 1 / 9 := by
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp [x8, x7]; norm_num
  have hD_8_T7 : Metric.infDist x8 (T x7) ≤ 23 / 81 := by
    calc Metric.infDist x8 (T x7) ≤ dist x8 p49 := Metric.infDist_le_dist_of_mem hp49_mem7
      _ = 23 / 81 := by rw [Subtype.dist_eq, Real.dist_eq]; dsimp [x8, p49]; norm_num
  have hD_7_T8 : Metric.infDist x7 (T x8) = 0 := Metric.infDist_zero_of_mem hx7_mem8
  have hc_87 : Metric.hausdorffDist (T x8) (T x7) ≤
      α * dist x8 x7 + β * Metric.infDist x8 (T x7) + γ * Metric.infDist x7 (T x8) :=
    hT.hausdorffDist_le x8 x7
  rw [hd_87, hD_7_T8] at hc_87
  nlinarith

/-! ### Note 2: Singleton Hausdorff Ratio in Examples 2 and 3 -/

/-- For the piecewise square-root operator $T$ on $X = [1/4, 4]$ and its affine perturbation
$T_W(x) = \lambda x + (1 - \lambda) T(x)$ with any $\lambda \in (1/2, 1)$, there is no
$l \in (0, 1)$ satisfying $H(T(x), \{1\}) \le l H(T_W(x), \{1\})$ for all $x \in X$
(at $x = 1/4$, $H(T(1/4), \{1\}) = 1$ whereas $H(T_W(1/4), \{1\}) = \frac{3}{4}\lambda \le 3/4$). -/
theorem counterexample_example3_no_singleton_hausdorff_ratio
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    let X := Set.Icc (1 / 4 : ℝ) 4
    let xOne : X := ⟨1, by constructor <;> norm_num⟩
    let T : X → Set X := fun x ↦
      {y : X | (y : ℝ) ∈ if (x : ℝ) < 1 then Set.Icc (1 : ℝ) (Real.sqrt (x : ℝ))⁻¹
                         else Set.Icc (1 : ℝ) (Real.sqrt (x : ℝ))}
    let hX : Convex ℝ (Set.Icc (1 / 4 : ℝ) 4) := convex_Icc (1 / 4 : ℝ) 4
    let hlam01 : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hlam.1], hlam.2⟩
    let G : X → X → X := fun a b ↦
      ⟨lam * (a : ℝ) + (1 - lam) * (b : ℝ),
        hX a.2 b.2 hlam01.1.le (sub_nonneg.mpr hlam01.2.le) (add_sub_cancel lam 1)⟩
    ¬ ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
      Metric.hausdorffDist (T x) {xOne} ≤
        l * Metric.hausdorffDist (Function.admissiblePerturb G T x) {xOne} := by
  intro X xOne T hX hlam01 G
  rintro ⟨l, hl, hle⟩
  let xQuarter : X := ⟨1 / 4, by dsimp [X]; constructor <;> norm_num⟩
  let xTwo : X := ⟨2, by dsimp [X]; constructor <;> norm_num⟩
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have hT_quarter : ∀ y : X, y ∈ T xQuarter ↔ (y : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
    intro y
    have hlt : (xQuarter : ℝ) < 1 := by dsimp [xQuarter]; norm_num
    simp only [T, Set.mem_ofPred_eq, hlt, ↓reduceIte]
    have hq : (xQuarter : ℝ) = 1 / 4 := rfl
    rw [hq, hsqrt]
    norm_num
  have hxOne_mem : xOne ∈ T xQuarter := (hT_quarter xOne).mpr ⟨le_rfl, by dsimp [xOne]; norm_num⟩
  have hxTwo_mem : xTwo ∈ T xQuarter := (hT_quarter xTwo).mpr ⟨by dsimp [xTwo]; norm_num, le_rfl⟩
  have hne_T : (T xQuarter).Nonempty := ⟨xOne, hxOne_mem⟩
  have hfin_T : Metric.hausdorffEDist (T xQuarter) {xOne} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_T (Set.singleton_nonempty xOne)
      Metric.isBounded_of_compactSpace Metric.isBounded_of_compactSpace
  have hH_T_ge : (1 : ℝ) ≤ Metric.hausdorffDist (T xQuarter) {xOne} := by
    have hD : Metric.infDist xTwo {xOne} = 1 := by
      rw [Metric.infDist_singleton, Subtype.dist_eq, Real.dist_eq]
      dsimp [xTwo, xOne]; norm_num
    calc (1 : ℝ) = Metric.infDist xTwo {xOne} := hD.symm
      _ ≤ Metric.hausdorffDist (T xQuarter) {xOne} :=
          Metric.infDist_le_hausdorffDist_of_mem hxTwo_mem hfin_T
  have hbound_elem : ∀ y ∈ T xQuarter, dist (G xQuarter y) xOne ≤ 3 / 4 := by
    intro y hy
    rcases (hT_quarter y).mp hy with ⟨hy1, hy2⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [G, xQuarter, xOne]
    have hlam_lo : 1 / 2 < lam := hlam.1
    have hlam_hi : lam < 1 := hlam.2
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have hH_TG_le :
      Metric.hausdorffDist (Function.admissiblePerturb G T xQuarter) {xOne} ≤ 3 / 4 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
    · intro u hu
      rcases Function.mem_admissiblePerturb_iff.mp hu with ⟨y, hy, rfl⟩
      exact ⟨xOne, Set.mem_singleton xOne, hbound_elem y hy⟩
    · intro v hv
      rw [Set.mem_singleton_iff.mp hv]
      exact ⟨G xQuarter xOne, Function.mem_admissiblePerturb_iff.mpr ⟨xOne, hxOne_mem, rfl⟩,
        (dist_comm xOne (G xQuarter xOne)).trans_le (hbound_elem xOne hxOne_mem)⟩
  have hq := hle xQuarter
  have hH_TG_nonneg : 0 ≤ Metric.hausdorffDist (Function.admissiblePerturb G T xQuarter) {xOne} :=
    Metric.hausdorffDist_nonneg
  nlinarith [hl.1, hl.2]

/-- Specialization of `counterexample_example3_no_singleton_hausdorff_ratio` to Example 2
($\lambda = 3/4$): no $l \in (0, 1)$ satisfies $H(T(x), \{1\}) \le l H(T_G(x), \{1\})$ on
$[1/4, 4]$. -/
theorem counterexample_example2_no_singleton_hausdorff_ratio :
    let X := Set.Icc (1 / 4 : ℝ) 4
    let T : X → Set X := fun x ↦
      {y : X | (y : ℝ) ∈ if (x : ℝ) < 1 then Set.Icc (1 : ℝ) (Real.sqrt (x : ℝ))⁻¹
                         else Set.Icc (1 : ℝ) (Real.sqrt (x : ℝ))}
    let G : X → X → X := fun a b ↦
      ⟨(3 / 4 : ℝ) * (a : ℝ) + (1 - (3 / 4 : ℝ)) * (b : ℝ),
        by dsimp [X]; constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2]⟩
    ¬ ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
      Metric.hausdorffDist (T x) {(⟨1, by constructor <;> norm_num⟩ : X)} ≤
        l * Metric.hausdorffDist (Function.admissiblePerturb G T x)
          {(⟨1, by constructor <;> norm_num⟩ : X)} :=
  counterexample_example3_no_singleton_hausdorff_ratio (by constructor <;> norm_num)

/-! ### Note 3: Off-Diagonal Gap Step in Ostrowski Stability -/

/-- On $X = \mathbb{R}$ with $T(x) = \{0\}$ and admissible perturbation map
$G(x, y) = \frac{1}{2}x + \frac{1}{2}y$ (so $T_G(x) = \{\frac{1}{2}x\}$), all hypotheses of the
Ostrowski stability theorem hold including condition `(iii)` ($D(x, T_G(x)) \le L D(x, T(x))$
with $L = 1$), yet the off-diagonal inequality $D(y, T_G(x)) \le L D(y, T(x))$ fails at
$y = 0, x = 2$ ($1 \not\le 0$). -/
theorem counterexample_ostrowski_off_diagonal_gap :
    let T : ℝ → Set ℝ := fun _ ↦ {0}
    let G : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y
    Function.IsAdmissiblePerturbMap G ∧
      (∀ x : ℝ, (T x).Nonempty ∧ IsClosed (T x)) ∧
      Function.strictMultivaluedFixedPoints T = {0} ∧
      Metric.IsMultivaluedCiricWith (1 / 2) 0 0 (Function.admissiblePerturb G T) ∧
      (∀ x : ℝ,
        Metric.infDist x (Function.admissiblePerturb G T x) ≤ 1 * Metric.infDist x (T x)) ∧
      ¬ (∀ y x : ℝ,
        Metric.infDist y (Function.admissiblePerturb G T x) ≤ 1 * Metric.infDist y (T x)) := by
  intro T G
  have hTG : ∀ x : ℝ, Function.admissiblePerturb G T x = {(1 / 2 : ℝ) * x} := by
    intro x
    ext z
    simp [T, G]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Function.isAdmissiblePerturbMap_iff.mpr
      ⟨fun x ↦ by dsimp [G]; ring, fun x y h ↦ by dsimp [G] at h; linarith⟩
  · exact fun _ ↦ ⟨Set.singleton_nonempty 0, isClosed_singleton⟩
  · ext x
    simp only [Function.mem_strictMultivaluedFixedPoints, Set.mem_singleton_iff, T]
    constructor
    · intro hx
      have h0 : (0 : ℝ) ∈ ({x} : Set ℝ) := by rw [← hx]; exact Set.mem_singleton 0
      exact (Set.mem_singleton_iff.mp h0).symm
    · rintro rfl; rfl
  · refine Metric.isMultivaluedCiricWith_iff.mpr
      ⟨fun x ↦ by rw [hTG]; exact Set.singleton_nonempty _, by norm_num, le_rfl, le_rfl,
        by norm_num, fun x y ↦ ?_⟩
    rw [hTG x, hTG y, Metric.hausdorffEDist_singleton]
    simp only [ENNReal.ofReal_zero, zero_mul, add_zero]
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      show (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y = (1 / 2 : ℝ) * (x - y) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro x
    rw [hTG x]
    dsimp [T]
    rw [Metric.infDist_singleton, Metric.infDist_singleton, Real.dist_eq, Real.dist_eq, sub_zero,
      show x - (1 / 2 : ℝ) * x = (1 / 2 : ℝ) * x by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_nonneg x]
  · intro h
    have h02 := h 0 2
    rw [hTG 2] at h02
    dsimp [T] at h02
    rw [Metric.infDist_singleton, Metric.infDist_singleton, Real.dist_eq, Real.dist_eq] at h02
    norm_num at h02

/-! ### Note 4: Takahashi Quasi-Contraction Theorem under Condition `(iii)` Alone -/

/-- On $X = \mathbb{R}$ with the affine Takahashi convex structure at $\lambda = 1/2$, the
operator $T(x) = \{0, -2x\}$ has nonempty closed values, $\mathrm{SFix}(T) = \{0\}$, a
$(1/2)$-contractive perturbation $T_W(x) = \{x/2, -x/2\}$, and satisfies condition `(iii)`
($D(x, T_W(x)) \le 1 \cdot D(x, T(x))$), yet $T$ is not a multivalued quasi-contraction since
$H(T(1), \{0\}) = 2 > l \cdot 1$ for every $l \in (0, 1)$. -/
theorem counterexample_takahashi_quasiContraction_of_iii :
    let W := Metric.TakahashiConvexStructure.ofNormedSpace ℝ
    let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let G : ℝ → ℝ → ℝ := fun x y ↦ W.combo x y t
    let T : ℝ → Set ℝ := fun x ↦ {0, -2 * x}
    Function.IsAdmissiblePerturbMap G ∧
      (∀ x : ℝ, (T x).Nonempty ∧ IsClosed (T x)) ∧
      Function.strictMultivaluedFixedPoints T = {0} ∧
      Metric.IsMultivaluedCiricWith (1 / 2) 0 0 (Function.admissiblePerturb G T) ∧
      (∀ x : ℝ,
        Metric.infDist x (Function.admissiblePerturb G T x) ≤ 1 * Metric.infDist x (T x)) ∧
      ¬ Metric.IsMultivaluedQuasiContraction T := by
  intro W t G T
  have hG_eq : ∀ x y : ℝ, G x y = (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y := by
    intro x y
    dsimp [G, t]
    rw [Metric.TakahashiConvexStructure.ofNormedSpace_combo, smul_eq_mul, smul_eq_mul]
    norm_num
  have hTG_mem : ∀ x z : ℝ,
      z ∈ Function.admissiblePerturb G T x ↔ z = (1 / 2 : ℝ) * x ∨ z = -(1 / 2 : ℝ) * x := by
    intro x z
    rw [Function.mem_admissiblePerturb_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hG_eq]
      rcases Set.mem_insert_iff.mp hu with rfl | hu2
      · left; ring
      · rw [Set.mem_singleton_iff.mp hu2]; right; ring
    · rintro (rfl | rfl)
      · exact ⟨0, Set.mem_insert 0 _, by rw [hG_eq]; ring⟩
      · exact ⟨-2 * x, Set.mem_insert_of_mem 0 (Set.mem_singleton _), by rw [hG_eq]; ring⟩
  have hT_ne : ∀ x : ℝ, (T x).Nonempty := fun x ↦ ⟨0, Set.mem_insert 0 _⟩
  have hTG_ne : ∀ x : ℝ, (Function.admissiblePerturb G T x).Nonempty :=
    Function.admissiblePerturb_nonempty G hT_ne
  have hsfix : Function.strictMultivaluedFixedPoints T = {0} := by
    ext x
    simp only [Function.mem_strictMultivaluedFixedPoints, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 : (0 : ℝ) ∈ ({x} : Set ℝ) := by
        rw [← hx]
        exact Set.mem_insert 0 _
      exact (Set.mem_singleton_iff.mp h0).symm
    · rintro rfl
      ext y
      simp [T]
  refine ⟨?_, ?_, hsfix, ?_, ?_, ?_⟩
  · exact W.isAdmissiblePerturbMap (by dsimp [t]; norm_num)
  · intro x
    refine ⟨hT_ne x, ?_⟩
    exact ((Set.finite_singleton (-2 * x)).insert 0).isClosed
  · refine Metric.isMultivaluedCiricWith_of_hausdorffDist hTG_ne ?_ (by norm_num) le_rfl le_rfl
      (by norm_num) fun x y ↦ ?_
    · intro x y
      have hsub : ∀ z : ℝ, Function.admissiblePerturb G T z ⊆
          Set.Icc (-|(1 / 2 : ℝ) * z|) (|(1 / 2 : ℝ) * z|) := by
        intro z w hw
        rcases (hTG_mem z w).mp hw with rfl | rfl
        · exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [show -(1 / 2 : ℝ) * z = -((1 / 2 : ℝ) * z) by ring]
          exact ⟨neg_le_neg (le_abs_self _), neg_le_abs _⟩
      exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hTG_ne x) (hTG_ne y)
        ((Metric.isBounded_Icc _ _).subset (hsub x))
        ((Metric.isBounded_Icc _ _).subset (hsub y))
    · simp only [zero_mul, add_zero]
      refine Metric.hausdorffDist_le_of_mem_dist
        (mul_nonneg (by norm_num) dist_nonneg) ?_ ?_
      · intro u hu
        rcases (hTG_mem x u).mp hu with rfl | rfl
        · refine ⟨(1 / 2 : ℝ) * y, (hTG_mem y _).mpr (Or.inl rfl), ?_⟩
          rw [Real.dist_eq, Real.dist_eq,
            show (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y = (1 / 2 : ℝ) * (x - y) by ring,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        · refine ⟨-(1 / 2 : ℝ) * y, (hTG_mem y _).mpr (Or.inr rfl), ?_⟩
          rw [Real.dist_eq, Real.dist_eq,
            show -(1 / 2 : ℝ) * x - -(1 / 2 : ℝ) * y = -(1 / 2 : ℝ) * (x - y) by ring,
            abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      · intro v hv
        rcases (hTG_mem y v).mp hv with rfl | rfl
        · refine ⟨(1 / 2 : ℝ) * x, (hTG_mem x _).mpr (Or.inl rfl), ?_⟩
          rw [Real.dist_eq, Real.dist_eq,
            show (1 / 2 : ℝ) * y - (1 / 2 : ℝ) * x = -(1 / 2 : ℝ) * (x - y) by ring,
            abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        · refine ⟨-(1 / 2 : ℝ) * x, (hTG_mem x _).mpr (Or.inr rfl), ?_⟩
          rw [Real.dist_eq, Real.dist_eq,
            show -(1 / 2 : ℝ) * y - -(1 / 2 : ℝ) * x = (1 / 2 : ℝ) * (x - y) by ring,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro x
    have h1 : Metric.infDist x (Function.admissiblePerturb G T x) ≤ (1 / 2 : ℝ) * |x| := by
      calc Metric.infDist x (Function.admissiblePerturb G T x)
          ≤ dist x ((1 / 2 : ℝ) * x) :=
            Metric.infDist_le_dist_of_mem ((hTG_mem x _).mpr (Or.inl rfl))
        _ = (1 / 2 : ℝ) * |x| := by
            rw [Real.dist_eq, show x - (1 / 2 : ℝ) * x = (1 / 2 : ℝ) * x by ring,
              abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h2 : |x| ≤ Metric.infDist x (T x) := by
      refine (Metric.le_infDist (hT_ne x)).mpr fun z hz ↦ ?_
      rw [Real.dist_eq]
      rcases Set.mem_insert_iff.mp hz with rfl | hz2
      · rw [sub_zero]
      · rw [Set.mem_singleton_iff.mp hz2, show x - -2 * x = 3 * x by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        linarith [abs_nonneg x]
    linarith [abs_nonneg x]
  · rintro ⟨⟨xStar, hxStar⟩, l, hl, hle⟩
    have hxStar_eq : xStar = 0 := by simpa [hsfix] using hxStar
    have h1 := hle xStar hxStar 1
    rw [hxStar_eq] at h1
    have hmem : (-2 : ℝ) ∈ T 1 := by
      dsimp [T]
      exact Set.mem_insert_of_mem 0 (by norm_num)
    have h2 : edist (-2 : ℝ) 0 ≤ Metric.hausdorffEDist (T 1) {0} := by
      rw [← Metric.infEDist_singleton]
      exact Metric.infEDist_le_hausdorffEDist_of_mem hmem
    have h3 : edist (-2 : ℝ) 0 ≤ ENNReal.ofReal l * edist (1 : ℝ) 0 := h2.trans h1
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hl.1.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl.1.le dist_nonneg)] at h3
    rw [Real.dist_eq, Real.dist_eq] at h3
    norm_num at h3
    linarith [hl.2]

/-! ### Note 5: Combined Ćirić–Reich–Rus Contraction Condition without `+ 2γ` -/

/-- On $X = \mathbb{R}$ with $T(x) = \{x\}$ and admissible perturbation map
$G(x, y) = \frac{1}{2}x + \frac{1}{2}y$ (so $T_G(x) = \{x\}$), taking $(\alpha, \beta, \gamma) =
(1/2, 1/8, 1/2)$ gives $\alpha, \beta, \gamma > 0$, $\alpha + 2\beta = 3/4 < 1$, and
$H(T_G(x), T_G(y)) = d(x, y) \le \frac{1}{2} d(x, y) + \frac{1}{8}(0 + 0) +
\frac{1}{2}(d(x, y) + d(y, x)) = \frac{3}{2} d(x, y)$ for all $x, y \in \mathbb{R}$,
yet $\mathrm{SFix}(T) = \mathbb{R} \neq \{x^*\}$ for every $x^* \in \mathbb{R}$. -/
theorem counterexample_combined_ciric_reich_rus :
    let T : ℝ → Set ℝ := fun x ↦ {x}
    let G : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 8
    let γ : ℝ := 1 / 2
    Function.IsAdmissiblePerturbMap G ∧
      (∀ x : ℝ, (T x).Nonempty ∧ IsClosed (T x)) ∧
      (Function.strictMultivaluedFixedPoints T).Nonempty ∧
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + 2 * β < 1 ∧
      (∀ x y : ℝ,
        Metric.hausdorffEDist (Function.admissiblePerturb G T x)
            (Function.admissiblePerturb G T y) ≤
          ENNReal.ofReal α * edist x y +
            ENNReal.ofReal β *
              (Metric.infEDist x (Function.admissiblePerturb G T x) +
                Metric.infEDist y (Function.admissiblePerturb G T y)) +
            ENNReal.ofReal γ *
              (Metric.infEDist x (Function.admissiblePerturb G T y) +
                Metric.infEDist y (Function.admissiblePerturb G T x))) ∧
      ¬ ∃ xStar : ℝ, Function.strictMultivaluedFixedPoints T = {xStar} := by
  intro T G α β γ
  have hTG : ∀ x : ℝ, Function.admissiblePerturb G T x = {x} := fun x ↦ by
    ext z
    simp only [T, G, Function.mem_admissiblePerturb_iff, Set.mem_singleton_iff,
      exists_eq_left]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact Function.isAdmissiblePerturbMap_iff.mpr
      ⟨fun x ↦ by dsimp [G]; ring, fun x y h ↦ by dsimp [G] at h; linarith⟩
  · exact fun x ↦ ⟨Set.singleton_nonempty x, isClosed_singleton⟩
  · exact ⟨0, by simp [Function.mem_strictMultivaluedFixedPoints, T]⟩
  · intro x y
    rw [hTG x, hTG y, Metric.hausdorffEDist_singleton, Metric.infEDist_singleton,
      Metric.infEDist_singleton, Metric.infEDist_singleton, Metric.infEDist_singleton,
      edist_self, edist_self, add_zero, mul_zero, add_zero, edist_comm y x]
    have hcoeff : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2 : ℝ) +
        ENNReal.ofReal (1 / 2 : ℝ) * (1 + 1) := by
      have h12 : ENNReal.ofReal (1 / 2 : ℝ) * (1 + 1) = 1 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [h12]
      exact le_add_of_nonneg_left bot_le
    calc edist x y
        = (1 : ℝ≥0∞) * edist x y := (one_mul _).symm
      _ ≤ (ENNReal.ofReal (1 / 2 : ℝ) +
            ENNReal.ofReal (1 / 2 : ℝ) * (1 + 1)) * edist x y :=
          mul_le_mul_of_nonneg_right hcoeff bot_le
      _ = ENNReal.ofReal α * edist x y +
            ENNReal.ofReal γ * (edist x y + edist x y) := by
          dsimp [α, γ]; ring
  · rintro ⟨xStar, hxStar⟩
    have h0 : (0 : ℝ) ∈ ({xStar} : Set ℝ) := by
      rw [← hxStar]
      simp [Function.mem_strictMultivaluedFixedPoints, T]
    have h1 : (1 : ℝ) ∈ ({xStar} : Set ℝ) := by
      rw [← hxStar]
      simp [Function.mem_strictMultivaluedFixedPoints, T]
    rw [Set.mem_singleton_iff] at h0 h1
    linarith

end Papers.arxiv_2510_26896
