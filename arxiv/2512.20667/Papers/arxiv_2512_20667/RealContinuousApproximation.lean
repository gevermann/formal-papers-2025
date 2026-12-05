module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Font, Sergio Macario, "Best
   approximation results for fuzzy-number-valued continuous functions", arXiv:2512.20667 (v1),
   https://arxiv.org/abs/2512.20667v1, DOI: https://doi.org/10.3390/axioms12020192. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.FuzzyNumber.Metric
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Semicontinuity.Michael

/-!
# Best Approximation of Fuzzy-Number-Valued Functions by Real-Valued Continuous Functions

This module formalizes Section 4 (Definitions 4.1, 4.3, 4.4, 4.5, Remarks 4.2 and 4.6, and
Theorem 4.7) of Font and Macario (`arXiv:2512.20667v1`), establishing:

1. The core distance `coreDist f F` ($D(f, F)$) and $\lambda$-level distances `levelDist f F lam`
   ($D_\lambda(f, F)$) between $f \in C(K, \mathbb{E}^1)$ and $F \in C(K, \mathbb{R})$, their
   endpoint max-formula, antitonicity in $\lambda$, and extremal identities at $\lambda = 1$
   and $\lambda = 0$.
2. The $\lambda$-level distance `levelDistToContinuous f lam` ($D_\lambda(f, C(K))$), pointwise
   $\lambda$-level radius `pointwiseLevelRadius f lam x`, and global $\lambda$-level radius
   `levelRadius f lam`, specializing at $\lambda = 1$ to `distToContinuous f` ($D(f, C(K))$),
   `pointwiseRadius f x` ($\mathrm{rad}(x, f) = (f(x)^+(1) - f(x)^-(1)) / 2$), and `radius f`
   ($\mathrm{rad}(f)$), together with the lower bound $\mathrm{rad}_\lambda(f) \le D_\lambda(f,
   C(K))$.
3. Existence of a best continuous real-valued approximation $F_0 \in C(K, \mathbb{R})$ at any
   level $\lambda \in [0, 1]$ (`exists_best_continuous_approx_level`) via Michael's selection
   theorem (`LowerHemicontinuous.exists_continuous_selection`), yielding both the core case
   $\lambda = 1$ (`exists_best_continuous_approx`, Theorem 4.7) and the support case $\lambda = 0$
   (`exists_best_continuous_approx_support`, Remark 4.2), illustrated on the non-crisp map
   `tentScaled` whose core collapses (`radius tentScaled = 0`) while its support radius remains
   positive (`levelRadius tentScaled 0 = 2`).

## Main declarations

- `Papers.arxiv_2512_20667.pointwiseLevelDist`, `Papers.arxiv_2512_20667.levelDist`,
  `Papers.arxiv_2512_20667.coreDist`, `Papers.arxiv_2512_20667.coreDist_eq_sSup_max`,
  `Papers.arxiv_2512_20667.levelDist_antitone`,
  `Papers.arxiv_2512_20667.iInf_levelDist_eq_coreDist`,
  `Papers.arxiv_2512_20667.iSup_levelDist_eq_levelDist_zero`:
  core and $\lambda$-level distances between fuzzy-number-valued and real-valued continuous maps.
- `Papers.arxiv_2512_20667.levelDistToContinuous`,
  `Papers.arxiv_2512_20667.pointwiseLevelRadius`,
  `Papers.arxiv_2512_20667.pointwiseLevelRadius_eq_half_width`,
  `Papers.arxiv_2512_20667.levelRadius`,
  `Papers.arxiv_2512_20667.levelRadius_le_levelDist`,
  `Papers.arxiv_2512_20667.levelRadius_le_levelDistToContinuous`,
  `Papers.arxiv_2512_20667.distToContinuous`, `Papers.arxiv_2512_20667.pointwiseRadius`,
  `Papers.arxiv_2512_20667.pointwiseRadius_eq_half_width`, `Papers.arxiv_2512_20667.radius`,
  `Papers.arxiv_2512_20667.radius_le_coreDist`,
  `Papers.arxiv_2512_20667.radius_le_distToContinuous`:
  $\lambda$-level and core distances to $C(K, \mathbb{R})$ and radii.
- `Papers.arxiv_2512_20667.exists_best_continuous_approx_level`,
  `Papers.arxiv_2512_20667.exists_best_continuous_approx`,
  `Papers.arxiv_2512_20667.exists_best_continuous_approx_support`:
  existence of a best continuous real-valued approximation $F_0 \in C(K, \mathbb{R})$ attaining
  $D_\lambda(f, C(K)) = D_\lambda(f, F_0) = \mathrm{rad}_\lambda(f)$ for general $\lambda$,
  $\lambda = 1$, and $\lambda = 0$.
- `Papers.arxiv_2512_20667.tentScaled`, `Papers.arxiv_2512_20667.radius_tentScaled`,
  `Papers.arxiv_2512_20667.levelRadius_tentScaled_zero`:
  non-crisp witness on $[0, 1]$ showing core collapse ($\lambda = 1$) versus positive support
  radius ($\lambda = 0$).

## Source correspondence

- `BestApproxFuzzyRevised.tex` lines 509–512:
  `coreDist`.
- `BestApproxFuzzyRevised.tex` lines 514–529 (Remark 4.2):
  `levelDist`, `levelDist_antitone`, `iInf_levelDist_eq_coreDist`,
  `iSup_levelDist_eq_levelDist_zero`, `levelDistToContinuous`, `pointwiseLevelRadius`,
  `levelRadius`, `exists_best_continuous_approx_level`, `exists_best_continuous_approx_support`,
  `tentScaled`.
- `BestApproxFuzzyRevised.tex` lines 533–536 (Definition 4.3):
  `distToContinuous`.
- `BestApproxFuzzyRevised.tex` lines 539–546 (Definition 4.4):
  `pointwiseRadius`, `pointwiseRadius_eq_half_width`.
- `BestApproxFuzzyRevised.tex` lines 551–557 (Definition 4.5):
  `radius`.
- `BestApproxFuzzyRevised.tex` lines 560–565 (Remark 4.6):
  `radius_le_coreDist`, `radius_le_distToContinuous`.
- `BestApproxFuzzyRevised.tex` lines 578–580 (Theorem 4.7):
  `exists_best_continuous_approx`.

## Formalization notes

None.
-/

public section

open PaperLib (FuzzyNumber)
open Set Filter Topology

namespace Papers.arxiv_2512_20667

section Definitions

variable {K : Type*} [TopologicalSpace K]

/-- Pointwise $\lambda$-level distance
$\sup\{|F(x) - t| : t \in [f(x)^-(\lambda), f(x)^+(\lambda)]\}$
between $f \in C(K, \mathbb{E}^1)$ and $F \in C(K, \mathbb{R})$ at $x \in K$. -/
noncomputable def pointwiseLevelDist (f : C(K, FuzzyNumber)) (F : C(K, ℝ))
    (lam : unitInterval) (x : K) : ℝ :=
  sSup ((fun t : ℝ ↦ |F x - t|) '' Set.Icc ((f x).lower lam) ((f x).upper lam))

private lemma interval_abs_bddAbove (c a b : ℝ) :
    BddAbove ((fun t : ℝ ↦ |c - t|) '' Set.Icc a b) := by
  refine ⟨max |c - a| |c - b|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [abs_le]
  have ha0 := neg_abs_le (c - a)
  have ha1 := le_abs_self (c - a)
  have hb0 := neg_abs_le (c - b)
  have hb1 := le_abs_self (c - b)
  exact ⟨by linarith [ht.1, ht.2, le_max_left |c - a| |c - b|, le_max_right |c - a| |c - b|],
    by linarith [ht.1, ht.2, le_max_left |c - a| |c - b|, le_max_right |c - a| |c - b|]⟩

/-- The supremum of `|F x - t|` over `[a, b]` (`a ≤ b`) equals `max |F x - a| |F x - b|`. -/
private lemma sSup_abs_sub_Icc {c a b : ℝ} (hab : a ≤ b) :
    sSup ((fun t : ℝ ↦ |c - t|) '' Set.Icc a b) = max |c - a| |c - b| := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|c - a|, a, ⟨le_rfl, hab⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [abs_le]
    have ha0 := neg_abs_le (c - a)
    have ha1 := le_abs_self (c - a)
    have hb0 := neg_abs_le (c - b)
    have hb1 := le_abs_self (c - b)
    exact ⟨by linarith [ht.1, ht.2, le_max_left |c - a| |c - b|, le_max_right |c - a| |c - b|],
      by linarith [ht.1, ht.2, le_max_left |c - a| |c - b|, le_max_right |c - a| |c - b|]⟩
  · exact max_le
      (le_csSup (interval_abs_bddAbove c a b) ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
      (le_csSup (interval_abs_bddAbove c a b) ⟨b, ⟨hab, le_rfl⟩, rfl⟩)

/-- Explicit endpoint formula for `pointwiseLevelDist f F lam x`. -/
theorem pointwiseLevelDist_eq_max (f : C(K, FuzzyNumber)) (F : C(K, ℝ))
    (lam : unitInterval) (x : K) :
    pointwiseLevelDist f F lam x = max |F x - (f x).lower lam| |F x - (f x).upper lam| :=
  sSup_abs_sub_Icc ((f x).lower_le_upper (unitInterval.le_one lam))

/-- Continuity of `x ↦ pointwiseLevelDist f F lam x`. -/
theorem continuous_pointwiseLevelDist (f : C(K, FuzzyNumber)) (F : C(K, ℝ))
    (lam : unitInterval) : Continuous (pointwiseLevelDist f F lam) := by
  have heq : pointwiseLevelDist f F lam = fun x ↦
      max |F x - (f x).lower lam| |F x - (f x).upper lam| :=
    funext (pointwiseLevelDist_eq_max f F lam)
  rw [heq]
  have hlow : Continuous (fun x ↦ (f x).lower lam) :=
    (FuzzyNumber.continuous_lower lam.2).comp f.continuous
  have hup : Continuous (fun x ↦ (f x).upper lam) :=
    (FuzzyNumber.continuous_upper lam.2).comp f.continuous
  exact (F.continuous.sub hlow).abs.max (F.continuous.sub hup).abs

/-- The $\lambda$-level distance $D_\lambda(f, F)$ between $f \in C(K, \mathbb{E}^1)$ and
$F \in C(K, \mathbb{R})$ (`Remark 4.2`). -/
noncomputable def levelDist (f : C(K, FuzzyNumber)) (F : C(K, ℝ)) (lam : unitInterval) : ℝ :=
  sSup (Set.range (pointwiseLevelDist f F lam))

/-- The core distance $D(f, F) = D_1(f, F)$ between $f \in C(K, \mathbb{E}^1)$ and
$F \in C(K, \mathbb{R})$ (`Definition 4.1`). -/
noncomputable def coreDist (f : C(K, FuzzyNumber)) (F : C(K, ℝ)) : ℝ :=
  levelDist f F 1

/-- Explicit supremum formula for `coreDist f F`. -/
theorem coreDist_eq_sSup_max (f : C(K, FuzzyNumber)) (F : C(K, ℝ)) :
    coreDist f F =
      sSup (Set.range fun x : K ↦ max |F x - (f x).lower 1| |F x - (f x).upper 1|) := by
  unfold coreDist levelDist
  congr 1; ext x; simp [pointwiseLevelDist_eq_max, Set.Icc.coe_one]

/-- Boundedness of `Set.range (pointwiseLevelDist f F lam)` on a compact space `K`. -/
lemma bddAbove_range_pointwiseLevelDist [CompactSpace K] (f : C(K, FuzzyNumber))
    (F : C(K, ℝ)) (lam : unitInterval) :
    BddAbove (Set.range (pointwiseLevelDist f F lam)) :=
  (isCompact_range (continuous_pointwiseLevelDist f F lam)).bddAbove

/-- Pointwise bound `pointwiseLevelDist f F lam x ≤ levelDist f F lam` on compact `K`. -/
lemma pointwiseLevelDist_le_levelDist [CompactSpace K] (f : C(K, FuzzyNumber))
    (F : C(K, ℝ)) (lam : unitInterval) (x : K) :
    pointwiseLevelDist f F lam x ≤ levelDist f F lam :=
  le_csSup (bddAbove_range_pointwiseLevelDist f F lam) ⟨x, rfl⟩

/-- **Remark 4.2 (monotonicity)**: $D_\lambda(f, F)$ is antitone in $\lambda \in [0, 1]$, i.e.,
$D_\lambda(f, F) \ge D_\eta(f, F)$ whenever $\lambda \le \eta$. -/
theorem levelDist_antitone [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber))
    (F : C(K, ℝ)) : Antitone (levelDist f F) := by
  intro lam₁ lam₂ hle
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hpt : pointwiseLevelDist f F lam₂ x ≤ pointwiseLevelDist f F lam₁ x := by
    refine csSup_le
      ⟨|F x - (f x).lower lam₂|, (f x).lower lam₂,
        ⟨le_rfl, (f x).lower_le_upper (unitInterval.le_one lam₂)⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_csSup (interval_abs_bddAbove (F x) ((f x).lower lam₁) ((f x).upper lam₁))
      ⟨t, ⟨((f x).lower_le_lower_of_le hle (unitInterval.le_one lam₂)).trans ht.1,
        ht.2.trans ((f x).upper_le_upper_of_le hle (unitInterval.le_one lam₂))⟩, rfl⟩
  exact hpt.trans (pointwiseLevelDist_le_levelDist f F lam₁ x)

/-- **Remark 4.2 (infimum identity)**:
$\inf_{\lambda \in [0, 1]} D_\lambda(f, F) = D_1(f, F) = D(f, F)$. -/
theorem iInf_levelDist_eq_coreDist [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber))
    (F : C(K, ℝ)) :
    (⨅ lam : unitInterval, levelDist f F lam) = coreDist f F := by
  have hbdd : BddBelow (Set.range (levelDist f F)) := ⟨levelDist f F 1, by
    rintro _ ⟨lam, rfl⟩; exact levelDist_antitone f F (unitInterval.le_one lam)⟩
  refine le_antisymm (ciInf_le hbdd 1) ?_
  exact le_ciInf fun lam ↦ levelDist_antitone f F (unitInterval.le_one lam)

/-- **Remark 4.2 (supremum identity)**: $\sup_{\lambda \in [0, 1]} D_\lambda(f, F) = D_0(f, F)$. -/
theorem iSup_levelDist_eq_levelDist_zero [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber))
    (F : C(K, ℝ)) :
    (⨆ lam : unitInterval, levelDist f F lam) = levelDist f F 0 := by
  have hbdd : BddAbove (Set.range (levelDist f F)) := ⟨levelDist f F 0, by
    rintro _ ⟨lam, rfl⟩; exact levelDist_antitone f F (unitInterval.nonneg lam)⟩
  refine le_antisymm (ciSup_le fun lam ↦ levelDist_antitone f F (unitInterval.nonneg lam)) ?_
  exact le_ciSup hbdd 0

/-- The $\lambda$-level distance
$D_\lambda(f, C(K)) = \inf_{F \in C(K, \mathbb{R})} D_\lambda(f, F)$ (`Remark 4.2`). -/
noncomputable def levelDistToContinuous (f : C(K, FuzzyNumber)) (lam : unitInterval) : ℝ :=
  sInf (Set.range fun F : C(K, ℝ) ↦ levelDist f F lam)

/-- The distance $D(f, C(K)) = \inf_{F \in C(K, \mathbb{R})} D(f, F)$ (`Definition 4.3`). -/
noncomputable def distToContinuous (f : C(K, FuzzyNumber)) : ℝ :=
  levelDistToContinuous f 1

/-- The pointwise $\lambda$-level radius
$\inf_{\alpha \in \mathbb{R}} \sup_{\beta \in [f(x)^-(\lambda), f(x)^+(\lambda)]} |\alpha - \beta|$
(`Remark 4.2`). -/
noncomputable def pointwiseLevelRadius (f : C(K, FuzzyNumber)) (lam : unitInterval) (x : K) : ℝ :=
  sInf (Set.range fun α : ℝ ↦
    sSup ((fun β : ℝ ↦ |α - β|) '' Set.Icc ((f x).lower lam) ((f x).upper lam)))

/-- The pointwise core radius $\mathrm{rad}(x, f)$ (`Definition 4.4`). -/
noncomputable def pointwiseRadius (f : C(K, FuzzyNumber)) (x : K) : ℝ :=
  pointwiseLevelRadius f 1 x

/-- **Remark 4.2 / Definition 4.4 (explicit $\lambda$-level radius formula)**:
`pointwiseLevelRadius f lam x = ((f x).upper lam - (f x).lower lam) / 2`. -/
theorem pointwiseLevelRadius_eq_half_width (f : C(K, FuzzyNumber)) (lam : unitInterval)
    (x : K) :
    pointwiseLevelRadius f lam x = ((f x).upper lam - (f x).lower lam) / 2 := by
  let a := (f x).lower lam
  let b := (f x).upper lam
  have hab : a ≤ b := (f x).lower_le_upper (unitInterval.le_one lam)
  have hrew : (Set.range fun α : ℝ ↦ sSup ((fun β : ℝ ↦ |α - β|) '' Set.Icc a b)) =
      Set.range fun α : ℝ ↦ max |α - a| |α - b| := by
    ext r; simp [sSup_abs_sub_Icc hab]
  unfold pointwiseLevelRadius
  change sInf (Set.range fun α : ℝ ↦ sSup ((fun β : ℝ ↦ |α - β|) '' Set.Icc a b)) = (b - a) / 2
  rw [hrew]
  have hlb : ∀ r ∈ Set.range (fun α : ℝ ↦ max |α - a| |α - b|), (b - a) / 2 ≤ r := by
    rintro _ ⟨α, rfl⟩
    have ha := le_abs_self (α - a)
    have hb := neg_abs_le (α - b)
    linarith [le_max_left |α - a| |α - b|, le_max_right |α - a| |α - b|]
  have hbdd : BddBelow (Set.range fun α : ℝ ↦ max |α - a| |α - b|) := ⟨(b - a) / 2, hlb⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) hlb)
  have hmid : max |(a + b) / 2 - a| |(a + b) / 2 - b| = (b - a) / 2 := by
    rw [show (a + b) / 2 - a = (b - a) / 2 by ring,
      show (a + b) / 2 - b = -((b - a) / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith), max_self]
  exact hmid ▸ csInf_le hbdd ⟨(a + b) / 2, rfl⟩

/-- **Definition 4.4 (explicit radius formula)**:
$\mathrm{rad}(x, f) = (f(x)^+(1) - f(x)^-(1)) / 2$. -/
theorem pointwiseRadius_eq_half_width (f : C(K, FuzzyNumber)) (x : K) :
    pointwiseRadius f x = ((f x).upper 1 - (f x).lower 1) / 2 :=
  pointwiseLevelRadius_eq_half_width f 1 x

/-- Continuity of `x ↦ pointwiseLevelRadius f lam x`. -/
theorem continuous_pointwiseLevelRadius (f : C(K, FuzzyNumber)) (lam : unitInterval) :
    Continuous (pointwiseLevelRadius f lam) := by
  have heq : pointwiseLevelRadius f lam = fun x ↦ ((f x).upper lam - (f x).lower lam) / 2 :=
    funext (pointwiseLevelRadius_eq_half_width f lam)
  rw [heq]
  exact (((FuzzyNumber.continuous_upper lam.2).comp f.continuous).sub
    ((FuzzyNumber.continuous_lower lam.2).comp f.continuous)).div_const 2

/-- Continuity of `x ↦ pointwiseRadius f x`. -/
theorem continuous_pointwiseRadius (f : C(K, FuzzyNumber)) : Continuous (pointwiseRadius f) :=
  continuous_pointwiseLevelRadius f 1

/-- The global $\lambda$-level radius $\sup_{x \in K} \mathrm{rad}_\lambda(x, f)$
(`Remark 4.2`). -/
noncomputable def levelRadius (f : C(K, FuzzyNumber)) (lam : unitInterval) : ℝ :=
  sSup (Set.range (pointwiseLevelRadius f lam))

/-- The global core radius $\mathrm{rad}(f) = \sup_{x \in K} \mathrm{rad}(x, f)$
(`Definition 4.5`). -/
noncomputable def radius (f : C(K, FuzzyNumber)) : ℝ :=
  levelRadius f 1

/-- Boundedness of `Set.range (pointwiseLevelRadius f lam)` on compact `K`. -/
lemma bddAbove_range_pointwiseLevelRadius [CompactSpace K] (f : C(K, FuzzyNumber))
    (lam : unitInterval) :
    BddAbove (Set.range (pointwiseLevelRadius f lam)) :=
  (isCompact_range (continuous_pointwiseLevelRadius f lam)).bddAbove

/-- Boundedness of `Set.range (pointwiseRadius f)` on compact `K`. -/
lemma bddAbove_range_pointwiseRadius [CompactSpace K] (f : C(K, FuzzyNumber)) :
    BddAbove (Set.range (pointwiseRadius f)) :=
  bddAbove_range_pointwiseLevelRadius f 1

/-- Pointwise bound `pointwiseLevelRadius f lam x ≤ levelRadius f lam` on compact `K`. -/
lemma pointwiseLevelRadius_le_levelRadius [CompactSpace K] (f : C(K, FuzzyNumber))
    (lam : unitInterval) (x : K) :
    pointwiseLevelRadius f lam x ≤ levelRadius f lam :=
  le_csSup (bddAbove_range_pointwiseLevelRadius f lam) ⟨x, rfl⟩

/-- Pointwise bound `pointwiseRadius f x ≤ radius f` on compact `K`. -/
lemma pointwiseRadius_le_radius [CompactSpace K] (f : C(K, FuzzyNumber)) (x : K) :
    pointwiseRadius f x ≤ radius f :=
  pointwiseLevelRadius_le_levelRadius f 1 x

/-- Nonnegativity of `levelRadius f lam` on nonempty compact `K`. -/
theorem levelRadius_nonneg [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber))
    (lam : unitInterval) :
    0 ≤ levelRadius f lam := by
  obtain ⟨x₀⟩ := ‹Nonempty K›
  have h0 : 0 ≤ pointwiseLevelRadius f lam x₀ := by
    rw [pointwiseLevelRadius_eq_half_width]
    linarith [(f x₀).lower_le_upper (unitInterval.le_one lam)]
  exact h0.trans (pointwiseLevelRadius_le_levelRadius f lam x₀)

/-- Nonnegativity of `radius f` on nonempty compact `K`. -/
theorem radius_nonneg [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber)) :
    0 ≤ radius f :=
  levelRadius_nonneg f 1

/-- **Remark 4.2 / Remark 4.6 ($\lambda$-level first inequality)**:
$D_\lambda(f, F) \ge \mathrm{rad}_\lambda(f)$ for every $F \in C(K, \mathbb{R})$. -/
theorem levelRadius_le_levelDist [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber))
    (F : C(K, ℝ)) (lam : unitInterval) :
    levelRadius f lam ≤ levelDist f F lam := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hpt : pointwiseLevelRadius f lam x ≤ pointwiseLevelDist f F lam x := by
    rw [pointwiseLevelRadius_eq_half_width, pointwiseLevelDist_eq_max]
    have ha := le_abs_self (F x - (f x).lower lam)
    have hb := neg_abs_le (F x - (f x).upper lam)
    linarith [le_max_left |F x - (f x).lower lam| |F x - (f x).upper lam|,
      le_max_right |F x - (f x).lower lam| |F x - (f x).upper lam|]
  exact hpt.trans (pointwiseLevelDist_le_levelDist f F lam x)

/-- **Remark 4.6 (first inequality)**: $D(f, F) \ge \mathrm{rad}(f)$ for every
$F \in C(K, \mathbb{R})$. -/
theorem radius_le_coreDist [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber)) (F : C(K, ℝ)) :
    radius f ≤ coreDist f F :=
  levelRadius_le_levelDist f F 1

/-- **Remark 4.2 / Remark 4.6 ($\lambda$-level second inequality)**:
$D_\lambda(f, C(K)) \ge \mathrm{rad}_\lambda(f)$. -/
theorem levelRadius_le_levelDistToContinuous [CompactSpace K] [Nonempty K]
    (f : C(K, FuzzyNumber)) (lam : unitInterval) :
    levelRadius f lam ≤ levelDistToContinuous f lam :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨F, rfl⟩; exact levelRadius_le_levelDist f F lam)

/-- **Remark 4.6 (second inequality)**: $D(f, C(K)) \ge \mathrm{rad}(f)$. -/
theorem radius_le_distToContinuous [CompactSpace K] [Nonempty K] (f : C(K, FuzzyNumber)) :
    radius f ≤ distToContinuous f :=
  levelRadius_le_levelDistToContinuous f 1

end Definitions

section MainTheorem

/-- **Remark 4.2 / Theorem 4.7 ($\lambda$-level best approximation by continuous functions)**:
for any nonempty compact Hausdorff space $K$, any $f \in C(K, \mathbb{E}^1)$, and any level
$\lambda \in [0, 1]$, there exists $F_0 \in C(K, \mathbb{R})$ such that
$D_\lambda(f, C(K)) = D_\lambda(f, F_0) = \mathrm{rad}_\lambda(f)$. -/
theorem exists_best_continuous_approx_level {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] (f : C(K, FuzzyNumber)) (lam : unitInterval) :
    ∃ F₀ : C(K, ℝ),
      levelDistToContinuous f lam = levelDist f F₀ lam ∧
        levelDist f F₀ lam = levelRadius f lam := by
  let r : ℝ := levelRadius f lam
  let G : K → Set ℝ := fun x ↦
    {α : ℝ | Set.Icc ((f x).lower lam) ((f x).upper lam) ⊆ Set.Icc (α - r) (α + r)}
  have hG_iff : ∀ x : K, ∀ α : ℝ,
      α ∈ G x ↔ (f x).upper lam - r ≤ α ∧ α ≤ (f x).lower lam + r := by
    intro x α
    change Set.Icc ((f x).lower lam) ((f x).upper lam) ⊆ Set.Icc (α - r) (α + r) ↔ _
    refine ⟨fun hsub ↦ ?_, fun hbounds t ht ↦ ?_⟩
    · have hlo := hsub ⟨le_rfl, (f x).lower_le_upper (unitInterval.le_one lam)⟩
      have hhi := hsub ⟨(f x).lower_le_upper (unitInterval.le_one lam), le_rfl⟩
      exact ⟨by linarith [hhi.2], by linarith [hlo.1]⟩
    · exact ⟨by linarith [ht.1, hbounds.2], by linarith [ht.2, hbounds.1]⟩
  have hG_eq_Icc : ∀ x : K, G x = Set.Icc ((f x).upper lam - r) ((f x).lower lam + r) := by
    intro x; ext α; exact hG_iff x α
  have hG_nonempty : ∀ x : K, (G x).Nonempty := by
    intro x
    rw [hG_eq_Icc]
    refine Set.nonempty_Icc.mpr ?_
    have hrad : ((f x).upper lam - (f x).lower lam) / 2 ≤ r := by
      rw [← pointwiseLevelRadius_eq_half_width]
      exact pointwiseLevelRadius_le_levelRadius f lam x
    linarith
  have hG_closed : ∀ x : K, IsClosed (G x) := fun x ↦ (hG_eq_Icc x) ▸ isClosed_Icc
  have hG_convex : ∀ x : K, Convex ℝ (G x) := fun x ↦ (hG_eq_Icc x) ▸ convex_Icc _ _
  have hG_lhc : LowerHemicontinuous G := by
    refine lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr fun O hO ↦ ?_
    refine isOpen_iff_mem_nhds.mpr fun x₀ ⟨α₀, hα₀G, hα₀O⟩ ↦ ?_
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hO α₀ hα₀O
    let ε : ℝ := δ₀ / 2
    have hε : 0 < ε := half_pos hδ₀
    have hlow_cont : Continuous (fun x : K ↦ (f x).lower lam) :=
      (FuzzyNumber.continuous_lower lam.2).comp f.continuous
    have hup_cont : Continuous (fun x : K ↦ (f x).upper lam) :=
      (FuzzyNumber.continuous_upper lam.2).comp f.continuous
    obtain ⟨U₁, hU₁_nhds, hU₁⟩ := Filter.eventually_iff_exists_mem.mp
      (Metric.tendsto_nhds.mp hlow_cont.continuousAt ε hε)
    obtain ⟨U₂, hU₂_nhds, hU₂⟩ := Filter.eventually_iff_exists_mem.mp
      (Metric.tendsto_nhds.mp hup_cont.continuousAt ε hε)
    refine Filter.mem_of_superset (Filter.inter_mem hU₁_nhds hU₂_nhds) fun x₁ ⟨hx₁_1, hx₁_2⟩ ↦ ?_
    have hlow_close : |(f x₁).lower lam - (f x₀).lower lam| < ε := by
      simpa [Real.dist_eq] using hU₁ x₁ hx₁_1
    have hup_close : |(f x₁).upper lam - (f x₀).upper lam| < ε := by
      simpa [Real.dist_eq] using hU₂ x₁ hx₁_2
    have hα₀_bounds := (hG_iff x₀ α₀).mp hα₀G
    let a₁ : ℝ := (f x₁).upper lam - r
    let b₁ : ℝ := (f x₁).lower lam + r
    have ha₁_le_b₁ : a₁ ≤ b₁ := Set.nonempty_Icc.mp ((hG_eq_Icc x₁) ▸ hG_nonempty x₁)
    have ha₁_lt : a₁ < α₀ + ε := by
      have := (abs_lt.mp hup_close).2
      dsimp [a₁]; linarith
    have hb₁_gt : α₀ - ε < b₁ := by
      have := (abs_lt.mp hlow_close).1
      dsimp [b₁]; linarith
    let lo : ℝ := max a₁ (α₀ - ε)
    let hi : ℝ := min b₁ (α₀ + ε)
    have hlo_le_hi : lo ≤ hi :=
      max_le (le_min ha₁_le_b₁ ha₁_lt.le) (le_min hb₁_gt.le (by linarith))
    let α₁ : ℝ := (lo + hi) / 2
    have hα₁_G : α₁ ∈ G x₁ := by
      rw [hG_iff]
      have ha₁_le_lo : a₁ ≤ lo := le_max_left _ _
      have hhi_le_b₁ : hi ≤ b₁ := min_le_left _ _
      dsimp [α₁, a₁, b₁] at *
      exact ⟨by linarith, by linarith⟩
    have hα₁_O : α₁ ∈ O := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : α₀ - ε ≤ lo := le_max_right _ _
      have h2 : hi ≤ α₀ + ε := min_le_right _ _
      dsimp [α₁, ε] at *
      exact ⟨by linarith, by linarith⟩
    exact ⟨α₁, hα₁_G, hα₁_O⟩
  obtain ⟨F₀_fun, hF₀_cont, hF₀_sel⟩ :=
    hG_lhc.exists_continuous_selection hG_nonempty hG_convex hG_closed
  let F₀ : C(K, ℝ) := ⟨F₀_fun, hF₀_cont⟩
  have hle_rad : levelDist f F₀ lam ≤ levelRadius f lam := by
    unfold levelDist
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    rw [pointwiseLevelDist_eq_max]
    have hbounds := (hG_iff x (F₀ x)).mp (hF₀_sel x)
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [levelRadius_nonneg f lam, (f x).lower_le_upper (unitInterval.le_one lam)]
    · linarith
    · linarith
    · linarith [levelRadius_nonneg f lam, (f x).lower_le_upper (unitInterval.le_one lam)]
  have heq_rad : levelDist f F₀ lam = levelRadius f lam :=
    le_antisymm hle_rad (levelRadius_le_levelDist f F₀ lam)
  have hle_dist : levelDist f F₀ lam ≤ levelDistToContinuous f lam :=
    heq_rad ▸ levelRadius_le_levelDistToContinuous f lam
  have hge_dist : levelDistToContinuous f lam ≤ levelDist f F₀ lam :=
    csInf_le ⟨levelRadius f lam, by rintro _ ⟨F, rfl⟩; exact levelRadius_le_levelDist f F lam⟩
      ⟨F₀, rfl⟩
  exact ⟨F₀, le_antisymm hge_dist hle_dist, heq_rad⟩

/-- **Theorem 4.7 (Best approximation by real-valued continuous functions)**: for any nonempty
compact Hausdorff space $K$ and any $f \in C(K, \mathbb{E}^1)$, there exists
$F_0 \in C(K, \mathbb{R})$ such that $D(f, C(K)) = D(f, F_0) = \mathrm{rad}(f)$. -/
theorem exists_best_continuous_approx {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] (f : C(K, FuzzyNumber)) :
    ∃ F₀ : C(K, ℝ), distToContinuous f = coreDist f F₀ ∧ coreDist f F₀ = radius f :=
  exists_best_continuous_approx_level f 1

/-- **Remark 4.2 (Best approximation at the support level $\lambda = 0$)**:
for any nonempty compact Hausdorff space $K$ and any $f \in C(K, \mathbb{E}^1)$, there exists
$F_0 \in C(K, \mathbb{R})$ attaining $D_0(f, C(K)) = D_0(f, F_0) = \mathrm{rad}_0(f)$. -/
theorem exists_best_continuous_approx_support {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] (f : C(K, FuzzyNumber)) :
    ∃ F₀ : C(K, ℝ),
      levelDistToContinuous f 0 = levelDist f F₀ 0 ∧
        levelDist f F₀ 0 = levelRadius f 0 :=
  exists_best_continuous_approx_level f 0

end MainTheorem

section Witness

/-- Concrete non-crisp continuous fuzzy-number-valued function
$x \mapsto (x + 1) \cdot \mathrm{tri}(-1, 0, 1)$ on $[0, 1]$ (`Remark 4.2`). -/
noncomputable def tentScaled : C(unitInterval, FuzzyNumber) where
  toFun x := ((x : ℝ) + 1) • FuzzyNumber.triangular (-1) 0 1 (by norm_num) (by norm_num)
  continuous_toFun := by
    let tent : FuzzyNumber := FuzzyNumber.triangular (-1) 0 1 (by norm_num) (by norm_num)
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let c : ℝ := dist tent 0 + 1
    have hc : 0 < c := by linarith [dist_nonneg (x := tent) (y := 0)]
    have hcont : Continuous (fun y : unitInterval ↦ (y : ℝ)) := continuous_subtype_val
    have hnhds := Metric.tendsto_nhds.mp (hcont.continuousAt (x := x)) (ε / c) (by positivity)
    filter_upwards [hnhds] with y hy
    have hy0 : 0 ≤ (y : ℝ) + 1 := by linarith [unitInterval.nonneg y]
    have hx0 : 0 ≤ (x : ℝ) + 1 := by linarith [unitInterval.nonneg x]
    calc dist (((y : ℝ) + 1) • tent) (((x : ℝ) + 1) • tent)
        ≤ |((y : ℝ) + 1) - ((x : ℝ) + 1)| * dist tent 0 :=
            FuzzyNumber.dist_smul_left_of_nonneg hy0 hx0 tent
      _ = dist (y : ℝ) (x : ℝ) * dist tent 0 := by
            rw [Real.dist_eq]; ring_nf
      _ ≤ dist (y : ℝ) (x : ℝ) * c :=
            mul_le_mul_of_nonneg_left (by simp [c]) dist_nonneg
      _ < (ε / c) * c := mul_lt_mul_of_pos_right hy hc
      _ = ε := div_mul_cancel₀ ε hc.ne'

/-- Pointwise evaluation of `tentScaled` at `x : unitInterval`. -/
@[simp] theorem tentScaled_apply (x : unitInterval) :
    tentScaled x =
      ((x : ℝ) + 1) • FuzzyNumber.triangular (-1) 0 1 (by norm_num) (by norm_num) := by
  unfold tentScaled
  rfl

private lemma pointwiseLevelRadius_tentScaled (lam : unitInterval) (x : unitInterval) :
    pointwiseLevelRadius tentScaled lam x = ((x : ℝ) + 1) * (1 - (lam : ℝ)) := by
  have hx0 : 0 ≤ (x : ℝ) + 1 := by linarith [unitInterval.nonneg x]
  rw [pointwiseLevelRadius_eq_half_width, tentScaled_apply,
    FuzzyNumber.lower_smul_of_nonneg hx0 _ lam.2,
    FuzzyNumber.upper_smul_of_nonneg hx0 _ lam.2,
    FuzzyNumber.lower_triangular (-1) 0 1 (by norm_num) (by norm_num) lam.2,
    FuzzyNumber.upper_triangular (-1) 0 1 (by norm_num) (by norm_num) lam.2]
  ring

/-- For `tentScaled`, every $1$-level set (core) collapses to $\{0\}$,
so `radius tentScaled = 0`. -/
theorem radius_tentScaled : radius tentScaled = 0 := by
  refine le_antisymm ?_ (radius_nonneg tentScaled)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  change pointwiseLevelRadius tentScaled 1 x ≤ 0
  rw [pointwiseLevelRadius_tentScaled]
  simp

/-- In contrast to `radius_tentScaled`, at the support level $\lambda = 0$ we have
`levelRadius tentScaled 0 = 2`, illustrating Remark 4.2. -/
theorem levelRadius_tentScaled_zero : levelRadius tentScaled 0 = 2 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    rw [pointwiseLevelRadius_tentScaled]
    have hx1 : (x : ℝ) ≤ 1 := unitInterval.le_one x
    simp
    linarith
  · have h1 : pointwiseLevelRadius tentScaled 0 1 = 2 := by
      rw [pointwiseLevelRadius_tentScaled]
      norm_num
    exact h1 ▸ pointwiseLevelRadius_le_levelRadius tentScaled 0 1

private noncomputable def unitIntervalFuzzy : FuzzyNumber :=
  FuzzyNumber.ofLevelBounds (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)
    (fun _ _ ↦ by norm_num) monotoneOn_const antitoneOn_const
    (fun _ _ ↦ tendsto_const_nhds) (fun _ _ ↦ tendsto_const_nhds)
    tendsto_const_nhds tendsto_const_nhds

/-- Concrete non-crisp positive-core continuous fuzzy-number-valued function
$x \mapsto (x + 1) \cdot [-1, 1]$ on $[0, 1]$, where $[-1, 1]$ is the constant-level interval
fuzzy number. -/
noncomputable def coreIntervalScaled : C(unitInterval, FuzzyNumber) where
  toFun x := ((x : ℝ) + 1) • unitIntervalFuzzy
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let c : ℝ := dist unitIntervalFuzzy 0 + 1
    have hc : 0 < c := by linarith [dist_nonneg (x := unitIntervalFuzzy) (y := 0)]
    have hcont : Continuous (fun y : unitInterval ↦ (y : ℝ)) := continuous_subtype_val
    have hnhds := Metric.tendsto_nhds.mp (hcont.continuousAt (x := x)) (ε / c) (by positivity)
    filter_upwards [hnhds] with y hy
    have hy0 : 0 ≤ (y : ℝ) + 1 := by linarith [unitInterval.nonneg y]
    have hx0 : 0 ≤ (x : ℝ) + 1 := by linarith [unitInterval.nonneg x]
    calc dist (((y : ℝ) + 1) • unitIntervalFuzzy) (((x : ℝ) + 1) • unitIntervalFuzzy)
        ≤ |((y : ℝ) + 1) - ((x : ℝ) + 1)| * dist unitIntervalFuzzy 0 :=
            FuzzyNumber.dist_smul_left_of_nonneg hy0 hx0 unitIntervalFuzzy
      _ = dist (y : ℝ) (x : ℝ) * dist unitIntervalFuzzy 0 := by
            rw [Real.dist_eq]; ring_nf
      _ ≤ dist (y : ℝ) (x : ℝ) * c :=
            mul_le_mul_of_nonneg_left (by simp [c]) dist_nonneg
      _ < (ε / c) * c := mul_lt_mul_of_pos_right hy hc
      _ = ε := div_mul_cancel₀ ε hc.ne'

private lemma coreIntervalScaled_apply (x : unitInterval) :
    coreIntervalScaled x = ((x : ℝ) + 1) • unitIntervalFuzzy := by
  unfold coreIntervalScaled
  rfl

private lemma pointwiseRadius_coreIntervalScaled (x : unitInterval) :
    pointwiseRadius coreIntervalScaled x = (x : ℝ) + 1 := by
  have hx0 : 0 ≤ (x : ℝ) + 1 := by linarith [unitInterval.nonneg x]
  rw [pointwiseRadius_eq_half_width, coreIntervalScaled_apply,
    FuzzyNumber.lower_smul_of_nonneg hx0 _ (by norm_num),
    FuzzyNumber.upper_smul_of_nonneg hx0 _ (by norm_num)]
  unfold unitIntervalFuzzy
  rw [FuzzyNumber.lower_ofLevelBounds (by norm_num),
    FuzzyNumber.upper_ofLevelBounds (by norm_num)]
  ring

/-- For `coreIntervalScaled`, the pointwise core radius is $x + 1$, attaining its maximum $2$
at $x = 1$, so `radius coreIntervalScaled = 2`. -/
theorem radius_coreIntervalScaled : radius coreIntervalScaled = 2 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    change pointwiseRadius coreIntervalScaled x ≤ 2
    rw [pointwiseRadius_coreIntervalScaled]
    linarith [unitInterval.le_one x]
  · have h1 : pointwiseRadius coreIntervalScaled 1 = 2 := by
      rw [pointwiseRadius_coreIntervalScaled]
      norm_num
    exact h1 ▸ pointwiseRadius_le_radius coreIntervalScaled 1

/-- Positive-core witness for Theorem 4.7: `coreIntervalScaled` admits a best continuous
real-valued approximation $F_0 \in C([0, 1], \mathbb{R})$ with distance $2$. -/
theorem witness_best_continuous_approx :
    ∃ F₀ : C(unitInterval, ℝ),
      distToContinuous coreIntervalScaled = coreDist coreIntervalScaled F₀ ∧
        coreDist coreIntervalScaled F₀ = 2 := by
  simpa [radius_coreIntervalScaled] using exists_best_continuous_approx coreIntervalScaled

end Witness

end Papers.arxiv_2512_20667
