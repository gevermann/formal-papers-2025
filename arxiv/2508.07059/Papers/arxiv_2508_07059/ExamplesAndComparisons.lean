module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Taylan Alpay, "Logically
   Contractive Mappings: Fixed Points and Event-Indexed Rates", arXiv:2508.07059,
   https://arxiv.org/abs/2508.07059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.AsymptoticallyNonexpansive
public import PaperLib.Topology.FixedPoint.MeirKeeler
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2508_07059.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Examples and Comparisons with Meir–Keeler and Asymptotically Nonexpansive Maps

This module formalizes Example 2.9, Section 3, Example 3.2,
and Figure 1 of Faruk Alpay and Taylan Alpay, *Logically Contractive
Mappings: Fixed Points and Event-Indexed Rates* (`arXiv:2508.07059`). It constructs the piecewise
linear map $t : \mathbb{R} \to \mathbb{R}$ (`piecewiseContractMap`), lifts it coordinatewise to
$\ell^\infty(\mathbb{N})$ (`linftyPiecewiseMap`), proves mutual incomparability among logically
contractive, Meir–Keeler, and Goebel–Kirk asymptotically nonexpansive self-maps, and verifies
the explicit iterate bound on $T^2 \equiv 0$.

## Main declarations

- `piecewiseContractMap`, `not_contractingWith_piecewiseContractMap`: the piecewise scalar map
  $t : \mathbb{R} \to \mathbb{R}$ from Example 2.9, Proposition 3.1(1), and Figure 1, which is
  logically contractive but not a Banach contraction.
- `linftyPiecewiseMap`, `isLogicallyContractive_linftyPiecewiseMap`,
  `fixedPoint_linftyPiecewiseMap_eq_zero`, `not_contractingWith_linftyPiecewiseMap`: coordinatewise
  lift on $\ell^\infty(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) ∞`), which is nonexpansive with $T^2 = 0$,
  unique fixed point $0$, and not a Banach contraction.
- `IsAsymptoticallyNonexpansive`, `isAsymptoticallyNonexpansive_of_lipschitzWith`,
  `IsLogicallyContractive.isAsymptoticallyNonexpansive`: Goebel–Kirk asymptotically nonexpansive
  self-maps on pseudometric spaces and inclusion of nonexpansive / logically contractive maps.
- `cubicMeirKeelerMap`, `isMeirKeelerContraction_cubicMeirKeelerMap`,
  `not_isLogicallyContractive_cubicMeirKeelerMap`, `incomparability`: mutual incomparability of
  logical contractiveness, Meir–Keeler contractiveness, and asymptotic nonexpansiveness.
- `piecewiseContractMap_iterate_bound`: explicit iterate bound for $T^2 \equiv 0$.

## Source correspondence

- Example (`\label{ex:linfty}`, `faruk_alpay.tex`):
  `piecewiseContractMap`, `not_contractingWith_piecewiseContractMap`, `linftyPiecewiseMap`,
  `isLogicallyContractive_linftyPiecewiseMap`, `fixedPoint_linftyPiecewiseMap_eq_zero`,
  `not_contractingWith_linftyPiecewiseMap`
- Figure 1 (`\label{fig:example}`, `faruk_alpay.tex`):
  `piecewiseContractMap`, `piecewiseContractMap_iterate_two`
- Definition (Asymptotically nonexpansive, `faruk_alpay.tex`, Section 3):
  `IsAsymptoticallyNonexpansive`, `isAsymptoticallyNonexpansive_iff`,
  `isAsymptoticallyNonexpansive_iff_on_univ`
- Proposition (`\label{prop:incomparability}`, `faruk_alpay.tex`):
  `isLogicallyContractive_piecewiseContractMap`, `not_isMeirKeelerContraction_piecewiseContractMap`,
  `cubicMeirKeelerMap`, `isMeirKeelerContraction_cubicMeirKeelerMap`,
  `not_isLogicallyContractive_cubicMeirKeelerMap`, `isAsymptoticallyNonexpansive_id`,
  `not_isLogicallyContractive_id`, `isAsymptoticallyNonexpansive_of_lipschitzWith`,
  `IsLogicallyContractive.isAsymptoticallyNonexpansive`, `incomparability`
- Example (`\label{ex:T-square}`, `faruk_alpay.tex`):
  `piecewiseContractMap_iterate_bound`
-/

public section

namespace Papers.arxiv_2508_07059

open Filter Function Set NNReal ENNReal
open scoped Topology

section PiecewiseMap

/-- The piecewise scalar map $t : \mathbb{R} \to \mathbb{R}$ from Example 2.9, Proposition 3.1(1),
and Figure 1:
$t(u) = 0$ for $|u| \le 1$, $t(u) = u - \mathrm{sgn}(u)$ for $1 < |u| < 2$, and
$t(u) = \mathrm{sgn}(u)$ for $|u| \ge 2$. -/
@[expose] noncomputable def piecewiseContractMap (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 0
  else if |u| < 2 then u - (if 0 ≤ u then 1 else -1)
  else (if 0 ≤ u then 1 else -1)

/-- Definitional unfolding of `piecewiseContractMap`. -/
lemma piecewiseContractMap_def (u : ℝ) :
    piecewiseContractMap u =
      if |u| ≤ 1 then 0
      else if |u| < 2 then u - (if 0 ≤ u then 1 else -1)
      else (if 0 ≤ u then 1 else -1) :=
  rfl

/-- Evaluation of `piecewiseContractMap` on `[-1, 1]`. -/
@[simp]
lemma piecewiseContractMap_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    piecewiseContractMap u = 0 := by
  simp [piecewiseContractMap, hu]

/-- Evaluation of `piecewiseContractMap` on `(1, 2)`. -/
lemma piecewiseContractMap_of_one_lt_of_lt_two {u : ℝ} (hu1 : 1 < u) (hu2 : u < 2) :
    piecewiseContractMap u = u - 1 := by
  have habs1 : ¬ |u| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have habs2 : |u| < 2 := by rw [abs_of_pos (by linarith)]; linarith
  have hpos : 0 ≤ u := by linarith
  simp [piecewiseContractMap, habs1, habs2, hpos]

/-- Evaluation of `piecewiseContractMap` on `(-2, -1)`. -/
lemma piecewiseContractMap_of_neg_two_lt_of_lt_neg_one {u : ℝ} (hu1 : -2 < u) (hu2 : u < -1) :
    piecewiseContractMap u = u + 1 := by
  have habs1 : ¬ |u| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
  have habs2 : |u| < 2 := by rw [abs_of_neg (by linarith)]; linarith
  have hneg : ¬ 0 ≤ u := by linarith
  simp [piecewiseContractMap, habs1, habs2, hneg]

/-- Evaluation of `piecewiseContractMap` on `[2, ∞)`. -/
lemma piecewiseContractMap_of_two_le {u : ℝ} (hu : 2 ≤ u) :
    piecewiseContractMap u = 1 := by
  have habs1 : ¬ |u| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have habs2 : ¬ |u| < 2 := by rw [abs_of_pos (by linarith)]; linarith
  have hpos : 0 ≤ u := by linarith
  simp [piecewiseContractMap, habs1, habs2, hpos]

/-- Evaluation of `piecewiseContractMap` on `(-∞, -2]`. -/
lemma piecewiseContractMap_of_le_neg_two {u : ℝ} (hu : u ≤ -2) :
    piecewiseContractMap u = -1 := by
  have habs1 : ¬ |u| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
  have habs2 : ¬ |u| < 2 := by rw [abs_of_neg (by linarith)]; linarith
  have hneg : ¬ 0 ≤ u := by linarith
  simp [piecewiseContractMap, habs1, habs2, hneg]

/-- Clamping characterization `t(u) = max (-1) (min 1 (u - max (-1) (min 1 u)))`. -/
private lemma piecewiseContractMap_eq_clamp (u : ℝ) :
    piecewiseContractMap u = max (-1) (min 1 (u - max (-1) (min 1 u))) := by
  rcases le_or_gt u (-2) with h1 | h1
  · rw [piecewiseContractMap_of_le_neg_two h1]
    have hm1 : max (-1) (min 1 u) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [hm1, min_eq_right (by linarith), max_eq_left (by linarith)]
  · rcases lt_or_ge u (-1) with h2 | h2
    · rw [piecewiseContractMap_of_neg_two_lt_of_lt_neg_one h1 h2]
      have hm1 : max (-1) (min 1 u) = -1 := by
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hm1, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_or_gt u 1 with h3 | h3
      · rw [piecewiseContractMap_of_abs_le_one (abs_le.mpr ⟨h2, h3⟩)]
        have hm1 : max (-1) (min 1 u) = u := by
          rw [min_eq_right h3, max_eq_right h2]
        rw [hm1, sub_self, min_eq_right (by norm_num), max_eq_right (by norm_num)]
      · rcases lt_or_ge u 2 with h4 | h4
        · rw [piecewiseContractMap_of_one_lt_of_lt_two h3 h4]
          have hm1 : max (-1) (min 1 u) = 1 := by
            rw [min_eq_left h3.le, max_eq_right (by norm_num)]
          rw [hm1, min_eq_right (by linarith), max_eq_right (by linarith)]
        · rw [piecewiseContractMap_of_two_le h4]
          have hm1 : max (-1) (min 1 u) = 1 := by
            rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
          rw [hm1, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The scalar map `piecewiseContractMap` is $1$-Lipschitz on $\mathbb{R}$. -/
lemma lipschitzWith_one_piecewiseContractMap : LipschitzWith 1 piecewiseContractMap := by
  have hclamp : LipschitzWith 1 (fun x : ℝ ↦ max (-1) (min 1 x)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  have hsub : LipschitzWith 1 (fun u : ℝ ↦ u - max (-1) (min 1 u)) := by
    refine LipschitzWith.mk_one fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have h1 : |max (-1) (min 1 x) - max (-1) (min 1 y)| ≤ |x - y| := by
      simpa [Real.dist_eq] using hclamp.dist_le_mul x y
    rcases le_total x y with hxy | hyx
    · have hmono : max (-1) (min 1 x) ≤ max (-1) (min 1 y) :=
        max_le_max_left _ (min_le_min_left _ hxy)
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at h1 ⊢
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub] at h1
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hmono : max (-1) (min 1 y) ≤ max (-1) (min 1 x) :=
        max_le_max_left _ (min_le_min_left _ hyx)
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h1 ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at h1
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hcomp := hclamp.comp hsub
  intro x y
  rw [piecewiseContractMap_eq_clamp x, piecewiseContractMap_eq_clamp y]
  exact (hcomp x y).trans_eq (by simp)

/-- Uniform bound $|t(u)| \le 1$ for all $u \in \mathbb{R}$. -/
lemma abs_piecewiseContractMap_le_one (u : ℝ) : |piecewiseContractMap u| ≤ 1 := by
  rw [piecewiseContractMap_eq_clamp, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Nilpotency at order 2: $t^{[2]}(u) = 0$ for all $u \in \mathbb{R}$. -/
@[simp]
lemma piecewiseContractMap_iterate_two (u : ℝ) : piecewiseContractMap^[2] u = 0 := by
  change piecewiseContractMap (piecewiseContractMap u) = 0
  exact piecewiseContractMap_of_abs_le_one (abs_piecewiseContractMap_le_one u)

/-- Helper: $0$ is a fixed point of `piecewiseContractMap`. -/
private lemma piecewiseContractMap_zero : piecewiseContractMap 0 = 0 :=
  piecewiseContractMap_of_abs_le_one (by norm_num)

/-- Witness that `piecewiseContractMap` is logically contractive with $\lambda = 1/2$ and
$n_k = 2(k + 1)$ ($n_0 = 2$). -/
lemma isLogicallyContractiveWith_piecewiseContractMap :
    IsLogicallyContractiveWith piecewiseContractMap (1 / 2) (fun k ↦ 2 * (k + 1)) := by
  refine ⟨by norm_num, by norm_num, fun a b hab ↦ by dsimp only; omega, by dsimp only; omega,
    lipschitzWith_one_piecewiseContractMap, fun k ↦ ⟨pow_nonneg (by norm_num) _, ?_⟩⟩
  have hzero : piecewiseContractMap^[2 * (k + 1)] = fun _ : ℝ ↦ 0 := by
    ext u
    have heq : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [heq, iterate_add_apply, piecewiseContractMap_iterate_two]
    exact Function.iterate_fixed piecewiseContractMap_zero (2 * k)
  rw [hzero]
  exact (LipschitzWith.const (0 : ℝ)).weaken zero_le

/-- Proposition 3.1(1), part A: `piecewiseContractMap` is
logically contractive. -/
theorem isLogicallyContractive_piecewiseContractMap :
    IsLogicallyContractive piecewiseContractMap :=
  isLogicallyContractiveWith_piecewiseContractMap.isLogicallyContractive

/-- Proposition 3.1(1), part B: `piecewiseContractMap` is not a
Meir–Keeler contraction (`x = 1`, `y = 2` for $\varepsilon = 1$). -/
theorem not_isMeirKeelerContraction_piecewiseContractMap :
    ¬ IsMeirKeelerContraction piecewiseContractMap := by
  intro hmk
  obtain ⟨δ, hδ, h⟩ := hmk 1 zero_lt_one
  have hdist : dist (1 : ℝ) 2 = 1 := by rw [Real.dist_eq]; norm_num
  have hlt := h 1 2 (by linarith) (by linarith)
  have ht1 : piecewiseContractMap 1 = 0 := piecewiseContractMap_of_abs_le_one (by norm_num)
  have ht2 : piecewiseContractMap 2 = 1 := piecewiseContractMap_of_two_le le_rfl
  rw [ht1, ht2, Real.dist_eq] at hlt
  norm_num at hlt

/-- `piecewiseContractMap` is not a Banach contraction for any constant $K < 1$
(evaluating at $x = 1, y = 2$ gives $|t(2) - t(1)| = 1 = |2 - 1|$). -/
theorem not_contractingWith_piecewiseContractMap (K : ℝ≥0) :
    ¬ ContractingWith K piecewiseContractMap := by
  intro hK
  have hle := hK.dist_le_mul (1 : ℝ) 2
  have ht1 : piecewiseContractMap 1 = 0 := piecewiseContractMap_of_abs_le_one (by norm_num)
  have ht2 : piecewiseContractMap 2 = 1 := piecewiseContractMap_of_two_le le_rfl
  rw [ht1, ht2, Real.dist_eq, Real.dist_eq] at hle
  norm_num at hle
  exact not_le_of_gt hK.1 hle

/-- Example 3.2: for $T = \mathrm{piecewiseContractMap}$, any
$x \in \mathbb{R}$, any $n \ge 2$, and any $\lambda \in (0, 1)$,
$d(T^n x, 0) = 0 \le \lambda^{\lfloor n / 2 \rfloor} |x|$. -/
theorem piecewiseContractMap_iterate_bound (x : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    dist (piecewiseContractMap^[n] x) 0 = 0 ∧
      dist (piecewiseContractMap^[n] x) 0 ≤ lam ^ (n / 2) * |x| := by
  have hzero : piecewiseContractMap^[n] x = 0 := by
    have hsplit : n = (n - 2) + 2 := (Nat.sub_add_cancel hn).symm
    rw [hsplit, iterate_add_apply, piecewiseContractMap_iterate_two]
    exact Function.iterate_fixed piecewiseContractMap_zero (n - 2)
  refine ⟨by simp [hzero], ?_⟩
  rw [hzero, dist_self]
  exact mul_nonneg (pow_nonneg hlam.le _) (abs_nonneg x)

end PiecewiseMap

section LInftyExample

/-- Coordinatewise action of `piecewiseContractMap` on $\ell^\infty(\mathbb{N})$
(`lp (fun _ : ℕ ↦ ℝ) ∞`, Example 2.9). -/
@[expose] noncomputable def linftyPiecewiseMap (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun i ↦ piecewiseContractMap (x i),
    memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      simpa [Real.norm_eq_abs] using abs_piecewiseContractMap_le_one (x i)⟩⟩

/-- Coordinate evaluation of `linftyPiecewiseMap`. -/
@[simp]
lemma linftyPiecewiseMap_apply (x : lp (fun _ : ℕ ↦ ℝ) ∞) (i : ℕ) :
    linftyPiecewiseMap x i = piecewiseContractMap (x i) :=
  rfl

/-- Example 2.9: `linftyPiecewiseMap` is nonexpansive on
$\ell^\infty(\mathbb{N})$. -/
lemma lipschitzWith_one_linftyPiecewiseMap : LipschitzWith 1 linftyPiecewiseMap := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le dist_nonneg fun i ↦ ?_
  have h1 : |piecewiseContractMap (x i) - piecewiseContractMap (y i)| ≤ |x i - y i| := by
    simpa [Real.dist_eq] using lipschitzWith_one_piecewiseContractMap.dist_le_mul (x i) (y i)
  have h2 : ‖(x - y) i‖ ≤ ‖x - y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) i
  simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans h2

/-- Example 2.9: second iterate of `linftyPiecewiseMap` is
identically $0$. -/
@[simp]
lemma linftyPiecewiseMap_iterate_two (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    linftyPiecewiseMap^[2] x = 0 := by
  ext i
  change piecewiseContractMap^[2] (x i) = 0
  exact piecewiseContractMap_iterate_two (x i)

/-- Helper: $0$ is a fixed point of `linftyPiecewiseMap`. -/
private lemma linftyPiecewiseMap_zero : linftyPiecewiseMap 0 = 0 := by
  ext i
  exact piecewiseContractMap_zero

/-- Witness that `linftyPiecewiseMap` is logically contractive with $\lambda = 1/2$ and
$n_k = 2(k + 1)$ ($n_0 = 2$). -/
lemma isLogicallyContractiveWith_linftyPiecewiseMap :
    IsLogicallyContractiveWith linftyPiecewiseMap (1 / 2) (fun k ↦ 2 * (k + 1)) := by
  refine ⟨by norm_num, by norm_num, fun a b hab ↦ by dsimp only; omega, by dsimp only; omega,
    lipschitzWith_one_linftyPiecewiseMap, fun k ↦ ⟨pow_nonneg (by norm_num) _, ?_⟩⟩
  have hzero : linftyPiecewiseMap^[2 * (k + 1)] = fun _ : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ 0 := by
    ext x
    have heq : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [heq, iterate_add_apply, linftyPiecewiseMap_iterate_two,
      Function.iterate_fixed linftyPiecewiseMap_zero (2 * k)]
  rw [hzero]
  exact (LipschitzWith.const (0 : lp (fun _ : ℕ ↦ ℝ) ∞)).weaken zero_le

/-- Example 2.9: `linftyPiecewiseMap` is logically contractive on
$\ell^\infty(\mathbb{N})$ with unique fixed point $0$. -/
theorem isLogicallyContractive_linftyPiecewiseMap :
    IsLogicallyContractive linftyPiecewiseMap :=
  isLogicallyContractiveWith_linftyPiecewiseMap.isLogicallyContractive

/-- Example 2.9: the unique fixed point of `linftyPiecewiseMap` is $0$. -/
theorem fixedPoint_linftyPiecewiseMap_eq_zero :
    isLogicallyContractiveWith_linftyPiecewiseMap.fixedPoint = 0 :=
  (isLogicallyContractiveWith_linftyPiecewiseMap.fixedPoint_unique linftyPiecewiseMap_zero).symm

/-- Example 2.9: `linftyPiecewiseMap` is not a Banach contraction on
$\ell^\infty(\mathbb{N})$ for any constant $K < 1$. -/
theorem not_contractingWith_linftyPiecewiseMap (K : ℝ≥0) :
    ¬ ContractingWith K linftyPiecewiseMap := by
  intro hK
  let x : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun _ ↦ (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩
  let y : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun _ ↦ (2 : ℝ), memℓp_infty ⟨2, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩
  have hxy : dist x y ≤ 1 := by
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    change ‖(1 : ℝ) - 2‖ ≤ 1
    norm_num
  have hTxy : 1 ≤ dist (linftyPiecewiseMap x) (linftyPiecewiseMap y) := by
    rw [dist_eq_norm]
    have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (linftyPiecewiseMap x - linftyPiecewiseMap y) 0
    have hval : (linftyPiecewiseMap x - linftyPiecewiseMap y) 0 = -1 := by
      change piecewiseContractMap 1 - piecewiseContractMap 2 = -1
      rw [piecewiseContractMap_of_abs_le_one (by norm_num), piecewiseContractMap_of_two_le le_rfl]
      norm_num
    rw [hval] at h0
    simpa using h0
  have hle := hK.dist_le_mul x y
  have hKlt : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK.1
  nlinarith [NNReal.coe_nonneg K]

end LInftyExample

section AsymptoticallyNonexpansive

/-- Goebel–Kirk asymptotically nonexpansive self-map on a pseudometric space (Section 3,
`faruk_alpay.tex`): there exists a sequence $k_n \ge 1$ with $k_n \to 1$ such that
$d(T^n x, T^n y) \le k_n d(x, y)$ for all $n \in \mathbb{N}$ and $x, y \in X$. -/
@[expose] def IsAsymptoticallyNonexpansive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ k : ℕ → ℝ, (∀ n : ℕ, 1 ≤ k n) ∧ Tendsto k atTop (𝓝 1) ∧
    ∀ (n : ℕ) (x y : X), dist (T^[n] x) (T^[n] y) ≤ k n * dist x y

/-- Definitional unfolding of `IsAsymptoticallyNonexpansive`. -/
lemma isAsymptoticallyNonexpansive_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsAsymptoticallyNonexpansive T =
      (∃ k : ℕ → ℝ, (∀ n : ℕ, 1 ≤ k n) ∧ Tendsto k atTop (𝓝 1) ∧
        ∀ (n : ℕ) (x y : X), dist (T^[n] x) (T^[n] y) ≤ k n * dist x y) :=
  rfl

/-- Unfolding equivalence for `IsAsymptoticallyNonexpansive`. -/
@[simp]
lemma isAsymptoticallyNonexpansive_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAsymptoticallyNonexpansive T ↔
      ∃ k : ℕ → ℝ, (∀ n : ℕ, 1 ≤ k n) ∧ Tendsto k atTop (𝓝 1) ∧
        ∀ (n : ℕ) (x y : X), dist (T^[n] x) (T^[n] y) ≤ k n * dist x y :=
  Iff.rfl

/-- Bridge on normed spaces to `IsAsymptoticallyNonexpansiveOn Set.univ T`. -/
theorem isAsymptoticallyNonexpansive_iff_on_univ {E : Type*} [NormedAddCommGroup E] (T : E → E) :
    IsAsymptoticallyNonexpansive T ↔ IsAsymptoticallyNonexpansiveOn Set.univ T := by
  rw [isAsymptoticallyNonexpansive_iff, isAsymptoticallyNonexpansiveOn_iff_forall_nat]
  constructor
  · rintro ⟨k, _, hlim, hk⟩
    exact ⟨k, hlim, fun n x _ y _ ↦ by simpa [dist_eq_norm] using hk n x y⟩
  · rintro ⟨k, hlim, hk⟩
    refine ⟨fun n ↦ max (k n) 1, fun n ↦ le_max_right _ _, ?_, fun n x y ↦ ?_⟩
    · have hmax := hlim.max (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [max_self] at hmax
    · dsimp only
      rw [dist_eq_norm, dist_eq_norm]
      exact (hk n (mem_univ x) (mem_univ y)).trans
        (mul_le_mul_of_nonneg_right (le_max_left (k n) 1) (norm_nonneg (x - y)))

/-- Proposition 3.1, remark on Goebel–Kirk definition: every
nonexpansive self-map is asymptotically nonexpansive via the constant sequence $k_n \equiv 1$. -/
theorem isAsymptoticallyNonexpansive_of_lipschitzWith {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : LipschitzWith 1 T) :
    IsAsymptoticallyNonexpansive T := by
  refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, tendsto_const_nhds, fun n x y ↦ ?_⟩
  simpa using (hT.iterate n).dist_le_mul x y

/-- Every logically contractive self-map is asymptotically nonexpansive. -/
theorem IsLogicallyContractive.isAsymptoticallyNonexpansive {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : IsLogicallyContractive T) :
    IsAsymptoticallyNonexpansive T := by
  obtain ⟨_, _, hw⟩ := hT
  exact isAsymptoticallyNonexpansive_of_lipschitzWith hw.nonexpansive

/-- Proposition 3.1(3), part A: the identity map on any
pseudometric space is asymptotically nonexpansive via $k_n = 1 + \frac{1}{n + 1}$. -/
theorem isAsymptoticallyNonexpansive_id (X : Type*) [PseudoMetricSpace X] :
    IsAsymptoticallyNonexpansive (id : X → X) := by
  refine ⟨fun n ↦ 1 + 1 / ((n : ℝ) + 1), fun n ↦ ?_, ?_, fun n x y ↦ ?_⟩
  · have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  · simp only [iterate_id, id_eq]
    have hk : 1 ≤ 1 + 1 / ((n : ℝ) + 1) := by
      have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    calc
      dist x y = 1 * dist x y := (one_mul _).symm
      _ ≤ (1 + 1 / ((n : ℝ) + 1)) * dist x y := mul_le_mul_of_nonneg_right hk dist_nonneg

/-- Proposition 3.1(3), part B: on any nontrivial metric space,
the identity map is not logically contractive. -/
theorem not_isLogicallyContractive_id (X : Type*) [MetricSpace X] [Nontrivial X] :
    ¬ IsLogicallyContractive (id : X → X) := by
  rintro ⟨lam, n, hT⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have hle : dist x y ≤ lam * dist x y := by
    have hstep := hT.contractingWith_first.dist_le_mul x y
    rw [iterate_id, id_eq, id_eq] at hstep
    exact hstep
  nlinarith [hT.lam_lt_one]

end AsymptoticallyNonexpansive

section CubicMeirKeeler

/-- Underlying scalar formula $T(x) = x - c(x - 1/2)^3$ from Proposition 3.1(2). -/
@[expose] noncomputable def cubicMeirKeelerFun (c x : ℝ) : ℝ :=
  x - c * (x - 1 / 2) ^ 3

/-- Definitional unfolding of `cubicMeirKeelerFun`. -/
lemma cubicMeirKeelerFun_def (c x : ℝ) :
    cubicMeirKeelerFun c x = x - c * (x - 1 / 2) ^ 3 :=
  rfl

/-- Invariance of `[0, 1]` under `cubicMeirKeelerFun c` for $c \in (0, 4/3]$. -/
lemma cubicMeirKeelerFun_mem_Icc {c x : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 4 / 3)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cubicMeirKeelerFun c x ∈ Set.Icc (0 : ℝ) 1 := by
  set u : ℝ := x - 1 / 2
  have hu_eq : u = x - 1 / 2 := rfl
  have hu1 : -1 / 2 ≤ u := by linarith [hx.1]
  have hu2 : u ≤ 1 / 2 := by linarith [hx.2]
  have husq : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hfac1 : 0 ≤ 1 - c * u ^ 2 := by nlinarith
  have hfac2 : 1 - c * u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  have hval : cubicMeirKeelerFun c x = 1 / 2 + u * (1 - c * u ^ 2) := by
    dsimp [cubicMeirKeelerFun]; rw [hu_eq]; ring
  rw [hval, Set.mem_Icc]
  constructor <;> nlinarith

/-- Self-map $T : [0, 1] \to [0, 1]$, $T(x) = x - c(x - 1/2)^3$, for $c \in (0, 4/3]$
(Proposition 3.1(2)). -/
@[expose] noncomputable def cubicMeirKeelerMap {c : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 4 / 3)
    (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨cubicMeirKeelerFun c x, cubicMeirKeelerFun_mem_Icc hc0 hc4 x.2⟩

/-- Coercion evaluation of `cubicMeirKeelerMap`. -/
@[simp]
lemma coe_cubicMeirKeelerMap {c : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 4 / 3)
    (x : Set.Icc (0 : ℝ) 1) :
    ((cubicMeirKeelerMap hc0 hc4 x : Set.Icc (0 : ℝ) 1) : ℝ) = cubicMeirKeelerFun c x :=
  rfl

/-- Algebraic difference identity for $T(y) - T(x)$ in Proposition 3.1(2). -/
private lemma cubicMeirKeelerFun_sub (c x y : ℝ) :
    cubicMeirKeelerFun c y - cubicMeirKeelerFun c x =
      (y - x) - c * ((y - x) ^ 3 / 4 + 3 * (y - x) * ((x - 1 / 2) + (y - 1 / 2)) ^ 2 / 4) := by
  dsimp [cubicMeirKeelerFun]
  ring

/-- Monotonicity of `cubicMeirKeelerFun c` on `[0, 1]` for $c \le 4/3$. -/
private lemma cubicMeirKeelerFun_mono {c x y : ℝ} (hc4 : c ≤ 4 / 3)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    cubicMeirKeelerFun c x ≤ cubicMeirKeelerFun c y := by
  have hd : cubicMeirKeelerFun c y - cubicMeirKeelerFun c x =
      (y - x) * (1 - c * ((y - 1 / 2) ^ 2 + (y - 1 / 2) * (x - 1 / 2) + (x - 1 / 2) ^ 2)) := by
    dsimp [cubicMeirKeelerFun]; ring
  have h1 : -1 / 2 ≤ x - 1 / 2 := by linarith [hx.1]
  have h2 : x - 1 / 2 ≤ 1 / 2 := by linarith [hx.2]
  have h3 : -1 / 2 ≤ y - 1 / 2 := by linarith [hy.1]
  have h4 : y - 1 / 2 ≤ 1 / 2 := by linarith [hy.2]
  have hquad : (y - 1 / 2) ^ 2 + (y - 1 / 2) * (x - 1 / 2) + (x - 1 / 2) ^ 2 ≤ 3 / 4 := by
    nlinarith [sq_nonneg ((y - 1 / 2) - (x - 1 / 2)), sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]
  have hfac : 0 ≤ 1 - c * ((y - 1 / 2) ^ 2 + (y - 1 / 2) * (x - 1 / 2) + (x - 1 / 2) ^ 2) := by
    nlinarith [sq_nonneg ((y - 1 / 2) + (x - 1 / 2) / 2), sq_nonneg (x - 1 / 2)]
  have hmul : 0 ≤ (y - x) *
      (1 - c * ((y - 1 / 2) ^ 2 + (y - 1 / 2) * (x - 1 / 2) + (x - 1 / 2) ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hxy) hfac
  linarith

/-- Proposition 3.1(2), part A: for $c \in (0, 4/3]$,
`cubicMeirKeelerMap` is a Meir–Keeler contraction on `[0, 1]` with
$\delta(\varepsilon) = \frac{c}{8}\varepsilon^3$ for $0 < \varepsilon \le 1$. -/
theorem isMeirKeelerContraction_cubicMeirKeelerMap {c : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 4 / 3) :
    IsMeirKeelerContraction (cubicMeirKeelerMap hc0 hc4) := by
  intro ε hε
  rcases lt_or_ge 1 ε with hgt | hle1
  · refine ⟨1, zero_lt_one, fun x y hdist _ ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    have hx1 := x.2.1; have hx2 := x.2.2; have hy1 := y.2.1; have hy2 := y.2.2
    rcases le_abs.mp hdist with h1 | h2 <;> linarith
  · refine ⟨c / 8 * ε ^ 3, by positivity, fun x y hlo hhi ↦ ?_⟩
    suffices hordered : ∀ a b : Set.Icc (0 : ℝ) 1,
        (a : ℝ) ≤ b → ε ≤ (b : ℝ) - a → (b : ℝ) - a < ε + c / 8 * ε ^ 3 →
          dist (cubicMeirKeelerMap hc0 hc4 a) (cubicMeirKeelerMap hc0 hc4 b) < ε by
      rcases le_total (x : ℝ) y with hxy | hyx
      · refine hordered x y hxy ?_ ?_
        · rwa [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hlo
        · rwa [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hhi
      · rw [dist_comm]
        refine hordered y x hyx ?_ ?_
        · rwa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)] at hlo
        · rwa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)] at hhi
    intro a b hab hlo' hhi'
    have hmono : cubicMeirKeelerFun c a ≤ cubicMeirKeelerFun c b :=
      cubicMeirKeelerFun_mono hc4 a.2 b.2 hab
    rw [Subtype.dist_eq, Real.dist_eq, coe_cubicMeirKeelerMap, coe_cubicMeirKeelerMap,
      abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub, cubicMeirKeelerFun_sub]
    set h : ℝ := (b : ℝ) - a
    have hh0 : 0 ≤ h := sub_nonneg.mpr hab
    have hpow : ε ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ hε.le hlo' 3
    have hsq : 0 ≤ 3 * h * (((a : ℝ) - 1 / 2) + ((b : ℝ) - 1 / 2)) ^ 2 / 4 := by positivity
    nlinarith

/-- Lower bound along iterates near $1/2$: for $r \in [0, 1/2]$ and $m \in \mathbb{N}$,
$(1 - c r^2)^m r \le T^{[m]}(1/2 + r) - 1/2 \le r$. -/
private lemma cubicMeirKeelerMap_iterate_near_mid {c : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 4 / 3)
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) (m : ℕ) :
    (1 - c * r ^ 2) ^ m * r ≤
      (((cubicMeirKeelerMap hc0 hc4)^[m] ⟨1 / 2 + r, by constructor <;> linarith⟩ :
        Set.Icc (0 : ℝ) 1) : ℝ) - 1 / 2 ∧
      (((cubicMeirKeelerMap hc0 hc4)^[m] ⟨1 / 2 + r, by constructor <;> linarith⟩ :
        Set.Icc (0 : ℝ) 1) : ℝ) - 1 / 2 ≤ r := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [iterate_succ_apply']
    set yk : Set.Icc (0 : ℝ) 1 :=
      (cubicMeirKeelerMap hc0 hc4)^[k] ⟨1 / 2 + r, by constructor <;> linarith⟩
    set u : ℝ := (yk : ℝ) - 1 / 2
    have hu_eq : u = (yk : ℝ) - 1 / 2 := rfl
    have hu0 : 0 ≤ u := le_trans (mul_nonneg (pow_nonneg (by nlinarith) k) hr0) ih.1
    have hur : u ≤ r := ih.2
    have hstep : (((cubicMeirKeelerMap hc0 hc4 yk : Set.Icc (0 : ℝ) 1) : ℝ) - 1 / 2) =
        u * (1 - c * u ^ 2) := by
      rw [coe_cubicMeirKeelerMap]
      dsimp [cubicMeirKeelerFun]
      rw [hu_eq]
      ring
    rw [hstep]
    have husq : u ^ 2 ≤ r ^ 2 := by nlinarith
    have hfac1 : 1 - c * r ^ 2 ≤ 1 - c * u ^ 2 := by nlinarith
    have hfac2 : 1 - c * u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hnonneg : 0 ≤ 1 - c * r ^ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · calc
        (1 - c * r ^ 2) ^ (k + 1) * r = (1 - c * r ^ 2) * ((1 - c * r ^ 2) ^ k * r) := by ring
        _ ≤ (1 - c * u ^ 2) * u := mul_le_mul hfac1 ih.1 (mul_nonneg (pow_nonneg hnonneg k) hr0)
          (le_trans hnonneg hfac1)
        _ = u * (1 - c * u ^ 2) := mul_comm _ _
    · calc
        u * (1 - c * u ^ 2) ≤ u * 1 := mul_le_mul_of_nonneg_left hfac2 hu0
        _ = u := mul_one u
        _ ≤ r := hur

/-- Proposition 3.1(2), part B: for $c \in (0, 4/3]$,
`cubicMeirKeelerMap` is not logically contractive because $(T^m)'(1/2) = 1$ for every $m \ge 1$. -/
theorem not_isLogicallyContractive_cubicMeirKeelerMap {c : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 4 / 3) :
    ¬ IsLogicallyContractive (cubicMeirKeelerMap hc0 hc4) := by
  rintro ⟨lam, n, hT⟩
  set m : ℕ := n 0
  set mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid_fix : ∀ k : ℕ, (cubicMeirKeelerMap hc0 hc4)^[k] mid = mid := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', ih]
      ext
      simp [cubicMeirKeelerFun, mid]
  have htend : Tendsto (fun t : ℝ ↦ (1 - c * t ^ 2) ^ m) (𝓝 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - c * t ^ 2) (𝓝 0) (𝓝 (1 - c * (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (continuous_id.pow 2).continuousAt)
    simpa using h1.pow m
  have hlt1 : lam < 1 := hT.lam_lt_one
  have hev : ∀ᶠ t : ℝ in 𝓝 0, lam < (1 - c * t ^ 2) ^ m :=
    (tendsto_order.mp htend).1 lam hlt1
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδball⟩ := hev
  set r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr_le : r ≤ 1 / 2 := min_le_left _ _
  have hr_ball : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hlam_lt : lam < (1 - c * r ^ 2) ^ m := hδball hr_ball
  set x : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + r, by constructor <;> linarith⟩
  have hlow := (cubicMeirKeelerMap_iterate_near_mid hc0 hc4 hr_pos.le hr_le m).1
  have hdist_x : dist x mid = r := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [x, mid]
    rw [add_sub_cancel_left, abs_of_pos hr_pos]
  have hdist_Tx : (1 - c * r ^ 2) ^ m * r ≤
      dist ((cubicMeirKeelerMap hc0 hc4)^[m] x) ((cubicMeirKeelerMap hc0 hc4)^[m] mid) := by
    rw [hmid_fix m, Subtype.dist_eq, Real.dist_eq]
    dsimp [mid]
    exact hlow.trans (le_abs_self _)
  have hlip := (hT.lipschitzWith_event 0).dist_le_mul x mid
  change dist ((cubicMeirKeelerMap hc0 hc4)^[m] x) ((cubicMeirKeelerMap hc0 hc4)^[m] mid) ≤
    lam ^ 1 * dist x mid at hlip
  rw [pow_one, hdist_x] at hlip
  nlinarith

end CubicMeirKeeler

section IncomparabilitySummary

/-- Proposition 3.1: combined incomparability statement showing
(1) a logically contractive map that is not Meir–Keeler, (2) a Meir–Keeler contraction that is not
logically contractive, (3) an asymptotically nonexpansive map that is not logically contractive,
and that every nonexpansive (hence every logically contractive) map is asymptotically
nonexpansive. -/
theorem incomparability :
    (∃ T : ℝ → ℝ, IsLogicallyContractive T ∧ ¬ IsMeirKeelerContraction T) ∧
      (∃ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
        IsMeirKeelerContraction T ∧ ¬ IsLogicallyContractive T) ∧
      (∃ T : ℝ → ℝ, IsAsymptoticallyNonexpansive T ∧ ¬ IsLogicallyContractive T) ∧
      (∀ {X : Type*} [PseudoMetricSpace X] (T : X → X),
        LipschitzWith 1 T → IsAsymptoticallyNonexpansive T) :=
  ⟨⟨piecewiseContractMap, isLogicallyContractive_piecewiseContractMap,
      not_isMeirKeelerContraction_piecewiseContractMap⟩,
    ⟨cubicMeirKeelerMap zero_lt_one (by norm_num),
      isMeirKeelerContraction_cubicMeirKeelerMap zero_lt_one (by norm_num),
      not_isLogicallyContractive_cubicMeirKeelerMap zero_lt_one (by norm_num)⟩,
    ⟨id, isAsymptoticallyNonexpansive_id ℝ, not_isLogicallyContractive_id ℝ⟩,
    fun _ hT ↦ isAsymptoticallyNonexpansive_of_lipschitzWith hT⟩

end IncomparabilitySummary

end Papers.arxiv_2508_07059
