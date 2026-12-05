module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Papers.arxiv_2506_03974.Biconjugate
public import Papers.arxiv_2506_03974.NodeDefs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Least-Squares Data-Fitting Term and Canonical Penalty Instances

Concrete instantiations of the blanket assumptions, Fenchel conjugates, key biconjugate parameters
$(\tau, \mu, \kappa)$, and closed-form convex relaxations $g^{\star\star}$ for the least-squares
data-fitting loss and the canonical scalar regularization penalties (Big-M box indicator,
quadratic $\ell_2^2$ penalty, and absolute-value $\ell_1$ penalty) studied in Elvira, Guyard, and
Herzet (`arXiv:2506.03974`, formalized under standard Lean axioms).

## Main declarations

- **Least-squares data-fitting loss**: `leastSquaresLoss`, `leastSquaresLoss_def`,
  `leastSquaresLoss_apply`, `dataFitAssumptions_leastSquaresLoss`,
  `fenchelConjugate_leastSquaresLoss`.
- **Big-M box indicator penalty**: `bigMPenalty`, `bigMPenalty_def`, `bigMPenalty_apply`,
  `isZeroMinimized_bigMPenalty`, `lowerSemicontinuous_bigMPenalty`,
  `convex_epigraph_bigMPenalty`, `isCoercive_bigMPenalty`, `even_bigMPenalty`,
  `fenchelConjugate_bigMPenalty`, `pertSlope_bigMPenalty`, `pertLimit_bigMPenalty`,
  `pertRightSlope_bigMPenalty`, `biconjugate_regFun_bigMPenalty`.
- **Quadratic $\ell_2^2$ penalty**: `quadPenalty`, `quadPenalty_def`, `quadPenalty_apply`,
  `isZeroMinimized_quadPenalty`, `lowerSemicontinuous_quadPenalty`,
  `convex_epigraph_quadPenalty`, `isCoercive_quadPenalty`, `even_quadPenalty`,
  `fenchelConjugate_quadPenalty`, `pertSlope_quadPenalty`, `pertLimit_quadPenalty`,
  `pertRightSlope_quadPenalty`, `biconjugate_regFun_quadPenalty`.
- **Absolute-value $\ell_1$ penalty**: `absPenalty`, `absPenalty_def`, `absPenalty_apply`,
  `isZeroMinimized_absPenalty`, `lowerSemicontinuous_absPenalty`,
  `convex_epigraph_absPenalty`, `isCoercive_absPenalty`, `even_absPenalty`,
  `fenchelConjugate_absPenalty`, `pertSlope_absPenalty`, `pertLimit_absPenalty`,
  `pertRightSlope_absPenalty`, `biconjugate_regFun_absPenalty`.
- **Root-node least-squares relaxations**:
  `nodeRelaxObjFun_leastSquaresLoss_bigMPenalty_empty_empty`,
  `nodeRelaxObjFun_leastSquaresLoss_quadPenalty_empty_empty`,
  `nodeRelaxObjFun_leastSquaresLoss_absPenalty_empty_empty`,
  `nodeRelaxInf_leastSquaresLoss_le_nodeObjFun`.

## Source correspondence

- `sections/introduction.tex`:
  least-squares loss `(4)`, `\label{table:examples:intro}` (Rows 1 and 2).
- `img/biconj.tex`:
  `\label{fig:relaxregfunc}` (Panels 1, 2, and 3).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2506_03974

/-! ### Private supremum and subdifferential helpers -/

section PrivateHelpers

private lemma le_iSup_mem {P : ℝ → Prop} {v : ℝ} (hv : P v) :
    (v : EReal) ≤ ⨆ (u : ℝ) (_ : P u), (u : EReal) :=
  (le_iSup (fun _ : P v ↦ (v : EReal)) hv).trans
    (le_iSup (fun u : ℝ ↦ ⨆ (_ : P u), (u : EReal)) v)

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ x) :
    x = ⊤ := by
  by_contra hne
  rcases eq_or_ne x ⊥ with rfl | hbot
  · exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  · have hlt : x < ((x.toReal + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hne hbot, EReal.coe_lt_coe_iff]; exact lt_add_one x.toReal
    exact not_le_of_gt hlt (h (x.toReal + 1))

private lemma iSup_eq_coe_of_iff_le {P : ℝ → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hiff : ∀ v : ℝ, 0 ≤ v → (P v ↔ v ≤ c)) :
    (⨆ (v : ℝ) (_ : 0 ≤ v ∧ P v), (v : EReal)) = (c : EReal) := by
  refine le_antisymm ?_ (le_iSup_mem ⟨hc, (hiff c hc).2 le_rfl⟩)
  exact iSup_le fun v ↦ iSup_le fun ⟨hv, hPv⟩ ↦ EReal.coe_le_coe_iff.2 ((hiff v hv).1 hPv)

private lemma iSup_eq_coe_of_singleton {S : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (hS : S = {c}) :
    (⨆ (v : ℝ) (_ : 0 ≤ v ∧ v ∈ S), (v : EReal)) = (c : EReal) := by
  subst hS
  refine le_antisymm ?_ (le_iSup_mem ⟨hc, Set.mem_singleton c⟩)
  exact iSup_le fun v ↦ iSup_le fun ⟨_, hv⟩ ↦ by rw [Set.mem_singleton_iff.1 hv]

private lemma iSup_eq_top_of_Ici_subset {S : Set ℝ} (hsub : Set.Ici (0 : ℝ) ⊆ S) :
    (⨆ (v : ℝ) (_ : 0 ≤ v ∧ v ∈ S), (v : EReal)) = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
  have hv0 : 0 ≤ max (0 : ℝ) r := le_max_left 0 r
  exact (EReal.coe_le_coe_iff.2 (le_max_right 0 r)).trans (le_iSup_mem ⟨hv0, hsub hv0⟩)

private lemma subdifferential_mul_abs_pos {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) :
    TauCeti.subdifferential (innerₗ ℝ) (fun v : ℝ ↦ ((c * |v| : ℝ) : EReal)) u = {c} := by
  ext z
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · intro hz
    have h1 := hz (u + 1)
    have h2 := hz (u / 2)
    rw [abs_of_pos hu, abs_of_pos (by linarith : 0 < u + 1)] at h1
    rw [abs_of_pos hu, abs_of_pos (half_pos hu)] at h2
    exact le_antisymm (by linarith) (by nlinarith)
  · rintro rfl v
    rw [abs_of_pos hu]
    have hmul : z * v ≤ z * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) hc
    linarith

private lemma Ici_zero_subset_subdifferential_box {M : ℝ} (hM : 0 ≤ M) :
    Set.Ici (0 : ℝ) ⊆
      TauCeti.subdifferential (innerₗ ℝ)
        (fun x : ℝ ↦ if x ∈ {x' : ℝ | |x'| ≤ M} then ((0 : ℝ) : EReal) else ⊤) M := by
  intro z hz
  have hM_mem : M ∈ {x' : ℝ | |x'| ≤ M} := by simp [abs_of_nonneg hM]
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ ℝ) hM_mem]
  intro x' hx'
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.2 ((le_abs_self x').trans hx'))

private lemma subdifferential_half_mul_sq {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun y : ℝ ↦ (((c / 2) * y ^ 2 : ℝ) : EReal)) x =
      {c * x} := by
  ext z
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · intro hz
    set δ : ℝ := (z - c * x) / (c + 1)
    have hpos : 0 < c + 1 := by linarith
    have hδ_rel : z - c * x = (c + 1) * δ := by dsimp only [δ]; field_simp [hpos.ne']
    have hsq : 0 ≤ (c / 2) * (x + δ) ^ 2 - ((c / 2) * x ^ 2 + z * (x + δ - x)) :=
      sub_nonneg.2 (hz (x + δ))
    have hid :
        (c / 2) * (x + δ) ^ 2 - ((c / 2) * x ^ 2 + z * (x + δ - x)) =
          (c / 2) * δ ^ 2 - δ * (z - c * x) := by ring
    rw [hid, hδ_rel] at hsq
    have hδ0 : δ = 0 := by nlinarith [sq_nonneg δ]
    exact sub_eq_zero.1 (by rw [hδ_rel, hδ0, mul_zero])
  · rintro rfl y
    have hdiff : (c / 2) * y ^ 2 - ((c / 2) * x ^ 2 + (c * x) * (y - x)) =
        (c / 2) * (y - x) ^ 2 := by ring
    have hnn : 0 ≤ (c / 2) * (y - x) ^ 2 := by positivity
    linarith

end PrivateHelpers

/-! ### Least-squares data-fitting loss -/

section LeastSquaresLoss

/-- Least-squares data-fitting functional $f(w) = \frac{1}{2} \|y - w\|_2^2$ on
$\mathbb{R}^m$. -/
noncomputable def leastSquaresLoss {m : ℕ} (y w : EuclideanSpace ℝ (Fin m)) : EReal :=
  (((1 / 2 : ℝ) * ‖y - w‖ ^ 2 : ℝ) : EReal)

/-- Unapplied function unfolding of `leastSquaresLoss`. -/
theorem leastSquaresLoss_def {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    leastSquaresLoss y = fun w ↦ (((1 / 2 : ℝ) * ‖y - w‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `leastSquaresLoss`. -/
@[simp, grind =] theorem leastSquaresLoss_apply {m : ℕ}
    (y w : EuclideanSpace ℝ (Fin m)) :
    leastSquaresLoss y w = (((1 / 2 : ℝ) * ‖y - w‖ ^ 2 : ℝ) : EReal) := by rfl

/-- For every observation vector $y \in \mathbb{R}^m$, the least-squares loss
$f(w) = \frac{1}{2} \|y - w\|_2^2$ satisfies `DataFitAssumptions`. -/
theorem dataFitAssumptions_leastSquaresLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    DataFitAssumptions (leastSquaresLoss y) := by
  rw [dataFitAssumptions_iff]
  refine ⟨fun w ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leastSquaresLoss_apply]; exact EReal.coe_ne_bot _
  · rw [leastSquaresLoss_def]
    exact (EReal.continuous_coe_iff.2
      (((continuous_const.sub continuous_id).norm.pow 2).const_mul (1 / 2))).lowerSemicontinuous
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change leastSquaresLoss y p₁.1 ≤ (p₁.2 : EReal) at hp₁
    change leastSquaresLoss y p₂.1 ≤ (p₂.2 : EReal) at hp₂
    change leastSquaresLoss y (a • p₁.1 + b • p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
    rw [leastSquaresLoss_apply, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    set u : EuclideanSpace ℝ (Fin m) := y - p₁.1
    set v : EuclideanSpace ℝ (Fin m) := y - p₂.1
    have hsub : y - (a • p₁.1 + b • p₂.1) = a • u + b • v := by
      calc
        y - (a • p₁.1 + b • p₂.1) = (a + b) • y - (a • p₁.1 + b • p₂.1) := by rw [hab, one_smul]
        _ = a • u + b • v := by dsimp only [u, v]; rw [add_smul, smul_sub, smul_sub]; abel
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have hdiff :
          (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - (a * ‖u‖ + b * ‖v‖) ^ 2 =
            a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
      rw [hab, one_mul] at hdiff
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg ha hb]
    rw [hsub]; nlinarith
  · exact ⟨0, fun w ↦ by rw [leastSquaresLoss_apply, EReal.coe_le_coe_iff]; positivity⟩
  · have hdom : {w | leastSquaresLoss y w ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun w ↦ by
      change leastSquaresLoss y w ≠ ⊤; rw [leastSquaresLoss_apply]; exact EReal.coe_ne_top _
    rw [hdom, interior_univ]; exact Set.mem_univ 0
  · have hfun : (fun w : EuclideanSpace ℝ (Fin m) ↦ (leastSquaresLoss y w).toReal) =
        fun w ↦ (1 / 2 : ℝ) * inner ℝ (y - w) (y - w) := by
      ext w; rw [leastSquaresLoss_apply, EReal.toReal_coe, real_inner_self_eq_norm_sq]
    rw [hfun]
    exact ((((differentiable_const y).sub differentiable_id).inner ℝ
      ((differentiable_const y).sub differentiable_id)).const_mul (1 / 2)).differentiableOn

/-- Fenchel conjugate of the least-squares data-fitting functional:
$(f_y)^\star(u) = \frac{1}{2} \|u\|_2^2 + \langle y, u \rangle$. -/
theorem fenchelConjugate_leastSquaresLoss {m : ℕ} (y u : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) (leastSquaresLoss y) u =
      (((1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ y u : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin m))) fun w ↦ ?_
    rw [innerₗ_apply_apply, leastSquaresLoss_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hexpand : ‖(y - w) + u‖ ^ 2 =
        ‖y - w‖ ^ 2 + 2 * (inner ℝ y u - inner ℝ w u) + ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, inner_sub_left]
    linarith [sq_nonneg ‖(y - w) + u‖]
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (leastSquaresLoss y) (y + u) u
    rw [innerₗ_apply_apply, leastSquaresLoss_apply, ← EReal.coe_sub] at hsub
    refine le_trans (le_of_eq ?_) hsub
    congr 1
    have hnorm : ‖y - (y + u)‖ ^ 2 = ‖u‖ ^ 2 := by simp
    rw [hnorm, inner_add_left, real_inner_self_eq_norm_sq]
    ring

end LeastSquaresLoss

/-! ### Big-M box indicator penalty -/

section BigMPenalty

/-- Big-M box indicator penalty $h(x) = \iota_{[-M, M]}(x)$, equal to `0` when $|x| \le M$ and
$+\infty$ otherwise. -/
noncomputable def bigMPenalty (M x : ℝ) : EReal :=
  if |x| ≤ M then 0 else ⊤

/-- Unapplied function unfolding of `bigMPenalty`. -/
theorem bigMPenalty_def (M : ℝ) :
    bigMPenalty M = fun x ↦ if |x| ≤ M then 0 else ⊤ := by rfl

/-- Pointwise evaluation of `bigMPenalty`. -/
@[simp, grind =] theorem bigMPenalty_apply (M x : ℝ) :
    bigMPenalty M x = if |x| ≤ M then 0 else ⊤ := by rfl

/-- For $M > 0$, `bigMPenalty M` satisfies the origin-minimization hypothesis `(H1)`. -/
theorem isZeroMinimized_bigMPenalty {M : ℝ} (hM : 0 < M) :
    IsZeroMinimized (bigMPenalty M) := by
  rw [isZeroMinimized_iff]
  refine ⟨by simp [hM.le], fun x ↦ ?_, ⟨M, hM, by simp [abs_of_pos hM]⟩⟩
  simp only [bigMPenalty_apply]; split_ifs <;> simp

/-- For every $M \in \mathbb{R}$, `bigMPenalty M` is lower semicontinuous (`(H2)`). -/
theorem lowerSemicontinuous_bigMPenalty (M : ℝ) :
    LowerSemicontinuous (bigMPenalty M) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha_top
  · simp [isClosed_univ]
  · rcases le_or_gt (0 : EReal) a with ha0 | ha0
    · have hpre : bigMPenalty M ⁻¹' Set.Iic a = (fun x : ℝ ↦ |x|) ⁻¹' Set.Iic M := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, bigMPenalty_apply]
        split_ifs with hx <;> simp [hx, ha0, ha_top.not_ge]
      rw [hpre]; exact isClosed_Iic.preimage continuous_abs
    · have hpre : bigMPenalty M ⁻¹' Set.Iic a = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
          bigMPenalty_apply]
        split_ifs
        · exact ha0
        · exact ha_top
      rw [hpre]; exact isClosed_empty

/-- For every $M \in \mathbb{R}$, `bigMPenalty M` has convex real epigraph (`(H3)`). -/
theorem convex_epigraph_bigMPenalty (M : ℝ) :
    Convex ℝ {p : ℝ × ℝ | bigMPenalty M p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change bigMPenalty M p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change bigMPenalty M p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change bigMPenalty M (a * p₁.1 + b * p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [bigMPenalty_apply] at hp₁ hp₂ ⊢
  have hx₁ : |p₁.1| ≤ M := by by_contra hnot; simp [hnot] at hp₁
  have hx₂ : |p₂.1| ≤ M := by by_contra hnot; simp [hnot] at hp₂
  simp only [hx₁, ↓reduceIte, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁
  simp only [hx₂, ↓reduceIte, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₂
  have hx : |a * p₁.1 + b * p₂.1| ≤ M := by
    calc
      |a * p₁.1 + b * p₂.1| ≤ |a * p₁.1| + |b * p₂.1| := abs_add_le _ _
      _ = a * |p₁.1| + b * |p₂.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  simp only [hx, ↓reduceIte, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  nlinarith

/-- For every $M \in \mathbb{R}$, `bigMPenalty M` is coercive (`(H4)`). -/
theorem isCoercive_bigMPenalty (M : ℝ) :
    VariationalAnalysis.IsCoercive (bigMPenalty M) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  refine fun C ↦ ⟨max M 0 + 1, fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx
  have hnot : ¬ |x| ≤ M := by linarith [le_max_left M 0]
  simp [hnot]

/-- For every $M \in \mathbb{R}$, `bigMPenalty M` is an even function (`(H5)`). -/
theorem even_bigMPenalty (M : ℝ) :
    Function.Even (bigMPenalty M) := fun x ↦ by simp [abs_neg]

/-- Fenchel conjugate of the Big-M box indicator for $M \ge 0$:
$(\iota_{[-M, M]})^\star(v) = M |v|$. -/
theorem fenchelConjugate_bigMPenalty {M : ℝ} (hM : 0 ≤ M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (bigMPenalty M) v = ((M * |v| : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, bigMPenalty_apply]
    split_ifs with hx
    · rw [sub_zero, EReal.coe_le_coe_iff]
      calc
        v * x ≤ |v * x| := le_abs_self _
        _ = |x| * |v| := by rw [abs_mul, mul_comm]
        _ ≤ M * |v| := mul_le_mul_of_nonneg_right hx (abs_nonneg v)
    · simp
  · rcases le_or_gt 0 v with hv | hv
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (bigMPenalty M) M v
      have hM_abs : |M| ≤ M := by rw [abs_of_nonneg hM]
      simpa [hM_abs, abs_of_nonneg hv, mul_comm] using hsub
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (bigMPenalty M) (-M) v
      have hM_abs : |-M| ≤ M := by rw [abs_neg, abs_of_nonneg hM]
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, bigMPenalty_apply, hM_abs,
        ↓reduceIte, sub_zero] at hsub
      rwa [abs_of_neg hv, show M * -v = v * -M by ring]

/-- Closed-form slope parameter $\tau = \lambda / M$ for `bigMPenalty M` ($M > 0$,
$\lambda > 0$). -/
theorem pertSlope_bigMPenalty {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    pertSlope (bigMPenalty M) lam = lam / M := by
  rw [pertSlope_def, pertSlopeEReal_def]
  have heq :
      (⨆ (v : ℝ)
        (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (bigMPenalty M) v ≤ (lam : EReal)),
        (v : EReal)) = ((lam / M : ℝ) : EReal) := by
    refine iSup_eq_coe_of_iff_le (div_nonneg hlam.le hM.le) fun v hv ↦ ?_
    rw [fenchelConjugate_bigMPenalty hM.le, abs_of_nonneg hv, EReal.coe_le_coe_iff,
      le_div_iff₀' hM]
  rw [heq, EReal.toReal_coe]

/-- Closed-form breakpoint parameter $\mu = M$ for `bigMPenalty M` ($M > 0$, $\lambda > 0$). -/
theorem pertLimit_bigMPenalty {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    pertLimit (bigMPenalty M) lam = (M : EReal) := by
  have hconj :
      TauCeti.fenchelConjugate (innerₗ ℝ) (bigMPenalty M) =
        fun v : ℝ ↦ ((M * |v| : ℝ) : EReal) :=
    funext (fenchelConjugate_bigMPenalty hM.le)
  have hsub :
      TauCeti.subdifferential (innerₗ ℝ)
          (TauCeti.fenchelConjugate (innerₗ ℝ) (bigMPenalty M))
          (pertSlope (bigMPenalty M) lam) = {M} := by
    rw [hconj, pertSlope_bigMPenalty hM hlam]
    exact subdifferential_mul_abs_pos hM.le (div_pos hlam hM)
  have hne :
      (TauCeti.subdifferential (innerₗ ℝ)
          (TauCeti.fenchelConjugate (innerₗ ℝ) (bigMPenalty M))
          (pertSlope (bigMPenalty M) lam)).Nonempty := by
    rw [hsub]; exact Set.singleton_nonempty M
  rw [pertLimit_eq_iSup hne]
  exact iSup_eq_coe_of_singleton hM.le hsub

/-- Closed-form right-slope parameter $\kappa = +\infty$ for `bigMPenalty M` ($M > 0$,
$\lambda > 0$). -/
theorem pertRightSlope_bigMPenalty {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    pertRightSlope (bigMPenalty M) lam = ⊤ := by
  have hlim := pertLimit_bigMPenalty hM hlam
  have hlt : pertLimit (bigMPenalty M) lam < ⊤ := by rw [hlim]; exact EReal.coe_lt_top M
  rw [pertRightSlope_eq_iSup hlt, hlim, EReal.toReal_coe]
  have hfun :
      bigMPenalty M = fun x : ℝ ↦ if x ∈ {x' : ℝ | |x'| ≤ M} then ((0 : ℝ) : EReal) else ⊤ := by
    ext x; simp
  rw [hfun]
  exact iSup_eq_top_of_Ici_subset (Ici_zero_subset_subdifferential_box hM.le)

/-- Closed-form biconjugate relaxation $g^{\star\star}(x)$ for the Big-M $\ell_0$-regularizer
$g(x) = \lambda \|x\|_0 + \iota_{[-M, M]}(x)$: equal to $(\lambda / M) |x|$ when $|x| \le M$, and
$+\infty$ otherwise. -/
theorem biconjugate_regFun_bigMPenalty {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) (x : ℝ) :
    biconjugate (regFun (bigMPenalty M) lam) x =
      if |x| ≤ M then (((lam / M) * |x| : ℝ) : EReal) else ⊤ := by
  rw [biconjugate_regFun_eq (isZeroMinimized_bigMPenalty hM)
    (lowerSemicontinuous_bigMPenalty M) (convex_epigraph_bigMPenalty M) (even_bigMPenalty M) hlam x,
    pertLimit_bigMPenalty hM hlam, pertSlope_bigMPenalty hM hlam]
  by_cases hx : |x| ≤ M
  · have hxE : ((|x| : ℝ) : EReal) ≤ (M : EReal) := EReal.coe_le_coe_iff.2 hx
    simp [hx, hxE]
  · have hxE : ¬ (((|x| : ℝ) : EReal) ≤ (M : EReal)) := fun h ↦ hx (EReal.coe_le_coe_iff.1 h)
    simp [hx, hxE]

end BigMPenalty

/-! ### Quadratic $\ell_2^2$ penalty -/

section QuadPenalty

/-- Quadratic $\ell_2^2$ scalar penalty $h(x) = \frac{\sigma}{2} x^2$. -/
noncomputable def quadPenalty (σ x : ℝ) : EReal :=
  (((σ / 2) * x ^ 2 : ℝ) : EReal)

/-- Unapplied function unfolding of `quadPenalty`. -/
theorem quadPenalty_def (σ : ℝ) :
    quadPenalty σ = fun x ↦ (((σ / 2) * x ^ 2 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `quadPenalty`. -/
@[simp, grind =] theorem quadPenalty_apply (σ x : ℝ) :
    quadPenalty σ x = (((σ / 2) * x ^ 2 : ℝ) : EReal) := by rfl

/-- For $\sigma \ge 0$, `quadPenalty σ` satisfies the origin-minimization hypothesis `(H1)`. -/
theorem isZeroMinimized_quadPenalty {σ : ℝ} (hσ : 0 ≤ σ) :
    IsZeroMinimized (quadPenalty σ) := by
  rw [isZeroMinimized_iff]
  refine ⟨by simp, fun x ↦ ?_, ⟨1, zero_lt_one, ?_⟩⟩
  · rw [quadPenalty_apply, EReal.coe_nonneg]; positivity
  · rw [quadPenalty_apply]; exact EReal.coe_ne_top _

/-- For every $\sigma \in \mathbb{R}$, `quadPenalty σ` is lower semicontinuous (`(H2)`). -/
theorem lowerSemicontinuous_quadPenalty (σ : ℝ) :
    LowerSemicontinuous (quadPenalty σ) := by
  rw [quadPenalty_def]
  exact (EReal.continuous_coe_iff.2
    ((continuous_id.pow 2).const_mul (σ / 2))).lowerSemicontinuous

/-- For $\sigma \ge 0$, `quadPenalty σ` has convex real epigraph (`(H3)`). -/
theorem convex_epigraph_quadPenalty {σ : ℝ} (hσ : 0 ≤ σ) :
    Convex ℝ {p : ℝ × ℝ | quadPenalty σ p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change quadPenalty σ p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change quadPenalty σ p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change quadPenalty σ (a * p₁.1 + b * p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [quadPenalty_apply, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hsq : (a * p₁.1 + b * p₂.1) ^ 2 ≤ a * p₁.1 ^ 2 + b * p₂.1 ^ 2 := by
    have hdiff :
        (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - (a * p₁.1 + b * p₂.1) ^ 2 =
          a * b * (p₁.1 - p₂.1) ^ 2 := by ring
    rw [hab, one_mul] at hdiff
    nlinarith [sq_nonneg (p₁.1 - p₂.1), mul_nonneg ha hb]
  have hmul :
      (σ / 2) * (a * p₁.1 + b * p₂.1) ^ 2 ≤
        a * ((σ / 2) * p₁.1 ^ 2) + b * ((σ / 2) * p₂.1 ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (le_of_eq ?_)
    ring
  nlinarith

/-- For $\sigma > 0$, `quadPenalty σ` is coercive (`(H4)`). -/
theorem isCoercive_quadPenalty {σ : ℝ} (hσ : 0 < σ) :
    VariationalAnalysis.IsCoercive (quadPenalty σ) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  refine fun C ↦ ⟨max 1 (2 * max C 0 / σ), fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx
  rw [quadPenalty_apply, EReal.coe_le_coe_iff]
  have hx1 : 1 ≤ |x| := (le_max_left _ _).trans hx
  have hx2 : 2 * max C 0 ≤ σ * |x| := (div_le_iff₀' hσ).1 ((le_max_right _ _).trans hx)
  have hsq : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
  nlinarith [le_max_left C 0]

/-- For every $\sigma \in \mathbb{R}$, `quadPenalty σ` is an even function (`(H5)`). -/
theorem even_quadPenalty (σ : ℝ) :
    Function.Even (quadPenalty σ) := fun x ↦ by simp

/-- Fenchel conjugate of `quadPenalty σ` for $\sigma > 0$:
$\bigl(\frac{\sigma}{2} (\cdot)^2\bigr)^\star(v) = \frac{v^2}{2 \sigma}$. -/
theorem fenchelConjugate_quadPenalty {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (quadPenalty σ) v =
      ((v ^ 2 / (2 * σ) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, quadPenalty_apply,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hdiff : v ^ 2 / (2 * σ) - (v * x - σ / 2 * x ^ 2) =
        (σ * x - v) ^ 2 / (2 * σ) := by field_simp [hσ.ne']; ring
    have hnonneg : 0 ≤ (σ * x - v) ^ 2 / (2 * σ) := by positivity
    linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (quadPenalty σ) (v / σ) v
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, quadPenalty_apply,
      ← EReal.coe_sub] at hsub
    refine le_trans (le_of_eq ?_) hsub
    congr 1; field_simp [hσ.ne']; ring

/-- Closed-form slope parameter $\tau = \sqrt{2 \lambda \sigma}$ for `quadPenalty σ`
($\sigma > 0$, $\lambda > 0$). -/
theorem pertSlope_quadPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    pertSlope (quadPenalty σ) lam = Real.sqrt (2 * lam * σ) := by
  rw [pertSlope_def, pertSlopeEReal_def]
  have hprod : 0 ≤ 2 * lam * σ := by positivity
  have heq :
      (⨆ (v : ℝ)
        (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (quadPenalty σ) v ≤ (lam : EReal)),
        (v : EReal)) = ((Real.sqrt (2 * lam * σ) : ℝ) : EReal) := by
    refine iSup_eq_coe_of_iff_le (Real.sqrt_nonneg _) fun v hv ↦ ?_
    rw [fenchelConjugate_quadPenalty hσ, EReal.coe_le_coe_iff,
      div_le_iff₀ (by positivity : 0 < 2 * σ)]
    refine ⟨fun hv2 ↦ ?_, fun hv_sqrt ↦ ?_⟩
    · rw [← Real.sqrt_sq hv]; exact Real.sqrt_le_sqrt (by linarith)
    · have hsq : v ^ 2 ≤ (Real.sqrt (2 * lam * σ)) ^ 2 := pow_le_pow_left₀ hv hv_sqrt 2
      rw [Real.sq_sqrt hprod] at hsq; linarith
  rw [heq, EReal.toReal_coe]

/-- Closed-form breakpoint parameter $\mu = \sqrt{2 \lambda / \sigma}$ for `quadPenalty σ`
($\sigma > 0$, $\lambda > 0$). -/
theorem pertLimit_quadPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    pertLimit (quadPenalty σ) lam = ((Real.sqrt (2 * lam / σ) : ℝ) : EReal) := by
  have hconj :
      TauCeti.fenchelConjugate (innerₗ ℝ) (quadPenalty σ) =
        fun v : ℝ ↦ ((((1 / σ) / 2) * v ^ 2 : ℝ) : EReal) := by
    ext v; rw [fenchelConjugate_quadPenalty hσ]; congr 1; ring
  have hsqrt_id : (1 / σ) * Real.sqrt (2 * lam * σ) = Real.sqrt (2 * lam / σ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / σ) * Real.sqrt (2 * lam * σ))]
    congr 1; rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * σ)]; field_simp [hσ.ne']
  have hsub :
      TauCeti.subdifferential (innerₗ ℝ)
          (TauCeti.fenchelConjugate (innerₗ ℝ) (quadPenalty σ))
          (pertSlope (quadPenalty σ) lam) = {Real.sqrt (2 * lam / σ)} := by
    rw [hconj, pertSlope_quadPenalty hσ hlam, subdifferential_half_mul_sq (by positivity), hsqrt_id]
  have hne :
      (TauCeti.subdifferential (innerₗ ℝ)
          (TauCeti.fenchelConjugate (innerₗ ℝ) (quadPenalty σ))
          (pertSlope (quadPenalty σ) lam)).Nonempty := by
    rw [hsub]; exact Set.singleton_nonempty _
  rw [pertLimit_eq_iSup hne]
  exact iSup_eq_coe_of_singleton (Real.sqrt_nonneg _) hsub

/-- Closed-form right-slope parameter $\kappa = \sqrt{2 \lambda \sigma}$ for `quadPenalty σ`
($\sigma > 0$, $\lambda > 0$). -/
theorem pertRightSlope_quadPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    pertRightSlope (quadPenalty σ) lam = ((Real.sqrt (2 * lam * σ) : ℝ) : EReal) := by
  have hlim := pertLimit_quadPenalty hσ hlam
  have hlt : pertLimit (quadPenalty σ) lam < ⊤ := by rw [hlim]; exact EReal.coe_lt_top _
  have hsqrt_id : σ * Real.sqrt (2 * lam / σ) = Real.sqrt (2 * lam * σ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ σ * Real.sqrt (2 * lam / σ))]
    congr 1; rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam / σ)]; field_simp [hσ.ne']
  have hsub :
      TauCeti.subdifferential (innerₗ ℝ) (quadPenalty σ) (Real.sqrt (2 * lam / σ)) =
        {Real.sqrt (2 * lam * σ)} := by
    rw [quadPenalty_def, subdifferential_half_mul_sq hσ.le, hsqrt_id]
  rw [pertRightSlope_eq_iSup hlt, hlim, EReal.toReal_coe]
  exact iSup_eq_coe_of_singleton (Real.sqrt_nonneg _) hsub

/-- Closed-form reverse-Huber biconjugate relaxation $g^{\star\star}(x)$ for the quadratic
$\ell_0$-regularizer $g(x) = \lambda \|x\|_0 + \frac{\sigma}{2} x^2$: equal to
$\sqrt{2 \lambda \sigma} |x|$ when $x^2 \le 2 \lambda / \sigma$, and
$\frac{\sigma}{2} x^2 + \lambda$ otherwise. -/
theorem biconjugate_regFun_quadPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (x : ℝ) :
    biconjugate (regFun (quadPenalty σ) lam) x =
      if x ^ 2 ≤ 2 * lam / σ then
        ((Real.sqrt (2 * lam * σ) * |x| : ℝ) : EReal)
      else
        ((((σ / 2) * x ^ 2 + lam) : ℝ) : EReal) := by
  rw [biconjugate_regFun_eq (isZeroMinimized_quadPenalty hσ.le)
    (lowerSemicontinuous_quadPenalty σ) (convex_epigraph_quadPenalty hσ.le)
    (even_quadPenalty σ) hlam x,
    pertLimit_quadPenalty hσ hlam, pertSlope_quadPenalty hσ hlam]
  have hcond : ((|x| : ℝ) : EReal) ≤ ((Real.sqrt (2 * lam / σ) : ℝ) : EReal) ↔
      x ^ 2 ≤ 2 * lam / σ := by
    rw [EReal.coe_le_coe_iff]
    refine ⟨fun hx ↦ ?_, fun hx2 ↦ ?_⟩
    · have hsq : |x| ^ 2 ≤ (Real.sqrt (2 * lam / σ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg x) hx 2
      rwa [sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam / σ)] at hsq
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx2
  by_cases hx : x ^ 2 ≤ 2 * lam / σ
  · simp [hcond.2 hx, hx]
  · have hnot : ¬ (((|x| : ℝ) : EReal) ≤ ((Real.sqrt (2 * lam / σ) : ℝ) : EReal)) :=
      fun h ↦ hx (hcond.1 h)
    rw [quadPenalty_apply, ← EReal.coe_add]
    simp [hnot, hx]

end QuadPenalty

/-! ### Absolute-value $\ell_1$ penalty -/

section AbsPenalty

/-- Absolute-value $\ell_1$ scalar penalty $h(x) = \sigma |x|$. -/
noncomputable def absPenalty (σ x : ℝ) : EReal :=
  ((σ * |x| : ℝ) : EReal)

/-- Unapplied function unfolding of `absPenalty`. -/
theorem absPenalty_def (σ : ℝ) :
    absPenalty σ = fun x ↦ ((σ * |x| : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `absPenalty`. -/
@[simp, grind =] theorem absPenalty_apply (σ x : ℝ) :
    absPenalty σ x = ((σ * |x| : ℝ) : EReal) := by rfl

/-- For $\sigma \ge 0$, `absPenalty σ` satisfies the origin-minimization hypothesis `(H1)`. -/
theorem isZeroMinimized_absPenalty {σ : ℝ} (hσ : 0 ≤ σ) :
    IsZeroMinimized (absPenalty σ) := by
  rw [isZeroMinimized_iff]
  refine ⟨by simp, fun x ↦ ?_, ⟨1, zero_lt_one, ?_⟩⟩
  · rw [absPenalty_apply, EReal.coe_nonneg]; positivity
  · rw [absPenalty_apply]; exact EReal.coe_ne_top _

/-- For every $\sigma \in \mathbb{R}$, `absPenalty σ` is lower semicontinuous (`(H2)`). -/
theorem lowerSemicontinuous_absPenalty (σ : ℝ) :
    LowerSemicontinuous (absPenalty σ) := by
  rw [absPenalty_def]
  exact (EReal.continuous_coe_iff.2 (continuous_abs.const_mul σ)).lowerSemicontinuous

/-- For $\sigma \ge 0$, `absPenalty σ` has convex real epigraph (`(H3)`). -/
theorem convex_epigraph_absPenalty {σ : ℝ} (hσ : 0 ≤ σ) :
    Convex ℝ {p : ℝ × ℝ | absPenalty σ p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change absPenalty σ p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change absPenalty σ p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change absPenalty σ (a * p₁.1 + b * p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [absPenalty_apply, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have habs : |a * p₁.1 + b * p₂.1| ≤ a * |p₁.1| + b * |p₂.1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hmul : σ * |a * p₁.1 + b * p₂.1| ≤ a * (σ * |p₁.1|) + b * (σ * |p₂.1|) :=
    (mul_le_mul_of_nonneg_left habs hσ).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- For $\sigma > 0$, `absPenalty σ` is coercive (`(H4)`). -/
theorem isCoercive_absPenalty {σ : ℝ} (hσ : 0 < σ) :
    VariationalAnalysis.IsCoercive (absPenalty σ) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  refine fun C ↦ ⟨C / σ, fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx; rw [absPenalty_apply, EReal.coe_le_coe_iff]
  exact (div_le_iff₀' hσ).1 hx

/-- For every $\sigma \in \mathbb{R}$, `absPenalty σ` is an even function (`(H5)`). -/
theorem even_absPenalty (σ : ℝ) :
    Function.Even (absPenalty σ) := fun x ↦ by simp [abs_neg]

/-- Fenchel conjugate of `absPenalty σ`:
$(\sigma |\cdot|)^\star(v) = \iota_{[-\sigma, \sigma]}(v)$. -/
theorem fenchelConjugate_absPenalty (σ v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (absPenalty σ) v =
      if |v| ≤ σ then 0 else ⊤ := by
  split_ifs with hv
  · refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_)
      (by simpa using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (absPenalty σ) 0 v)
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, absPenalty_apply,
      ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hprod : v * x ≤ σ * |x| := (le_abs_self _).trans
      ((abs_mul v x).le.trans (mul_le_mul_of_nonneg_right hv (abs_nonneg x)))
    linarith
  · have hgt : σ < |v| := lt_of_not_ge hv
    refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
    set t : ℝ := max 0 ((r + 1) / (|v| - σ))
    have ht0 : 0 ≤ t := le_max_left _ _
    set x : ℝ := if 0 ≤ v then t else -t
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (absPenalty σ) x v
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, absPenalty_apply,
      ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    have hvx : v * x - σ * |x| = t * (|v| - σ) := by
      rcases le_or_gt 0 v with hv0 | hv0
      · simp only [x, hv0, ↓reduceIte, abs_of_nonneg ht0, abs_of_nonneg hv0]; ring
      · simp only [x, hv0.not_ge, ↓reduceIte, abs_neg, abs_of_nonneg ht0, abs_of_neg hv0]; ring
    rw [hvx]
    have hmul : r + 1 ≤ t * (|v| - σ) :=
      (div_le_iff₀ (sub_pos.2 hgt)).1 (le_max_right 0 ((r + 1) / (|v| - σ)))
    linarith

/-- Closed-form slope parameter $\tau = \sigma$ for `absPenalty σ` ($\sigma > 0$,
$\lambda > 0$). -/
theorem pertSlope_absPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    pertSlope (absPenalty σ) lam = σ := by
  rw [pertSlope_def, pertSlopeEReal_def]
  have heq : (⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (absPenalty σ) v ≤ (lam : EReal)),
      (v : EReal)) = (σ : EReal) := by
    refine iSup_eq_coe_of_iff_le hσ.le fun v hv ↦ ?_
    rw [fenchelConjugate_absPenalty σ v, abs_of_nonneg hv]
    split_ifs with hvσ <;> simp [hvσ, hlam.le]
  rw [heq, EReal.toReal_coe]

/-- Closed-form breakpoint parameter $\mu = +\infty$ for `absPenalty σ` ($\sigma > 0$,
$\lambda > 0$). -/
theorem pertLimit_absPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    pertLimit (absPenalty σ) lam = ⊤ := by
  have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) (absPenalty σ) =
      fun v : ℝ ↦ if v ∈ {x' : ℝ | |x'| ≤ σ} then ((0 : ℝ) : EReal) else ⊤ := by
    ext v; rw [fenchelConjugate_absPenalty σ v]; simp
  have hsub := Ici_zero_subset_subdifferential_box hσ.le
  have hne : (TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (absPenalty σ))
      (pertSlope (absPenalty σ) lam)).Nonempty := by
    rw [hconj, pertSlope_absPenalty hσ hlam]; exact ⟨0, hsub (le_rfl : (0 : ℝ) ≤ 0)⟩
  rw [pertLimit_eq_iSup hne, hconj, pertSlope_absPenalty hσ hlam]
  exact iSup_eq_top_of_Ici_subset hsub

/-- Closed-form right-slope parameter $\kappa = +\infty$ for `absPenalty σ` ($\sigma > 0$,
$\lambda > 0$). -/
theorem pertRightSlope_absPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    pertRightSlope (absPenalty σ) lam = ⊤ :=
  pertRightSlope_eq_top (pertLimit_absPenalty hσ hlam)

/-- Closed-form biconjugate relaxation $g^{\star\star}(x) = \sigma |x|$ for the $\ell_1$
$\ell_0$-regularizer $g(x) = \lambda \|x\|_0 + \sigma |x|$ ($\sigma > 0$, $\lambda > 0$). -/
theorem biconjugate_regFun_absPenalty {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (x : ℝ) :
    biconjugate (regFun (absPenalty σ) lam) x = ((σ * |x| : ℝ) : EReal) := by
  rw [biconjugate_regFun_eq (isZeroMinimized_absPenalty hσ.le)
    (lowerSemicontinuous_absPenalty σ) (convex_epigraph_absPenalty hσ.le)
    (even_absPenalty σ) hlam x, pertLimit_absPenalty hσ hlam, pertSlope_absPenalty hσ hlam]
  simp

end AbsPenalty

/-! ### Root-node least-squares convex relaxations -/

section RootNodeInstantiations

/-- Explicit closed-form evaluation of the root-node convex relaxation $\tilde{F}^{(\emptyset,
\emptyset)}(x)$ for least-squares data fit and Big-M box indicator penalty. -/
theorem nodeRelaxObjFun_leastSquaresLoss_bigMPenalty_empty_empty {m n : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObjFun (leastSquaresLoss y) A (bigMPenalty M) lam ∅ ∅ x =
      (((1 / 2 : ℝ) * ‖y - A x‖ ^ 2 : ℝ) : EReal) +
        ∑ i : Fin n, if |x i| ≤ M then (((lam / M) * |x i| : ℝ) : EReal) else ⊤ := by
  rw [nodeRelaxObjFun_apply, leastSquaresLoss_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodeRelaxRegFun_of_notMem _ _ (Finset.notMem_empty i) (Finset.notMem_empty i),
    biconjugate_regFun_bigMPenalty hM hlam]

/-- Explicit closed-form evaluation of the root-node convex relaxation $\tilde{F}^{(\emptyset,
\emptyset)}(x)$ for least-squares data fit and quadratic penalty. -/
theorem nodeRelaxObjFun_leastSquaresLoss_quadPenalty_empty_empty {m n : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObjFun (leastSquaresLoss y) A (quadPenalty σ) lam ∅ ∅ x =
      (((1 / 2 : ℝ) * ‖y - A x‖ ^ 2 : ℝ) : EReal) +
        ∑ i : Fin n, if (x i) ^ 2 ≤ 2 * lam / σ then
          ((Real.sqrt (2 * lam * σ) * |x i| : ℝ) : EReal)
        else ((((σ / 2) * (x i) ^ 2 + lam) : ℝ) : EReal) := by
  rw [nodeRelaxObjFun_apply, leastSquaresLoss_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodeRelaxRegFun_of_notMem _ _ (Finset.notMem_empty i) (Finset.notMem_empty i),
    biconjugate_regFun_quadPenalty hσ hlam]

/-- Explicit closed-form evaluation of the root-node convex relaxation $\tilde{F}^{(\emptyset,
\emptyset)}(x)$ for least-squares data fit and $\ell_1$ penalty. -/
theorem nodeRelaxObjFun_leastSquaresLoss_absPenalty_empty_empty {m n : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxObjFun (leastSquaresLoss y) A (absPenalty σ) lam ∅ ∅ x =
      (((1 / 2 : ℝ) * ‖y - A x‖ ^ 2 : ℝ) : EReal) +
        ∑ i : Fin n, ((σ * |x i| : ℝ) : EReal) := by
  rw [nodeRelaxObjFun_apply, leastSquaresLoss_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodeRelaxRegFun_of_notMem _ _ (Finset.notMem_empty i) (Finset.notMem_empty i),
    biconjugate_regFun_absPenalty hσ hlam]

/-- At any branch-and-bound node $(\mathcal{S}_0, \mathcal{S}_1)$, the convex relaxation infimum
`nodeRelaxInf` for least-squares loss lower-bounds `nodeObjFun` everywhere on $\mathbb{R}^n$. -/
theorem nodeRelaxInf_leastSquaresLoss_le_nodeObjFun {m n : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EReal) (lam : ℝ) (S₀ S₁ : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxInf (leastSquaresLoss y) A h lam S₀ S₁ ≤
      nodeObjFun (leastSquaresLoss y) A h lam S₀ S₁ x :=
  (nodeRelaxInf_le (leastSquaresLoss y) A h lam S₀ S₁ x).trans
    (nodeRelaxObjFun_le_nodeObjFun (leastSquaresLoss y) A h lam S₀ S₁ x)

end RootNodeInstantiations

end Papers.arxiv_2506_03974
