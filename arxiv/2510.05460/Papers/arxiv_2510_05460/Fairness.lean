module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05460.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.Majorization

/-!
# Fairness Ratio and Monotone Symmetric Norms

Formalization of the preliminary proposition (`main.tex:184-186`, citing Goel–Hulett–Krishnaswamy,
Theorem 2.3) in *Fair metric distortion for matching with preferences* (`arXiv:2510.05460`):
any upper bound on the fairness ratio of a matching automatically bounds its `f`-distortion for
every monotone symmetric norm `f`.

The proof reduces monotonicity of a monotone symmetric seminorm `f` on `ℝ≥0^n` under weak
majorization to `TauCeti.IsWeaklyMajorizedBy.apply_le` via the auxiliary symmetric gauge
`x ↦ f |x|`.

## Main results

* `Papers.arxiv_2510_05460.normDistortion_le_of_fairnessRatio_le`: metric-level bound
  `fairnessRatio M d ≤ α → normDistortion f M d ≤ α` for every monotone symmetric seminorm `f`.
* `Papers.arxiv_2510_05460.worstCaseNormDistortion_le_of_fairnessRatio_le`: instance-level
  bound (`main.tex:184-186`): `fairnessRatio(M, σ) ≤ α → distortion_f(M, σ) ≤ α`.
* `Papers.arxiv_2510_05460.isMonotoneSymmetric_piLp`: every `ℓ^p` norm (`1 ≤ p ≤ ∞`) is
  monotone symmetric.
-/

public section

namespace Papers.arxiv_2510_05460

open scoped ENNReal

/-- Auxiliary symmetric gauge `x ↦ f |x|` associated with a monotone symmetric seminorm `f`. -/
private def symGaugeOfMonotoneSymmetric {n : ℕ} (f : Seminorm ℝ (Fin n → ℝ))
    (hf : IsMonotoneSymmetric f) : Seminorm ℝ (Fin n → ℝ) where
  toFun x := f |x|
  map_zero' := by
    have h0 : |(0 : Fin n → ℝ)| = 0 := by ext i; simp
    rw [h0, map_zero]
  add_le' x y := by
    calc
      f |x + y| ≤ f (|x| + |y|) :=
        hf.monotone_nonneg (fun i ↦ abs_nonneg _) (fun i ↦ abs_add_le (x i) (y i))
      _ ≤ f |x| + f |y| := map_add_le_add f |x| |y|
  neg' x := by
    have hneg : |-x| = |x| := by ext i; simp
    rw [hneg]
  smul' c x := by
    have hsmul : |c • x| = |c| • |x| := by
      ext i
      simp [abs_mul]
    rw [hsmul, map_smul_eq_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]

private theorem isSymmetricGauge_symGaugeOfMonotoneSymmetric {n : ℕ}
    (f : Seminorm ℝ (Fin n → ℝ)) (hf : IsMonotoneSymmetric f) :
    (symGaugeOfMonotoneSymmetric f hf).IsSymmetricGauge where
  map_comp_perm π x := by
    change f |x ∘ π| = f |x|
    have h : |x ∘ π| = |x| ∘ π := by ext i; rfl
    rw [h, hf.map_comp_perm]
  map_update_neg x i := by
    change f |Function.update x i (-x i)| = f |x|
    have h : |Function.update x i (-x i)| = |x| := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [h]

private theorem symGaugeOfMonotoneSymmetric_eq_of_nonneg {n : ℕ}
    (f : Seminorm ℝ (Fin n → ℝ)) (hf : IsMonotoneSymmetric f)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    symGaugeOfMonotoneSymmetric f hf x = f x := by
  change f |x| = f x
  have habs : |x| = x := by
    ext i
    exact abs_of_nonneg (hx i)
  rw [habs]

/-- Weak majorization monotonicity for monotone symmetric seminorms on nonnegative vectors:
if `0 ≤ x`, `0 ≤ y`, and `topKCostOfVec k x ≤ topKCostOfVec k y` for all `1 ≤ k ≤ n`,
then `f x ≤ f y`. -/
theorem IsMonotoneSymmetric.apply_le_of_topKCostOfVec_le {n : ℕ}
    {f : Seminorm ℝ (Fin n → ℝ)} (hf : IsMonotoneSymmetric f)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (htop : ∀ k, 1 ≤ k → k ≤ n → topKCostOfVec k x ≤ topKCostOfVec k y) :
    f x ≤ f y := by
  let g := symGaugeOfMonotoneSymmetric f hf
  have hg : g.IsSymmetricGauge := isSymmetricGauge_symGaugeOfMonotoneSymmetric f hf
  let xs : Fin n → ℝ := x ∘ Tuple.sortDesc x
  let ys : Fin n → ℝ := y ∘ Tuple.sortDesc y
  have hwm : TauCeti.IsWeaklyMajorizedBy xs ys := {
    antitone_left := Tuple.antitone_sortDesc x
    antitone_right := Tuple.antitone_sortDesc y
    nonneg_left := fun i ↦ hx (Tuple.sortDesc x i)
    nonneg_right := fun i ↦ hy (Tuple.sortDesc y i)
    prefixSum_le := fun k ↦ by
      rw [← topKCostOfVec_eq_prefixSum_sortDesc, ← topKCostOfVec_eq_prefixSum_sortDesc]
      by_cases hk0 : k = 0
      · subst hk0
        rw [topKCostOfVec_eq_prefixSum_sortDesc, topKCostOfVec_eq_prefixSum_sortDesc,
          TauCeti.prefixSum_zero, TauCeti.prefixSum_zero]
      · by_cases hkn : k ≤ n
        · exact htop k (Nat.pos_of_ne_zero hk0) hkn
        · push Not at hkn
          have hxn : topKCostOfVec k x = topKCostOfVec n x := by
            rw [topKCostOfVec_eq_prefixSum_sortDesc, topKCostOfVec_eq_prefixSum_sortDesc,
              TauCeti.prefixSum_of_le hkn.le, TauCeti.prefixSum_of_le le_rfl]
          have hyn : topKCostOfVec k y = topKCostOfVec n y := by
            rw [topKCostOfVec_eq_prefixSum_sortDesc, topKCostOfVec_eq_prefixSum_sortDesc,
              TauCeti.prefixSum_of_le hkn.le, TauCeti.prefixSum_of_le le_rfl]
          rw [hxn, hyn]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [topKCostOfVec_self_eq_sum]
          · exact htop n hn le_rfl
  }
  have hle : g xs ≤ g ys := hwm.apply_le hg
  rw [← symGaugeOfMonotoneSymmetric_eq_of_nonneg f hf hx,
    ← symGaugeOfMonotoneSymmetric_eq_of_nonneg f hf hy]
  calc
    g x = g xs := (hg.map_comp_perm (Tuple.sortDesc x) x).symm
    _ ≤ g ys := hle
    _ = g y := hg.map_comp_perm (Tuple.sortDesc y) y

/-- Metric-level form of the Goel–Hulett–Krishnaswamy proposition (`main.tex:184-186`):
if `fairnessRatio M d ≤ α`, then `normDistortion f M d ≤ α` for every monotone symmetric
seminorm `f`. -/
theorem normDistortion_le_of_fairnessRatio_le {n : ℕ}
    {f : Seminorm ℝ (Fin n → ℝ)} (hf : IsMonotoneSymmetric f)
    {M : Equiv.Perm (Fin n)} {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {α : ℝ≥0∞}
    (hfair : fairnessRatio M d ≤ α) :
    normDistortion f M d ≤ α := by
  by_cases htop : α = ⊤
  · rw [htop]; exact le_top
  · set a : ℝ := α.toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hα_eq : ENNReal.ofReal a = α := ENNReal.ofReal_toReal htop
    rw [← hα_eq, normDistortion_le_ofReal_iff ha]
    obtain ⟨Mopt, hMopt⟩ := exists_optNormCost f d
    rw [← hMopt, normCost_eq, normCost_eq]
    have hsmul : a * f (costVec d Mopt) = f (a • costVec d Mopt) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ha]
    rw [hsmul]
    refine hf.apply_le_of_topKCostOfVec_le (costVec_nonneg d M)
      (fun i ↦ mul_nonneg ha (costVec_nonneg d Mopt i)) (fun k hk1 hkn ↦ ?_)
    have hkfair : topKDistortion k M d ≤ ENNReal.ofReal a := by
      rw [hα_eq]
      exact (topKDistortion_le_fairnessRatio hk1 hkn M d).trans hfair
    rw [topKDistortion_le_ofReal_iff ha] at hkfair
    rw [topKCostOfVec_smul k ha (costVec d Mopt)]
    exact (topKCost_eq k d M ▸ hkfair).trans
      (mul_le_mul_of_nonneg_left
        ((optTopKCost_le k d Mopt).trans (le_of_eq (topKCost_eq k d Mopt))) ha)

/-- **Proposition (Goel–Hulett–Krishnaswamy, Theorem 2.3; `main.tex:184-186`)**:
if a matching `M` has worst-case fairness ratio at most `α` on an ordinal instance `σ`, then
for every monotone symmetric norm (or seminorm) `f`, its worst-case `f`-distortion on `σ` is
at most `α`. -/
theorem worstCaseNormDistortion_le_of_fairnessRatio_le {n : ℕ}
    {f : Seminorm ℝ (Fin n → ℝ)} (hf : IsMonotoneSymmetric f)
    {M : Equiv.Perm (Fin n)} {σ : Profile n} {α : ℝ≥0∞}
    (hfair : worstCaseFairnessRatio M σ ≤ α) :
    worstCaseNormDistortion f M σ ≤ α := by
  rw [worstCaseNormDistortion_le_iff]
  intro d hd
  exact normDistortion_le_of_fairnessRatio_le hf
    ((fairnessRatio_le_worstCaseFairnessRatio hd).trans hfair)

/-- Real-parameter specialization of the Goel–Hulett–Krishnaswamy proposition
(`main.tex:184-186`). -/
theorem worstCaseNormDistortion_le_ofReal_of_fairnessRatio_le {n : ℕ}
    {f : Seminorm ℝ (Fin n → ℝ)} (hf : IsMonotoneSymmetric f)
    {M : Equiv.Perm (Fin n)} {σ : Profile n} {α : ℝ}
    (hfair : worstCaseFairnessRatio M σ ≤ ENNReal.ofReal α) :
    worstCaseNormDistortion f M σ ≤ ENNReal.ofReal α :=
  worstCaseNormDistortion_le_of_fairnessRatio_le hf hfair

/-- Every `ℓ^p` norm on `Fin n → ℝ` (`1 ≤ p ≤ ∞`) is monotone symmetric (non-vacuity witness
for `IsMonotoneSymmetric`). -/
theorem isMonotoneSymmetric_piLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsMonotoneSymmetric
      ((normSeminorm ℝ (PiLp p fun _ : Fin n ↦ ℝ)).comp
        (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.toLinearMap) where
  monotone_nonneg x y hx hxy := by
    have hg := Seminorm.isSymmetricGauge_piLp (ι := Fin n) p
    refine hg.apply_le_of_abs_le (fun i ↦ ?_)
    have hyi : 0 ≤ y i := (hx i).trans (hxy i)
    simp [abs_of_nonneg (hx i), abs_of_nonneg hyi, hxy i]
  map_comp_perm π x :=
    (Seminorm.isSymmetricGauge_piLp (ι := Fin n) p).map_comp_perm π x

end Papers.arxiv_2510_05460
