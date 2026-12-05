module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16268.InvariantApproximation

/-!
# Non-Degenerate Invariant Approximation Witnesses

Explicit non-degenerate joint-hypothesis witnesses on $\mathbb{R}$ and
$\ell^\infty_2(\mathbb{R})$ (`Fin 2 → ℝ`) establishing non-vacuity and sharpness for the
invariant approximation theorems in `Papers.arxiv_2510_16268.InvariantApproximation`.

## Main declarations

- **Best-approximation box in $\ell^\infty_2(\mathbb{R})$**:
  `invApproxBox`, `invApproxBox_def`, `mem_invApproxBox_iff`, `isCompact_invApproxBox`,
  `nonempty_invApproxBox`, `zero_notMem_invApproxBox`, `metricProjSet_invApproxBox_zero`.
- **Two-dimensional witnesses**:
  `invApprox35T`, `invApprox35f`, `invApprox35g`,
  `exists_nontrivial_invariant_approx_bestApprox`,
  `invApprox34T`, `invApprox34f`, `invApprox34g`,
  `exists_nontrivial_invariant_approx_local`,
  `exists_nontrivial_invariant_approx_bestApprox_of_surjOn`.
- **One-dimensional common fixed-point anchor witness**:
  `exists_nontrivial_invariant_approx_at_commonFixedPt`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Metric Set
open scoped Topology

section NontrivialWitnesses

/-- The compact rectangular box $[-1, 1] \times [1, 2]$ in $\ell^\infty_2(\mathbb{R})$
(`Fin 2 → ℝ`). -/
def invApproxBox : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (1 : ℝ) 2}

/-- Unfolding identity for `invApproxBox`. -/
lemma invApproxBox_def :
    invApproxBox = {p : Fin 2 → ℝ | p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (1 : ℝ) 2} := by
  rfl

/-- Membership characterization for `invApproxBox`. -/
@[simp, grind =]
lemma mem_invApproxBox_iff {p : Fin 2 → ℝ} :
    p ∈ invApproxBox ↔ p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (1 : ℝ) 2 := by
  exact Iff.rfl

/-- `invApproxBox` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_invApproxBox : IsCompact invApproxBox := by
  let emb : ℝ × ℝ → (Fin 2 → ℝ) := fun q ↦ ![q.1, q.2]
  have hemb : Continuous emb := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have himg : invApproxBox = emb '' (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) := by
    ext p
    simp only [mem_invApproxBox_iff, mem_image, mem_prod]
    refine ⟨fun hp ↦ ⟨(p 0, p 1), hp, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> rfl
    · rintro ⟨q, hq, rfl⟩
      exact hq
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image hemb

/-- `invApproxBox` is nonempty, witnessed by `![0, 1]`. -/
theorem nonempty_invApproxBox : invApproxBox.Nonempty :=
  ⟨![0, 1], by simp⟩

/-- The origin `0` does not belong to `invApproxBox`. -/
theorem zero_notMem_invApproxBox : (0 : Fin 2 → ℝ) ∉ invApproxBox := by
  simp

private lemma dist_pi_fin_two (p q : Fin 2 → ℝ) :
    dist p q = max (dist (p 0) (q 0)) (dist (p 1) (q 1)) := by
  rw [dist_pi_def, Fin.univ_succ]
  simp [Finset.univ_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, NNReal.coe_max, coe_nndist]

/-- The best-approximation set of `0` out of `invApproxBox` in `Fin 2 → ℝ` is the entire
horizontal segment $[-1, 1] \times \{1\}$. -/
theorem metricProjSet_invApproxBox_zero :
    NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) =
      {p : Fin 2 → ℝ | p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 = 1} := by
  have hinf : infDist (0 : Fin 2 → ℝ) invApproxBox = 1 := by
    refine le_antisymm ?_ ((le_infDist nonempty_invApproxBox).mpr fun z hz ↦ ?_)
    · calc infDist (0 : Fin 2 → ℝ) invApproxBox
          ≤ dist (0 : Fin 2 → ℝ) ![0, 1] := infDist_le_dist_of_mem (by simp)
        _ = 1 := by rw [dist_pi_fin_two]; norm_num
    · have hz1 : 1 ≤ z 1 := hz.2.1
      calc (1 : ℝ) ≤ z 1 := hz1
        _ = dist (0 : ℝ) (z 1) := by
            rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
        _ ≤ dist (0 : Fin 2 → ℝ) z := dist_le_pi_dist 0 z 1
  ext p
  rw [NormedSpace.mem_metricProjSet_iff, mem_invApproxBox_iff, hinf, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hpB, hpd⟩ ↦ ⟨hpB.1, ?_⟩, fun ⟨hp0, hp1⟩ ↦ ⟨⟨hp0, by simp [hp1]⟩, ?_⟩⟩
  · have hle : dist (0 : ℝ) (p 1) ≤ 1 := hpd ▸ dist_le_pi_dist (0 : Fin 2 → ℝ) p 1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith [hpB.2.1])] at hle
    exact le_antisymm hle hpB.2.1
  · rw [dist_pi_fin_two, Pi.zero_apply, Pi.zero_apply, hp1, Real.dist_eq, Real.dist_eq,
      zero_sub, abs_neg, zero_sub, abs_neg, abs_one]
    exact max_eq_right (abs_le.mpr ⟨hp0.1, hp0.2⟩)

/-- Contractive self-map $T(x, y) = (x / 4, 1)$ on `Fin 2 → ℝ`. -/
noncomputable def invApprox35T (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 0 / 4, 1]

/-- Unfolding identity for `invApprox35T`. -/
lemma invApprox35T_def : invApprox35T = fun p : Fin 2 → ℝ ↦ ![p 0 / 4, 1] := by
  rfl

/-- Evaluation formula for `invApprox35T p`. -/
@[simp, grind =]
lemma invApprox35T_apply (p : Fin 2 → ℝ) : invApprox35T p = ![p 0 / 4, 1] := by
  rfl

/-- Companion self-map $f(x, y) = (x / 2, 1 + (y - 1) / 2)$ on `Fin 2 → ℝ`. -/
noncomputable def invApprox35f (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 0 / 2, 1 + (p 1 - 1) / 2]

/-- Unfolding identity for `invApprox35f`. -/
lemma invApprox35f_def :
    invApprox35f = fun p : Fin 2 → ℝ ↦ ![p 0 / 2, 1 + (p 1 - 1) / 2] := by
  rfl

/-- Evaluation formula for `invApprox35f p`. -/
@[simp, grind =]
lemma invApprox35f_apply (p : Fin 2 → ℝ) :
    invApprox35f p = ![p 0 / 2, 1 + (p 1 - 1) / 2] := by
  rfl

/-- Companion self-map $g(x, y) = (x / 2, 1 + (y - 1) / 3)$ on `Fin 2 → ℝ`. -/
noncomputable def invApprox35g (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 0 / 2, 1 + (p 1 - 1) / 3]

/-- Unfolding identity for `invApprox35g`. -/
lemma invApprox35g_def :
    invApprox35g = fun p : Fin 2 → ℝ ↦ ![p 0 / 2, 1 + (p 1 - 1) / 3] := by
  rfl

/-- Evaluation formula for `invApprox35g p`. -/
@[simp, grind =]
lemma invApprox35g_apply (p : Fin 2 → ℝ) :
    invApprox35g p = ![p 0 / 2, 1 + (p 1 - 1) / 3] := by
  rfl

/-- Joint non-degenerate witness on $\ell^\infty_2(\mathbb{R})$ (`Fin 2 → ℝ`) for
`invariant_approx_existsUnique_bestApprox`, with $u = (0, 0) \notin M$, infinite
$P_M(0) = [-1, 1] \times \{1\}$, non-constant $T$, $f \neq g$, non-surjective $f$ and $g$ on
$P_M(0)$, and unique common fixed point $(0, 1) \in P_M(0)$. -/
theorem exists_nontrivial_invariant_approx_bestApprox :
    (0 : Fin 2 → ℝ) ∉ invApproxBox ∧
    invApprox35f ≠ invApprox35g ∧
    invApprox35T ![0, 1] ≠ invApprox35T ![1, 1] ∧
    (![0, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 ∧
    (![1, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 ∧
    ¬ (NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
      invApprox35f '' NormedSpace.metricProjSet invApproxBox 0) ∧
    Continuous invApprox35T ∧
    IsFGWeaklyContractive invApprox35T invApprox35f invApprox35g ∧
    Function.WeaklyCompatible invApprox35T invApprox35f ∧
    Function.WeaklyCompatible invApprox35T invApprox35g ∧
    MapsTo invApprox35f (NormedSpace.metricProjSet invApproxBox 0)
      (NormedSpace.metricProjSet invApproxBox 0) ∧
    MapsTo invApprox35g (NormedSpace.metricProjSet invApproxBox 0)
      (NormedSpace.metricProjSet invApproxBox 0) ∧
    invApprox35T '' NormedSpace.metricProjSet invApproxBox 0 ⊆
      invApprox35f '' NormedSpace.metricProjSet invApproxBox 0 ∧
    invApprox35T '' NormedSpace.metricProjSet invApproxBox 0 ⊆
      invApprox35g '' NormedSpace.metricProjSet invApproxBox 0 ∧
    (∃! z : Fin 2 → ℝ, z ∈ NormedSpace.metricProjSet invApproxBox 0 ∧
      invApprox35T z = z ∧ invApprox35f z = z ∧ invApprox35g z = z) ∧
    (invApprox35T ![0, 1] = ![0, 1] ∧ invApprox35f ![0, 1] = ![0, 1] ∧
      invApprox35g ![0, 1] = ![0, 1]) := by
  have hne_fg : invApprox35f ≠ invApprox35g := fun h ↦ by
    have h1 := congr_fun (congr_fun h ![0, 2]) 1; norm_num [invApprox35f_apply,
      invApprox35g_apply] at h1
  have hne_T : invApprox35T ![0, 1] ≠ invApprox35T ![1, 1] := fun h ↦ by
    have h0 := congr_fun h 0; norm_num [invApprox35T_apply] at h0
  have hmem0 : (![0, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 := by
    rw [metricProjSet_invApproxBox_zero]; exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hmem1 : (![1, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 := by
    rw [metricProjSet_invApproxBox_zero]; exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hnot_surj : ¬ (NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
      invApprox35f '' NormedSpace.metricProjSet invApproxBox 0) := by
    intro hsub
    obtain ⟨p, hpP, hp1⟩ := hsub hmem1
    rw [metricProjSet_invApproxBox_zero] at hpP
    have h0 := congr_fun hp1 0
    simp only [invApprox35f_apply, Matrix.cons_val_zero] at h0
    linarith [hpP.1.2]
  have hcont : Continuous invApprox35T := by
    rw [invApprox35T_def]
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_apply 0).div_const 4
    · exact continuous_const
  have hfg : IsFGWeaklyContractive invApprox35T invApprox35f invApprox35g := by
    refine isFGWeaklyContractive_iff.mpr ⟨fun t ↦ t / 2,
      (isWeakContractionFun_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (fun _ _ ↦ by ring), fun p q ↦ ?_⟩
    have hTdist : dist (invApprox35T p) (invApprox35T q) = |p 0 - q 0| / 4 := by
      rw [dist_pi_fin_two]
      simp only [invApprox35T_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, dist_self]
      rw [max_eq_left dist_nonneg, Real.dist_eq,
        show p 0 / 4 - q 0 / 4 = (p 0 - q 0) / 4 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h0 : ∀ a b : Fin 2 → ℝ, |a 0 - b 0| / 2 ≤ dist (invApprox35f a) (invApprox35g b) := by
      intro a b
      calc |a 0 - b 0| / 2 = dist (invApprox35f a 0) (invApprox35g b 0) := by
            simp only [invApprox35f_apply, invApprox35g_apply, Matrix.cons_val_zero, Real.dist_eq]
            rw [show a 0 / 2 - b 0 / 2 = (a 0 - b 0) / 2 by ring, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ dist (invApprox35f a) (invApprox35g b) := dist_le_pi_dist _ _ 0
    have h01 := h0 p q
    have h02 : |p 0 - q 0| / 2 ≤ dist (invApprox35g p) (invApprox35f q) := by
      rw [dist_comm, abs_sub_comm]; exact h0 q p
    rw [hTdist, le_min_iff]; exact ⟨by linarith, by linarith⟩
  have hcompat : ∀ (H : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ p, H p 0 = p 0 / 2) → (∀ p, p 1 = 1 → H p 1 = 1) →
      (∀ p, p 0 / 4 = H p 0 → 1 = H p 1 → p = ![0, 1]) →
      Function.WeaklyCompatible invApprox35T H := by
    intro H hH0 hH1 hfix p hp
    have hp_eq : p = ![0, 1] := hfix p
      (by simpa [invApprox35T_apply] using congr_fun hp 0)
      (by simpa [invApprox35T_apply] using congr_fun hp 1)
    subst hp_eq
    ext i; fin_cases i <;> simp [invApprox35T_apply, hH0, hH1]
  have hTf : Function.WeaklyCompatible invApprox35T invApprox35f :=
    hcompat invApprox35f (fun _ ↦ rfl) (fun _ h1 ↦ by simp [invApprox35f_apply, h1])
      (fun p h0 h1 ↦ by
        simp only [invApprox35f_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h0 h1
        ext i; fin_cases i <;> simp <;> linarith)
  have hTg : Function.WeaklyCompatible invApprox35T invApprox35g :=
    hcompat invApprox35g (fun _ ↦ rfl) (fun _ h1 ↦ by simp [invApprox35g_apply, h1])
      (fun p h0 h1 ↦ by
        simp only [invApprox35g_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h0 h1
        ext i; fin_cases i <;> simp <;> linarith)
  have hmaps_img : ∀ (H : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (∀ p, H p 0 = p 0 / 2) → (∀ p, p 1 = 1 → H p 1 = 1) →
      MapsTo H (NormedSpace.metricProjSet invApproxBox 0)
        (NormedSpace.metricProjSet invApproxBox 0) ∧
      invApprox35T '' NormedSpace.metricProjSet invApproxBox 0 ⊆
        H '' NormedSpace.metricProjSet invApproxBox 0 := by
    intro H hH0 hH1
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at hp ⊢
      rw [hH0, hH1 p hp.2]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at hp
      refine ⟨![p 0 / 2, 1], ?_, ?_⟩
      · rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc]
        exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
      · ext i; fin_cases i <;> simp [hH0, hH1 ![p 0 / 2, 1] rfl, invApprox35T_apply]; ring
  obtain ⟨hfP, hTf_img⟩ := hmaps_img invApprox35f (fun _ ↦ rfl)
    (fun _ h1 ↦ by simp [invApprox35f_apply, h1])
  obtain ⟨hgP, hTg_img⟩ := hmaps_img invApprox35g (fun _ ↦ rfl)
    (fun _ h1 ↦ by simp [invApprox35g_apply, h1])
  have huniq := invariant_approx_existsUnique_bestApprox hcont hfg hTf hTg
    isCompact_invApproxBox nonempty_invApproxBox (Or.inl hfP) hTf_img hTg_img
  have hfp : invApprox35T ![0, 1] = ![0, 1] ∧ invApprox35f ![0, 1] = ![0, 1] ∧
      invApprox35g ![0, 1] = ![0, 1] := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      norm_num [invApprox35T_apply, invApprox35f_apply, invApprox35g_apply]
  exact ⟨zero_notMem_invApproxBox, hne_fg, hne_T, hmem0, hmem1, hnot_surj, hcont, hfg, hTf, hTg,
    hfP, hgP, hTf_img, hTg_img, huniq, hfp⟩

/-- Self-map $T(x, y) = (|x| / 4, y)$ on `Fin 2 → ℝ`. -/
noncomputable def invApprox34T (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![|p 0| / 4, p 1]

/-- Unfolding identity for `invApprox34T`. -/
lemma invApprox34T_def : invApprox34T = fun p : Fin 2 → ℝ ↦ ![|p 0| / 4, p 1] := by
  rfl

/-- Evaluation formula for `invApprox34T p`. -/
@[simp, grind =]
lemma invApprox34T_apply (p : Fin 2 → ℝ) : invApprox34T p = ![|p 0| / 4, p 1] := by
  rfl

/-- Companion reflection self-map $f(x, y) = (-x, y)$ on `Fin 2 → ℝ`. -/
def invApprox34f (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![-p 0, p 1]

/-- Unfolding identity for `invApprox34f`. -/
lemma invApprox34f_def : invApprox34f = fun p : Fin 2 → ℝ ↦ ![-p 0, p 1] := by
  rfl

/-- Evaluation formula for `invApprox34f p`. -/
@[simp, grind =]
lemma invApprox34f_apply (p : Fin 2 → ℝ) : invApprox34f p = ![-p 0, p 1] := by
  rfl

/-- Companion quadratic self-map $g(x, y) = (x, y(3 - y)/2)$ on `Fin 2 → ℝ`. -/
noncomputable def invApprox34g (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 0, p 1 * (3 - p 1) / 2]

/-- Unfolding identity for `invApprox34g`. -/
lemma invApprox34g_def :
    invApprox34g = fun p : Fin 2 → ℝ ↦ ![p 0, p 1 * (3 - p 1) / 2] := by
  rfl

/-- Evaluation formula for `invApprox34g p`. -/
@[simp, grind =]
lemma invApprox34g_apply (p : Fin 2 → ℝ) :
    invApprox34g p = ![p 0, p 1 * (3 - p 1) / 2] := by
  rfl

private lemma abs_sub_abs_le_abs_add (x y : ℝ) : |(|x| - |y|)| ≤ |x + y| := by
  simpa only [abs_neg, sub_neg_eq_add] using abs_abs_sub_abs_le x (-y)

private lemma invApprox34_box_first {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |x| / 4 ∈ Icc (-1 : ℝ) 1 := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  have hnn : 0 ≤ |x| := abs_nonneg x
  exact ⟨by linarith, by linarith⟩

private lemma quarter_abs_sub_abs_le_half_pi_dist_pos_neg {p q a b : Fin 2 → ℝ}
    (ha : a 0 = p 0) (hb : b 0 = -q 0) :
    |(|p 0| - |q 0|)| / 4 ≤ dist a b / 2 := by
  have h0 : |p 0 + q 0| ≤ dist a b := by
    calc |p 0 + q 0| = dist (a 0) (b 0) := by rw [Real.dist_eq, ha, hb, sub_neg_eq_add]
      _ ≤ dist a b := dist_le_pi_dist a b 0
  have := abs_sub_abs_le_abs_add (p 0) (q 0)
  linarith [abs_nonneg (p 0 + q 0)]

private lemma quarter_abs_sub_abs_le_half_pi_dist_neg_pos {p q a b : Fin 2 → ℝ}
    (ha : a 0 = -p 0) (hb : b 0 = q 0) :
    |(|p 0| - |q 0|)| / 4 ≤ dist a b / 2 := by
  have h0 : |p 0 + q 0| ≤ dist a b := by
    calc |p 0 + q 0| = dist (a 0) (b 0) := by
          rw [Real.dist_eq, ha, hb, show -p 0 - q 0 = -(p 0 + q 0) by ring, abs_neg]
      _ ≤ dist a b := dist_le_pi_dist a b 0
  have := abs_sub_abs_le_abs_add (p 0) (q 0)
  linarith [abs_nonneg (p 0 + q 0)]

private lemma mapsTo_invApprox34f_proj :
    MapsTo invApprox34f (NormedSpace.metricProjSet invApproxBox 0)
      (NormedSpace.metricProjSet invApproxBox 0) := by
  intro p hp
  rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at hp ⊢
  simp only [invApprox34f_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mem_Icc, hp.2]
  exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, trivial⟩

private lemma surj_invApprox34f_proj :
    NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
      invApprox34f '' NormedSpace.metricProjSet invApproxBox 0 := by
  intro p hp
  rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at hp
  refine ⟨![-p 0, 1], ?_, ?_⟩
  · rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, trivial⟩
  · ext i
    fin_cases i <;> simp [invApprox34f_apply, hp.2]

/-- Joint non-degenerate witness on $\ell^\infty_2(\mathbb{R})$ (`Fin 2 → ℝ`) for
`invariant_approx_existsUnique_local`, with $x_0 = (0, 0) \notin M$, infinite
$P_M(0) = [-1, 1] \times \{1\}$, non-constant $T$, $f \neq g$ and non-commuting $(T, f)$ on
$P_M(0)$, surjective $f$ and $g$ on $P_M(0)$, and unique common fixed point $(0, 1) \in P_M(0)$.
-/
theorem exists_nontrivial_invariant_approx_local :
    (0 : Fin 2 → ℝ) ∉ invApproxBox ∧
    invApprox34T 0 = 0 ∧ invApprox34f 0 = 0 ∧ invApprox34g 0 = 0 ∧
    invApprox34f ![1, 1] ≠ invApprox34g ![1, 1] ∧
    invApprox34T (invApprox34f ![1, 1]) ≠ invApprox34f (invApprox34T ![1, 1]) ∧
    (![0, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 ∧
    (![1, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 ∧
    MapsTo invApprox34T invApproxBox invApproxBox ∧
    MapsTo invApprox34f (NormedSpace.metricProjSet invApproxBox 0)
      (NormedSpace.metricProjSet invApproxBox 0) ∧
    MapsTo invApprox34g (NormedSpace.metricProjSet invApproxBox 0)
      (NormedSpace.metricProjSet invApproxBox 0) ∧
    (NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
      invApprox34f '' NormedSpace.metricProjSet invApproxBox 0) ∧
    (NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
      invApprox34g '' NormedSpace.metricProjSet invApproxBox 0) ∧
    (∃! z : Fin 2 → ℝ, z ∈ NormedSpace.metricProjSet invApproxBox 0 ∧
      invApprox34T z = z ∧ invApprox34f z = z ∧ invApprox34g z = z) ∧
    (invApprox34T ![0, 1] = ![0, 1] ∧ invApprox34f ![0, 1] = ![0, 1] ∧
      invApprox34g ![0, 1] = ![0, 1]) := by
  have hx₀ : invApprox34T 0 = 0 ∧ invApprox34f 0 = 0 ∧ invApprox34g 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [invApprox34T_apply, invApprox34f_apply, invApprox34g_apply]
  have hne_fg : invApprox34f ![1, 1] ≠ invApprox34g ![1, 1] := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [invApprox34f_apply, invApprox34g_apply] at h0
  have hnc_Tf : invApprox34T (invApprox34f ![1, 1]) ≠ invApprox34f (invApprox34T ![1, 1]) :=
    fun h ↦ by
      have h0 := congr_fun h 0
      norm_num [invApprox34T_apply, invApprox34f_apply] at h0
  have hmem0 : (![0, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 := by
    rw [metricProjSet_invApproxBox_zero]; exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hmem1 : (![1, 1] : Fin 2 → ℝ) ∈ NormedSpace.metricProjSet invApproxBox 0 := by
    rw [metricProjSet_invApproxBox_zero]; exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hTM : MapsTo invApprox34T invApproxBox invApproxBox := fun p hp ↦ by
    rw [mem_invApproxBox_iff] at hp ⊢; exact ⟨invApprox34_box_first hp.1, hp.2⟩
  have hgP : MapsTo invApprox34g (NormedSpace.metricProjSet invApproxBox 0)
      (NormedSpace.metricProjSet invApproxBox 0) := by
    intro p hp
    rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨hp.1, ?_⟩
    simp only [invApprox34g_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp.2]; norm_num
  have hg_surj : NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
      invApprox34g '' NormedSpace.metricProjSet invApproxBox 0 := by
    intro p hp
    rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at hp
    refine ⟨![p 0, 1], ?_, ?_⟩
    · rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq]; exact ⟨hp.1, rfl⟩
    · ext i; fin_cases i <;> norm_num [invApprox34g_apply, hp.2]
  have hfg_on : ∃ ψ, IsWeakContractionFun ψ ∧
      ∀ p ∈ NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ),
        ∀ q ∈ NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ),
          dist (invApprox34T p) (invApprox34T q) ≤
            min (dist (invApprox34f p) (invApprox34g q) -
                  ψ (dist (invApprox34f p) (invApprox34g q)))
              (dist (invApprox34g p) (invApprox34f q) -
                ψ (dist (invApprox34g p) (invApprox34f q))) := by
    refine ⟨fun t ↦ t / 2,
      (isWeakContractionFun_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (fun _ _ ↦ by ring), fun p hp q hq ↦ ?_⟩
    rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at hp hq
    have hTdist : dist (invApprox34T p) (invApprox34T q) = |(|p 0| - |q 0|)| / 4 := by
      rw [dist_pi_fin_two]
      simp only [invApprox34T_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hp.2, hq.2, dist_self]
      rw [max_eq_left dist_nonneg, Real.dist_eq,
        show |p 0| / 4 - |q 0| / 4 = (|p 0| - |q 0|) / 4 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hd1 := quarter_abs_sub_abs_le_half_pi_dist_neg_pos
      (p := p) (q := q) (a := invApprox34f p) (b := invApprox34g q) rfl rfl
    have hd2 := quarter_abs_sub_abs_le_half_pi_dist_pos_neg
      (p := p) (q := q) (a := invApprox34g p) (b := invApprox34f q) rfl rfl
    rw [hTdist, le_min_iff]; exact ⟨by linarith, by linarith⟩
  have hnonexp : ∀ a ∈ NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ),
      dist (invApprox34T 0) (invApprox34T a) ≤
        min (dist (invApprox34f 0) (invApprox34g a)) (dist (invApprox34g 0) (invApprox34f a)) := by
    intro a ha
    rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at ha
    have ha_abs : |a 0| ≤ 1 := abs_le.mpr ⟨ha.1.1, ha.1.2⟩
    have hT0 : dist (invApprox34T 0) (invApprox34T a) ≤ 1 := by
      rw [dist_pi_fin_two]
      have h0 : dist (invApprox34T 0 0) (invApprox34T a 0) ≤ 1 := by
        simp only [invApprox34T_apply, Pi.zero_apply, abs_zero, zero_div, Matrix.cons_val_zero,
          Real.dist_eq, zero_sub, abs_neg, abs_div, abs_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      exact max_le h0 (by norm_num [invApprox34T_apply, ha.2, Real.dist_eq])
    have hd1 : (1 : ℝ) ≤ dist (invApprox34f 0) (invApprox34g a) := by
      calc (1 : ℝ) = dist (invApprox34f 0 1) (invApprox34g a 1) := by
            norm_num [invApprox34f_apply, invApprox34g_apply, ha.2, Real.dist_eq]
        _ ≤ dist (invApprox34f 0) (invApprox34g a) := dist_le_pi_dist _ _ 1
    have hd2 : (1 : ℝ) ≤ dist (invApprox34g 0) (invApprox34f a) := by
      calc (1 : ℝ) = dist (invApprox34g 0 1) (invApprox34f a 1) := by
            norm_num [invApprox34f_apply, invApprox34g_apply, ha.2, Real.dist_eq]
        _ ≤ dist (invApprox34g 0) (invApprox34f a) := dist_le_pi_dist _ _ 1
    exact hT0.trans (le_min hd1 hd2)
  have hTf : ∀ a ∈ NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ),
      invApprox34T a = invApprox34f a →
        invApprox34T (invApprox34f a) = invApprox34f (invApprox34T a) := by
    intro a _ heq
    have ha0 : a 0 = 0 := by
      have h0 := congr_fun heq 0
      simp only [invApprox34T_apply, invApprox34f_apply, Matrix.cons_val_zero] at h0
      rcases le_or_gt (a 0) 0 with hnp | _
      · rw [abs_of_nonpos hnp] at h0; linarith
      · linarith [abs_nonneg (a 0)]
    ext i; fin_cases i <;> simp [invApprox34T_apply, invApprox34f_apply, ha0]
  have hTg : ∀ a ∈ NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ),
      invApprox34T a = invApprox34g a →
        invApprox34T (invApprox34g a) = invApprox34g (invApprox34T a) := by
    intro a _ heq
    have ha0 : a 0 = 0 := by
      have h0 := congr_fun heq 0
      simp only [invApprox34T_apply, invApprox34g_apply, Matrix.cons_val_zero] at h0
      rcases le_or_gt 0 (a 0) with hnn | _
      · rw [abs_of_nonneg hnn] at h0; linarith
      · linarith [abs_nonneg (a 0)]
    ext i; fin_cases i <;> simp [invApprox34T_apply, invApprox34g_apply, ha0]
  have huniq := invariant_approx_existsUnique_local hfg_on hnonexp hTf hTg hx₀
    isCompact_invApproxBox nonempty_invApproxBox hTM mapsTo_invApprox34f_proj hgP
    surj_invApprox34f_proj hg_surj
  have hfp : invApprox34T ![0, 1] = ![0, 1] ∧ invApprox34f ![0, 1] = ![0, 1] ∧
      invApprox34g ![0, 1] = ![0, 1] := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      norm_num [invApprox34T_apply, invApprox34f_apply, invApprox34g_apply]
  exact ⟨zero_notMem_invApproxBox, hx₀.1, hx₀.2.1, hx₀.2.2, hne_fg, hnc_Tf, hmem0, hmem1, hTM,
    mapsTo_invApprox34f_proj, hgP, surj_invApprox34f_proj, hg_surj, huniq, hfp⟩

/-- Non-degenerate joint-hypothesis witness on $\mathbb{R}$ for
`invariant_approx_existsUnique_commonFixedPt_at_commonFixedPt`, with non-singleton compact
$M = [-1, 1]$, $T(x) = |x| / 2$, $f(x) = 2x$, $g(x) = -2x$, and common fixed-point anchor
$x_0 = 0$. -/
theorem exists_nontrivial_invariant_approx_at_commonFixedPt :
    ∃ (T f g : ℝ → ℝ) (M : Set ℝ),
      f ≠ g ∧
      (-1 : ℝ) ∈ M ∧ (1 : ℝ) ∈ M ∧
      IsFGWeaklyContractive T f g ∧
      (T 0 = 0 ∧ f 0 = 0 ∧ g 0 = 0) ∧
      IsCompact M ∧
      M.Nonempty ∧
      MapsTo T M M ∧
      MapsTo f (NormedSpace.metricProjSet M 0) (NormedSpace.metricProjSet M 0) ∧
      (∃! z : ℝ, z ∈ NormedSpace.metricProjSet M 0 ∧ T z = z ∧ f z = z ∧ g z = z) := by
  let T : ℝ → ℝ := fun x ↦ |x| / 2
  let f : ℝ → ℝ := fun x ↦ 2 * x
  let g : ℝ → ℝ := fun x ↦ -2 * x
  let M : Set ℝ := Icc (-1 : ℝ) 1
  have hne_fg : f ≠ g := fun h ↦ by
    have h1 := congr_fun h 1; norm_num [f, g] at h1
  have hfg : IsFGWeaklyContractive T f g := by
    refine isFGWeaklyContractive_iff.mpr ⟨fun t ↦ t / 2,
      (isWeakContractionFun_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (fun _ _ ↦ by ring), fun x y ↦ ?_⟩
    have habs : |(|x| - |y|)| ≤ |x + y| := abs_sub_abs_le_abs_add x y
    have hTdist : dist (T x) (T y) = |(|x| - |y|)| / 2 := by
      simp only [T, Real.dist_eq]
      rw [show |x| / 2 - |y| / 2 = (|x| - |y|) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hd1 : dist (f x) (g y) = 2 * |x + y| := by
      simp only [f, g, Real.dist_eq]
      rw [show 2 * x - -2 * y = 2 * (x + y) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hd2 : dist (g x) (f y) = 2 * |x + y| := by
      simp only [f, g, Real.dist_eq]
      rw [show -2 * x - 2 * y = (-2) * (x + y) by ring, abs_mul]; norm_num
    rw [hTdist, hd1, hd2, min_self]; linarith [abs_nonneg (x + y)]
  have hx₀ : T 0 = 0 ∧ f 0 = 0 ∧ g 0 = 0 := by norm_num [T, f, g]
  have hMne : M.Nonempty := ⟨0, by norm_num [M]⟩
  have hTM : MapsTo T M M := fun x hx ↦ by
    have hle : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
    have hnn : 0 ≤ |x| := abs_nonneg x
    change |x| / 2 ∈ Icc (-1 : ℝ) 1; exact ⟨by linarith, by linarith⟩
  have hfP : MapsTo f (NormedSpace.metricProjSet M 0) (NormedSpace.metricProjSet M 0) := by
    have hinf : infDist (0 : ℝ) M = 0 := infDist_zero_of_mem (by norm_num [M])
    intro y hy
    have hy0 : y = 0 := by
      have hd := (NormedSpace.mem_metricProjSet_iff.mp hy).2
      rw [hinf, dist_eq_zero] at hd; exact hd.symm
    subst hy0; simpa [f] using hy
  exact ⟨T, f, g, M, hne_fg, by norm_num [M], by norm_num [M], hfg, hx₀, isCompact_Icc, hMne,
    hTM, hfP, invariant_approx_existsUnique_commonFixedPt_at_commonFixedPt
      hfg hx₀ isCompact_Icc hMne hTM (Or.inl hfP)⟩

/-- Non-degenerate joint-hypothesis witness on `invApproxBox` in $\ell^\infty_2(\mathbb{R})$
(`Fin 2 → ℝ`) for `invariant_approx_existsUnique_bestApprox_of_surjOn`, with
$u = (0, 0) \notin M$, $T(x, y) = (|x| / 4, 1)$, $f(x, y) = (x, y)$, and
$g(x, y) = (-x, y)$. -/
theorem exists_nontrivial_invariant_approx_bestApprox_of_surjOn :
    ∃ (T f g : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (0 : Fin 2 → ℝ) ∉ invApproxBox ∧
      f ≠ g ∧
      IsFGWeaklyContractive T f g ∧
      Function.WeaklyCompatible T f ∧
      Function.WeaklyCompatible T g ∧
      MapsTo T invApproxBox invApproxBox ∧
      MapsTo f (NormedSpace.metricProjSet invApproxBox 0)
        (NormedSpace.metricProjSet invApproxBox 0) ∧
      (∀ a ∈ NormedSpace.metricProjSet invApproxBox 0,
        dist (0 : Fin 2 → ℝ) (T a) ≤ dist (0 : Fin 2 → ℝ) (f a)) ∧
      (NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
        f '' NormedSpace.metricProjSet invApproxBox 0) ∧
      (NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
        g '' NormedSpace.metricProjSet invApproxBox 0) ∧
      (∃! z : Fin 2 → ℝ, z ∈ NormedSpace.metricProjSet invApproxBox 0 ∧
        T z = z ∧ f z = z ∧ g z = z) := by
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p ↦ ![|p 0| / 4, 1]
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := invApprox34f
  have hne_fg : f ≠ g := fun h ↦ by
    have h0 := congr_fun (congr_fun h ![1, 1]) 0; norm_num [f, g, invApprox34f_apply] at h0
  have hfg : IsFGWeaklyContractive T f g := by
    refine isFGWeaklyContractive_iff.mpr ⟨fun t ↦ t / 2,
      (isWeakContractionFun_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (fun _ _ ↦ by ring), fun p q ↦ ?_⟩
    have hTdist : dist (T p) (T q) = |(|p 0| - |q 0|)| / 4 := by
      rw [dist_pi_fin_two]
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, dist_self]
      rw [max_eq_left dist_nonneg, Real.dist_eq,
        show |p 0| / 4 - |q 0| / 4 = (|p 0| - |q 0|) / 4 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hd1 := quarter_abs_sub_abs_le_half_pi_dist_pos_neg (p := p) (q := q) (a := f p) (b := g q)
      rfl (by simp [g, invApprox34f_apply])
    have hd2 := quarter_abs_sub_abs_le_half_pi_dist_neg_pos (p := p) (q := q) (a := g p) (b := f q)
      (by simp [g, invApprox34f_apply]) rfl
    rw [hTdist, le_min_iff]; exact ⟨by linarith, by linarith⟩
  have hTf : Function.WeaklyCompatible T f := Function.weaklyCompatible_id_right T
  have hTg : Function.WeaklyCompatible T g := by
    intro p hp
    have hp0 : p 0 = 0 := by
      have h := congr_fun hp 0
      simp only [T, g, invApprox34f_apply, Matrix.cons_val_zero] at h
      rcases le_or_gt 0 (p 0) with hnn | hnp
      · rw [abs_of_nonneg hnn] at h; linarith
      · rw [abs_of_neg hnp] at h; linarith
    have hp1 : p 1 = 1 := by
      have h := congr_fun hp 1
      simp only [T, g, invApprox34f_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      linarith
    ext i; fin_cases i <;> simp [T, g, invApprox34f_apply, hp0, hp1]
  have hTM : MapsTo T invApproxBox invApproxBox := fun p hp ↦ by
    rw [mem_invApproxBox_iff] at hp ⊢
    exact ⟨invApprox34_box_first hp.1, by simp [T]⟩
  have hfP : MapsTo f (NormedSpace.metricProjSet invApproxBox 0)
      (NormedSpace.metricProjSet invApproxBox 0) := mapsTo_id _
  have hdist_le : ∀ a ∈ NormedSpace.metricProjSet invApproxBox 0,
      dist (0 : Fin 2 → ℝ) (T a) ≤ dist (0 : Fin 2 → ℝ) (f a) := by
    intro a ha
    rw [metricProjSet_invApproxBox_zero, Set.mem_ofPred_eq] at ha
    have ha_abs : |a 0| ≤ 1 := abs_le.mpr ⟨ha.1.1, ha.1.2⟩
    have hTa : dist (0 : Fin 2 → ℝ) (T a) ≤ 1 := by
      rw [dist_pi_fin_two]
      have h0 : dist ((0 : Fin 2 → ℝ) 0) (T a 0) ≤ 1 := by
        simp only [T, Pi.zero_apply, Matrix.cons_val_zero, Real.dist_eq, zero_sub, abs_neg,
          abs_div, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      exact max_le h0 (by norm_num [T, Real.dist_eq])
    have hfa : (1 : ℝ) ≤ dist (0 : Fin 2 → ℝ) (f a) := by
      calc (1 : ℝ) = dist ((0 : Fin 2 → ℝ) 1) (f a 1) := by norm_num [f, ha.2, Real.dist_eq]
        _ ≤ dist (0 : Fin 2 → ℝ) (f a) := dist_le_pi_dist _ _ 1
    exact hTa.trans hfa
  have hf_surj : NormedSpace.metricProjSet invApproxBox (0 : Fin 2 → ℝ) ⊆
      f '' NormedSpace.metricProjSet invApproxBox 0 := by simp only [f, image_id, Subset.rfl]
  exact ⟨T, f, g, zero_notMem_invApproxBox, hne_fg, hfg, hTf, hTg, hTM, hfP, hdist_le,
    hf_surj, surj_invApprox34f_proj, invariant_approx_existsUnique_bestApprox_of_surjOn
      hfg hTf hTg isCompact_invApproxBox nonempty_invApproxBox hTM (Or.inl ⟨hfP, hdist_le⟩)
      hf_surj surj_invApprox34f_proj⟩

end NontrivialWitnesses

end Papers.arxiv_2510_16268
