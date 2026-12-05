module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Learning the Maximum of a
   Hölder Function from Inexact Data", arXiv:2509.25209 (v1), https://arxiv.org/abs/2509.25209.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25209.Defs

/-!
# Univariate Locally Optimal Recovery of the Maximum

This module formalizes the univariate noiseless recovery analysis in Section 2
of Simon Foucart, "Learning the Maximum of a Hölder Function from Inexact Data"
(`arXiv:2509.25209v1`), proving `max[ℓ_{y,0}] = max_m y_m` on compact metric spaces and deriving
the closed-form Voronoi-cell recovery formula on `[-1, 1]` for noiseless `1`-Lipschitz data.

## Main declarations

* `Papers.arxiv_2509_25209.maxVal_lowerBoundFun_zero_noise`: identity
  `max[ℓ_{y,0}] = max_m y_m` for exact evaluations on any compact metric space.
* `Papers.arxiv_2509_25209.propUnivariate`, `Papers.arxiv_2509_25209.propUnivariate_finSucc`:
  explicit Voronoi-cell formulas for the locally optimal recovery of `max[f]` on `[-1, 1]` from
  exact Lipschitz evaluations (Proposition 2, incorporating the boundary correction at
  `-1` and `1`).
* `Papers.arxiv_2509_25209.propUnivariate_literal_counterexample`: concrete one-site
  counterexample (`M = 1`, `x^{(1)} = 0`, `y_1 = 0`) witnessing the `1/2` vs `1/4` boundary
  discrepancy in the literal statement of Proposition 2.
* `Papers.arxiv_2509_25209.propUnivariate_witness`: non-degenerate joint-hypothesis witness
  inhabiting `propUnivariate`.

## Source correspondence

* `OR_Max_final.tex` (`arXiv:2509.25209v1`): Section 2
  univariate recovery analysis and Proposition 2 (lines 728–840).

## Formalization notes

* In Proposition 2 (`OR_Max_final.tex:736-742`, `arXiv:2509.25209v1`), the two boundary
  cell terms `y_1 + x^{(1)} + 1` and `y_M + 1 - x^{(M)}` appear without the `1/2` factor present in
  the interior terms `(x^{(m+1)} - x^{(m)} + y_{m+1} + y_m) / 2`; `propUnivariate` and
  `propUnivariate_finSucc` formalize the sharp boundary-corrected formula, and
  `propUnivariate_literal_counterexample` exhibits the discrepancy. See
  `Papers/arxiv_2509_25209/README.md` (`## Formalization Notes`) for details.
-/

public section

open Filter Set Metric
open scoped NNReal ENNReal

namespace Papers.arxiv_2509_25209

section UnivariateRecovery

/-- In the noiseless case `ε = 0`, the maximum of the lower McShane envelope `ℓ_{y,0}` over any
compact metric space equals `max_m y_m`. -/
theorem maxVal_lowerBoundFun_zero_noise {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (y : Fin M → ℝ) :
    BoundedFun.maxVal (lowerBoundedFun sites hα0 hα1 0 y) =
      Finset.univ.sup' Finset.univ_nonempty y := by
  have hne : Nonempty X := ⟨sites 0⟩
  set ℓ : BoundedFun X := lowerBoundedFun sites hα0 hα1 0 y
  refine le_antisymm ?_ ?_
  · refine @BoundedFun.maxVal_le X hne ℓ _ fun x ↦ ?_
    refine lowerBoundFun_le sites α 0 y x fun m ↦ ?_
    have hrpow : 0 ≤ dist x (sites m) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    have hym : y m ≤ Finset.univ.sup' Finset.univ_nonempty y :=
      Finset.le_sup' y (Finset.mem_univ m)
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero]
    linarith
  · refine Finset.sup'_le Finset.univ_nonempty y fun m _ ↦ ?_
    have h0 := le_lowerBoundFun sites α 0 y (sites m) m
    rw [dist_self, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα0.ne')] at h0
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at h0
    exact h0.trans (BoundedFun.le_maxVal ℓ (sites m))

private noncomputable def cutpoint {M : ℕ} (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (y : Fin M → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then -1
  else if hjM : j < M then
    ((sites ⟨j - 1, Nat.sub_lt_of_lt hjM⟩ : ℝ) + (sites ⟨j, hjM⟩ : ℝ) -
      y ⟨j - 1, Nat.sub_lt_of_lt hjM⟩ + y ⟨j, hjM⟩) / 2
  else 1

private lemma cutpoint_zero {M : ℕ} (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (y : Fin M → ℝ) : cutpoint sites y 0 = -1 := by
  simp [cutpoint]

private lemma cutpoint_of_ge {M : ℕ} [NeZero M] (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (y : Fin M → ℝ) {j : ℕ} (hj : M ≤ j) : cutpoint sites y j = 1 := by
  have hj0 : j ≠ 0 := by
    have hM := NeZero.pos M
    omega
  simp [cutpoint, hj0, not_lt.mpr hj]

private lemma cutpoint_interior {M : ℕ} (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (y : Fin M → ℝ) {j : ℕ} (hj0 : 0 < j) (hjM : j < M) :
    cutpoint sites y j =
      ((sites ⟨j - 1, Nat.sub_lt_of_lt hjM⟩ : ℝ) + (sites ⟨j, hjM⟩ : ℝ) -
        y ⟨j - 1, Nat.sub_lt_of_lt hjM⟩ + y ⟨j, hjM⟩) / 2 := by
  simp [cutpoint, hj0.ne', hjM]

private lemma y_diff_le_site_diff {M : ℕ} (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ))) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m)
    {m n : Fin M} (hmn : m ≤ n) :
    y n - y m ≤ (sites n : ℝ) - (sites m : ℝ) ∧
      y m - y n ≤ (sites n : ℝ) - (sites m : ℝ) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp
  · obtain ⟨f₀, hf₀, hy₀⟩ := hfeas
    have hs : (sites m : ℝ) < (sites n : ℝ) := hsites_lt hlt
    have hhol : HolderWith 1 1 f₀ := fun a b ↦ by simpa using hf₀ a b
    have hlip := hhol.dist_le (sites n) (sites m)
    rw [hy₀ n, hy₀ m, NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      Real.rpow_one, abs_of_pos (sub_pos.mpr hs)] at hlip
    exact ⟨(abs_le.mp hlip).2, by linarith [(abs_le.mp hlip).1]⟩

private lemma cutpoint_le_site {M : ℕ} (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ))) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m)
    (m : Fin M) :
    cutpoint sites y m.1 ≤ (sites m : ℝ) := by
  rcases eq_or_ne m.1 0 with hm0 | hm0
  · rw [hm0, cutpoint_zero]
    exact (sites m).2.1
  · have hmpos : 0 < m.1 := Nat.pos_of_ne_zero hm0
    rw [cutpoint_interior sites y hmpos m.2]
    let p : Fin M := ⟨m.1 - 1, Nat.sub_lt_of_lt m.2⟩
    have hpm : p ≤ m := Fin.le_def.mpr (Nat.sub_le m.1 1)
    have hdiff := (y_diff_le_site_diff sites hsites_lt y hfeas hpm).1
    have hmeq : (⟨m.1, m.2⟩ : Fin M) = m := rfl
    rw [hmeq]
    change ((sites p : ℝ) + (sites m : ℝ) - y p + y m) / 2 ≤ (sites m : ℝ)
    linarith

private lemma site_le_cutpoint_succ {M : ℕ} [NeZero M] (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ))) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m)
    (m : Fin M) :
    (sites m : ℝ) ≤ cutpoint sites y (m.1 + 1) := by
  by_cases hlt : m.1 + 1 < M
  · rw [cutpoint_interior sites y (Nat.succ_pos m.1) hlt]
    let q : Fin M := ⟨m.1 + 1, hlt⟩
    have hmq : m ≤ q := Fin.le_def.mpr (Nat.le_succ m.1)
    have hdiff := (y_diff_le_site_diff sites hsites_lt y hfeas hmq).2
    have hsub : (⟨m.1 + 1 - 1, Nat.sub_lt_of_lt hlt⟩ : Fin M) = m := by
      ext
      simp
    rw [hsub]
    change (sites m : ℝ) ≤ ((sites m : ℝ) + (sites q : ℝ) - y m + y q) / 2
    linarith
  · rw [cutpoint_of_ge sites y (not_lt.mp hlt)]
    exact (sites m).2.2

private lemma cutpoint_mono {M : ℕ} [NeZero M] (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ))) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    cutpoint sites y i ≤ cutpoint sites y j := by
  induction j with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0
      exact le_rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
        have hkM : k < M := Nat.lt_of_succ_le hj
        let m : Fin M := ⟨k, hkM⟩
        exact (ih hik hkM.le).trans
          ((cutpoint_le_site sites hsites_lt y hfeas m).trans
            (site_le_cutpoint_succ sites hsites_lt y hfeas m))

private lemma cutpoint_mem_Icc {M : ℕ} [NeZero M] (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ))) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m)
    {j : ℕ} (hj : j ≤ M) :
    cutpoint sites y j ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← cutpoint_zero sites y]
    exact cutpoint_mono sites hsites_lt y hfeas (Nat.zero_le j) hj
  · rw [← cutpoint_of_ge sites y (le_rfl : M ≤ M)]
    exact cutpoint_mono sites hsites_lt y hfeas hj le_rfl

private lemma exists_mem_cutpoint_interval {M : ℕ} [NeZero M]
    (sites : Fin M → Set.Icc (-1 : ℝ) 1) (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ)))
    (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m)
    (x : Set.Icc (-1 : ℝ) 1) :
    ∃ m : Fin M, cutpoint sites y m.1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ cutpoint sites y (m.1 + 1) := by
  have hxM : (x : ℝ) ≤ cutpoint sites y M := by
    rw [cutpoint_of_ge sites y le_rfl]
    exact x.2.2
  suffices h : ∀ n : ℕ, n ≤ M → (x : ℝ) ≤ cutpoint sites y n →
      ∃ m : Fin M, cutpoint sites y m.1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ cutpoint sites y (m.1 + 1) from
    h M le_rfl hxM
  intro n
  induction n with
  | zero =>
      intro _ hx0
      refine ⟨0, ?_, ?_⟩
      · simp only [Fin.val_zero, cutpoint_zero]
        exact x.2.1
      · exact hx0.trans (cutpoint_mono sites hsites_lt y hfeas (Nat.zero_le 1) (NeZero.pos M))
  | succ k ih =>
      intro hkM hxk1
      by_cases hxk : cutpoint sites y k ≤ (x : ℝ)
      · exact ⟨⟨k, Nat.lt_of_succ_le hkM⟩, hxk, hxk1⟩
      · exact ih (Nat.le_of_succ_le hkM) (le_of_not_ge hxk)

private lemma upperBoundFun_eq_on_cutpoint_interval {M : ℕ} [NeZero M]
    (sites : Fin M → Set.Icc (-1 : ℝ) 1) (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ)))
    (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m)
    {m : Fin M} {x : Set.Icc (-1 : ℝ) 1}
    (hlo : cutpoint sites y m.1 ≤ (x : ℝ)) (hhi : (x : ℝ) ≤ cutpoint sites y (m.1 + 1)) :
    upperBoundFun sites 1 0 y x = y m + |(x : ℝ) - (sites m : ℝ)| := by
  refine le_antisymm ?_ ?_
  · have h := upperBoundFun_le sites 1 0 y x m
    simpa [Subtype.dist_eq, Real.dist_eq] using h
  · refine le_upperBoundFun sites 1 0 y x fun n ↦ ?_
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero, NNReal.coe_one, Real.rpow_one,
      Subtype.dist_eq, Real.dist_eq]
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · have hmpos : 0 < m.1 := Nat.lt_of_le_of_lt (Nat.zero_le n.1) hnm
      let p : Fin M := ⟨m.1 - 1, Nat.sub_lt_of_lt m.2⟩
      have hnp : n ≤ p := Fin.le_def.mpr (Nat.le_sub_one_of_lt hnm)
      have hpm : p ≤ m := Fin.le_def.mpr (Nat.sub_le m.1 1)
      have hsn_le_sp : (sites n : ℝ) ≤ (sites p : ℝ) := hsites_lt.monotone hnp
      have hsp_le_x : (sites p : ℝ) ≤ (x : ℝ) :=
        (site_le_cutpoint_succ sites hsites_lt y hfeas p).trans (by
          have hidx : p.1 + 1 = m.1 := Nat.sub_add_cancel hmpos
          simpa [hidx] using hlo)
      have habs_n : |(x : ℝ) - (sites n : ℝ)| = (x : ℝ) - (sites n : ℝ) :=
        abs_of_nonneg (by linarith)
      rw [habs_n]
      have hcut_m : cutpoint sites y m.1 =
          ((sites p : ℝ) + (sites m : ℝ) - y p + y m) / 2 :=
        cutpoint_interior sites y hmpos m.2
      have hdiff_np := (y_diff_le_site_diff sites hsites_lt y hfeas hnp).1
      have hdiff_nm := (y_diff_le_site_diff sites hsites_lt y hfeas (hnp.trans hpm)).1
      suffices |(x : ℝ) - (sites m : ℝ)| ≤ y n - y m + ((x : ℝ) - (sites n : ℝ)) by linarith
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith
      · linarith
    · exact le_rfl
    · have hmsucc : m.1 + 1 < M := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hmn) n.2
      let q : Fin M := ⟨m.1 + 1, hmsucc⟩
      have hmq : m ≤ q := Fin.le_def.mpr (Nat.le_succ m.1)
      have hqn : q ≤ n := Fin.le_def.mpr hmn
      have hx_le_sq : (x : ℝ) ≤ (sites q : ℝ) :=
        hhi.trans (cutpoint_le_site sites hsites_lt y hfeas q)
      have hsq_le_sn : (sites q : ℝ) ≤ (sites n : ℝ) := hsites_lt.monotone hqn
      have habs_n : |(x : ℝ) - (sites n : ℝ)| = (sites n : ℝ) - (x : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hx_le_sq.trans hsq_le_sn)), neg_sub]
      rw [habs_n]
      have hhi' : (x : ℝ) ≤ ((sites m : ℝ) + (sites q : ℝ) - y m + y q) / 2 := by
        refine hhi.trans_eq ?_
        rw [cutpoint_interior sites y (Nat.succ_pos m.1) hmsucc]
        have hsub : (⟨m.1 + 1 - 1, Nat.sub_lt_of_lt hmsucc⟩ : Fin M) = m := by
          ext
          simp
        rw [hsub]
      have hdiff_qn := (y_diff_le_site_diff sites hsites_lt y hfeas hqn).2
      have hdiff_mn := (y_diff_le_site_diff sites hsites_lt y hfeas (hmq.trans hqn)).2
      suffices |(x : ℝ) - (sites m : ℝ)| ≤ y n - y m + ((sites n : ℝ) - (x : ℝ)) by linarith
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith
      · linarith

private noncomputable def univariateUpperTerm {M : ℕ} [NeZero M]
    (sites : Fin M → Set.Icc (-1 : ℝ) 1) (y : Fin M → ℝ) (s : Option (Fin (M - 1))) : ℝ :=
  match s with
  | none =>
      max (y 0 + (sites 0 : ℝ) + 1)
        (y ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ + 1 -
          (sites ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : ℝ))
  | some k =>
      ((sites ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : ℝ) -
        (sites ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩ : ℝ) +
        y ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ +
        y ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩) / 2

private lemma cell_val_le_sup'_univariateUpperTerm {M : ℕ} [NeZero M]
    (sites : Fin M → Set.Icc (-1 : ℝ) 1) (y : Fin M → ℝ)
    {m : Fin M} {x : Set.Icc (-1 : ℝ) 1}
    (hlo : cutpoint sites y m.1 ≤ (x : ℝ)) (hhi : (x : ℝ) ≤ cutpoint sites y (m.1 + 1)) :
    y m + |(x : ℝ) - (sites m : ℝ)| ≤
      Finset.univ.sup' Finset.univ_nonempty (univariateUpperTerm sites y) := by
  set supR : ℝ := Finset.univ.sup' Finset.univ_nonempty (univariateUpperTerm sites y)
  have hnone : univariateUpperTerm sites y none ≤ supR :=
    Finset.le_sup' (univariateUpperTerm sites y) (Finset.mem_univ none)
  rcases le_total (x : ℝ) (sites m : ℝ) with hxm | hmx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxm)]
    have hstep : y m + -((x : ℝ) - (sites m : ℝ)) ≤ y m + (sites m : ℝ) - cutpoint sites y m.1 := by
      linarith
    refine hstep.trans ?_
    rcases eq_or_ne m.1 0 with hm0 | hm0
    · have hm_eq : m = 0 := Fin.ext hm0
      rw [hm0, cutpoint_zero, hm_eq]
      have hleft : y 0 + (sites 0 : ℝ) + 1 ≤ univariateUpperTerm sites y none := le_max_left _ _
      linarith
    · have hmpos : 0 < m.1 := Nat.pos_of_ne_zero hm0
      have hk_lt : m.1 - 1 < M - 1 := Nat.sub_lt_sub_right hmpos m.2
      let k : Fin (M - 1) := ⟨m.1 - 1, hk_lt⟩
      have hsome : univariateUpperTerm sites y (some k) ≤ supR :=
        Finset.le_sup' (univariateUpperTerm sites y) (Finset.mem_univ (some k))
      rw [cutpoint_interior sites y hmpos m.2]
      have hidx1 : (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : Fin M) = m := by
        ext
        exact Nat.sub_add_cancel hmpos
      have hidx0 : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩ : Fin M) =
        ⟨m.1 - 1, Nat.sub_lt_of_lt m.2⟩ := rfl
      have hmeq : (⟨m.1, m.2⟩ : Fin M) = m := rfl
      rw [hmeq]
      have halg : y m + (sites m : ℝ) -
          ((sites ⟨m.1 - 1, Nat.sub_lt_of_lt m.2⟩ : ℝ) + (sites m : ℝ) -
            y ⟨m.1 - 1, Nat.sub_lt_of_lt m.2⟩ + y m) / 2 =
          univariateUpperTerm sites y (some k) := by
        simp only [univariateUpperTerm, hidx1, hidx0]
        ring
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hmx)]
    have hstep : y m + ((x : ℝ) - (sites m : ℝ)) ≤
        y m + cutpoint sites y (m.1 + 1) - (sites m : ℝ) := by
      linarith
    refine hstep.trans ?_
    by_cases hlt : m.1 + 1 < M
    · have hk_lt : m.1 < M - 1 := Nat.lt_sub_of_add_lt hlt
      let k : Fin (M - 1) := ⟨m.1, hk_lt⟩
      have hsome : univariateUpperTerm sites y (some k) ≤ supR :=
        Finset.le_sup' (univariateUpperTerm sites y) (Finset.mem_univ (some k))
      rw [cutpoint_interior sites y (Nat.succ_pos m.1) hlt]
      have hsub : (⟨m.1 + 1 - 1, Nat.sub_lt_of_lt hlt⟩ : Fin M) = m := by
        ext
        simp
      have hidx1 : (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : Fin M) = ⟨m.1 + 1, hlt⟩ := rfl
      have hidx0 : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩ : Fin M) = m := by
        ext
        rfl
      rw [hsub]
      have halg : y m +
          ((sites m : ℝ) + (sites ⟨m.1 + 1, hlt⟩ : ℝ) - y m + y ⟨m.1 + 1, hlt⟩) / 2 -
          (sites m : ℝ) = univariateUpperTerm sites y (some k) := by
        simp only [univariateUpperTerm, hidx1, hidx0]
        ring
      linarith
    · have hm_eq : m = ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ := by
        ext
        have hge : M ≤ m.1 + 1 := not_lt.mp hlt
        have hltM : m.1 < M := m.2
        simp only
        omega
      rw [cutpoint_of_ge sites y (not_lt.mp hlt), hm_eq]
      have hright : y ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ + 1 -
          (sites ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : ℝ) ≤
          univariateUpperTerm sites y none := le_max_right _ _
      linarith

/-- Closed-form expression for the locally optimal recovery of `max[f]` on `[-1, 1]` from exact
evaluations of a `1`-Lipschitz function at interior points `x^{(1)} < ⋯ < x^{(M)} ∈ (-1, 1)`
(Proposition 2, incorporating the boundary factor correction at `-1` and `1`). -/
theorem propUnivariate {M : ℕ} [NeZero M] (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ)))
    (hsites_int : ∀ m, (sites m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m) :
    localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y =
      (1 / 2 : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty y +
          Finset.univ.sup' Finset.univ_nonempty fun s : Option (Fin (M - 1)) ↦
            match s with
            | none =>
                max (y 0 + (sites 0 : ℝ) + 1)
                  (y ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ + 1 -
                    (sites ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : ℝ))
            | some k =>
                ((sites ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : ℝ) -
                  (sites ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩ : ℝ) +
                  y ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ +
                  y ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩) / 2) := by
  have hne : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  set u : BoundedFun (Set.Icc (-1 : ℝ) 1) := upperBoundedFun sites zero_lt_one le_rfl 0 y
  have hℓ_max := maxVal_lowerBoundFun_zero_noise sites zero_lt_one le_rfl y
  have hu_max : BoundedFun.maxVal u =
      Finset.univ.sup' Finset.univ_nonempty (univariateUpperTerm sites y) := by
    refine le_antisymm ?_ ?_
    · refine @BoundedFun.maxVal_le _ hne u _ fun x ↦ ?_
      obtain ⟨m, hlo, hhi⟩ := exists_mem_cutpoint_interval sites hsites_lt y hfeas x
      change upperBoundFun sites 1 0 y x ≤ _
      rw [upperBoundFun_eq_on_cutpoint_interval sites hsites_lt y hfeas hlo hhi]
      exact cell_val_le_sup'_univariateUpperTerm sites y hlo hhi
    · refine Finset.sup'_le Finset.univ_nonempty (univariateUpperTerm sites y) fun s _ ↦ ?_
      cases s with
      | none =>
          simp only [univariateUpperTerm]
          refine max_le ?_ ?_
          · let xL : Set.Icc (-1 : ℝ) 1 := ⟨-1, ⟨le_rfl, by norm_num⟩⟩
            have hlo : cutpoint sites y (0 : Fin M).1 ≤ (xL : ℝ) := by
              simp [xL, cutpoint_zero]
            have hhi : (xL : ℝ) ≤ cutpoint sites y ((0 : Fin M).1 + 1) := by
              have h0 : (-1 : ℝ) ≤ cutpoint sites y 0 := cutpoint_zero sites y |>.ge
              exact h0.trans (cutpoint_mono sites hsites_lt y hfeas (Nat.zero_le 1) (NeZero.pos M))
            have huL : u xL = y 0 + |(xL : ℝ) - (sites 0 : ℝ)| :=
              upperBoundFun_eq_on_cutpoint_interval sites hsites_lt y hfeas hlo hhi
            have habsL : |(xL : ℝ) - (sites 0 : ℝ)| = (sites 0 : ℝ) + 1 := by
              have hlt : -1 < (sites 0 : ℝ) := (hsites_int 0).1
              rw [abs_of_nonpos (by simp [xL]; linarith)]
              simp only [xL]
              ring
            rw [habsL] at huL
            linarith [BoundedFun.le_maxVal u xL]
          · let mR : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩
            let xR : Set.Icc (-1 : ℝ) 1 := ⟨1, ⟨by norm_num, le_rfl⟩⟩
            have hlo : cutpoint sites y mR.1 ≤ (xR : ℝ) :=
              (cutpoint_mem_Icc sites hsites_lt y hfeas mR.2.le).2
            have hhi : (xR : ℝ) ≤ cutpoint sites y (mR.1 + 1) := by
              have hge : M ≤ mR.1 + 1 := by
                have hM := NeZero.pos M
                simp only [mR]
                omega
              exact (cutpoint_of_ge sites y hge).ge
            have huR : u xR = y mR + |(xR : ℝ) - (sites mR : ℝ)| :=
              upperBoundFun_eq_on_cutpoint_interval sites hsites_lt y hfeas hlo hhi
            have habsR : |(xR : ℝ) - (sites mR : ℝ)| = 1 - (sites mR : ℝ) := by
              have hlt : (sites mR : ℝ) < 1 := (hsites_int mR).2
              exact abs_of_nonneg (by simp [xR]; linarith)
            rw [habsR] at huR
            linarith [BoundedFun.le_maxVal u xR]
      | some k =>
          let m0 : Fin M := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩
          let m1 : Fin M := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩
          let xk : Set.Icc (-1 : ℝ) 1 :=
            ⟨cutpoint sites y (k.1 + 1),
              cutpoint_mem_Icc sites hsites_lt y hfeas (Nat.add_le_of_le_sub (NeZero.pos M) k.2.le)⟩
          have hlo : cutpoint sites y m0.1 ≤ (xk : ℝ) :=
            cutpoint_mono sites hsites_lt y hfeas (Nat.le_succ k.1)
              (Nat.add_le_of_le_sub (NeZero.pos M) k.2.le)
          have hhi : (xk : ℝ) ≤ cutpoint sites y (m0.1 + 1) := le_rfl
          have huk : u xk = y m0 + |(xk : ℝ) - (sites m0 : ℝ)| :=
            upperBoundFun_eq_on_cutpoint_interval sites hsites_lt y hfeas hlo hhi
          have hsite_le : (sites m0 : ℝ) ≤ (xk : ℝ) :=
            site_le_cutpoint_succ sites hsites_lt y hfeas m0
          rw [abs_of_nonneg (sub_nonneg.mpr hsite_le)] at huk
          have hcut_val : (xk : ℝ) = ((sites m0 : ℝ) + (sites m1 : ℝ) - y m0 + y m1) / 2 := by
            simp only [xk]
            exact cutpoint_interior sites y (Nat.succ_pos k.1) (Nat.add_lt_of_lt_sub k.2)
          have halg : y m0 + (((sites m0 : ℝ) + (sites m1 : ℝ) - y m0 + y m1) / 2 -
              (sites m0 : ℝ)) = univariateUpperTerm sites y (some k) := by
            simp only [univariateUpperTerm, m0, m1]
            ring
          exact (huk.trans (hcut_val ▸ halg)) ▸ BoundedFun.le_maxVal u xk
  have hpt_def : localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y =
      (1 / 2 : ℝ) *
        (BoundedFun.maxVal (lowerBoundedFun sites zero_lt_one le_rfl 0 y) +
          BoundedFun.maxVal u) := rfl
  rw [hpt_def, hℓ_max, hu_max]
  rfl

/-- Equivalent formulation of `propUnivariate` indexed directly by `m : Fin (M + 1)`, matching
`\max_{m \in [0:M]}` in Proposition 2 (`OR_Max_final.tex`, lines 736–742) with the
corrected boundary terms at `m = 0` and `m = M`. -/
theorem propUnivariate_finSucc {M : ℕ} [NeZero M] (sites : Fin M → Set.Icc (-1 : ℝ) 1)
    (hsites_lt : StrictMono (fun m ↦ (sites m : ℝ)))
    (hsites_int : ∀ m, (sites m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m) :
    localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y =
      (1 / 2 : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty y +
          Finset.univ.sup' Finset.univ_nonempty fun m : Fin (M + 1) ↦
            if m.1 = 0 then y 0 + (sites 0 : ℝ) + 1
            else if hm : m.1 < M then
              ((sites ⟨m.1, hm⟩ : ℝ) - (sites ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩ : ℝ) +
                y ⟨m.1, hm⟩ + y ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩) / 2
            else
              y ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ + 1 -
                (sites ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : ℝ)) := by
  rw [propUnivariate sites hsites_lt hsites_int y hfeas]
  congr 2
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    cases s with
    | none =>
        refine max_le ?_ ?_
        · exact Finset.le_sup' (f := fun m : Fin (M + 1) ↦
              if m.1 = 0 then y 0 + (sites 0 : ℝ) + 1
              else if hm : m.1 < M then
                ((sites ⟨m.1, hm⟩ : ℝ) - (sites ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩ : ℝ) +
                  y ⟨m.1, hm⟩ + y ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩) / 2
              else
                y ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ + 1 -
                  (sites ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : ℝ))
            (Finset.mem_univ (0 : Fin (M + 1)))
        · have hM_ne : M ≠ 0 := NeZero.ne M
          have hmem := Finset.le_sup' (f := fun m : Fin (M + 1) ↦
              if m.1 = 0 then y 0 + (sites 0 : ℝ) + 1
              else if hm : m.1 < M then
                ((sites ⟨m.1, hm⟩ : ℝ) - (sites ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩ : ℝ) +
                  y ⟨m.1, hm⟩ + y ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩) / 2
              else
                y ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ + 1 -
                  (sites ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : ℝ))
            (Finset.mem_univ (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)))
          refine le_trans ?_ hmem
          simp [hM_ne]
    | some k =>
        let m : Fin (M + 1) :=
          ⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1))⟩
        have hm0 : m.1 ≠ 0 := Nat.succ_ne_zero k.1
        have hmM : m.1 < M := Nat.add_lt_of_lt_sub k.2
        have hmem := Finset.le_sup' (f := fun m : Fin (M + 1) ↦
            if m.1 = 0 then y 0 + (sites 0 : ℝ) + 1
            else if hm : m.1 < M then
              ((sites ⟨m.1, hm⟩ : ℝ) - (sites ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩ : ℝ) +
                y ⟨m.1, hm⟩ + y ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩) / 2
            else
              y ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ + 1 -
                (sites ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : ℝ))
          (Finset.mem_univ m)
        refine le_trans ?_ hmem
        simp [m, hmM]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_
    by_cases hm0 : m.1 = 0
    · simp only [hm0, ↓reduceIte]
      have hnone := Finset.le_sup' (f := univariateUpperTerm sites y)
        (Finset.mem_univ (none : Option (Fin (M - 1))))
      exact (le_max_left _ _).trans hnone
    · by_cases hmM : m.1 < M
      · simp only [hm0, ↓reduceIte, dite_eq_left, hmM]
        have hmpos : 0 < m.1 := Nat.pos_of_ne_zero hm0
        let k : Fin (M - 1) := ⟨m.1 - 1, Nat.sub_lt_sub_right hmpos hmM⟩
        have hsome := Finset.le_sup' (f := univariateUpperTerm sites y)
          (Finset.mem_univ (some k))
        have hidx1 : (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : Fin M) = ⟨m.1, hmM⟩ := by
          ext
          exact Nat.sub_add_cancel hmpos
        have hidx0 : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le M 1)⟩ : Fin M) =
          ⟨m.1 - 1, Nat.sub_lt_of_lt hmM⟩ := rfl
        have heq : ((sites ⟨m.1, hmM⟩ : ℝ) - (sites ⟨m.1 - 1, Nat.sub_lt_of_lt hmM⟩ : ℝ) +
            y ⟨m.1, hmM⟩ + y ⟨m.1 - 1, Nat.sub_lt_of_lt hmM⟩) / 2 =
            univariateUpperTerm sites y (some k) := by
          simp only [univariateUpperTerm, hidx1, hidx0]
        exact heq.le.trans hsome
      · simp only [hm0, ↓reduceIte, dite_eq_right, hmM, not_false_eq_true]
        have hnone := Finset.le_sup' (f := univariateUpperTerm sites y)
          (Finset.mem_univ (none : Option (Fin (M - 1))))
        exact (le_max_right _ _).trans hnone

/-- Concrete one-site counterexample (`M = 1`, `x^{(1)} = 0`, `y_1 = 0`, witnessed by `f₀ = 0`)
showing that the locally optimal recovery point equals `1 / 2`, whereas the uncorrected formula in
Proposition 2 (`OR_Max_final.tex:736-742`) evaluates to `1 / 4`. -/
theorem propUnivariate_literal_counterexample :
    let sites : Fin 1 → Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨0, by norm_num, by norm_num⟩
    let y : Fin 1 → ℝ := fun _ ↦ 0
    StrictMono (fun m ↦ (sites m : ℝ)) ∧
      (∀ m, (sites m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m) ∧
      localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y = 1 / 2 ∧
      (1 / 2 : ℝ) *
        (y 0 + max (((sites 0 : ℝ) - (-1) + y 0 + 0) / 2)
          ((1 - (sites 0 : ℝ) + 0 + y 0) / 2)) = 1 / 4 := by
  intro sites y
  have hlt : StrictMono (fun m ↦ (sites m : ℝ)) := fun a b hab ↦ by
    exfalso
    exact lt_irrefl a (Subsingleton.elim a b ▸ hab)
  have hint : ∀ m, (sites m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := fun _ ↦ by
    simp [sites]
  have hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m :=
    ⟨0, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one, fun _ ↦ rfl⟩
  have hval : localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y = 1 / 2 := by
    rw [propUnivariate sites hlt hint y hfeas]
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun s : Option (Fin (1 - 1)) ↦
        match s with
        | none =>
            max (y 0 + (sites 0 : ℝ) + 1)
              (y ⟨1 - 1, Nat.sub_lt (NeZero.pos 1) zero_lt_one⟩ + 1 -
                (sites ⟨1 - 1, Nat.sub_lt (NeZero.pos 1) zero_lt_one⟩ : ℝ))
        | some k =>
            ((sites ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : ℝ) -
              (sites ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le 1 1)⟩ : ℝ) +
              y ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ +
              y ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le 1 1)⟩) / 2) = 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun s _ ↦ ?_
        cases s with
        | none =>
            simp only [sites, y]
            norm_num
        | some k => exact Fin.elim0 k
      · have hmem := Finset.le_sup' (f := fun s : Option (Fin (1 - 1)) ↦
            match s with
            | none =>
                max (y 0 + (sites 0 : ℝ) + 1)
                  (y ⟨1 - 1, Nat.sub_lt (NeZero.pos 1) zero_lt_one⟩ + 1 -
                    (sites ⟨1 - 1, Nat.sub_lt (NeZero.pos 1) zero_lt_one⟩ : ℝ))
            | some k =>
                ((sites ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ : ℝ) -
                  (sites ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le 1 1)⟩ : ℝ) +
                  y ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ +
                  y ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le 1 1)⟩) / 2)
          (Finset.mem_univ (none : Option (Fin (1 - 1))))
        refine le_trans ?_ hmem
        simp only [sites, y]
        norm_num
    have h1 : Finset.univ.sup' Finset.univ_nonempty y = 0 := by
      simp [y]
    calc
      (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty y + _) = (1 / 2 : ℝ) * (0 + 1) := by
        rw [h1]
        congr 2
      _ = 1 / 2 := by norm_num
  refine ⟨hlt, hint, hfeas, hval, ?_⟩
  simp only [sites, y]
  norm_num

end UnivariateRecovery

section JointNonDegeneracyWitnesses

/-- Non-degenerate joint-hypothesis witness inhabiting `propUnivariate` with `M = 2`,
`sites = ![-1/2, 1/3]`, `y = ![-1/4, 1/6]`, and `f₀(x) = x / 2`. -/
theorem propUnivariate_witness :
    let sites : Fin 2 → Set.Icc (-1 : ℝ) 1 :=
      ![⟨-1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩]
    let y : Fin 2 → ℝ := ![-1 / 4, 1 / 6]
    StrictMono (fun m ↦ (sites m : ℝ)) ∧
      (∀ m, (sites m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m) ∧
      localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y = 1 / 2 := by
  intro sites y
  have hlt : StrictMono (fun m ↦ (sites m : ℝ)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [sites]
    norm_num
  have hint : ∀ m, (sites m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro m
    fin_cases m <;> simp [sites] <;> norm_num
  have hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, LipschitzWith 1 f₀ ∧ ∀ m, f₀ (sites m) = y m := by
    refine ⟨fun x ↦ (x : ℝ) / 2, ?_, fun m ↦ ?_⟩
    · intro x x'
      simp only [ENNReal.coe_one, one_mul, edist_dist, Subtype.dist_eq, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have habs : |(x : ℝ) / 2 - (x' : ℝ) / 2| = |(x : ℝ) - (x' : ℝ)| / 2 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      linarith [abs_nonneg ((x : ℝ) - (x' : ℝ))]
    · fin_cases m <;> (simp [sites, y]; norm_num)
  have hval : localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y = 1 / 2 := by
    rw [propUnivariate_finSucc sites hlt hint y hfeas]
    have hy_sup : Finset.univ.sup' Finset.univ_nonempty y = 1 / 6 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty y fun m _ ↦ ?_
        fin_cases m
        · simp [y]
          norm_num
        · simp [y]
      · exact (by simp [y] : (1 / 6 : ℝ) ≤ y 1).trans
          (Finset.le_sup' y (Finset.mem_univ 1))
    have hu_sup : (Finset.univ.sup' Finset.univ_nonempty fun m : Fin (2 + 1) ↦
        if m.1 = 0 then y 0 + (sites 0 : ℝ) + 1
        else if hm : m.1 < 2 then
          ((sites ⟨m.1, hm⟩ : ℝ) - (sites ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩ : ℝ) +
            y ⟨m.1, hm⟩ + y ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩) / 2
        else
          y ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ + 1 -
            (sites ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ : ℝ)) = 5 / 6 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_
        fin_cases m <;> (simp [sites, y]; norm_num)
      · have hmem := Finset.le_sup' (f := fun m : Fin (2 + 1) ↦
            if m.1 = 0 then y 0 + (sites 0 : ℝ) + 1
            else if hm : m.1 < 2 then
              ((sites ⟨m.1, hm⟩ : ℝ) - (sites ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩ : ℝ) +
                y ⟨m.1, hm⟩ + y ⟨m.1 - 1, Nat.sub_lt_of_lt hm⟩) / 2
            else
              y ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ + 1 -
                (sites ⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ : ℝ))
          (Finset.mem_univ (2 : Fin (2 + 1)))
        refine le_trans ?_ hmem
        simp [sites, y]
        norm_num
    rw [hy_sup, hu_sup]
    norm_num
  exact ⟨hlt, hint, hfeas, hval⟩

end JointNonDegeneracyWitnesses

end Papers.arxiv_2509_25209
