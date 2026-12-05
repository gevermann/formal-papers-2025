module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_04711.SubproblemBFGS

/-!
# Section 4.2: Quasi-Newton Method (Algorithm 1), Well-Definedness, and Armijo Descent

This module formalizes Section 4.2 (`Revision_Paper.tex`, lines 701–943) of `arXiv:2501.04711`:

1. **Nonstationarity & stationarity equivalences (Theorem 4.3, Remark 4.2,
   `Revision_Paper.tex:771-822`)**: three-way equivalence between `(i) ¬ IsStationarySOP`,
   `(ii) Φ(xBar) < 0`, and `(iii) uBar ≠ 0`, plus the strict cone-interior descent property
   `fderiv_mem_neg_interior_of_eq_phiFunc`.
2. **Armijo step-length existence and set-order descent (Proposition 4.5,
   `Revision_Paper.tex:893-942`)**: `IsArmijoStep`, existence of a threshold `tTilde > 0`
   satisfying both `(13)` (`ConeLe`) and `(14)` (`F(xBar + t uBar) ≼^l M_t ≺^l F(xBar)`), and
   attainment of the maximal backtracking step length `t_k = max {ν^q : Armijo holds}` in Step 6.
3. **Algorithm 1, `p = 1` reduction, and boundedness of `u_k` (`\label{algo1}`, Remark 4.1,
   Theorem 4.4, `Revision_Paper.tex:702-766, 828-858`)**: `QuasiNewtonRun`,
   single-step execution with precision stopping `‖u_k‖ < ε` (`quasiNewtonStep`), Remark 4.1
   (`partitionSet_unique_of_p_eq_one` / `phiFunc_eq_of_p_eq_one`), and Theorem 4.4
   (`isBounded_u_of_tendsto_of_unif_coercive` & `isBounded_u_of_tendsto_continuous_B`).
-/

@[expose] public section

open Filter Topology Matrix
open scoped Pointwise NNReal

namespace Papers.arxiv_2501_04711

/-! ### Theorem 4.3 & Remark 4.2: Characterization of Nonstationary and Stationary Points -/

section CriticalPointCharacterization

variable {n m p : ℕ} [NeZero m] [NeZero p]

/-- **Theorem 4.3 (`\label{critical}`, `Revision_Paper.tex:771-818`)**:
Let `(aBar, uBar) ∈ P_{xBar} × ℝ^n` satisfy `Φ(xBar) = ξ_{xBar}(aBar, uBar)`. Then the following
three conditions are pairwise equivalent:
- `(i)` `xBar` is a nonstationary point of `(SOP)` (`¬ IsStationarySOP F K xBar`),
- `(ii)` `Φ(xBar) < 0`,
- `(iii)` `uBar ≠ 0`. -/
theorem nonstationary_iff_phi_lt_zero_and_u_ne_zero {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {xBar : EuclidVec n} {aBar : List (Fin p)} (haBar : aBar ∈ partitionSet F K xBar)
    {uBar : EuclidVec n} (heq : phiFunc F K e B xBar = xiFunc F K e B xBar aBar uBar) :
    (¬ IsStationarySOP F K xBar ↔ phiFunc F K e B xBar < 0) ∧
      (phiFunc F K e B xBar < 0 ↔ uBar ≠ 0) ∧
      (uBar ≠ 0 ↔ ¬ IsStationarySOP F K xBar) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have h12 : ¬ IsStationarySOP F K xBar → phiFunc F K e B xBar < 0 := by
    intro hnonstat
    rw [isStationarySOP_iff_gerstewitz hK he] at hnonstat
    push Not at hnonstat
    obtain ⟨aTilde, haTilde, uTilde, hlt_all⟩ := hnonstat
    have ha_ne : aTilde ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet haTilde
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK xBar).ne hlen
    have hlt_mem : ∀ i ∈ aTilde, K.gerstewitz e (fderiv ℝ (F.f i) xBar uTilde) < 0 := by
      intro i hi
      rw [List.mem_iff_get] at hi
      obtain ⟨j, rfl⟩ := hi
      exact hlt_all j
    classical
    let M₁ : ℝ := aTilde.toFinset.sup' (toFinset_nonempty_of_ne_nil ha_ne)
      (fun i ↦ K.gerstewitz e (fderiv ℝ (F.f i) xBar uTilde))
    have hM₁ : M₁ < 0 := by
      rw [Finset.sup'_lt_iff]
      intro i hi
      exact hlt_mem i (List.mem_toFinset.mp hi)
    let M₂ : ℝ := aTilde.toFinset.sup' (toFinset_nonempty_of_ne_nil ha_ne)
      (fun i ↦ K.gerstewitz e (quadEval (B i) uTilde))
    let t : ℝ := -M₁ / (|M₂| + 1)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hM₁) (by positivity)
    have hxi_lt : xiFunc F K e B xBar aTilde (t • uTilde) < 0 := by
      rw [xiFunc_lt_iff ha_ne]
      intro i hi
      have hsub : K.gerstewitz e
          (fderiv ℝ (F.f i) xBar (t • uTilde) + (2⁻¹ : ℝ) • quadEval (B i) (t • uTilde)) ≤
          t * M₁ + t ^ 2 / 2 * |M₂| := by
        rw [map_smul, quadEval_smul, smul_smul]
        have hadd := ProperCone.gerstewitz_add_le htop he
          (t • fderiv ℝ (F.f i) xBar uTilde) ((2⁻¹ * t ^ 2) • quadEval (B i) uTilde)
        have h2t_nn : 0 ≤ 2⁻¹ * t ^ 2 := by positivity
        rw [ProperCone.gerstewitz_smul_of_nonneg htop he ht_pos.le,
          ProperCone.gerstewitz_smul_of_nonneg htop he h2t_nn] at hadd
        have hi_fin : i ∈ aTilde.toFinset := List.mem_toFinset.mpr hi
        have hle₁ : K.gerstewitz e (fderiv ℝ (F.f i) xBar uTilde) ≤ M₁ :=
          Finset.le_sup' (fun j ↦ K.gerstewitz e (fderiv ℝ (F.f j) xBar uTilde)) hi_fin
        have hle₂ : K.gerstewitz e (quadEval (B i) uTilde) ≤ |M₂| :=
          (Finset.le_sup' (fun j ↦ K.gerstewitz e (quadEval (B j) uTilde)) hi_fin).trans
            (le_abs_self M₂)
        nlinarith [sq_nonneg t]
      have hstrict : t * M₁ + t ^ 2 / 2 * |M₂| < 0 := by
        have ht_bound : t * |M₂| < -M₁ := by
          dsimp [t]
          have hden : 0 < |M₂| + 1 := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith [abs_nonneg M₂]
        have hmul := mul_lt_mul_of_pos_left ht_bound ht_pos
        nlinarith [abs_nonneg M₂, sq_nonneg t]
      exact hsub.trans_lt hstrict
    exact (phiFunc_le_xiFunc hK he hB haTilde (t • uTilde)).trans_lt hxi_lt
  have h23 : phiFunc F K e B xBar < 0 → uBar ≠ 0 := by
    rintro hlt rfl
    rw [heq, xiFunc_zero hK he] at hlt
    exact lt_irrefl 0 hlt
  have h31 : uBar ≠ 0 → ¬ IsStationarySOP F K xBar := by
    intro hu_ne hstat
    exact hu_ne
      ((phiFunc_eq_zero_and_u_eq_zero_of_isStationarySOP hK he hB hstat).2 aBar haBar uBar
        heq.symm)
  exact ⟨⟨h12, fun hlt ↦ h31 (h23 hlt)⟩,
    ⟨h23, fun hu_ne ↦ h12 (h31 hu_ne)⟩,
    ⟨h31, fun hns ↦ h23 (h12 hns)⟩⟩

/-- **Remark 4.2 (`Revision_Paper.tex:820-822`)**:
`xBar` is a stationary point of `(SOP)` if and only if `Φ(xBar) = 0`, and if and only if
`uBar = 0` for any `(aBar, uBar) ∈ P_{xBar} × ℝ^n` attaining `Φ(xBar)`. -/
theorem isStationarySOP_iff_phi_eq_zero_and_u_eq_zero {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {xBar : EuclidVec n} {aBar : List (Fin p)} (haBar : aBar ∈ partitionSet F K xBar)
    {uBar : EuclidVec n} (heq : phiFunc F K e B xBar = xiFunc F K e B xBar aBar uBar) :
    (IsStationarySOP F K xBar ↔ phiFunc F K e B xBar = 0) ∧
      (IsStationarySOP F K xBar ↔ uBar = 0) := by
  have hequiv := nonstationary_iff_phi_lt_zero_and_u_ne_zero hK he hB haBar heq
  refine ⟨⟨fun hs ↦ (phiFunc_eq_zero_and_u_eq_zero_of_isStationarySOP hK he hB hs).1,
    fun h0 ↦ ?_⟩,
    ⟨fun hs ↦ (phiFunc_eq_zero_and_u_eq_zero_of_isStationarySOP hK he hB hs).2
      aBar haBar uBar heq.symm,
    fun hu0 ↦ ?_⟩⟩
  · by_contra hns
    exact (hequiv.1.mp hns).ne h0
  · by_contra hns
    exact (hequiv.2.2.mpr hns) hu0

/-- Strict cone-interior descent property (`\eqref{armijo_4}`, `Revision_Paper.tex:917-924`):
if `xBar` is nonstationary and `Φ(xBar) = ξ_{xBar}(aBar, uBar)`, then for every `i ∈ aBar`,
`G_e(Df^i(xBar)[uBar]) < 0` and `Df^i(xBar)[uBar] ∈ -interior K`. -/
theorem fderiv_mem_neg_interior_of_eq_phiFunc {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {xBar : EuclidVec n} (hns : ¬ IsStationarySOP F K xBar)
    {aBar : List (Fin p)} (haBar : aBar ∈ partitionSet F K xBar)
    {uBar : EuclidVec n} (heq : phiFunc F K e B xBar = xiFunc F K e B xBar aBar uBar)
    {i : Fin p} (hi : i ∈ aBar) :
    K.gerstewitz e (fderiv ℝ (F.f i) xBar uBar) < 0 ∧
      fderiv ℝ (F.f i) xBar uBar ∈ -interior (K : Set (EuclidVec m)) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have hphi_lt : phiFunc F K e B xBar < 0 :=
    (nonstationary_iff_phi_lt_zero_and_u_ne_zero hK he hB haBar heq).1.mp hns
  have hval_lt :
      K.gerstewitz e (fderiv ℝ (F.f i) xBar uBar + (2⁻¹ : ℝ) • quadEval (B i) uBar) < 0 :=
    (le_xiFunc_of_mem (B := B) (x := xBar) hi uBar).trans_lt (heq ▸ hphi_lt)
  obtain ⟨ρ, hρ, hcoerc⟩ := (hB i).2
  have hmono : K.gerstewitz e (fderiv ℝ (F.f i) xBar uBar) + ρ / 2 * ‖uBar‖ ^ 2 ≤
      K.gerstewitz e (fderiv ℝ (F.f i) xBar uBar + (2⁻¹ : ℝ) • quadEval (B i) uBar) := by
    rw [← ProperCone.gerstewitz_add_smul htop he]
    refine ProperCone.gerstewitz_mono htop he ?_
    have hc := K.smul_mem (hcoerc uBar) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rwa [show (fderiv ℝ (F.f i) xBar uBar + (2⁻¹ : ℝ) • quadEval (B i) uBar) -
        (fderiv ℝ (F.f i) xBar uBar + (ρ / 2 * ‖uBar‖ ^ 2) • e) =
        (2⁻¹ : ℝ) • (quadEval (B i) uBar - (ρ * ‖uBar‖ ^ 2) • e) by module]
  have hlt : K.gerstewitz e (fderiv ℝ (F.f i) xBar uBar) < 0 := by
    nlinarith [sq_nonneg ‖uBar‖]
  refine ⟨hlt, ?_⟩
  rw [Set.mem_neg, ← zero_sub, ← zero_smul ℝ e, ← ProperCone.gerstewitz_lt_iff htop he]
  exact hlt

end CriticalPointCharacterization

/-! ### Proposition 4.5: Existence of Armijo Step Length and Set-Order Descent -/

section ArmijoStepLength

variable {n m p : ℕ} [NeZero m] [NeZero p]

/-- **Armijo condition (`\eqref{armijo_1}`, Step 6 of Algorithm 1,
`Revision_Paper.tex:732, 896`)**:
`f^{a_j}(x + t u) ≼_K f^{a_j}(x) + β t Df^{a_j}(x)[u]` for every `a_j ∈ a`. -/
def IsArmijoStep (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (β : ℝ) (x : EuclidVec n) (a : List (Fin p)) (u : EuclidVec n) (t : ℝ) : Prop :=
  ∀ i ∈ a, ConeLe K (F.f i (x + t • u)) (F.f i x + (β * t) • fderiv ℝ (F.f i) x u)

/-- **Proposition 4.5 (`\label{armijo}`, `Revision_Paper.tex:893-942`)**:
If `β ∈ (0, 1)`, `xBar` is nonstationary, and `(aBar, uBar) ∈ P_{xBar} × ℝ^n` satisfies
`Φ(xBar) = ξ_{xBar}(aBar, uBar)`, then there exists `tTilde > 0` such that for all
`t ∈ (0, tTilde]`:
1. `(13)`: `IsArmijoStep F K β xBar aBar uBar t` holds, and
2. `(14)`: `F(xBar + t uBar) ≼^l {f^{aBar_j}(xBar) + β t Df^{aBar_j}(xBar)[uBar]} ≺^l F(xBar)`
   (hence `F(xBar + t uBar) ≺^l F(xBar)`). -/
theorem exists_armijo_step_and_setLower_descent {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {xBar : EuclidVec n} (hns : ¬ IsStationarySOP F K xBar)
    {aBar : List (Fin p)} (haBar : aBar ∈ partitionSet F K xBar)
    {uBar : EuclidVec n} (heq : phiFunc F K e B xBar = xiFunc F K e B xBar aBar uBar) :
    ∃ tTilde > 0, ∀ t ∈ Set.Ioc (0 : ℝ) tTilde,
      IsArmijoStep F K β xBar aBar uBar t ∧
      LowerSetLe K (F.eval (xBar + t • uBar))
        ((fun i : Fin p ↦ F.f i xBar + (β * t) • fderiv ℝ (F.f i) xBar uBar) ''
          {i : Fin p | i ∈ aBar}) ∧
      LowerSetLt K
        ((fun i : Fin p ↦ F.f i xBar + (β * t) • fderiv ℝ (F.f i) xBar uBar) ''
          {i : Fin p | i ∈ aBar})
        (F.eval xBar) := by
  classical
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
  have hev_i : ∀ i ∈ aBar.toFinset, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ConeLe K (F.f i (xBar + t • uBar)) (F.f i xBar + (β * t) • fderiv ℝ (F.f i) xBar uBar) := by
    intro i hi_fin
    have hi : i ∈ aBar := List.mem_toFinset.mp hi_fin
    have hint_neg :=
      (fderiv_mem_neg_interior_of_eq_phiFunc hK he hB hns haBar heq hi).2
    rw [Set.mem_neg] at hint_neg
    have hscaled_int : (1 - β) • (-fderiv ℝ (F.f i) xBar uBar) ∈
        interior (K : Set (EuclidVec m)) := by
      have hsub : (1 - β) • (K : Set (EuclidVec m)) ⊆ (K : Set (EuclidVec m)) := by
        rintro _ ⟨y, hy, rfl⟩
        exact K.smul_mem hy h1mβ.le
      exact interior_mono hsub
        (by rw [interior_smul₀ h1mβ.ne']; exact Set.smul_mem_smul_set hint_neg)
    have hslope : Tendsto
        (fun t : ℝ ↦ β • fderiv ℝ (F.f i) xBar uBar -
          t⁻¹ • (F.f i (xBar + t • uBar) - F.f i xBar))
        (𝓝[>] 0) (𝓝 ((1 - β) • (-fderiv ℝ (F.f i) xBar uBar))) := by
      have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ • (F.f i (xBar + t • uBar) - F.f i xBar))
          (𝓝[>] 0) (𝓝 (fderiv ℝ (F.f i) xBar uBar)) :=
        tendsto_pos_slope_fderiv (F.differentiable i xBar) uBar
      have h1 := (tendsto_const_nhds (x := β • fderiv ℝ (F.f i) xBar uBar)).sub h0
      have heq_lim : β • fderiv ℝ (F.f i) xBar uBar - fderiv ℝ (F.f i) xBar uBar =
          (1 - β) • (-fderiv ℝ (F.f i) xBar uBar) := by module
      rwa [heq_lim] at h1
    filter_upwards [hslope.eventually (isOpen_interior.mem_nhds hscaled_int),
      self_mem_nhdsWithin] with t ht htpos
    have ht_pos : (0 : ℝ) < t := htpos
    have hk : t • (β • fderiv ℝ (F.f i) xBar uBar -
        t⁻¹ • (F.f i (xBar + t • uBar) - F.f i xBar)) ∈ K :=
      K.smul_mem (interior_subset ht) ht_pos.le
    rw [coneLe_iff]
    rwa [smul_sub, smul_smul, mul_comm t β, smul_inv_smul₀ ht_pos.ne',
      show (β * t) • fderiv ℝ (F.f i) xBar uBar - (F.f i (xBar + t • uBar) - F.f i xBar) =
        (F.f i xBar + (β * t) • fderiv ℝ (F.f i) xBar uBar) - F.f i (xBar + t • uBar) by
          module] at hk
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, IsArmijoStep F K β xBar aBar uBar t := by
    have h := (Finset.eventually_all _).mpr hev_i
    filter_upwards [h] with t ht i hi
    exact ht i (List.mem_toFinset.mpr hi)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_all
  obtain ⟨δ, hδ, hball⟩ := hev_all
  let tTilde : ℝ := δ / 2
  have htTilde : 0 < tTilde := half_pos hδ
  refine ⟨tTilde, htTilde, fun t ht ↦ ?_⟩
  have harm : IsArmijoStep F K β xBar aBar uBar t := by
    apply hball
    refine ⟨?_, ht.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    have h2 : t ≤ δ / 2 := ht.2
    linarith [hδ]
  refine ⟨harm, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨F.f i (xBar + t • uBar), ⟨i, rfl⟩, _, harm i hi, add_sub_cancel _ _⟩
  · rintro z hz
    obtain ⟨_, _, _, hsurj⟩ := mem_partitionSet_iff.mp haBar
    obtain ⟨r, hr, hrz⟩ :=
      exists_mem_coneMinSet_coneLe_of_isCompact hK (F.eval_isCompact xBar) hz
    obtain ⟨i, hia, rfl⟩ := hsurj r hr
    have hint_neg := (fderiv_mem_neg_interior_of_eq_phiFunc hK he hB hns haBar heq hia).2
    rw [Set.mem_neg] at hint_neg
    have hbt_pos : 0 < β * t := mul_pos hβ.1 ht.1
    have hbt_int : (β * t) • (-fderiv ℝ (F.f i) xBar uBar) ∈
        interior (K : Set (EuclidVec m)) := by
      have hsub : (β * t) • (K : Set (EuclidVec m)) ⊆ (K : Set (EuclidVec m)) := by
        rintro _ ⟨y, hy, rfl⟩
        exact K.smul_mem hy hbt_pos.le
      exact interior_mono hsub
        (by rw [interior_smul₀ hbt_pos.ne']; exact Set.smul_mem_smul_set hint_neg)
    have hsum_int := add_mem_interior_cone hbt_int hrz
    refine ⟨F.f i xBar + (β * t) • fderiv ℝ (F.f i) xBar uBar, ⟨i, hia, rfl⟩,
      (β * t) • (-fderiv ℝ (F.f i) xBar uBar) + (z - F.f i xBar), hsum_int, ?_⟩
    module

/-- **Well-definedness of Step 6 of Algorithm 1 (`Revision_Paper.tex:730-733, 760-765`)**:
For `β, ν ∈ (0, 1)` at any nonstationary point `xBar`, there exists a smallest nonnegative integer
`q_min` such that `ν ^ q_min` satisfies the Armijo condition, and `t_k = ν ^ q_min` is the
maximum of `{ν^q : q ∈ ℕ, IsArmijoStep ... (ν^q)}`. -/
theorem exists_isLeast_armijo_exponent {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {β ν : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {xBar : EuclidVec n} (hns : ¬ IsStationarySOP F K xBar)
    {aBar : List (Fin p)} (haBar : aBar ∈ partitionSet F K xBar)
    {uBar : EuclidVec n} (heq : phiFunc F K e B xBar = xiFunc F K e B xBar aBar uBar) :
    ∃ q_min : ℕ,
      IsLeast {q : ℕ | IsArmijoStep F K β xBar aBar uBar (ν ^ q)} q_min ∧
      IsGreatest
        ((fun q : ℕ ↦ ν ^ q) '' {q : ℕ | IsArmijoStep F K β xBar aBar uBar (ν ^ q)})
        (ν ^ q_min) := by
  classical
  obtain ⟨tTilde, htTilde, harm⟩ :=
    exists_armijo_step_and_setLower_descent hK he hB hβ hns haBar heq
  have htend : Tendsto (fun q : ℕ ↦ ν ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hν.1.le hν.2
  obtain ⟨q₀, hq₀⟩ := (htend.eventually (gt_mem_nhds htTilde)).exists
  have hne : ∃ q : ℕ, IsArmijoStep F K β xBar aBar uBar (ν ^ q) :=
    ⟨q₀, (harm (ν ^ q₀) ⟨pow_pos hν.1 q₀, hq₀.le⟩).1⟩
  let q_min : ℕ := Nat.find hne
  have hleast : IsLeast {q : ℕ | IsArmijoStep F K β xBar aBar uBar (ν ^ q)} q_min :=
    ⟨Nat.find_spec hne, fun q hq ↦ Nat.find_min' hne hq⟩
  refine ⟨q_min, hleast, ⟨⟨q_min, hleast.1, rfl⟩, ?_⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  exact pow_le_pow_of_le_one hν.1.le hν.2.le (hleast.2 hq)

end ArmijoStepLength

/-! ### Algorithm 1, Remark 4.1 (`p = 1`), and Theorem 4.4 (`u_k` Boundedness) -/

section AlgorithmAndBoundedness

variable {n m p : ℕ}

/-- **Algorithm 1 (`\label{algo1}`, `Revision_Paper.tex:702-743`)**:
Infinite non-terminating trajectory generated by the Quasi-Newton Method for `(SOP)` with Armijo
line-search parameters `β, ν ∈ (0, 1)`. -/
structure QuasiNewtonRun (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (e : EuclidVec m) (β ν : ℝ) where
  /-- Sequence of iterates `x_k ∈ ℝ^n`. -/
  x : ℕ → EuclidVec n
  /-- Sequence of `K`-positive definite Hessian approximations `B^i(x_k)`. -/
  B : ℕ → Fin p → HessianApprox n m
  /-- Selected partition tuple `a^k ∈ P_{x_k}` at iteration `k` (Steps 3–4). -/
  a : ℕ → List (Fin p)
  /-- Quasi-Newton descent direction `u_k ∈ ℝ^n` at iteration `k` (Step 4). -/
  u : ℕ → EuclidVec n
  /-- Smallest Armijo backtracking exponent `q_k ∈ ℕ` with `t_k = ν^{q_k}` (Step 6). -/
  q : ℕ → ℕ
  /-- Step 3: `a^k ∈ P_{x_k}`. -/
  a_mem : ∀ k, a k ∈ partitionSet F K (x k)
  /-- Step 4: `(a^k, u_k) ∈ argmin_{(a, u) ∈ P_{x_k} × ℝ^n} ξ_{x_k}(a, u)`. -/
  eq_phi : ∀ k, xiFunc F K e (B k) (x k) (a k) (u k) = phiFunc F K e (B k) (x k)
  /-- Step 5: non-termination (`u_k ≠ 0` at every iteration `k`). -/
  u_ne_zero : ∀ k, u k ≠ 0
  /-- Step 6: `q_k` is the smallest nonnegative integer satisfying the Armijo condition. -/
  isLeast_q : ∀ k, IsLeast {q' : ℕ | IsArmijoStep F K β (x k) (a k) (u k) (ν ^ q')} (q k)
  /-- Step 7: iterate update `x_{k+1} = x_k + t_k u_k` with `t_k = ν^{q_k}`. -/
  x_succ : ∀ k, x (k + 1) = x k + (ν ^ q k) • u k
  /-- Steps 2 & 7: every `B^i(x_k)` is `K`-positive definite. -/
  posDef_B : ∀ k i, IsKPosDef K e (B k i)

/-- Step length `t_k = ν^{q_k}` of `QuasiNewtonRun` at iteration `k` (`Revision_Paper.tex:731`). -/
def QuasiNewtonRun.stepLength {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} {β ν : ℝ} (run : QuasiNewtonRun F K e β ν) (k : ℕ) : ℝ :=
  ν ^ run.q k

theorem QuasiNewtonRun.stepLength_def {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} {β ν : ℝ} (run : QuasiNewtonRun F K e β ν) (k : ℕ) :
    run.stepLength k = ν ^ run.q k := rfl

theorem QuasiNewtonRun.stepLength_pos {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} {β ν : ℝ} (run : QuasiNewtonRun F K e β ν) (hν : 0 < ν) (k : ℕ) :
    0 < run.stepLength k :=
  pow_pos hν (run.q k)

theorem QuasiNewtonRun.stepLength_le_one {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} {e : EuclidVec m} {β ν : ℝ}
    (run : QuasiNewtonRun F K e β ν) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (k : ℕ) :
    run.stepLength k ≤ 1 :=
  pow_le_one₀ hν0 hν1

theorem QuasiNewtonRun.not_isStationarySOP [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (run : QuasiNewtonRun F K e β ν) (k : ℕ) :
    ¬ IsStationarySOP F K (run.x k) :=
  (nonstationary_iff_phi_lt_zero_and_u_ne_zero hK he (run.posDef_B k) (run.a_mem k)
    (run.eq_phi k).symm).2.2.mp (run.u_ne_zero k)

theorem QuasiNewtonRun.phiFunc_lt_zero [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (run : QuasiNewtonRun F K e β ν) (k : ℕ) :
    phiFunc F K e (run.B k) (run.x k) < 0 :=
  (nonstationary_iff_phi_lt_zero_and_u_ne_zero hK he (run.posDef_B k) (run.a_mem k)
    (run.eq_phi k).symm).2.1.mpr (run.u_ne_zero k)

/-- Single-step execution of Algorithm 1 with precision stopping threshold `ε > 0`
(Steps 3–7, `Revision_Paper.tex:711-741`): returns `Sum.inl x_k` upon termination (`‖u_k‖ < ε`)
and `Sum.inr (x_{k+1}, B_{k+1})` otherwise, updating `B^i` via `vecBfgsUpdate` whenever the
componentwise curvature condition holds (falling back to `B^i(x_k)` otherwise). -/
noncomputable def quasiNewtonStep [NeZero m] [NeZero p] (F : FiniteSetObj n m p)
    (K : ProperCone ℝ (EuclidVec m)) (hK : K.IsSalient) (e : EuclidVec m)
    (he : e ∈ interior (K : Set (EuclidVec m))) (β ν ε : ℝ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (x_k : EuclidVec n) (B_k : Fin p → HessianApprox n m)
    (hB_k : ∀ i, IsKPosDef K e (B_k i)) :
    EuclidVec n ⊕ (EuclidVec n × (Fin p → HessianApprox n m)) := by
  classical
  let hmin := exists_mem_partitionSet_eq_phiFunc (F := F) hK he hB_k x_k
  let a_k : List (Fin p) := hmin.choose
  let u_k : EuclidVec n := hmin.choose_spec.2.choose
  exact if hstop : ‖u_k‖ < ε then
    Sum.inl x_k
  else if hzero : u_k = 0 then
    Sum.inl x_k
  else
    let ha_k : a_k ∈ partitionSet F K x_k := hmin.choose_spec.1
    let heq_k : phiFunc F K e B_k x_k = xiFunc F K e B_k x_k a_k u_k :=
      hmin.choose_spec.2.choose_spec.1.symm
    let hns : ¬ IsStationarySOP F K x_k :=
      (nonstationary_iff_phi_lt_zero_and_u_ne_zero hK he hB_k ha_k heq_k).2.2.mp hzero
    let hex_q := exists_isLeast_armijo_exponent hK he hB_k hβ hν hns ha_k heq_k
    let t_k : ℝ := ν ^ hex_q.choose
    let x_next : EuclidVec n := x_k + t_k • u_k
    let s_k : EuclidVec n := x_next - x_k
    let B_next : Fin p → HessianApprox n m := fun i l ↦
      let g_l : EuclidVec n → ℝ := fun z ↦ (F.f i z).ofLp l
      let y_il : Fin n → ℝ := fun r ↦
        (fderiv ℝ g_l x_next - fderiv ℝ g_l x_k) (EuclideanSpace.single r 1)
      if 0 < dotProduct y_il s_k.ofLp then
        Optimization.bfgsUpdate (B_k i l) s_k.ofLp y_il
      else B_k i l
    Sum.inr (x_next, B_next)

/-- **Remark 4.1 (`p = 1` reduction, `Revision_Paper.tex:749-755`)**:
For `p = 1` (`F(x) = {f^0(x)}`), `P_x = {[0]}` and Step 4 reduces to minimizing
`u ↦ G_e(Df^0(x_k)[u] + (1/2) uᵀ B^0(x_k) u)` over `u ∈ ℝ^n`. -/
theorem partitionSet_eq_singleton_of_p_eq_one {F : FiniteSetObj n m 1}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient) (x : EuclidVec n) :
    partitionSet F K x = {[0]} ∧
      ∀ (e : EuclidVec m) (B : Fin 1 → HessianApprox n m),
        phiFunc F K e B x =
          sInf (Set.range fun u ↦
            K.gerstewitz e (fderiv ℝ (F.f 0) x u + (2⁻¹ : ℝ) • quadEval (B 0) u)) := by
  classical
  have hmin_set : coneMinSet K (F.eval x) = {F.f 0 x} := by
    have hne := coneMinSet_nonempty_of_isCompact hK (F.eval_isCompact x) (F.eval_nonempty x)
    refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
    · obtain ⟨i, rfl⟩ := hz.1
      rw [Fin.eq_zero i, Set.mem_singleton_iff]
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨i, rfl⟩ := hz.1
      rw [Fin.eq_zero i] at hz
      exact Set.singleton_subset_iff.mpr hz
  have hw1 : minCard F K x = 1 := by
    rw [minCard_def, hmin_set, Set.ncard_singleton]
  have hpart : partitionSet F K x = {[0]} := by
    ext a
    rw [Finset.mem_singleton, mem_partitionSet_iff]
    refine ⟨fun ⟨_, hlen, _, _⟩ ↦ ?_, fun ha ↦ ?_⟩
    · rw [hw1, List.length_eq_one_iff] at hlen
      obtain ⟨i, rfl⟩ := hlen
      rw [Fin.eq_zero i]
    · subst ha
      refine ⟨by simp, by simp [hw1], ?_, ?_⟩
      · intro i hi
        rw [List.mem_singleton] at hi
        subst hi
        rw [mem_activeMinIdx_iff, hmin_set]
        rfl
      · intro r hr
        rw [hmin_set, Set.mem_singleton_iff] at hr
        exact ⟨0, by simp, hr.symm⟩
  refine ⟨hpart, fun e B ↦ ?_⟩
  rw [phiFunc_eq_sInf_of_partitionSet_eq_singleton hpart]
  congr 1

/-- **Theorem 4.4 (`\label{uk_bounded}`, `Revision_Paper.tex:828-858`)**:
Along any convergent iterate sequence `x_k → xBar` generated by Algorithm 1 whose Hessian
approximations `B^i_k` have a uniform lower `K`-coercivity modulus `ρ > 0`, the sequence `{u_k}` of
quasi-Newton descent directions is norm-bounded (`‖u_k‖ ≤ 2 C L / ρ`). -/
theorem isBounded_u_of_tendsto_of_unif_coercive [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (run : QuasiNewtonRun F K e β ν)
    {xBar : EuclidVec n} (hx : Tendsto run.x atTop (𝓝 xBar))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hcoerc : ∀ (k : ℕ) (i : Fin p) (u : EuclidVec n),
      ConeLe K ((ρ * ‖u‖ ^ 2) • e) (quadEval (run.B k i) u)) :
    Bornology.IsBounded (Set.range run.u) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, _, hLip⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  -- Each `k ↦ ‖Df^i(x_k)‖` converges to `‖Df^i(xBar)‖`, hence is bounded.
  have hC_i : ∀ i : Fin p, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ k : ℕ, ‖fderiv ℝ (F.f i) (run.x k)‖ ≤ C_i := by
    intro i
    have ht : Tendsto (fun k ↦ ‖fderiv ℝ (F.f i) (run.x k)‖) atTop
        (𝓝 ‖fderiv ℝ (F.f i) xBar‖) :=
      (F.continuous_fderiv i).norm.continuousAt.tendsto.comp hx
    obtain ⟨M_i, hM_i⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
    refine ⟨max 0 M_i, le_max_left _ _, fun k ↦ ?_⟩
    have h1 := hM_i ‖fderiv ℝ (F.f i) (run.x k)‖ ⟨k, rfl⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right _ _)
  choose C_i hC_nn hC_le using hC_i
  classical
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty C_i
  have hC_nonneg : 0 ≤ C :=
    (hC_nn 0).trans (Finset.le_sup' C_i (Finset.mem_univ 0))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * C * (L : ℝ) / ρ, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hphi_lt : xiFunc F K e (run.B k) (run.x k) (run.a k) (run.u k) < 0 := by
    rw [run.eq_phi k]
    exact run.phiFunc_lt_zero hK he k
  have ha_ne : run.a k ≠ [] := by
    intro hnil
    have hlen := length_of_mem_partitionSet (run.a_mem k)
    rw [hnil, List.length_nil] at hlen
    exact (minCard_pos hK (run.x k)).ne hlen
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil (run.a k) ha_ne
  have hval_lt : K.gerstewitz e
      (fderiv ℝ (F.f i₀) (run.x k) (run.u k) +
        (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k)) < 0 :=
    (le_xiFunc_of_mem (B := run.B k) (x := run.x k) hi₀ (run.u k)).trans_lt hphi_lt
  have hmono : K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x k) (run.u k)) +
      ρ / 2 * ‖run.u k‖ ^ 2 ≤
      K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x k) (run.u k) +
        (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k)) := by
    rw [← ProperCone.gerstewitz_add_smul htop he]
    refine ProperCone.gerstewitz_mono htop he ?_
    have hc := K.smul_mem (hcoerc k i₀ (run.u k)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rwa [show (fderiv ℝ (F.f i₀) (run.x k) (run.u k) +
        (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k)) -
        (fderiv ℝ (F.f i₀) (run.x k) (run.u k) + (ρ / 2 * ‖run.u k‖ ^ 2) • e) =
        (2⁻¹ : ℝ) • (quadEval (run.B k i₀) (run.u k) - (ρ * ‖run.u k‖ ^ 2) • e) by module]
  have hlip_bound : -K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x k) (run.u k)) ≤
      (L : ℝ) * C * ‖run.u k‖ := by
    have hd := hLip.dist_le_mul 0 (fderiv ℝ (F.f i₀) (run.x k) (run.u k))
    rw [ProperCone.gerstewitz_zero htop he, dist_zero_left, dist_zero_left,
      Real.norm_eq_abs] at hd
    have h1 : -K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x k) (run.u k)) ≤
        (L : ℝ) * ‖fderiv ℝ (F.f i₀) (run.x k) (run.u k)‖ :=
      (neg_le_abs _).trans hd
    have h2 : ‖fderiv ℝ (F.f i₀) (run.x k) (run.u k)‖ ≤ C * ‖run.u k‖ :=
      ((fderiv ℝ (F.f i₀) (run.x k)).le_opNorm (run.u k)).trans
        (mul_le_mul_of_nonneg_right
          ((hC_le i₀ k).trans (Finset.le_sup' C_i (Finset.mem_univ i₀)))
          (norm_nonneg _))
    calc
      -K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x k) (run.u k))
        ≤ (L : ℝ) * (C * ‖run.u k‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L))
      _ = (L : ℝ) * C * ‖run.u k‖ := by ring
  have hsq_le : ρ * ‖run.u k‖ ^ 2 ≤ 2 * C * (L : ℝ) * ‖run.u k‖ := by linarith
  have hu_pos : 0 < ‖run.u k‖ := norm_pos_iff.mpr (run.u_ne_zero k)
  rw [le_div_iff₀ hρ]
  nlinarith

/-- **Theorem 4.4 (continuous-`B(x)` variant, `Revision_Paper.tex:840-857`)**:
When `run.B k = B_map (run.x k)` for a continuous `K`-positive definite matrix family `B_map`,
compactness of `range run.x ∪ {xBar}` yields boundedness of `{u_k}` automatically. -/
theorem isBounded_u_of_tendsto_continuous_B [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B_map : EuclidVec n → Fin p → HessianApprox n m}
    (hB_cont : ∀ i l, Continuous (fun x ↦ B_map x i l))
    (hB_pd : ∀ x i, IsKPosDef K e (B_map x i))
    {β ν : ℝ} (run : QuasiNewtonRun F K e β ν) (hB_eq : ∀ k, run.B k = B_map (run.x k))
    {xBar : EuclidVec n} (hx : Tendsto run.x atTop (𝓝 xBar)) :
    Bornology.IsBounded (Set.range run.u) := by
  classical
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, _, hLip⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  let W : Set (EuclidVec n) := Set.insert xBar (Set.range run.x)
  have hW_comp : IsCompact W := hx.isCompact_insert_range
  let S : Set (EuclidVec n) := Metric.sphere (0 : EuclidVec n) 1
  -- Since `run.u 0 ≠ 0`, `S` is nonempty!
  have hS_ne : S.Nonempty := by
    have hn : 0 < ‖run.u 0‖ := norm_pos_iff.mpr (run.u_ne_zero 0)
    refine ⟨‖run.u 0‖⁻¹ • run.u 0, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hprod_comp : IsCompact (W ×ˢ S) := hW_comp.prod (isCompact_sphere 0 1)
  have hprod_ne : (W ×ˢ S).Nonempty := ⟨(xBar, hS_ne.some), Set.mem_insert _ _, hS_ne.some_mem⟩
  have hex_μ : ∀ i : Fin p, ∃ μ_i > 0, ∀ k : ℕ, ∀ u : EuclidVec n,
      μ_i * ‖u‖ ^ 2 ≤ K.gerstewitz e (quadEval (run.B k i) u) := by
    intro i
    have hq_cont : Continuous (fun xu : EuclidVec n × EuclidVec n ↦
        K.gerstewitz e (quadEval (B_map xu.1 i) xu.2)) := by
      refine (ProperCone.continuous_gerstewitz htop he).comp ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
      have hu_c : Continuous (fun xu : EuclidVec n × EuclidVec n ↦ xu.2.ofLp) :=
        (PiLp.continuous_ofLp 2 _).comp continuous_snd
      have hmul_c :
          Continuous (fun xu : EuclidVec n × EuclidVec n ↦ B_map xu.1 i l *ᵥ xu.2.ofLp) :=
        Continuous.matrix_mulVec ((hB_cont i l).comp continuous_fst) hu_c
      exact Continuous.dotProduct hu_c hmul_c
    obtain ⟨⟨x₀, u₀⟩, hxu₀, hmin⟩ := hprod_comp.exists_isMinOn hprod_ne hq_cont.continuousOn
    obtain ⟨ρ₀, hρ₀, hcoerc₀⟩ := (hB_pd x₀ i).2
    have hn1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hxu₀.2
    have hpos₀ : 0 < K.gerstewitz e (quadEval (B_map x₀ i) u₀) := by
      have hm := ProperCone.gerstewitz_mono htop he (hcoerc₀ u₀)
      rw [hn1, one_pow, mul_one, ProperCone.gerstewitz_smul_of_nonneg htop he hρ₀.le,
        show K.gerstewitz e e = 1 by
          simpa [ProperCone.gerstewitz_zero htop he] using
            ProperCone.gerstewitz_add_smul htop he 0 1] at hm
      linarith
    refine ⟨K.gerstewitz e (quadEval (B_map x₀ i) u₀), hpos₀, fun k u ↦ ?_⟩
    rw [hB_eq k]
    rcases eq_or_ne u 0 with rfl | hu
    · simp [ProperCone.gerstewitz_zero htop he]
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hunit : ‖u‖⁻¹ • u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          inv_mul_cancel₀ hn.ne']
      have hle : K.gerstewitz e (quadEval (B_map x₀ i) u₀) ≤
          K.gerstewitz e (quadEval (B_map (run.x k) i) (‖u‖⁻¹ • u)) :=
        isMinOn_iff.mp hmin (run.x k, ‖u‖⁻¹ • u) ⟨Set.mem_insert_of_mem _ ⟨k, rfl⟩, hunit⟩
      have hc_nn : 0 ≤ ‖u‖⁻¹ ^ 2 := by positivity
      rw [quadEval_smul, ProperCone.gerstewitz_smul_of_nonneg htop he hc_nn] at hle
      have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hn
      calc
        K.gerstewitz e (quadEval (B_map x₀ i) u₀) * ‖u‖ ^ 2
          ≤ ‖u‖⁻¹ ^ 2 * K.gerstewitz e (quadEval (B_map (run.x k) i) u) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle hsq.le
        _ = K.gerstewitz e (quadEval (B_map (run.x k) i) u) := by field_simp [hn.ne']
  choose μ_i hμ_pos hμ_le using hex_μ
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty μ_i
  have hμ : 0 < μ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hμ_pos i
  -- Bound `‖Df^i(x_k)‖` on compact `W`.
  have hex_C : ∀ i : Fin p, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ k : ℕ, ‖fderiv ℝ (F.f i) (run.x k)‖ ≤ C_i := by
    intro i
    obtain ⟨x_m, _, hmax⟩ := hW_comp.exists_isMaxOn ⟨xBar, Set.mem_insert _ _⟩
      (F.continuous_fderiv i).norm.continuousOn
    exact ⟨‖fderiv ℝ (F.f i) x_m‖, norm_nonneg _,
      fun k ↦ isMaxOn_iff.mp hmax (run.x k) (Set.mem_insert_of_mem _ ⟨k, rfl⟩)⟩
  choose C_i hC_nn hC_le using hex_C
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty C_i
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * C * (L : ℝ) / μ, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hphi_lt : xiFunc F K e (run.B k) (run.x k) (run.a k) (run.u k) < 0 := by
    rw [run.eq_phi k]
    exact run.phiFunc_lt_zero hK he k
  have ha_ne : run.a k ≠ [] := by
    intro hnil
    have hlen := length_of_mem_partitionSet (run.a_mem k)
    rw [hnil, List.length_nil] at hlen
    exact (minCard_pos hK (run.x k)).ne hlen
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil (run.a k) ha_ne
  have hval_lt : K.gerstewitz e
      (fderiv ℝ (F.f i₀) (run.x k) (run.u k) +
        (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k)) < 0 :=
    (le_xiFunc_of_mem (B := run.B k) (x := run.x k) hi₀ (run.u k)).trans_lt hphi_lt
  have hsub := ProperCone.gerstewitz_add_le htop he
    (fderiv ℝ (F.f i₀) (run.x k) (run.u k) + (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k))
    (-fderiv ℝ (F.f i₀) (run.x k) (run.u k))
  have hcancel_add : fderiv ℝ (F.f i₀) (run.x k) (run.u k) +
      (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k) + -fderiv ℝ (F.f i₀) (run.x k) (run.u k) =
      (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k) := by abel
  have hhalf_nn : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  rw [hcancel_add, ProperCone.gerstewitz_smul_of_nonneg htop he hhalf_nn] at hsub
  have hq_ge : μ * ‖run.u k‖ ^ 2 ≤ K.gerstewitz e (quadEval (run.B k i₀) (run.u k)) :=
    (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i₀)) (sq_nonneg _)).trans
      (hμ_le i₀ k (run.u k))
  have hneg_le : K.gerstewitz e (-fderiv ℝ (F.f i₀) (run.x k) (run.u k)) ≤
      (L : ℝ) * C * ‖run.u k‖ := by
    have hd := hLip.dist_le_mul (-fderiv ℝ (F.f i₀) (run.x k) (run.u k)) 0
    rw [ProperCone.gerstewitz_zero htop he, dist_zero_right, dist_zero_right, norm_neg] at hd
    have h1 : K.gerstewitz e (-fderiv ℝ (F.f i₀) (run.x k) (run.u k)) ≤
        (L : ℝ) * ‖fderiv ℝ (F.f i₀) (run.x k) (run.u k)‖ := (le_abs_self _).trans hd
    have h2 : ‖fderiv ℝ (F.f i₀) (run.x k) (run.u k)‖ ≤ C * ‖run.u k‖ :=
      ((fderiv ℝ (F.f i₀) (run.x k)).le_opNorm (run.u k)).trans
        (mul_le_mul_of_nonneg_right
          ((hC_le i₀ k).trans (Finset.le_sup' C_i (Finset.mem_univ i₀))) (norm_nonneg _))
    calc
      K.gerstewitz e (-fderiv ℝ (F.f i₀) (run.x k) (run.u k))
        ≤ (L : ℝ) * (C * ‖run.u k‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L))
      _ = (L : ℝ) * C * ‖run.u k‖ := by ring
  have hu_pos : 0 < ‖run.u k‖ := norm_pos_iff.mpr (run.u_ne_zero k)
  rw [le_div_iff₀ hμ]
  nlinarith

end AlgorithmAndBoundedness

end Papers.arxiv_2501_04711
