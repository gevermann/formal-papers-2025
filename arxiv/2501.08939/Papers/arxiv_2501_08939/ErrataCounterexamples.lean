module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique de Amo, José Juan Quesada-Molina,
   Manuel Úbeda-Flores, "Total positivity and dependence of order statistics", arXiv:2501.08939,
   https://arxiv.org/abs/2501.08939, DOI: https://doi.org/10.3934/math.20231570. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.OrderStatistics
public import Papers.arxiv_2501_08939.DirectionalMTP2Properties

/-!
# Counterexamples to Unrestricted Converses in Section 3

Formal counterexamples on genuine carriers demonstrating the necessity of additional hypotheses in
three statements of Section 3 of de Amo, Quesada-Molina, and Úbeda-Flores (2023/2025),
*"Total positivity and dependence of order statistics"* (`arXiv:2501.08939`):

1. **`Papers.«arxiv-2501.08939».exists_isMTPP2Dir_and_not_isMTP2Dir`** (Theorem 3, label
   `pro:charac`, `Total_positivity.tex:147-171`):
   Without strict positivity $f(x) > 0$, $\mathrm{MTPP}_2(\mathbf{1})$ does not imply
   $\mathrm{MTP}_2(\mathbf{1})$, even for a nonnegative, continuous, compactly supported
   probability density on $\mathbb{R}^3$.
2. **`Papers.«arxiv-2501.08939».exists_cut_ineq_and_not_isMTP2Dir`** (Proposition 4, label
   `pro:charden`, `Total_positivity.tex:175-187`):
   Without strict positivity $h(x) > 0$, the cut inequality Eq. (3.2) for all $x \le x'$ and
   $1 \le j \le d - 1$ does not imply $\mathrm{MTP}_2(\mathbf{1})$ on $\mathbb{R}^4$.
3. **`Papers.«arxiv-2501.08939».exists_dirJointSurvival_isMTPP2_and_not_isMTPP2Dir`**
   (Proposition 5 converse, `Total_positivity.tex:192-219`):
   The joint upper-orthant survival function $\overline{H}$ being $\mathrm{MTPP}_2(\mathbf{1})$
   (RCSI) does not imply that the joint density $f$ is $\mathrm{MTPP}_2(\mathbf{1})$
   ($\mathrm{PLRD}$), even for a nonnegative piecewise-constant probability density on
   $\mathbb{R}^2$.
-/

public section

namespace Papers.arxiv_2501_08939

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Counterexample to Unconditional Converse of Theorem 3 (`pro:charac`) -/

/-- **Counterexample to Theorem 3 (`Total_positivity.tex:147-171`) without strict positivity**:
There exists a nonnegative, continuous, compactly supported probability density
$f : \mathbb{R}^3 \to \mathbb{R}$ that is $\mathrm{MTPP}_2(\mathbf{1})$ yet fails to be
$\mathrm{MTP}_2(\mathbf{1})$. -/
theorem exists_isMTPP2Dir_and_not_isMTP2Dir :
    ∃ f : (Fin 3 → ℝ) → ℝ,
      (∀ x, 0 ≤ f x) ∧ Continuous f ∧ HasCompactSupport f ∧
        (∫ x, f x ∂volume = 1) ∧
        IsMTPP2Dir (fun _ : Fin 3 ↦ (1 : ℝ)) f ∧
        ¬ IsMTP2Dir (fun _ : Fin 3 ↦ (1 : ℝ)) f := by
  obtain ⟨f, hf_nn, hf_cont, hf_supp, hf_int, hf_pw, hf_not_mtp2⟩ :=
    exists_isPairwiseTP2_and_not_isMultivariateTP2
  refine ⟨f, hf_nn, hf_cont, hf_supp, hf_int, ?_, ?_⟩
  · exact (isMTPP2Dir_one_iff_isPairwiseTP2 f).mpr hf_pw
  · intro hmtp2
    have h1 : IsMultivariateTP2 f := by
      simpa [dirMul_one] using
        (isMTP2Dir_iff_isMultivariateTP2_dirMul (fun _ : Fin 3 ↦ (1 : ℝ)) f).mp hmtp2
    exact hf_not_mtp2 h1

/-! ### 2. Counterexample to Unconditional Converse of Proposition 4 (`pro:charden`) -/

private noncomputable def cutCounterexample (z : Fin 4 → ℝ) : ℝ :=
  if z = ![1, 0, 1, 0] ∨ z = ![0, 1, 0, 1] then 1 else 0

/-- **Counterexample to Proposition 4 (`Total_positivity.tex:175-187`) without strict positivity**:
There exists a nonnegative function $h : \mathbb{R}^4 \to \mathbb{R}$ satisfying the cut
inequality $h(\mathbf{1} x'^j)\, h(\mathbf{1} x^j) \le h(\mathbf{1} x)\, h(\mathbf{1} x')$ for
all $x \le x'$ and $1 \le j \le 3$, yet $h$ fails to be $\mathrm{MTP}_2(\mathbf{1})$. -/
theorem exists_cut_ineq_and_not_isMTP2Dir :
    ∃ h : (Fin 4 → ℝ) → ℝ,
      (∀ z, 0 ≤ h z) ∧
      (∀ ⦃x x' : Fin 4 → ℝ⦄, x ≤ x' → ∀ ⦃j : ℕ⦄, 1 ≤ j → j ≤ 3 →
        h (dirMul (fun _ : Fin 4 ↦ (1 : ℝ)) (cutUpper j x x')) *
          h (dirMul (fun _ : Fin 4 ↦ (1 : ℝ)) (cutLower j x x')) ≤
        h (dirMul (fun _ : Fin 4 ↦ (1 : ℝ)) x) *
          h (dirMul (fun _ : Fin 4 ↦ (1 : ℝ)) x')) ∧
      ¬ IsMTP2Dir (fun _ : Fin 4 ↦ (1 : ℝ)) h := by
  let a : Fin 4 → ℝ := ![1, 0, 1, 0]
  let b : Fin 4 → ℝ := ![0, 1, 0, 1]
  refine ⟨cutCounterexample, ?_, ?_, ?_⟩
  · intro z; dsimp [cutCounterexample]; split_ifs <;> norm_num
  · intro x x' hxx' j hj1 hj3
    simp only [dirMul_one]
    by_cases hup : cutCounterexample (cutUpper j x x') = 0
    · rw [hup, zero_mul]
      exact mul_nonneg (by dsimp [cutCounterexample]; split_ifs <;> norm_num)
        (by dsimp [cutCounterexample]; split_ifs <;> norm_num)
    · by_cases hlo : cutCounterexample (cutLower j x x') = 0
      · rw [hlo, mul_zero]
        exact mul_nonneg (by dsimp [cutCounterexample]; split_ifs <;> norm_num)
          (by dsimp [cutCounterexample]; split_ifs <;> norm_num)
      · have hup_mem : cutUpper j x x' = a ∨ cutUpper j x x' = b := by
          dsimp [cutCounterexample] at hup; split_ifs at hup with hm
          · exact hm
          · exact absurd rfl hup
        have hlo_mem : cutLower j x x' = a ∨ cutLower j x x' = b := by
          dsimp [cutCounterexample] at hlo; split_ifs at hlo with hm
          · exact hm
          · exact absurd rfl hlo
        have h_eq_case (hsame : cutUpper j x x' = cutLower j x x') :
            cutCounterexample (cutUpper j x x') * cutCounterexample (cutLower j x x') ≤
              cutCounterexample x * cutCounterexample x' := by
          have hxx_eq : x = x' := by
            ext k
            have hk := congrFun hsame k
            simp only [cutUpper_apply, cutLower_apply] at hk
            split_ifs at hk
            · exact hk.symm
            · exact hk
          have hux : cutUpper j x x' = x := by
            ext k; simp only [cutUpper_apply]; rw [hxx_eq]; split_ifs <;> rfl
          rw [← hsame, hux, hxx_eq]
        rcases hup_mem with ha_up | hb_up <;> rcases hlo_mem with ha_lo | hb_lo
        · exact h_eq_case (ha_up.trans ha_lo.symm)
        · exfalso
          have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj_cases with rfl | rfl | rfl
          · have h1 := congrFun ha_up 2
            have h2 := congrFun hb_lo 2
            simp [cutUpper_apply, cutLower_apply, a, b] at h1 h2
            have hle := hxx' 2
            linarith
          · have h1 := congrFun ha_up 1
            have h2 := congrFun hb_lo 1
            simp [cutUpper_apply, cutLower_apply, a, b] at h1 h2
            have hle := hxx' 1
            linarith
          · have h1 := congrFun ha_up 1
            have h2 := congrFun hb_lo 1
            simp [cutUpper_apply, cutLower_apply, a, b] at h1 h2
            have hle := hxx' 1
            linarith
        · exfalso
          have h1 := congrFun hb_up 0
          have h2 := congrFun ha_lo 0
          have h0j : (0 : ℕ) < j := by omega
          simp [cutUpper_apply, cutLower_apply, h0j, a, b] at h1 h2
          have hle := hxx' 0
          linarith
        · exact h_eq_case (hb_up.trans hb_lo.symm)
  · intro hmtp2
    have hxy := (isMTP2Dir_iff.mp hmtp2) a b
    simp only [dirMul_one] at hxy
    have ha_val : cutCounterexample a = 1 := by
      dsimp [cutCounterexample]; split_ifs with h
      · rfl
      · exact absurd (Or.inl rfl) h
    have hb_val : cutCounterexample b = 1 := by
      dsimp [cutCounterexample]; split_ifs with h
      · rfl
      · exact absurd (Or.inr rfl) h
    have hsup_ne1 : a ⊔ b ≠ a := by
      intro h; have h1 := congrFun h 1; simp [a, b] at h1
    have hsup_ne2 : a ⊔ b ≠ b := by
      intro h; have h0 := congrFun h 0; simp [a, b] at h0
    have hsup_val : cutCounterexample (a ⊔ b) = 0 := by
      dsimp [cutCounterexample]; split_ifs with h
      · rcases h with h | h <;> [exact absurd h hsup_ne1; exact absurd h hsup_ne2]
      · rfl
    rw [ha_val, hb_val, hsup_val] at hxy
    norm_num at hxy

/-! ### 3. Counterexample to Converse of Proposition 5 (`Total_positivity.tex:192-219`) -/

private def gridWeight (i j : Fin 3) : ℝ :=
  ![![3, 1, 2], ![1, 2, 1], ![2, 1, 5]] i j

private noncomputable def cellIndicator (k : Fin 3) (t : ℝ) : ℝ :=
  Set.Ioc (k : ℝ) ((k : ℝ) + 1) |>.indicator (fun _ ↦ (1 : ℝ)) t

private noncomputable def survConverseDensity (z : Fin 2 → ℝ) : ℝ :=
  (1 / 18 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1)

private noncomputable def cellTail (k : Fin 3) (x : ℝ) : ℝ :=
  max 0 (min 1 ((k : ℝ) + 1 - x))

private lemma cellTail_nonneg (k : Fin 3) (x : ℝ) : 0 ≤ cellTail k x := le_max_left _ _

private lemma cellTail_le_one (k : Fin 3) (x : ℝ) : cellTail k x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma integral_cellIndicator_Ioi (k : Fin 3) (x : ℝ) :
    ∫ t in Set.Ioi x, cellIndicator k t = cellTail k x := by
  have hmeas : MeasurableSet (Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := measurableSet_Ioc
  have h1 : ∫ t in Set.Ioi x, cellIndicator k t =
      volume.real (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ∩ Set.Ioi x) := by
    dsimp [cellIndicator]
    rw [← integral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_comm,
      integral_indicator_const _ (hmeas.inter measurableSet_Ioi),
      smul_eq_mul, mul_one]
  rw [h1]
  by_cases hx_lo : x ≤ (k : ℝ)
  · have hinter : Set.Ioc (k : ℝ) ((k : ℝ) + 1) ∩ Set.Ioi x = Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
      · exact fun h ↦ h.1
      · exact fun h ↦ ⟨h, lt_of_le_of_lt hx_lo h.1⟩
    rw [hinter, Real.volume_real_Ioc]
    dsimp [cellTail]
    have hge1 : 1 ≤ (k : ℝ) + 1 - x := by linarith
    rw [min_eq_left hge1, max_eq_right zero_le_one, max_eq_left (by norm_num)]
    ring
  · push Not at hx_lo
    by_cases hx_hi : x ≤ (k : ℝ) + 1
    · have hinter : Set.Ioc (k : ℝ) ((k : ℝ) + 1) ∩ Set.Ioi x = Set.Ioc x ((k : ℝ) + 1) := by
        ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
        · exact fun h ↦ ⟨h.2, h.1.2⟩
        · exact fun h ↦ ⟨⟨hx_lo.trans h.1, h.2⟩, h.1⟩
      rw [hinter, Real.volume_real_Ioc]
      dsimp [cellTail]
      have hle1 : (k : ℝ) + 1 - x ≤ 1 := by linarith
      have hnn : 0 ≤ (k : ℝ) + 1 - x := by linarith
      rw [min_eq_right hle1, max_eq_right hnn, max_eq_left hnn]
    · push Not at hx_hi
      have hinter : Set.Ioc (k : ℝ) ((k : ℝ) + 1) ∩ Set.Ioi x = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith [h1.2]
      rw [hinter, measureReal_empty]
      dsimp [cellTail]
      have hneg : (k : ℝ) + 1 - x ≤ 0 := by linarith
      rw [min_eq_right (by linarith), max_eq_left hneg]

private noncomputable def survGridExplicit (x y : ℝ) : ℝ :=
  (1 / 18 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, gridWeight i j * cellTail i x * cellTail j y

private lemma survGridExplicit_bilinear_minor (a b : Fin 3)
    {x x' y y' : ℝ} (hxa : (a : ℝ) ≤ x) (hxx' : x ≤ x') (hx'a : x' ≤ (a : ℝ) + 1)
    (hyb : (b : ℝ) ≤ y) (hyy' : y ≤ y') (hy'b : y' ≤ (b : ℝ) + 1) :
    survGridExplicit x' y * survGridExplicit x y' ≤
      survGridExplicit x y * survGridExplicit x' y' := by
  let S_arr : Fin 4 → Fin 4 → ℝ :=
    ![![18, 12, 8, 0], ![12, 9, 6, 0], ![8, 6, 5, 0], ![0, 0, 0, 0]]
  have hct_triple (r : Fin 3) (w : ℝ) (hw0 : (r : ℝ) ≤ w) (hw1 : w ≤ (r : ℝ) + 1) :
      cellTail 0 w = (if r = 0 then 1 - w else 0) ∧
      cellTail 1 w = (if r = 0 then 1 else if r = 1 then 2 - w else 0) ∧
      cellTail 2 w = (if r = 2 then 3 - w else 1) := by
    dsimp [cellTail]
    fin_cases r
    · simp only [CharP.cast_eq_zero, zero_add, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        Nat.cast_one, Fin.reduceEq] at hw0 hw1 ⊢
      exact ⟨by rw [min_eq_right (by linarith), max_eq_right (by linarith)],
        by rw [min_eq_left (by linarith), max_eq_right zero_le_one],
        by rw [min_eq_left (by linarith), max_eq_right zero_le_one]⟩
    · simp only [CharP.cast_eq_zero, zero_add, Nat.cast_one, Fin.mk_one, Fin.isValue,
        one_ne_zero, ↓reduceIte, Fin.reduceEq] at hw0 hw1 ⊢
      exact ⟨by rw [min_eq_right (by linarith), max_eq_left (by linarith)],
        by rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring,
        by rw [min_eq_left (by linarith), max_eq_right zero_le_one]⟩
    · simp only [CharP.cast_eq_zero, zero_add, Nat.cast_one, Nat.cast_ofNat,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hw0 hw1 ⊢
      exact ⟨by rw [min_eq_right (by linarith), max_eq_left (by linarith)],
        by rw [min_eq_right (by linarith), max_eq_left (by linarith)],
        by rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring⟩
  have hcell_val (p : Fin 4) (q : Fin 4) (u v : ℝ)
      (hu0 : (p : ℝ) ≤ u) (hu1 : u ≤ (p : ℝ) + 1)
      (hv0 : (q : ℝ) ≤ v) (hv1 : v ≤ (q : ℝ) + 1) (hp3 : (p : ℕ) < 3) (hq3 : (q : ℕ) < 3) :
      18 * survGridExplicit u v =
        (1 - (u - p)) * (1 - (v - q)) * S_arr p q +
        (u - p) * (1 - (v - q)) * S_arr ⟨(p : ℕ) + 1, by omega⟩ q +
        (1 - (u - p)) * (v - q) * S_arr p ⟨(q : ℕ) + 1, by omega⟩ +
        (u - p) * (v - q) * S_arr ⟨(p : ℕ) + 1, by omega⟩ ⟨(q : ℕ) + 1, by omega⟩ := by
    obtain ⟨hu_0, hu_1, hu_2⟩ := hct_triple ⟨p, hp3⟩ u hu0 hu1
    obtain ⟨hv_0, hv_1, hv_2⟩ := hct_triple ⟨q, hq3⟩ v hv0 hv1
    dsimp [survGridExplicit]
    rw [← mul_assoc, show (18 : ℝ) * (1 / 18 : ℝ) = 1 by norm_num, one_mul, Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_three]
    fin_cases p <;> fin_cases q <;> simp at hp3 hq3 <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
        at hu_0 hu_1 hu_2 hv_0 hv_1 hv_2 <;>
      rw [hu_0, hu_1, hu_2, hv_0, hv_1, hv_2] <;>
      simp [gridWeight, S_arr] <;> ring
  let pa : Fin 4 := ⟨a.val, by omega⟩
  let qb : Fin 4 := ⟨b.val, by omega⟩
  let pa1 : Fin 4 := ⟨a.val + 1, by omega⟩
  let qb1 : Fin 4 := ⟨b.val + 1, by omega⟩
  have hS_minor :
      S_arr pa1 qb * S_arr pa qb1 ≤ S_arr pa qb * S_arr pa1 qb1 := by
    fin_cases a <;> fin_cases b <;> simp [pa, qb, pa1, qb1, S_arr] <;> norm_num
  have h1 := hcell_val pa qb x y hxa (hxx'.trans hx'a) hyb (hyy'.trans hy'b) a.isLt b.isLt
  have h2 := hcell_val pa qb x' y' (hxa.trans hxx') hx'a (hyb.trans hyy') hy'b a.isLt b.isLt
  have h3 := hcell_val pa qb x' y (hxa.trans hxx') hx'a hyb (hyy'.trans hy'b) a.isLt b.isLt
  have h4 := hcell_val pa qb x y' hxa (hxx'.trans hx'a) (hyb.trans hyy') hy'b a.isLt b.isLt
  suffices h18 : (18 * survGridExplicit x' y) * (18 * survGridExplicit x y') ≤
      (18 * survGridExplicit x y) * (18 * survGridExplicit x' y') by nlinarith
  rw [h1, h2, h3, h4]
  have hdiff :
      ((1 - (x - pa)) * (1 - (y - qb)) * S_arr pa qb +
        (x - pa) * (1 - (y - qb)) * S_arr pa1 qb +
        (1 - (x - pa)) * (y - qb) * S_arr pa qb1 +
        (x - pa) * (y - qb) * S_arr pa1 qb1) *
      ((1 - (x' - pa)) * (1 - (y' - qb)) * S_arr pa qb +
        (x' - pa) * (1 - (y' - qb)) * S_arr pa1 qb +
        (1 - (x' - pa)) * (y' - qb) * S_arr pa qb1 +
        (x' - pa) * (y' - qb) * S_arr pa1 qb1) -
      ((1 - (x' - pa)) * (1 - (y - qb)) * S_arr pa qb +
        (x' - pa) * (1 - (y - qb)) * S_arr pa1 qb +
        (1 - (x' - pa)) * (y - qb) * S_arr pa qb1 +
        (x' - pa) * (y - qb) * S_arr pa1 qb1) *
      ((1 - (x - pa)) * (1 - (y' - qb)) * S_arr pa qb +
        (x - pa) * (1 - (y' - qb)) * S_arr pa1 qb +
        (1 - (x - pa)) * (y' - qb) * S_arr pa qb1 +
        (x - pa) * (y' - qb) * S_arr pa1 qb1) =
      (x' - x) * (y' - y) * (S_arr pa qb * S_arr pa1 qb1 - S_arr pa1 qb * S_arr pa qb1) := by
    ring
  have hprod_nn : 0 ≤ (x' - x) * (y' - y) *
      (S_arr pa qb * S_arr pa1 qb1 - S_arr pa1 qb * S_arr pa qb1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hxx') (sub_nonneg.mpr hyy')) (sub_nonneg.mpr hS_minor)
  linarith

private lemma survGridExplicit_tp2 : IsTotallyPositiveTwo survGridExplicit := by
  have h_nn (u v : ℝ) : 0 ≤ survGridExplicit u v := by
    dsimp [survGridExplicit]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    have hw : 0 ≤ gridWeight i j := by
      fin_cases i <;> fin_cases j <;> simp [gridWeight]
    exact mul_nonneg (mul_nonneg hw (cellTail_nonneg i u)) (cellTail_nonneg j v)
  have h_const_x {x x' : ℝ} (hx : x ≤ 0) (hx' : x' ≤ 0) (y : ℝ) :
      survGridExplicit x y = survGridExplicit x' y := by
    have ht (k : Fin 3) (w : ℝ) (hw : w ≤ 0) : cellTail k w = 1 := by
      dsimp [cellTail]; rw [min_eq_left (by linarith [show (0 : ℝ) ≤ k by positivity]),
        max_eq_right zero_le_one]
    simp [survGridExplicit, ht _ x hx, ht _ x' hx']
  have h_zero_x {x : ℝ} (hx : 3 ≤ x) (y : ℝ) : survGridExplicit x y = 0 := by
    have ht (k : Fin 3) : cellTail k x = 0 := by
      have hk : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      dsimp [cellTail]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp [survGridExplicit, ht]
  have h_symm (u v : ℝ) : survGridExplicit u v = survGridExplicit v u := by
    dsimp [survGridExplicit]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hgw : gridWeight i j = gridWeight j i := by
      fin_cases i <;> fin_cases j <;> simp [gridWeight]
    rw [hgw]; ring
  have h_pos_of_lt3 {u v : ℝ} (hu : u < 3) (hv : v < 3) : 0 < survGridExplicit u v := by
    dsimp [survGridExplicit]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) ⟨2, Finset.mem_univ _, ?_⟩
    · have hw : 0 ≤ gridWeight i j := by
        fin_cases i <;> fin_cases j <;> simp [gridWeight]
      exact mul_nonneg (mul_nonneg hw (cellTail_nonneg i u)) (cellTail_nonneg j v)
    · refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨2, Finset.mem_univ _, ?_⟩
      · have hw : 0 ≤ gridWeight 2 j := by fin_cases j <;> simp [gridWeight]
        exact mul_nonneg (mul_nonneg hw (cellTail_nonneg 2 u)) (cellTail_nonneg j v)
      · have ht2 (w : ℝ) (hw : w < 3) : 0 < cellTail 2 w := by
          dsimp [cellTail]; rw [lt_max_iff]; right; exact lt_min zero_lt_one (by norm_num; linarith)
        have hgw : gridWeight 2 2 = 5 := by simp [gridWeight]
        rw [hgw]; exact mul_pos (mul_pos (by norm_num) (ht2 u hu)) (ht2 v hv)
  have h_anti_x {x x' : ℝ} (hxx' : x ≤ x') (y : ℝ) :
      survGridExplicit x' y ≤ survGridExplicit x y := by
    dsimp [survGridExplicit]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (by norm_num)
    have hw : 0 ≤ gridWeight i j := by
      fin_cases i <;> fin_cases j <;> simp [gridWeight]
    have ht : cellTail i x' ≤ cellTail i x := by
      dsimp [cellTail]; exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hw) (cellTail_nonneg j y)
  -- Glue horizontal steps across `[0, 1]`, `[1, 2]`, `[2, 3]`
  have h_glue_x {x₁ x₂ x₃ y₁ y₂ : ℝ} (hx23 : x₂ ≤ x₃)
      (h12 : survGridExplicit x₂ y₁ * survGridExplicit x₁ y₂ ≤
        survGridExplicit x₁ y₁ * survGridExplicit x₂ y₂)
      (h23 : survGridExplicit x₃ y₁ * survGridExplicit x₂ y₂ ≤
        survGridExplicit x₂ y₁ * survGridExplicit x₃ y₂) :
      survGridExplicit x₃ y₁ * survGridExplicit x₁ y₂ ≤
        survGridExplicit x₁ y₁ * survGridExplicit x₃ y₂ := by
    by_cases h21 : survGridExplicit x₂ y₁ = 0
    · have h31 : survGridExplicit x₃ y₁ = 0 :=
        le_antisymm (h21 ▸ h_anti_x hx23 y₁) (h_nn _ _)
      rw [h31, zero_mul]; exact mul_nonneg (h_nn _ _) (h_nn _ _)
    · have h21_pos : 0 < survGridExplicit x₂ y₁ := lt_of_le_of_ne (h_nn _ _) (Ne.symm h21)
      by_cases h22 : survGridExplicit x₂ y₂ = 0
      · rw [h22, mul_zero] at h12
        have h12_0 : survGridExplicit x₁ y₂ = 0 := by
          rcases mul_eq_zero.mp (le_antisymm h12 (mul_nonneg h21_pos.le (h_nn _ _))) with h | h
          · exact absurd h h21
          · exact h
        rw [h12_0, mul_zero]; exact mul_nonneg (h_nn _ _) (h_nn _ _)
      · have h22_pos : 0 < survGridExplicit x₂ y₂ := lt_of_le_of_ne (h_nn _ _) (Ne.symm h22)
        have hmul := mul_le_mul h12 h23 (mul_nonneg (h_nn _ _) h22_pos.le)
          (mul_nonneg (h_nn _ _) h22_pos.le)
        have hring1 : (survGridExplicit x₂ y₁ * survGridExplicit x₁ y₂) *
            (survGridExplicit x₃ y₁ * survGridExplicit x₂ y₂) =
            (survGridExplicit x₃ y₁ * survGridExplicit x₁ y₂) *
              (survGridExplicit x₂ y₁ * survGridExplicit x₂ y₂) := by ring
        have hring2 : (survGridExplicit x₁ y₁ * survGridExplicit x₂ y₂) *
            (survGridExplicit x₂ y₁ * survGridExplicit x₃ y₂) =
            (survGridExplicit x₁ y₁ * survGridExplicit x₃ y₂) *
              (survGridExplicit x₂ y₁ * survGridExplicit x₂ y₂) := by ring
        rw [hring1, hring2] at hmul
        exact le_of_mul_le_mul_right hmul (mul_pos h21_pos h22_pos)
  have h_cell_y (a : Fin 3) {x x' y y' : ℝ}
      (hxa : (a : ℝ) ≤ x) (hxx' : x ≤ x') (hx'a : x' ≤ (a : ℝ) + 1) (hyy' : y ≤ y') :
      survGridExplicit x' y * survGridExplicit x y' ≤
        survGridExplicit x y * survGridExplicit x' y' := by
    have h_step_y (b : Fin 3) {u v : ℝ} (hbu : (b : ℝ) ≤ u) (huv : u ≤ v) (hvb : v ≤ (b : ℝ) + 1) :
        survGridExplicit x' u * survGridExplicit x v ≤
          survGridExplicit x u * survGridExplicit x' v :=
      survGridExplicit_bilinear_minor a b hxa hxx' hx'a hbu huv hvb
    have h_glue_y {u₁ u₂ u₃ : ℝ} (hu23 : u₂ ≤ u₃)
        (h12 : survGridExplicit x' u₁ * survGridExplicit x u₂ ≤
          survGridExplicit x u₁ * survGridExplicit x' u₂)
        (h23 : survGridExplicit x' u₂ * survGridExplicit x u₃ ≤
          survGridExplicit x u₂ * survGridExplicit x' u₃) :
        survGridExplicit x' u₁ * survGridExplicit x u₃ ≤
          survGridExplicit x u₁ * survGridExplicit x' u₃ := by
      have h12' : survGridExplicit u₂ x * survGridExplicit u₁ x' ≤
          survGridExplicit u₁ x * survGridExplicit u₂ x' := by
        simpa only [h_symm, mul_comm] using h12
      have h23' : survGridExplicit u₃ x * survGridExplicit u₂ x' ≤
          survGridExplicit u₂ x * survGridExplicit u₃ x' := by
        simpa only [h_symm, mul_comm] using h23
      have h13' := h_glue_x hu23 h12' h23'
      simpa only [h_symm, mul_comm] using h13'
    -- Clamp y and y' to [0, 3]
    let cy : ℝ := max 0 (min 3 y)
    let cy' : ℝ := max 0 (min 3 y')
    have hcy_eq (w : ℝ) : ∀ z, survGridExplicit z w = survGridExplicit z (max 0 (min 3 w)) := by
      intro z
      by_cases hw0 : w ≤ 0
      · have hm : max 0 (min 3 w) = 0 := by rw [min_eq_right (by linarith), max_eq_left hw0]
        rw [hm, h_symm z w, h_symm z 0]; exact h_const_x hw0 le_rfl z
      · push Not at hw0
        by_cases hw3 : 3 ≤ w
        · have hm : max 0 (min 3 w) = 3 := by rw [min_eq_left hw3, max_eq_right (by norm_num)]
          rw [hm, h_symm z w, h_symm z 3, h_zero_x hw3 z, h_zero_x le_rfl z]
        · push Not at hw3
          have hm : max 0 (min 3 w) = w := by rw [min_eq_right hw3.le, max_eq_right hw0.le]
          rw [hm]
    rw [hcy_eq y x', hcy_eq y' x, hcy_eq y x, hcy_eq y' x']
    change survGridExplicit x' cy * survGridExplicit x cy' ≤
      survGridExplicit x cy * survGridExplicit x' cy'
    have h0cy : 0 ≤ cy := le_max_left _ _
    have hcycy' : cy ≤ cy' := max_le_max_left 0 (min_le_min_left 3 hyy')
    have hcy'3 : cy' ≤ 3 := max_le (by norm_num) (min_le_left _ _)
    -- Split [0, 3] at 1 and 2
    have h_01 : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → v ≤ 1 →
        survGridExplicit x' u * survGridExplicit x v ≤
          survGridExplicit x u * survGridExplicit x' v :=
      fun u v hu huv hv ↦ h_step_y 0 (by simpa using hu) huv (by simpa using hv)
    have h_12 : ∀ ⦃u v : ℝ⦄, 1 ≤ u → u ≤ v → v ≤ 2 →
        survGridExplicit x' u * survGridExplicit x v ≤
          survGridExplicit x u * survGridExplicit x' v :=
      fun u v hu huv hv ↦ h_step_y 1 (by simpa using hu) huv (by norm_num; linarith)
    have h_23 : ∀ ⦃u v : ℝ⦄, 2 ≤ u → u ≤ v → v ≤ 3 →
        survGridExplicit x' u * survGridExplicit x v ≤
          survGridExplicit x u * survGridExplicit x' v :=
      fun u v hu huv hv ↦ h_step_y 2 (by norm_num; linarith) huv (by norm_num; linarith)
    have h_02 : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → v ≤ 2 →
        survGridExplicit x' u * survGridExplicit x v ≤
          survGridExplicit x u * survGridExplicit x' v := by
      intro u v hu huv hv
      by_cases hv1 : v ≤ 1
      · exact h_01 hu huv hv1
      · push Not at hv1
        by_cases hu1 : 1 ≤ u
        · exact h_12 hu1 huv hv
        · push Not at hu1
          exact h_glue_y hv1.le (h_01 hu hu1.le le_rfl) (h_12 le_rfl hv1.le hv)
    by_cases hv2 : cy' ≤ 2
    · exact h_02 h0cy hcycy' hv2
    · push Not at hv2
      by_cases hu2 : 2 ≤ cy
      · exact h_23 hu2 hcycy' hcy'3
      · push Not at hu2
        exact h_glue_y hv2.le (h_02 h0cy hu2.le (by norm_num)) (h_23 (by norm_num) hv2.le hcy'3)
  intro x x' hxx' y y' hyy'
  let cx : ℝ := max 0 (min 3 x)
  let cx' : ℝ := max 0 (min 3 x')
  have hcx_eq (w : ℝ) : ∀ z, survGridExplicit w z = survGridExplicit (max 0 (min 3 w)) z := by
    intro z
    by_cases hw0 : w ≤ 0
    · have hm : max 0 (min 3 w) = 0 := by rw [min_eq_right (by linarith), max_eq_left hw0]
      rw [hm]; exact h_const_x hw0 le_rfl z
    · push Not at hw0
      by_cases hw3 : 3 ≤ w
      · have hm : max 0 (min 3 w) = 3 := by rw [min_eq_left hw3, max_eq_right (by norm_num)]
        rw [hm, h_zero_x hw3 z, h_zero_x le_rfl z]
      · push Not at hw3
        have hm : max 0 (min 3 w) = w := by rw [min_eq_right hw3.le, max_eq_right hw0.le]
        rw [hm]
  rw [hcx_eq x' y, hcx_eq x y', hcx_eq x y, hcx_eq x' y']
  change survGridExplicit cx' y * survGridExplicit cx y' ≤
    survGridExplicit cx' y' * survGridExplicit cx y
  rw [mul_comm (survGridExplicit cx' y') (survGridExplicit cx y)]
  have h0cx : 0 ≤ cx := le_max_left _ _
  have hcxcx' : cx ≤ cx' := max_le_max_left 0 (min_le_min_left 3 hxx')
  have hcx'3 : cx' ≤ 3 := max_le (by norm_num) (min_le_left _ _)
  have h_01 : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → v ≤ 1 →
      survGridExplicit v y * survGridExplicit u y' ≤ survGridExplicit u y * survGridExplicit v y' :=
    fun u v hu huv hv ↦ h_cell_y 0 (by simpa using hu) huv (by simpa using hv) hyy'
  have h_12 : ∀ ⦃u v : ℝ⦄, 1 ≤ u → u ≤ v → v ≤ 2 →
      survGridExplicit v y * survGridExplicit u y' ≤ survGridExplicit u y * survGridExplicit v y' :=
    fun u v hu huv hv ↦ h_cell_y 1 (by simpa using hu) huv (by norm_num; linarith) hyy'
  have h_23 : ∀ ⦃u v : ℝ⦄, 2 ≤ u → u ≤ v → v ≤ 3 →
      survGridExplicit v y * survGridExplicit u y' ≤ survGridExplicit u y * survGridExplicit v y' :=
    fun u v hu huv hv ↦ h_cell_y 2 (by norm_num; linarith) huv (by norm_num; linarith) hyy'
  have h_02 : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → v ≤ 2 →
      survGridExplicit v y * survGridExplicit u y' ≤
        survGridExplicit u y * survGridExplicit v y' := by
    intro u v hu huv hv
    by_cases hv1 : v ≤ 1
    · exact h_01 hu huv hv1
    · push Not at hv1
      by_cases hu1 : 1 ≤ u
      · exact h_12 hu1 huv hv
      · push Not at hu1
        exact h_glue_x hv1.le (h_01 hu hu1.le le_rfl) (h_12 le_rfl hv1.le hv)
  by_cases hv2 : cx' ≤ 2
  · exact h_02 h0cx hcxcx' hv2
  · push Not at hv2
    by_cases hu2 : 2 ≤ cx
    · exact h_23 hu2 hcxcx' hcx'3
    · push Not at hu2
      exact h_glue_x hv2.le (h_02 h0cx hu2.le (by norm_num))
        (h_23 (by norm_num) hv2.le hcx'3)

/-- **Counterexample to the converse of Proposition 5 (`Total_positivity.tex:192-219`)**:
There exists a nonnegative, measurable, integrable probability density $f : \mathbb{R}^2 \to
\mathbb{R}$ whose upper-orthant joint survival function $\overline{H}$ is
$\mathrm{MTPP}_2(\mathbf{1})$ (and $\mathrm{MTP}_2(\mathbf{1})$), yet $f$ itself fails to be
$\mathrm{MTPP}_2(\mathbf{1})$. -/
theorem exists_dirJointSurvival_isMTPP2_and_not_isMTPP2Dir :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      (∀ z, 0 ≤ f z) ∧ Measurable f ∧ Integrable f volume ∧
        (∫ z, f z ∂volume = 1) ∧
        IsMTPP2Dir (fun _ : Fin 2 ↦ (1 : ℝ)) (dirJointSurvival (fun _ : Fin 2 ↦ (1 : ℝ)) f) ∧
        ¬ IsMTPP2Dir (fun _ : Fin 2 ↦ (1 : ℝ)) f := by
  have hcell_nn (k : Fin 3) (t : ℝ) : 0 ≤ cellIndicator k t :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hcell_meas (k : Fin 3) : Measurable (cellIndicator k) :=
    measurable_const.indicator measurableSet_Ioc
  have hcell_int (k : Fin 3) : Integrable (cellIndicator k) volume :=
    (integrableOn_const
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioc
  have hcell_integral (k : Fin 3) : ∫ t : ℝ, cellIndicator k t = 1 := by
    dsimp [cellIndicator]
    rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp
  have hint_prod (i j : Fin 3) :
      Integrable (fun z : Fin 2 → ℝ ↦
        gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1)) volume := by
    have hprod : Integrable (fun z : Fin 2 → ℝ ↦
        ∏ k : Fin 2, ![cellIndicator i, cellIndicator j] k (z k)) volume :=
      Integrable.fintype_prod (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ)) fun k ↦ by
        fin_cases k <;> simp [hcell_int]
    convert hprod.const_mul (gridWeight i j) using 1 with z
    simp [Fin.prod_univ_two, mul_assoc]
  refine ⟨survConverseDensity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    have hw : 0 ≤ gridWeight i j := by
      fin_cases i <;> fin_cases j <;> simp [gridWeight]
    exact mul_nonneg (mul_nonneg hw (hcell_nn i (z 0))) (hcell_nn j (z 1))
  · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ?_)
    exact (measurable_const.mul ((hcell_meas i).comp (measurable_pi_apply 0))).mul
      ((hcell_meas j).comp (measurable_pi_apply 1))
  · have hint3 (φ : Fin 3 → (Fin 2 → ℝ) → ℝ) (hφ : ∀ k, Integrable (φ k) volume) :
        Integrable (fun z ↦ ∑ k : Fin 3, φ k z) volume := by
      simp only [Fin.sum_univ_three]
      exact ((hφ 0).add (hφ 1)).add (hφ 2)
    exact (hint3 (fun i z ↦ ∑ j : Fin 3,
        gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1))
      (fun i ↦ hint3 _ fun j ↦ hint_prod i j)).const_mul _
  · simp only [survConverseDensity]
    rw [integral_const_mul]
    have hint3 (φ : Fin 3 → (Fin 2 → ℝ) → ℝ) (hφ : ∀ k, Integrable (φ k) volume) :
        Integrable (fun z ↦ ∑ k : Fin 3, φ k z) volume := by
      simp only [Fin.sum_univ_three]
      exact ((hφ 0).add (hφ 1)).add (hφ 2)
    have hsum3 (φ : Fin 3 → (Fin 2 → ℝ) → ℝ) (hφ : ∀ k, Integrable (φ k) volume) :
        (∫ z, ∑ k : Fin 3, φ k z) = ∑ k : Fin 3, ∫ z, φ k z := by
      simp only [Fin.sum_univ_three]
      have h01 : Integrable (fun z ↦ φ 0 z + φ 1 z) volume := (hφ 0).add (hφ 1)
      rw [integral_add h01 (hφ 2), integral_add (hφ 0) (hφ 1)]
    have hsum_int : (∫ z : Fin 2 → ℝ, ∑ i : Fin 3, ∑ j : Fin 3,
        gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1)) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : Fin 2 → ℝ, gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1) := by
      rw [hsum3 (fun i z ↦ ∑ j : Fin 3,
            gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1))
          (fun i ↦ hint3 _ fun j ↦ hint_prod i j)]
      refine Finset.sum_congr rfl fun i _ ↦ hsum3 _ fun j ↦ hint_prod i j
    rw [hsum_int]
    have hsum :
        (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : Fin 2 → ℝ, gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1)) =
          18 := by
      have hterm (i j : Fin 3) :
          ∫ z : Fin 2 → ℝ, gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1) =
            gridWeight i j := by
        let g : Fin 2 → ℝ → ℝ := ![cellIndicator i, cellIndicator j]
        have heq (z : Fin 2 → ℝ) :
            gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1) =
              gridWeight i j * ∏ k : Fin 2, g k (z k) := by
          simp [g, Fin.prod_univ_two, mul_assoc]
        simp_rw [heq]
        rw [integral_const_mul, integral_fintype_prod_volume_eq_prod g]
        simp [g, Fin.prod_univ_two, hcell_integral]
      simp_rw [hterm]
      simp [Fin.sum_univ_three, gridWeight]
      norm_num
    rw [hsum]; norm_num
  · have hsurv_eq (x : Fin 2 → ℝ) :
        dirJointSurvival (fun _ : Fin 2 ↦ (1 : ℝ)) survConverseDensity x =
          survGridExplicit (x 0) (x 1) := by
      rw [dirJointSurvival_def]
      dsimp [survConverseDensity, survGridExplicit]
      simp only [one_mul]
      let U : Set (Fin 2 → ℝ) := Set.pi Set.univ fun k ↦ Set.Ioi (x k)
      have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
      have hint_U (i j : Fin 3) :
          IntegrableOn (fun z : Fin 2 → ℝ ↦
            gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1)) U volume :=
        (hint_prod i j).integrableOn
      rw [integral_const_mul]
      congr 1
      have hint3_U (φ : Fin 3 → (Fin 2 → ℝ) → ℝ) (hφ : ∀ k, IntegrableOn (φ k) U volume) :
          IntegrableOn (fun z ↦ ∑ k : Fin 3, φ k z) U volume := by
        simp only [Fin.sum_univ_three]
        exact ((hφ 0).add (hφ 1)).add (hφ 2)
      have hsum3_U (φ : Fin 3 → (Fin 2 → ℝ) → ℝ) (hφ : ∀ k, IntegrableOn (φ k) U volume) :
          (∫ z in U, ∑ k : Fin 3, φ k z) = ∑ k : Fin 3, ∫ z in U, φ k z := by
        simp only [Fin.sum_univ_three]
        have h01 : IntegrableOn (fun z ↦ φ 0 z + φ 1 z) U volume := (hφ 0).add (hφ 1)
        rw [integral_add h01 (hφ 2), integral_add (hφ 0) (hφ 1)]
      have hsum_U : (∫ z in U, ∑ i : Fin 3, ∑ j : Fin 3,
          gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1)) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z in U, gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1) := by
        rw [hsum3_U (fun i z ↦ ∑ j : Fin 3,
              gridWeight i j * cellIndicator i (z 0) * cellIndicator j (z 1))
            (fun i ↦ hint3_U _ fun j ↦ hint_U i j)]
        refine Finset.sum_congr rfl fun i _ ↦ hsum3_U _ fun j ↦ hint_U i j
      rw [hsum_U]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      let g : Fin 2 → ℝ → ℝ :=
        ![(Set.Ioi (x 0)).indicator (cellIndicator i), (Set.Ioi (x 1)).indicator (cellIndicator j)]
      have hind_eq (z : Fin 2 → ℝ) :
          U.indicator (fun w : Fin 2 → ℝ ↦
            gridWeight i j * cellIndicator i (w 0) * cellIndicator j (w 1)) z =
            gridWeight i j * ∏ k : Fin 2, g k (z k) := by
        by_cases hz : z ∈ U
        · have hz0 : z 0 ∈ Set.Ioi (x 0) := hz 0 trivial
          have hz1 : z 1 ∈ Set.Ioi (x 1) := hz 1 trivial
          simp [U, g, hz, hz0, hz1, Fin.prod_univ_two, mul_assoc]
        · rw [indicator_of_notMem hz]
          simp only [U, mem_univ_pi, not_forall] at hz
          obtain ⟨k, hk⟩ := hz
          fin_cases k <;> dsimp at hk <;> simp [g, hk]
      rw [← integral_indicator hU_meas]
      simp_rw [hind_eq]
      rw [integral_const_mul, integral_fintype_prod_volume_eq_prod g]
      have h0 : ∫ t : ℝ, g 0 t = cellTail i (x 0) := by
        dsimp [g]
        rw [integral_indicator measurableSet_Ioi]
        exact integral_cellIndicator_Ioi i (x 0)
      have h1 : ∫ t : ℝ, g 1 t = cellTail j (x 1) := by
        dsimp [g]
        rw [integral_indicator measurableSet_Ioi]
        exact integral_cellIndicator_Ioi j (x 1)
      simp only [Fin.prod_univ_two, h0, h1, mul_assoc]
    rw [isMTPP2Dir_one_iff_isPairwiseTP2]
    intro i j hij z u u' v v' hu hv
    simp only [hsurv_eq]
    fin_cases i <;> fin_cases j <;> simp at hij
    · simp
      have h := survGridExplicit_tp2 hu hv
      linarith [mul_comm (survGridExplicit u' v') (survGridExplicit u v)]
    · simp
      have h := survGridExplicit_tp2 hv hu
      linarith [mul_comm (survGridExplicit u' v) (survGridExplicit u v'),
        mul_comm (survGridExplicit v' u') (survGridExplicit v u)]
  · intro hmtpp2
    have hstep := (isMTPP2Dir_iff.mp hmtpp2) ![1 / 2, 3 / 2] (i := 0) (j := 1) (by decide)
      (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num) (show (3 / 2 : ℝ) ≤ 5 / 2 by norm_num)
    have hc_val (k : Fin 3) (t : ℝ) (hlo : (k : ℝ) < t) (hhi : t ≤ (k : ℝ) + 1) :
        cellIndicator k t = 1 :=
      indicator_of_mem (show t ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) from ⟨hlo, hhi⟩) _
    have hc_zero (k : Fin 3) (t : ℝ) (hnot : ¬ ((k : ℝ) < t ∧ t ≤ (k : ℝ) + 1)) :
        cellIndicator k t = 0 :=
      indicator_of_notMem hnot _
    have hd_eval (a b : Fin 3) (u v : ℝ)
        (ha1 : (a : ℝ) < u) (ha2 : u ≤ (a : ℝ) + 1) (hb1 : (b : ℝ) < v) (hb2 : v ≤ (b : ℝ) + 1) :
        survConverseDensity ![u, v] = (1 / 18 : ℝ) * gridWeight a b := by
      dsimp [survConverseDensity]
      congr 1
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hc_val a u ha1 ha2, hc_val b v hb1 hb2]
        · intro j _ hjb
          have hnot : ¬ ((j : ℝ) < v ∧ v ≤ (j : ℝ) + 1) := by
            intro ⟨h1, h2⟩
            fin_cases b <;> fin_cases j <;> simp at hjb hb1 hb2 h1 h2 <;>
              norm_num at hb1 hb2 h1 h2 <;> linarith
          simp [hc_zero j v hnot]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ ((i : ℝ) < u ∧ u ≤ (i : ℝ) + 1) := by
          intro ⟨h1, h2⟩
          fin_cases a <;> fin_cases i <;> simp at hia ha1 ha2 h1 h2 <;>
            norm_num at ha1 ha2 h1 h2 <;> linarith
        simp [hc_zero i u hnot]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    have hev1 : survConverseDensity
        (Function.update (Function.update ![1 / 2, 3 / 2] 0 (1 * (3 / 2))) 1 (1 * (3 / 2))) =
        (1 / 18 : ℝ) * gridWeight 1 1 := by
      convert hd_eval 1 1 (3 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        using 2; ext k; fin_cases k <;> simp
    have hev2 : survConverseDensity
        (Function.update (Function.update ![1 / 2, 3 / 2] 0 (1 * (1 / 2))) 1 (1 * (5 / 2))) =
        (1 / 18 : ℝ) * gridWeight 0 2 := by
      convert hd_eval 0 2 (1 / 2) (5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        using 2; ext k; fin_cases k <;> simp
    have hev3 : survConverseDensity
        (Function.update (Function.update ![1 / 2, 3 / 2] 0 (1 * (1 / 2))) 1 (1 * (3 / 2))) =
        (1 / 18 : ℝ) * gridWeight 0 1 := by
      convert hd_eval 0 1 (1 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        using 2; ext k; fin_cases k <;> simp
    have hev4 : survConverseDensity
        (Function.update (Function.update ![1 / 2, 3 / 2] 0 (1 * (3 / 2))) 1 (1 * (5 / 2))) =
        (1 / 18 : ℝ) * gridWeight 1 2 := by
      convert hd_eval 1 2 (3 / 2) (5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        using 2; ext k; fin_cases k <;> simp
    rw [hev1, hev2, hev3, hev4] at hstep
    simp only [gridWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hstep
    norm_num at hstep

end Papers.arxiv_2501_08939
