module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.DefectBounds

import Mathlib.Analysis.PSeries

/-!
# Decoupling of Distant Defects and Iterative Renormalized Decoupling

This module formalizes Lemma 3.3 and Remark 3.4 of
Braides and Caragiulo (`arXiv:2503.16230v1`), decoupling the last defect from an arbitrary
modulated `h`-periodic configuration up to `O(m_min ^ (1 - p))` and iterating `S - 1` times to
decouple all `S` defects into single-defect renormalized energies.

## Main declarations

* `energy_decoupling_estimate`: Lemma 3.3 decoupling the last defect `D_last` from
  `modulatedBlocks h allDefects allCounts` up to `C * m_min ^ (1 - p)` with `C` depending only on
  `p`, `h`, and `D₀`.
* `iterated_decoupling_renormalized`: Remark 3.4 iteratively decoupling `S` defects into `S`
  single-defect renormalized energies up to `C * S * m_min ^ (1 - p)` via exact integer site-count
  telescoping against `N * e(h)`.

## Source correspondence

* Compiled lines 358–565 of `BraCar.tex` (`arXiv:2503.16230v1`):
  Lemma 3.3 (`\label{lemma}`, equation `(13)` `\label{eq:decoupling}`) and Remark 3.4
  (`\label{rmk:localization}`, equations `(28)`–`(32)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open MeasureTheory ProbabilityTheory Set

private theorem even_list_sum {xs : List ℕ} (h : ∀ x ∈ xs, Even x) : Even xs.sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.sum_cons]
    exact (h x (List.mem_cons_self ..)).add (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- Decoupling of distant defects in modulated `h`-periodic block configurations: removing the
last defect `D_last` and substituting `2 * (D_last.sum / (2 * h))` periodic `h`-blocks changes
the energy by `E_{N_S}(δ_S) - E_{M_S'' h}(h, ..., h)` up to `C * m_min ^ (1 - p)`, with `C`
depending only on `p`, `h`, and `D₀` (independent of `N`, `S`, and the `M_i`). -/
theorem energy_decoupling_estimate {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h)
    (D₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (initDefects : List (List ℕ)) (initCounts : List ℕ)
        (D_prev D_last : List ℕ) (M_prev M_last : ℕ),
        initDefects.length = initCounts.length →
        (∀ D ∈ D_prev :: D_last :: initDefects, Even D.length ∧ ∀ b ∈ D, 0 < b) →
        (∀ M ∈ M_prev :: M_last :: initCounts, Even M ∧ 0 < M) →
        (initDefects.map List.sum).sum + D_prev.sum + D_last.sum ≤ D₀ →
        ∀ m_min : ℕ, 0 < m_min → (∀ M ∈ M_prev :: M_last :: initCounts, m_min ≤ M) →
        let allDefects := initDefects ++ [D_prev, D_last]
        let allCounts := initCounts ++ [M_prev, M_last]
        let M_tot := initCounts.sum + M_prev + M_last
        let D_rest := (initDefects.map List.sum).sum + D_prev.sum
        let q_last := 2 * (D_last.sum / (2 * h))
        let q_rest := 2 * (D_rest / (2 * h))
        let defects' := initDefects ++ [D_prev]
        let counts' := initCounts ++ [M_prev + M_last + q_last]
        let M'_S := M_tot + q_rest
        let M''_S := M_tot + q_last + q_rest
        let B := modulatedBlocks h allDefects allCounts
        let B' := modulatedBlocks h defects' counts'
        let B_single := singleDefectBlocks h D_last M'_S
        let B_per := List.replicate M''_S h
        |energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
          (energy B_single.sum p J (stateOfBlocks B_single) -
            energy B_per.sum p J (stateOfBlocks B_per))| ≤ C * (m_min : ℝ) ^ (1 - p) := by
  let B₀ : ℝ := (D₀ : ℝ) + ((D₀ + 1 : ℕ) : ℝ) * h
  let K : ℝ := 3 * (B₀ + D₀ + 2 * h) ^ 2 + 2 * (B₀ + D₀ + h) ^ 2 +
    3 * (B₀ + h) ^ 2 + 3 * ((D₀ : ℝ) + h) ^ 2
  let C : ℝ := 2 * K * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * (h : ℝ) ^ (-p) + 1
  have hzeta_nn : 0 ≤ ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p) := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun initDefects initCounts D_prev D_last M_prev M_last
    hlen hD hM hsum m_min hm_pos hm_le ↦ ?_⟩
  dsimp only
  let B_A := modulatedBlocks h initDefects initCounts ++ D_prev
  let M_tot := initCounts.sum + M_prev + M_last
  let D_rest := (initDefects.map List.sum).sum + D_prev.sum
  let q_last := 2 * (D_last.sum / (2 * h))
  let q_rest := 2 * (D_rest / (2 * h))
  let M'_prev := M_prev + M_last + q_last
  let M'_S := M_tot + q_rest
  let M''_S := M_tot + q_last + q_rest
  let B := B_A ++ List.replicate M_prev h ++ D_last ++ List.replicate M_last h
  let B' := B_A ++ List.replicate M'_prev h
  let B_single := D_last ++ List.replicate M'_S h
  let B_per := List.replicate M''_S h
  have hB_eq : modulatedBlocks h (initDefects ++ [D_prev, D_last])
      (initCounts ++ [M_prev, M_last]) = B := by
    rw [modulatedBlocks_append h hlen]; simp [B, B_A, List.append_assoc]
  have hB'_eq : modulatedBlocks h (initDefects ++ [D_prev]) (initCounts ++ [M'_prev]) = B' := by
    rw [modulatedBlocks_append h hlen]; simp [B', B_A, List.append_assoc]
  rw [hB_eq, hB'_eq, singleDefectBlocks_def]
  obtain ⟨hDp_ev, hDp_pos⟩ := hD D_prev (List.mem_cons_self ..)
  obtain ⟨hDl_ev, hDl_pos⟩ := hD D_last (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hDi : ∀ D ∈ initDefects, Even D.length ∧ ∀ b ∈ D, 0 < b :=
    fun D h' ↦ hD D (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  obtain ⟨hMp_ev, hMp_pos⟩ := hM M_prev (List.mem_cons_self ..)
  obtain ⟨hMl_ev, hMl_pos⟩ := hM M_last (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hMi : ∀ M ∈ initCounts, Even M ∧ 0 < M :=
    fun M h' ↦ hM M (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  have hev_init_sum : Even initCounts.sum := even_list_sum fun M h' ↦ (hMi M h').1
  have hev_BA : Even B_A.length := by
    rw [List.length_append]
    exact (modulatedBlocks_even_length h (fun D h' ↦ (hDi D h').1) (fun M h' ↦ (hMi M h').1)).add
      hDp_ev
  have hpos_BA : ∀ b ∈ B_A, 0 < b := fun b hb ↦ by
    rcases List.mem_append.mp hb with h1 | h2
    · exact modulatedBlocks_pos hh (fun D h' ↦ (hDi D h').2) b h1
    · exact hDp_pos b h2
  have hpos_rep : ∀ (N : ℕ) b, b ∈ List.replicate N h → 0 < b := fun N b hb ↦ by
    rw [List.mem_replicate] at hb; exact hb.2 ▸ hh
  have hev_M'p : Even M'_prev := (hMp_ev.add hMl_ev).add (even_two_mul _)
  have hev_M'S : Even M'_S := ((hev_init_sum.add hMp_ev).add hMl_ev).add (even_two_mul _)
  have hev_M''S : Even M''_S := by
    rw [show M''_S = M_tot + 2 * (D_last.sum / (2 * h) + D_rest / (2 * h)) by
      dsimp [M''_S, M_tot, q_last, q_rest]; ring]
    exact ((hev_init_sum.add hMp_ev).add hMl_ev).add (even_two_mul _)
  have hMp_ev' := hMp_ev; have hMl_ev' := hMl_ev
  have hev_M'p' := hev_M'p; have hev_M'S' := hev_M'S; have hev_M''S' := hev_M''S
  obtain ⟨k₁, hk₁⟩ := hMp_ev'; obtain ⟨k₂, hk₂⟩ := hMl_ev'
  obtain ⟨k', hk'⟩ := hev_M'p'; obtain ⟨ks, hks⟩ := hev_M'S'; obtain ⟨kp, hkp⟩ := hev_M''S'
  have hk₁2 : M_prev = 2 * k₁ := by omega
  have hk₂2 : M_last = 2 * k₂ := by omega
  have hk'2 : M'_prev = 2 * k' := by omega
  have hks2 : M'_S = 2 * ks := by omega
  have hkp2 : M''_S = 2 * kp := by omega
  have hk₁0 : 0 < k₁ := by omega
  have hk₂0 : 0 < k₂ := by omega
  have hk'0 : 0 < k' := by omega
  have hks0 : 0 < ks := by omega
  have hkp0 : 0 < kp := by omega
  have hk_cancel : ((k₁ : ℝ) + k₂) - k' - ks + kp = 0 := by
    have hnat : 2 * (k₁ + k₂ + kp) = 2 * (k' + ks) := by
      dsimp [M'_prev, M'_S, M''_S, M_tot, q_last, q_rest] at hk'2 hks2 hkp2; omega
    have hnat' : k₁ + k₂ + kp = k' + ks := by omega
    have hr : ((k₁ + k₂ + kp : ℕ) : ℝ) = ((k' + ks : ℕ) : ℝ) := by exact_mod_cast hnat'
    push_cast at hr; linarith
  have hposB : ∀ b ∈ B, 0 < b := fun b hb ↦ by
    simp only [B, List.mem_append] at hb
    rcases hb with ((h1 | h2) | h3) | h4
    · exact hpos_BA b h1
    · exact hpos_rep _ b h2
    · exact hDl_pos b h3
    · exact hpos_rep _ b h4
  have hposB' : ∀ b ∈ B', 0 < b := fun b hb ↦ by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hpos_BA b h1
    · exact hpos_rep _ b h2
  have hposBs : ∀ b ∈ B_single, 0 < b := fun b hb ↦ by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hDl_pos b h1
    · exact hpos_rep _ b h2
  have hevB : Even B.length := by
    simp only [B, List.length_append, List.length_replicate]
    exact ((hev_BA.add hMp_ev).add hDl_ev).add hMl_ev
  have hevB' : Even B'.length := by
    rw [List.length_append, List.length_replicate]; exact hev_BA.add hev_M'p
  have hevBs : Even B_single.length := by
    rw [List.length_append, List.length_replicate]; exact hDl_ev.add hev_M'S
  have hevBp : Even B_per.length := by
    rw [List.length_replicate]; exact hev_M''S
  have hlenB : 2 ≤ B.length := by simp only [B, List.length_append, List.length_replicate]; omega
  have hlenB' : 2 ≤ B'.length := by simp only [B', List.length_append, List.length_replicate]; omega
  have hlenBs : 2 ≤ B_single.length := by
    simp only [B_single, List.length_append, List.length_replicate]; omega
  have hlenBp : 2 ≤ B_per.length := by simp only [B_per, List.length_replicate]; omega
  have hfer : energyFer B.sum J (stateOfBlocks B) - energyFer B'.sum J (stateOfBlocks B') -
      (energyFer B_single.sum J (stateOfBlocks B_single) -
        energyFer B_per.sum J (stateOfBlocks B_per)) = 0 := by
    rw [energyFer_stateOfBlocks hposB hevB hlenB J, energyFer_stateOfBlocks hposB' hevB' hlenB' J,
      energyFer_stateOfBlocks hposBs hevBs hlenBs J,
      energyFer_stateOfBlocks (hpos_rep M''_S) hevBp hlenBp J]
    simp only [B, B', B_single, List.sum_append, List.sum_replicate, smul_eq_mul,
      List.length_append, List.length_replicate, M'_prev, M'_S, M''_S, M_tot]
    push_cast; ring
  have hdiff_eq : energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
      (energy B_single.sum p J (stateOfBlocks B_single) -
        energy B_per.sum p J (stateOfBlocks B_per)) =
      energyAF B.sum p (stateOfBlocks B) - energyAF B'.sum p (stateOfBlocks B') -
      (energyAF B_single.sum p (stateOfBlocks B_single) -
        energyAF B_per.sum p (stateOfBlocks B_per)) := by
    simp only [energy_def]; linarith
  rw [hdiff_eq]
  have hBsum : 0 < B.sum := by
    have hmul : 0 < M_prev * h := Nat.mul_pos hMp_pos hh
    simp only [B, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hB'sum : 0 < B'.sum := by
    have hmul : 0 < M'_prev * h := Nat.mul_pos (by omega) hh
    simp only [B', List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hBssum : 0 < B_single.sum := by
    have hmul : 0 < M'_S * h := Nat.mul_pos (by omega) hh
    simp only [B_single, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hBpsum : 0 < B_per.sum := by
    have hmul : 0 < M''_S * h := Nat.mul_pos (by omega) hh
    simp only [B_per, List.sum_replicate, smul_eq_mul]; omega
  rw [energyAF_stateOfBlocks_eq_laplace hBsum hp, energyAF_stateOfBlocks_eq_laplace hB'sum hp,
    energyAF_stateOfBlocks_eq_laplace hBssum hp, energyAF_stateOfBlocks_eq_laplace hBpsum hp]
  let SB := blocksBools true B
  let SB' := blocksBools true B'
  let SBs := blocksBools true B_single
  let SBp := blocksBools true B_per
  have hintB :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hBsum : 0 < SB.length)
  have hintB' :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hB'sum : 0 < SB'.length)
  have hintBs :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hBssum : 0 < SBs.length)
  have hintBp :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hBpsum : 0 < SBp.length)
  let f : ℝ → ℝ := fun α ↦
    totalLaplace SB α - totalLaplace SB' α - (totalLaplace SBs α - totalLaplace SBp α)
  have hf_int : IntegrableOn (fun α ↦ α ^ (p - 1) * f α) (Ioi 0) := by
    have hfun : (fun α ↦ α ^ (p - 1) * f α) = fun α ↦
        (α ^ (p - 1) * totalLaplace SB α - α ^ (p - 1) * totalLaplace SB' α) -
          (α ^ (p - 1) * totalLaplace SBs α - α ^ (p - 1) * totalLaplace SBp α) := by
      ext α; dsimp [f]; ring
    rw [hfun]; exact (hintB.sub hintB').sub (hintBs.sub hintBp)
  have hint_comb : (2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SB α) -
      (2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SB' α) -
      ((2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SBs α) -
        (2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SBp α)) =
      (2 / Real.Gamma p) * ∫ α in Ioi 0, α ^ (p - 1) * f α := by
    have hsub1 := integral_sub hintB hintB'
    have hsub2 := integral_sub hintBs hintBp
    have hsub3 : (∫ α in Ioi 0,
          α ^ (p - 1) * totalLaplace SB α - α ^ (p - 1) * totalLaplace SB' α) -
        (∫ α in Ioi 0,
          α ^ (p - 1) * totalLaplace SBs α - α ^ (p - 1) * totalLaplace SBp α) =
        ∫ α in Ioi 0, (α ^ (p - 1) * totalLaplace SB α - α ^ (p - 1) * totalLaplace SB' α) -
          (α ^ (p - 1) * totalLaplace SBs α - α ^ (p - 1) * totalLaplace SBp α) :=
      (integral_sub (hintB.sub hintB') (hintBs.sub hintBp)).symm
    rw [← mul_sub, ← mul_sub, ← mul_sub]
    congr 1
    rw [← hsub1, ← hsub2, hsub3]
    refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_
    dsimp only [f]; ring
  rw [hint_comb]
  have hm_Mp : m_min ≤ M_prev := hm_le M_prev (List.mem_cons_self ..)
  have hm_Ml : m_min ≤ M_last := hm_le M_last (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hf_bd : ∀ α : ℝ, 0 < α → |f α| ≤ K *
      (Real.exp (-α) * Real.exp (-α * ((m_min : ℝ) * h)) /
        (1 - Real.exp (-α * ((m_min : ℝ) * h)))) := by
    intro α hα
    let A := blocksBools true B_A
    let U := blocksBools true D_last
    let V₁ := blocksBools true (List.replicate (2 * k₁) h)
    let V₂ := blocksBools true (List.replicate (2 * k₂) h)
    let V' := blocksBools true (List.replicate (2 * k') h)
    let Vs := blocksBools true (List.replicate (2 * ks) h)
    have hSB : SB = (A ++ V₁ ++ U) ++ V₂ := by
      have hev1 : Even (B_A ++ List.replicate M_prev h).length := by
        rw [List.length_append, List.length_replicate]; exact hev_BA.add hMp_ev
      have hev2 : Even (B_A ++ List.replicate M_prev h ++ D_last).length := by
        rw [List.length_append]; exact hev1.add hDl_ev
      simp only [SB, B]
      rw [blocksBools_append]; simp only [hev2, ↓reduceIte]
      rw [blocksBools_append]; simp only [hev1, ↓reduceIte]
      rw [blocksBools_append]; simp only [hev_BA, ↓reduceIte, hk₁2, hk₂2]; rfl
    have hSB' : SB' = A ++ V' := by
      simp only [SB', B', hk'2, blocksBools_append, hev_BA, ↓reduceIte]; rfl
    have hSBs : SBs = U ++ Vs := by
      simp only [SBs, B_single, hks2, blocksBools_append, hDl_ev, ↓reduceIte]; rfl
    have hSBp : totalLaplace SBp α = (kp : ℝ) * perQUnit h α := by
      simpa [SBp, B_per, hkp2] using totalLaplace_periodic hh hkp0 hα
    have hsplit : f α =
        (totalLaplace ((A ++ V₁ ++ U) ++ V₂) α - openQ (A ++ V₁ ++ U) α -
          (k₂ : ℝ) * perQUnit h α - defectExcess h (A ++ V₁ ++ U) α) +
        ((openQ (A ++ V₁ ++ U) α - openQ A α - openQ U α - (k₁ : ℝ) * perQUnit h α +
          defectExcess h (A ++ V₁ ++ U) α) - (defectExcess h A α + defectExcess h U α)) -
        (totalLaplace (A ++ V') α - openQ A α - (k' : ℝ) * perQUnit h α - defectExcess h A α) -
        (totalLaplace (U ++ Vs) α - openQ U α - (ks : ℝ) * perQUnit h α - defectExcess h U α) := by
      dsimp only [f]; rw [hSB, hSB', hSBs, hSBp]
      linear_combination perQUnit h α * hk_cancel
    have hA_le : maxLaplace A α ≤ B₀ := maxLaplace_modulatedPrefix_le h D₀ hlen hDi
      (fun M h' ↦ (hMi M h').1) (by omega) hα.le
    have hU_le : maxLaplace U α ≤ D₀ := (maxLaplace_le_length U hα.le).trans (by
      rw [blocksBools_length]; exact_mod_cast (by omega : D_last.sum ≤ D₀))
    have hAVU_le : maxLaplace (A ++ V₁ ++ U) α ≤ B₀ + D₀ + h := by
      have hV1 : maxLaplace V₁ α ≤ h := maxLaplace_periodic_le h (even_two_mul k₁) hα.le
      linarith [maxLaplace_append_le (A ++ V₁) U hα.le, maxLaplace_append_le A V₁ hα.le]
    have hb_V2 := twoSeg_excess_bound hh hk₂0 (A ++ V₁ ++ U) (by positivity) hα hAVU_le
    have hb_open :=
      @threeSeg_open_bound h k₁ A U B₀ (D₀ : ℝ) (by positivity) (Nat.cast_nonneg D₀) α hα hA_le
        hU_le
    have hb_V' := twoSeg_excess_bound hh hk'0 A (by positivity) hα hA_le
    have hb_Vs := twoSeg_excess_bound hh hks0 U (Nat.cast_nonneg D₀) hα hU_le
    let x₀ := Real.exp (-α * ((m_min : ℝ) * h))
    have hx₀_lt1 : x₀ < 1 := Real.exp_lt_one_iff.mpr
      (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hα (by positivity)))
    have h1mx₀ : 0 < 1 - x₀ := sub_pos.mpr hx₀_lt1
    have hexp_le : ∀ N : ℕ, m_min ≤ N →
        Real.exp (-α * (N * h : ℕ)) / (1 - Real.exp (-α * (N * h : ℕ))) ≤ x₀ / (1 - x₀) := by
      intro N hN
      refine exp_div_one_sub_mono (Real.exp_pos _).le ?_ hx₀_lt1
      apply Real.exp_le_exp.mpr
      have hmn : (m_min : ℝ) * h ≤ ((N * h : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right h hN
      exact mul_le_mul_of_nonpos_left hmn (by linarith)
    have hx₁_div : Real.exp (-α * (2 * k₁ * h : ℕ)) ≤ x₀ / (1 - x₀) := by
      have hx1_le : Real.exp (-α * (2 * k₁ * h : ℕ)) ≤ x₀ := by
        apply Real.exp_le_exp.mpr
        have hmn : (m_min : ℝ) * h ≤ ((2 * k₁ * h : ℕ) : ℝ) := by
          rw [← hk₁2]; exact_mod_cast Nat.mul_le_mul_right h hm_Mp
        exact mul_le_mul_of_nonpos_left hmn (by linarith)
      exact hx1_le.trans (le_div_self (Real.exp_pos _).le h1mx₀
        (by linarith [Real.exp_pos (-α * ((m_min : ℝ) * h))]))
    have hd_V2 : Real.exp (-α) * Real.exp (-α * (2 * k₂ * h : ℕ)) /
        (1 - Real.exp (-α * (2 * k₂ * h : ℕ))) ≤ Real.exp (-α) * x₀ / (1 - x₀) := by
      rw [mul_div_assoc, mul_div_assoc, ← hk₂2]
      exact mul_le_mul_of_nonneg_left (hexp_le M_last hm_Ml) (Real.exp_pos _).le
    have hd_open : Real.exp (-α) * Real.exp (-α * (2 * k₁ * h : ℕ)) ≤
        Real.exp (-α) * x₀ / (1 - x₀) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx₁_div (Real.exp_pos _).le
    have hd_V' : Real.exp (-α) * Real.exp (-α * (2 * k' * h : ℕ)) /
        (1 - Real.exp (-α * (2 * k' * h : ℕ))) ≤ Real.exp (-α) * x₀ / (1 - x₀) := by
      rw [mul_div_assoc, mul_div_assoc, ← hk'2]
      exact mul_le_mul_of_nonneg_left (hexp_le M'_prev (by dsimp [M'_prev]; omega))
        (Real.exp_pos _).le
    have hd_Vs : Real.exp (-α) * Real.exp (-α * (2 * ks * h : ℕ)) /
        (1 - Real.exp (-α * (2 * ks * h : ℕ))) ≤ Real.exp (-α) * x₀ / (1 - x₀) := by
      rw [mul_div_assoc, mul_div_assoc, ← hks2]
      exact mul_le_mul_of_nonneg_left (hexp_le M'_S (by dsimp [M'_S, M_tot]; omega))
        (Real.exp_pos _).le
    rw [hsplit]
    set t1 := totalLaplace ((A ++ V₁ ++ U) ++ V₂) α - openQ (A ++ V₁ ++ U) α -
      (k₂ : ℝ) * perQUnit h α - defectExcess h (A ++ V₁ ++ U) α
    set t2 := (openQ (A ++ V₁ ++ U) α - openQ A α - openQ U α - (k₁ : ℝ) * perQUnit h α +
      defectExcess h (A ++ V₁ ++ U) α) - (defectExcess h A α + defectExcess h U α)
    set t3 := totalLaplace (A ++ V') α - openQ A α - (k' : ℝ) * perQUnit h α - defectExcess h A α
    set t4 := totalLaplace (U ++ Vs) α - openQ U α - (ks : ℝ) * perQUnit h α - defectExcess h U α
    have htri : |t1 + t2 - t3 - t4| ≤ |t1| + |t2| + |t3| + |t4| := by
      linarith [abs_sub (t1 + t2 - t3) t4, abs_sub (t1 + t2) t3, abs_add_le t1 t2]
    have hb1' : |t1| ≤ 3 * (B₀ + D₀ + 2 * h) ^ 2 * (Real.exp (-α) * x₀ / (1 - x₀)) := by
      rw [show B₀ + D₀ + 2 * (h : ℝ) = B₀ + D₀ + h + h by ring]
      exact hb_V2.trans (mul_le_mul_of_nonneg_left hd_V2 (by positivity))
    have hb2' : |t2| ≤ 2 * (B₀ + D₀ + h) ^ 2 * (Real.exp (-α) * x₀ / (1 - x₀)) :=
      hb_open.trans (mul_le_mul_of_nonneg_left hd_open (by positivity))
    have hb3' : |t3| ≤ 3 * (B₀ + h) ^ 2 * (Real.exp (-α) * x₀ / (1 - x₀)) :=
      hb_V'.trans (mul_le_mul_of_nonneg_left hd_V' (by positivity))
    have hb4' : |t4| ≤ 3 * ((D₀ : ℝ) + h) ^ 2 * (Real.exp (-α) * x₀ / (1 - x₀)) :=
      hb_Vs.trans (mul_le_mul_of_nonneg_left hd_Vs (by positivity))
    dsimp only [K]; linarith
  have hdec := laplace_decay_integral_bound hp (L := (m_min : ℝ) * h) (K := K)
    (by positivity) (by positivity) hf_int hf_bd
  have hrpow : ((m_min : ℝ) * h) ^ (-p) = (h : ℝ) ^ (-p) * (m_min : ℝ) ^ (-p) := by
    rw [Real.mul_rpow (Nat.cast_nonneg m_min) (Nat.cast_nonneg h), mul_comm]
  have hm_pow_le : (m_min : ℝ) ^ (-p) ≤ (m_min : ℝ) ^ (1 - p) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hm_pos) (by linarith)
  have hm_pos' : 0 < (m_min : ℝ) ^ (-p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _
  rw [hrpow] at hdec
  have hC_ge : 2 * K * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * (h : ℝ) ^ (-p) ≤ C := by
    dsimp [C]; linarith
  calc |2 / Real.Gamma p * ∫ α in Ioi 0, α ^ (p - 1) * f α|
      ≤ C * (m_min : ℝ) ^ (-p) := hdec.trans (by
        calc 2 * K * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * ((h : ℝ) ^ (-p) * (m_min : ℝ) ^ (-p))
            = (2 * K * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * (h : ℝ) ^ (-p)) *
                (m_min : ℝ) ^ (-p) := by ring
          _ ≤ C * (m_min : ℝ) ^ (-p) := mul_le_mul_of_nonneg_right hC_ge hm_pos'.le)
    _ ≤ C * (m_min : ℝ) ^ (1 - p) := mul_le_mul_of_nonneg_left hm_pow_le (by positivity)

private theorem list_split_last_two {α : Type*} {xs : List α} {n : ℕ}
    (hlen : xs.length = n + 2) :
    ∃ (init : List α) (a b : α), xs = init ++ [a, b] ∧ init.length = n := by
  have hrlen : xs.reverse.length = n + 2 := by simpa using hlen
  cases hr1 : xs.reverse with
  | nil => simp [hr1] at hrlen
  | cons b rest1 =>
    cases hr2 : rest1 with
    | nil => simp [hr1, hr2] at hrlen
    | cons a rest2 =>
      refine ⟨rest2.reverse, a, b, ?_, ?_⟩
      · have hrev := congrArg List.reverse (hr2 ▸ hr1)
        simpa [List.append_assoc] using hrev
      · simp [hr1, hr2] at hrlen; simp [hrlen]

/-- Iterative decoupling of renormalized energies: applying `energy_decoupling_estimate` `S - 1`
times decouples a modulated `h`-periodic configuration with `S ≥ 1` defects into `S`
single-defect states `singleDefectBlocks h D_i M'_i` up to `C * S * m_min ^ (1 - p)`, with exact
integer site-count telescoping against `N * e(h)`. -/
theorem iterated_decoupling_renormalized {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h)
    (D₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (defects : List (List ℕ)) (periodicCounts : List ℕ),
        defects.length = periodicCounts.length →
        1 ≤ defects.length →
        (∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b) →
        (∀ M ∈ periodicCounts, Even M ∧ 0 < M) →
        (defects.map List.sum).sum ≤ D₀ →
        ∀ m_min : ℕ, 0 < m_min → (∀ M ∈ periodicCounts, m_min ≤ M) →
        ∃ M_single : List ℕ,
          M_single.length = defects.length ∧
          (∀ M' ∈ M_single,
            Even M' ∧ periodicCounts.sum ≤ M' ∧ M' ≤ periodicCounts.sum + D₀) ∧
          let B := modulatedBlocks h defects periodicCounts
          |(energy B.sum p J (stateOfBlocks B) -
              (B.sum : ℝ) * periodicEnergyPerSite p J h) -
            (List.zipWith (fun D M' ↦
              let Bs := singleDefectBlocks h D M'
              energy Bs.sum p J (stateOfBlocks Bs) -
                (Bs.sum : ℝ) * periodicEnergyPerSite p J h) defects M_single).sum| ≤
            C * (defects.length : ℝ) * (m_min : ℝ) ^ (1 - p) := by
  obtain ⟨C, hC0, hstep⟩ := energy_decoupling_estimate hp J hh D₀
  refine ⟨C, hC0, ?_⟩
  let F (Bs : List ℕ) : ℝ :=
    energy Bs.sum p J (stateOfBlocks Bs) - (Bs.sum : ℝ) * periodicEnergyPerSite p J h
  have hind : ∀ (k : ℕ) (defects : List (List ℕ)) (periodicCounts : List ℕ),
      defects.length = k + 1 →
      defects.length = periodicCounts.length →
      (∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b) →
      (∀ M ∈ periodicCounts, Even M ∧ 0 < M) →
      (defects.map List.sum).sum ≤ D₀ →
      ∀ m_min : ℕ, 0 < m_min → (∀ M ∈ periodicCounts, m_min ≤ M) →
      ∃ M_single : List ℕ,
        M_single.length = defects.length ∧
        (∀ M' ∈ M_single, Even M' ∧ periodicCounts.sum ≤ M' ∧
          M' ≤ periodicCounts.sum + (defects.map List.sum).sum) ∧
        |F (modulatedBlocks h defects periodicCounts) -
          (List.zipWith (fun D M' ↦ F (singleDefectBlocks h D M')) defects M_single).sum| ≤
          C * (k : ℝ) * (m_min : ℝ) ^ (1 - p) := by
    intro k
    induction k with
    | zero =>
      intro defects periodicCounts hlen1 hlen _ hM _ m_min _ _
      cases defects with
      | nil => simp at hlen1
      | cons D ds =>
        have hds : ds = [] := by
          simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at hlen1
          exact hlen1
        subst hds
        cases periodicCounts with
        | nil => simp at hlen
        | cons M ms =>
          have hms : ms = [] := List.length_eq_zero_iff.mp (Nat.succ_inj.mp hlen).symm
          subst hms
          refine ⟨[M], rfl, ?_, ?_⟩
          · intro M' hM'
            simp only [List.mem_singleton] at hM'
            rcases hM' with rfl
            exact ⟨(hM M' (List.mem_cons_self ..)).1, by simp, by simp⟩
          · simp [singleDefectBlocks_def]
    | succ k ih =>
      intro defects periodicCounts hlen2 hlen hD hM hsum m_min hm_pos hm_le
      obtain ⟨initD, D_prev, D_last, rfl, hinitD_len⟩ := list_split_last_two hlen2
      obtain ⟨initC, M_prev, M_last, rfl, hinitC_len⟩ :=
        list_split_last_two (hlen.symm.trans hlen2)
      have hlen_init : initD.length = initC.length := hinitD_len.trans hinitC_len.symm
      have hsum_eq : ((initD ++ [D_prev, D_last]).map List.sum).sum =
          (initD.map List.sum).sum + D_prev.sum + D_last.sum := by simp [Nat.add_assoc]
      rw [hsum_eq] at hsum
      have hD_mem : ∀ D ∈ D_prev :: D_last :: initD, Even D.length ∧ ∀ b ∈ D, 0 < b := by
        intro D hd; apply hD D
        simp only [List.mem_cons, List.mem_append] at hd ⊢; tauto
      have hM_mem : ∀ M ∈ M_prev :: M_last :: initC, Even M ∧ 0 < M := by
        intro M hm; apply hM M
        simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
      have hm_mem : ∀ M ∈ M_prev :: M_last :: initC, m_min ≤ M := by
        intro M hm; apply hm_le M
        simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
      let q_last := 2 * (D_last.sum / (2 * h))
      let D_rest := (initD.map List.sum).sum + D_prev.sum
      let q_rest := 2 * (D_rest / (2 * h))
      let M_tot := initC.sum + M_prev + M_last
      let M'_S := M_tot + q_rest
      let M''_S := M_tot + q_last + q_rest
      let defects' := initD ++ [D_prev]
      let counts' := initC ++ [M_prev + M_last + q_last]
      have hdec1 := hstep initD initC D_prev D_last M_prev M_last hlen_init hD_mem hM_mem hsum
        m_min hm_pos hm_mem
      have hq_le : ∀ n : ℕ, 2 * (n / (2 * h)) ≤ n := fun n ↦ by
        have := Nat.mul_div_le n (2 * h); nlinarith
      have hM'p_ev : Even (M_prev + M_last + q_last) :=
        ((hM_mem M_prev (List.mem_cons_self ..)).1.add
          (hM_mem M_last (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1).add
          (even_two_mul _)
      have hD' : ∀ D ∈ defects', Even D.length ∧ ∀ b ∈ D, 0 < b := fun D hd ↦ by
        apply hD D; simp only [defects', List.mem_append, List.mem_cons] at hd ⊢; tauto
      have hM' : ∀ M ∈ counts', Even M ∧ 0 < M := fun M hm ↦ by
        simp only [counts', List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hM M (List.mem_append_left _ hm)
        · exact ⟨hM'p_ev, by have := (hM_mem M_prev (List.mem_cons_self ..)).2; omega⟩
      have hm_le' : ∀ M ∈ counts', m_min ≤ M := fun M hm ↦ by
        simp only [counts', List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hm_le M (List.mem_append_left _ hm)
        · have := hm_mem M_prev (List.mem_cons_self ..); omega
      obtain ⟨Ms', hMs'_len, hMs'_bd, hMs'_est⟩ := ih defects' counts'
        (by simp [defects', hinitD_len]) (by simp [defects', counts', hlen_init])
        hD' hM' (by simp [defects']; omega) m_min hm_pos hm_le'
      refine ⟨Ms' ++ [M'_S], by simp [hMs'_len, defects', hinitD_len], ?_, ?_⟩
      · intro M' hM'_in
        have htot_eq : (initC ++ [M_prev, M_last]).sum = M_tot := by simp [M_tot, Nat.add_assoc]
        rw [htot_eq, hsum_eq]
        simp only [List.mem_append, List.mem_singleton] at hM'_in
        rcases hM'_in with hM'_in | rfl
        · obtain ⟨hev', hlo', hhi'⟩ := hMs'_bd M' hM'_in
          have hc'_sum : counts'.sum = M_tot + q_last := by simp [counts', M_tot, Nat.add_assoc]
          have hd'_sum : (defects'.map List.sum).sum = D_rest := by simp [defects', D_rest]
          rw [hc'_sum] at hlo' hhi'; rw [hd'_sum] at hhi'
          exact ⟨hev', by omega, by have := hq_le D_last.sum; omega⟩
        · have hev_tot : Even M_tot :=
            ((even_list_sum fun M hm ↦ (hM M (List.mem_append_left _ hm)).1).add
              (hM_mem M_prev (List.mem_cons_self ..)).1).add
              (hM_mem M_last (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
          exact ⟨hev_tot.add (even_two_mul _),
            by dsimp [M'_S]; omega, by have := hq_le D_rest; dsimp [M'_S, D_rest]; omega⟩
      · let B := modulatedBlocks h (initD ++ [D_prev, D_last]) (initC ++ [M_prev, M_last])
        let B' := modulatedBlocks h defects' counts'
        let Bs := singleDefectBlocks h D_last M'_S
        let Bp := List.replicate M''_S h
        have hev_M'' : Even M''_S := by
          have hev_tot : Even M_tot :=
            ((even_list_sum fun M hm ↦ (hM M (List.mem_append_left _ hm)).1).add
              (hM_mem M_prev (List.mem_cons_self ..)).1).add
              (hM_mem M_last (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
          rw [show M''_S = M_tot + 2 * (D_last.sum / (2 * h) + D_rest / (2 * h)) by
            dsimp [M''_S, M_tot, q_last, q_rest]; ring]
          exact hev_tot.add (even_two_mul _)
        have hBp_pos : 0 < M''_S := by
          have := (hM_mem M_prev (List.mem_cons_self ..)).2; dsimp [M''_S, M_tot]; omega
        have hBp_en : energy Bp.sum p J (stateOfBlocks Bp) =
            (Bp.sum : ℝ) * periodicEnergyPerSite p J h :=
          energy_periodic_blocks_eq hh hev_M'' hBp_pos hp J
        have hsite_tel : (B.sum : ℝ) = (B'.sum : ℝ) + (Bs.sum : ℝ) - (Bp.sum : ℝ) := by
          have h1 := modulatedBlocks_sum h (defects := initD ++ [D_prev, D_last])
            (periodicCounts := initC ++ [M_prev, M_last]) (by simp [hlen_init])
          have h2 := modulatedBlocks_sum h (defects := defects') (periodicCounts := counts')
            (by simp [defects', counts', hlen_init])
          change (B.sum : ℝ) = _
          simp only [B, B', Bs, Bp, h1, h2, singleDefectBlocks_sum, List.sum_replicate,
            smul_eq_mul, defects', counts', M'_S, M''_S, M_tot]
          simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil]
          push_cast; ring
        have hF_step : F B - F B' - F Bs =
            energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
              (energy Bs.sum p J (stateOfBlocks Bs) - energy Bp.sum p J (stateOfBlocks Bp)) := by
          dsimp only [F]; rw [hBp_en, hsite_tel]; ring
        have hzip_split : (List.zipWith (fun D M' ↦ F (singleDefectBlocks h D M'))
            (initD ++ [D_prev, D_last]) (Ms' ++ [M'_S])).sum =
            (List.zipWith (fun D M' ↦ F (singleDefectBlocks h D M')) defects' Ms').sum + F Bs := by
          have hsplit_D : initD ++ [D_prev, D_last] = defects' ++ [D_last] := by
            simp [defects', List.append_assoc]
          have hlen' : defects'.length = Ms'.length := hMs'_len.symm
          rw [hsplit_D, List.zipWith_append (by exact hlen')]
          simp [Bs]
        rw [hzip_split]
        have htri : |F B - ((List.zipWith (fun D M' ↦ F (singleDefectBlocks h D M'))
            defects' Ms').sum + F Bs)| ≤ |F B - F B' - F Bs| +
            |F B' - (List.zipWith (fun D M' ↦ F (singleDefectBlocks h D M'))
              defects' Ms').sum| := by
          have heq : F B - ((List.zipWith (fun D M' ↦ F (singleDefectBlocks h D M'))
              defects' Ms').sum + F Bs) = (F B - F B' - F Bs) +
              (F B' - (List.zipWith (fun D M' ↦ F (singleDefectBlocks h D M'))
                defects' Ms').sum) := by ring
          rw [heq]; exact abs_add_le _ _
        rw [hF_step] at htri
        push_cast
        linarith
  intro defects periodicCounts hlen h1 hD hM hsum m_min hm_pos hm_le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨Ms, hMs_len, hMs_bd, hMs_est⟩ :=
    hind k defects periodicCounts hk hlen hD hM hsum m_min hm_pos hm_le
  refine ⟨Ms, hMs_len, fun M' hM' ↦ ?_, ?_⟩
  · obtain ⟨hev, hlo, hhi⟩ := hMs_bd M' hM'
    exact ⟨hev, hlo, hhi.trans (Nat.add_le_add_left hsum _)⟩
  · have hle_k : (k : ℝ) ≤ (defects.length : ℝ) := by rw [hk]; push_cast; linarith
    have hpow_nn : 0 ≤ (m_min : ℝ) ^ (1 - p) := Real.rpow_nonneg (Nat.cast_nonneg m_min) _
    exact hMs_est.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle_k hC0.le) hpow_nn)

end Papers.arxiv_2503_16230

end
