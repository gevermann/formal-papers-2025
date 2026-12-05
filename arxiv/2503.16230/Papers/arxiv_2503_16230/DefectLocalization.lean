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
# Localization Estimates for Modulated and Single-Defect Spin Configurations

This module proves Lemma 3.5 and its modulated-prefix
decomposition (`modulated_lastBlock_localization`), bounding the energy change when extending
the final `h`-periodic run from `M` to `M' ≥ M` blocks uniformly by `O(M ^ (-p))` (and
`O(M ^ (-p) * M')`).

## Main declarations

* `modulated_lastBlock_localization`: uniform `C * M ^ (-p)` last-block localization for arbitrary
  modulated `h`-periodic prefixes with total defect length `≤ D₀`.
* `singleDefect_localization_sharp`, `singleDefect_localization_renormalized_sharp`: sharp
  `O(M ^ (-p))` localization for `singleDefectBlocks h D M`.
* `singleDefect_localization`, `singleDefect_localization_renormalized`: stated Lemma 3.5
  `O(M ^ (-p) * M')` raw and renormalized localization estimates.

## Source correspondence

* Compiled lines 567–592 of `BraCar.tex` (`arXiv:2503.16230v1`):
  Lemma 3.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open MeasureTheory ProbabilityTheory Set

private theorem prefix_periodic_localization {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) {B_pre : List ℕ} (hev_pre : Even B_pre.length)
    (hpos_pre : ∀ b ∈ B_pre, 0 < b)
    (hLap : ∀ α : ℝ, 0 < α → maxLaplace (blocksBools true B_pre) α ≤ B₀)
    {M M' : ℕ} (hM : Even M) (hM' : Even M') (hM0 : 0 < M) (hMM' : M ≤ M') :
    let B := B_pre ++ List.replicate M h
    let B' := B_pre ++ List.replicate M' h
    let P_M := List.replicate M h
    let P_M' := List.replicate M' h
    let C := 12 * (B₀ + h) ^ 2 * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * (h : ℝ) ^ (-p) + 1
    |energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
      (energy P_M.sum p J (stateOfBlocks P_M) -
        energy P_M'.sum p J (stateOfBlocks P_M'))| ≤ C * (M : ℝ) ^ (-p) := by
  dsimp only
  have hM_ev := hM; have hM'_ev := hM'
  obtain ⟨k, hk⟩ := hM_ev; obtain ⟨k', hk'⟩ := hM'_ev
  have hk2 : M = 2 * k := by omega
  have hk'2 : M' = 2 * k' := by omega
  have hk0 : 0 < k := by omega
  have hk'0 : 0 < k' := by omega
  let B := B_pre ++ List.replicate M h
  let B' := B_pre ++ List.replicate M' h
  let P_M := List.replicate M h
  let P_M' := List.replicate M' h
  have hpos_rep : ∀ (K : ℕ) b, b ∈ List.replicate K h → 0 < b := fun K b hb ↦ by
    rw [List.mem_replicate] at hb; exact hb.2 ▸ hh
  have hposB : ∀ b ∈ B, 0 < b := fun b hb ↦ by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hpos_pre b h1
    · exact hpos_rep M b h2
  have hposB' : ∀ b ∈ B', 0 < b := fun b hb ↦ by
    rcases List.mem_append.mp hb with h1 | h2
    · exact hpos_pre b h1
    · exact hpos_rep M' b h2
  have hevB : Even B.length := by
    rw [List.length_append, List.length_replicate]; exact hev_pre.add hM
  have hevB' : Even B'.length := by
    rw [List.length_append, List.length_replicate]; exact hev_pre.add hM'
  have hlenB : 2 ≤ B.length := by simp only [B, List.length_append, List.length_replicate]; omega
  have hlenB' : 2 ≤ B'.length := by simp only [B', List.length_append, List.length_replicate]; omega
  have hlenM : 2 ≤ P_M.length := by simp only [P_M, List.length_replicate]; omega
  have hlenM' : 2 ≤ P_M'.length := by simp only [P_M', List.length_replicate]; omega
  have hfer : energyFer B.sum J (stateOfBlocks B) - energyFer B'.sum J (stateOfBlocks B') -
      (energyFer P_M.sum J (stateOfBlocks P_M) -
        energyFer P_M'.sum J (stateOfBlocks P_M')) = 0 := by
    rw [energyFer_stateOfBlocks hposB hevB hlenB J, energyFer_stateOfBlocks hposB' hevB' hlenB' J,
      energyFer_stateOfBlocks (hpos_rep M) (by rw [List.length_replicate]; exact hM)
        hlenM J,
      energyFer_stateOfBlocks (hpos_rep M') (by rw [List.length_replicate]; exact hM')
        hlenM' J]
    simp only [B, B', List.sum_append, List.sum_replicate, smul_eq_mul, List.length_append,
      List.length_replicate]
    push_cast; ring
  have hdiff_eq : energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
      (energy P_M.sum p J (stateOfBlocks P_M) - energy P_M'.sum p J (stateOfBlocks P_M')) =
      energyAF B.sum p (stateOfBlocks B) - energyAF B'.sum p (stateOfBlocks B') -
      (energyAF P_M.sum p (stateOfBlocks P_M) - energyAF P_M'.sum p (stateOfBlocks P_M')) := by
    simp only [energy_def]; linarith
  rw [hdiff_eq]
  have hBsum : 0 < B.sum := by
    have hmul : 0 < M * h := Nat.mul_pos hM0 hh
    simp only [B, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hB'sum : 0 < B'.sum := by
    have hmul : 0 < M' * h := Nat.mul_pos (by omega) hh
    simp only [B', List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hPMsum : 0 < P_M.sum := by
    have hmul : 0 < M * h := Nat.mul_pos hM0 hh
    simp only [P_M, List.sum_replicate, smul_eq_mul]; omega
  have hPM'sum : 0 < P_M'.sum := by
    have hmul : 0 < M' * h := Nat.mul_pos (by omega) hh
    simp only [P_M', List.sum_replicate, smul_eq_mul]; omega
  rw [energyAF_stateOfBlocks_eq_laplace hBsum hp, energyAF_stateOfBlocks_eq_laplace hB'sum hp,
    energyAF_stateOfBlocks_eq_laplace hPMsum hp, energyAF_stateOfBlocks_eq_laplace hPM'sum hp]
  let SB := blocksBools true B
  let SB' := blocksBools true B'
  let SM := blocksBools true P_M
  let SM' := blocksBools true P_M'
  have hintB :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hBsum : 0 < SB.length)
  have hintB' :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hB'sum : 0 < SB'.length)
  have hintM :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hPMsum : 0 < SM.length)
  have hintM' :=
    integrableOn_totalLaplace hp (by rw [blocksBools_length]; exact hPM'sum : 0 < SM'.length)
  let f : ℝ → ℝ := fun α ↦
    totalLaplace SB α - totalLaplace SB' α - (totalLaplace SM α - totalLaplace SM' α)
  have hf_int : IntegrableOn (fun α ↦ α ^ (p - 1) * f α) (Ioi 0) := by
    have hfun : (fun α ↦ α ^ (p - 1) * f α) = fun α ↦
        (α ^ (p - 1) * totalLaplace SB α - α ^ (p - 1) * totalLaplace SB' α) -
          (α ^ (p - 1) * totalLaplace SM α - α ^ (p - 1) * totalLaplace SM' α) := by
      ext α; dsimp [f]; ring
    rw [hfun]; exact (hintB.sub hintB').sub (hintM.sub hintM')
  have hint_comb : (2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SB α) -
      (2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SB' α) -
      ((2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SM α) -
        (2 / Real.Gamma p) * (∫ α in Ioi 0, α ^ (p - 1) * totalLaplace SM' α)) =
      (2 / Real.Gamma p) * ∫ α in Ioi 0, α ^ (p - 1) * f α := by
    have hsub1 := integral_sub hintB hintB'
    have hsub2 := integral_sub hintM hintM'
    have hsub3 : (∫ α in Ioi 0,
          α ^ (p - 1) * totalLaplace SB α - α ^ (p - 1) * totalLaplace SB' α) -
        (∫ α in Ioi 0,
          α ^ (p - 1) * totalLaplace SM α - α ^ (p - 1) * totalLaplace SM' α) =
        ∫ α in Ioi 0, (α ^ (p - 1) * totalLaplace SB α - α ^ (p - 1) * totalLaplace SB' α) -
          (α ^ (p - 1) * totalLaplace SM α - α ^ (p - 1) * totalLaplace SM' α) :=
      (integral_sub (hintB.sub hintB') (hintM.sub hintM')).symm
    rw [← mul_sub, ← mul_sub, ← mul_sub]
    congr 1
    rw [← hsub1, ← hsub2, hsub3]
    refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_
    dsimp only [f]; ring
  rw [hint_comb]
  have hf_bd : ∀ α : ℝ, 0 < α → |f α| ≤ 6 * (B₀ + h) ^ 2 *
      (Real.exp (-α) * Real.exp (-α * ((M : ℝ) * h)) / (1 - Real.exp (-α * ((M : ℝ) * h)))) := by
    intro α hα
    let W := blocksBools true B_pre
    have hSB : SB = W ++ blocksBools true (List.replicate (2 * k) h) := by
      simp only [SB, B, hk2, blocksBools_append, hev_pre, ↓reduceIte]; rfl
    have hSB' : SB' = W ++ blocksBools true (List.replicate (2 * k') h) := by
      simp only [SB', B', hk'2, blocksBools_append, hev_pre, ↓reduceIte]; rfl
    have hSM : totalLaplace SM α = (k : ℝ) * perQUnit h α := by
      simpa [SM, P_M, hk2] using totalLaplace_periodic hh hk0 hα
    have hSM' : totalLaplace SM' α = (k' : ℝ) * perQUnit h α := by
      simpa [SM', P_M', hk'2] using totalLaplace_periodic hh hk'0 hα
    have hsplit : f α =
        (totalLaplace (W ++ blocksBools true (List.replicate (2 * k) h)) α - openQ W α -
          (k : ℝ) * perQUnit h α - defectExcess h W α) -
        (totalLaplace (W ++ blocksBools true (List.replicate (2 * k') h)) α - openQ W α -
          (k' : ℝ) * perQUnit h α - defectExcess h W α) := by
      dsimp only [f]; rw [hSB, hSB', hSM, hSM']; ring
    have hb1 := twoSeg_excess_bound hh hk0 W hB₀ hα (hLap α hα)
    have hb2 := twoSeg_excess_bound hh hk'0 W hB₀ hα (hLap α hα)
    have hx_le : Real.exp (-α * (2 * k' * h : ℕ)) ≤ Real.exp (-α * (2 * k * h : ℕ)) := by
      apply Real.exp_le_exp.mpr
      have : (2 * k * h : ℝ) ≤ (2 * k' * h : ℝ) := by
        exact_mod_cast (by nlinarith : 2 * k * h ≤ 2 * k' * h)
      push_cast; nlinarith
    have hx_lt1 : Real.exp (-α * (2 * k * h : ℕ)) < 1 := Real.exp_lt_one_iff.mpr
      (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hα (Nat.cast_pos.mpr (by positivity))))
    have hmono := exp_div_one_sub_mono (Real.exp_pos _).le hx_le hx_lt1
    have hcastM : Real.exp (-α * (2 * k * h : ℕ)) = Real.exp (-α * ((M : ℝ) * h)) := by
      rw [← hk2]; push_cast; rfl
    have hm : Real.exp (-α) * Real.exp (-α * (2 * k' * h : ℕ)) /
        (1 - Real.exp (-α * (2 * k' * h : ℕ))) ≤
        Real.exp (-α) * Real.exp (-α * (2 * k * h : ℕ)) /
          (1 - Real.exp (-α * (2 * k * h : ℕ))) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    rw [hsplit]
    calc |(totalLaplace (W ++ blocksBools true (List.replicate (2 * k) h)) α - openQ W α -
            (k : ℝ) * perQUnit h α - defectExcess h W α) -
          (totalLaplace (W ++ blocksBools true (List.replicate (2 * k') h)) α - openQ W α -
            (k' : ℝ) * perQUnit h α - defectExcess h W α)|
        ≤ 3 * (B₀ + h) ^ 2 *
            (Real.exp (-α) * Real.exp (-α * (2 * k * h : ℕ)) /
              (1 - Real.exp (-α * (2 * k * h : ℕ)))) +
          3 * (B₀ + h) ^ 2 *
            (Real.exp (-α) * Real.exp (-α * (2 * k' * h : ℕ)) /
              (1 - Real.exp (-α * (2 * k' * h : ℕ)))) :=
          (abs_sub _ _).trans (add_le_add hb1 hb2)
      _ ≤ 3 * (B₀ + h) ^ 2 *
            (Real.exp (-α) * Real.exp (-α * (2 * k * h : ℕ)) /
              (1 - Real.exp (-α * (2 * k * h : ℕ)))) +
          3 * (B₀ + h) ^ 2 *
            (Real.exp (-α) * Real.exp (-α * (2 * k * h : ℕ)) /
              (1 - Real.exp (-α * (2 * k * h : ℕ)))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))
      _ = 6 * (B₀ + h) ^ 2 *
            (Real.exp (-α) * Real.exp (-α * ((M : ℝ) * h)) /
              (1 - Real.exp (-α * ((M : ℝ) * h)))) := by rw [← hcastM]; ring
  have hdec := laplace_decay_integral_bound hp (L := (M : ℝ) * h)
    (K := 6 * (B₀ + h) ^ 2) (by positivity) (by positivity) hf_int hf_bd
  have hrpow : ((M : ℝ) * h) ^ (-p) = (h : ℝ) ^ (-p) * (M : ℝ) ^ (-p) := by
    rw [Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg h), mul_comm]
  have hMp_pos : 0 < (M : ℝ) ^ (-p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM0) _
  rw [hrpow] at hdec
  linarith

/-- Uniform last-block localization for modulated `h`-periodic configurations: changing the last
periodic block count from `M` to `M' ≥ M` changes the energy (relative to pure `h`-periodic states)
and the `e(h)`-renormalized energy by at most `C * M ^ (-p)` with `C` depending only on `p`, `h`,
and `D₀` (independent of `initCounts`, `M`, and `M'`). -/
theorem modulated_lastBlock_localization {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h)
    (D₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (initDefects : List (List ℕ)) (initCounts : List ℕ) (D_last : List ℕ) (M M' : ℕ),
        initDefects.length = initCounts.length →
        (∀ D ∈ D_last :: initDefects, Even D.length ∧ ∀ b ∈ D, 0 < b) →
        (∀ K ∈ initCounts, Even K ∧ 0 < K) →
        (initDefects.map List.sum).sum + D_last.sum ≤ D₀ →
        Even M → Even M' → 0 < M → M ≤ M' →
        let B := modulatedBlocks h (initDefects ++ [D_last]) (initCounts ++ [M])
        let B' := modulatedBlocks h (initDefects ++ [D_last]) (initCounts ++ [M'])
        let P_M := List.replicate M h
        let P_M' := List.replicate M' h
        |energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
          (energy P_M.sum p J (stateOfBlocks P_M) -
            energy P_M'.sum p J (stateOfBlocks P_M'))| ≤ C * (M : ℝ) ^ (-p) ∧
        |(energy B.sum p J (stateOfBlocks B) -
            (B.sum : ℝ) * periodicEnergyPerSite p J h) -
          (energy B'.sum p J (stateOfBlocks B') -
            (B'.sum : ℝ) * periodicEnergyPerSite p J h)| ≤ C * (M : ℝ) ^ (-p) := by
  let B₀ : ℝ := (D₀ : ℝ) + ((D₀ + 1 : ℕ) : ℝ) * h
  let C : ℝ := 12 * (B₀ + h) ^ 2 * (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p)) * (h : ℝ) ^ (-p) + 1
  have hzeta_nn : 0 ≤ ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ p) := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun initDefects initCounts D_last M M' hlen hD hK hsum
    hM hM' hM0 hMM' ↦ ?_⟩
  let B_pre := modulatedBlocks h initDefects initCounts ++ D_last
  have hB_eq : modulatedBlocks h (initDefects ++ [D_last]) (initCounts ++ [M]) =
      B_pre ++ List.replicate M h := by
    rw [modulatedBlocks_append h hlen]; simp [B_pre, List.append_assoc]
  have hB'_eq : modulatedBlocks h (initDefects ++ [D_last]) (initCounts ++ [M']) =
      B_pre ++ List.replicate M' h := by
    rw [modulatedBlocks_append h hlen]; simp [B_pre, List.append_assoc]
  have hev_pre : Even B_pre.length := by
    rw [List.length_append]
    exact (modulatedBlocks_even_length h
      (fun D hD' ↦ (hD D (List.mem_cons_of_mem _ hD')).1)
      (fun K hK' ↦ (hK K hK').1)).add (hD D_last (List.mem_cons_self ..)).1
  have hpos_pre : ∀ b ∈ B_pre, 0 < b := fun b hb ↦ by
    rcases List.mem_append.mp hb with h1 | h2
    · exact modulatedBlocks_pos hh (fun D hD' ↦ (hD D (List.mem_cons_of_mem _ hD')).2) b h1
    · exact (hD D_last (List.mem_cons_self ..)).2 b h2
  have hLap : ∀ α : ℝ, 0 < α → maxLaplace (blocksBools true B_pre) α ≤ B₀ := fun α hα ↦
    maxLaplace_modulatedPrefix_le h D₀ hlen
      (fun D hD' ↦ hD D (List.mem_cons_of_mem _ hD'))
      (fun K hK' ↦ (hK K hK').1) hsum hα.le
  have hraw := prefix_periodic_localization hp J hh (by positivity : 0 ≤ B₀) hev_pre hpos_pre hLap
    hM hM' hM0 hMM'
  dsimp only
  rw [hB_eq, hB'_eq]
  refine ⟨hraw, ?_⟩
  have hperM := energy_periodic_blocks_eq hh hM hM0 hp J
  have hperM' := energy_periodic_blocks_eq hh hM' (hM0.trans_le hMM') hp J
  have hrenorm : (energy (B_pre ++ List.replicate M h).sum p J
        (stateOfBlocks (B_pre ++ List.replicate M h)) -
      ((B_pre ++ List.replicate M h).sum : ℝ) * periodicEnergyPerSite p J h) -
      (energy (B_pre ++ List.replicate M' h).sum p J
        (stateOfBlocks (B_pre ++ List.replicate M' h)) -
      ((B_pre ++ List.replicate M' h).sum : ℝ) * periodicEnergyPerSite p J h) =
      energy (B_pre ++ List.replicate M h).sum p J
        (stateOfBlocks (B_pre ++ List.replicate M h)) -
      energy (B_pre ++ List.replicate M' h).sum p J
        (stateOfBlocks (B_pre ++ List.replicate M' h)) -
      (energy (List.replicate M h).sum p J (stateOfBlocks (List.replicate M h)) -
        energy (List.replicate M' h).sum p J (stateOfBlocks (List.replicate M' h))) := by
    rw [hperM, hperM']
    simp only [List.sum_append, Nat.cast_add]; ring
  rwa [hrenorm]

/-- Sharp single-defect localization: extending the `h`-periodic part of
`singleDefectBlocks h D M` from `M` to `M' ≥ M` changes the energy relative to pure `h`-periodic
states by at most `C * M ^ (-p)`, independent of `M'`. -/
theorem singleDefect_localization_sharp {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h)
    (D₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : List ℕ) (M M' : ℕ),
        Even D.length → (∀ b ∈ D, 0 < b) → D.sum ≤ D₀ →
        Even M → Even M' → 0 < M → M ≤ M' →
        let B := singleDefectBlocks h D M
        let B' := singleDefectBlocks h D M'
        let P_M := List.replicate M h
        let P_M' := List.replicate M' h
        |energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
          (energy P_M.sum p J (stateOfBlocks P_M) -
            energy P_M'.sum p J (stateOfBlocks P_M'))| ≤ C * (M : ℝ) ^ (-p) := by
  obtain ⟨C, hC0, hloc⟩ := modulated_lastBlock_localization hp J hh D₀
  refine ⟨C, hC0, fun D M M' hDeven hDpos hDsum hM hM' hM0 hMM' ↦ ?_⟩
  have h1 := (hloc [] [] D M M' rfl
    (fun D' hD' ↦ by simp only [List.mem_singleton] at hD'; exact hD' ▸ ⟨hDeven, hDpos⟩)
    (by simp) (by simpa using hDsum) hM hM' hM0 hMM').1
  have hb1 : modulatedBlocks h ([] ++ [D]) ([] ++ [M]) = singleDefectBlocks h D M := by
    simp [singleDefectBlocks_def]
  have hb2 : modulatedBlocks h ([] ++ [D]) ([] ++ [M']) = singleDefectBlocks h D M' := by
    simp [singleDefectBlocks_def]
  dsimp only; rwa [← hb1, ← hb2]

/-- Sharp renormalized single-defect localization: extending the `h`-periodic part of
`singleDefectBlocks h D M` from `M` to `M' ≥ M` changes `E_N(δ) - N * e(h)` by at most
`C * M ^ (-p)`, independent of `M'`. -/
theorem singleDefect_localization_renormalized_sharp {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ}
    (hh : 0 < h) (D₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : List ℕ) (M M' : ℕ),
        Even D.length → (∀ b ∈ D, 0 < b) → D.sum ≤ D₀ →
        Even M → Even M' → 0 < M → M ≤ M' →
        let B := singleDefectBlocks h D M
        let B' := singleDefectBlocks h D M'
        |(energy B.sum p J (stateOfBlocks B) -
            (B.sum : ℝ) * periodicEnergyPerSite p J h) -
          (energy B'.sum p J (stateOfBlocks B') -
            (B'.sum : ℝ) * periodicEnergyPerSite p J h)| ≤ C * (M : ℝ) ^ (-p) := by
  obtain ⟨C, hC0, hloc⟩ := modulated_lastBlock_localization hp J hh D₀
  refine ⟨C, hC0, fun D M M' hDeven hDpos hDsum hM hM' hM0 hMM' ↦ ?_⟩
  have h1 := (hloc [] [] D M M' rfl
    (fun D' hD' ↦ by simp only [List.mem_singleton] at hD'; exact hD' ▸ ⟨hDeven, hDpos⟩)
    (by simp) (by simpa using hDsum) hM hM' hM0 hMM').2
  have hb1 : modulatedBlocks h ([] ++ [D]) ([] ++ [M]) = singleDefectBlocks h D M := by
    simp [singleDefectBlocks_def]
  have hb2 : modulatedBlocks h ([] ++ [D]) ([] ++ [M']) = singleDefectBlocks h D M' := by
    simp [singleDefectBlocks_def]
  dsimp only; rwa [← hb1, ← hb2]

/-- Single-defect localization with `C * M ^ (-p) * M'` upper bound for `0 < M < M'`. -/
theorem singleDefect_localization {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h) (D₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : List ℕ) (M M' : ℕ),
        Even D.length → (∀ b ∈ D, 0 < b) → D.sum ≤ D₀ →
        Even M → Even M' → 0 < M → M < M' →
        let B := singleDefectBlocks h D M
        let B' := singleDefectBlocks h D M'
        let P_M := List.replicate M h
        let P_M' := List.replicate M' h
        |energy B.sum p J (stateOfBlocks B) - energy B'.sum p J (stateOfBlocks B') -
          (energy P_M.sum p J (stateOfBlocks P_M) -
            energy P_M'.sum p J (stateOfBlocks P_M'))| ≤ C * (M : ℝ) ^ (-p) * (M' : ℝ) := by
  obtain ⟨C, hC0, hsharp⟩ := singleDefect_localization_sharp hp J hh D₀
  refine ⟨C, hC0, fun D M M' hDeven hDpos hDsum hM hM' hM0 hMM' ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (M' : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hpos : 0 ≤ C * (M : ℝ) ^ (-p) :=
    mul_nonneg hC0.le (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  exact (hsharp D M M' hDeven hDpos hDsum hM hM' hM0 hMM'.le).trans
    (le_mul_of_one_le_right hpos h1)

/-- Renormalized single-defect localization with `C * M ^ (-p) * M'` upper bound
(`|(E_N(δ) - N * e(h)) - (E_{N'}(δ') - N' * e(h))| ≤ C * M ^ (-p) * M'` for `0 < M < M'`). -/
theorem singleDefect_localization_renormalized {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h)
    (D₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : List ℕ) (M M' : ℕ),
        Even D.length → (∀ b ∈ D, 0 < b) → D.sum ≤ D₀ →
        Even M → Even M' → 0 < M → M < M' →
        let B := singleDefectBlocks h D M
        let B' := singleDefectBlocks h D M'
        |(energy B.sum p J (stateOfBlocks B) -
            (B.sum : ℝ) * periodicEnergyPerSite p J h) -
          (energy B'.sum p J (stateOfBlocks B') -
            (B'.sum : ℝ) * periodicEnergyPerSite p J h)| ≤ C * (M : ℝ) ^ (-p) * (M' : ℝ) := by
  obtain ⟨C, hC0, hsharp⟩ := singleDefect_localization_renormalized_sharp hp J hh D₀
  refine ⟨C, hC0, fun D M M' hDeven hDpos hDsum hM hM' hM0 hMM' ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (M' : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hpos : 0 ≤ C * (M : ℝ) ^ (-p) :=
    mul_nonneg hC0.le (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  exact (hsharp D M M' hDeven hDpos hDsum hM hM' hM0 hMM'.le).trans
    (le_mul_of_one_le_right hpos h1)

end Papers.arxiv_2503_16230

end
