/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, Gargi Lather, R. Balaji,
   "Trees with extremal Laplacian eigenvalue multiplicity", arXiv:2507.15472v1,
   https://arxiv.org/abs/2507.15472, DOI: https://doi.org/10.1016/j.disc.2026.115314.
   Original paper copyright (c) 2025 Vinayak Gupta, Gargi Lather, R. Balaji, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.TreeLaplacian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Necessity of Pendant-Distance Congruences and Odd-Ratio Eigenvalue Form

This module proves the necessity half of the Gupta–Lather–Balaji characterization of finite
non-path trees admitting a Laplacian eigenvalue of extremal multiplicity `T.leaves.card - 1`.
Specifically, if `T` is a finite tree with at least one major vertex (`T.majorVertices.Nonempty`)
and `(T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1`, then there exist integers `b`
and `q` with `0 ≤ b < q` such that:
- `μ = 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))`, and
- `(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for all distinct leaves `α, β ∈ T.leaves`.

In particular, the congruence holds with a strictly positive modulus parameter `0 < q`.

## Main declarations

- `Papers.«arxiv-2507.15472».exists_odd_ratio_and_leaves_dist_modEq_of_laplacianMultiplicity`: joint
  odd-ratio cosine form for `μ` (`0 ≤ b < q`) and pendant-distance congruence modulo `2 * q + 1`.
- `Papers.«arxiv-2507.15472».exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity`:
  strengthened necessity statement producing a positive integer `0 < q` such that
  `(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for all distinct `α, β ∈ T.leaves`.
- `Papers.«arxiv-2507.15472».exists_int_leaves_dist_modEq_of_laplacianMultiplicity`: exact
  existential pendant-distance congruence statement matching the unguarded `∃ q : ℤ` phrasing of
  Lemma 10 (which is vacuously satisfiable via `q = 0`, though proved here from the `0 < q`
  theorem; all main results in `MainResults.lean` use the non-vacuous `0 < q` theorem
  `exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity`).

## Source correspondence

Corresponds to `journal_submission.tex` (`arXiv:2507.15472v1`):
- `\label{necessary}`:
  `Papers.«arxiv-2507.15472».exists_int_leaves_dist_modEq_of_laplacianMultiplicity`,
  strengthened by
  `Papers.«arxiv-2507.15472».exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity` and
  `Papers.«arxiv-2507.15472».exists_odd_ratio_and_leaves_dist_modEq_of_laplacianMultiplicity`.
-/

public section

namespace Papers.arxiv_2507_15472

open SimpleGraph

section NecessityHelpers

private lemma two_le_laplacianMultiplicity_and_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hm : T.majorVertices.Nonempty)
    {μ : ℝ} (hmult : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1) :
    3 ≤ T.leaves.card ∧ 2 ≤ T.laplacianMultiplicity μ ∧ μ ≠ 0 := by
  have hleaves : 3 ≤ T.leaves.card := hT.three_le_card_leaves_of_majorVertices_nonempty hm
  have hmult_ge : 2 ≤ T.laplacianMultiplicity μ := by omega
  have hzero : T.laplacianMultiplicity 0 = 1 := hT.connected.laplacianMultiplicity_zero
  have hμ_ne : μ ≠ 0 := fun hμ ↦ by
    rw [hμ, hzero] at hmult_ge
    omega
  exact ⟨hleaves, hmult_ge, hμ_ne⟩

private lemma exists_path_mode_of_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {μ : ℝ}
    (hmult : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1) (hμ_ne : μ ≠ 0)
    {r s : V} (hr : r ∈ T.leaves) (hs : s ∈ T.leaves) (hrs : r ≠ s) :
    ∃ ξ : Fin (T.dist r s + 1),
      0 < ξ.val ∧
      μ = 2 * (1 - Real.cos (Real.pi * (ξ : ℝ) / ((T.dist r s + 1 : ℕ) : ℝ))) ∧
      ∀ θ ∈ T.majorVertices, θ ∈ (hT.uniquePath r s).support →
        Real.cos
          ((Real.pi * (ξ : ℝ) / ((T.dist r s + 1 : ℕ) : ℝ)) * ((T.dist r θ : ℝ) + 1 / 2)) = 0 := by
  let Ω : Finset V := (T.leaves.erase r).erase s
  have hs_er : s ∈ T.leaves.erase r := Finset.mem_erase.mpr ⟨hrs.symm, hs⟩
  have hΩ_card : Ω.card = T.leaves.card - 2 := by
    rw [Finset.card_erase_of_mem hs_er, Finset.card_erase_of_mem hr]
    omega
  have h2_leaves : 2 ≤ T.leaves.card := by
    exact Finset.one_lt_card.mpr ⟨r, hr, s, hs, hrs⟩
  have hΩ_lt : Ω.card < T.laplacianMultiplicity μ := by omega
  obtain ⟨g, hg_mem, hg_ne, hg_van⟩ := T.exists_mem_laplacianEigenspace_ne_zero_vanishing Ω hΩ_lt
  have hleaves : ∀ u ∈ T.leaves, u ≠ r → u ≠ s → g u = 0 := fun u hu hur hus ↦
    hg_van u (Finset.mem_erase.mpr ⟨hus, Finset.mem_erase.mpr ⟨hur, hu⟩⟩)
  have hg_maj : ∀ θ ∈ T.majorVertices, g θ = 0 := fun θ hθ ↦
    hT.eq_zero_majorVertices_of_leaves_eq_zero hg_mem hleaves hθ
  let P : Set V := {w : V | w ∈ (hT.uniquePath r s).support}
  let gP : P → ℝ := fun w ↦ g w.1
  have hgP_mem : gP ∈ (T.induce P).laplacianEigenspace μ :=
    hT.induce_uniquePath_mem_laplacianEigenspace_of_leaves_eq_zero hg_mem hleaves
  have hgP_ne : gP ≠ 0 :=
    hT.induce_uniquePath_ne_zero_of_leaves_eq_zero hg_mem hleaves hg_ne
  let n : ℕ := T.dist r s + 1
  let e := hT.uniquePathGraphIso r s
  let f : Fin n → ℝ := gP ∘ e.symm
  have hf_mem : f ∈ (pathGraph n).laplacianEigenspace μ :=
    e.symm.mem_laplacianEigenspace_comp_iff.mpr hgP_mem
  have hf_ne : f ≠ 0 := fun hf0 ↦ hgP_ne (funext fun w ↦ by
    simpa [f, Function.comp_apply] using congrFun hf0 (e w))
  have hμ_spec : μ ∈ (pathGraph n).laplacianSpectrum :=
    mem_laplacianSpectrum_iff_exists_eigenvector.mpr ⟨f, hf_ne, hf_mem⟩
  obtain ⟨ξ, hξ_eq⟩ := mem_laplacianSpectrum_pathGraph_iff.mp hμ_spec
  have hξ_pos : 0 < ξ.val := by
    by_contra h0
    have hξ0 : ξ.val = 0 := by omega
    have hzero : pathLaplacianEigenvalue n ξ = 0 := by
      rw [hξ0, pathLaplacianEigenvalue_zero]
    exact hμ_ne (hξ_eq.symm.trans hzero)
  have hμ_cos : μ = 2 * (1 - Real.cos (Real.pi * (ξ : ℝ) / (n : ℝ))) := by
    rw [← hξ_eq, pathLaplacianEigenvalue_eq_two_sub_two_cos]
    ring
  obtain ⟨c, hc_eq⟩ := (mem_laplacianEigenspace_pathGraph_iff_exists_smul n ξ f).mp (hξ_eq ▸ hf_mem)
  have hc_ne : c ≠ 0 := fun hc0 ↦ hf_ne (by simp [hc_eq, hc0])
  refine ⟨ξ, hξ_pos, hμ_cos, fun θ hθm hθ ↦ ?_⟩
  have hfe : f (e ⟨θ, hθ⟩) = 0 := by
    dsimp only [f, Function.comp_apply]
    rw [e.symm_apply_apply]
    exact hg_maj θ hθm
  rw [hc_eq, Pi.smul_apply, smul_eq_mul] at hfe
  have hcos_zero : pathLaplacianCosVec n ξ (e ⟨θ, hθ⟩) = 0 :=
    (mul_eq_zero.mp hfe).resolve_left hc_ne
  rw [pathLaplacianCosVec_apply] at hcos_zero
  have he_coe : (e ⟨θ, hθ⟩ : ℕ) = T.dist r θ := hT.uniquePathGraphIso_apply_coe r s ⟨θ, hθ⟩
  have he_real : ((e ⟨θ, hθ⟩ : Fin n) : ℝ) = (T.dist r θ : ℝ) := by exact_mod_cast he_coe
  simpa only [he_real] using hcos_zero

private lemma ratio_eq_of_two_sub_two_cos_eq {ξ₁ n₁ ξ₂ n₂ : ℕ}
    (hξ₁ : ξ₁ < n₁) (hξ₂ : ξ₂ < n₂)
    (hcos : 2 * (1 - Real.cos (Real.pi * (ξ₁ : ℝ) / (n₁ : ℝ))) =
      2 * (1 - Real.cos (Real.pi * (ξ₂ : ℝ) / (n₂ : ℝ)))) :
    (ξ₁ : ℝ) / (n₁ : ℝ) = (ξ₂ : ℝ) / (n₂ : ℝ) := by
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hξ₁)
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hξ₂)
  set θ₁ : ℝ := Real.pi * (ξ₁ : ℝ) / (n₁ : ℝ)
  set θ₂ : ℝ := Real.pi * (ξ₂ : ℝ) / (n₂ : ℝ)
  have hθ₁_mem : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by dsimp [θ₁]; positivity, ?_⟩
    dsimp [θ₁]
    rw [div_le_iff₀ hn₁_pos]
    have hle : (ξ₁ : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr hξ₁.le
    nlinarith [Real.pi_pos]
  have hθ₂_mem : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by dsimp [θ₂]; positivity, ?_⟩
    dsimp [θ₂]
    rw [div_le_iff₀ hn₂_pos]
    have hle : (ξ₂ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hξ₂.le
    nlinarith [Real.pi_pos]
  have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by linarith
  have hθ_eq : θ₁ = θ₂ := Real.strictAntiOn_cos.injOn hθ₁_mem hθ₂_mem hcos_eq
  dsimp [θ₁, θ₂] at hθ_eq
  rw [mul_div_assoc, mul_div_assoc] at hθ_eq
  exact mul_left_cancel₀ Real.pi_ne_zero hθ_eq

private lemma odd_of_coprime_cos_half_eq_zero {a₁ a₂ k : ℕ} (ha₂_pos : 0 < a₂)
    (hcop : Nat.Coprime a₁ a₂)
    (hcos : Real.cos ((Real.pi * ((a₁ : ℝ) / (a₂ : ℝ))) * ((k : ℝ) + 1 / 2)) = 0) :
    a₁ % 2 = 1 ∧ a₂ % 2 = 1 := by
  obtain ⟨t, ht⟩ := Real.cos_eq_zero_iff.mp hcos
  have ha₂_ne : (a₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha₂_pos.ne'
  have hmul :
      Real.pi * ((a₁ : ℝ) * (2 * (k : ℝ) + 1)) =
        Real.pi * ((a₂ : ℝ) * (2 * (t : ℝ) + 1)) := by
    calc
      Real.pi * ((a₁ : ℝ) * (2 * (k : ℝ) + 1))
          = 2 * (a₂ : ℝ) * (Real.pi * ((a₁ : ℝ) / (a₂ : ℝ)) * ((k : ℝ) + 1 / 2)) := by
            field_simp
      _ = 2 * (a₂ : ℝ) * ((2 * (t : ℝ) + 1) * Real.pi / 2) := by rw [ht]
      _ = Real.pi * ((a₂ : ℝ) * (2 * (t : ℝ) + 1)) := by ring
  have hreal : (a₁ : ℝ) * (2 * (k : ℝ) + 1) = (a₂ : ℝ) * (2 * (t : ℝ) + 1) :=
    mul_left_cancel₀ Real.pi_ne_zero hmul
  have hint : (a₁ : ℤ) * (2 * (k : ℤ) + 1) = (a₂ : ℤ) * (2 * t + 1) := by
    exact_mod_cast hreal
  let q₁ : ℤ := ((a₁ / 2 : ℕ) : ℤ)
  let r₁ : ℤ := ((a₁ % 2 : ℕ) : ℤ)
  let q₂ : ℤ := ((a₂ / 2 : ℕ) : ℤ)
  let r₂ : ℤ := ((a₂ % 2 : ℕ) : ℤ)
  have ha₁_div : 2 * (a₁ / 2) + a₁ % 2 = a₁ := Nat.div_add_mod a₁ 2
  have ha₂_div : 2 * (a₂ / 2) + a₂ % 2 = a₂ := Nat.div_add_mod a₂ 2
  have ha₁_eq : (a₁ : ℤ) = 2 * q₁ + r₁ := by omega
  have ha₂_eq : (a₂ : ℤ) = 2 * q₂ + r₂ := by omega
  rw [ha₁_eq, ha₂_eq] at hint
  have hmod_eq :
      r₁ - r₂ = 2 * (q₂ * (2 * t + 1) + r₂ * t - q₁ * (2 * (k : ℤ) + 1) - r₁ * (k : ℤ)) := by
    linear_combination hint
  have hr₁_lt : r₁ < 2 := by
    have : a₁ % 2 < 2 := Nat.mod_lt a₁ (by decide)
    omega
  have hr₂_lt : r₂ < 2 := by
    have : a₂ % 2 < 2 := Nat.mod_lt a₂ (by decide)
    omega
  have hr_eq : r₁ = r₂ := by omega
  have ha₁_odd : a₁ % 2 = 1 := by
    by_contra hne
    have h1_zero : a₁ % 2 = 0 := by omega
    have h2_zero : a₂ % 2 = 0 := by omega
    have hdvd : 2 ∣ Nat.gcd a₁ a₂ :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1_zero) (Nat.dvd_of_mod_eq_zero h2_zero)
    rw [hcop.gcd_eq_one] at hdvd
    omega
  have ha₂_odd : a₂ % 2 = 1 := by omega
  exact ⟨ha₁_odd, ha₂_odd⟩

private lemma modEq_two_mul_of_two_mul_add_one_dvd {q : ℤ} {d : ℕ}
    (hdvd : 2 * q + 1 ∣ (d : ℤ) + 1) :
    (d : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)] := by
  rw [Int.modEq_iff_dvd]
  have hsub : 2 * q - (d : ℤ) = (2 * q + 1) - ((d : ℤ) + 1) := by ring
  rw [hsub]
  exact dvd_sub dvd_rfl hdvd

end NecessityHelpers

section NecessityTheorems

/-- Joint odd-ratio and positive-modulus necessity theorem: if `T` is a finite tree with at least
one major vertex and `μ : ℝ` is a Laplacian eigenvalue of multiplicity `T.leaves.card - 1`, then
there exist integers `b` and `q` with `0 ≤ b < q` such that
`μ = 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))` and every pair of
distinct leaves `α, β ∈ T.leaves` satisfies `(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]`. -/
theorem exists_odd_ratio_and_leaves_dist_modEq_of_laplacianMultiplicity {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hm : T.majorVertices.Nonempty) {μ : ℝ}
    (hmult : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1) :
    ∃ b q : ℤ, 0 ≤ b ∧ b < q ∧
      μ = 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi)) ∧
      ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
        (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)] := by
  obtain ⟨hleaves3, -, hμ_ne⟩ := two_le_laplacianMultiplicity_and_ne_zero hT hm hmult
  obtain ⟨r₀, hr₀, s₀, hs₀, hr₀s₀⟩ := Finset.one_lt_card.mp (by omega : 1 < T.leaves.card)
  obtain ⟨ξ₀, hξ₀_pos, hμ_cos₀, hcos_maj₀⟩ :=
    exists_path_mode_of_leaves hT hmult hμ_ne hr₀ hs₀ hr₀s₀
  let n₀ : ℕ := T.dist r₀ s₀ + 1
  let d₀ : ℕ := Nat.gcd ξ₀.val n₀
  let a₁ : ℕ := ξ₀.val / d₀
  let a₂ : ℕ := n₀ / d₀
  have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_right ξ₀.val (Nat.succ_pos _)
  have hcop : Nat.Coprime a₁ a₂ := Nat.coprime_div_gcd_div_gcd hd₀_pos
  have ha₁_mul : a₁ * d₀ = ξ₀.val := Nat.div_mul_cancel (Nat.gcd_dvd_left ξ₀.val n₀)
  have ha₂_mul : a₂ * d₀ = n₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right ξ₀.val n₀)
  have ha₁_pos : 0 < a₁ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at ha₁_mul
    omega
  have ha₁_lt_a₂ : a₁ < a₂ := by
    have hlt : a₁ * d₀ < a₂ * d₀ := by
      rw [ha₁_mul, ha₂_mul]
      exact ξ₀.isLt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hratio₀ : (ξ₀ : ℝ) / (n₀ : ℝ) = (a₁ : ℝ) / (a₂ : ℝ) := by
    have hd₀_ne : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
    have h1 : (ξ₀ : ℝ) = (a₁ : ℝ) * (d₀ : ℝ) := by exact_mod_cast ha₁_mul.symm
    have h2 : (n₀ : ℝ) = (a₂ : ℝ) * (d₀ : ℝ) := by exact_mod_cast ha₂_mul.symm
    rw [h1, h2]
    field_simp
  obtain ⟨θ, hθm, hθ⟩ := hT.exists_majorVertex_mem_uniquePath_of_leaves hm hr₀ hs₀ hr₀s₀
  have hcos_θ :
      Real.cos ((Real.pi * ((a₁ : ℝ) / (a₂ : ℝ))) * ((T.dist r₀ θ : ℝ) + 1 / 2)) = 0 := by
    have h0 := hcos_maj₀ θ hθm hθ
    rw [mul_div_assoc, hratio₀] at h0
    exact h0
  obtain ⟨ha₁_odd, ha₂_odd⟩ :=
    odd_of_coprime_cos_half_eq_zero (ha₁_pos.trans ha₁_lt_a₂) hcop hcos_θ
  let b : ℤ := ((a₁ / 2 : ℕ) : ℤ)
  let q : ℤ := ((a₂ / 2 : ℕ) : ℤ)
  have ha₁_div : 2 * (a₁ / 2) + a₁ % 2 = a₁ := Nat.div_add_mod a₁ 2
  have ha₂_div : 2 * (a₂ / 2) + a₂ % 2 = a₂ := Nat.div_add_mod a₂ 2
  have ha₁_int : (a₁ : ℤ) = 2 * b + 1 := by omega
  have ha₂_int : (a₂ : ℤ) = 2 * q + 1 := by omega
  have ha₁_real : (a₁ : ℝ) = 2 * (b : ℝ) + 1 := by exact_mod_cast ha₁_int
  have ha₂_real : (a₂ : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast ha₂_int
  have hbq : b < q := by omega
  have hμ_form :
      μ = 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi)) := by
    rw [hμ_cos₀, mul_div_assoc, hratio₀, ha₁_real, ha₂_real, mul_comm Real.pi]
  refine ⟨b, q, Int.natCast_nonneg _, hbq, hμ_form, fun α hα β hβ hαβ ↦ ?_⟩
  obtain ⟨ξ, -, hμ_cos, -⟩ := exists_path_mode_of_leaves hT hmult hμ_ne hα hβ hαβ
  have hratio_eq :
      (ξ : ℝ) / ((T.dist α β + 1 : ℕ) : ℝ) = (ξ₀ : ℝ) / (n₀ : ℝ) :=
    ratio_eq_of_two_sub_two_cos_eq ξ.isLt ξ₀.isLt (hμ_cos.symm.trans hμ_cos₀)
  rw [hratio₀] at hratio_eq
  have hn_ne : ((T.dist α β + 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have ha₂_ne : (a₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha₁_pos.trans ha₁_lt_a₂).ne'
  have hmul_real : (ξ : ℝ) * (a₂ : ℝ) = (a₁ : ℝ) * ((T.dist α β + 1 : ℕ) : ℝ) := by
    field_simp at hratio_eq
    linarith
  have hmul_nat : ξ.val * a₂ = a₁ * (T.dist α β + 1) := by exact_mod_cast hmul_real
  have hdvd_nat : a₂ ∣ T.dist α β + 1 :=
    hcop.symm.dvd_of_dvd_mul_left ⟨ξ.val, hmul_nat.symm.trans (mul_comm _ _)⟩
  have hdvd_int : 2 * q + 1 ∣ (T.dist α β : ℤ) + 1 := by
    have hdvd_z : (a₂ : ℤ) ∣ ((T.dist α β + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_nat
    rw [ha₂_int] at hdvd_z
    simpa only [Nat.cast_add, Nat.cast_one] using hdvd_z
  exact modEq_two_mul_of_two_mul_add_one_dvd hdvd_int

/-- Strengthened pendant-distance congruence necessity for non-path finite trees: if a finite tree
`T` has at least one major vertex and a Laplacian eigenvalue `μ` of multiplicity
`T.leaves.card - 1`, then there exists a *positive* integer `q` such that
`(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for all distinct leaves `α, β ∈ T.leaves`. -/
theorem exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hm : T.majorVertices.Nonempty) {μ : ℝ}
    (hmult : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1) :
    ∃ q : ℤ, 0 < q ∧ ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
      (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)] := by
  obtain ⟨b, q, hb, hbq, -, hmod⟩ :=
    exists_odd_ratio_and_leaves_dist_modEq_of_laplacianMultiplicity hT hm hmult
  exact ⟨q, lt_of_le_of_lt hb hbq, hmod⟩

/-- Pendant-distance congruence necessity for non-path finite trees: if `T` is a finite tree with
at least one major vertex and `μ : ℝ` is a Laplacian eigenvalue of multiplicity
`T.leaves.card - 1`, then there exists an integer `q` such that
`(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for all distinct leaves `α, β ∈ T.leaves`. -/
theorem exists_int_leaves_dist_modEq_of_laplacianMultiplicity {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hm : T.majorVertices.Nonempty) {μ : ℝ}
    (hmult : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1) :
    ∃ q : ℤ, ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
      (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)] := by
  obtain ⟨q, -, hmod⟩ := exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity hT hm hmult
  exact ⟨q, hmod⟩

end NecessityTheorems

end Papers.arxiv_2507_15472
