/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08859.CharacteristicCells
public import Papers.arxiv_2507_08859.CharacteristicReflections
public import Papers.arxiv_2507_08859.WaveParticular

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Closed-Cell $C^2$ d'Alembert Traveling-Wave Decomposition

This module proves the closed-cell $C^2$ d'Alembert decomposition theorem on every tridiagonal
cell $\overline{Q^{(i, j)}}$ ($|i - j| \le 1$) of the curvilinear half-strip partition in
Section 3 of `arXiv:2507.08859v1`.

## Main declarations

* `Papers.arxiv_2507_08859.exists_dAlembert_on_closedCell`: every $u \in C^2(\overline{Q^{(i,
  j)}})$
  solving $(\partial_t^2 - a^2 \partial_x^2) u = 0$ on the open cell interior decomposes as
  $u(t, x) = g(x - a t) + p(x + a t)$ on $\overline{Q^{(i, j)}}$ with $C^2$ profiles $g$ on
  `charIntervalG a l γ i` and $p$ on `charIntervalP a l γ j`.

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`), Section 3,
  Eqs. (9), (11)–(12), and Section 4, Eq. (38): local d'Alembert representation on each cell
  $\overline{Q^{(i, j)}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08859

open Filter Set
open scoped ContDiff Topology

/-! ### 4. Closed-Cell `C²` d'Alembert Decomposition Theorem -/

section CellDAlembert

private lemma tridiag_nat_cases {i j : ℕ} (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    (i = 0 ∧ j = 0) ∨ (∃ k, i = k + 1 ∧ j = k + 1) ∨ j = i + 1 ∨ i = j + 1 := by
  have h1 := abs_le.mp hij
  rcases eq_or_ne i j with rfl | hne
  · cases i with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k => exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
  · omega

private lemma charMid_coords {a : ℝ} (ha : a ≠ 0) (ξ η : ℝ) :
    ((ξ + η) / 2 - a * ((η - ξ) / (2 * a)) = ξ) ∧
    ((ξ + η) / 2 + a * ((η - ξ) / (2 * a)) = η) := by
  constructor <;> (field_simp [ha]; ring)

variable {a l : ℝ} {γ : ℝ → ℝ}

private lemma isPreconnected_open_epigraph {A B D : ℝ} (hAB : A < B) {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ioo A B)) (hψ_lt : ∀ ξ ∈ Ioo A B, ψ ξ < D) :
    IsPreconnected { q : ℝ × ℝ | q.1 ∈ Ioo A B ∧ ψ q.1 < q.2 ∧ q.2 < D } := by
  let f : ℝ → ℝ × ℝ := fun ξ ↦ (ξ, (ψ ξ + D) / 2)
  let C : Set (ℝ × ℝ) := f '' Ioo A B
  have hC_conn : IsPreconnected C :=
    isPreconnected_Ioo.image f
      (continuousOn_id.prodMk ((hψ_cont.add continuousOn_const).div_const 2))
  let fib : Ioo A B → Set (ℝ × ℝ) := fun ξ ↦ {ξ.1} ×ˢ Ioo (ψ ξ.1) D
  let T : Ioo A B → Set (ℝ × ℝ) := fun ξ ↦ C ∪ fib ξ
  have hS_eq : { q : ℝ × ℝ | q.1 ∈ Ioo A B ∧ ψ q.1 < q.2 ∧ q.2 < D } = ⋃ ξ : Ioo A B, T ξ := by
    ext ⟨ξ, η⟩; constructor
    · rintro ⟨hξ, h1, h2⟩; exact mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Or.inr ⟨rfl, h1, h2⟩⟩
    · intro hmem
      obtain ⟨⟨ξ', hξ'⟩, hC | hfib⟩ := mem_iUnion.mp hmem
      · obtain ⟨ξ₀, hξ₀, hfeq⟩ := hC
        have h1 : ξ₀ = ξ := congrArg Prod.fst hfeq
        have h2 : (ψ ξ₀ + D) / 2 = η := congrArg Prod.snd hfeq
        subst h1; subst h2
        have hlt := hψ_lt ξ₀ hξ₀
        exact ⟨hξ₀, by linarith, by linarith⟩
      · obtain ⟨rfl, h1, h2⟩ := hfib; exact ⟨hξ', h1, h2⟩
  rw [hS_eq]
  have hm : (A + B) / 2 ∈ Ioo A B := ⟨by linarith, by linarith⟩
  have hinter : (⋂ ξ : Ioo A B, T ξ).Nonempty :=
    ⟨f ((A + B) / 2), mem_iInter.mpr fun _ ↦ Or.inl ⟨_, hm, rfl⟩⟩
  refine isPreconnected_iUnion hinter fun ⟨ξ, hξ⟩ ↦ ?_
  have hfib_conn : IsPreconnected (fib ⟨ξ, hξ⟩) := isPreconnected_singleton.prod isPreconnected_Ioo
  have hpt : f ξ ∈ C ∩ fib ⟨ξ, hξ⟩ :=
    ⟨⟨ξ, hξ, rfl⟩, rfl, by dsimp [f]; linarith [hψ_lt ξ hξ], by dsimp [f]; linarith [hψ_lt ξ hξ]⟩
  exact hC_conn.union (f ξ) hpt.1 hpt.2 hfib_conn

private lemma exists_dAlembert_on_interiorCell (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (closedCell a l γ i j))
    (hwave : ∀ q ∈ interiorCell a l γ i j, waveOp a u q = 0) :
    let S := { q : ℝ × ℝ | ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) ∈ interiorCell a l γ i j }
    ∃ g p : ℝ → ℝ, ContDiffOn ℝ 2 g (Prod.fst '' S) ∧ ContDiffOn ℝ 2 p (Prod.snd '' S) ∧
      ∀ q ∈ interiorCell a l γ i j, u q = g (q.2 - a * q.1) + p (q.2 + a * q.1) := by
  have hu_int : ContDiffOn ℝ 2 u (interiorCell a l γ i j) := hu.mono interiorCell_subset_closedCell
  let S : Set (ℝ × ℝ) :=
    { q : ℝ × ℝ | ((q.2 - q.1) / (2 * a), (q.1 + q.2) / 2) ∈ interiorCell a l γ i j }
  have hS_iff : ∀ q : ℝ × ℝ, q ∈ S ↔
      q.1 ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) ∧
      q.2 ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) ∧
      ((i = 0 ∧ j = 0 → q.1 < q.2) ∧
       (j = i + 1 → q.1 + q.2 < 2 * l) ∧
       (i = j + 1 → gammaPlus a γ (phiMinus a γ q.1) < q.2)) := by
    intro ⟨ξ, η⟩
    have hc1 : (ξ + η) / 2 - a * ((η - ξ) / (2 * a)) = ξ := by field_simp [h.a_pos.ne']; ring
    have hc2 : (ξ + η) / 2 + a * ((η - ξ) / (2 * a)) = η := by field_simp [h.a_pos.ne']; ring
    constructor
    · intro hq
      refine ⟨by simpa [hc1] using hq.2.1, by simpa [hc2] using hq.2.2, ?_, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩
        have hpos : 0 < η - ξ := (div_pos_iff_of_pos_right (mul_pos two_pos h.a_pos)).mp hq.1.1
        linarith
      · rintro rfl; linarith [hq.1.2.2]
      · rintro rfl
        have hξ0 : ξ ∈ Iic 0 :=
          nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self (by simpa [hc1] using hq.2.1))
        have hη0 : η ∈ Ici 0 :=
          (knotP_nonneg h j).trans (Ioo_subset_Icc_self (by simpa [hc2] using hq.2.2)).1
        exact (gamma_lt_charMid_iff h hξ0 hη0).mp hq.1.2.1
    · rintro ⟨hξ, hη, h00, hsup, hsub⟩
      rcases tridiag_nat_cases hij with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | rfl | rfl
      · rw [knotG_one h, knotG_zero] at hξ; rw [knotP_zero, knotP_one] at hη
        exact charMid_openStrip_zero_zero h hξ.1 (h00 ⟨rfl, rfl⟩) hη.2
      · exact charMid_mem_interiorCell_diag_succ h k hξ hη
      · exact charMid_mem_interiorCell_superdiag h i hξ hη (hsup rfl)
      · exact charMid_mem_interiorCell_subdiag h j hξ hη (hsub rfl)
  have hhoriz : ∀ η,
      Convex ℝ { ξ | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ i j } := by
    intro η
    by_cases hη : η ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1))
    · have heq : { ξ | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ i j } =
          Ioo (knotG a l γ (i + 1)) (knotG a l γ i) ∩
            { ξ | (i = 0 ∧ j = 0 → ξ < η) ∧ (j = i + 1 → ξ + η < 2 * l) ∧
              (i = j + 1 → gammaPlus a γ (phiMinus a γ ξ) < η) } := by
        ext ξ
        change (ξ, η) ∈ S ↔ _
        rw [hS_iff (ξ, η)]
        exact ⟨fun ⟨hξ, _, hc⟩ ↦ ⟨hξ, hc⟩, fun ⟨hξ, hc⟩ ↦ ⟨hξ, hη, hc⟩⟩
      rw [heq]
      intro ξ₁ hξ₁ ξ₂ hξ₂ c d hc hd hcd
      have hIoo : c • ξ₁ + d • ξ₂ ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) :=
        convex_Ioo _ _ hξ₁.1 hξ₂.1 hc hd hcd
      refine ⟨hIoo, ?_, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩
        simp only [smul_eq_mul]
        have h1 : c * ξ₁ + d * ξ₂ < c * η + d * η := by
          rcases eq_or_lt_of_le hc with rfl | hc0
          · simp at hcd; subst d; simp [hξ₂.2.1 ⟨rfl, rfl⟩]
          · rcases eq_or_lt_of_le hd with rfl | hd0
            · simp at hcd; subst c; simp [hξ₁.2.1 ⟨rfl, rfl⟩]
            · linarith [mul_lt_mul_of_pos_left (hξ₁.2.1 ⟨rfl, rfl⟩) hc0,
                mul_lt_mul_of_pos_left (hξ₂.2.1 ⟨rfl, rfl⟩) hd0]
        nlinarith [show c * η + d * η = η by rw [← add_mul, hcd, one_mul]]
      · rintro rfl
        simp only [smul_eq_mul]
        have hsum : (c * ξ₁ + d * ξ₂) + η = c * (ξ₁ + η) + d * (ξ₂ + η) := by
          linear_combination -η * hcd
        rw [hsum]
        rcases eq_or_lt_of_le hc with rfl | hc0
        · simp at hcd; subst d; simp [hξ₂.2.2.1 rfl]
        · rcases eq_or_lt_of_le hd with rfl | hd0
          · simp at hcd; subst c; simp [hξ₁.2.2.1 rfl]
          · have h1 := mul_lt_mul_of_pos_left (hξ₁.2.2.1 rfl) hc0
            have h2 := mul_lt_mul_of_pos_left (hξ₂.2.2.1 rfl) hd0
            have h3 : c * (2 * l) + d * (2 * l) = 2 * l := by rw [← add_mul, hcd, one_mul]
            linarith
      · rintro rfl
        simp only [smul_eq_mul]
        have hmin_ge : min ξ₁ ξ₂ ≤ c * ξ₁ + d * ξ₂ := by
          rcases le_total ξ₁ ξ₂ with h12 | h21
          · rw [min_eq_left h12]
            have h1 : (c + d) * ξ₁ = ξ₁ := by rw [hcd, one_mul]
            nlinarith [mul_le_mul_of_nonneg_left h12 hd]
          · rw [min_eq_right h21]
            have h1 : (c + d) * ξ₂ = ξ₂ := by rw [hcd, one_mul]
            nlinarith [mul_le_mul_of_nonneg_left h21 hc]
        have hmin_mem : min ξ₁ ξ₂ ∈ Iic 0 :=
          nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self (by
            rcases le_total ξ₁ ξ₂ with h12 | h21
            · rw [min_eq_left h12]; exact hξ₁.1
            · rw [min_eq_right h21]; exact hξ₂.1))
        have hcomb_mem : c * ξ₁ + d * ξ₂ ∈ Iic 0 :=
          nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self hIoo)
        have hψ_mono : gammaPlus a γ (phiMinus a γ (c * ξ₁ + d * ξ₂)) ≤
            gammaPlus a γ (phiMinus a γ (min ξ₁ ξ₂)) :=
          (strictMonoOn_gammaPlus h).monotoneOn (phiMinus_nonneg h hcomb_mem)
            (phiMinus_nonneg h hmin_mem)
            ((strictAntiOn_phiMinus h).antitoneOn hmin_mem hcomb_mem hmin_ge)
        rcases le_total ξ₁ ξ₂ with h12 | h21
        · rw [min_eq_left h12] at hψ_mono; exact hψ_mono.trans_lt (hξ₁.2.2.2 rfl)
        · rw [min_eq_right h21] at hψ_mono; exact hψ_mono.trans_lt (hξ₂.2.2.2 rfl)
    · have hemp : { ξ | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ i j } = ∅ := by
        ext ξ; simp only [mem_empty_iff_false, iff_false]
        intro hmem; exact hη ((hS_iff (ξ, η)).mp hmem).2.1
      rw [hemp]; exact convex_empty
  have hvert : ∀ ξ, Convex ℝ { η | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ i j } := by
    intro ξ
    by_cases hξ : ξ ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i)
    · have heq : { η | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ i j } =
          Ioo (knotP a l γ j) (knotP a l γ (j + 1)) ∩
            { η | (i = 0 ∧ j = 0 → ξ < η) ∧ (j = i + 1 → ξ + η < 2 * l) ∧
              (i = j + 1 → gammaPlus a γ (phiMinus a γ ξ) < η) } := by
        ext η
        change (ξ, η) ∈ S ↔ _
        rw [hS_iff (ξ, η)]
        exact ⟨fun ⟨_, hη, hc⟩ ↦ ⟨hη, hc⟩, fun ⟨hη, hc⟩ ↦ ⟨hξ, hη, hc⟩⟩
      rw [heq]
      refine (convex_Ioo _ _).inter (fun η₁ hη₁ η₂ hη₂ c d hc hd hcd ↦ ?_)
      simp only [mem_ofPred_eq, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩
        rcases eq_or_lt_of_le hc with rfl | hc0
        · simp at hcd; subst d; simpa using hη₂.1 ⟨rfl, rfl⟩
        · rcases eq_or_lt_of_le hd with rfl | hd0
          · simp at hcd; subst c; simpa using hη₁.1 ⟨rfl, rfl⟩
          · have h1 := mul_lt_mul_of_pos_left (hη₁.1 ⟨rfl, rfl⟩) hc0
            have h2 := mul_lt_mul_of_pos_left (hη₂.1 ⟨rfl, rfl⟩) hd0
            have h3 : (c + d) * ξ = ξ := by rw [hcd, one_mul]
            linarith
      · rintro rfl
        have hsum : ξ + (c * η₁ + d * η₂) = c * (ξ + η₁) + d * (ξ + η₂) := by
          linear_combination -ξ * hcd
        rw [hsum]
        rcases eq_or_lt_of_le hc with rfl | hc0
        · simp at hcd; subst d; simp [hη₂.2.1 rfl]
        · rcases eq_or_lt_of_le hd with rfl | hd0
          · simp at hcd; subst c; simp [hη₁.2.1 rfl]
          · have h1 := mul_lt_mul_of_pos_left (hη₁.2.1 rfl) hc0
            have h2 := mul_lt_mul_of_pos_left (hη₂.2.1 rfl) hd0
            have h3 : c * (2 * l) + d * (2 * l) = 2 * l := by rw [← add_mul, hcd, one_mul]
            linarith
      · rintro rfl
        rcases eq_or_lt_of_le hc with rfl | hc0
        · simp at hcd; subst d; simpa using hη₂.2.2 rfl
        · rcases eq_or_lt_of_le hd with rfl | hd0
          · simp at hcd; subst c; simpa using hη₁.2.2 rfl
          · have h1 := mul_lt_mul_of_pos_left (hη₁.2.2 rfl) hc0
            have h2 := mul_lt_mul_of_pos_left (hη₂.2.2 rfl) hd0
            have h3 : (c + d) * gammaPlus a γ (phiMinus a γ ξ) =
                gammaPlus a γ (phiMinus a γ ξ) := by
              rw [hcd, one_mul]
            linarith
    · have hemp : { η | ((η - ξ) / (2 * a), (ξ + η) / 2) ∈ interiorCell a l γ i j } = ∅ := by
        ext η; simp only [mem_empty_iff_false, iff_false]
        intro hmem; exact hξ ((hS_iff (ξ, η)).mp hmem).1
      rw [hemp]; exact convex_empty
  have hconn : IsPreconnected S := by
    rcases tridiag_nat_cases hij with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | rfl | rfl
    · have hS_eq : S = { q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < l } := by
        ext q; rw [hS_iff q, knotG_one h, knotG_zero, knotP_zero, knotP_one]
        constructor
        · rintro ⟨hq1, hq2, hq3⟩; exact ⟨hq1.1, hq3.1 ⟨rfl, rfl⟩, hq2.2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩, fun _ ↦ h2, fun h0 ↦ by omega,
            fun h0 ↦ by omega⟩
      rw [hS_eq]
      have hconv : Convex ℝ { q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < l } := by
        intro p hp q hq c d hc hd hcd
        simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul]
        rcases eq_or_lt_of_le hc with rfl | hc0
        · simp at hcd; subst d; simpa using hq
        · rcases eq_or_lt_of_le hd with rfl | hd0
          · simp at hcd; subst c; simpa using hp
          · refine ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1], ?_⟩
            have h3 : c * l + d * l = l := by rw [← add_mul, hcd, one_mul]
            nlinarith [hp.2.2, hq.2.2]
      exact hconv.isPreconnected
    · have hS_eq : S = Ioo (knotG a l γ (k + 2)) (knotG a l γ (k + 1)) ×ˢ
          Ioo (knotP a l γ (k + 1)) (knotP a l γ (k + 2)) := by
        ext q; rw [hS_iff q]
        constructor
        · rintro ⟨hq1, hq2, _⟩; exact ⟨hq1, hq2⟩
        · rintro ⟨hq1, hq2⟩
          exact ⟨hq1, hq2, fun h0 ↦ by omega, fun h0 ↦ by omega, fun h0 ↦ by omega⟩
      rw [hS_eq]
      exact (convex_Ioo _ _).prod (convex_Ioo _ _) |>.isPreconnected
    · have hS_eq : S = { q : ℝ × ℝ | q.1 ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) ∧
          q.2 ∈ Ioo (knotP a l γ (i + 1)) (knotP a l γ (i + 2)) ∧ q.1 + q.2 < 2 * l } := by
        ext q; rw [hS_iff q]
        constructor
        · rintro ⟨hq1, hq2, hq3⟩; exact ⟨hq1, hq2, hq3.2.1 rfl⟩
        · rintro ⟨hq1, hq2, hsum⟩
          exact ⟨hq1, hq2, fun h0 ↦ by omega, fun _ ↦ hsum, fun h0 ↦ by omega⟩
      rw [hS_eq]
      have hconv : Convex ℝ { q : ℝ × ℝ | q.1 ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) ∧
          q.2 ∈ Ioo (knotP a l γ (i + 1)) (knotP a l γ (i + 2)) ∧ q.1 + q.2 < 2 * l } := by
        intro p hp q hq c d hc hd hcd
        refine ⟨convex_Ioo _ _ hp.1 hq.1 hc hd hcd, convex_Ioo _ _ hp.2.1 hq.2.1 hc hd hcd, ?_⟩
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        rcases eq_or_lt_of_le hc with rfl | hc0
        · simp at hcd; subst d; simpa using hq.2.2
        · rcases eq_or_lt_of_le hd with rfl | hd0
          · simp at hcd; subst c; simpa using hp.2.2
          · have h3 : c * (2 * l) + d * (2 * l) = 2 * l := by rw [← add_mul, hcd, one_mul]
            linarith [mul_lt_mul_of_pos_left hp.2.2 hc0, mul_lt_mul_of_pos_left hq.2.2 hd0]
      exact hconv.isPreconnected
    · let ψ : ℝ → ℝ := fun ξ ↦ gammaPlus a γ (phiMinus a γ ξ)
      have hS_eq : S = { q : ℝ × ℝ | q.1 ∈ Ioo (knotG a l γ (j + 2)) (knotG a l γ (j + 1)) ∧
          ψ q.1 < q.2 ∧ q.2 < knotP a l γ (j + 1) } := by
        ext q; rw [hS_iff q]
        constructor
        · rintro ⟨hq1, hq2, hq3⟩; exact ⟨hq1, hq3.2.2 rfl, hq2.2⟩
        · rintro ⟨hq1, h1, h2⟩
          have hlo : knotP a l γ j ≤ ψ q.1 :=
            (gammaPlus_phiMinus_mem_charIntervalP h (Ioo_subset_Icc_self hq1)).1
          exact ⟨hq1, ⟨hlo.trans_lt h1, h2⟩, fun h0 ↦ by omega, fun h0 ↦ by omega, fun _ ↦ h1⟩
      rw [hS_eq]
      have hψ_cont : ContinuousOn ψ (Ioo (knotG a l γ (j + 2)) (knotG a l γ (j + 1))) :=
        ((continuousOn_gammaPlus h).comp (continuousOn_phiMinus h)
          fun _ hz ↦ phiMinus_nonneg h hz).mono fun _ hz ↦
            nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self hz)
      have hψ_lt : ∀ ξ ∈ Ioo (knotG a l γ (j + 2)) (knotG a l γ (j + 1)),
          ψ ξ < knotP a l γ (j + 1) := by
        intro ξ hξ
        have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self hξ)
        have ht_lt : phiMinus a γ ξ < rSeq a l γ (j + 1) := by
          have h1 := strictAntiOn_phiMinus h (knotG_succ_nonpos h (j + 1)) hξ0 hξ.1
          rwa [knotG_succ, phiMinus_gammaMinus h (rSeq_nonneg h (j + 1))] at h1
        rw [knotP_eq_gammaPlus_rSeq h (j + 1)]
        exact strictMonoOn_gammaPlus h (phiMinus_nonneg h hξ0) (rSeq_nonneg h (j + 1)) ht_lt
      exact isPreconnected_open_epigraph (knotG_succ_lt h (j + 1)) hψ_cont hψ_lt
  exact exists_dAlembert_decomp_of_waveOp_eq_zero (isOpen_interiorCell h i j) h.a_pos hu_int hwave
    hconn hhoriz hvert

/-- Linear characteristic coordinate map `(ξ, η) ↦ ((η - ξ) / (2 * a), (ξ + η) / 2)` as a
`ContinuousLinearMap` for `ContDiff` / `ContinuousOn` proofs. -/
private noncomputable def charMidCLM (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ ((r.2 - r.1) / (2 * a), (r.1 + r.2) / 2)
      map_add' := fun p q ↦ by ext <;> dsimp <;> ring
      map_smul' := fun c q ↦ by ext <;> dsimp <;> ring }

/-- **Closed-cell $C^2$ d'Alembert decomposition theorem**: every $u \in C^2(\overline{Q^{(i, j)}})$
($|i - j| \le 1$) satisfying $\mathrm{waveOp}\,a\,u = 0$ on `interiorCell a l γ i j` decomposes as
$u(t, x) = g(x - a t) + p(x + a t)$ on `closedCell a l γ i j` for some
$g \in C^2(\mathrm{charIntervalG}_i)$ and $p \in C^2(\mathrm{charIntervalP}_j)$. -/
theorem exists_dAlembert_on_closedCell (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ}
    (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (closedCell a l γ i j))
    (hwave : ∀ q ∈ interiorCell a l γ i j, waveOp a u q = 0) :
    ∃ g p : ℝ → ℝ, ContDiffOn ℝ 2 g (charIntervalG a l γ i) ∧
      ContDiffOn ℝ 2 p (charIntervalP a l γ j) ∧
      ∀ q ∈ closedCell a l γ i j, u q = g (q.2 - a * q.1) + p (q.2 + a * q.1) := by
  obtain ⟨g₀, p₀, _, _, hdecomp₀⟩ := exists_dAlembert_on_interiorCell h hij hu hwave
  let Φ : ℝ × ℝ → ℝ × ℝ := charMidCLM a
  have hΦ_c2 : ContDiff ℝ 2 Φ := (charMidCLM a).contDiff
  have hΦ_cont : Continuous Φ := (charMidCLM a).continuous
  let mkG : ℝ → ℝ → ℝ × ℝ := fun η₀ ξ ↦ (ξ, η₀)
  let mkP : ℝ → ℝ → ℝ × ℝ := fun ξ₀ η ↦ (ξ₀, η)
  have hmkG_c2 : ∀ η₀, ContDiff ℝ 2 (mkG η₀) := fun η₀ ↦
    (contDiff_id : ContDiff ℝ 2 id).prodMk (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ η₀)
  have hmkP_c2 : ∀ ξ₀, ContDiff ℝ 2 (mkP ξ₀) := fun ξ₀ ↦
    (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ ξ₀).prodMk (contDiff_id : ContDiff ℝ 2 id)
  have hbuild : ∀ (ξ₀ η₀ : ℝ), ξ₀ ∈ charIntervalG a l γ i →
      MapsTo (fun ξ ↦ Φ (ξ, η₀)) (charIntervalG a l γ i) (closedCell a l γ i j) →
      MapsTo (fun η ↦ Φ (ξ₀, η)) (charIntervalP a l γ j) (closedCell a l γ i j) →
      (∀ q ∈ interiorCell a l γ i j, ∃ δn : ℕ → ℝ × ℝ,
        Tendsto (fun n ↦ (q.2 - a * q.1, (δn n).2)) atTop (𝓝 (q.2 - a * q.1, η₀)) ∧
        Tendsto (fun n ↦ ((δn n).1, q.2 + a * q.1)) atTop (𝓝 (ξ₀, q.2 + a * q.1)) ∧
        Tendsto δn atTop (𝓝 (ξ₀, η₀)) ∧
        ∀ᶠ n in atTop,
          Φ (q.2 - a * q.1, (δn n).2) ∈ interiorCell a l γ i j ∧
          Φ ((δn n).1, q.2 + a * q.1) ∈ interiorCell a l γ i j ∧
          Φ (δn n) ∈ interiorCell a l γ i j) →
      ∃ g p : ℝ → ℝ, ContDiffOn ℝ 2 g (charIntervalG a l γ i) ∧
        ContDiffOn ℝ 2 p (charIntervalP a l γ j) ∧
        ∀ q ∈ closedCell a l γ i j, u q = g (q.2 - a * q.1) + p (q.2 + a * q.1) := by
    intro ξ₀ η₀ hξ₀G hmapG hmapP happrox
    let c₀ := u (Φ (ξ₀, η₀))
    let g₁ : ℝ → ℝ := fun ξ ↦ u (Φ (ξ, η₀)) - c₀
    let p₁ : ℝ → ℝ := fun η ↦ u (Φ (ξ₀, η))
    have hg₁_c2 : ContDiffOn ℝ 2 g₁ (charIntervalG a l γ i) :=
      (hu.comp (hΦ_c2.comp (hmkG_c2 η₀)).contDiffOn hmapG).sub contDiffOn_const
    have hp₁_c2 : ContDiffOn ℝ 2 p₁ (charIntervalP a l γ j) :=
      hu.comp (hΦ_c2.comp (hmkP_c2 ξ₀)).contDiffOn hmapP
    refine ⟨g₁, p₁, hg₁_c2, hp₁_c2, fun q hq ↦ ?_⟩
    have hcont_rhs : ContinuousOn (fun q : ℝ × ℝ ↦ g₁ (q.2 - a * q.1) + p₁ (q.2 + a * q.1))
        (closedCell a l γ i j) :=
      (hg₁_c2.continuousOn.comp (by fun_prop)
          (fun (q : ℝ × ℝ) (hq' : q ∈ closedCell a l γ i j) ↦ hq'.2.1)).add
        (hp₁_c2.continuousOn.comp (by fun_prop)
          (fun (q : ℝ × ℝ) (hq' : q ∈ closedCell a l γ i j) ↦ hq'.2.2))
    have heq_int : EqOn u (fun q : ℝ × ℝ ↦ g₁ (q.2 - a * q.1) + p₁ (q.2 + a * q.1))
        (interiorCell a l γ i j) := by
      intro q hq_int
      obtain ⟨δn, h1_lim, h2_lim, h3_lim, h_ev⟩ := happrox q hq_int
      let ξ := q.2 - a * q.1
      let η := q.2 + a * q.1
      have hid_eq : ∀ᶠ n in atTop, u q =
          (u (Φ (ξ, (δn n).2)) - u (Φ (δn n))) + u (Φ ((δn n).1, η)) := by
        filter_upwards [h_ev] with n ⟨h1, h2, h3⟩
        have hq_eq : u q = g₀ ξ + p₀ η := hdecomp₀ q hq_int
        have h1_eq : u (Φ (ξ, (δn n).2)) = g₀ ξ + p₀ (δn n).2 := by
          obtain ⟨c1, c2⟩ := charMid_coords h.a_pos.ne' ξ (δn n).2
          simpa [Φ, charMidCLM, c1, c2] using hdecomp₀ (Φ (ξ, (δn n).2)) h1
        have h2_eq : u (Φ ((δn n).1, η)) = g₀ (δn n).1 + p₀ η := by
          obtain ⟨c1, c2⟩ := charMid_coords h.a_pos.ne' (δn n).1 η
          simpa [Φ, charMidCLM, c1, c2] using hdecomp₀ (Φ ((δn n).1, η)) h2
        have h3_eq : u (Φ (δn n)) = g₀ (δn n).1 + p₀ (δn n).2 := by
          obtain ⟨c1, c2⟩ := charMid_coords h.a_pos.ne' (δn n).1 (δn n).2
          simpa [Φ, charMidCLM, c1, c2] using hdecomp₀ (Φ (δn n)) h3
        linarith
      have hlim_rhs : Tendsto (fun n ↦
          (u (Φ (ξ, (δn n).2)) - u (Φ (δn n))) + u (Φ ((δn n).1, η))) atTop
          (𝓝 ((u (Φ (ξ, η₀)) - c₀) + u (Φ (ξ₀, η)))) := by
        have h1_u : Tendsto (fun n ↦ u (Φ (ξ, (δn n).2))) atTop (𝓝 (u (Φ (ξ, η₀)))) := by
          refine (hu.continuousOn (Φ (ξ, η₀))
            (hmapG (Ioo_subset_Icc_self hq_int.2.1))).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨(hΦ_cont.tendsto _).comp h1_lim, ?_⟩)
          filter_upwards [h_ev] with n ⟨h1, _, _⟩
          exact interiorCell_subset_closedCell h1
        have h2_u : Tendsto (fun n ↦ u (Φ ((δn n).1, η))) atTop (𝓝 (u (Φ (ξ₀, η)))) := by
          refine (hu.continuousOn (Φ (ξ₀, η))
            (hmapP (Ioo_subset_Icc_self hq_int.2.2))).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨(hΦ_cont.tendsto _).comp h2_lim, ?_⟩)
          filter_upwards [h_ev] with n ⟨_, h2, _⟩
          exact interiorCell_subset_closedCell h2
        have h3_u : Tendsto (fun n ↦ u (Φ (δn n))) atTop (𝓝 c₀) := by
          refine (hu.continuousOn (Φ (ξ₀, η₀)) (hmapG hξ₀G)).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨(hΦ_cont.tendsto _).comp h3_lim, ?_⟩)
          filter_upwards [h_ev] with n ⟨_, _, h3⟩
          exact interiorCell_subset_closedCell h3
        exact (h1_u.sub h3_u).add h2_u
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hid_eq) hlim_rhs
    exact heq_int.of_subset_closure hu.continuousOn hcont_rhs interiorCell_subset_closedCell
      (closure_interiorCell_eq_closedCell h hij).ge hq
  have htend_inv_add : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) := fun c ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr fun n ↦ by push_cast; ring_nf
    have h2 : Tendsto (fun n : ℕ ↦ c * (1 / ((n : ℝ) + 2))) atTop (𝓝 (c * 0)) :=
      (tendsto_const_nhds (x := c)).mul h1
    simpa [div_eq_mul_inv] using h2
  rcases tridiag_nat_cases hij with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | rfl | rfl
  · refine hbuild 0 l (by rw [charIntervalG_zero h]; exact ⟨le_rfl, h.l_pos.le⟩) ?_ ?_ ?_
    · intro ξ hξ; rw [charIntervalG_zero h] at hξ
      have ht0 : 0 ≤ (l - ξ) / (2 * a) :=
        div_nonneg (by linarith [hξ.2]) (mul_pos two_pos h.a_pos).le
      have hγle : γ ((l - ξ) / (2 * a)) ≤ (ξ + l) / 2 := by
        rcases eq_or_lt_of_le ht0 with h0 | hpos
        · rw [← h0, h.gamma_zero]; linarith [hξ.1, h.l_pos]
        · have hlt := gamma_lt_mul_of_pos h hpos
          have hm : a * ((l - ξ) / (2 * a)) = (l - ξ) / 2 := by field_simp [h.a_pos.ne']
          linarith [hξ.1]
      obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ l
      refine ⟨⟨ht0, hγle, by dsimp [Φ, charMidCLM]; linarith [hξ.2]⟩, ?_, ?_⟩
      · change ((ξ + l) / 2 - a * ((l - ξ) / (2 * a))) ∈ charIntervalG a l γ 0
        rw [hc1, charIntervalG_zero h]; exact hξ
      · change ((ξ + l) / 2 + a * ((l - ξ) / (2 * a))) ∈ charIntervalP a l γ 0
        rw [hc2, charIntervalP_zero]; exact ⟨h.l_pos.le, le_rfl⟩
    · intro η hη; rw [charIntervalP_zero] at hη
      have ht0 : 0 ≤ (η - 0) / (2 * a) :=
        div_nonneg (by linarith [hη.1]) (mul_pos two_pos h.a_pos).le
      have hγle : γ ((η - 0) / (2 * a)) ≤ (0 + η) / 2 := by
        rcases eq_or_lt_of_le ht0 with h0 | hpos
        · rw [← h0, h.gamma_zero]; linarith [hη.1]
        · have hlt := gamma_lt_mul_of_pos h hpos
          have hm : a * ((η - 0) / (2 * a)) = (η - 0) / 2 := by field_simp [h.a_pos.ne']
          linarith
      obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' 0 η
      refine ⟨⟨ht0, hγle, by dsimp [Φ, charMidCLM]; linarith [hη.2, h.l_pos]⟩, ?_, ?_⟩
      · change ((0 + η) / 2 - a * ((η - 0) / (2 * a))) ∈ charIntervalG a l γ 0
        rw [hc1, charIntervalG_zero h]; exact ⟨le_rfl, h.l_pos.le⟩
      · change ((0 + η) / 2 + a * ((η - 0) / (2 * a))) ∈ charIntervalP a l γ 0
        rw [hc2, charIntervalP_zero]; exact hη
    · intro q hq_int
      let ξ := q.2 - a * q.1; let η := q.2 + a * q.1
      have hξ_oo : ξ ∈ Ioo 0 l := by
        have h1 := hq_int.2.1; rwa [knotG_one h, knotG_zero] at h1
      have hη_oo : η ∈ Ioo 0 l := by
        have h2 := hq_int.2.2; rwa [knotP_zero, knotP_one] at h2
      have hξη : ξ < η := by dsimp [ξ, η]; nlinarith [h.a_pos, hq_int.1.1]
      let εn : ℕ → ℝ := fun n ↦ min (ξ / 2) ((l - η) / 2) / ((n : ℝ) + 2)
      have hε_lim : Tendsto εn atTop (𝓝 0) := htend_inv_add _
      refine ⟨fun n ↦ (εn n, l - εn n),
        tendsto_const_nhds.prodMk_nhds (by simpa using tendsto_const_nhds.sub hε_lim),
        hε_lim.prodMk_nhds tendsto_const_nhds,
        hε_lim.prodMk_nhds (by simpa using tendsto_const_nhds.sub hε_lim),
        Eventually.of_forall fun n ↦ ?_⟩
      have hmpos : 0 < min (ξ / 2) ((l - η) / 2) :=
        lt_min (by linarith [hξ_oo.1]) (by linarith [hη_oo.2])
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hε_pos : 0 < εn n := div_pos hmpos hden
      have hε_lt : εn n < min (ξ / 2) ((l - η) / 2) :=
        div_lt_self hmpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hε1 : εn n ≤ ξ / 2 := hε_lt.le.trans (min_le_left _ _)
      have hε2 : εn n ≤ (l - η) / 2 := hε_lt.le.trans (min_le_right _ _)
      exact ⟨charMid_openStrip_zero_zero h hξ_oo.1 (by linarith) (by linarith),
        charMid_openStrip_zero_zero h hε_pos (by linarith) hη_oo.2,
        charMid_openStrip_zero_zero h hε_pos (by linarith) (by linarith)⟩
  · let ξ₀ := (knotG a l γ (k + 2) + knotG a l γ (k + 1)) / 2
    let η₀ := (knotP a l γ (k + 1) + knotP a l γ (k + 2)) / 2
    have hG : knotG a l γ (k + 2) < knotG a l γ (k + 1) := knotG_succ_lt h (k + 1)
    have hP : knotP a l γ (k + 1) < knotP a l γ (k + 2) := knotP_lt_succ h (k + 1)
    have hξ₀_oo : ξ₀ ∈ Ioo (knotG a l γ (k + 2)) (knotG a l γ (k + 1)) :=
      ⟨by change _ < (knotG a l γ (k + 2) + knotG a l γ (k + 1)) / 2; linarith,
       by change (knotG a l γ (k + 2) + knotG a l γ (k + 1)) / 2 < _; linarith⟩
    have hη₀_oo : η₀ ∈ Ioo (knotP a l γ (k + 1)) (knotP a l γ (k + 2)) :=
      ⟨by change _ < (knotP a l γ (k + 1) + knotP a l γ (k + 2)) / 2; linarith,
       by change (knotP a l γ (k + 1) + knotP a l γ (k + 2)) / 2 < _; linarith⟩
    refine hbuild ξ₀ η₀ (Ioo_subset_Icc_self hξ₀_oo)
      (fun ξ hξ ↦ charMid_mem_closedCell_diag_succ h k hξ (Ioo_subset_Icc_self hη₀_oo))
      (fun η hη ↦ charMid_mem_closedCell_diag_succ h k (Ioo_subset_Icc_self hξ₀_oo) hη)
      (fun q hq_int ↦ ⟨fun _ ↦ (ξ₀, η₀), tendsto_const_nhds, tendsto_const_nhds,
        tendsto_const_nhds, Eventually.of_forall fun _ ↦
          ⟨charMid_mem_interiorCell_diag_succ h k hq_int.2.1 hη₀_oo,
           charMid_mem_interiorCell_diag_succ h k hξ₀_oo hq_int.2.2,
           charMid_mem_interiorCell_diag_succ h k hξ₀_oo hη₀_oo⟩⟩)
  · let ξ₀ := knotG a l γ (i + 1)
    let η₀ := knotP a l γ (i + 1)
    have hG := knotG_succ_lt h i
    have hP := knotP_lt_succ h (i + 1)
    have hsum1 := two_mul_l_sub_knotP_succ h i
    have hsum2 := two_mul_l_sub_knotP_succ h (i + 1)
    refine hbuild ξ₀ η₀ ⟨le_rfl, hG.le⟩ ?_ ?_ ?_
    · intro ξ hξ
      have hsum_le : ξ + η₀ ≤ 2 * l := by linarith [hξ.2]
      obtain ⟨hc1, hc2⟩ := charMid_coords h.a_pos.ne' ξ η₀
      have ht0 : 0 ≤ (η₀ - ξ) / (2 * a) := by
        cases i with
        | zero =>
          rw [charIntervalG_zero h] at hξ
          have hη1 : η₀ = l := knotP_one a l γ
          rw [hη1]; exact div_nonneg (by linarith [hξ.2]) (mul_pos two_pos h.a_pos).le
        | succ m =>
          have hξ_nonpos : ξ ≤ 0 := nonpos_of_mem_charIntervalG_succ h hξ
          have hη_nonneg : 0 ≤ η₀ := knotP_nonneg h (m + 2)
          exact div_nonneg (by linarith) (mul_pos two_pos h.a_pos).le
      have hγ_le : γ ((η₀ - ξ) / (2 * a)) ≤ (ξ + η₀) / 2 := by
        cases i with
        | zero =>
          rw [charIntervalG_zero h] at hξ
          have hη1 : η₀ = l := knotP_one a l γ
          rw [hη1] at ht0 ⊢
          rcases eq_or_lt_of_le ht0 with h0 | hpos
          · rw [← h0, h.gamma_zero]; linarith [hξ.1, h.l_pos]
          · have hlt := gamma_lt_mul_of_pos h hpos
            have hm : a * ((l - ξ) / (2 * a)) = (l - ξ) / 2 := by field_simp [h.a_pos.ne']
            linarith [hξ.1]
        | succ m =>
          have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h hξ
          have hη0 : η₀ ∈ Ici 0 := knotP_nonneg h (m + 2)
          exact (gamma_le_charMid_iff h hξ0 hη0).mpr
            ((gammaPlus_phiMinus_mem_charIntervalP h hξ).2.trans (knotP_lt_succ h (m + 1)).le)
      exact ⟨⟨ht0, hγ_le, by dsimp [Φ, charMidCLM]; linarith⟩,
        by change ((ξ + η₀) / 2 - a * ((η₀ - ξ) / (2 * a))) ∈ charIntervalG a l γ i
           rw [hc1]; exact hξ,
        by change ((ξ + η₀) / 2 + a * ((η₀ - ξ) / (2 * a))) ∈ charIntervalP a l γ (i + 1)
           rw [hc2]; exact ⟨le_rfl, hP.le⟩⟩
    · intro η hη
      exact (charMid_mem_closedCell_inter_superdiag_P h i hη).1
    · intro q hq_int
      let ξ := q.2 - a * q.1; let η := q.2 + a * q.1
      have hξ_oo : ξ ∈ Ioo (knotG a l γ (i + 1)) (knotG a l γ i) := hq_int.2.1
      have hη_oo : η ∈ Ioo (knotP a l γ (i + 1)) (knotP a l γ (i + 2)) := hq_int.2.2
      have hsum_lt : ξ + η < 2 * l := by dsimp [ξ, η]; linarith [hq_int.1.2.2]
      let θn : ℕ → ℝ := fun n ↦ min (ξ - ξ₀) (η - η₀) / ((n : ℝ) + 2)
      have hθ_lim : Tendsto θn atTop (𝓝 0) := htend_inv_add _
      have h1_lim : Tendsto (fun n ↦ (ξ, η₀ + θn n)) atTop (𝓝 (ξ, η₀)) :=
        tendsto_const_nhds.prodMk_nhds (by simpa using tendsto_const_nhds.add hθ_lim)
      have h2_lim : Tendsto (fun n ↦ (ξ₀ + θn n, η)) atTop (𝓝 (ξ₀, η)) :=
        Tendsto.prodMk_nhds (by simpa using tendsto_const_nhds.add hθ_lim) tendsto_const_nhds
      have h3_lim : Tendsto (fun n ↦ (ξ₀ + θn n, η₀ + θn n)) atTop (𝓝 (ξ₀, η₀)) :=
        Tendsto.prodMk_nhds (by simpa using tendsto_const_nhds.add hθ_lim)
          (by simpa using tendsto_const_nhds.add hθ_lim)
      refine ⟨fun n ↦ (ξ₀ + θn n, η₀ + θn n), h1_lim, h2_lim, h3_lim,
        Eventually.of_forall fun n ↦ ?_⟩
      have hmpos : 0 < min (ξ - ξ₀) (η - η₀) :=
        lt_min (sub_pos.mpr hξ_oo.1) (sub_pos.mpr hη_oo.1)
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hθ_pos : 0 < θn n := div_pos hmpos hden
      have hθ_lt : θn n < min (ξ - ξ₀) (η - η₀) :=
        div_lt_self hmpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hθ1 : θn n < ξ - ξ₀ := hθ_lt.trans_le (min_le_left _ _)
      have hθ2 : θn n < η - η₀ := hθ_lt.trans_le (min_le_right _ _)
      exact ⟨charMid_mem_interiorCell_superdiag h i hξ_oo ⟨by linarith, by linarith⟩ (by linarith),
        charMid_mem_interiorCell_superdiag h i ⟨by linarith, by linarith⟩ hη_oo (by linarith),
        charMid_mem_interiorCell_superdiag h i ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)⟩
  · let ξ₀ := knotG a l γ (j + 1)
    let η₀ := knotP a l γ (j + 1)
    have hG := knotG_succ_lt h (j + 1)
    have hP := knotP_lt_succ h j
    refine hbuild ξ₀ η₀ ⟨hG.le, le_rfl⟩
      (fun ξ hξ ↦ (charMid_mem_closedCell_inter_subdiag_G h j hξ).1)
      (fun η hη ↦ (charMid_mem_closedCell_inter_subdiag_P h j hη).2) ?_
    intro q hq_int
    let ξ := q.2 - a * q.1; let η := q.2 + a * q.1
    have hξ_oo : ξ ∈ Ioo (knotG a l γ (j + 2)) (knotG a l γ (j + 1)) := hq_int.2.1
    have hη_oo : η ∈ Ioo (knotP a l γ j) (knotP a l γ (j + 1)) := hq_int.2.2
    have hξ0 : ξ ∈ Iic 0 := nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self hξ_oo)
    have hη0 : η ∈ Ici 0 := (knotP_nonneg h j).trans hη_oo.1.le
    have hq_mid : Φ (ξ, η) = q := by
      ext <;> dsimp [Φ, charMidCLM, ξ, η] <;> field_simp [h.a_pos.ne'] <;> ring
    have hγ_q : γ ((η - ξ) / (2 * a)) < (ξ + η) / 2 := by
      have h1 : (η - ξ) / (2 * a) = q.1 := congrArg Prod.fst hq_mid
      have h2 : (ξ + η) / 2 = q.2 := congrArg Prod.snd hq_mid
      rw [h1, h2]; exact hq_int.1.2.1
    have hepi : gammaPlus a γ (phiMinus a γ ξ) < η := (gamma_lt_charMid_iff h hξ0 hη0).mp hγ_q
    let θn : ℕ → ℝ := fun n ↦ min (ξ₀ - ξ) (η₀ - η) / ((n : ℝ) + 2)
    have hθ_lim : Tendsto θn atTop (𝓝 0) := htend_inv_add _
    have h1_lim : Tendsto (fun n ↦ (ξ, η₀ - θn n)) atTop (𝓝 (ξ, η₀)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using tendsto_const_nhds.sub hθ_lim)
    have h2_lim : Tendsto (fun n ↦ (ξ₀ - θn n, η)) atTop (𝓝 (ξ₀, η)) :=
      Tendsto.prodMk_nhds (by simpa using tendsto_const_nhds.sub hθ_lim) tendsto_const_nhds
    have h3_lim : Tendsto (fun n ↦ (ξ₀ - θn n, η₀ - θn n)) atTop (𝓝 (ξ₀, η₀)) :=
      Tendsto.prodMk_nhds (by simpa using tendsto_const_nhds.sub hθ_lim)
        (by simpa using tendsto_const_nhds.sub hθ_lim)
    refine ⟨fun n ↦ (ξ₀ - θn n, η₀ - θn n), h1_lim, h2_lim, h3_lim, Eventually.of_forall fun n ↦ ?_⟩
    have hmpos : 0 < min (ξ₀ - ξ) (η₀ - η) :=
      lt_min (sub_pos.mpr hξ_oo.2) (sub_pos.mpr hη_oo.2)
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hθ_pos : 0 < θn n := div_pos hmpos hden
    have hθ_lt : θn n < min (ξ₀ - ξ) (η₀ - η) :=
      div_lt_self hmpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hθ1 : θn n < ξ₀ - ξ := hθ_lt.trans_le (min_le_left _ _)
    have hθ2 : θn n < η₀ - η := hθ_lt.trans_le (min_le_right _ _)
    have hξθ_oo : ξ₀ - θn n ∈ Ioo (knotG a l γ (j + 2)) (knotG a l γ (j + 1)) :=
      ⟨by linarith [hξ_oo.1], by linarith⟩
    have hξθ0 : ξ₀ - θn n ∈ Iic 0 :=
      nonpos_of_mem_charIntervalG_succ h (Ioo_subset_Icc_self hξθ_oo)
    have hψ_lt : gammaPlus a γ (phiMinus a γ (ξ₀ - θn n)) < gammaPlus a γ (phiMinus a γ ξ) :=
      (strictMonoOn_gammaPlus h) (phiMinus_nonneg h hξθ0) (phiMinus_nonneg h hξ0)
        ((strictAntiOn_phiMinus h) hξ0 hξθ0 (by linarith))
    exact ⟨charMid_mem_interiorCell_subdiag h j hξ_oo ⟨by linarith [hη_oo.1], by linarith⟩
        (hepi.trans (by linarith)),
      charMid_mem_interiorCell_subdiag h j hξθ_oo hη_oo (hψ_lt.trans hepi),
      charMid_mem_interiorCell_subdiag h j hξθ_oo ⟨by linarith [hη_oo.1], by linarith⟩
        ((hψ_lt.trans hepi).trans (by linarith))⟩

end CellDAlembert


end Papers.arxiv_2507_08859
