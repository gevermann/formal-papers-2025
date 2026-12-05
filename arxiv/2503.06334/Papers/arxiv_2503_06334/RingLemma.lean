module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06334.FlowerCriteria
public import PaperLib.NumberTheory.Farey.Mediant
public import PaperLib.NumberTheory.Modular.FordCircle
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Ring Lemma Flowers, Descartes Integrality, Farey Mediants, and Golden Ratio

Formalization of Section 5.5 of Kenneth Stephenson's "A discrete Schwarzian derivative via circle
packing" (`arXiv:2503.06334`): local Ring Lemma insertion schwarzians (`E:sss`), scaled Ford discs
and Descartes integrality, Farey mediant and Fibonacci recurrences (`E:ring_u`, `E:ratio`,
`E:tpat`), golden ratio asymptotics, and counterexample to the literal single-`2/√3` sequence in
`E:ring_u`. Verified under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_06334

open Complex Filter Matrix OnePoint Set SphericalPacking
open scoped MatrixGroups Topology

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma normRad_of_self {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsNormalized) {i : Fin n} {t r : ℝ} (hr : 0 < r) (hp : F.petal i = normPetal t r hr) :
    F.normRad i = r :=
  ClosedFlower.normRad_of_normPetal hr
    (by rwa [ClosedFlower.normalize_eq_self_of_isNormalized F hF])
private lemma normTang_of_self {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsNormalized) {i : Fin n} {t r : ℝ} (hr : 0 < r) (hp : F.petal i = normPetal t r hr) :
    F.normTang i = t :=
  ClosedFlower.normTang_of_normPetal hr
    (by rwa [ClosedFlower.normalize_eq_self_of_isNormalized F hF])

/-! ### Part 3: Ring Lemma Flowers, Descartes Integrality, Farey Mediants & Golden Ratio -/

/-- Local Ring Lemma insertion schwarzians (`\label{E:sss}`, `SchwarzSubmission.tex:2190–2208`):
given unbranched local flowers `F3` (degree 3 around `c_j`), `F4` (degree 4 around `c_{j+1}`), and
`F5` (degree 5 around `c_{j-1}`) sharing edges `e_r` (`F4.0 = F3.1`), `e_x` (`F5.1 = F4.1`), and
`e_g` (`F5.2 = F3.2`), Lemma `L:3f`, Lemma `L:4f`, and `fiveFlower_formulas` determine
`u_x = 2/√3`, `u_{j-1} = √3`, and `(s_{j-1}, s_j, s_{j+1}) = (1 - √3, 1 - 1/√3, 1 - 2/√3)`. -/
theorem ring_local_schwarzians
    (F3 : ClosedFlower 3 (le_refl 3)) (hF3 : F3.IsUnbranched)
    (F4 : ClosedFlower 4 (by omega)) (hF4 : F4.IsUnbranched)
    (F5 : ClosedFlower 5 (by omega)) (hF5 : F5.IsUnbranched)
    (h_er : F4.schwarzian 0 = F3.schwarzian 1)
    (h_ex : F5.schwarzian 1 = F4.schwarzian 1)
    (h_eg : F5.schwarzian 2 = F3.schwarzian 2) :
    F4.uParam 1 = 2 / Real.sqrt 3 ∧ F5.uParam 3 = Real.sqrt 3 ∧
      F5.schwarzian 3 = 1 - Real.sqrt 3 ∧ F3.schwarzian 0 = 1 - 1 / Real.sqrt 3 ∧
      F4.schwarzian 3 = 1 - 2 / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hF3_0 := lemma_3f hF3.isAdmissible 0; have hF3_1 := lemma_3f hF3.isAdmissible 1
  have hF3_2 := lemma_3f hF3.isAdmissible 2
  obtain ⟨h4_02, h4_13, h4_prod⟩ := lemma_4f_parameters hF4
  have hu4_0 : F4.uParam 0 = 1 / Real.sqrt 3 := by
    rw [ClosedFlower.uParam_def, h_er, ← ClosedFlower.uParam_def, hF3_1.2]
  have hux : F4.uParam 1 = 2 / Real.sqrt 3 := by
    rw [← h4_02, hu4_0] at h4_prod
    have hmul : F4.uParam 1 * (1 / Real.sqrt 3) * Real.sqrt 3 = 2 / 3 * Real.sqrt 3 := by
      rw [h4_prod]
    rw [mul_assoc, one_div_mul_cancel h3, mul_one] at hmul
    rw [hmul]; field_simp [h3]; rw [sqrt_three_sq]
  have hu5_1 : F5.uParam 1 = 2 / Real.sqrt 3 := by
    rw [ClosedFlower.uParam_def, h_ex, ← ClosedFlower.uParam_def, hux]
  have hu5_2 : F5.uParam 2 = 1 / Real.sqrt 3 := by
    rw [ClosedFlower.uParam_def, h_eg, ← ClosedFlower.uParam_def, hF3_2.2]
  have h5_u3 : F5.uParam 3 = flowerU [F5.uParam 1, F5.uParam 2] := by
    simpa [ClosedFlower.uParam_normalize] using (fiveFlower_formulas hF5).2.2.2.2.2.1
  have hujm1 : F5.uParam 3 = Real.sqrt 3 := by
    rw [h5_u3, hu5_1, hu5_2, flowerU_two,
      show 3 * (2 / Real.sqrt 3) * (1 / Real.sqrt 3) - 1 = 1 by
        field_simp [h3]; rw [sqrt_three_sq]; norm_num, div_one]
    field_simp [h3]; rw [sqrt_three_sq]; ring
  exact ⟨hux, hujm1, by rw [← sub_sub_cancel 1 (F5.schwarzian 3), ← ClosedFlower.uParam_def, hujm1],
    hF3_0.1, by rw [← sub_sub_cancel 1 (F4.schwarzian 3), ← ClosedFlower.uParam_def, ← h4_13, hux]⟩

/-- Lower-half-plane scaled Ford disc tangent to `ℝ` at `q : ℚ` with radius `1 / (2 * q.den^2)`. -/
def scaledFordDisc (q : ℚ) : GeneralizedDisc :=
  normPetal (q : ℝ) (ModularGroup.fordRadius q.den)
    (ModularGroup.fordRadius_pos (by exact_mod_cast q.pos.ne'))
theorem scaledFordDisc_def (q : ℚ) :
    scaledFordDisc q = normPetal (q : ℝ) (ModularGroup.fordRadius q.den)
      (ModularGroup.fordRadius_pos (by exact_mod_cast q.pos.ne')) := by rfl
theorem scaledFordDisc_alpha (q : ℚ) : (scaledFordDisc q).alpha = 2 * (q.den : ℝ) ^ 2 := by
  rw [scaledFordDisc_def, normPetal_def, GeneralizedDisc.alpha_ofBall, ModularGroup.fordRadius_def]
  simp

/-- Farey-neighbor scaled Ford discs are externally tangent. -/
theorem scaledFordDisc_areTangent_of_farey {p q : ℚ} (h : Rat.AreFareyNeighbors p q) :
    (scaledFordDisc p).AreTangent (scaledFordDisc q) := by
  rw [scaledFordDisc_def, scaledFordDisc_def, normPetal_areTangent_iff, h.cast_sub_eq,
    ModularGroup.fordRadius_def, ModularGroup.fordRadius_def]
  have hp : (p.den : ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  push_cast; field_simp [hp, hq]; ring

/-- Farey mediant interstice formula: for Farey neighbors `p, q`, the scaled Ford disc at
`Rat.mediant p q` is externally tangent to `normCenter`, `scaledFordDisc p`, and
`scaledFordDisc q`, has tangency point `(p.num + q.num) / (p.den + q.den)` and radius
`1 / (2 (p.den + q.den)^2)`, and satisfies `descartes_upperHalfPlane_ofBall_eq`. -/
theorem scaledFordDisc_mediant_tangent {p q : ℚ} (h : Rat.AreFareyNeighbors p q) :
    let m := Rat.mediant p q
    normCenter.AreTangent (scaledFordDisc m) ∧
      (scaledFordDisc p).AreTangent (scaledFordDisc m) ∧
      (scaledFordDisc m).AreTangent (scaledFordDisc q) ∧
      (m : ℝ) = ((p.num + q.num : ℤ) : ℝ) / ((p.den + q.den : ℕ) : ℝ) ∧
      ModularGroup.fordRadius m.den = 1 / (2 * ((p.den + q.den : ℕ) : ℝ) ^ 2) ∧
      (1 / ModularGroup.fordRadius p.den + 1 / ModularGroup.fordRadius q.den +
        1 / ModularGroup.fordRadius m.den) ^ 2 =
        2 * ((1 / ModularGroup.fordRadius p.den) ^ 2 + (1 / ModularGroup.fordRadius q.den) ^ 2 +
          (1 / ModularGroup.fordRadius m.den) ^ 2) := by
  intro m; have hpm := scaledFordDisc_areTangent_of_farey h.left_mediant
  have hmq := scaledFordDisc_areTangent_of_farey h.mediant_right
  have hpq := scaledFordDisc_areTangent_of_farey h
  have hpq' := hpq; have hpm' := hpm; have hqm' := hmq.symm
  rw [scaledFordDisc_def, scaledFordDisc_def, normPetal_def, normPetal_def] at hpq' hpm' hqm'
  exact ⟨normCenter_areTangent_normPetal _ _, hpm, hmq,
    by dsimp [m]; rw [Rat.mediant_def]; push_cast; rfl,
    by rw [ModularGroup.fordRadius_def, h.den_mediant]; push_cast; rfl,
    by simpa [m] using (SphericalPacking.descartes_upperHalfPlane_ofBall_eq
      (ModularGroup.fordRadius_pos (by exact_mod_cast p.pos.ne'))
      (ModularGroup.fordRadius_pos (by exact_mod_cast q.pos.ne'))
      (ModularGroup.fordRadius_pos (by exact_mod_cast m.pos.ne')) (by simp) (by simp) (by simp)
      ((GeneralizedDisc.areTangent_ofBall_iff _ _).mp hpq')
      ((GeneralizedDisc.areTangent_ofBall_iff _ _).mp hpm')
      ((GeneralizedDisc.areTangent_ofBall_iff _ _).mp hqm'))⟩

/-- Descartes integer-bend Vieta relation and half-plane interstice integrality. -/
theorem descartes_int_bend_interstice :
    (∀ b₁ b₂ b₃ b₄ b₄' : ℝ, b₄ ≠ b₄' →
      (b₁ + b₂ + b₃ + b₄) ^ 2 = 2 * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2) →
      (b₁ + b₂ + b₃ + b₄') ^ 2 = 2 * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄' ^ 2) →
      b₄ + b₄' = 2 * (b₁ + b₂ + b₃)) ∧
    (∀ m n : ℕ,
      let b₁ : ℝ := 2 * (m : ℝ) ^ 2; let b₂ : ℝ := 2 * (n : ℝ) ^ 2
      let b₄ : ℝ := 2 * ((m + n : ℕ) : ℝ) ^ 2
      (b₁ + b₂ + 0 + b₄) ^ 2 = 2 * (b₁ ^ 2 + b₂ ^ 2 + 0 ^ 2 + b₄ ^ 2)) := by
  refine ⟨fun b₁ b₂ b₃ b₄ b₄' hne h1 h2 ↦ ?_, fun m n ↦ by push_cast; ring⟩
  rcases mul_eq_zero.mp (show (b₄ - b₄') * (b₄ + b₄' - 2 * (b₁ + b₂ + b₃)) = 0 by
    linear_combination h2 - h1) with h0 | h0
  exacts [(hne (sub_eq_zero.mp h0)).elim, by linarith]

/-- Ring Lemma rescaled Farey tangency sequence `t₀ = 0, t₁ = 1, t_{j+2} = mediant t_j t_{j+1}`. -/
def ringFarey : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | j + 2 => Rat.mediant (ringFarey j) (ringFarey (j + 1))
@[simp] theorem ringFarey_zero : ringFarey 0 = 0 := by rfl
@[simp] theorem ringFarey_one : ringFarey 1 = 1 := by rfl
theorem ringFarey_add_two (j : ℕ) :
    ringFarey (j + 2) = Rat.mediant (ringFarey j) (ringFarey (j + 1)) := by rfl

private lemma ringFarey_invariant (j : ℕ) :
    (Even j → Rat.AreFareyNeighbors (ringFarey j) (ringFarey (j + 1))) ∧
    (Odd j → Rat.AreFareyNeighbors (ringFarey (j + 1)) (ringFarey j)) ∧
    (ringFarey j).num = (Nat.fib j : ℤ) ∧ (ringFarey j).den = Nat.fib (j + 1) ∧
    (ringFarey (j + 1)).num = (Nat.fib (j + 1) : ℤ) ∧
    (ringFarey (j + 1)).den = Nat.fib (j + 2) := by
  induction j with
  | zero => exact ⟨fun _ ↦ Rat.areFareyNeighbors_zero_one, fun h ↦ by cases h; omega,
      rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨hE, hO, hnum0, hden0, hnum1, hden1⟩ := ih
    have hfib := Nat.fib_add_two (n := j + 1); rw [show j + 1 + 1 = j + 2 by omega] at hfib
    rcases Nat.even_or_odd j with hjE | hjO
    · have hj1O : Odd (j + 1) := hjE.add_odd odd_one; have hfn := hE hjE
      exact ⟨fun h ↦ (Nat.not_even_iff_odd.mpr hj1O h).elim,
        fun _ ↦ by rw [ringFarey_add_two]; exact hfn.mediant_right, hnum1, hden1,
        by rw [ringFarey_add_two, hfn.num_mediant, hnum0, hnum1, Nat.fib_add_two]; push_cast; ring,
        by rw [ringFarey_add_two, hfn.den_mediant, hden0, hden1]; omega⟩
    · have hj1E : Even (j + 1) := hjO.add_odd odd_one; have hfn := hO hjO
      exact ⟨fun _ ↦ by rw [ringFarey_add_two, Rat.mediant_comm]; exact hfn.left_mediant,
        fun h ↦ (Nat.not_odd_iff_even.mpr hj1E h).elim, hnum1, hden1,
        by rw [ringFarey_add_two, Rat.mediant_comm, hfn.num_mediant, hnum0, hnum1, Nat.fib_add_two]
           push_cast; ring,
        by rw [ringFarey_add_two, Rat.mediant_comm, hfn.den_mediant, hden0, hden1]; omega⟩

theorem ringFarey_num (j : ℕ) : (ringFarey j).num = (Nat.fib j : ℤ) :=
  (ringFarey_invariant j).2.2.1
theorem ringFarey_den (j : ℕ) : (ringFarey j).den = Nat.fib (j + 1) :=
  (ringFarey_invariant j).2.2.2.1
theorem ringFarey_eq_fib (j : ℕ) : ringFarey j = (Nat.fib j : ℚ) / (Nat.fib (j + 1) : ℚ) := by
  rw [← Rat.num_div_den (ringFarey j), ringFarey_num, ringFarey_den]; push_cast; rfl
theorem ringFarey_fareyNeighbors (j : ℕ) :
    Rat.AreFareyNeighbors (ringFarey j) (ringFarey (j + 1)) ∨
      Rat.AreFareyNeighbors (ringFarey (j + 1)) (ringFarey j) :=
  (Nat.even_or_odd j).imp (ringFarey_invariant j).1 (ringFarey_invariant j).2.1

/-- Unscaled Ring Lemma petal radii `r_j = 1 / F_{j+1}^2`. -/
def ringRadius (j : ℕ) : ℝ := 1 / ((Nat.fib (j + 1) : ℝ) ^ 2)
theorem ringRadius_def (j : ℕ) : ringRadius j = 1 / ((Nat.fib (j + 1) : ℝ) ^ 2) := by rfl
theorem ringRadius_pos (j : ℕ) : 0 < ringRadius j := by
  rw [ringRadius_def]; have : 0 < Nat.fib (j + 1) := Nat.fib_pos.mpr (Nat.succ_pos j); positivity

/-- Reciprocal-square-root Fibonacci recurrence for Ring Lemma radii. -/
theorem ringRadius_inv_sqrt_recurrence (j : ℕ) :
    1 / Real.sqrt (ringRadius (j + 2)) =
      1 / Real.sqrt (ringRadius (j + 1)) + 1 / Real.sqrt (ringRadius j) := by
  have hinv (m : ℕ) : 1 / Real.sqrt (ringRadius m) = (Nat.fib (m + 1) : ℝ) := by
    rw [ringRadius_def, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq (Nat.cast_nonneg _), one_div_one_div]
  rw [hinv, hinv, hinv, show j + 2 + 1 = (j + 1) + 2 by omega, Nat.fib_add_two]; push_cast; ring

/-- Consecutive Ring Lemma radius ratios converge to `φ^2`. -/
theorem tendsto_ringRadius_ratio :
    Tendsto (fun j ↦ ringRadius j / ringRadius (j + 1)) atTop (𝓝 (Real.goldenRatio ^ 2)) := by
  have heq : (fun j ↦ ringRadius j / ringRadius (j + 1)) =
      fun j ↦ ((Nat.fib (j + 2) : ℝ) / (Nat.fib (j + 1) : ℝ)) ^ 2 := by
    ext j; rw [ringRadius_def, ringRadius_def]
    have h1 : (Nat.fib (j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    have h2 : (Nat.fib (j + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    field_simp [h1, h2]
  rw [heq]; exact ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_fib_succ_div_fib_atTop).pow 2

/-- Rescaled Ring Lemma tangency points converge to `1 / φ`. -/
theorem tendsto_ringFarey :
    Tendsto (fun j ↦ (ringFarey j : ℝ)) atTop (𝓝 (1 / Real.goldenRatio)) := by
  have heq : (fun j ↦ (ringFarey j : ℝ)) = fun j ↦ (Nat.fib j : ℝ) / (Nat.fib (j + 1) : ℝ) := by
    ext j; rw [ringFarey_eq_fib]; push_cast; rfl
  rw [heq, one_div, Real.inv_goldenRatio]; exact tendsto_fib_div_fib_succ_atTop

/-- Unscaled Ring Lemma tangency points converge to `2 / φ`. -/
theorem tendsto_ringTang :
    Tendsto (fun j ↦ 2 * (ringFarey j : ℝ)) atTop (𝓝 (2 / Real.goldenRatio)) := by
  rw [show (2 : ℝ) / Real.goldenRatio = 2 * (1 / Real.goldenRatio) by ring]
  exact tendsto_ringFarey.const_mul 2

/-- Order map placing the `n - 1` Farey indices `{0, …, n - 2}` in strictly increasing order:
evens ascending `[0, 2, 4, …]` followed by odds descending `[…, 5, 3, 1]`. -/
def ringIndex (n i : ℕ) : ℕ :=
  if i ≤ n / 2 then 2 * (i - 1) else 2 * (n - 1 - i) + 1
theorem ringIndex_def (n i : ℕ) :
    ringIndex n i = if i ≤ n / 2 then 2 * (i - 1) else 2 * (n - 1 - i) + 1 := by rfl
private lemma ringIndex_of_le {n i : ℕ} (h : i ≤ n / 2) : ringIndex n i = 2 * (i - 1) := by
  rw [ringIndex_def, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
private lemma ringIndex_of_gt {n i : ℕ} (h : ¬i ≤ n / 2) : ringIndex n i = 2 * (n - 1 - i) + 1 :=
  by rw [ringIndex_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
private lemma ringIndex_one {n : ℕ} (hn : 3 ≤ n) : ringIndex n 1 = 0 := ringIndex_of_le (by omega)
private lemma ringIndex_last {n : ℕ} (hn : 3 ≤ n) : ringIndex n (n - 1) = 1 := by
  rw [ringIndex_of_gt (by omega)]; omega

private lemma ringIndex_adj_farey {n i : ℕ} (_hn : 3 ≤ n) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) :
    Rat.AreFareyNeighbors (ringFarey (ringIndex n i)) (ringFarey (ringIndex n (i + 1))) := by
  by_cases h1 : i + 1 ≤ n / 2
  · rw [ringIndex_of_le (by omega), ringIndex_of_le h1,
      show 2 * (i + 1 - 1) = 2 * (i - 1) + 2 by omega, ringFarey_add_two]
    exact ((ringFarey_invariant (2 * (i - 1))).1 (even_two_mul _)).left_mediant
  · by_cases h2 : i ≤ n / 2
    · rw [ringIndex_of_le h2, ringIndex_of_gt h1]
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [show 2 * (i - 1) = 2 * (m - 2) + 2 by omega,
          show 2 * (n - 1 - (i + 1)) + 1 = 2 * (m - 2) + 1 by omega]
        exact (ringFarey_invariant (2 * (m - 2) + 1)).2.1 ⟨m - 2, rfl⟩
      · rw [show 2 * (i - 1) = 2 * (m - 1) by omega,
          show 2 * (n - 1 - (i + 1)) + 1 = 2 * (m - 1) + 1 by omega]
        exact (ringFarey_invariant (2 * (m - 1))).1 (even_two_mul (m - 1))
    · rw [ringIndex_of_gt h2, ringIndex_of_gt h1,
        show 2 * (n - 1 - i) + 1 = (2 * (n - 1 - (i + 1)) + 1) + 2 by omega,
        ringFarey_add_two, Rat.mediant_comm]
      exact ((ringFarey_invariant (2 * (n - 1 - (i + 1)) + 1)).2.1 ⟨_, rfl⟩).mediant_right

private lemma ringFarey_ringIndex_strictMono {n : ℕ} (hn : 3 ≤ n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j < n) :
    ringFarey (ringIndex n i) < ringFarey (ringIndex n j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep := (ringIndex_adj_farey hn (i := k) (by omega) hj).lt
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    exacts [hstep, lt_trans (ih hlt (by omega)) hstep]

/-- Inductive Ring Lemma `n`-flower (`n ≥ 3`) built directly from the sorted Farey-Fibonacci
circles `normPetal (2 * ringFarey m) (ringRadius m)` around `normCenter`. -/
def ringFlower (n : ℕ) (hn : 3 ≤ n) : ClosedFlower n hn where
  center := normCenter
  petal i := if i.1 = 0 then normC0 else normPetal (2 * (ringFarey (ringIndex n i.1) : ℝ))
    (ringRadius (ringIndex n i.1)) (ringRadius_pos _)
  tangCenter i := by
    split_ifs; exacts [normCenter_areTangent_normC0, normCenter_areTangent_normPetal _ _]
  tangAdj i := by
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte, show (finNext hn i).1 = 1 by
        simp [finNext_val, h0, Nat.mod_eq_of_lt (by omega : 1 < n)], one_ne_zero]
      exact (normC0_areTangent_normPetal_iff _ _).mpr
        (by rw [ringIndex_one hn, ringRadius_def]; norm_num [Nat.fib_one])
    · by_cases hlast : i.1 = n - 1
      · simp only [hlast, show n - 1 ≠ 0 by omega, ↓reduceIte,
          show (finNext hn i).1 = 0 by simp [finNext_val, hlast, show n - 1 + 1 = n by omega]]
        exact ((normC0_areTangent_normPetal_iff _ _).mpr
          (by rw [ringIndex_last hn, ringRadius_def]; norm_num [Nat.fib_two])).symm
      · have hnxt : (finNext hn i).1 = i.1 + 1 := by
          simp [finNext_val, Nat.mod_eq_of_lt (by have := i.2; omega : i.1 + 1 < n)]
        simp only [h0, hnxt, Nat.succ_ne_zero, ↓reduceIte]; rw [normPetal_areTangent_iff]
        have hsub :=
          (ringIndex_adj_farey hn (i := i.1) (by omega) (by have := i.2; omega)).cast_sub_eq
        rw [ringFarey_den, ringFarey_den] at hsub
        rw [ringRadius_def, ringRadius_def, ← mul_sub, hsub]
        have hf (m : ℕ) : (Nat.fib (m + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos _)).ne'
        field_simp [hf _]; ring

private lemma ringFlower_petal_zero {n : ℕ} (hn : 3 ≤ n) :
    (ringFlower n hn).petal ⟨0, by omega⟩ = normC0 := by rfl
private lemma ringFlower_petal_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {i : Fin n} (hi : i.1 ≠ 0) :
    (ringFlower n hn).petal i = normPetal (2 * (ringFarey (ringIndex n i.1) : ℝ))
      (ringRadius (ringIndex n i.1)) (ringRadius_pos _) := by
  change (if i.1 = 0 then _ else _) = _; rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]

theorem ringFlower_isUnbranchedNormalized (n : ℕ) (hn : 3 ≤ n) :
    (ringFlower n hn).IsUnbranchedNormalized := by
  rw [ClosedFlower.isUnbranchedNormalized_iff]
  refine ⟨(ClosedFlower.isNormalized_iff _).mpr ⟨rfl, rfl, ?_⟩,
    fun i ↦ 2 * (ringFarey (ringIndex n i.1) : ℝ), fun i ↦ ringRadius (ringIndex n i.1),
    fun i _ ↦ ringRadius_pos _, fun i hi ↦ ringFlower_petal_of_ne_zero hn hi,
    fun i j hi hij ↦ by
      have hlt : (ringFarey (ringIndex n i.1) : ℝ) < (ringFarey (ringIndex n j.1) : ℝ) := by
        exact_mod_cast ringFarey_ringIndex_strictMono hn hi hij j.2
      linarith⟩
  rw [ringFlower_petal_of_ne_zero hn (by dsimp; omega), normC1_def, normPetal_eq_iff]
  exact ⟨by simp [ringIndex_one hn],
    by rw [ringIndex_one hn, ringRadius_def]; norm_num [Nat.fib_one]⟩

/-- Every Ring Lemma `n`-flower (`n ≥ 3`) is univalent. -/
theorem ringFlower_isUnivalent (n : ℕ) (hn : 3 ≤ n) : (ringFlower n hn).IsUnivalent := by
  rw [ClosedFlower.isUnivalent_iff]
  have hC0_disj (k : ℕ) : Disjoint normC0.openDisc
      (normPetal (2 * (ringFarey k : ℝ)) (ringRadius k) (ringRadius_pos k)).openDisc := by
    rw [normC0_disjoint_normPetal_iff, ringRadius_def, div_le_one (by
      have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k); positivity)]
    have h1 : (1 : ℝ) ≤ Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos k)
    nlinarith
  have hpet_disj {i j : Fin n} (hi : 0 < i.1) (hij : i.1 < j.1) :
      Disjoint ((ringFlower n hn).petal i).openDisc ((ringFlower n hn).petal j).openDisc := by
    rw [ringFlower_petal_of_ne_zero hn (Nat.ne_of_gt hi),
      ringFlower_petal_of_ne_zero hn (Nat.ne_of_gt (lt_trans hi hij)), normPetal_disjoint_iff]
    set p := ringFarey (ringIndex n i.1); set q := ringFarey (ringIndex n j.1)
    have hp : (0 : ℝ) < p.den := by exact_mod_cast p.pos
    have hq : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    have hnum_pos : (0 : ℤ) < q.num * (p.den : ℤ) - p.num * (q.den : ℤ) := by
      have hpq : (p : ℚ) < (q : ℚ) := ringFarey_ringIndex_strictMono hn hi hij j.2
      rw [← Rat.num_div_den p, ← Rat.num_div_den q,
        div_lt_div_iff₀ (by exact_mod_cast p.pos) (by exact_mod_cast q.pos)] at hpq
      exact_mod_cast sub_pos.mpr hpq
    have hinv_le : 1 / ((p.den : ℝ) * (q.den : ℝ)) ≤ (q : ℝ) - (p : ℝ) := by
      rw [div_le_iff₀ (mul_pos hp hq), show ((q : ℝ) - (p : ℝ)) * ((p.den : ℝ) * (q.den : ℝ)) =
          ((q.num * (p.den : ℤ) - p.num * (q.den : ℤ) : ℤ) : ℝ) by
        rw [← Rat.cast_sub]; nth_rw 1 [← Rat.num_div_den q, ← Rat.num_div_den p]
        push_cast; field_simp [hp.ne', hq.ne']]
      exact_mod_cast Int.add_one_le_iff.mpr hnum_pos
    rw [ringRadius_def, ringRadius_def, ← ringFarey_den (ringIndex n i.1),
      ← ringFarey_den (ringIndex n j.1), ← mul_sub,
      show 4 * (1 / (p.den : ℝ) ^ 2) * (1 / (q.den : ℝ) ^ 2) =
        (2 * (1 / ((p.den : ℝ) * (q.den : ℝ)))) ^ 2 by ring]
    exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ 1 / ((p.den : ℝ) * (q.den : ℝ)) by positivity])
      (by linarith)
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, ringFlower_petal_zero,
        ringFlower_petal_of_ne_zero hn (by omega)]; exact hC0_disj _
    · exact hpet_disj (Nat.pos_of_ne_zero hi0) hlt
  · exact (hij (Fin.ext heq)).elim
  · by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, ringFlower_petal_zero,
        ringFlower_petal_of_ne_zero hn (by omega)]; exact (hC0_disj _).symm
    · exact (hpet_disj (Nat.pos_of_ne_zero hj0) hgt).symm

private lemma fib_add_four_eq_three_mul (k : ℕ) :
    Nat.fib k + Nat.fib (k + 4) = 3 * Nat.fib (k + 2) := by
  have h1 := Nat.fib_add_two (n := k); have h2 := Nat.fib_add_two (n := k + 1)
  have h3 := Nat.fib_add_two (n := k + 2)
  rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega] at h2
  rw [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega] at h3; omega

private lemma ringIndex_fib_sum {n i : ℕ} (hn : 4 ≤ n) (hi2 : 2 ≤ i) (hi_lt : i + 1 < n) :
    Nat.fib (ringIndex n (i + 1) + 1) + Nat.fib (ringIndex n (i - 1) + 1) =
      (if ringIndex n i = n - 2 then 1 else if ringIndex n i = n - 3 then 2 else 3) *
        Nat.fib (ringIndex n i + 1) := by
  by_cases hnew : ringIndex n i = n - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hnew).elim, one_mul, hnew, show n - 2 + 1 = n - 1 by omega]
    have hfib := Nat.fib_add_two (n := n - 3)
    rw [show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at hfib
    by_cases hle : i ≤ n / 2
    · rw [ringIndex_of_le hle] at hnew
      rw [ringIndex_of_gt (by omega), ringIndex_of_le (by omega),
        show 2 * (n - 1 - (i + 1)) + 1 + 1 = n - 2 by omega,
        show 2 * (i - 1 - 1) + 1 = n - 3 by omega]; omega
    · rw [ringIndex_of_gt hle] at hnew
      rw [ringIndex_of_gt (by omega), ringIndex_of_le (by omega),
        show 2 * (n - 1 - (i + 1)) + 1 + 1 = n - 3 by omega,
        show 2 * (i - 1 - 1) + 1 = n - 2 by omega]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hnew h).elim]
    by_cases hprev : ringIndex n i = n - 3
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hprev).elim, hprev, show n - 3 + 1 = n - 2 by omega]
      have hn5 : 5 ≤ n := by
        by_cases hle : i ≤ n / 2 <;>
          [rw [ringIndex_of_le hle] at hprev; rw [ringIndex_of_gt hle] at hprev] <;> omega
      have h1' := Nat.fib_add_two (n := n - 4); have h2' := Nat.fib_add_two (n := n - 3)
      rw [show n - 4 + 2 = n - 2 by omega, show n - 4 + 1 = n - 3 by omega] at h1'
      rw [show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at h2'
      by_cases hle : i ≤ n / 2
      · rw [ringIndex_of_le hle] at hprev
        rw [ringIndex_of_gt (by omega), ringIndex_of_le (by omega),
          show 2 * (n - 1 - (i + 1)) + 1 + 1 = n - 1 by omega,
          show 2 * (i - 1 - 1) + 1 = n - 4 by omega]; omega
      · rw [ringIndex_of_gt hle] at hprev
        rw [ringIndex_of_gt (by omega), ringIndex_of_le (by omega),
          show 2 * (n - 1 - (i + 1)) + 1 + 1 = n - 4 by omega,
          show 2 * (i - 1 - 1) + 1 = n - 1 by omega]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ (hprev h).elim]
      by_cases hle : i ≤ n / 2
      · have hri := ringIndex_of_le hle
        rw [hri, ringIndex_of_le (by rw [hri] at hnew hprev; omega), ringIndex_of_le (by omega)]
        have h4 := fib_add_four_eq_three_mul (2 * (i - 2) + 1)
        rw [show 2 * (i - 2) + 1 + 4 = 2 * (i + 1 - 1) + 1 by omega,
          show 2 * (i - 2) + 1 + 2 = 2 * (i - 1) + 1 by omega,
          show 2 * (i - 2) + 1 = 2 * (i - 1 - 1) + 1 by omega] at h4; omega
      · have hri := ringIndex_of_gt hle
        rw [hri, ringIndex_of_gt (by omega), ringIndex_of_gt (by rw [hri] at hnew hprev; omega)]
        have h4 := fib_add_four_eq_three_mul (2 * (n - 2 - i) + 2)
        rw [show 2 * (n - 2 - i) + 2 + 4 = 2 * (n - 1 - (i - 1)) + 1 + 1 by omega,
          show 2 * (n - 2 - i) + 2 + 2 = 2 * (n - 1 - i) + 1 + 1 by omega,
          show 2 * (n - 2 - i) + 2 = 2 * (n - 1 - (i + 1)) + 1 + 1 by omega] at h4; omega

/-- Exact `u`-parameter formula for every spoke `i : Fin n` of the Ring Lemma `n`-flower
(`n ≥ 4`): `u₀ = 1/√3`, `u₁ = 2/√3`, the newest petal (`ringIndex n i = n - 2`) has `u = 1/√3`,
its smaller neighbor (`ringIndex n i = n - 3`) has `u = 2/√3`, and all remaining petals have
`u = √3`. -/
theorem ringFlower_uParam {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (ringFlower n (by omega)).uParam i =
      if i.1 = 0 then 1 / Real.sqrt 3
      else if i.1 = 1 then 2 / Real.sqrt 3
      else if ringIndex n i.1 = n - 2 then 1 / Real.sqrt 3
      else if ringIndex n i.1 = n - 3 then 2 / Real.sqrt 3
      else Real.sqrt 3 := by
  set F := ringFlower n (by omega)
  have hUnb := ringFlower_isUnbranchedNormalized n (by omega)
  have hU : F.IsUnbranched := hUnb.isUnbranched
  have hN : F.IsNormalized := ((ClosedFlower.isUnbranchedNormalized_iff F).mp hUnb).1
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hrad {k : Fin n} (hk : k.1 ≠ 0) : F.normRad k = ringRadius (ringIndex n k.1) :=
    normRad_of_self hN (ringRadius_pos _) (ringFlower_petal_of_ne_zero (by omega) hk)
  have htang {k : Fin n} (hk : k.1 ≠ 0) : F.normTang k = 2 * (ringFarey (ringIndex n k.1) : ℝ) :=
    normTang_of_self hN (ringRadius_pos _) (ringFlower_petal_of_ne_zero (by omega) hk)
  have hsr (m : ℕ) : Real.sqrt (ringRadius m) = 1 / (Nat.fib (m + 1) : ℝ) := by
    rw [ringRadius_def, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hfnz (m : ℕ) : (Nat.fib (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.succ_pos _)).ne'
  by_cases h0 : i.1 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, show i = ⟨0, by omega⟩ from Fin.ext h0,
      ClosedFlower.uParam_zero_of_isUnbranched hU, htang (by dsimp; omega),
      ringIndex_last (by omega), ringFarey_one, Rat.cast_one, mul_one]; field_simp [h3]
  · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
    by_cases h1 : i.1 = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, show i = ⟨1, by omega⟩ from Fin.ext h1,
        (ClosedFlower.uParam_one_of_isUnbranched hU).1, htang (by dsimp; omega),
        ringIndex_of_le (by omega : 2 ≤ n / 2), show 2 * (2 - 1) = 2 by norm_num,
        ringFarey_eq_fib 2]; norm_num [Nat.fib_two, Nat.fib_add_two]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      by_cases hlast : i.1 = n - 1
      · have hri : ringIndex n i.1 = 1 := hlast ▸ ringIndex_last (by omega)
        have hprev_ri : ringIndex n (n - 2) = if n = 4 then 2 else 3 := by
          by_cases hn4 : n = 4
          · subst hn4; rw [ringIndex_of_le (by omega), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          · rw [ringIndex_of_gt (by omega), ite_eq_right_iff.mpr fun h ↦ (hn4 h).elim]; omega
        rw [hri, ite_eq_right_iff.mpr fun _ ↦ by omega,
          show i = ⟨n - 1, by omega⟩ from Fin.ext hlast,
          ClosedFlower.uParam_last_of_isUnbranched hU, hrad (by dsimp; omega), hsr, hprev_ri]
        by_cases hn4 : n = 4
        · subst hn4; norm_num [Nat.fib_add_two, Nat.fib_two]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ (hn4 h).elim, ite_eq_right_iff.mpr fun _ ↦ by omega]
          norm_num [Nat.fib_add_two, Nat.fib_two]; field_simp [h3]; rw [sqrt_three_sq]
      · have hu_mid := ClosedFlower.uParam_mid_of_isUnbranched hU (j := i.1) (by omega) (by omega)
        rw [hrad (by dsimp; omega), hrad (by dsimp; omega), hrad (by dsimp; omega),
          Real.sqrt_div (ringRadius_pos _).le, Real.sqrt_div (ringRadius_pos _).le, hsr, hsr, hsr]
          at hu_mid
        rw [show F.uParam i =
            ((Nat.fib (ringIndex n (i.1 + 1) + 1) + Nat.fib (ringIndex n (i.1 - 1) + 1) : ℕ) : ℝ) /
              (Real.sqrt 3 * (Nat.fib (ringIndex n i.1 + 1) : ℝ)) by
            rw [show i = ⟨i.1, i.2⟩ from rfl, hu_mid]; push_cast; field_simp [h3, hfnz _],
          ringIndex_fib_sum hn (by omega) (by omega)]
        split_ifs <;> push_cast <;> field_simp [h3, hfnz _]; rw [sqrt_three_sq]

/-- Unconditional non-degenerate witness inhabiting all hypotheses of `ring_local_schwarzians` via
concrete unbranched `3`-, `4`-, and `5`-flowers (`ringFlower 3`, `ringFlower 4`, and
`unbranchedFlowerOfParams` at `[2/√3, 1/√3]`). -/
theorem ring_local_schwarzians_witness :
    ∃ (F3 : ClosedFlower 3 (le_refl 3)) (F4 : ClosedFlower 4 (by omega))
      (F5 : ClosedFlower 5 (by omega)),
      F3.IsUnbranched ∧ F4.IsUnbranched ∧ F5.IsUnbranched ∧
        F4.schwarzian 0 = F3.schwarzian 1 ∧ F5.schwarzian 1 = F4.schwarzian 1 ∧
        F5.schwarzian 2 = F3.schwarzian 2 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hpos : flowerCTailPos [2 / Real.sqrt 3, 1 / Real.sqrt 3] := by
    rw [flowerCTailPos_def]; intro k hk
    have hlen : ([2 / Real.sqrt 3, 1 / Real.sqrt 3] : List ℝ).length = 2 := rfl
    rw [hlen] at hk
    interval_cases k
    · simp
    · simp only [List.take_succ_cons, List.take_zero, flowerC_one]
      have : Real.sqrt 3 * (2 / Real.sqrt 3) = 2 := by field_simp [h3]
      linarith
    · change 0 < flowerC [2 / Real.sqrt 3, 1 / Real.sqrt 3]
      rw [flowerC_two]
      have : 3 * (2 / Real.sqrt 3) * (1 / Real.sqrt 3) = 2 := by
        field_simp [h3]; rw [sqrt_three_sq]
      linarith
  let F3 := ringFlower 3 (le_refl 3)
  let F4 := ringFlower 4 (by omega)
  let F5 := unbranchedFlowerOfParams (n := 5) (by omega) [2 / Real.sqrt 3, 1 / Real.sqrt 3] rfl hpos
  have hF3 : F3.IsUnbranched := (ringFlower_isUnbranchedNormalized 3 (le_refl 3)).isUnbranched
  have hF4 : F4.IsUnbranched := (ringFlower_isUnbranchedNormalized 4 (by omega)).isUnbranched
  have hF5 : F5.IsUnbranched := unbranchedFlowerOfParams_isUnbranched (by omega) _ rfl hpos
  have hp5 := flowerParams_unbranchedFlowerOfParams (n := 5) (by omega) _ rfl hpos
  have h5_1 : F5.uParam 1 = 2 / Real.sqrt 3 := by
    have := congr_arg (fun l ↦ l[0]?) hp5; simpa [flowerParams_def] using this
  have h5_2 : F5.uParam 2 = 1 / Real.sqrt 3 := by
    have := congr_arg (fun l ↦ l[1]?) hp5; simpa [flowerParams_def] using this
  have h4_0 : F4.uParam 0 = 1 / Real.sqrt 3 := by
    simpa [F4] using ringFlower_uParam (n := 4) le_rfl 0
  have h4_1 : F4.uParam 1 = 2 / Real.sqrt 3 := by
    simpa [F4] using ringFlower_uParam (n := 4) le_rfl 1
  have h3_1 : F3.uParam 1 = 1 / Real.sqrt 3 := (lemma_3f hF3.isAdmissible 1).2
  have h3_2 : F3.uParam 2 = 1 / Real.sqrt 3 := (lemma_3f hF3.isAdmissible 2).2
  refine ⟨F3, F4, F5, hF3, hF4, hF5, ?_, ?_, ?_⟩
  · have h := h4_0.trans h3_1.symm; simp only [ClosedFlower.uParam_def] at h; linarith
  · have h := h5_1.trans h4_1.symm; simp only [ClosedFlower.uParam_def] at h; linarith
  · have h := h5_2.trans h3_2.symm; simp only [ClosedFlower.uParam_def] at h; linarith

/-- Counterexample to the literal `u`-sequence printed in `SchwarzSubmission.tex:2219–2223`,
which displays only one `2 / √3` entry and `n - 3` copies of `√3`:
(1) for every `n ≥ 4`, `ringFlower n` has `uParam 1 = 2 / √3 ≠ √3` together with a second distinct
petal `j ≠ 1` having `uParam j = 2 / √3`; and (2) for `n = 5`, the literal single-`2 / √3`
sequence `![1 / √3, √3, 1 / √3, 2 / √3, √3]` does not lie in `unbranchedFlowerSpace 5`. -/
theorem ringFlower_literal_uSeq_counterexample :
    (∀ (n : ℕ) (hn : 4 ≤ n),
      (ringFlower n (by omega)).uParam ⟨1, by omega⟩ = 2 / Real.sqrt 3 ∧
        2 / Real.sqrt 3 ≠ Real.sqrt 3 ∧
        ∃ j : Fin n, j ≠ ⟨1, by omega⟩ ∧
          (ringFlower n (by omega)).uParam j = 2 / Real.sqrt 3) ∧
      (![1 / Real.sqrt 3, Real.sqrt 3, 1 / Real.sqrt 3, 2 / Real.sqrt 3, Real.sqrt 3] :
        Fin 5 → ℝ) ∉ unbranchedFlowerSpace 5 (by omega) := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h2ne : 2 / Real.sqrt 3 ≠ Real.sqrt 3 := by
    intro h
    have hmul : 2 / Real.sqrt 3 * Real.sqrt 3 = Real.sqrt 3 * Real.sqrt 3 := by rw [h]
    rw [div_mul_cancel₀ _ h3, ← sq, sqrt_three_sq] at hmul; norm_num at hmul
  refine ⟨fun n hn ↦ ⟨?_, h2ne, ?_⟩, ?_⟩
  · simpa using ringFlower_uParam hn ⟨1, by omega⟩
  · let jval : ℕ := if n % 2 = 1 then n / 2 else n / 2 + 1
    have hj_lt : jval < n := by dsimp [jval]; split_ifs <;> omega
    have hj_ge2 : 2 ≤ jval := by dsimp [jval]; split_ifs <;> omega
    have hri : ringIndex n jval = n - 3 := by
      dsimp [jval]; split_ifs with hodd
      · rw [ringIndex_of_le (le_refl _)]; omega
      · rw [ringIndex_of_gt (by omega)]; omega
    refine ⟨⟨jval, hj_lt⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
    rw [ringFlower_uParam hn ⟨jval, hj_lt⟩]
    simp only [show jval ≠ 0 by omega, show jval ≠ 1 by omega, hri, show n - 3 ≠ n - 2 by omega,
      ↓reduceIte]
  · intro hmem
    rw [unbranchedFlowerSpace_def] at hmem
    have hvar := hmem.1
    rw [flowerVariety_def] at hvar
    have h4 := hvar.2.2.2.1
    have hp : flowerParams (by omega)
        (![1 / Real.sqrt 3, Real.sqrt 3, 1 / Real.sqrt 3, 2 / Real.sqrt 3, Real.sqrt 3] :
          Fin 5 → ℝ) = [Real.sqrt 3, 1 / Real.sqrt 3] := by
      simp [flowerParams_def, List.ofFn_succ]
    rw [hp] at h4
    have hu3 : flowerU [Real.sqrt 3, 1 / Real.sqrt 3] = 2 / Real.sqrt 3 := by
      rw [flowerU_two,
        show 3 * Real.sqrt 3 * (1 / Real.sqrt 3) - 1 = 2 by field_simp [h3]; ring]
      field_simp [h3]; rw [sqrt_three_sq]; ring
    have hu4 : flowerU [1 / Real.sqrt 3, 2 / Real.sqrt 3] = 2 / Real.sqrt 3 := by
      rw [flowerU_two,
        show 3 * (1 / Real.sqrt 3) * (2 / Real.sqrt 3) - 1 = 1 by
          field_simp [h3]; rw [sqrt_three_sq]; norm_num, div_one]
      ring
    simp only [List.tail_cons, List.cons_append, List.nil_append, hu3, hu4] at h4
    exact h2ne h4.symm

end Papers.arxiv_2503_06334
