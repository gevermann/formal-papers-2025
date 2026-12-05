module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Ground state energies of
   multipartite $p$-spin models -- partially lifted RDT view", arXiv:2509.05916,
   https://arxiv.org/abs/2509.05916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05916.Defs
public import Papers.arxiv_2509_05916.SphericalLDP

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2509_05916.MainBounds

/-!
# Analytical Agreement with Dartois--McKenna and Subag

Formalization of the analytical agreement section of Stojnic (`arXiv:2509.05916v1`, Section 3.1,
`multpartsph.tex:1512–1717`):

1. Equivalence between the Dartois--McKenna ground-state upper-bound equation `(eq:agreq1)`, its
   simplified form `(eq:agreq2)`, and the spherical LDP zero-crossing `phiSph p E_0 = 0`, showing
   `E_0 = uGSSph p` for all `2 ≤ p`.
2. Subag's TAP/energy-mixture equations `(eq:agreq3)`–`(eq:agreq4)`, the quadratic
   parameterization `(eq:agreq5)`–`(eq:agreq9)`, the two key identities `(eq:agreq10)` and
   `(eq:agreq10a)` proved through `(eq:agreq11)`–`(eq:agreq22)`, existence and uniqueness of
   `q_s ∈ (0, 1)` for all `3 ≤ p`, and exact agreement `E_* = uGSSph p = E_0`.
3. Disproofs and sharp repairs of the two intermediate display typos encountered in Section 3.1:
   the missing factor of `2` on the logarithm in `(eq:ldpeq14)` (`multpartsph.tex:1451`) and the
   missing leading minus sign in `(eq:agreq12a)` (`multpartsph.tex:1597`).
4. Explicit boundary analysis at `p = 2`: `SubagEq 2` has no interior solution `q_s ∈ (0, 1)` and
   the denominator `2 (u^2 - p)` of `(eq:agreq7)` vanishes at `uGSSph 2 = √2`, while
   `subagEStar 2 q_s → uGSSph 2` as `q_s → 0+`.

## Main declarations

* `Papers.arxiv_2509_05916.dartoisMcKennaLHS`,
  `Papers.arxiv_2509_05916.dartoisMcKennaSimplified`,
  `Papers.arxiv_2509_05916.dartoisMcKenna_eq_zero_iff`: Dartois--McKenna agreement.
* `Papers.arxiv_2509_05916.subagEStar`, `Papers.arxiv_2509_05916.SubagEq`,
  `Papers.arxiv_2509_05916.subagZHat`, `Papers.arxiv_2509_05916.subagQHat`: Subag quantities.
* `Papers.arxiv_2509_05916.ldpeq14_literal_false`,
  `Papers.arxiv_2509_05916.agreq12a_literal_false`,
  `Papers.arxiv_2509_05916.agreq12a_repaired`: disproofs and repair of Section 3.1 typos.
* `Papers.arxiv_2509_05916.agreq10_eq`, `Papers.arxiv_2509_05916.agreq10a_eq`,
  `Papers.arxiv_2509_05916.subag_solution_at_uGSSph`,
  `Papers.arxiv_2509_05916.subag_exists_unique`,
  `Papers.arxiv_2509_05916.subag_eq_uGSSph`,
  `Papers.arxiv_2509_05916.analytical_agreement_subag_dartoisMcKenna`: Subag and combined
  analytical agreement for `3 ≤ p`.
* `Papers.arxiv_2509_05916.subag_no_solution_p2`,
  `Papers.arxiv_2509_05916.tendsto_subagEStar_two_nhdsGT_zero`: `p = 2` boundary behavior.

## Source correspondence

* `multpartsph.tex`: `(eq:ldpeq14)` (L1451), and the analytical
  agreement subsection `(eq:agreq1)`–`(eq:agreq22)` (L1512–1717).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_05916

private lemma real_sub_one_pos' {p : ℕ} (hp : 2 ≤ p) : (0 : ℝ) < (p : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ p from mod_cast hp]

private lemma real_sub_two_pos' {p : ℕ} (hp : 3 ≤ p) : (0 : ℝ) < (p : ℝ) - 2 := by
  linarith [show (3 : ℝ) ≤ p from mod_cast hp]

/-! ### Dartois--McKenna Analytical Agreement (`eq:agreq1`–`eq:agreq2`) -/

/-- Left-hand side of the Dartois--McKenna GSE upper-bound equation `(eq:agreq1)`
(`multpartsph.tex:1519–1521`). -/
def dartoisMcKennaLHS (p : ℕ) (E0 : ℝ) : ℝ :=
  (1 + Real.log ((p : ℝ) - 1)) / 2 + E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) / 4 - 1 / 2 -
    |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 4 *
      Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) - 4) +
    Real.log (Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) / 4 - 1) +
      |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 2) -
    E0 ^ 2 / 2

/-- Definitional unfolding of `dartoisMcKennaLHS`. -/
theorem dartoisMcKennaLHS_def (p : ℕ) (E0 : ℝ) :
    dartoisMcKennaLHS p E0 =
      (1 + Real.log ((p : ℝ) - 1)) / 2 + E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) / 4 - 1 / 2 -
        |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 4 *
          Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) - 4) +
        Real.log (Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) / 4 - 1) +
          |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 2) -
        E0 ^ 2 / 2 := by
  rfl

/-- Simplified Dartois--McKenna left-hand side `(eq:agreq2)` (`multpartsph.tex:1526–1528`). -/
def dartoisMcKennaSimplified (p : ℕ) (E0 : ℝ) : ℝ :=
  Real.log ((p : ℝ) - 1) / 2 - E0 ^ 2 * (((p : ℝ) - 2) / ((p : ℝ) - 1)) / 4 -
    |E0| / (4 * (((p : ℝ) - 1) / (p : ℝ))) *
      Real.sqrt (E0 ^ 2 - 4 * (((p : ℝ) - 1) / (p : ℝ))) +
    Real.log ((Real.sqrt (E0 ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) + |E0|) /
      Real.sqrt (4 * ((p : ℝ) - 1) / (p : ℝ)))

/-- Definitional unfolding of `dartoisMcKennaSimplified`. -/
theorem dartoisMcKennaSimplified_def (p : ℕ) (E0 : ℝ) :
    dartoisMcKennaSimplified p E0 =
      Real.log ((p : ℝ) - 1) / 2 - E0 ^ 2 * (((p : ℝ) - 2) / ((p : ℝ) - 1)) / 4 -
        |E0| / (4 * (((p : ℝ) - 1) / (p : ℝ))) *
          Real.sqrt (E0 ^ 2 - 4 * (((p : ℝ) - 1) / (p : ℝ))) +
        Real.log ((Real.sqrt (E0 ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) + |E0|) /
          Real.sqrt (4 * ((p : ℝ) - 1) / (p : ℝ))) := by
  rfl

/-- Domain equivalence: for `2 ≤ p`, `0 ≤ E0` and `2 ≤ E0 * √(p / (p - 1))` hold if and only if
`uStar p ≤ E0`. -/
theorem dartoisMcKenna_domain_iff {p : ℕ} (hp : 2 ≤ p) {E0 : ℝ} :
    (0 ≤ E0 ∧ 2 ≤ E0 * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1))) ↔ uStar p ≤ E0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' hp
  have hr_pos : 0 < Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := Real.sqrt_pos.mpr (div_pos hp0 hp1)
  have hprod : uStar p * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) = 2 := by
    rw [uStar_def, mul_assoc, ← Real.sqrt_mul (div_nonneg hp1.le hp0.le)]
    have h1 : ((p : ℝ) - 1) / (p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) = 1 := by
      field_simp [hp0.ne', hp1.ne']
    rw [h1, Real.sqrt_one, mul_one]
  constructor
  · rintro ⟨_, h2⟩
    have hmul : uStar p * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) ≤
        E0 * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := by rwa [hprod]
    exact le_of_mul_le_mul_right hmul hr_pos
  · intro hu
    refine ⟨(uStar_pos hp).le.trans hu, ?_⟩
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hu hr_pos.le

/-- Algebraic equivalence `(eq:agreq1)` = `(eq:agreq2)` for `2 ≤ p` and `uStar p ≤ E0`. -/
theorem dartoisMcKennaLHS_eq_simplified {p : ℕ} (hp : 2 ≤ p) {E0 : ℝ} (hE0 : uStar p ≤ E0) :
    dartoisMcKennaLHS p E0 = dartoisMcKennaSimplified p E0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' hp
  have hE0_sq : 0 ≤ E0 ^ 2 - 4 * (((p : ℝ) - 1) / (p : ℝ)) := by
    have hsq := uStar_sq hp
    have hu_pos := uStar_pos hp
    rw [← mul_div_assoc, ← hsq]
    nlinarith [sq_nonneg (E0 - uStar p)]
  have hq_pos : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos hp0 hp1
  have h4_pos : 0 < 4 * ((p : ℝ) - 1) / (p : ℝ) := by positivity
  have hrad1 : Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) *
      Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) - 4) =
      ((p : ℝ) / ((p : ℝ) - 1)) * Real.sqrt (E0 ^ 2 - 4 * (((p : ℝ) - 1) / (p : ℝ))) := by
    rw [show E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) - 4 =
        ((p : ℝ) / ((p : ℝ) - 1)) * (E0 ^ 2 - 4 * (((p : ℝ) - 1) / (p : ℝ))) by
      field_simp [hp0.ne', hp1.ne'], Real.sqrt_mul hq_pos.le, ← mul_assoc,
      Real.mul_self_sqrt hq_pos.le]
  have hlog_arg : Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) / 4 - 1) +
      |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 2 =
      (Real.sqrt (E0 ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) + |E0|) /
        Real.sqrt (4 * ((p : ℝ) - 1) / (p : ℝ)) := by
    have hsub : E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) / 4 - 1 =
        (E0 ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) / (4 * ((p : ℝ) - 1) / (p : ℝ)) := by
      field_simp [hp0.ne', hp1.ne']
    have hterm2 : Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 2 =
        (Real.sqrt (4 * ((p : ℝ) - 1) / (p : ℝ)))⁻¹ := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        ← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
      congr 1; field_simp [hp0.ne', hp1.ne']
    rw [hsub, Real.sqrt_div (by simpa only [mul_div_assoc] using hE0_sq),
      show |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 2 =
        |E0| * (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 2) by ring,
      hterm2, ← div_eq_mul_inv, add_div]
  rw [dartoisMcKennaLHS_def, dartoisMcKennaSimplified_def, hlog_arg]
  have hmid : |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 4 *
      Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) - 4) =
      |E0| / (4 * (((p : ℝ) - 1) / (p : ℝ))) *
        Real.sqrt (E0 ^ 2 - 4 * (((p : ℝ) - 1) / (p : ℝ))) := by
    rw [show |E0| * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) / 4 *
        Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) - 4) =
        |E0| / 4 * (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) *
          Real.sqrt (E0 ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) - 4)) by ring, hrad1]
    field_simp [hp0.ne', hp1.ne']
  rw [hmid]
  field_simp [hp1.ne']; ring

/-- Exact identity between `(eq:agreq2)` and `phiSph p E0` for `2 ≤ p` and `uStar p ≤ E0`. -/
theorem dartoisMcKennaSimplified_eq_phiSph {p : ℕ} (hp : 2 ≤ p) {E0 : ℝ} (hE0 : uStar p ≤ E0) :
    dartoisMcKennaSimplified p E0 = phiSph p E0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' hp
  have hE0_pos : 0 < E0 := lt_of_lt_of_le (uStar_pos hp) hE0
  have huStar_eq : Real.sqrt (4 * ((p : ℝ) - 1) / (p : ℝ)) = uStar p := by
    rw [← uStar_sq hp, Real.sqrt_sq (uStar_pos hp).le]
  rw [dartoisMcKennaSimplified_def, phiSph_def, abs_of_pos hE0_pos, huStar_eq,
    show 4 * (((p : ℝ) - 1) / (p : ℝ)) = uStar p ^ 2 by rw [uStar_sq hp]; ring,
    show 4 * ((p : ℝ) - 1) / (p : ℝ) = uStar p ^ 2 by rw [uStar_sq hp],
    add_comm (Real.sqrt (E0 ^ 2 - uStar p ^ 2)) E0]
  field_simp [hp1.ne', (uStar_pos hp).ne']

/-- Combined identity `dartoisMcKennaLHS p E0 = phiSph p E0` for `2 ≤ p` and `uStar p ≤ E0`. -/
theorem dartoisMcKennaLHS_eq_phiSph {p : ℕ} (hp : 2 ≤ p) {E0 : ℝ} (hE0 : uStar p ≤ E0) :
    dartoisMcKennaLHS p E0 = phiSph p E0 :=
  (dartoisMcKennaLHS_eq_simplified hp hE0).trans (dartoisMcKennaSimplified_eq_phiSph hp hE0)

/-- Full analytical agreement with Dartois--McKenna (`eq:agreq1`–`eq:agreq2`): for all `2 ≤ p`
and `E0 ≥ 0` in the nontrivial domain `E0 * √(p / (p - 1)) ≥ 2`, `(eq:agreq1)` holds if and only
if `E0 = uGSSph p`. -/
theorem dartoisMcKenna_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) {E0 : ℝ} (hE0 : 0 ≤ E0)
    (hdom : 2 ≤ E0 * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1))) :
    dartoisMcKennaLHS p E0 = 0 ↔ E0 = uGSSph p := by
  have hu : uStar p ≤ E0 := (dartoisMcKenna_domain_iff hp).mp ⟨hE0, hdom⟩
  rw [dartoisMcKennaLHS_eq_phiSph hp hu, phiSph_eq_zero_iff_eq_uGSSph hp hu]

/-! ### Subag Parameterization and Section 3.1 Display Repairs (`eq:ldpeq14`,
`eq:agreq3`–`eq:agreq14`) -/

/-- Subag's ground-state energy formula `E_*(p, q_s)` from `(eq:agreq3)`
(`multpartsph.tex:1536`). -/
def subagEStar (p : ℕ) (qs : ℝ) : ℝ :=
  Real.sqrt (-Real.log (1 - qs) * (1 + (p : ℝ) * (qs⁻¹ - 1)))

/-- Definitional unfolding of `subagEStar`. -/
theorem subagEStar_def (p : ℕ) (qs : ℝ) :
    subagEStar p qs = Real.sqrt (-Real.log (1 - qs) * (1 + (p : ℝ) * (qs⁻¹ - 1))) := by rfl

/-- Subag's stationarity equation `(eq:agreq4)` (`multpartsph.tex:1541`) for `q_s ∈ (0, 1)`. -/
def SubagEq (p : ℕ) (qs : ℝ) : Prop :=
  qs ^ 2 / ((p : ℝ) * (1 - qs)) = -Real.log (1 - qs) / (1 + (p : ℝ) * (qs⁻¹ - 1))

/-- Definitional unfolding of `SubagEq`. -/
theorem SubagEq_def (p : ℕ) (qs : ℝ) :
    SubagEq p qs ↔
      qs ^ 2 / ((p : ℝ) * (1 - qs)) = -Real.log (1 - qs) / (1 + (p : ℝ) * (qs⁻¹ - 1)) := by rfl

/-- Plus-branch quadratic root `ẑ(p, u)` from `(eq:agreq7)` (`multpartsph.tex:1557`). -/
def subagZHat (p : ℕ) (u : ℝ) : ℝ :=
  (-(u ^ 2 - 2) + u * Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))) /
    (2 * (u ^ 2 - (p : ℝ)))

/-- Definitional unfolding of `subagZHat`. -/
theorem subagZHat_def (p : ℕ) (u : ℝ) :
    subagZHat p u =
      (-(u ^ 2 - 2) + u * Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))) /
        (2 * (u ^ 2 - (p : ℝ))) := by rfl

/-- Subag overlap parameter `q̂_s(p, u) = (1 + ẑ(p, u))⁻¹` from `(eq:agreq8)`
(`multpartsph.tex:1562`). -/
def subagQHat (p : ℕ) (u : ℝ) : ℝ :=
  (1 + subagZHat p u)⁻¹

/-- Definitional unfolding of `subagQHat`. -/
theorem subagQHat_def (p : ℕ) (u : ℝ) : subagQHat p u = (1 + subagZHat p u)⁻¹ := by rfl

/-- Disproof of the literal intermediate display `(eq:ldpeq14)` (`multpartsph.tex:1451`):
for every `2 ≤ p` and `uStar p ≤ u` with `0 < c3HatSph p u` (in particular for all `3 ≤ p`
and `uStar p ≤ u`, and for `p = 2` whenever `uStar 2 < u`), `(1/2) log(ĉ_3 (p - 1) + u) -
(1/4) log(p)` equals `(1/2) log(2 γ̂) < log(2 γ̂)`, so it strictly underestimates
`phi2Sph p u (c3HatSph p u)`. -/
theorem ldpeq14_literal_false {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u)
    (hc3 : 0 < c3HatSph p u) :
    phi2Sph p u (c3HatSph p u) ≠
      -(c3HatSph p u * u / 2) +
        2⁻¹ * Real.log (c3HatSph p u * ((p : ℝ) - 1) + u) - 4⁻¹ * Real.log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have h2γ_gt : 1 < 2 * sphGammaHat p (c3HatSph p u) := by
    rw [sphGammaHat_def]
    have hrad : (2 : ℝ) < Real.sqrt (c3HatSph p u ^ 2 * (p : ℝ) + 4) := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]
      exact Real.sqrt_lt_sqrt zero_le_four (by nlinarith [mul_pos (sq_pos_of_pos hc3) hp0])
    have hprod : 0 < c3HatSph p u * Real.sqrt p := mul_pos hc3 (Real.sqrt_pos.mpr hp0)
    linarith
  have hlog_pos : 0 < Real.log (2 * sphGammaHat p (c3HatSph p u)) := Real.log_pos h2γ_gt
  have h9 := two_mul_sphGammaHat_c3HatSph_mul_sqrt hp hu
  have hlog9 : Real.log (c3HatSph p u * ((p : ℝ) - 1) + u) =
      Real.log (2 * sphGammaHat p (c3HatSph p u)) + 2⁻¹ * Real.log (p : ℝ) := by
    rw [← h9, Real.log_mul (by linarith) (Real.sqrt_pos.mpr hp0).ne', Real.log_sqrt hp0.le]; ring
  rw [phi2Sph_c3HatSph_eq_ldpeq13 hp hu, hlog9]
  intro heq
  linarith

/-- Identity `(eq:agreq11)`–`(eq:agreq12)` (`multpartsph.tex:1586–1592`):
`((-2 (p - 1) ĉ_3 - 2 u) / (4 (p - 1)))⁻¹ = -u + √(u^2 - 4 (p - 1) / p)` for `2 ≤ p`,
`uStar p ≤ u`. -/
theorem agreq12_eq {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    ((-2 * ((p : ℝ) - 1) * c3HatSph p u - 2 * u) / (4 * ((p : ℝ) - 1)))⁻¹ =
      -u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' hp
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos hp) hu
  have hsub_nn : 0 ≤ u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ) := by
    rw [← uStar_sq hp]; nlinarith [uStar_pos hp]
  have hrad_eq : Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ)) =
      (p : ℝ) * Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) := by
    rw [show ((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ) =
        (p : ℝ) ^ 2 * (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) by field_simp [hp0.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp0.le]
  have hnum : -2 * ((p : ℝ) - 1) * c3HatSph p u - 2 * u =
      -(p : ℝ) * (u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))) := by
    rw [c3HatSph_def, hrad_eq]; field_simp [hp1.ne']; ring
  have hpos_sum : 0 < u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) :=
    add_pos_of_pos_of_nonneg hu0 (Real.sqrt_nonneg _)
  have hconj : (u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))) *
      (-u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))) = -(4 * ((p : ℝ) - 1) / (p : ℝ)) := by
    linear_combination Real.sq_sqrt hsub_nn
  rw [hnum, inv_div]
  have hden_ne : -(p : ℝ) * (u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hp0.ne') hpos_sum.ne'
  rw [div_eq_iff hden_ne]
  have hp_mul : (p : ℝ) * (-(4 * ((p : ℝ) - 1) / (p : ℝ))) = -(4 * ((p : ℝ) - 1)) := by
    field_simp [hp0.ne']
  linear_combination (p : ℝ) * hconj + hp_mul

/-- Disproof of the literal sign-dropped display `(eq:agreq12a)` (`multpartsph.tex:1597`):
for every `2 ≤ p` and `uStar p ≤ u`, `(p - 1) / (√p γ̂) > 0` while
`-u + √(u^2 - 4 (p - 1) / p) < 0`. -/
theorem agreq12a_literal_false {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    ((p : ℝ) - 1) / (Real.sqrt p * sphGammaHat p (c3HatSph p u)) ≠
      -u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' hp
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos hp) hu
  have hlhs_pos : 0 < ((p : ℝ) - 1) / (Real.sqrt p * sphGammaHat p (c3HatSph p u)) :=
    div_pos hp1 (mul_pos (Real.sqrt_pos.mpr hp0) (sphGammaHat_pos p _))
  have hsqrt_lt : Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) < u := by
    have h4 : 0 < 4 * ((p : ℝ) - 1) / (p : ℝ) := by positivity
    rw [Real.sqrt_lt' hu0]; linarith
  linarith

/-- Repaired identity `(eq:agreq12a)` restoring the leading minus sign:
`-((p - 1) / (√p γ̂)) = -u + √(u^2 - 4 (p - 1) / p)` for `2 ≤ p` and `uStar p ≤ u`. -/
theorem agreq12a_repaired {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    -(((p : ℝ) - 1) / (Real.sqrt p * sphGammaHat p (c3HatSph p u))) =
      -u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' hp
  have hγ_pos : 0 < sphGammaHat p (c3HatSph p u) := sphGammaHat_pos p _
  have h9 := two_mul_sphGammaHat_c3HatSph_mul_sqrt hp hu
  rw [← agreq12_eq hp hu, inv_div]
  have hden : -2 * ((p : ℝ) - 1) * c3HatSph p u - 2 * u =
      -4 * sphGammaHat p (c3HatSph p u) * Real.sqrt p := by linarith
  rw [hden]
  field_simp [hp1.ne', (Real.sqrt_pos.mpr hp0).ne', hγ_pos.ne']

/-! ### Subag Algebraic Identities (`eq:agreq5`–`eq:agreq22`) for `3 ≤ p` -/

/-- Strict positivity `0 < subagZHat p u` for `3 ≤ p` and `u ∈ [uStar p, √p)`. -/
theorem subagZHat_pos {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u) (hu_hi : u < Real.sqrt p) :
    0 < subagZHat p u := by
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp3 : (3 : ℝ) ≤ p := mod_cast hp
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos hp2) hu_lo
  have hu_sq_lt : u ^ 2 < (p : ℝ) := by
    simpa only [Real.sq_sqrt hp0.le] using sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hp0]) hu_hi
  have hu_sq_gt2 : 2 < u ^ 2 := by
    have h1 : uStar p ^ 2 ≤ u ^ 2 := by nlinarith [uStar_pos hp2]
    rw [uStar_sq hp2] at h1
    have h2 : (2 : ℝ) < 4 * ((p : ℝ) - 1) / (p : ℝ) := by
      rw [lt_div_iff₀ hp0]; linarith
    linarith
  have hsub_nn : 0 ≤ u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ) := by
    rw [← uStar_sq hp2]; nlinarith [uStar_pos hp2]
  have hrad_lt : u * Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) < u ^ 2 - 2 := by
    have hsq : (u * Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))) ^ 2 < (u ^ 2 - 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsub_nn]
      have hdiff : (u ^ 2 - 2) ^ 2 - u ^ 2 * (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) =
          4 / (p : ℝ) * ((p : ℝ) - u ^ 2) := by field_simp [hp0.ne']; ring
      have hpos : 0 < 4 / (p : ℝ) * ((p : ℝ) - u ^ 2) := mul_pos (by positivity) (by linarith)
      linarith
    nlinarith [mul_nonneg hu0.le (Real.sqrt_nonneg (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)))]
  rw [subagZHat_def]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Quadratic equation `(eq:agreq6)` for `subagZHat p u` (`3 ≤ p`, `u ∈ [uStar p, √p)`). -/
theorem subagZHat_quad_eq {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u)
    (hu_hi : u < Real.sqrt p) :
    subagZHat p u ^ 2 * (u ^ 2 - (p : ℝ)) * (p : ℝ) +
      subagZHat p u * (u ^ 2 - 2) * (p : ℝ) - 1 = 0 := by
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos hp2) hu_lo
  have hu_sq_lt : u ^ 2 < (p : ℝ) := by
    simpa only [Real.sq_sqrt hp0.le] using sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hp0]) hu_hi
  have hden_ne : u ^ 2 - (p : ℝ) ≠ 0 := by linarith
  have hsub_nn : 0 ≤ u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ) := by
    rw [← uStar_sq hp2]; nlinarith [uStar_pos hp2]
  set s : ℝ := Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ))
  have hsq : (p : ℝ) * s ^ 2 = (p : ℝ) * u ^ 2 - 4 * ((p : ℝ) - 1) := by
    rw [show s ^ 2 = u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ) from Real.sq_sqrt hsub_nn]
    field_simp [hp0.ne']
  rw [subagZHat_def]
  change ((-(u ^ 2 - 2) + u * s) / (2 * (u ^ 2 - (p : ℝ)))) ^ 2 * (u ^ 2 - (p : ℝ)) * (p : ℝ) +
    (-(u ^ 2 - 2) + u * s) / (2 * (u ^ 2 - (p : ℝ))) * (u ^ 2 - 2) * (p : ℝ) - 1 = 0
  field_simp [hden_ne]
  linear_combination u ^ 2 * hsq

/-- Equivalent rational form `(eq:agreq5)` for `subagZHat p u`. -/
theorem subagZHat_agreq5 {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u)
    (hu_hi : u < Real.sqrt p) :
    1 / ((p : ℝ) * subagZHat p u * (1 + subagZHat p u)) =
      u ^ 2 / (1 + (p : ℝ) * subagZHat p u) ^ 2 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hz_pos : 0 < subagZHat p u := subagZHat_pos hp hu_lo hu_hi
  have hq := subagZHat_quad_eq hp hu_lo hu_hi
  field_simp [hp0.ne', hz_pos.ne', (by positivity : 1 + subagZHat p u ≠ 0),
    (by positivity : 1 + (p : ℝ) * subagZHat p u ≠ 0)]
  linarith

/-- Identity `(eq:agreq13)`–`(eq:agreq14)` (`multpartsph.tex:1602–1607`). -/
theorem agreq14_eq {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u) (hu_hi : u < Real.sqrt p) :
    (2 * (u ^ 2 - (p : ℝ)) * subagZHat p u - 2) / u =
      -u + Real.sqrt (u ^ 2 - 4 * ((p : ℝ) - 1) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos (by omega)) hu_lo
  have hu_sq_lt : u ^ 2 < (p : ℝ) := by
    simpa only [Real.sq_sqrt hp0.le] using sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hp0]) hu_hi
  have hden_ne : u ^ 2 - (p : ℝ) ≠ 0 := by linarith
  rw [subagZHat_def]
  field_simp [hu0.ne', hden_ne]; ring

/-- Key identity `(eq:agreq10)` (`multpartsph.tex:1572`), proved via `(eq:agreq15)`–`(eq:agreq16)`:
`1 / (4 γ̂^2) = ẑ / (1 + ẑ)` for `3 ≤ p` and `u ∈ [uStar p, √p)`. -/
theorem agreq10_eq {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u) (hu_hi : u < Real.sqrt p) :
    (4 * sphGammaHat p (c3HatSph p u) ^ 2)⁻¹ = subagZHat p u / (1 + subagZHat p u) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' (by omega)
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos (by omega)) hu_lo
  have hγ_pos : 0 < sphGammaHat p (c3HatSph p u) := sphGammaHat_pos p _
  have hz_pos : 0 < subagZHat p u := subagZHat_pos hp hu_lo hu_hi
  set z := subagZHat p u
  have hq : z ^ 2 * (u ^ 2 - (p : ℝ)) * (p : ℝ) + z * (u ^ 2 - 2) * (p : ℝ) - 1 = 0 :=
    subagZHat_quad_eq hp hu_lo hu_hi
  have heq_neg : -(((p : ℝ) - 1) / (Real.sqrt p * sphGammaHat p (c3HatSph p u))) =
      (2 * (u ^ 2 - (p : ℝ)) * z - 2) / u :=
    (agreq12a_repaired (by omega) hu_lo).trans (agreq14_eq hp hu_lo hu_hi).symm
  have hsq : ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * sphGammaHat p (c3HatSph p u) ^ 2) =
      ((2 * (u ^ 2 - (p : ℝ)) * z - 2) / u) ^ 2 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) heq_neg
    rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt hp0.le] at h
    exact h
  have h15 : (4 * sphGammaHat p (c3HatSph p u) ^ 2)⁻¹ =
      (-z * (u ^ 2 - (p : ℝ)) * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 := by
    have hstep : ((2 * (u ^ 2 - (p : ℝ)) * z - 2) / u) ^ 2 =
        4 * (-z * (u ^ 2 - (p : ℝ)) + (p : ℝ)⁻¹) := by
      field_simp [hu0.ne', hp0.ne']
      linear_combination 4 * (u ^ 2 - (p : ℝ)) * hq
    rw [hstep] at hsq
    field_simp [hp0.ne', hp1.ne', hγ_pos.ne'] at hsq ⊢
    linarith
  have h16 : z / (1 + z) = (-z * (u ^ 2 - (p : ℝ)) * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 := by
    field_simp [hp1.ne', (by positivity : 1 + z ≠ 0)]
    linear_combination hq
  exact h15.trans h16.symm

/-- Intermediate identity `(eq:agreq17)` (`multpartsph.tex:1647`):
`-ĉ_3 u = u^2 / (p - 1) + 2 u^2 / (2 ẑ (u^2 - p) - 2)` for `3 ≤ p`, `u ∈ [uStar p, √p)`. -/
theorem agreq17_eq {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u) (hu_hi : u < Real.sqrt p) :
    -c3HatSph p u * u =
      u ^ 2 / ((p : ℝ) - 1) + 2 * u ^ 2 / (2 * subagZHat p u * (u ^ 2 - (p : ℝ)) - 2) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' (by omega)
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos (by omega)) hu_lo
  have hu_sq_lt : u ^ 2 < (p : ℝ) := by
    simpa only [Real.sq_sqrt hp0.le] using sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hp0]) hu_hi
  have hz_pos : 0 < subagZHat p u := subagZHat_pos hp hu_lo hu_hi
  have hden2 : 2 * subagZHat p u * (u ^ 2 - (p : ℝ)) - 2 ≠ 0 := by nlinarith
  have hden1 : -2 * ((p : ℝ) - 1) * c3HatSph p u - 2 * u ≠ 0 := by
    have h9 := two_mul_sphGammaHat_c3HatSph_mul_sqrt (by omega : 2 ≤ p) hu_lo
    have hpos : 0 < sphGammaHat p (c3HatSph p u) * Real.sqrt p :=
      mul_pos (sphGammaHat_pos p _) (Real.sqrt_pos.mpr hp0)
    linarith
  have hcomb : 4 * ((p : ℝ) - 1) / (-2 * ((p : ℝ) - 1) * c3HatSph p u - 2 * u) =
      (2 * (u ^ 2 - (p : ℝ)) * subagZHat p u - 2) / u := by
    have h := (agreq12_eq (by omega) hu_lo).trans (agreq14_eq hp hu_lo hu_hi).symm
    rwa [inv_div] at h
  have hcross : 4 * ((p : ℝ) - 1) * u =
      (2 * (u ^ 2 - (p : ℝ)) * subagZHat p u - 2) *
        (-2 * ((p : ℝ) - 1) * c3HatSph p u - 2 * u) :=
    (div_eq_div_iff hden1 hu0.ne').mp hcomb
  rw [div_add_div _ _ hp1.ne' hden2, eq_div_iff (mul_ne_zero hp1.ne' hden2)]
  linear_combination -(1 / 2 : ℝ) * u * hcross

/-- Key identity `(eq:agreq10a)` (`multpartsph.tex:1573`), proved via `(eq:agreq17)`–`(eq:agreq22)`:
`-ĉ_3 u = -(1 + p ẑ) / (p ẑ (1 + ẑ))` for `3 ≤ p` and `u ∈ [uStar p, √p)`. -/
theorem agreq10a_eq {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u) (hu_hi : u < Real.sqrt p) :
    -c3HatSph p u * u =
      -(1 + (p : ℝ) * subagZHat p u) / ((p : ℝ) * subagZHat p u * (1 + subagZHat p u)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := real_sub_one_pos' (by omega)
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos (by omega)) hu_lo
  have hu_sq_lt : u ^ 2 < (p : ℝ) := by
    simpa only [Real.sq_sqrt hp0.le] using sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hp0]) hu_hi
  have hz_pos : 0 < subagZHat p u := subagZHat_pos hp hu_lo hu_hi
  set z := subagZHat p u
  have hden2 : 2 * z * (u ^ 2 - (p : ℝ)) - 2 ≠ 0 := by nlinarith
  have hq : z ^ 2 * (u ^ 2 - (p : ℝ)) * (p : ℝ) + z * (u ^ 2 - 2) * (p : ℝ) - 1 = 0 :=
    subagZHat_quad_eq hp hu_lo hu_hi
  have h22 : -(1 + (p : ℝ) * z) / ((p : ℝ) * z * (1 + z)) =
      u ^ 2 / ((p : ℝ) - 1) + 2 * u ^ 2 / (2 * z * (u ^ 2 - (p : ℝ)) - 2) := by
    rw [div_add_div _ _ hp1.ne' hden2,
      div_eq_div_iff (by positivity : (p : ℝ) * z * (1 + z) ≠ 0) (mul_ne_zero hp1.ne' hden2)]
    linear_combination (-2 * u ^ 2 * z - 2 * ((p : ℝ) - 1)) * hq
  exact (agreq17_eq hp hu_lo hu_hi).trans h22.symm

/-- Direct connection between `phiSph p u` and Subag's residual in terms of `subagZHat p u`:
`phiSph p u = (1/2) (-(1 + p ẑ) / (p ẑ (1 + ẑ)) - log(ẑ / (1 + ẑ)))`. -/
theorem phiSph_eq_subag_residual {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu_lo : uStar p ≤ u)
    (hu_hi : u < Real.sqrt p) :
    phiSph p u =
      2⁻¹ * (-(1 + (p : ℝ) * subagZHat p u) / ((p : ℝ) * subagZHat p u * (1 + subagZHat p u)) -
        Real.log (subagZHat p u / (1 + subagZHat p u))) := by
  have hγ_pos : 0 < sphGammaHat p (c3HatSph p u) := sphGammaHat_pos p _
  have hlog : Real.log (2 * sphGammaHat p (c3HatSph p u)) =
      -(2⁻¹ * Real.log (subagZHat p u / (1 + subagZHat p u))) := by
    rw [← agreq10_eq hp hu_lo hu_hi, Real.log_inv,
      show 4 * sphGammaHat p (c3HatSph p u) ^ 2 = (2 * sphGammaHat p (c3HatSph p u)) ^ 2 by ring,
      Real.log_pow]
    push_cast; ring
  rw [phiSph_eq_ldpeq13 (by omega) hu_lo, hlog,
    show -(c3HatSph p u * u / 2) = 2⁻¹ * (-c3HatSph p u * u) by ring, agreq10a_eq hp hu_lo hu_hi]
  ring

/-! ### Existence, Uniqueness, and Full Analytical Agreement with Subag (`3 ≤ p`) -/

/-- Forward agreement: for every `3 ≤ p`, `q̂_s = subagQHat p (uGSSph p)` lies in `(0, 1)`,
solves Subag's equation `(eq:agreq4)`, and satisfies `subagEStar p q̂_s = uGSSph p`. -/
theorem subag_solution_at_uGSSph {p : ℕ} (hp : 3 ≤ p) :
    subagQHat p (uGSSph p) ∈ Set.Ioo (0 : ℝ) 1 ∧
      SubagEq p (subagQHat p (uGSSph p)) ∧
      subagEStar p (subagQHat p (uGSSph p)) = uGSSph p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hu_Ioo := uGSSph_mem_Ioo hp
  have hu_pos : 0 < uGSSph p := lt_trans (uStar_pos (by omega)) hu_Ioo.1
  set z := subagZHat p (uGSSph p) with hz_def
  have hz_pos : 0 < z := subagZHat_pos hp hu_Ioo.1.le hu_Ioo.2
  have hq_mem : subagQHat p (uGSSph p) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [subagQHat_def, ← hz_def]
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have h1q : 1 - subagQHat p (uGSSph p) = z / (1 + z) := by
    rw [subagQHat_def, ← hz_def]; field_simp [(by linarith : 1 + z ≠ 0)]; ring
  have hqinv : (subagQHat p (uGSSph p))⁻¹ - 1 = z := by
    rw [subagQHat_def, ← hz_def, inv_inv]; ring
  have hphi0 : phiSph p (uGSSph p) = 0 := phiSph_uGSSph_eq_zero (by omega)
  rw [phiSph_eq_subag_residual hp hu_Ioo.1.le hu_Ioo.2, ← hz_def] at hphi0
  have hlog_eq : -Real.log (z / (1 + z)) = (1 + (p : ℝ) * z) / ((p : ℝ) * z * (1 + z)) := by
    linarith [neg_div ((p : ℝ) * z * (1 + z)) (1 + (p : ℝ) * z)]
  have hSubag : SubagEq p (subagQHat p (uGSSph p)) := by
    rw [SubagEq_def, h1q, hqinv, hlog_eq, subagQHat_def, ← hz_def]
    field_simp [hp0.ne', hz_pos.ne', (by linarith : 1 + z ≠ 0),
      (by positivity : 1 + (p : ℝ) * z ≠ 0)]
  have hEStar : subagEStar p (subagQHat p (uGSSph p)) = uGSSph p := by
    rw [subagEStar_def, h1q, hqinv, hlog_eq]
    have h5 := subagZHat_agreq5 hp hu_Ioo.1.le hu_Ioo.2
    rw [← hz_def] at h5
    have hsq : (1 + (p : ℝ) * z) / ((p : ℝ) * z * (1 + z)) * (1 + (p : ℝ) * z) =
        uGSSph p ^ 2 := by
      field_simp [hp0.ne', hz_pos.ne', (by linarith : 1 + z ≠ 0),
        (by positivity : 1 + (p : ℝ) * z ≠ 0)] at h5 ⊢
      linarith
    rw [hsq, Real.sqrt_sq hu_pos.le]
  exact ⟨hq_mem, hSubag, hEStar⟩

private def subagZFn (p : ℕ) (z : ℝ) : ℝ :=
  Real.log (1 + z⁻¹) - (1 + (p : ℝ) * z) / ((p : ℝ) * z * (1 + z))

private lemma hasDerivAt_subagZFn {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (subagZFn p) ((1 - ((p : ℝ) - 2) * z) / ((p : ℝ) * z ^ 2 * (1 + z) ^ 2)) z := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have h1z : (0 : ℝ) < 1 + z := by linarith
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t⁻¹)) (-(1 / (z * (1 + z)))) z := by
    have hin : HasDerivAt (fun t : ℝ ↦ 1 + t⁻¹) (-(z ^ 2)⁻¹) z :=
      (hasDerivAt_inv hz.ne').const_add 1
    convert hin.log (by positivity : 1 + z⁻¹ ≠ 0) using 1
    field_simp [hz.ne', h1z.ne']; ring
  have hrat : HasDerivAt (fun t : ℝ ↦ (1 + (p : ℝ) * t) / ((p : ℝ) * t * (1 + t)))
      (-(((p : ℝ) * z ^ 2 + 2 * z + 1) / ((p : ℝ) * z ^ 2 * (1 + z) ^ 2))) z := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 + (p : ℝ) * t) (p : ℝ) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (p : ℝ)).const_add 1
    have hden : HasDerivAt (fun t : ℝ ↦ (p : ℝ) * t * (1 + t)) ((p : ℝ) * (1 + 2 * z)) z := by
      convert ((hasDerivAt_id' z).const_mul (p : ℝ)).mul ((hasDerivAt_id' z).const_add 1) using 1
      ring
    convert hnum.div hden (by positivity : (p : ℝ) * z * (1 + z) ≠ 0) using 1
    field_simp [hp0.ne', hz.ne', h1z.ne']; ring
  have hsub : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t⁻¹) - (1 + (p : ℝ) * t) /
      ((p : ℝ) * t * (1 + t)))
      ((1 - ((p : ℝ) - 2) * z) / ((p : ℝ) * z ^ 2 * (1 + z) ^ 2)) z := by
    convert hlog.sub hrat using 1
    field_simp [hp0.ne', hz.ne', h1z.ne']; ring
  exact hsub

private lemma tendsto_subagZFn_atTop {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (subagZFn p) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have ht1 : Tendsto (fun z : ℝ ↦ Real.log (1 + z⁻¹)) atTop (𝓝 0) := by
    have hin : Tendsto (fun z : ℝ ↦ (1 : ℝ) + z⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    simpa only [Real.log_one, Function.comp_def] using
      ((Real.continuousAt_log one_ne_zero).tendsto).comp hin
  have ht2 : Tendsto (fun z : ℝ ↦ (1 + (p : ℝ) * z) / ((p : ℝ) * z * (1 + z))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ ((p : ℝ) * z)⁻¹ + (((p : ℝ) - 1) / (p : ℝ)) * (1 + z)⁻¹)
        atTop (𝓝 0) := by
      have ha : Tendsto (fun z : ℝ ↦ ((p : ℝ) * z)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hp0)
      have hb : Tendsto (fun z : ℝ ↦ (((p : ℝ) - 1) / (p : ℝ)) * (1 + z)⁻¹) atTop (𝓝 0) := by
        have hinv : Tendsto (fun z : ℝ ↦ (1 + z)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
        simpa only [mul_zero] using hinv.const_mul (((p : ℝ) - 1) / (p : ℝ))
      simpa only [add_zero] using ha.add hb
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z hz
    field_simp [hp0.ne', hz.ne', (by linarith : 1 + z ≠ 0)]; ring
  have hsub : Tendsto (fun z : ℝ ↦ Real.log (1 + z⁻¹) -
      (1 + (p : ℝ) * z) / ((p : ℝ) * z * (1 + z))) atTop (𝓝 0) := by
    simpa only [sub_zero] using ht1.sub ht2
  exact hsub

private lemma subagEq_iff_subagZFn_eq_zero {p : ℕ} (hp : 1 ≤ p) {qs : ℝ}
    (hqs : qs ∈ Set.Ioo (0 : ℝ) 1) :
    SubagEq p qs ↔ subagZFn p (qs⁻¹ - 1) = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < qs := hqs.1
  have hq1 : 0 < 1 - qs := sub_pos.mpr hqs.2
  set z := qs⁻¹ - 1 with hz_def
  have hz_pos : 0 < z := by
    rw [hz_def, sub_pos]; exact (one_lt_inv₀ hq0).mpr hqs.2
  have h1z : 1 + z = qs⁻¹ := by rw [hz_def]; ring
  have h1q : 1 - qs = (1 + z⁻¹)⁻¹ := by
    have h1 : 1 + z⁻¹ = (1 - qs)⁻¹ := by
      rw [hz_def]; field_simp [hq0.ne', hq1.ne', (by linarith [hz_pos] : qs⁻¹ - 1 ≠ 0)]; ring
    rw [h1, inv_inv]
  have hlog : -Real.log (1 - qs) = Real.log (1 + z⁻¹) := by
    rw [h1q, Real.log_inv, neg_neg]
  have hlhs : qs ^ 2 / ((p : ℝ) * (1 - qs)) = 1 / ((p : ℝ) * z * (1 + z)) := by
    rw [h1z, hz_def]; field_simp [hp0.ne', hq0.ne', hq1.ne']
  rw [SubagEq_def, subagZFn, hlog, hlhs, sub_eq_zero]
  have hden_pos : 0 < 1 + (p : ℝ) * z := by positivity
  constructor
  · intro h
    have hmul := congrArg (fun t : ℝ ↦ t * (1 + (p : ℝ) * z)) h
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    rw [← hmul]; ring
  · intro h
    rw [← hz_def, h]; field_simp [hp0.ne', hz_pos.ne', (by linarith : 1 + z ≠ 0), hden_pos.ne']

/-- Uniqueness of the Subag overlap parameter: for every `3 ≤ p`, there is a unique
`q_s ∈ (0, 1)` solving `(eq:agreq4)`, namely `subagQHat p (uGSSph p)`. -/
theorem subag_exists_unique {p : ℕ} (hp : 3 ≤ p) :
    ∃! qs : ℝ, qs ∈ Set.Ioo (0 : ℝ) 1 ∧ SubagEq p qs := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := real_sub_two_pos' hp
  obtain ⟨hq_mem, hq_eq, _⟩ := subag_solution_at_uGSSph hp
  refine ⟨subagQHat p (uGSSph p), ⟨hq_mem, hq_eq⟩, ?_⟩
  rintro qs ⟨hqs_mem, hqs_eq⟩
  let z0 : ℝ := ((p : ℝ) - 2)⁻¹
  have hz0_pos : 0 < z0 := inv_pos.mpr hp2
  have hcont : ContinuousOn (subagZFn p) (Set.Ioi 0) := fun z hz ↦
    (hasDerivAt_subagZFn (by omega) hz).continuousAt.continuousWithinAt
  have hstrictInc : StrictMonoOn (subagZFn p) (Set.Ioc 0 z0) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 z0) (hcont.mono Set.Ioc_subset_Ioi_self) fun z hz ↦ by
      rw [interior_Ioc] at hz
      have hz_pos : 0 < z := hz.1
      rw [(hasDerivAt_subagZFn (by omega) hz_pos).deriv]
      have hnum : 0 < 1 - ((p : ℝ) - 2) * z := by
        have hlt := (mul_lt_mul_iff_right₀ hp2).mpr hz.2
        rw [mul_inv_cancel₀ hp2.ne'] at hlt; linarith
      exact div_pos hnum (by positivity)
  have hstrictDec : StrictAntiOn (subagZFn p) (Set.Ici z0) :=
    strictAntiOn_of_deriv_neg (convex_Ici z0)
      (hcont.mono fun z hz ↦ lt_of_lt_of_le hz0_pos hz) fun z hz ↦ by
      rw [interior_Ici] at hz
      have hz_pos : 0 < z := lt_trans hz0_pos hz
      rw [(hasDerivAt_subagZFn (by omega) hz_pos).deriv]
      have hnum : 1 - ((p : ℝ) - 2) * z < 0 := by
        have hlt := (mul_lt_mul_iff_right₀ hp2).mpr hz
        rw [mul_inv_cancel₀ hp2.ne'] at hlt; linarith
      exact div_neg_of_neg_of_pos hnum (by positivity)
  have hpos_ge : ∀ z ≥ z0, 0 < subagZFn p z := fun z hz ↦ by
    have hgt := hstrictDec hz (le_trans hz (le_of_lt (lt_add_one z))) (lt_add_one z)
    have hge_lim : 0 ≤ subagZFn p (z + 1) :=
      le_of_tendsto (tendsto_subagZFn_atTop (p := p) (by omega)) (by
        filter_upwards [Filter.eventually_ge_atTop (z + 1)] with w hw
        rcases eq_or_lt_of_le hw with rfl | hlt
        · exact le_rfl
        · exact (hstrictDec (le_trans hz (by linarith)) (le_trans hz (by linarith)) hlt).le)
    linarith
  have huniq_z : ∀ z₁ z₂ : ℝ, 0 < z₁ → 0 < z₂ → subagZFn p z₁ = 0 → subagZFn p z₂ = 0 →
      z₁ = z₂ := fun z₁ z₂ hz₁ hz₂ hf₁ hf₂ ↦ by
    have hle1 : z₁ ≤ z0 := le_of_not_gt fun hgt ↦ by linarith [hpos_ge z₁ hgt.le]
    have hle2 : z₂ ≤ z0 := le_of_not_gt fun hgt ↦ by linarith [hpos_ge z₂ hgt.le]
    exact hstrictInc.injOn ⟨hz₁, hle1⟩ ⟨hz₂, hle2⟩ (hf₁.trans hf₂.symm)
  have hz1_pos : 0 < qs⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hqs_mem.1).mpr hqs_mem.2)
  have hz2_pos : 0 < (subagQHat p (uGSSph p))⁻¹ - 1 :=
    sub_pos.mpr ((one_lt_inv₀ hq_mem.1).mpr hq_mem.2)
  have hz_eq := huniq_z _ _ hz1_pos hz2_pos
    ((subagEq_iff_subagZFn_eq_zero (by omega) hqs_mem).mp hqs_eq)
    ((subagEq_iff_subagZFn_eq_zero (by omega) hq_mem).mp hq_eq)
  have hinv_eq : qs⁻¹ = (subagQHat p (uGSSph p))⁻¹ := by linarith
  exact inv_injective hinv_eq

/-- Converse agreement with Subag: for every `3 ≤ p` and every `q_s ∈ (0, 1)` solving
`(eq:agreq4)`, `subagEStar p q_s = uGSSph p`. -/
theorem subag_eq_uGSSph {p : ℕ} (hp : 3 ≤ p) {qs : ℝ} (hqs : qs ∈ Set.Ioo (0 : ℝ) 1)
    (heq : SubagEq p qs) :
    subagEStar p qs = uGSSph p := by
  obtain ⟨_, _, huniq⟩ := subag_exists_unique hp
  have hsol := subag_solution_at_uGSSph hp
  have hq : qs = subagQHat p (uGSSph p) := by
    have h1 := huniq qs ⟨hqs, heq⟩
    have h2 := huniq (subagQHat p (uGSSph p)) ⟨hsol.1, hsol.2.1⟩
    exact h1.trans h2.symm
  rw [hq]
  exact hsol.2.2

/-- Full analytical agreement between Subag (`eq:agreq3`–`eq:agreq4`), Dartois--McKenna
(`eq:agreq1`–`eq:agreq2`), and the spherical LDP threshold `uGSSph p` for all `3 ≤ p`. -/
theorem analytical_agreement_subag_dartoisMcKenna {p : ℕ} (hp : 3 ≤ p) {qs E0 : ℝ}
    (hqs : qs ∈ Set.Ioo (0 : ℝ) 1) (hSubag : SubagEq p qs)
    (hE0_nn : 0 ≤ E0) (hE0_dom : 2 ≤ E0 * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)))
    (hDM : dartoisMcKennaLHS p E0 = 0) :
    subagEStar p qs = uGSSph p ∧ E0 = uGSSph p ∧ subagEStar p qs = E0 := by
  have hS : subagEStar p qs = uGSSph p := subag_eq_uGSSph hp hqs hSubag
  have hD : E0 = uGSSph p := (dartoisMcKenna_eq_zero_iff (by omega) hE0_nn hE0_dom).mp hDM
  exact ⟨hS, hD, hS.trans hD.symm⟩

/-! ### Boundary Behavior at `p = 2` -/

/-- At `p = 2`, Subag's equation `(eq:agreq4)` has no interior solution `q_s ∈ (0, 1)`. -/
theorem subag_no_solution_p2 {qs : ℝ} (hqs : qs ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ SubagEq 2 qs := by
  rw [subagEq_iff_subagZFn_eq_zero (by omega) hqs]
  have hz_pos : 0 < qs⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hqs.1).mpr hqs.2)
  have hqi_pos : 0 < qs⁻¹ := inv_pos.mpr hqs.1
  have hcont : ContinuousOn (subagZFn 2) (Set.Ioi 0) := fun z hz ↦
    (hasDerivAt_subagZFn (by omega) hz).continuousAt.continuousWithinAt
  have hstrictInc : StrictMonoOn (subagZFn 2) (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun z hz ↦ by
      rw [interior_Ioi] at hz
      have hz0 : 0 < z := hz
      rw [(hasDerivAt_subagZFn (by omega) hz0).deriv]
      norm_num; positivity
  have hlt : subagZFn 2 (qs⁻¹ - 1) < subagZFn 2 (qs⁻¹) :=
    hstrictInc hz_pos hqi_pos (by linarith)
  have hle_lim : subagZFn 2 (qs⁻¹) ≤ 0 :=
    ge_of_tendsto (tendsto_subagZFn_atTop (p := 2) (by decide)) (by
      filter_upwards [Filter.eventually_ge_atTop (qs⁻¹)] with w hw
      rcases eq_or_lt_of_le hw with rfl | hgt
      · exact le_rfl
      · exact (hstrictInc hqi_pos (lt_trans hqi_pos hgt) hgt).le)
  linarith

/-- At `p = 2`, the denominator `2 (uGSSph 2 ^ 2 - 2)` of `(eq:agreq7)` vanishes. -/
theorem subagZHat_denom_p2_eq_zero : 2 * (uGSSph 2 ^ 2 - (2 : ℕ)) = 0 := by
  rw [uGSSph_two, Real.sq_sqrt zero_le_two]; norm_num

/-- At `p = 2`, the degenerate boundary limit `q_s → 0+` of Subag's energy formula `(eq:agreq3)`
recovers `uGSSph 2 = √2`. -/
theorem tendsto_subagEStar_two_nhdsGT_zero :
    Tendsto (subagEStar 2) (𝓝[>] 0) (𝓝 (uGSSph 2)) := by
  have hd : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
    have hin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub 1
    convert (hin.log (by norm_num)).neg using 1; norm_num
  have hslope : Tendsto (fun qs : ℝ ↦ (-Real.log (1 - qs)) / qs) (𝓝[>] 0) (𝓝 1) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with qs hqs
    simp [slope_def_field]
  have hfac : Tendsto (fun qs : ℝ ↦ (2 : ℝ) - qs) (𝓝[>] 0) (𝓝 2) := by
    have hc : Continuous fun qs : ℝ ↦ (2 : ℝ) - qs := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun qs : ℝ ↦ (-Real.log (1 - qs)) / qs * (2 - qs)) (𝓝[>] 0) (𝓝 2) := by
    simpa only [one_mul] using hslope.mul hfac
  have hsqrt : Tendsto (fun qs : ℝ ↦ Real.sqrt ((-Real.log (1 - qs)) / qs * (2 - qs)))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)) :=
    (Real.continuous_sqrt.tendsto 2).comp hprod
  rw [uGSSph_two]
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with qs (hqs : 0 < qs)
  rw [subagEStar_def]
  congr 1; push_cast; field_simp [hqs.ne']; ring

/-! ### Spherical Instantiation of `Corollary 3` (`(eq:ldpeq19)` and `multpartsph.tex:1966`) -/

/-- Exact `2-spl RDT` limit on the unit sphere: for all `2 ≤ p` and `0 < c3`,
`(√p)⁻¹ * xiU0 p n (unitSphere n) (c3 * √n) → sphGSObj p c3` as `n → ∞`. -/
theorem tendsto_inv_sqrt_p_mul_xiU0_unitSphere {p : ℕ} (hp : 2 ≤ p) {c3 : ℝ} (hc3 : 0 < c3) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt p)⁻¹ * xiU0 p n (unitSphere n) (c3 * Real.sqrt n))
      atTop (𝓝 (sphGSObj p c3)) := by
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have ht0 := tendsto_inv_n_log_integral_exp_mul_norm (mul_pos hc3 hsrp_pos)
  have ht1 := (ht0.const_mul c3⁻¹).const_add (-(c3 / 2) * ((p : ℝ) - 1))
  have hlim : -(c3 / 2) * ((p : ℝ) - 1) +
      c3⁻¹ * phi1Sph (c3 * Real.sqrt p) (gammaHatOf (c3 * Real.sqrt p)) = sphGSObj p c3 := by
    have hgam : gammaHatOf (c3 * Real.sqrt p) = sphGammaHat p c3 := by
      rw [gammaHatOf_def, sphGammaHat_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [hgam, phi1Sph_def, sphGSObj_def]
    field_simp [hc3.ne']
    ring
  rw [hlim] at ht1
  refine ht1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [xiU0_def]
  simp_rw [iSup_unitSphere_inner_eq_norm hn,
    show ∀ (g : Fin n → ℝ), c3 * Real.sqrt n * Real.sqrt p * ‖WithLp.toLp 2 g‖ =
      (c3 * Real.sqrt p) * Real.sqrt n * ‖WithLp.toLp 2 g‖ from fun g ↦ by ring]
  field_simp [hsrp_pos.ne', hsrn_pos.ne', hc3.ne']
  rw [Real.sq_sqrt hn_pos.le]

/-- Instantiation of `Corollary 3` on the unit sphere (`(eq:ldpeq19)`, `multpartsph.tex:1504`):
for even `2 ≤ p`, if the single-partite spherical `p`-spin GSE equals `uGSSph p` (as in
Auffinger--Ben Arous--Černý and Subag), then the multipartite spherical `p`-spin GSE equals
`√p * uGSSph p`. -/
theorem sph_multipartite_gse_of_single_partite {p : ℕ} (hp : 2 ≤ p) (hp_even : Even p)
    (hSP : Tendsto (fun n ↦ ∫ A, zeta p n (unitSphere n) A ∂stdGaussianOn (Fin p → Fin n))
      atTop (𝓝 (uGSSph p))) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (fun _ ↦ unitSphere n) A ∂stdGaussianOn (Fin p → Fin n))
      atTop (𝓝 (Real.sqrt p * uGSSph p)) := by
  refine corollary_3_multipartite_gse (by omega) hp_even unitSphere
    (fun _ hn ↦ unitSphere_nonempty hn) (fun _ _ ↦ Subset.rfl) hSP ?_
  intro ε hε
  have hne : (sphGSObj p '' Set.Ioi 0).Nonempty := ⟨sphGSObj p 1, 1, one_pos, rfl⟩
  have hlt : sInf (sphGSObj p '' Set.Ioi 0) < uGSSph p + ε := by
    rw [← uGSSph_eq_sInf_sphGSObj hp]; linarith
  obtain ⟨_, ⟨c3, hc3, rfl⟩, hc3_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨c3, hc3, sphGSObj p c3, tendsto_inv_sqrt_p_mul_xiU0_unitSphere hp hc3, hc3_lt.le⟩

end Papers.arxiv_2509_05916
