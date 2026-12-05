module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, "Accelerating a Linear Programming Algorithm on
AMD GPUs", arXiv:2508.16806 (v1), https://arxiv.org/abs/2508.16806v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2508_16806.LPFormulation
public import Mathlib.Data.EReal.Operations

/-!
# Primal-Dual Infeasibility Certificates and Numerical Detection

Lean 4 formalization of Chapter 2, Section 2.4.5 (`\label{sec:infeas_detect}` and Algorithm 6,
lines 381–400) of Xiyan Hu, Titus Parker, Connor Phillips, and Yifa Yu, *Accelerating a
Linear Programming Algorithm on AMD GPUs* (`arXiv:2508.16806v1`,
`chapter2.tex`).

## Main declarations

- **Primal infeasibility certificates**: `primalInfeasCertGap`, `primalInfeasCertGapEReal`,
  `IsPrimalInfeasCert`, `isPrimalInfeasCert_iff_cone_and_gap`, `isPrimalInfeasCert_sound`.
- **Dual infeasibility certificates**: `dualInfeasCone`,
  `mul_nonneg_of_mem_dualConeSet_mem_dualInfeasCone`, `mem_dualInfeasCone_iff_recession`,
  `IsDualInfeasCert`, `isDualInfeasCert_sound`.
- **Numerical detection test (Algorithm 6, lines 381–400)**: `InfeasibilityStatus`,
  `infeasibilityDetection`, `infeasibilityDetectionIterates`,
  `infeasibilityDetection_zero_tol_sound`, `infeasibilityDetection_dualInfeas_inner_c_neg_of_pos`.
- **Two-dimensional concrete witnesses**: `fin2PrimalInfeasLP`, `fin2DualInfeasLP`,
  `fin2BothInfeasLP`, `exists_fin2_primalInfeasCert`, `exists_fin2_dualInfeasCert`,
  `exists_fin2_bothInfeasCert`, `exists_fin2_feasible_zero_tol_false_positive`,
  `exists_fin2_infinite_bound_dualCone_counterexample`.

## Source correspondence

Anchored to `arXiv:2508.16806v1` (`chapter2.tex`):
- **Chapter 2, §2.4.5**: `primalInfeasCertGap`,
  `primalInfeasCertGapEReal`, `IsPrimalInfeasCert`, `isPrimalInfeasCert_iff_cone_and_gap`,
  `isPrimalInfeasCert_sound`, `dualInfeasCone`, `mem_dualInfeasCone_iff`,
  `mul_nonneg_of_mem_dualConeSet_mem_dualInfeasCone`, `mem_dualInfeasCone_iff_recession`,
  `IsDualInfeasCert`, `isDualInfeasCert_sound`.
- **Chapter 2, §2.4.5, Algorithm 6 (`InfeasibilityDetection`,
  lines 381–400)**:
  `InfeasibilityStatus`, `infeasibilityDetection`, `infeasibilityDetectionIterates`,
  `infeasibilityDetection_zero_tol_sound`, `infeasibilityDetection_dualInfeas_inner_c_neg_of_pos`,
  concrete `Fin 2` positive and negative witnesses.

## Formalization notes

- **§2.4.5, Algorithm 6 (`chapter2.tex` lines 388, 395)**: `infeasibilityDetection` uses `≤ -tol`
  and `≥ -tol` as printed in Algorithm 6, so at `tol = 0` strict `cᵀ dx < 0` / `0 < ψ` is needed
  (`infeasibilityDetection_zero_tol_sound`, `exists_fin2_feasible_zero_tol_false_positive`), while
  for `0 < tol` dual descent `cᵀ dx < 0` holds automatically
  (`infeasibilityDetection_dualInfeas_inner_c_neg_of_pos`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16806

/-! ### Primal Infeasibility Certificates -/

section PrimalInfeasibility

variable {m₁ m₂ n : ℕ}

/-- Real-valued primal infeasibility certificate gap
`hᵀ v_{y_ineq} + bᵀ v_{y_eq} - lᵀ v_λ⁻ - uᵀ v_λ⁺` expressed with `dualBoundTerm`
(`0 · (±∞) = 0`), valid whenever `-v_lam i ∈ dualConeSet P.l P.u i` for all `i`. -/
def primalInfeasCertGap (P : GeneralLP m₁ m₂ n)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ P.rhs v_y + ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (-v_lam i)

theorem primalInfeasCertGap_def (P : GeneralLP m₁ m₂ n)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) :
    primalInfeasCertGap P v_y v_lam =
      inner ℝ P.rhs v_y + ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (-v_lam i) := rfl

/-- Split form of `primalInfeasCertGap` separating inequality and equality multipliers. -/
theorem primalInfeasCertGap_eq_split (P : GeneralLP m₁ m₂ n)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) :
    primalInfeasCertGap P v_y v_lam =
      inner ℝ P.h (sumLeft v_y) + inner ℝ P.b (sumRight v_y) +
        ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (-v_lam i) := by
  rw [primalInfeasCertGap_def, inner_sum_eq_add, P.sumLeft_rhs, P.sumRight_rhs]

private lemma neg_max_neg_eq_min (t : ℝ) : max 0 (-t) = -min 0 t := by
  rw [min_def, max_def]; split_ifs <;> linarith

private lemma neg_min_neg_eq_max (t : ℝ) : min 0 (-t) = -max 0 t := by
  rw [min_def, max_def]; split_ifs <;> linarith

/-- Explicit `toReal` expansion of `primalInfeasCertGap`:
`hᵀ v_{y_ineq} + bᵀ v_{y_eq} - ∑ l_i.toReal v_{λ,i}⁻ - ∑ u_i.toReal v_{λ,i}⁺`. -/
theorem primalInfeasCertGap_eq_toReal (P : GeneralLP m₁ m₂ n)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) :
    primalInfeasCertGap P v_y v_lam =
      inner ℝ P.h (sumLeft v_y) + inner ℝ P.b (sumRight v_y) -
        ∑ i : Fin n, (P.l i).toReal * negPart v_lam i -
        ∑ i : Fin n, (P.u i).toReal * posPart v_lam i := by
  rw [primalInfeasCertGap_eq_split]
  have hsum : ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (-v_lam i) =
      -(∑ i : Fin n, (P.l i).toReal * negPart v_lam i) -
        ∑ i : Fin n, (P.u i).toReal * posPart v_lam i := by
    rw [← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualBoundTerm_eq_toReal, neg_max_neg_eq_min, neg_min_neg_eq_max,
      negPart_apply, posPart_apply]
    ring
  rw [hsum]; ring

/-- When both bound vectors are finite real vectors `l₀, u₀`, `primalInfeasCertGap` equals
`hᵀ v_{y_ineq} + bᵀ v_{y_eq} - l₀ᵀ v_λ⁻ - u₀ᵀ v_λ⁺`. -/
theorem primalInfeasCertGap_of_finite_bounds (P : GeneralLP m₁ m₂ n)
    (l₀ u₀ : EuclideanSpace ℝ (Fin n)) (hl : ∀ i, P.l i = (l₀ i : EReal))
    (hu : ∀ i, P.u i = (u₀ i : EReal))
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) :
    primalInfeasCertGap P v_y v_lam =
      inner ℝ P.h (sumLeft v_y) + inner ℝ P.b (sumRight v_y) -
        inner ℝ l₀ (negPart v_lam) - inner ℝ u₀ (posPart v_lam) := by
  rw [primalInfeasCertGap_eq_toReal]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hl i, EReal.toReal_coe, mul_comm]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [hu i, EReal.toReal_coe, mul_comm]

/-- Extended-real primal infeasibility certificate gap
`hᵀ v_{y_ineq} + bᵀ v_{y_eq} - lᵀ v_λ⁻ - uᵀ v_λ⁺` valued in `EReal` (`0 · (±∞) = 0`),
which automatically equals `⊥` whenever an unbounded coordinate violates `-v_λ i ∈ Λ_i`. -/
def primalInfeasCertGapEReal (P : GeneralLP m₁ m₂ n)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) : EReal :=
  (inner ℝ P.rhs v_y : EReal) - (∑ i : Fin n, P.l i * (negPart v_lam i : EReal)) -
    (∑ i : Fin n, P.u i * (posPart v_lam i : EReal))

theorem primalInfeasCertGapEReal_def (P : GeneralLP m₁ m₂ n)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) :
    primalInfeasCertGapEReal P v_y v_lam =
      (inner ℝ P.rhs v_y : EReal) - (∑ i : Fin n, P.l i * (negPart v_lam i : EReal)) -
        (∑ i : Fin n, P.u i * (posPart v_lam i : EReal)) := rfl

private lemma ereal_coe_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : EReal) = ∑ a ∈ s, (f a : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, EReal.coe_add, ih]

private lemma ereal_mul_real_cases (a : EReal) (t : ℝ) :
    a * (t : EReal) = ⊥ ∨ a * (t : EReal) = ⊤ ∨ a * (t : EReal) = ((a.toReal * t : ℝ) : EReal) := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · cases a with
    | bot => exact Or.inr (Or.inl (EReal.bot_mul_coe_of_neg hneg))
    | top => exact Or.inl (EReal.top_mul_coe_of_neg hneg)
    | coe r => exact Or.inr (Or.inr (by rw [EReal.toReal_coe]; rfl))
  · exact Or.inr (Or.inr (by simp))
  · cases a with
    | bot => exact Or.inl (EReal.bot_mul_coe_of_pos hpos)
    | top => exact Or.inr (Or.inl (EReal.top_mul_coe_of_pos hpos))
    | coe r => exact Or.inr (Or.inr (by rw [EReal.toReal_coe]; rfl))

private lemma ereal_mul_coe_eq_coe {a : EReal} {t : ℝ}
    (h1 : a = ⊤ → t = 0) (h2 : a = ⊥ → t = 0) :
    a * (t : EReal) = ((a.toReal * t : ℝ) : EReal) := by
  cases a with
  | top => simp [h1 rfl]
  | bot => simp [h2 rfl]
  | coe r => rw [EReal.toReal_coe]; rfl

private lemma ereal_mul_coe_ne_bot {a : EReal} {t : ℝ}
    (h1 : a = ⊤ → 0 ≤ t) (h2 : a = ⊥ → t ≤ 0) : a * (t : EReal) ≠ ⊥ := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · cases a with
    | top => exact absurd (h1 rfl) (not_le_of_gt hneg)
    | bot => rw [EReal.bot_mul_coe_of_neg hneg]; exact top_ne_bot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  · simp
  · cases a with
    | top => rw [EReal.top_mul_coe_of_pos hpos]; exact top_ne_bot
    | bot => exact absurd (h2 rfl) (not_le_of_gt hpos)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma finset_sum_ereal_ne_bot {α : Type*} (s : Finset α) (f : α → EReal)
    (hf : ∀ a ∈ s, f a ≠ ⊥) : ∑ a ∈ s, f a ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)⟩

private lemma finset_sum_ereal_eq_top_of_mem {α : Type*} (s : Finset α) (f : α → EReal)
    (hf_bot : ∀ a ∈ s, f a ≠ ⊥) {a₀ : α} (ha₀ : a₀ ∈ s) (htop : f a₀ = ⊤) :
    ∑ a ∈ s, f a = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f ha₀, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ereal_ne_bot (s.erase a₀) f fun a ha ↦ hf_bot a (Finset.mem_of_mem_erase ha))

private lemma finset_sum_ereal_trichotomy {α : Type*} (s : Finset α) (f : α → EReal)
    (g : α → ℝ) (hfg : ∀ a ∈ s, f a = ⊥ ∨ f a = ⊤ ∨ f a = ((g a : ℝ) : EReal)) :
    ∑ a ∈ s, f a = ⊥ ∨ ∑ a ∈ s, f a = ⊤ ∨
      ∑ a ∈ s, f a = ((∑ a ∈ s, g a : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => right; right; simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    rcases hfg a (Finset.mem_insert_self a s) with ha | ha | ha
    · exact Or.inl (by rw [ha, EReal.bot_add])
    · rcases ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb) with hs | hs | hs
      · exact Or.inl (by rw [hs, EReal.add_bot])
      · exact Or.inr (Or.inl (by rw [ha, hs, EReal.top_add_top]))
      · exact Or.inr (Or.inl (by rw [ha, hs, EReal.top_add_coe]))
    · rcases ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb) with hs | hs | hs
      · exact Or.inl (by rw [hs, EReal.add_bot])
      · exact Or.inr (Or.inl (by rw [ha, hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]))
      · exact Or.inr (Or.inr (by rw [ha, hs, ← EReal.coe_add]))

/-- When all bounds satisfy `P.l i ≠ ⊤`, `P.u i ≠ ⊥`, and `-v_lam i ∈ dualConeSet P.l P.u i`,
the extended-real gap `primalInfeasCertGapEReal` equals `(primalInfeasCertGap P v_y v_lam : EReal)`.
-/
theorem primalInfeasCertGapEReal_eq_coe {P : GeneralLP m₁ m₂ n}
    (hl : ∀ i, P.l i ≠ ⊤) (hu : ∀ i, P.u i ≠ ⊥)
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)}
    (hcone : ∀ i, -v_lam i ∈ dualConeSet P.l P.u i) :
    primalInfeasCertGapEReal P v_y v_lam = (primalInfeasCertGap P v_y v_lam : EReal) := by
  have hneg_sum : ∑ i : Fin n, P.l i * (negPart v_lam i : EReal) =
      ((∑ i : Fin n, (P.l i).toReal * negPart v_lam i : ℝ) : EReal) := by
    rw [ereal_coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦
      ereal_mul_coe_eq_coe (fun h ↦ (hl i h).elim) fun hbot ↦ ?_
    have hi := (mem_dualConeSet_iff_of_ne (hl i) (hu i) (-v_lam i)).mp (hcone i)
    rw [negPart_apply, min_eq_left (not_lt.mp fun hlt ↦ hi.1 (neg_pos.mpr hlt) hbot)]
  have hpos_sum : ∑ i : Fin n, P.u i * (posPart v_lam i : EReal) =
      ((∑ i : Fin n, (P.u i).toReal * posPart v_lam i : ℝ) : EReal) := by
    rw [ereal_coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦
      ereal_mul_coe_eq_coe (fun htop ↦ ?_) fun h ↦ (hu i h).elim
    have hi := (mem_dualConeSet_iff_of_ne (hl i) (hu i) (-v_lam i)).mp (hcone i)
    rw [posPart_apply, max_eq_left (not_lt.mp fun hgt ↦ hi.2 (neg_lt_zero.mpr hgt) htop)]
  rw [primalInfeasCertGapEReal_def, hneg_sum, hpos_sum, ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1
  rw [primalInfeasCertGap_eq_toReal, inner_sum_eq_add, P.sumLeft_rhs, P.sumRight_rhs]

/-- Under `P.l i ≠ ⊤` and `P.u i ≠ ⊥`, if some coordinate violates `-v_lam i ∈ Λ_i`,
then `primalInfeasCertGapEReal P v_y v_lam = ⊥`. -/
theorem primalInfeasCertGapEReal_eq_bot_of_not_mem_dualCone {P : GeneralLP m₁ m₂ n}
    (hl : ∀ i, P.l i ≠ ⊤) (hu : ∀ i, P.u i ≠ ⊥)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {v_lam : EuclideanSpace ℝ (Fin n)}
    (hnot : ∃ i, -v_lam i ∉ dualConeSet P.l P.u i) :
    primalInfeasCertGapEReal P v_y v_lam = ⊥ := by
  obtain ⟨i₀, hi₀⟩ := hnot
  have hnot' := (mem_dualConeSet_iff_of_ne (hl i₀) (hu i₀) (-v_lam i₀)).not.mp hi₀
  rw [not_and_or] at hnot'; push Not at hnot'
  rw [primalInfeasCertGapEReal_def]
  rcases hnot' with ⟨hpos, hbot⟩ | ⟨hneg, htop⟩
  · have hlt : v_lam i₀ < 0 := neg_pos.mp hpos
    have hterm_top : P.l i₀ * (negPart v_lam i₀ : EReal) = ⊤ := by
      rw [negPart_apply, min_eq_right hlt.le, hbot]; exact EReal.bot_mul_coe_of_neg hlt
    have hsum_top : ∑ i : Fin n, P.l i * (negPart v_lam i : EReal) = ⊤ :=
      finset_sum_ereal_eq_top_of_mem Finset.univ _
        (fun i _ ↦ ereal_mul_coe_ne_bot (fun h ↦ (hl i h).elim) fun _ ↦ negPart_nonpos v_lam i)
        (Finset.mem_univ i₀) hterm_top
    rw [hsum_top, EReal.sub_top, EReal.bot_sub]
  · have hgt : 0 < v_lam i₀ := neg_lt_zero.mp hneg
    have hterm_top : P.u i₀ * (posPart v_lam i₀ : EReal) = ⊤ := by
      rw [posPart_apply, max_eq_right hgt.le, htop]; exact EReal.top_mul_coe_of_pos hgt
    have hsum_top : ∑ i : Fin n, P.u i * (posPart v_lam i : EReal) = ⊤ :=
      finset_sum_ereal_eq_top_of_mem Finset.univ _
        (fun i _ ↦ ereal_mul_coe_ne_bot (fun _ ↦ posPart_nonneg v_lam i) fun h ↦ (hu i h).elim)
        (Finset.mem_univ i₀) hterm_top
    rw [hsum_top, EReal.sub_top]

/-- Characterization of `(0 : EReal) < primalInfeasCertGapEReal P v_y v_lam` under
`P.l i ≠ ⊤` and `P.u i ≠ ⊥`. -/
theorem primalInfeasCertGapEReal_gt_zero_iff {P : GeneralLP m₁ m₂ n}
    (hl : ∀ i, P.l i ≠ ⊤) (hu : ∀ i, P.u i ≠ ⊥)
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)} :
    (0 : EReal) < primalInfeasCertGapEReal P v_y v_lam ↔
      (∀ i, -v_lam i ∈ dualConeSet P.l P.u i) ∧ 0 < primalInfeasCertGap P v_y v_lam := by
  by_cases hcone : ∀ i, -v_lam i ∈ dualConeSet P.l P.u i
  · rw [primalInfeasCertGapEReal_eq_coe hl hu hcone, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ ⟨hcone, h⟩, fun h ↦ h.2⟩
  · push Not at hcone; rw [primalInfeasCertGapEReal_eq_bot_of_not_mem_dualCone hl hu v_y hcone]
    exact ⟨fun h ↦ absurd h (not_lt_of_ge bot_le), fun ⟨hall, _⟩ ↦
      let ⟨i, hi⟩ := hcone; absurd (hall i) hi⟩

/-- Characterization of `(0 : EReal) ≤ primalInfeasCertGapEReal P v_y v_lam` under
`P.l i ≠ ⊤` and `P.u i ≠ ⊥`. -/
theorem primalInfeasCertGapEReal_ge_zero_iff {P : GeneralLP m₁ m₂ n}
    (hl : ∀ i, P.l i ≠ ⊤) (hu : ∀ i, P.u i ≠ ⊥)
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)} :
    (0 : EReal) ≤ primalInfeasCertGapEReal P v_y v_lam ↔
      (∀ i, -v_lam i ∈ dualConeSet P.l P.u i) ∧ 0 ≤ primalInfeasCertGap P v_y v_lam := by
  by_cases hcone : ∀ i, -v_lam i ∈ dualConeSet P.l P.u i
  · rw [primalInfeasCertGapEReal_eq_coe hl hu hcone, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ ⟨hcone, h⟩, fun h ↦ h.2⟩
  · push Not at hcone; rw [primalInfeasCertGapEReal_eq_bot_of_not_mem_dualCone hl hu v_y hcone]
    exact ⟨fun h ↦ absurd h (by simp), fun ⟨hall, _⟩ ↦
      let ⟨i, hi⟩ := hcone; absurd (hall i) hi⟩

private lemma primalInfeasCertGapEReal_trichotomy (P : GeneralLP m₁ m₂ n)
    (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (v_lam : EuclideanSpace ℝ (Fin n)) :
    primalInfeasCertGapEReal P v_y v_lam = ⊥ ∨
      primalInfeasCertGapEReal P v_y v_lam = ⊤ ∨
      primalInfeasCertGapEReal P v_y v_lam = (primalInfeasCertGap P v_y v_lam : EReal) := by
  have hs1 := finset_sum_ereal_trichotomy Finset.univ
    (fun i ↦ P.l i * (negPart v_lam i : EReal)) (fun i ↦ (P.l i).toReal * negPart v_lam i)
    (fun i _ ↦ ereal_mul_real_cases (P.l i) (negPart v_lam i))
  have hs2 := finset_sum_ereal_trichotomy Finset.univ
    (fun i ↦ P.u i * (posPart v_lam i : EReal)) (fun i ↦ (P.u i).toReal * posPart v_lam i)
    (fun i _ ↦ ereal_mul_real_cases (P.u i) (posPart v_lam i))
  rw [primalInfeasCertGapEReal_def]
  rcases hs1 with h1 | h1 | h1
  · rcases hs2 with h2 | h2 | h2
    · exact Or.inr (Or.inl (by rw [h1, h2]; simp))
    · exact Or.inl (by rw [h1, h2]; simp)
    · exact Or.inr (Or.inl (by
        rw [h1, h2]; simp [sub_eq_add_neg, EReal.add_top_of_ne_bot, EReal.coe_ne_bot]))
  · exact Or.inl (by rw [h1, EReal.sub_top, EReal.bot_sub])
  · rcases hs2 with h2 | h2 | h2
    · rw [h1, h2, ← EReal.coe_sub]; exact Or.inr (Or.inl (EReal.coe_sub_bot _))
    · rw [h1, h2, ← EReal.coe_sub]; exact Or.inl (EReal.sub_top _)
    · rw [h1, h2, ← EReal.coe_sub, ← EReal.coe_sub]; right; right; congr 1
      rw [primalInfeasCertGap_eq_toReal, inner_sum_eq_add, P.sumLeft_rhs, P.sumRight_rhs]

/-- Primal infeasibility certificate predicate: `v_{y_ineq} ≥ 0`,
`Gᵀ v_{y_ineq} + Aᵀ v_{y_eq} - v_λ = 0`, and `hᵀ v_{y_ineq} + bᵀ v_{y_eq} - lᵀ v_λ⁻ - uᵀ v_λ⁺ > 0`
in `EReal`. -/
def IsPrimalInfeasCert (P : GeneralLP m₁ m₂ n) (v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (v_lam : EuclideanSpace ℝ (Fin n)) : Prop :=
  v_y ∈ P.dualBox ∧ v_lam = (matrixToEuclideanCLM P.stackedMatrix).adjoint v_y ∧
    (0 : EReal) < primalInfeasCertGapEReal P v_y v_lam

@[simp, grind =]
theorem isPrimalInfeasCert_iff {P : GeneralLP m₁ m₂ n}
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)} :
    IsPrimalInfeasCert P v_y v_lam ↔
      v_y ∈ P.dualBox ∧ v_lam = (matrixToEuclideanCLM P.stackedMatrix).adjoint v_y ∧
        (0 : EReal) < primalInfeasCertGapEReal P v_y v_lam := Iff.rfl

/-- Equivalent split form of `IsPrimalInfeasCert` matching `v_{y_ineq} ≥ 0` and
`Gᵀ v_{y_ineq} + Aᵀ v_{y_eq} - v_λ = 0`. -/
theorem isPrimalInfeasCert_iff_split {P : GeneralLP m₁ m₂ n}
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)} :
    IsPrimalInfeasCert P v_y v_lam ↔
      (∀ i : Fin m₁, 0 ≤ sumLeft v_y i) ∧
        (matrixToEuclideanCLM P.G).adjoint (sumLeft v_y) +
          (matrixToEuclideanCLM P.A).adjoint (sumRight v_y) - v_lam = 0 ∧
        (0 : EReal) < primalInfeasCertGapEReal P v_y v_lam := by
  rw [isPrimalInfeasCert_iff, P.mem_dualBox_iff]
  refine and_congr (forall_congr' fun _ ↦ Iff.rfl) (and_congr_left fun _ ↦ ?_)
  rw [← P.adjoint_stackedMatrix_apply, sub_eq_zero, eq_comm]

/-- Equivalence between `IsPrimalInfeasCert` and the finite real gap with `-v_lam i ∈ Λ_i`
under `P.l i ≠ ⊤` and `P.u i ≠ ⊥`. -/
theorem isPrimalInfeasCert_iff_cone_and_gap {P : GeneralLP m₁ m₂ n}
    (hl : ∀ i, P.l i ≠ ⊤) (hu : ∀ i, P.u i ≠ ⊥)
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)} :
    IsPrimalInfeasCert P v_y v_lam ↔
      v_y ∈ P.dualBox ∧ v_lam = (matrixToEuclideanCLM P.stackedMatrix).adjoint v_y ∧
        (∀ i, -v_lam i ∈ dualConeSet P.l P.u i) ∧ 0 < primalInfeasCertGap P v_y v_lam := by
  rw [isPrimalInfeasCert_iff, primalInfeasCertGapEReal_gt_zero_iff hl hu]

/-- Specialization of `isPrimalInfeasCert_iff_cone_and_gap` under
`BoxProjection.IsExtendedBox P.l P.u`. -/
theorem isPrimalInfeasCert_iff_cone_and_gap_of_isExtendedBox {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u)
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)} :
    IsPrimalInfeasCert P v_y v_lam ↔
      v_y ∈ P.dualBox ∧ v_lam = (matrixToEuclideanCLM P.stackedMatrix).adjoint v_y ∧
        (∀ i, -v_lam i ∈ dualConeSet P.l P.u i) ∧ 0 < primalInfeasCertGap P v_y v_lam :=
  isPrimalInfeasCert_iff_cone_and_gap (fun i ↦ (hBox i).2.1) (fun i ↦ (hBox i).2.2)

/-- Unconditional soundness from the cone condition and positive real gap. -/
theorem not_isPrimalFeasible_of_cone_and_gap {P : GeneralLP m₁ m₂ n}
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)}
    (hy : v_y ∈ P.dualBox) (hlam : v_lam = (matrixToEuclideanCLM P.stackedMatrix).adjoint v_y)
    (hcone : ∀ i, -v_lam i ∈ dualConeSet P.l P.u i)
    (hgap : 0 < primalInfeasCertGap P v_y v_lam) :
    ∀ x : EuclideanSpace ℝ (Fin n), ¬ IsPrimalFeasible P x := by
  intro x hx
  have hy_ineq := P.mem_dualBox_iff.mp hy
  have hslack : 0 ≤ inner ℝ v_y (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) := by
    rw [inner_sum_eq_add,
      show sumLeft (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) =
        matrixToEuclideanCLM P.G x - P.h from by ext i; simp,
      show sumRight (matrixToEuclideanCLM P.stackedMatrix x - P.rhs) = 0 from by
        ext j; rw [sumRight_apply, PiLp.sub_apply, P.rhs_inr,
          show (matrixToEuclideanCLM P.stackedMatrix x) (.inr j) =
            (matrixToEuclideanCLM P.A x) j from rfl, hx.2.1, sub_self, PiLp.zero_apply],
      inner_zero_right, add_zero]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sumLeft_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx.1 i)) (hy_ineq i)
  have hbound : ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (-v_lam i) ≤ -inner ℝ v_lam x := by
    have hle : ∑ i : Fin n, dualBoundTerm (P.l i) (P.u i) (-v_lam i) ≤
        ∑ i : Fin n, (-v_lam i) * x i :=
      Finset.sum_le_sum fun i _ ↦ dualBoundTerm_le_mul_of_mem (hx.2.2 i)
        ((mem_dualConeSet_iff _ _ () (-v_lam i)).mpr
          ((mem_dualConeSet_iff P.l P.u i (-v_lam i)).mp (hcone i)))
    have hinn : ∑ i : Fin n, (-v_lam i) * x i = -inner ℝ v_lam x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact hinn ▸ hle
  have hinner_lam : inner ℝ v_lam x = inner ℝ v_y (matrixToEuclideanCLM P.stackedMatrix x) := by
    rw [hlam, ContinuousLinearMap.adjoint_inner_left]
  rw [inner_sub_right] at hslack
  have hcomm : inner ℝ v_y P.rhs = inner ℝ P.rhs v_y := real_inner_comm P.rhs v_y
  rw [primalInfeasCertGap_def] at hgap; linarith

/-- **Farkas Primal Infeasibility Soundness**:
any primal infeasibility certificate `IsPrimalInfeasCert P v_y v_lam` certifies that
`P` has no primal feasible solution. -/
theorem isPrimalInfeasCert_sound {P : GeneralLP m₁ m₂ n}
    {v_y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {v_lam : EuclideanSpace ℝ (Fin n)}
    (hcert : IsPrimalInfeasCert P v_y v_lam) :
    ∀ x : EuclideanSpace ℝ (Fin n), ¬ IsPrimalFeasible P x := by
  intro x hx
  have hBox : BoxProjection.IsExtendedBox P.l P.u := P.primalBox_nonempty_iff.mp ⟨x, hx.2.2⟩
  obtain ⟨hy, hlam, hcone, hgap⟩ :=
    (isPrimalInfeasCert_iff_cone_and_gap_of_isExtendedBox hBox).mp hcert
  exact not_isPrimalFeasible_of_cone_and_gap hy hlam hcone hgap x hx

end PrimalInfeasibility

/-! ### Dual Infeasibility Cone and Certificates -/

section DualInfeasibility

variable {m₁ m₂ n : ℕ}

/-- Dual infeasibility recession cone `V_i` associated to extended-real bounds `(l_i, u_i)`:
`ℝ` if `l_i = -∞, u_i = +∞`; `ℝ⁻` if `l_i = -∞, u_i ∈ ℝ`;
`ℝ⁺` if `l_i ∈ ℝ, u_i = +∞`; and `{0}` otherwise. -/
def dualInfeasCone {ι : Type*} (l u : ι → EReal) (i : ι) : Set ℝ :=
  match l i, u i with
  | ⊥, ⊤ => Set.univ
  | ⊥, (_ : ℝ) => Set.Iic 0
  | (_ : ℝ), ⊤ => Set.Ici 0
  | _, _ => {0}

theorem dualInfeasCone_def {ι : Type*} (l u : ι → EReal) (i : ι) :
    dualInfeasCone l u i =
      match l i, u i with
      | ⊥, ⊤ => Set.univ
      | ⊥, (_ : ℝ) => Set.Iic 0
      | (_ : ℝ), ⊤ => Set.Ici 0
      | _, _ => {0} := rfl

/-- Exact membership characterization of `dualInfeasCone l u i` by case split on `(l i, u i)`. -/
theorem mem_dualInfeasCone_iff {ι : Type*} (l u : ι → EReal) (i : ι) (t : ℝ) :
    t ∈ dualInfeasCone l u i ↔
      (l i = ⊥ ∧ (∃ s : ℝ, u i = s) → t ≤ 0) ∧ ((∃ r : ℝ, l i = r) ∧ u i = ⊤ → 0 ≤ t) ∧
      (((∃ r : ℝ, l i = r) ∧ (∃ s : ℝ, u i = s)) ∨ l i = ⊤ ∨ u i = ⊥ → t = 0) := by
  rw [dualInfeasCone_def]; cases hli : l i <;> cases hui : u i
  all_goals first
    | (change t ∈ (Set.univ : Set ℝ) ↔ _; simp) | (change t ∈ Set.Iic (0 : ℝ) ↔ _; simp)
    | (change t ∈ Set.Ici (0 : ℝ) ↔ _; simp) | (change t ∈ ({0} : Set ℝ) ↔ _; simp)

/-- Sign-guard characterization of `dualInfeasCone l u i` when `l i ≠ ⊤` and `u i ≠ ⊥`:
`t ∈ V_i` if and only if `0 < t → u_i = +∞` and `t < 0 → l_i = -∞`. -/
theorem mem_dualInfeasCone_iff_of_ne {ι : Type*} {l u : ι → EReal} {i : ι}
    (hl : l i ≠ ⊤) (hu : u i ≠ ⊥) (t : ℝ) :
    t ∈ dualInfeasCone l u i ↔ (0 < t → u i = ⊤) ∧ (t < 0 → l i = ⊥) := by
  rw [mem_dualInfeasCone_iff]
  cases hli : l i with
  | top => exact (hl hli).elim
  | bot => cases hui : u i with
    | bot => exact (hu hui).elim
    | top => simp
    | coe s => simp [EReal.coe_ne_top]
  | coe r => cases hui : u i with
    | bot => exact (hu hui).elim
    | top => simp [EReal.coe_ne_bot]
    | coe s =>
      simp only [EReal.coe_ne_bot, EReal.coe_eq_coe_iff, exists_eq', and_true, IsEmpty.forall_iff,
        EReal.coe_ne_top, and_false, and_self, or_self, or_false, forall_const, true_and,
        imp_false, not_lt]
      exact ⟨fun ht ↦ by simp [ht], fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩

/-- Dual pairing between `dualConeSet` (`Λ_i`) and `dualInfeasCone` (`V_i`):
for any `lam_i ∈ Λ_i` and `v_i ∈ V_i`, `0 ≤ lam_i * v_i`. -/
theorem mul_nonneg_of_mem_dualConeSet_mem_dualInfeasCone {ι : Type*} {l u : ι → EReal} {i : ι}
    {lam_i v_i : ℝ} (hlam : lam_i ∈ dualConeSet l u i) (hv : v_i ∈ dualInfeasCone l u i) :
    0 ≤ lam_i * v_i := by
  rw [mem_dualConeSet_iff] at hlam; rw [mem_dualInfeasCone_iff] at hv
  cases hli : l i with
  | bot => cases hui : u i with
    | bot => rw [hv.2.2 (Or.inr (Or.inr hui)), mul_zero]
    | coe s => exact mul_nonneg_of_nonpos_of_nonpos (hlam.2.1 ⟨hli, s, hui⟩) (hv.1 ⟨hli, s, hui⟩)
    | top => rw [hlam.1 ⟨hli, hui⟩, zero_mul]
  | coe r => cases hui : u i with
    | bot => rw [hv.2.2 (Or.inr (Or.inr hui)), mul_zero]
    | coe s => rw [hv.2.2 (Or.inl ⟨⟨r, hli⟩, s, hui⟩), mul_zero]
    | top => exact mul_nonneg (hlam.2.2 ⟨⟨r, hli⟩, hui⟩) (hv.2.1 ⟨⟨r, hli⟩, hui⟩)
  | top => rw [hv.2.2 (Or.inr (Or.inl hli)), mul_zero]

/-- Recession-cone characterization of `dualInfeasCone` on `[l_i, u_i]`:
`v ∈ V_i` if and only if `x + t * v ∈ [l_i, u_i]` for every `x ∈ [l_i, u_i]` and `t ≥ 0`. -/
theorem mem_dualInfeasCone_iff_recession {ι : Type*} {l u : ι → EReal} {i : ι}
    (hle : l i ≤ u i) (hl : l i ≠ ⊤) (hu : u i ≠ ⊥) (v : ℝ) :
    v ∈ dualInfeasCone l u i ↔
      ∀ x ∈ BoxProjection.extendedScalarInterval (l i) (u i), ∀ t : ℝ, 0 ≤ t →
        x + t * v ∈ BoxProjection.extendedScalarInterval (l i) (u i) := by
  rw [mem_dualInfeasCone_iff_of_ne hl hu]
  obtain ⟨x₀, hx₀⟩ := BoxProjection.nonempty_extendedScalarInterval_iff.mpr ⟨hle, hl, hu⟩
  constructor
  · rintro ⟨hpos, hneg⟩ x hx t ht
    rw [BoxProjection.mem_extendedScalarInterval_iff] at hx ⊢
    refine ⟨?_, ?_⟩
    · cases hli : l i with
      | top => exact (hl hli).elim
      | bot => exact bot_le
      | coe r =>
        have hv0 : 0 ≤ v := not_lt.mp fun hlt ↦ EReal.coe_ne_bot r (hli ▸ hneg hlt)
        exact EReal.coe_le_coe_iff.mpr (by nlinarith [EReal.coe_le_coe_iff.mp (hli ▸ hx.1)])
    · cases hui : u i with
      | bot => exact (hu hui).elim
      | top => exact le_top
      | coe s =>
        have hv0 : v ≤ 0 := not_lt.mp fun hgt ↦ EReal.coe_ne_top s (hui ▸ hpos hgt)
        exact EReal.coe_le_coe_iff.mpr (by nlinarith [EReal.coe_le_coe_iff.mp (hui ▸ hx.2)])
  · intro hrec
    refine ⟨fun hv_pos ↦ ?_, fun hv_neg ↦ ?_⟩
    · cases hui : u i with
      | bot => exact (hu hui).elim
      | top => rfl
      | coe s =>
        have hx₀s : x₀ ≤ s := EReal.coe_le_coe_iff.mp (hui ▸ hx₀.2)
        have hle_s : x₀ + (s - x₀ + 1) / v * v ≤ s := EReal.coe_le_coe_iff.mp
          (hui ▸ (hrec x₀ hx₀ ((s - x₀ + 1) / v) (div_nonneg (by linarith) hv_pos.le)).2)
        rw [div_mul_cancel₀ _ hv_pos.ne'] at hle_s; linarith
    · cases hli : l i with
      | top => exact (hl hli).elim
      | bot => rfl
      | coe r =>
        have hrx₀ : r ≤ x₀ := EReal.coe_le_coe_iff.mp (hli ▸ hx₀.1)
        have hr_le : r ≤ x₀ + (x₀ - r + 1) / (-v) * v := EReal.coe_le_coe_iff.mp
          (hli ▸ (hrec x₀ hx₀ ((x₀ - r + 1) / (-v))
            (div_nonneg (by linarith) (neg_nonneg.mpr hv_neg.le))).1)
        have hmul : (x₀ - r + 1) / (-v) * v = -(x₀ - r + 1) := by field_simp [hv_neg.ne]
        linarith

/-- Dual infeasibility certificate predicate:
`G v_x ≥ 0`, `A v_x = 0`, `cᵀ v_x < 0`, and `v_x i ∈ V_i` for all `i`. -/
def IsDualInfeasCert (P : GeneralLP m₁ m₂ n) (v_x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m₁, 0 ≤ (matrixToEuclideanCLM P.G v_x) i) ∧ matrixToEuclideanCLM P.A v_x = 0 ∧
    inner ℝ P.c v_x < 0 ∧ ∀ i : Fin n, v_x i ∈ dualInfeasCone P.l P.u i

@[simp, grind =]
theorem isDualInfeasCert_iff {P : GeneralLP m₁ m₂ n} {v_x : EuclideanSpace ℝ (Fin n)} :
    IsDualInfeasCert P v_x ↔
      (∀ i : Fin m₁, 0 ≤ (matrixToEuclideanCLM P.G v_x) i) ∧ matrixToEuclideanCLM P.A v_x = 0 ∧
        inner ℝ P.c v_x < 0 ∧ ∀ i : Fin n, v_x i ∈ dualInfeasCone P.l P.u i := Iff.rfl

/-- **Farkas Dual Infeasibility Soundness**:
any dual infeasibility certificate `IsDualInfeasCert P v_x` certifies that `P` has no dual
feasible solution. -/
theorem isDualInfeasCert_sound {P : GeneralLP m₁ m₂ n} {v_x : EuclideanSpace ℝ (Fin n)}
    (hcert : IsDualInfeasCert P v_x) :
    ∀ (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)),
      ¬ IsDualFeasible P y lam := by
  intro y lam hfeas
  have hc_split : P.c = lam + (matrixToEuclideanCLM P.stackedMatrix).adjoint y := by
    rw [hfeas.1]; abel
  have hinner_c : inner ℝ P.c v_x =
      inner ℝ lam v_x + inner ℝ y (matrixToEuclideanCLM P.stackedMatrix v_x) := by
    rw [hc_split, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
  have hinner_lam : 0 ≤ inner ℝ lam v_x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [mul_comm]
      exact mul_nonneg_of_mem_dualConeSet_mem_dualInfeasCone (hfeas.2.2 i) (hcert.2.2.2 i)
  have hinner_y : 0 ≤ inner ℝ y (matrixToEuclideanCLM P.stackedMatrix v_x) := by
    rw [inner_sum_eq_add, P.sumLeft_matrixToEuclideanCLM_stackedMatrix,
      P.sumRight_matrixToEuclideanCLM_stackedMatrix, hcert.2.1, inner_zero_right, add_zero]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sumLeft_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcert.1 i) (P.mem_dualBox_iff.mp hfeas.2.1 i)
  linarith [hcert.2.2.1]

end DualInfeasibility

/-! ### Numerical Infeasibility Detection Algorithm -/

section InfeasibilityDetection

variable {m₁ m₂ n : ℕ}

/-- Outcome of the primal-dual infeasibility detection test. -/
inductive InfeasibilityStatus : Type
  /-- Dual infeasibility certificate detected via `Δx`. -/
  | dualInfeas
  /-- Primal infeasibility certificate detected via `(Δy, Δλ)`. -/
  | primalInfeas
  /-- Neither infeasibility criterion satisfied within tolerance. -/
  | none
  deriving DecidableEq, Repr

/-- Numerical primal-dual infeasibility detection test on difference vectors
`(dx, dy, dlam)` and tolerance `tol`. -/
def infeasibilityDetection (P : GeneralLP m₁ m₂ n) (dx : EuclideanSpace ℝ (Fin n))
    (dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (dlam : EuclideanSpace ℝ (Fin n))
    (tol : ℝ) : InfeasibilityStatus := by
  classical
  exact
    if ‖matrixToEuclideanCLM P.A dx‖ ≤ tol ∧
        (∀ i : Fin m₁, -tol ≤ (matrixToEuclideanCLM P.G dx) i) ∧
        inner ℝ P.c dx ≤ -tol ∧ (∀ i : Fin n, dx i ∈ dualInfeasCone P.l P.u i) then
      InfeasibilityStatus.dualInfeas
    else if ‖(matrixToEuclideanCLM P.G).adjoint (sumLeft dy) +
          (matrixToEuclideanCLM P.A).adjoint (sumRight dy) - dlam‖ ≤ tol ∧
        (∀ i : Fin m₁, -tol ≤ sumLeft dy i) ∧
        (-tol : EReal) ≤ primalInfeasCertGapEReal P dy dlam then
      InfeasibilityStatus.primalInfeas
    else InfeasibilityStatus.none

theorem infeasibilityDetection_def (P : GeneralLP m₁ m₂ n) (dx : EuclideanSpace ℝ (Fin n))
    (dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (dlam : EuclideanSpace ℝ (Fin n)) (tol : ℝ) :
    infeasibilityDetection P dx dy dlam tol = by
      classical
      exact
        if ‖matrixToEuclideanCLM P.A dx‖ ≤ tol ∧
            (∀ i : Fin m₁, -tol ≤ (matrixToEuclideanCLM P.G dx) i) ∧
            inner ℝ P.c dx ≤ -tol ∧ (∀ i : Fin n, dx i ∈ dualInfeasCone P.l P.u i) then
          InfeasibilityStatus.dualInfeas
        else if ‖(matrixToEuclideanCLM P.G).adjoint (sumLeft dy) +
              (matrixToEuclideanCLM P.A).adjoint (sumRight dy) - dlam‖ ≤ tol ∧
            (∀ i : Fin m₁, -tol ≤ sumLeft dy i) ∧
            (-tol : EReal) ≤ primalInfeasCertGapEReal P dy dlam then
          InfeasibilityStatus.primalInfeas
        else InfeasibilityStatus.none := rfl

/-- Characterization of `infeasibilityDetection P dx dy dlam tol = .dualInfeas`. -/
theorem infeasibilityDetection_eq_dualInfeas_iff {P : GeneralLP m₁ m₂ n}
    {dx : EuclideanSpace ℝ (Fin n)} {dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {dlam : EuclideanSpace ℝ (Fin n)} {tol : ℝ} :
    infeasibilityDetection P dx dy dlam tol = .dualInfeas ↔
      ‖matrixToEuclideanCLM P.A dx‖ ≤ tol ∧
        (∀ i : Fin m₁, -tol ≤ (matrixToEuclideanCLM P.G dx) i) ∧
        inner ℝ P.c dx ≤ -tol ∧ (∀ i : Fin n, dx i ∈ dualInfeasCone P.l P.u i) := by
  classical
  rw [infeasibilityDetection_def]; split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩

/-- Characterization of `infeasibilityDetection P dx dy dlam tol = .primalInfeas`. -/
theorem infeasibilityDetection_eq_primalInfeas_iff {P : GeneralLP m₁ m₂ n}
    {dx : EuclideanSpace ℝ (Fin n)} {dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {dlam : EuclideanSpace ℝ (Fin n)} {tol : ℝ} :
    infeasibilityDetection P dx dy dlam tol = .primalInfeas ↔
      ¬ (‖matrixToEuclideanCLM P.A dx‖ ≤ tol ∧
          (∀ i : Fin m₁, -tol ≤ (matrixToEuclideanCLM P.G dx) i) ∧
          inner ℝ P.c dx ≤ -tol ∧ (∀ i : Fin n, dx i ∈ dualInfeasCone P.l P.u i)) ∧
        ‖(matrixToEuclideanCLM P.G).adjoint (sumLeft dy) +
          (matrixToEuclideanCLM P.A).adjoint (sumRight dy) - dlam‖ ≤ tol ∧
        (∀ i : Fin m₁, -tol ≤ sumLeft dy i) ∧
        (-tol : EReal) ≤ primalInfeasCertGapEReal P dy dlam := by
  classical
  rw [infeasibilityDetection_def]; split_ifs with h1 h2
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h1 h.1⟩
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h.2 h2⟩

/-- Iterate-difference wrapper for `infeasibilityDetection` matching
`InfeasibilityDetection(x_k, y_k, λ_k, x_{k-1}, y_{k-1}, λ_{k-1}, tol)`. -/
def infeasibilityDetectionIterates (P : GeneralLP m₁ m₂ n)
    (xk xk1 : EuclideanSpace ℝ (Fin n)) (yk yk1 : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamk lamk1 : EuclideanSpace ℝ (Fin n)) (tol : ℝ) : InfeasibilityStatus :=
  infeasibilityDetection P (xk - xk1) (yk - yk1) (lamk - lamk1) tol

theorem infeasibilityDetectionIterates_def (P : GeneralLP m₁ m₂ n)
    (xk xk1 : EuclideanSpace ℝ (Fin n)) (yk yk1 : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamk lamk1 : EuclideanSpace ℝ (Fin n)) (tol : ℝ) :
    infeasibilityDetectionIterates P xk xk1 yk yk1 lamk lamk1 tol =
      infeasibilityDetection P (xk - xk1) (yk - yk1) (lamk - lamk1) tol := rfl

/-- When `0 < m₁`, `∀ i, a ≤ v i` matches `a ≤ min(v)` via `Finset.inf'`. -/
theorem forall_ge_iff_le_finsetInf' (_ : GeneralLP m₁ m₂ n) (hm : 0 < m₁)
    (v : EuclideanSpace ℝ (Fin m₁)) (a : ℝ) :
    (∀ i : Fin m₁, a ≤ v i) ↔
      a ≤ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ v i) :=
  ⟨fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i,
    fun h i ↦ h.trans (Finset.inf'_le _ (Finset.mem_univ i))⟩

/-- Zero-tolerance soundness for `.dualInfeas`: when `tol = 0`, if `infeasibilityDetection`
returns `.dualInfeas` and `cᵀ dx < 0`, then `IsDualInfeasCert P dx` holds and `P` is dual
infeasible. -/
theorem infeasibilityDetection_zero_tol_dualInfeas_sound {P : GeneralLP m₁ m₂ n}
    {dx : EuclideanSpace ℝ (Fin n)} {dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {dlam : EuclideanSpace ℝ (Fin n)}
    (hdet : infeasibilityDetection P dx dy dlam 0 = .dualInfeas)
    (hstrict : inner ℝ P.c dx < 0) :
    IsDualInfeasCert P dx ∧
      ∀ (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)),
        ¬ IsDualFeasible P y lam := by
  rcases infeasibilityDetection_eq_dualInfeas_iff.mp hdet with ⟨hA_norm, hG, _, hV⟩
  have hcert : IsDualInfeasCert P dx :=
    ⟨fun i ↦ by simpa using hG i, norm_le_zero_iff.mp hA_norm, hstrict, hV⟩
  exact ⟨hcert, isDualInfeasCert_sound hcert⟩

/-- Zero-tolerance soundness for `.primalInfeas` from extended-real strict gap. -/
theorem infeasibilityDetection_zero_tol_primalInfeas_sound {P : GeneralLP m₁ m₂ n}
    {dx : EuclideanSpace ℝ (Fin n)} {dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {dlam : EuclideanSpace ℝ (Fin n)}
    (hdet : infeasibilityDetection P dx dy dlam 0 = .primalInfeas)
    (hstrict : (0 : EReal) < primalInfeasCertGapEReal P dy dlam) :
    IsPrimalInfeasCert P dy dlam ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ¬ IsPrimalFeasible P x := by
  rcases infeasibilityDetection_eq_primalInfeas_iff.mp hdet with ⟨_, hres_norm, hdy, _⟩
  have hcert : IsPrimalInfeasCert P dy dlam :=
    ⟨P.mem_dualBox_iff.mpr fun i ↦ by simpa [sumLeft_apply] using hdy i,
      by rw [P.adjoint_stackedMatrix_apply]
         exact (sub_eq_zero.mp (norm_le_zero_iff.mp hres_norm)).symm, hstrict⟩
  exact ⟨hcert, isPrimalInfeasCert_sound hcert⟩

/-- Zero-tolerance soundness for `.primalInfeas` from the finite real gap:
`(0 : EReal) ≤ ψ` in `infeasibilityDetection` rules out `ψ = ⊥`, certifying primal infeasibility.
-/
theorem infeasibilityDetection_zero_tol_primalInfeas_of_gap {P : GeneralLP m₁ m₂ n}
    {dx : EuclideanSpace ℝ (Fin n)} {dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {dlam : EuclideanSpace ℝ (Fin n)}
    (hdet : infeasibilityDetection P dx dy dlam 0 = .primalInfeas)
    (hgap : 0 < primalInfeasCertGap P dy dlam) :
    IsPrimalInfeasCert P dy dlam ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ¬ IsPrimalFeasible P x := by
  have hge : (0 : EReal) ≤ primalInfeasCertGapEReal P dy dlam := by
    simpa using (infeasibilityDetection_eq_primalInfeas_iff.mp hdet).2.2.2
  have hstrict : (0 : EReal) < primalInfeasCertGapEReal P dy dlam := by
    rcases primalInfeasCertGapEReal_trichotomy P dy dlam with hbot | htop | hcoe
    · rw [hbot] at hge; exact absurd hge (by simp)
    · rw [htop]; exact EReal.zero_lt_top
    · rw [hcoe, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hgap
  exact infeasibilityDetection_zero_tol_primalInfeas_sound hdet hstrict

/-- Combined zero-tolerance soundness for `infeasibilityDetection`. -/
theorem infeasibilityDetection_zero_tol_sound {P : GeneralLP m₁ m₂ n}
    {dx : EuclideanSpace ℝ (Fin n)} {dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {dlam : EuclideanSpace ℝ (Fin n)} :
    (infeasibilityDetection P dx dy dlam 0 = .dualInfeas → inner ℝ P.c dx < 0 →
      IsDualInfeasCert P dx ∧
        ∀ (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lam : EuclideanSpace ℝ (Fin n)),
          ¬ IsDualFeasible P y lam) ∧
    (infeasibilityDetection P dx dy dlam 0 = .primalInfeas →
      ((0 : EReal) < primalInfeasCertGapEReal P dy dlam ∨
        0 < primalInfeasCertGap P dy dlam) →
      IsPrimalInfeasCert P dy dlam ∧
        ∀ x : EuclideanSpace ℝ (Fin n), ¬ IsPrimalFeasible P x) :=
  ⟨fun hdet hstrict ↦ infeasibilityDetection_zero_tol_dualInfeas_sound hdet hstrict,
    fun hdet hgap ↦ hgap.elim (infeasibilityDetection_zero_tol_primalInfeas_sound hdet)
      (infeasibilityDetection_zero_tol_primalInfeas_of_gap hdet)⟩

/-- Positive-tolerance strict dual objective descent: when `0 < tol` and
`infeasibilityDetection` returns `.dualInfeas`, `inner ℝ P.c dx < 0` holds strictly. -/
theorem infeasibilityDetection_dualInfeas_inner_c_neg_of_pos {P : GeneralLP m₁ m₂ n}
    {dx : EuclideanSpace ℝ (Fin n)} {dy : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {dlam : EuclideanSpace ℝ (Fin n)} {tol : ℝ} (htol : 0 < tol)
    (hdet : infeasibilityDetection P dx dy dlam tol = .dualInfeas) :
    inner ℝ P.c dx < 0 :=
  lt_of_le_of_lt (infeasibilityDetection_eq_dualInfeas_iff.mp hdet).2.2.1 (neg_lt_zero.mpr htol)

end InfeasibilityDetection

/-! ### Concrete Two-Dimensional Positive and Negative Witnesses -/

section Witnesses

private lemma isExtendedBox_coe_bot_top {r s : ℝ} :
    BoxProjection.IsExtendedBox ![((r : ℝ) : EReal), ⊥] ![⊤, ((s : ℝ) : EReal)] := by
  intro i; fin_cases i
  · exact ⟨le_top, EReal.coe_ne_top r, top_ne_bot⟩
  · exact ⟨bot_le, bot_ne_top, EReal.coe_ne_bot s⟩

/-- Concrete primal-infeasible, dual-feasible mixed-bound LP on `ℝ²` (`m₁ = 1`, `m₂ = 1`, `n = 2`):
minimize `x₀ + x₁` subject to `-x₀ + x₁ ≥ 3`, `x₀ + x₁ = 1`, `1 ≤ x₀ < ∞`, `-∞ < x₁ ≤ 2`. -/
def fin2PrimalInfeasLP : GeneralLP 1 1 2 where
  G := Matrix.of ![![-1, 1]]; A := Matrix.of ![![1, 1]]; c := !₂[1, 1]; h := !₂[3]; b := !₂[1]
  l := ![((1 : ℝ) : EReal), ⊥]; u := ![⊤, ((2 : ℝ) : EReal)]

/-- Positive primal-infeasibility witness on `fin2PrimalInfeasLP` (`v_y = (2, 1)`,
`v_lam = (-1, 3)`), also witnessing dual feasibility at `(y = (2, 0), lam = (3, -1))`. -/
theorem exists_fin2_primalInfeasCert :
    ∃ (v_y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (v_lam : EuclideanSpace ℝ (Fin 2))
      (dx : EuclideanSpace ℝ (Fin 2)),
      IsPrimalInfeasCert fin2PrimalInfeasLP v_y v_lam ∧
        (∀ i, -v_lam i ∈ dualConeSet fin2PrimalInfeasLP.l fin2PrimalInfeasLP.u i) ∧
        primalInfeasCertGap fin2PrimalInfeasLP v_y v_lam = 2 ∧
        infeasibilityDetection fin2PrimalInfeasLP dx v_y v_lam 0 = .primalInfeas ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ¬ IsPrimalFeasible fin2PrimalInfeasLP x) ∧
        ∃ (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (lam : EuclideanSpace ℝ (Fin 2)),
          IsDualFeasible fin2PrimalInfeasLP y lam := by
  have hBox : BoxProjection.IsExtendedBox fin2PrimalInfeasLP.l fin2PrimalInfeasLP.u :=
    isExtendedBox_coe_bot_top
  let v_y := sumCombine (!₂[2] : EuclideanSpace ℝ (Fin 1)) (!₂[1] : EuclideanSpace ℝ (Fin 1))
  let v_lam : EuclideanSpace ℝ (Fin 2) := !₂[-1, 3]
  let dx : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  have hlam : v_lam = (matrixToEuclideanCLM fin2PrimalInfeasLP.stackedMatrix).adjoint v_y := by
    rw [adjoint_matrixToEuclideanCLM]
    ext i; fin_cases i <;> simp [fin2PrimalInfeasLP, v_lam, v_y] <;> norm_num
  have hy_box : v_y ∈ fin2PrimalInfeasLP.dualBox := by
    rw [fin2PrimalInfeasLP.mem_dualBox_iff]; intro i; fin_cases i; simp [v_y]
  have hcone : ∀ i, -v_lam i ∈ dualConeSet fin2PrimalInfeasLP.l fin2PrimalInfeasLP.u i := fun i ↦ by
    rw [mem_dualConeSet_iff_of_ne (hBox i).2.1 (hBox i).2.2]; fin_cases i
    · exact ⟨fun _ h ↦ absurd h (EReal.coe_ne_bot 1), fun h _ ↦ by simp [v_lam] at h; norm_num at h⟩
    · exact ⟨fun h _ ↦ by simp [v_lam] at h; norm_num at h, fun _ h ↦ absurd h (EReal.coe_ne_top 2)⟩
  have hgap : primalInfeasCertGap fin2PrimalInfeasLP v_y v_lam = 2 := by
    rw [primalInfeasCertGap_eq_toReal, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [PiLp.inner_apply, fin2PrimalInfeasLP, v_y, v_lam]; norm_num
  have hcert : IsPrimalInfeasCert fin2PrimalInfeasLP v_y v_lam :=
    (isPrimalInfeasCert_iff_cone_and_gap_of_isExtendedBox hBox).mpr
      ⟨hy_box, hlam, hcone, by linarith⟩
  have hdet : infeasibilityDetection fin2PrimalInfeasLP dx v_y v_lam 0 = .primalInfeas := by
    refine infeasibilityDetection_eq_primalInfeas_iff.mpr
      ⟨?_, ?_, fun i ↦ by fin_cases i; simp [v_y], ?_⟩
    · rintro ⟨_, _, _, hV⟩
      have h0 := (mem_dualInfeasCone_iff_of_ne (hBox 0).2.1 (hBox 0).2.2 (dx 0)).mp (hV 0)
      exact EReal.coe_ne_bot 1 (h0.2 (by simp [dx]))
    · rw [← fin2PrimalInfeasLP.adjoint_stackedMatrix_apply, ← hlam, sub_self, norm_zero]
    · rw [primalInfeasCertGapEReal_eq_coe (fun i ↦ (hBox i).2.1) (fun i ↦ (hBox i).2.2) hcone,
        hgap]; simp
  let y_f := sumCombine (!₂[2] : EuclideanSpace ℝ (Fin 1)) (!₂[0] : EuclideanSpace ℝ (Fin 1))
  let lam_f : EuclideanSpace ℝ (Fin 2) := !₂[3, -1]
  have hdual_f : IsDualFeasible fin2PrimalInfeasLP y_f lam_f := by
    refine ⟨by rw [adjoint_matrixToEuclideanCLM]; ext i
               fin_cases i <;> simp [fin2PrimalInfeasLP, y_f, lam_f] <;> norm_num,
      by rw [fin2PrimalInfeasLP.mem_dualBox_iff]; intro i; fin_cases i; simp [y_f], fun i ↦ ?_⟩
    rw [mem_dualConeSet_iff_of_ne (hBox i).2.1 (hBox i).2.2]; fin_cases i
    · exact ⟨fun _ h ↦ absurd h (EReal.coe_ne_bot 1), fun h _ ↦ by simp [lam_f] at h; norm_num at h⟩
    · exact ⟨fun h _ ↦ by simp [lam_f] at h; norm_num at h, fun _ h ↦ absurd h (EReal.coe_ne_top 2)⟩
  exact ⟨v_y, v_lam, dx, hcert, hcone, hgap, hdet, isPrimalInfeasCert_sound hcert,
    ⟨y_f, lam_f, hdual_f⟩⟩

/-- Concrete dual-infeasible, primal-feasible mixed-bound LP on `ℝ²` (`m₁ = 1`, `m₂ = 1`, `n = 2`):
minimize `-2 x₀ + x₁` subject to `x₀ - x₁ ≥ 0`, `x₀ + x₁ = 0`, `1 ≤ x₀ < ∞`, `-∞ < x₁ ≤ 4`. -/
def fin2DualInfeasLP : GeneralLP 1 1 2 where
  G := Matrix.of ![![1, -1]]; A := Matrix.of ![![1, 1]]; c := !₂[-2, 1]; h := !₂[0]; b := !₂[0]
  l := ![((1 : ℝ) : EReal), ⊥]; u := ![⊤, ((4 : ℝ) : EReal)]

/-- Positive dual-infeasibility witness on `fin2DualInfeasLP` (`v_x = (1, -1)`), also witnessing
primal feasibility at `x = (2, -2)`. -/
theorem exists_fin2_dualInfeasCert :
    ∃ v_x : EuclideanSpace ℝ (Fin 2),
      IsDualInfeasCert fin2DualInfeasLP v_x ∧ inner ℝ fin2DualInfeasLP.c v_x = -3 ∧
        infeasibilityDetection fin2DualInfeasLP v_x 0 0 0 = .dualInfeas ∧
        (∀ (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (lam : EuclideanSpace ℝ (Fin 2)),
          ¬ IsDualFeasible fin2DualInfeasLP y lam) ∧
        ∃ x : EuclideanSpace ℝ (Fin 2), IsPrimalFeasible fin2DualInfeasLP x := by
  have hBox : BoxProjection.IsExtendedBox fin2DualInfeasLP.l fin2DualInfeasLP.u :=
    isExtendedBox_coe_bot_top
  let v_x : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  have hG : ∀ i : Fin 1, 0 ≤ (matrixToEuclideanCLM fin2DualInfeasLP.G v_x) i := fun i ↦ by
    fin_cases i; simp [fin2DualInfeasLP, v_x]
  have hA : matrixToEuclideanCLM fin2DualInfeasLP.A v_x = 0 := by
    ext j; fin_cases j; simp [fin2DualInfeasLP, v_x]
  have hc : inner ℝ fin2DualInfeasLP.c v_x = -3 := by
    simp [PiLp.inner_apply, fin2DualInfeasLP, v_x]; norm_num
  have hV : ∀ i : Fin 2, v_x i ∈ dualInfeasCone fin2DualInfeasLP.l fin2DualInfeasLP.u i :=
    fun i ↦ by
      rw [mem_dualInfeasCone_iff_of_ne (hBox i).2.1 (hBox i).2.2]; fin_cases i
      · exact ⟨fun _ ↦ rfl, fun h ↦ by simp [v_x] at h; norm_num at h⟩
      · exact ⟨fun h ↦ by simp [v_x] at h; norm_num at h, fun _ ↦ rfl⟩
  have hcert : IsDualInfeasCert fin2DualInfeasLP v_x := ⟨hG, hA, by linarith, hV⟩
  have hdet : infeasibilityDetection fin2DualInfeasLP v_x 0 0 0 = .dualInfeas :=
    infeasibilityDetection_eq_dualInfeas_iff.mpr
      ⟨by rw [hA, norm_zero], fun i ↦ by simpa using hG i, by linarith, hV⟩
  have hx_feas : IsPrimalFeasible fin2DualInfeasLP !₂[2, -2] := by
    refine ⟨fun i ↦ by fin_cases i; simp [fin2DualInfeasLP],
      by ext j; fin_cases j; simp [fin2DualInfeasLP], fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨EReal.coe_le_coe_iff.mpr (by simp), le_top⟩
    · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by simp; norm_num)⟩
  exact ⟨v_x, hcert, hc, hdet, isDualInfeasCert_sound hcert, ⟨!₂[2, -2], hx_feas⟩⟩

/-- Concrete mixed-bound LP on `ℝ²` (`m₁ = 1`, `m₂ = 1`, `n = 2`) that is simultaneously
primal infeasible AND dual infeasible with a valid extended box. -/
def fin2BothInfeasLP : GeneralLP 1 1 2 where
  G := Matrix.of ![![0, 1]]; A := Matrix.of ![![1, 0]]; c := !₂[0, -1]; h := !₂[0]; b := !₂[0]
  l := ![((1 : ℝ) : EReal), ⊥]; u := ![⊤, ⊤]

/-- Witness showing that primal infeasibility and dual infeasibility are NOT mutually exclusive. -/
theorem exists_fin2_bothInfeasCert :
    ∃ (v_y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (v_lam v_x : EuclideanSpace ℝ (Fin 2)),
      IsPrimalInfeasCert fin2BothInfeasLP v_y v_lam ∧ IsDualInfeasCert fin2BothInfeasLP v_x ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ¬ IsPrimalFeasible fin2BothInfeasLP x) ∧
        (∀ (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (lam : EuclideanSpace ℝ (Fin 2)),
          ¬ IsDualFeasible fin2BothInfeasLP y lam) := by
  have hBox : BoxProjection.IsExtendedBox fin2BothInfeasLP.l fin2BothInfeasLP.u := fun i ↦ by
    fin_cases i
    · exact ⟨le_top, EReal.coe_ne_top 1, top_ne_bot⟩
    · exact ⟨bot_le, bot_ne_top, top_ne_bot⟩
  let v_y := sumCombine (!₂[0] : EuclideanSpace ℝ (Fin 1)) (!₂[-1] : EuclideanSpace ℝ (Fin 1))
  let v_lam : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let v_x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hlam : v_lam = (matrixToEuclideanCLM fin2BothInfeasLP.stackedMatrix).adjoint v_y := by
    rw [adjoint_matrixToEuclideanCLM]; ext i; fin_cases i <;> simp [fin2BothInfeasLP, v_lam, v_y]
  have hy_box : v_y ∈ fin2BothInfeasLP.dualBox := by
    rw [fin2BothInfeasLP.mem_dualBox_iff]; intro i; fin_cases i; simp [v_y]
  have hcone : ∀ i, -v_lam i ∈ dualConeSet fin2BothInfeasLP.l fin2BothInfeasLP.u i := fun i ↦ by
    rw [mem_dualConeSet_iff_of_ne (hBox i).2.1 (hBox i).2.2]; fin_cases i
    · exact ⟨fun _ h ↦ absurd h (EReal.coe_ne_bot 1), fun h _ ↦ by simp [v_lam] at h; norm_num at h⟩
    · exact ⟨fun h _ ↦ by simp [v_lam] at h, fun h _ ↦ by simp [v_lam] at h⟩
  have hgap : primalInfeasCertGap fin2BothInfeasLP v_y v_lam = 1 := by
    rw [primalInfeasCertGap_eq_toReal, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [PiLp.inner_apply, fin2BothInfeasLP, v_y, v_lam]
  have hp_cert : IsPrimalInfeasCert fin2BothInfeasLP v_y v_lam :=
    (isPrimalInfeasCert_iff_cone_and_gap_of_isExtendedBox hBox).mpr
      ⟨hy_box, hlam, hcone, by linarith⟩
  have hd_cert : IsDualInfeasCert fin2BothInfeasLP v_x := by
    refine ⟨fun i ↦ by fin_cases i; simp [fin2BothInfeasLP, v_x],
      by ext j; fin_cases j; simp [fin2BothInfeasLP, v_x],
      by simp [PiLp.inner_apply, fin2BothInfeasLP, v_x], fun i ↦ ?_⟩
    rw [mem_dualInfeasCone_iff_of_ne (hBox i).2.1 (hBox i).2.2]; fin_cases i
    · exact ⟨fun _ ↦ rfl, fun h ↦ by simp [v_x] at h⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨v_y, v_lam, v_x, hp_cert, hd_cert, isPrimalInfeasCert_sound hp_cert,
    isDualInfeasCert_sound hd_cert⟩

/-- Negative witness demonstrating why strict `cᵀ dx < 0` and strict `0 < ψ` are required in
`infeasibilityDetection_zero_tol_sound`. -/
theorem exists_fin2_feasible_zero_tol_false_positive :
    (∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (lam : EuclideanSpace ℝ (Fin 2)), IsPrimalDualOptimal fin2MixedLP x y lam ∧
        infeasibilityDetection fin2MixedLP 0 0 0 0 = .dualInfeas) ∧
      ∃ (P : GeneralLP 1 1 2) (x : EuclideanSpace ℝ (Fin 2)),
        IsPrimalFeasible P x ∧ infeasibilityDetection P (!₂[-1, 0]) 0 0 0 = .primalInfeas := by
  obtain ⟨x, y, lam, hopt, _⟩ := exists_fin2_primalDualOptimal
  have hdual0 : infeasibilityDetection fin2MixedLP 0 0 0 0 = .dualInfeas := by
    refine infeasibilityDetection_eq_dualInfeas_iff.mpr
      ⟨by simp, fun i ↦ by simp, by simp, fun i ↦ ?_⟩
    rw [mem_dualInfeasCone_iff_of_ne (isExtendedBox_fin2MixedLP i).2.1
      (isExtendedBox_fin2MixedLP i).2.2]; simp
  let P : GeneralLP 1 1 2 :=
    { G := Matrix.of ![![1, 2]], A := Matrix.of ![![1, -1]], c := !₂[4, -1], h := !₂[3],
      b := !₂[0], l := ![((1 : ℝ) : EReal), ⊥], u := ![⊤, ((4 : ℝ) : EReal)] }
  have hBox : BoxProjection.IsExtendedBox P.l P.u := isExtendedBox_coe_bot_top
  have hx_feas : IsPrimalFeasible P !₂[1, 1] := by
    refine ⟨fun i ↦ by fin_cases i; simp [P]; norm_num,
      by ext j; fin_cases j; simp [P], fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨le_rfl, le_top⟩
    · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
  have hprimal0 : infeasibilityDetection P (!₂[-1, 0]) 0 0 0 = .primalInfeas := by
    refine infeasibilityDetection_eq_primalInfeas_iff.mpr ⟨?_, ?_, fun i ↦ by simp, ?_⟩
    · rintro ⟨_, _, _, hV⟩
      have h0 := (mem_dualInfeasCone_iff_of_ne (hBox 0).2.1 (hBox 0).2.2 (-1)).mp
        (by simpa using hV 0)
      exact EReal.coe_ne_bot 1 (h0.2 (by norm_num))
    · rw [← P.adjoint_stackedMatrix_apply (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))]; simp
    · rw [primalInfeasCertGapEReal_eq_coe (fun i ↦ (hBox i).2.1) (fun i ↦ (hBox i).2.2)
        (fun i ↦ by rw [mem_dualConeSet_iff_of_ne (hBox i).2.1 (hBox i).2.2]; simp)]
      simp [primalInfeasCertGap_def]
  exact ⟨⟨x, y, lam, hopt, hdual0⟩, ⟨P, !₂[1, 1], hx_feas, hprimal0⟩⟩

/-- Negative witness for the infinite-bound edge case: on a primal-feasible unbounded-box LP,
totalized `0 < primalInfeasCertGap` fails without `-v_lam i ∈ dualConeSet`, while
`primalInfeasCertGapEReal = ⊥`. -/
theorem exists_fin2_infinite_bound_dualCone_counterexample :
    ∃ (P : GeneralLP 1 1 2) (x : EuclideanSpace ℝ (Fin 2))
      (v_y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (v_lam : EuclideanSpace ℝ (Fin 2)),
      BoxProjection.IsExtendedBox P.l P.u ∧ IsPrimalFeasible P x ∧ v_y ∈ P.dualBox ∧
        v_lam = (matrixToEuclideanCLM P.stackedMatrix).adjoint v_y ∧
        0 < primalInfeasCertGap P v_y v_lam ∧ -v_lam 0 ∉ dualConeSet P.l P.u 0 ∧
        primalInfeasCertGapEReal P v_y v_lam = ⊥ ∧ ¬ IsPrimalInfeasCert P v_y v_lam := by
  let P : GeneralLP 1 1 2 :=
    { G := Matrix.of ![![1, 0]], A := Matrix.of ![![0, 0]], c := !₂[0, 0], h := !₂[1],
      b := !₂[0], l := ![⊥, ⊥], u := ![⊤, ⊤] }
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v_y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[1] : EuclideanSpace ℝ (Fin 1)) (!₂[0] : EuclideanSpace ℝ (Fin 1))
  let v_lam : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hBox : BoxProjection.IsExtendedBox P.l P.u := fun i ↦ by
    fin_cases i <;> exact ⟨bot_le, bot_ne_top, top_ne_bot⟩
  have hx_feas : IsPrimalFeasible P x :=
    ⟨fun i ↦ by fin_cases i; simp [P, x], by ext j; fin_cases j; simp [P, x],
      fun i ↦ by fin_cases i <;> exact ⟨bot_le, le_top⟩⟩
  have hy_box : v_y ∈ P.dualBox := by
    rw [P.mem_dualBox_iff]; intro i; fin_cases i; simp [v_y]
  have hlam : v_lam = (matrixToEuclideanCLM P.stackedMatrix).adjoint v_y := by
    rw [adjoint_matrixToEuclideanCLM]; ext i; fin_cases i <;> simp [P, v_lam, v_y]
  have hgap : primalInfeasCertGap P v_y v_lam = 1 := by
    rw [primalInfeasCertGap_eq_toReal, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [PiLp.inner_apply, P, v_y, v_lam]
  have hnot_cone : -v_lam 0 ∉ dualConeSet P.l P.u 0 := by
    rw [mem_dualConeSet_iff_of_ne (hBox 0).2.1 (hBox 0).2.2]
    intro ⟨_, h2⟩; exact h2 (by simp [v_lam]) rfl
  have hereal_bot : primalInfeasCertGapEReal P v_y v_lam = ⊥ :=
    primalInfeasCertGapEReal_eq_bot_of_not_mem_dualCone
      (fun i ↦ (hBox i).2.1) (fun i ↦ (hBox i).2.2) v_y ⟨0, hnot_cone⟩
  refine ⟨P, x, v_y, v_lam, hBox, hx_feas, hy_box, hlam, by linarith, hnot_cone, hereal_bot,
    fun hcert ↦ ?_⟩
  rw [isPrimalInfeasCert_iff, hereal_bot] at hcert; exact absurd hcert.2.2 (not_lt_of_ge bot_le)

end Witnesses

end Papers.arxiv_2508_16806

end
