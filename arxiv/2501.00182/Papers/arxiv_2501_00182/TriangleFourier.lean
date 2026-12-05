module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleShape
import Mathlib.Analysis.Complex.Trigonometric

/-!
# 2D Triangle Fourier Conjugacy and Continuous Diffusion CLT (`Nizheq:6`, `Nizheq:8`)

Formalization of the two-dimensional Fourier-domain conjugacy and continuous rescaled Central Limit
Theorem for the `Λ = 4` equilateral triangle tiling in Section 3 of Irina L. Nizhnik,
*Deterministic diffusion in dynamical systems with a tiled phase space* (`arXiv:2501.00182v1`,
lines 214–281, equations `(7)`–`(9)`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `triSupportStep`, `triSupportIter`, `triCellStep_iterate_eq_zero_of_not_mem`:
  Finite-support propagation of compactly supported tile weights under `triCellStep`.
* `fourier_triCellStep_iterate_components`, `fourier_triScalarDensity_iterate`:
  Exact `n`-step discrete and continuous 2D Fourier conjugacy (`Nizheq:6`):
  the cell-center Fourier sum `(vₙ(λ))` evolves via `(fourierMatrixTri4 lam)^n *ᵥ v₀(λ)`, and
  `∫_{ℝ²} e^{i λ·x} (triScalarDensity (triCellStep^[n] α) x) dx =
    vₙ(λ) 0 * triShapeFactor .up lam + vₙ(λ) 1 * triShapeFactor .down lam`
  (with `triShapeFactor` defined and analyzed in `TriangleShape.lean`).
* `not_fourier_triCellDensity_eq_matrix_mul`:
  Counterexample showing that literal component-wise continuous Fourier transforms of
  `triCellDensity` do not satisfy `Nizheq:6` without the `triShapeFactor` weighting.
* `tendsto_fourier_tri4_evolution_rescaled`:
  End-to-end rescaled `n`-step continuous 2D Fourier Central Limit Theorem (`Nizheq:8`) directly on
  `triScalarDensity (triCellStep^[n] α)` / `(triMap 4)^[n]` pushforward densities:
  `∫_{ℝ²} e^{i (λ/√n)·x} ρₙ(x) dx → exp(-(5/4)‖λ‖²) * ∫_{ℝ²} ρ₀(x) dx`.

## Source correspondence

* Section 3 (`Nizheq:6`, lines 214–231): `fourier_triCellStep_iterate_components` and
  `fourier_triScalarDensity_iterate`.
* Section 3 (`Nizheq:8`, lines 265–277): `tendsto_fourier_tri4_evolution_rescaled`.

## Formalization Notes

* Section 3 (`Nizheq:6`, lines 214–231 of `arXiv:2501.00182v1`): Because `triShapeFactor .up ≠
  triShapeFactor .down` (`triShapeFactor_up_ne_down` in `TriangleShape.lean`), the raw continuous
  2D Fourier transforms of the upward and downward component densities do not satisfy `Nizheq:6`
  verbatim without shape factors (`not_fourier_triCellDensity_eq_matrix_mul`). The exact
  recurrence holds for the discrete cell-center Fourier vector
  (`fourier_triCellStep_iterate_components`) and lifts to continuous Fourier transforms via
  `fourier_triScalarDensity_iterate`; see `README.md#formalization-notes` Item 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Finite-Support Propagation under `triCellStep` -/

private noncomputable def triTargetFromChild (idx' : TriIndex) (s : ℤ × ℤ) : TriIndex :=
  locateTri ((triCenter idx').1 + (shiftVec s).1, (triCenter idx').2 + (shiftVec s).2)

private lemma triPreimageIndex_eq_iff_target (idx' idx : TriIndex) {j : Fin 2} {s : ℤ × ℤ}
    (hs : s ∈ triShifts (triKindToFin idx.1) j) :
    triPreimageIndex idx j s = idx' → idx = triTargetFromChild idx' s := by
  intro h
  obtain ⟨_, hc⟩ := triPreimageIndex_spec hs
  rw [h] at hc
  have hctr : triCenter idx =
      ((triCenter idx').1 + (shiftVec s).1, (triCenter idx').2 + (shiftVec s).2) := by
    ext <;> [ (have h1 := congrArg Prod.fst hc; dsimp at h1 ⊢; linarith);
              (have h2 := congrArg Prod.snd hc; dsimp at h2 ⊢; linarith) ]
  rw [triTargetFromChild, ← hctr, locateTri_triCenter]

/-- Single-step support bound `Finset TriIndex` containing every target tile `idx` that can
receive weight from `S : Finset TriIndex` in one `triCellStep`. -/
noncomputable def triSupportStep (S : Finset TriIndex) : Finset TriIndex :=
  S.biUnion fun idx' ↦
    ((shifts11 ++ shifts12 ++ shifts21 ++ shifts22).map (triTargetFromChild idx')).toFinset

/-- `n`-step finite support cover `triSupportIter S n` for `(triCellStep^[n]) α`. -/
noncomputable def triSupportIter (S : Finset TriIndex) : ℕ → Finset TriIndex
  | 0 => S
  | n + 1 => triSupportStep (triSupportIter S n)

private lemma mem_all_shifts_union {k j : Fin 2} {s : ℤ × ℤ} (hs : s ∈ triShifts k j) :
    s ∈ shifts11 ++ shifts12 ++ shifts21 ++ shifts22 := by
  have hk01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  rcases hk01 k with rfl | rfl <;> rcases hk01 j with rfl | rfl
  · rw [triShifts_zero_zero] at hs
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl hs)))))
  · rw [triShifts_zero_one] at hs
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr hs)))))
  · rw [triShifts_one_zero] at hs
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hs)))
  · rw [triShifts_one_one] at hs
    exact List.mem_append.mpr (Or.inr hs)

private lemma triCellStep_eq_zero_of_not_mem {S : Finset TriIndex} {α : TriIndex → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) {idx : TriIndex} (hnot : idx ∉ triSupportStep S) :
    triCellStep α idx = 0 := by
  rw [triCellStep_def]
  have hsum_zero : ∀ j : Fin 2,
      ((triShifts (triKindToFin idx.1) j).map fun s ↦ α (triPreimageIndex idx j s)).sum = 0 := by
    intro j
    have hmap0 : ((triShifts (triKindToFin idx.1) j).map fun s ↦ α (triPreimageIndex idx j s)) =
        ((triShifts (triKindToFin idx.1) j).map fun _ ↦ (0 : ℝ)) := by
      refine List.map_congr_left fun s hs ↦ ?_
      apply hα
      intro hmem
      apply hnot
      rw [triSupportStep, Finset.mem_biUnion]
      refine ⟨triPreimageIndex idx j s, hmem, List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨s, mem_all_shifts_union hs, ?_⟩)⟩
      exact (triPreimageIndex_eq_iff_target (triPreimageIndex idx j s) idx hs rfl).symm
    rw [hmap0]
    clear hmap0
    induction (triShifts (triKindToFin idx.1) j) with
    | nil => simp
    | cons _ _ _ => simp
  simp [hsum_zero 0, hsum_zero 1]

/-- Finite-support invariance under `n` iterations of `triCellStep`. -/
theorem triCellStep_iterate_eq_zero_of_not_mem (S : Finset TriIndex) {α : TriIndex → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (n : ℕ) :
    ∀ idx, idx ∉ triSupportIter S n → (triCellStep^[n] α) idx = 0 := by
  induction n with
  | zero => exact hα
  | succ k ih =>
    intro idx hnot
    rw [Function.iterate_succ_apply']
    exact triCellStep_eq_zero_of_not_mem ih hnot

/-! ### 2. Discrete & Continuous 2D Triangle Fourier Conjugacy (`Nizheq:6`) and CLT (`Nizheq:8`) -/

private lemma triScalarDensity_apply (α : TriIndex → ℝ) (x : ℝ × ℝ) :
    triScalarDensity α x = α (locateTri x) := by
  rw [triScalarDensity_eq_sum, triCellDensity_def, triCellDensity_def]
  cases (locateTri x).1 <;> simp

private lemma triScalarDensity_eq_finset_sum {S : Finset TriIndex} {α : TriIndex → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (x : ℝ × ℝ) :
    triScalarDensity α x = ∑ idx ∈ S, α idx * (triTile idx).indicator (fun _ ↦ 1) x := by
  classical
  have hx_tile : x ∈ triTile (locateTri x) := mem_triTile_locateTri x
  by_cases hmem : locateTri x ∈ S
  · rw [Finset.sum_eq_single (locateTri x)]
    · simp [triScalarDensity_apply, Set.indicator_of_mem hx_tile]
    · intro idx _ hne
      have hnot : x ∉ triTile idx := fun h ↦ hne (eq_locateTri_of_mem_triTile h)
      simp [Set.indicator_of_notMem hnot]
    · intro habs; exact absurd hmem habs
  · rw [triScalarDensity_apply, hα _ hmem]
    symm
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    have hne : idx ≠ locateTri x := fun h ↦ hmem (h ▸ hidx)
    have hnot : x ∉ triTile idx := fun h ↦ hne (eq_locateTri_of_mem_triTile h)
    simp [Set.indicator_of_notMem hnot]

private lemma integrableOn_triTile_exp (idx : TriIndex) (lam : ℝ × ℝ) :
    IntegrableOn (fun x : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))))
      (triTile idx) volume := by
  have hfin : volume (triTile idx) < ⊤ := by
    rw [volume_triTile]; exact ENNReal.ofReal_lt_top
  refine Measure.integrableOn_of_bounded hfin.ne ?_ (M := 1) ?_
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_fst)).add (continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_snd))))).aestronglyMeasurable
  · filter_upwards with x
    have hre : (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))).re = 0 := by
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integrable_triTile_exp_mul (idx : TriIndex) (lam : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
        (((triTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) volume := by
  have hint := (integrableOn_triTile_exp idx lam).integrable_indicator (measurableSet_triTile idx)
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ triTile idx
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private lemma integrable_finset_sum_2d {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (I : Finset ι) {f : ι → (ℝ × ℝ) → E}
    (hf : ∀ i ∈ I, Integrable (f i) volume) :
    Integrable (fun x : ℝ × ℝ ↦ ∑ i ∈ I, f i x) volume := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_2d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (I : Finset ι) {f : ι → (ℝ × ℝ) → E}
    (hf : ∀ i ∈ I, Integrable (f i) volume) :
    (∫ x : ℝ × ℝ, ∑ i ∈ I, f i x) = ∑ i ∈ I, ∫ x : ℝ × ℝ, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a I))
      (integrable_finset_sum_2d I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_target_of_shift {idx' : TriIndex} {k j : Fin 2} {s : ℤ × ℤ}
    (hs : s ∈ triShifts k j) (hk' : idx'.1 = finToTriKind j) :
    ∃ idx : TriIndex, idx.1 = finToTriKind k ∧
      triCenter idx =
        ((triCenter idx').1 + (shiftVec s).1, (triCenter idx').2 + (shiftVec s).2) := by
  have hmod :
      (k = 0 → j = 0 → s.2 % 6 = if Even s.1 then 0 else 3) ∧
      (k = 0 → j = 1 → s.2 % 6 = if Even s.1 then 2 else 5) ∧
      (k = 1 → j = 0 → s.2 % 6 = if Even s.1 then 4 else 1) ∧
      (k = 1 → j = 1 → s.2 % 6 = if Even s.1 then 0 else 3) := by
    have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl
    · refine ⟨fun _ _ ↦ ?_, fun _ h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      rw [triShifts_zero_zero, shifts11_def] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨fun _ h ↦ absurd h (by decide), fun _ _ ↦ ?_,
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      rw [triShifts_zero_one_eq, triShifts_one_zero, shifts21_def] at hs
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ _ ↦ ?_, fun _ h ↦ absurd h (by decide)⟩
      rw [triShifts_one_zero, shifts21_def] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ h ↦ absurd h (by decide), fun _ _ ↦ ?_⟩
      rw [triShifts_one_one_eq, triShifts_zero_zero, shifts11_def] at hs
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases idx' with ⟨k', p', q'⟩
  dsimp only at hk'
  subst hk'
  let p := p' + s.1
  let y' : ℤ := (if j = 0 then (if Even p' then 1 else -2) else (if Even p' then -1 else 2)) +
    6 * q'
  let y : ℤ := y' + s.2
  let off : ℤ := if k = 0 then (if Even p then 1 else -2) else (if Even p then -1 else 2)
  let q := (y - off) / 6
  have hq : off + 6 * q = y := by
    have hdiv : (y - off) % 6 = 0 := by
      have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases Int.even_or_odd p' with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Int.even_or_odd s.1 with ⟨b, hb⟩ | ⟨b, hb⟩
      · have hp1 : Even p' := ⟨a, ha⟩
        have hs1 : Even s.1 := ⟨b, hb⟩
        have hp2 : Even p := ⟨a + b, by dsimp [p]; omega⟩
        dsimp only [y, y', off]
        rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl
        · have hm := hmod.1 rfl rfl; simp only [hp1, hs1, hp2, ↓reduceIte] at hm ⊢; omega
        · have hm := hmod.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.2 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
      · have hp1 : Even p' := ⟨a, ha⟩
        have hs1 : ¬ Even s.1 := by intro ⟨c, hc⟩; omega
        have hp2 : ¬ Even p := by intro ⟨c, hc⟩; dsimp [p] at hc; omega
        dsimp only [y, y', off]
        rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl
        · have hm := hmod.1 rfl rfl; simp only [hp1, hs1, hp2, ↓reduceIte] at hm ⊢; omega
        · have hm := hmod.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.2 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
      · have hp1 : ¬ Even p' := by intro ⟨c, hc⟩; omega
        have hs1 : Even s.1 := ⟨b, hb⟩
        have hp2 : ¬ Even p := by intro ⟨c, hc⟩; dsimp [p] at hc; omega
        dsimp only [y, y', off]
        rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl
        · have hm := hmod.1 rfl rfl; simp only [hp1, hs1, hp2, ↓reduceIte] at hm ⊢; omega
        · have hm := hmod.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.2 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
      · have hp1 : ¬ Even p' := by intro ⟨c, hc⟩; omega
        have hs1 : ¬ Even s.1 := by intro ⟨c, hc⟩; omega
        have hp2 : Even p := ⟨a + b + 1, by dsimp [p]; omega⟩
        dsimp only [y, y', off]
        rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl
        · have hm := hmod.1 rfl rfl; simp only [hp1, hs1, hp2, ↓reduceIte] at hm ⊢; omega
        · have hm := hmod.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.1 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
        · have hm := hmod.2.2.2 rfl rfl
          simp only [hp1, hs1, hp2, ↓reduceIte, Fin.isValue, one_ne_zero] at hm ⊢; omega
    dsimp only [q]
    omega
  refine ⟨(finToTriKind k, p, q), rfl, ?_⟩
  have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  ext
  · rcases hk01 with rfl | rfl <;> rcases hj01 with rfl | rfl <;> simp [p, shiftVec_fst]
  · have hc_y : (triCenter (finToTriKind k, p, q)).2 = (y : ℝ) * triThirdHeight := by
      have hc_eq : (triCenter (finToTriKind k, p, q)).2 = (off : ℝ) * triThirdHeight +
          6 * (q : ℝ) * triThirdHeight := by
        rcases hk01 with rfl | rfl
        · simp only [off, finToTriKind_zero, triCenter_up, triCenterUp_snd, ↓reduceIte]
          by_cases hp : Even p <;> simp [hp]
        · simp only [off, finToTriKind_one, triCenter_down, triCenterDown_snd, Fin.isValue,
            one_ne_zero, ↓reduceIte]
          by_cases hp : Even p <;> simp [hp]
      rw [hc_eq]
      have hq' : (off : ℝ) + 6 * (q : ℝ) = (y : ℝ) := by exact_mod_cast hq
      linear_combination triThirdHeight * hq'
    have hc'_y : (triCenter (finToTriKind j, p', q')).2 = (y' : ℝ) * triThirdHeight := by
      rcases hj01 with rfl | rfl
      · simp only [y', finToTriKind_zero, triCenter_up, triCenterUp_snd, ↓reduceIte]
        by_cases hp' : Even p' <;> simp [hp'] <;> ring
      · simp only [y', finToTriKind_one, triCenter_down, triCenterDown_snd, Fin.isValue,
          one_ne_zero, ↓reduceIte]
        by_cases hp' : Even p' <;> simp [hp'] <;> ring
    rw [hc_y, hc'_y, shiftVec_snd]
    dsimp only [y]
    push_cast
    ring

private lemma list_map_mul_const {α : Type*} (l : List α) (g : α → ℂ) (c : ℂ) :
    (l.map g).sum * c = (l.map fun s ↦ g s * c).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private lemma fourier_triCellStep_step (T : Finset TriIndex) {β : TriIndex → ℝ}
    (hβ : ∀ idx, idx ∉ T → β idx = 0) (lam : ℝ × ℝ) :
    (fun k : Fin 2 ↦ ∑ idx ∈ triSupportStep T,
      if idx.1 = finToTriKind k then
        ((triCellStep β idx : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
      else 0) =
    Matrix.mulVec (fourierMatrixTri4 lam)
      (fun j : Fin 2 ↦ ∑ idx' ∈ T,
        if idx'.1 = finToTriKind j then
          ((β idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
        else 0) := by
  ext k
  rw [Matrix.mulVec, dotProduct]
  have hcast_step : ∀ idx : TriIndex,
      ((triCellStep β idx : ℝ) : ℂ) = (1 / 16 : ℂ) * ∑ j : Fin 2,
        ((triShifts (triKindToFin idx.1) j).map fun s ↦
          ((β (triPreimageIndex idx j s) : ℝ) : ℂ)).sum := by
    intro idx
    rw [triCellStep_def]
    push_cast
    refine congrArg ((1 / 16 : ℂ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    clear k
    induction (triShifts (triKindToFin idx.1) j) with
    | nil => simp
    | cons s ss ih => simp [ih]
  have hsplit_idx : ∀ idx : TriIndex,
      (if idx.1 = finToTriKind k then
        ((triCellStep β idx : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
      else 0) =
      ∑ j : Fin 2, if idx.1 = finToTriKind k then
        (1 / 16 : ℂ) * ((triShifts (triKindToFin idx.1) j).map fun s ↦
          ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))).sum
      else 0 := fun idx ↦ by
    by_cases hk : idx.1 = finToTriKind k
    · simp only [hk, ↓reduceIte, hcast_step]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc]
      congr 1
      exact list_map_mul_const _ _ _
    · simp [hk]
  simp_rw [hsplit_idx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hkind_eq : ∀ idx : TriIndex,
      (idx.1 = finToTriKind k) ↔ (triKindToFin idx.1 = k) := fun idx ↦ by
    cases idx.1 <;> fin_cases k <;> simp [triKindToFin_up, triKindToFin_down,
      finToTriKind_zero, finToTriKind_one]
  have hterm_rewrite : ∀ idx ∈ triSupportStep T,
      (if idx.1 = finToTriKind k then
        (1 / 16 : ℂ) * ((triShifts (triKindToFin idx.1) j).map fun s ↦
          ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))).sum
      else 0) =
      if idx.1 = finToTriKind k then
        (1 / 16 : ℂ) * ((triShifts k j).map fun s ↦
          Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) *
          (if triPreimageIndex idx j s ∈ T then
            ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
               (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2))
          else 0)).sum
      else 0 := fun idx _ ↦ by
    split_ifs with hk
    · rw [(hkind_eq idx).mp hk]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun s hs ↦ ?_)
      have hs' : s ∈ triShifts (triKindToFin idx.1) j := by rwa [(hkind_eq idx).mp hk]
      obtain ⟨_, hctr⟩ := triPreimageIndex_spec hs'
      have hexp : Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2)) =
          Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) *
          Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
             (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2)) := by
        rw [← Complex.exp_add]
        congr 1
        have h1 := congrArg Prod.fst hctr
        have h2 := congrArg Prod.snd hctr
        simp only [shiftVec_fst, shiftVec_snd] at h1 h2
        rw [h1, h2]
        push_cast
        ring
      by_cases hmem : triPreimageIndex idx j s ∈ T
      · simp only [hmem, ↓reduceIte, hexp]; ring
      · simp only [hmem, ↓reduceIte, hβ _ hmem, Complex.ofReal_zero, zero_mul, mul_zero]
    · rfl
  rw [Finset.sum_congr rfl hterm_rewrite]
  let termFn : TriIndex → (ℤ × ℤ) → ℂ := fun idx s ↦
    Complex.exp (Complex.I *
      ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) *
    (if triPreimageIndex idx j s ∈ T then
      ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
         (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2))
    else 0)
  have hsum_list_pull : ∀ l : List (ℤ × ℤ),
      (∑ idx ∈ triSupportStep T,
        if idx.1 = finToTriKind k then
          (1 / 16 : ℂ) * (l.map (termFn idx)).sum
        else 0) =
      (1 / 16 : ℂ) * (l.map fun s ↦
        ∑ idx ∈ triSupportStep T,
          if idx.1 = finToTriKind k then termFn idx s else 0).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hsplit : (∑ idx ∈ triSupportStep T,
          if idx.1 = finToTriKind k then
            (1 / 16 : ℂ) * termFn idx s + (1 / 16 : ℂ) * (ss.map (termFn idx)).sum
          else 0) =
          (∑ idx ∈ triSupportStep T,
            if idx.1 = finToTriKind k then (1 / 16 : ℂ) * termFn idx s else 0) +
          (∑ idx ∈ triSupportStep T,
            if idx.1 = finToTriKind k then
              (1 / 16 : ℂ) * (ss.map (termFn idx)).sum
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> ring
      have hhd : (∑ idx ∈ triSupportStep T,
          if idx.1 = finToTriKind k then (1 / 16 : ℂ) * termFn idx s else 0) =
          (1 / 16 : ℂ) * ∑ idx ∈ triSupportStep T,
            if idx.1 = finToTriKind k then termFn idx s else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> ring
      rw [hsplit, hhd, ih]
  have hterm_pull : ∀ s : ℤ × ℤ,
      (∑ idx ∈ triSupportStep T, if idx.1 = finToTriKind k then termFn idx s else 0) =
      Complex.exp (Complex.I *
        ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) *
      ∑ idx ∈ triSupportStep T,
        if idx.1 = finToTriKind k then
          (if triPreimageIndex idx j s ∈ T then
            ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
               (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2))
          else 0)
        else 0 := fun s ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [termFn]
    split_ifs <;> ring
  have hpull_eq := hsum_list_pull (triShifts k j)
  change (∑ idx ∈ triSupportStep T,
      if idx.1 = finToTriKind k then (1 / 16 : ℂ) * ((triShifts k j).map (termFn idx)).sum
      else 0) = _
  rw [hpull_eq, List.map_congr_left (fun s _ ↦ hterm_pull s),
    fourierMatrixTri4_apply, fourierKernelTri4_eq_sum]
  have hbij : ∀ s ∈ triShifts k j,
      (∑ idx ∈ triSupportStep T,
        if idx.1 = finToTriKind k then
          (if triPreimageIndex idx j s ∈ T then
            ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
               (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2))
          else 0)
        else 0) =
      ∑ idx' ∈ T,
        if idx'.1 = finToTriKind j then
          ((β idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
        else 0 := by
    intro s hs
    have hs' : ∀ idx : TriIndex, idx.1 = finToTriKind k →
        s ∈ triShifts (triKindToFin idx.1) j := fun idx hk ↦ by
      rw [hk, triKindToFin_finToTriKind]; exact hs
    have hfilt1 : (∑ idx ∈ triSupportStep T,
        if idx.1 = finToTriKind k then
          (if triPreimageIndex idx j s ∈ T then
            ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
               (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2))
          else 0)
        else 0) =
        ∑ idx ∈ (triSupportStep T).filter (fun idx ↦
            idx.1 = finToTriKind k ∧ triPreimageIndex idx j s ∈ T),
          ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
             (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases h1 : idx.1 = finToTriKind k <;> by_cases h2 : triPreimageIndex idx j s ∈ T <;>
        simp [h1, h2]
    have hfilt2 : (∑ idx' ∈ T,
        if idx'.1 = finToTriKind j then
          ((β idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
        else 0) =
        ∑ idx' ∈ T.filter (fun idx' ↦ idx'.1 = finToTriKind j),
          ((β idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2)) := by
      rw [Finset.sum_filter]
    rw [hfilt1, hfilt2]
    refine Finset.sum_bij (fun idx _ ↦ triPreimageIndex idx j s) ?_ ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_filter] at hidx ⊢
      exact ⟨hidx.2.2, (triPreimageIndex_spec (hs' idx hidx.2.1)).1⟩
    · intro idx₁ h₁ idx₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      have hc1 := (triPreimageIndex_spec (hs' idx₁ h₁.2.1)).2
      have hc2 := (triPreimageIndex_spec (hs' idx₂ h₂.2.1)).2
      rw [heq] at hc1
      have hctr : triCenter idx₁ = triCenter idx₂ := by
        ext <;> [ (have ha := congrArg Prod.fst (hc1.symm.trans hc2); dsimp at ha; linarith);
                  (have hb := congrArg Prod.snd (hc1.symm.trans hc2); dsimp at hb; linarith) ]
      rw [← locateTri_triCenter idx₁, ← locateTri_triCenter idx₂, hctr]
    · intro idx' hidx'
      rw [Finset.mem_filter] at hidx'
      obtain ⟨idx, hkind_idx, hctr_idx⟩ := exists_target_of_shift hs hidx'.2
      have hidx_eq : idx = triTargetFromChild idx' s := by
        rw [triTargetFromChild, ← hctr_idx, locateTri_triCenter]
      have hpre_eq : triPreimageIndex idx j s = idx' := by
        have hspec := (triPreimageIndex_spec (hs' idx hkind_idx)).2
        have hctr_pre : triCenter (triPreimageIndex idx j s) = triCenter idx' := by
          rw [hspec, hctr_idx]
          ext <;> dsimp <;> ring
        rw [← locateTri_triCenter (triPreimageIndex idx j s), ← locateTri_triCenter idx', hctr_pre]
      refine ⟨idx, Finset.mem_filter.mpr ⟨?_, hkind_idx, ?_⟩, hpre_eq⟩
      · rw [triSupportStep, Finset.mem_biUnion]
        exact ⟨idx', hidx'.1, List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨s, mem_all_shifts_union hs, hidx_eq.symm⟩)⟩
      · rw [hpre_eq]; exact hidx'.1
    · intro idx _; rfl
  have hsum_congr :
      ((triShifts k j).map fun s ↦
        Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) *
        ∑ idx ∈ triSupportStep T,
          if idx.1 = finToTriKind k then
            (if triPreimageIndex idx j s ∈ T then
              ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
                ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
                 (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2))
            else 0)
          else 0).sum =
      ((triShifts k j).map fun s ↦
        Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)))).sum *
      ∑ idx' ∈ T,
        if idx'.1 = finToTriKind j then
          ((β idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
        else 0 := by
    have hm1 :
        ((triShifts k j).map fun s ↦
          Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) *
          ∑ idx ∈ triSupportStep T,
            if idx.1 = finToTriKind k then
              (if triPreimageIndex idx j s ∈ T then
                ((β (triPreimageIndex idx j s) : ℝ) : ℂ) * Complex.exp (Complex.I *
                  ((lam.1 : ℂ) * (triCenter (triPreimageIndex idx j s)).1 +
                   (lam.2 : ℂ) * (triCenter (triPreimageIndex idx j s)).2))
              else 0)
            else 0) =
        ((triShifts k j).map fun s ↦
          Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (s.1 : ℂ) + (lam.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))) *
          ∑ idx' ∈ T,
            if idx'.1 = finToTriKind j then
              ((β idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
                ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
            else 0) :=
      List.map_congr_left fun s hs ↦ by rw [hbij s hs]
    rw [hm1]
    clear hm1
    induction (triShifts k j) with
    | nil => simp
    | cons s ss ih => simp [List.map_cons, List.sum_cons, add_mul, ih]
  rw [hsum_congr]; ring

/-- Exact `n`-step discrete center Fourier recurrence (`Nizheq:6`): for any finitely supported
cell weights `α` supported inside `S`, the `2`-component center Fourier vector evolves by
`(fourierMatrixTri4 lam)^n *ᵥ v₀(λ)`. -/
theorem fourier_triCellStep_iterate_components (S : Finset TriIndex) {α : TriIndex → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (lam : ℝ × ℝ) (n : ℕ) :
    let v : ℕ → Fin 2 → ℂ := fun r k ↦
      ∑ idx ∈ triSupportIter S r,
        if idx.1 = finToTriKind k then
          ((triCellStep^[r] α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
        else 0
    v n = Matrix.mulVec (fourierMatrixTri4 lam ^ n) (v 0) := by
  intro v
  induction n with
  | zero => simp [v, triSupportIter]
  | succ r ih =>
    have hr_supp : ∀ idx, idx ∉ triSupportIter S r → (triCellStep^[r] α) idx = 0 :=
      triCellStep_iterate_eq_zero_of_not_mem S hα r
    have hnext := fourier_triCellStep_step (triSupportIter S r) hr_supp lam
    have hv_succ : v (r + 1) = fun k : Fin 2 ↦
        ∑ idx ∈ triSupportStep (triSupportIter S r),
          if idx.1 = finToTriKind k then
            ((triCellStep (triCellStep^[r] α) idx : ℝ) : ℂ) * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
          else 0 := by
      ext k; simp only [v, triSupportIter, Function.iterate_succ_apply']
    have hvr : (fun j : Fin 2 ↦
        ∑ idx' ∈ triSupportIter S r,
          if idx'.1 = finToTriKind j then
            ((triCellStep^[r] α idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
          else 0) = v r := rfl
    rw [hv_succ, hnext, hvr, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Exact `n`-step continuous 2D Fourier conjugacy (`Nizheq:6`): integrating
`e^{i λ · x} * triScalarDensity (triCellStep^[n] α) x` over `ℝ²` gives
`((fourierMatrixTri4 lam)^n *ᵥ v₀(λ)) 0 * triShapeFactor .up lam +
  ((fourierMatrixTri4 lam)^n *ᵥ v₀(λ)) 1 * triShapeFactor .down lam`. -/
theorem fourier_triScalarDensity_iterate (S : Finset TriIndex) {α : TriIndex → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (lam : ℝ × ℝ) (n : ℕ) :
    let v₀ : Fin 2 → ℂ := fun k ↦
      ∑ idx ∈ S,
        if idx.1 = finToTriKind k then
          ((α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
        else 0
    (∫ x : ℝ × ℝ, Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
        (triScalarDensity (triCellStep^[n] α) x : ℂ)) =
      Matrix.mulVec (fourierMatrixTri4 lam ^ n) v₀ 0 * triShapeFactor .up lam +
      Matrix.mulVec (fourierMatrixTri4 lam ^ n) v₀ 1 * triShapeFactor .down lam := by
  intro v₀
  have hsupp := triCellStep_iterate_eq_zero_of_not_mem S hα n
  let Sn := triSupportIter S n
  have hexp_sum :
      (fun x : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
          (triScalarDensity (triCellStep^[n] α) x : ℂ)) =
      fun x : ℝ × ℝ ↦ ∑ idx ∈ Sn, ((triCellStep^[n] α idx : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
          (((triTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) := by
    ext x
    rw [triScalarDensity_eq_finset_sum hsupp x]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [hexp_sum, integral_finset_sum_2d _ fun idx _ ↦
    (integrable_triTile_exp_mul idx lam).const_mul _]
  have hterm : ∀ idx ∈ Sn,
      (∫ x : ℝ × ℝ, ((triCellStep^[n] α idx : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
          (((triTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))) =
      ((triCellStep^[n] α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2)) *
        triShapeFactor idx.1 lam := fun idx _ ↦ by
    rw [integral_const_mul]
    have hind : (fun x : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
          (((triTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) =
        (triTile idx).indicator fun x : ℝ × ℝ ↦
          Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) := by
      ext x
      by_cases hx : x ∈ triTile idx
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hind, integral_indicator (measurableSet_triTile idx), setIntegral_triTile_exp idx lam]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit_idx : ∀ idx : TriIndex,
      ((triCellStep^[n] α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2)) *
        triShapeFactor idx.1 lam =
      (if idx.1 = finToTriKind 0 then
        ((triCellStep^[n] α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
      else 0) * triShapeFactor .up lam +
      (if idx.1 = finToTriKind 1 then
        ((triCellStep^[n] α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
      else 0) * triShapeFactor .down lam := fun idx ↦ by
    cases idx.1 <;> simp [finToTriKind_zero, finToTriKind_one]
  simp_rw [hsplit_idx, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hcomp := fourier_triCellStep_iterate_components S hα lam n
  have hc0 := congrFun hcomp 0
  have hc1 := congrFun hcomp 1
  dsimp only at hc0 hc1
  change (∑ idx ∈ triSupportIter S n, if idx.1 = finToTriKind 0 then _ else 0) * _ +
    (∑ idx ∈ triSupportIter S n, if idx.1 = finToTriKind 1 then _ else 0) * _ = _
  rw [hc0, hc1]
  have hv0_eq : (fun k : Fin 2 ↦
      ∑ idx ∈ triSupportIter S 0,
        if idx.1 = finToTriKind k then
          (((triCellStep^[0] α) idx : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
        else 0) = v₀ := by
    ext k; rfl
  rw [hv0_eq]

/-- Refutation of literal component-wise continuous 2D Fourier conjugacy (`Nizheq:6`, lines
214–231) without triangle shape factors: for `α = 1_{(.up, 0, 0)}` and
`lam = (0, 2π / triHeight)`, the vector of continuous 2D Fourier transforms of the one-step
component densities `(triCellDensity (triCellStep α) 0, triCellDensity (triCellStep α) 1)`
differs from `fourierMatrixTri4 lam *ᵥ` applied to the initial continuous 2D Fourier transforms
`(triCellDensity α 0, triCellDensity α 1)`. -/
theorem not_fourier_triCellDensity_eq_matrix_mul :
    let α : TriIndex → ℝ := fun idx ↦ if idx = (.up, 0, 0) then 1 else 0
    let lam : ℝ × ℝ := (0, 2 * Real.pi / triHeight)
    let ft0 : Fin 2 → ℂ := fun k ↦ ∫ x : ℝ × ℝ,
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
        (triCellDensity α k x : ℂ)
    let ft1 : Fin 2 → ℂ := fun k ↦ ∫ x : ℝ × ℝ,
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
        (triCellDensity (triCellStep α) k x : ℂ)
    ft1 ≠ Matrix.mulVec (fourierMatrixTri4 lam) ft0 := by
  intro α lam ft0 ft1 heq
  let S₀ : Finset TriIndex := {(.up, 0, 0)}
  have hα_supp : ∀ idx, idx ∉ S₀ → α idx = 0 := fun idx hnot ↦ by
    dsimp [α, S₀] at hnot ⊢
    simp only [Finset.mem_singleton] at hnot
    simp [hnot]
  have hcomp_eval : ∀ (T : Finset TriIndex) {β : TriIndex → ℝ},
      (∀ idx, idx ∉ T → β idx = 0) → ∀ k : Fin 2,
      (∫ x : ℝ × ℝ, Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
          (triCellDensity β k x : ℂ)) =
        (∑ idx ∈ T, if idx.1 = finToTriKind k then
          ((β idx : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
        else 0) * triShapeFactor (finToTriKind k) lam := by
    intro T β hβ k
    have hcell_sum : ∀ x : ℝ × ℝ, triCellDensity β k x =
        ∑ idx ∈ T, (if idx.1 = finToTriKind k then β idx else 0) *
          (triTile idx).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      have hx_tile : x ∈ triTile (locateTri x) := mem_triTile_locateTri x
      rw [triCellDensity_def]
      by_cases hmem : locateTri x ∈ T
      · rw [Finset.sum_eq_single (locateTri x)]
        · split_ifs <;> simp [Set.indicator_of_mem hx_tile]
        · intro idx _ hne
          have hnot : x ∉ triTile idx := fun h ↦ hne (eq_locateTri_of_mem_triTile h)
          simp [Set.indicator_of_notMem hnot]
        · intro habs; exact absurd hmem habs
      · rw [hβ _ hmem]
        have hz0 : (if (locateTri x).1 = finToTriKind k then (0 : ℝ) else 0) = 0 := by
          split_ifs <;> rfl
        rw [hz0]
        symm
        refine Finset.sum_eq_zero fun idx hidx ↦ ?_
        have hne : idx ≠ locateTri x := fun h ↦ hmem (h ▸ hidx)
        have hnot : x ∉ triTile idx := fun h ↦ hne (eq_locateTri_of_mem_triTile h)
        simp [Set.indicator_of_notMem hnot]
    have hfun : (fun x : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
          (triCellDensity β k x : ℂ)) =
        fun x : ℝ × ℝ ↦ ∑ idx ∈ T,
          ((if idx.1 = finToTriKind k then ((β idx : ℝ) : ℂ) else 0) *
            (Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
              (((triTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))) := by
      ext x
      rw [hcell_sum x]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ by
        split_ifs
        · ring
        · simp
    rw [hfun, integral_finset_sum_2d _ fun idx _ ↦
      (integrable_triTile_exp_mul idx lam).const_mul _]
    have hterm : ∀ idx ∈ T,
        (∫ x : ℝ × ℝ,
          (if idx.1 = finToTriKind k then ((β idx : ℝ) : ℂ) else 0) *
            (Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
              (((triTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))) =
        (if idx.1 = finToTriKind k then
          ((β idx : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2))
        else 0) * triShapeFactor (finToTriKind k) lam := fun idx _ ↦ by
      rw [integral_const_mul]
      by_cases hk : idx.1 = finToTriKind k
      · have hind : (fun x : ℝ × ℝ ↦
            Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
              (((triTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) =
            (triTile idx).indicator fun x : ℝ × ℝ ↦
              Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) := by
          ext x
          by_cases hx : x ∈ triTile idx
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
        rw [hind, integral_indicator (measurableSet_triTile idx), setIntegral_triTile_exp idx lam,
          hk]
        simp [mul_assoc]
      · simp [hk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  let e₀ : ℂ := Complex.exp (Complex.I *
    ((lam.1 : ℂ) * (triCenter (.up, 0, 0)).1 + (lam.2 : ℂ) * (triCenter (.up, 0, 0)).2))
  have hft0_0 : ft0 0 = e₀ * triShapeFactor .up lam := by
    dsimp [ft0, e₀]
    rw [hcomp_eval S₀ hα_supp 0]
    simp [S₀, α, finToTriKind_zero]
  have hft0_1 : ft0 1 = 0 := by
    dsimp [ft0]
    rw [hcomp_eval S₀ hα_supp 1]
    simp [S₀, α, finToTriKind_one]
  have hft1_1 : ft1 1 =
      fourierMatrixTri4 lam 1 0 * e₀ * triShapeFactor .down lam := by
    dsimp [ft1]
    have hstep_supp := triCellStep_iterate_eq_zero_of_not_mem S₀ hα_supp 1
    simp only [triSupportIter, Function.iterate_one] at hstep_supp
    rw [hcomp_eval (triSupportStep S₀) hstep_supp 1]
    have hstep := congrFun (fourier_triCellStep_step S₀ hα_supp lam) 1
    rw [hstep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv0 : (∑ idx' ∈ S₀, if idx'.1 = finToTriKind 0 then
          ((α idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
        else 0) = e₀ := by
      simp [S₀, α, finToTriKind_zero, e₀]
    have hv1 : (∑ idx' ∈ S₀, if idx'.1 = finToTriKind 1 then
          ((α idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (triCenter idx').1 + (lam.2 : ℂ) * (triCenter idx').2))
        else 0) = 0 := by
      simp [S₀, α, finToTriKind_one]
    rw [hv0, hv1, mul_zero, add_zero, finToTriKind_one]
  have hrhs_1 : Matrix.mulVec (fourierMatrixTri4 lam) ft0 1 =
      fourierMatrixTri4 lam 1 0 * e₀ * triShapeFactor .up lam := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hft0_0, hft0_1, mul_zero, add_zero, mul_assoc]
  have h1_eq : fourierMatrixTri4 lam 1 0 * e₀ * triShapeFactor .down lam =
      fourierMatrixTri4 lam 1 0 * e₀ * triShapeFactor .up lam := by
    rw [← hft1_1, ← hrhs_1, heq]
  have hM10_ne : fourierMatrixTri4 lam 1 0 ≠ 0 := by
    rw [fourierMatrixTri4_apply, fourierKernelTri4_eq_sum, triShifts_one_zero, shifts21_def]
    have hh_ne : (triThirdHeight : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr triThirdHeight_ne_zero
    have h3h : (triHeight : ℂ) = 3 * (triThirdHeight : ℂ) := by
      exact_mod_cast three_mul_triThirdHeight.symm
    have hterm_val : ∀ s₂ : ℤ, (s₂ = -2 ∨ s₂ = 1 ∨ s₂ = 4) → ∀ s₁ : ℤ,
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (s₁ : ℂ) +
          (lam.2 : ℂ) * (s₂ : ℂ) * (triThirdHeight : ℂ))) =
        Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) := fun s₂ hs₂ s₁ ↦ by
      have harg : Complex.I * ((lam.1 : ℂ) * (s₁ : ℂ) +
          (lam.2 : ℂ) * (s₂ : ℂ) * (triThirdHeight : ℂ)) =
          (s₂ : ℂ) * (2 * (Real.pi : ℂ) / 3) * Complex.I := by
        dsimp [lam]; push_cast; rw [h3h]; field_simp [hh_ne]; ring
      rw [harg]
      rcases hs₂ with rfl | rfl | rfl
      · have hshift : ((-2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / 3) * Complex.I +
            2 * (Real.pi : ℂ) * Complex.I = (2 * (Real.pi : ℂ) / 3) * Complex.I := by
          push_cast; ring
        rw [← hshift, Complex.exp_periodic _]
      · congr 1; push_cast; ring
      · have hshift : ((4 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / 3) * Complex.I =
            (2 * (Real.pi : ℂ) / 3) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [hshift, Complex.exp_periodic _]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hterm_val (-2) (Or.inl rfl) (-2), hterm_val (-2) (Or.inl rfl) 0,
      hterm_val (-2) (Or.inl rfl) 2, hterm_val 1 (Or.inr (Or.inl rfl)) (-1),
      hterm_val 1 (Or.inr (Or.inl rfl)) 1, hterm_val 4 (Or.inr (Or.inr rfl)) 0]
    have hsimp : (1 / 16 : ℂ) * (Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) +
        (Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) +
        (Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) +
        (Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) +
        (Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) +
        (Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) + 0)))))) =
        (3 / 8 : ℂ) * Complex.exp ((2 * (Real.pi : ℂ) / 3) * Complex.I) := by ring
    rw [hsimp]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hfac_ne : fourierMatrixTri4 lam 1 0 * e₀ ≠ 0 :=
    mul_ne_zero hM10_ne (Complex.exp_ne_zero _)
  exact triShapeFactor_up_ne_down (mul_left_cancel₀ hfac_ne h1_eq).symm

private lemma continuous_finset_sum_2d {E : Type*} [NormedAddCommGroup E] [ContinuousAdd E]
    {ι : Type*} (I : Finset ι) {f : ι → (ℝ × ℝ) → E}
    (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous (fun x : ℝ × ℝ ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- End-to-end rescaled `n`-step continuous 2D Fourier Central Limit Theorem on the `Λ = 4`
equilateral triangle tiling (`Nizheq:8`): for any finitely supported initial cell weights `α`
supported in `S`, the rescaled 2D Fourier transform of the `n`-step spatial pushforward density
`triScalarDensity (triCellStep^[n] α)` (corresponding to `Measure.map ((triMap 4)^[n])`)
converges as `n → ∞` to `exp(-(5/4)‖λ‖²) * ∫_{ℝ²} triScalarDensity α(x) dx`. -/
theorem tendsto_fourier_tri4_evolution_rescaled (S : Finset TriIndex) {α : TriIndex → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (lam : ℝ × ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x : ℝ × ℝ,
          Complex.exp (Complex.I *
            (((lam.1 / Real.sqrt n : ℝ) : ℂ) * (x.1 : ℂ) +
             ((lam.2 / Real.sqrt n : ℝ) : ℂ) * (x.2 : ℂ))) *
            (triScalarDensity (triCellStep^[n] α) x : ℂ))
      atTop
      (nhds (Complex.exp (-(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) *
        ((∫ x : ℝ × ℝ, triScalarDensity α x : ℝ) : ℂ))) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ by
      have hb : max b 0 ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hb⟩
  have hlam_n : Tendsto (fun n : ℕ ↦ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
      atTop (nhds (0, 0)) :=
    (tendsto_const_nhds.div_atTop hsqrt).prodMk_nhds (tendsto_const_nhds.div_atTop hsqrt)
  let c₀ : Fin 2 → ℂ := fun k ↦ ∑ idx ∈ S, if idx.1 = finToTriKind k then ((α idx : ℝ) : ℂ) else 0
  let v₀ : (ℝ × ℝ) → Fin 2 → ℂ := fun ξ k ↦
    ∑ idx ∈ S, if idx.1 = finToTriKind k then
      ((α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((ξ.1 : ℂ) * (triCenter idx).1 + (ξ.2 : ℂ) * (triCenter idx).2))
    else 0
  have hv₀_cont : ∀ k : Fin 2, Continuous (fun ξ : ℝ × ℝ ↦ v₀ ξ k) := fun k ↦
    continuous_finset_sum_2d _ fun idx _ ↦ by
      by_cases hk : idx.1 = finToTriKind k
      · simp only [hk, ↓reduceIte]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (((Complex.continuous_ofReal.comp continuous_fst).mul
            continuous_const).add ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const))))
      · simp only [hk, ↓reduceIte]
        exact continuous_const
  have hv₀_zero : ∀ k : Fin 2, v₀ (0, 0) k = c₀ k := fun k ↦ by
    dsimp [v₀, c₀]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> simp
  have hv₀_lim : ∀ k : Fin 2,
      Tendsto (fun n : ℕ ↦ v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) k)
        atTop (nhds (c₀ k)) := fun k ↦ by
    rw [← hv₀_zero k]
    exact ((hv₀_cont k).tendsto (0, 0)).comp hlam_n
  have hmatrix_bound : ∀ (n : ℕ) (i j : Fin 2),
      ‖(fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n) i j‖ ≤ 1 := by
    intro n
    have hstep1 : ∀ (ξ : ℝ × ℝ) (i : Fin 2),
        ∑ j : Fin 2, ‖fourierMatrixTri4 ξ i j‖ ≤ 1 := fun ξ i ↦ by
      rw [Fin.sum_univ_two, fourierMatrixTri4_apply, fourierMatrixTri4_apply,
        fourierKernelTri4_eq_sum, fourierKernelTri4_eq_sum]
      have hlist_bd : ∀ l : List (ℤ × ℤ),
          ‖(l.map fun s ↦ Complex.exp (Complex.I *
            ((ξ.1 : ℂ) * (s.1 : ℂ) + (ξ.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)))).sum‖ ≤
            (l.length : ℝ) := fun l ↦ by
        induction l with
        | nil => simp
        | cons s ss ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hnorm1 : ‖Complex.exp (Complex.I *
              ((ξ.1 : ℂ) * (s.1 : ℂ) + (ξ.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ)))‖ = 1 := by
            have hre : (Complex.I * ((ξ.1 : ℂ) * (s.1 : ℂ) +
                (ξ.2 : ℂ) * (s.2 : ℂ) * (triThirdHeight : ℂ))).re = 0 := by simp
            rw [Complex.norm_exp, hre, Real.exp_zero]
          exact (norm_add_le _ _).trans (by rw [hnorm1]; linarith)
      have hbd0 := hlist_bd (triShifts i 0)
      have hbd1 := hlist_bd (triShifts i 1)
      have hlen : ((triShifts i 0).length : ℝ) + ((triShifts i 1).length : ℝ) = 16 := by
        fin_cases i
        · simp [triShifts_zero_zero, triShifts_zero_one]; norm_num
        · simp [triShifts_one_zero, triShifts_one_one]; norm_num
      have hc16 : ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) := by norm_num
      rw [norm_mul, norm_mul, hc16]
      nlinarith
    have hpow_row : ∀ (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ),
        (∀ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ≤ 1) →
        ∀ i : Fin 2, ∑ j : Fin 2, ‖(M ^ k) i j‖ ≤ 1 := by
      intro k M hM
      induction k with
      | zero =>
        intro i; fin_cases i <;> simp [Fin.sum_univ_two]
      | succ r ih =>
        intro i
        rw [pow_succ']
        calc ∑ j : Fin 2, ‖(M * M ^ r) i j‖
            = ∑ j : Fin 2, ‖∑ l : Fin 2, M i l * (M ^ r) l j‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
          _ ≤ ∑ j : Fin 2, ∑ l : Fin 2, ‖M i l‖ * ‖(M ^ r) l j‖ :=
              Finset.sum_le_sum fun j _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul])
          _ = ∑ l : Fin 2, ‖M i l‖ * ∑ j : Fin 2, ‖(M ^ r) l j‖ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]
          _ ≤ ∑ l : Fin 2, ‖M i l‖ * 1 :=
              Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (ih l) (norm_nonneg _)
          _ ≤ 1 := by simpa using hM i
    intro i j
    have hrow := hpow_row n (fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
      (hstep1 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) i
    exact (Finset.single_le_sum (f := fun j ↦ ‖(fourierMatrixTri4 _ ^ n) i j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans hrow
  let E : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n ↦
    fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n
  let w : ℕ → Fin 2 → ℂ := fun n ↦
    Matrix.mulVec (E n) (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
  let u : ℕ → Fin 2 → ℂ := fun n ↦ Matrix.mulVec (E n) c₀
  have hw_u_diff : ∀ k : Fin 2, Tendsto (fun n : ℕ ↦ w n k - u n k) atTop (nhds 0) := fun k ↦ by
    have hdiff_eq : ∀ n : ℕ, w n k - u n k =
        ∑ j : Fin 2, E n k j * (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) j - c₀ j) := by
      intro n
      dsimp [w, u, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hlim0 : ∀ j : Fin 2, Tendsto (fun n : ℕ ↦
        v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) j - c₀ j) atTop (nhds 0) := fun j ↦
      sub_self (c₀ j) ▸ (hv₀_lim j).sub tendsto_const_nhds
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h0 := Metric.tendsto_atTop.mp (hlim0 0) (ε / 4) (by linarith)
    have h1 := Metric.tendsto_atTop.mp (hlim0 1) (ε / 4) (by linarith)
    obtain ⟨N0, hN0⟩ := h0
    obtain ⟨N1, hN1⟩ := h1
    refine ⟨max N0 N1, fun n hn ↦ ?_⟩
    rw [dist_zero_right, hdiff_eq n, Fin.sum_univ_two]
    have hd0 : ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 0 - c₀ 0‖ < ε / 4 := by
      simpa [dist_zero_right] using hN0 n (le_trans (le_max_left _ _) hn)
    have hd1 : ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 1 - c₀ 1‖ < ε / 4 := by
      simpa [dist_zero_right] using hN1 n (le_trans (le_max_right _ _) hn)
    calc ‖E n k 0 * (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 0 - c₀ 0) +
          E n k 1 * (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 1 - c₀ 1)‖
        ≤ ‖E n k 0‖ * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 0 - c₀ 0‖ +
          ‖E n k 1‖ * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 1 - c₀ 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 1 * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 0 - c₀ 0‖ +
          1 * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 1 - c₀ 1‖ := by
          gcongr <;> exact hmatrix_bound n k _
      _ < ε := by linarith
  have hspec := tendsto_fourierMatrixTri4_sum_rescaled lam (c₀ 0) (c₀ 1)
  have hu_eq : ∀ n : ℕ, ∑ k : Fin 2, u n k =
      ∑ k : Fin 2, Matrix.mulVec (E n) ![c₀ 0, c₀ 1] k := fun n ↦ by
    have hc : c₀ = ![c₀ 0, c₀ 1] := by ext i; fin_cases i <;> rfl
    change ∑ k : Fin 2, Matrix.mulVec (E n) c₀ k = _
    conv_lhs => rw [hc]
  have hw_sum : Tendsto (fun n : ℕ ↦ w n 0 + w n 1) atTop
      (nhds (Complex.exp (-(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) *
        (c₀ 0 + c₀ 1))) := by
    have hdiff_sum : Tendsto (fun n : ℕ ↦ (w n 0 - u n 0) + (w n 1 - u n 1)) atTop (nhds 0) := by
      simpa using (hw_u_diff 0).add (hw_u_diff 1)
    have hsum_u : Tendsto (fun n : ℕ ↦ u n 0 + u n 1) atTop
        (nhds (Complex.exp (-(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) *
          (c₀ 0 + c₀ 1))) := by
      refine hspec.congr fun n ↦ ?_
      rw [← Fin.sum_univ_two, ← hu_eq n]
    simpa using (hdiff_sum.add hsum_u).congr fun n ↦ by ring
  have hphi_up : Tendsto (fun n : ℕ ↦ triShapeFactor .up (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
      atTop (nhds (triHeight : ℂ)) := by
    rw [← triShapeFactor_zero .up]
    exact ((continuous_triShapeFactor .up).tendsto (0, 0)).comp hlam_n
  have hphi_down :
      Tendsto (fun n : ℕ ↦ triShapeFactor .down (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
        atTop (nhds (triHeight : ℂ)) := by
    rw [← triShapeFactor_zero .down]
    exact ((continuous_triShapeFactor .down).tendsto (0, 0)).comp hlam_n
  have hmain_comb : Tendsto (fun n : ℕ ↦
      w n 0 * triShapeFactor .up (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) +
      w n 1 * triShapeFactor .down (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) atTop
      (nhds ((Complex.exp (-(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) *
        (c₀ 0 + c₀ 1)) * (triHeight : ℂ))) := by
    have h_bd : ∀ (k : Fin 2) (n : ℕ), ‖w n k‖ ≤ ∑ idx ∈ S, ‖α idx‖ := fun k n ↦ by
      dsimp [w, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      have h0 : ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 0‖ +
          ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 1‖ ≤ ∑ idx ∈ S, ‖α idx‖ := by
        calc ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 0‖ +
              ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) 1‖
            ≤ (∑ idx ∈ S, if idx.1 = finToTriKind 0 then ‖α idx‖ else 0) +
              (∑ idx ∈ S, if idx.1 = finToTriKind 1 then ‖α idx‖ else 0) := by
              refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_))
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_))
              · split_ifs
                · rw [norm_mul, Complex.norm_real]
                  have hre : (Complex.I * (((lam.1 / Real.sqrt n : ℝ) : ℂ) *
                      (triCenter idx).1 + ((lam.2 / Real.sqrt n : ℝ) : ℂ) *
                      (triCenter idx).2)).re = 0 := by simp
                  rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
                · simp
              · split_ifs
                · rw [norm_mul, Complex.norm_real]
                  have hre : (Complex.I * (((lam.1 / Real.sqrt n : ℝ) : ℂ) *
                      (triCenter idx).1 + ((lam.2 / Real.sqrt n : ℝ) : ℂ) *
                      (triCenter idx).2)).re = 0 := by simp
                  rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
                · simp
          _ = ∑ idx ∈ S, ((if idx.1 = finToTriKind 0 then ‖α idx‖ else 0) +
              (if idx.1 = finToTriKind 1 then ‖α idx‖ else 0)) := by
              rw [← Finset.sum_add_distrib]
          _ = ∑ idx ∈ S, ‖α idx‖ := by
              refine Finset.sum_congr rfl fun idx _ ↦ ?_
              cases idx.1 <;> simp [finToTriKind_zero, finToTriKind_one]
      calc ‖E n k 0 * v₀ _ 0 + E n k 1 * v₀ _ 1‖
          ≤ ‖E n k 0‖ * ‖v₀ _ 0‖ + ‖E n k 1‖ * ‖v₀ _ 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ 1 * ‖v₀ _ 0‖ + 1 * ‖v₀ _ 1‖ := by gcongr <;> exact hmatrix_bound n k _
        _ ≤ ∑ idx ∈ S, ‖α idx‖ := by linarith
    have hd_phi0 : Tendsto (fun n : ℕ ↦
        w n 0 * (triShapeFactor .up (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) - (triHeight : ℂ)))
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := (∑ idx ∈ S, ‖α idx‖) + 1
      have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        zero_lt_one
      have hsub : Tendsto (fun n : ℕ ↦
          triShapeFactor .up (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) - (triHeight : ℂ))
          atTop (nhds 0) := sub_self (triHeight : ℂ) ▸ hphi_up.sub tendsto_const_nhds
      rw [Metric.tendsto_atTop] at hsub
      obtain ⟨N, hN⟩ := hsub (ε / M) (div_pos hε hM)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right, norm_mul]
      have hMle : ‖w n 0‖ < M := lt_of_le_of_lt (h_bd 0 n) (lt_add_one _)
      have hdn : ‖triShapeFactor .up (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) -
          (triHeight : ℂ)‖ < ε / M := by simpa [dist_zero_right] using hN n hn
      calc ‖w n 0‖ * ‖triShapeFactor .up _ - (triHeight : ℂ)‖
          ≤ M * ‖triShapeFactor .up _ - (triHeight : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hMle.le (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hdn hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    have hd_phi1 : Tendsto (fun n : ℕ ↦
        w n 1 * (triShapeFactor .down (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) - (triHeight : ℂ)))
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := (∑ idx ∈ S, ‖α idx‖) + 1
      have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        zero_lt_one
      have hsub : Tendsto (fun n : ℕ ↦
          triShapeFactor .down (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) - (triHeight : ℂ))
          atTop (nhds 0) := sub_self (triHeight : ℂ) ▸ hphi_down.sub tendsto_const_nhds
      rw [Metric.tendsto_atTop] at hsub
      obtain ⟨N, hN⟩ := hsub (ε / M) (div_pos hε hM)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right, norm_mul]
      have hMle : ‖w n 1‖ < M := lt_of_le_of_lt (h_bd 1 n) (lt_add_one _)
      have hdn : ‖triShapeFactor .down (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) -
          (triHeight : ℂ)‖ < ε / M := by simpa [dist_zero_right] using hN n hn
      calc ‖w n 1‖ * ‖triShapeFactor .down _ - (triHeight : ℂ)‖
          ≤ M * ‖triShapeFactor .down _ - (triHeight : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hMle.le (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hdn hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    have hsum_tri := ((hd_phi0.add hd_phi1).add (hw_sum.mul_const (triHeight : ℂ)))
    simpa using hsum_tri.congr fun n ↦ by ring
  have hint_init : ((∫ x : ℝ × ℝ, triScalarDensity α x : ℝ) : ℂ) =
      (c₀ 0 + c₀ 1) * (triHeight : ℂ) := by
    have hfun_eq : (fun x : ℝ × ℝ ↦ triScalarDensity α x) =
        fun x : ℝ × ℝ ↦ ∑ idx ∈ S, α idx * (triTile idx).indicator (fun _ ↦ 1) x := by
      ext x; exact triScalarDensity_eq_finset_sum hα x
    have hint_tile : ∀ idx : TriIndex,
        Integrable (fun x : ℝ × ℝ ↦ α idx * (triTile idx).indicator (fun _ ↦ 1) x) volume :=
      fun idx ↦
        ((integrableOn_const (by
          rw [volume_triTile]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          (measurableSet_triTile idx)).const_mul _
    rw [hfun_eq, integral_finset_sum_2d _ fun idx _ ↦ hint_tile idx]
    have htri_nn : 0 ≤ triHeight := by rw [triHeight_def]; positivity
    have hterm : ∀ idx ∈ S,
        (∫ x : ℝ × ℝ, α idx * (triTile idx).indicator (fun _ ↦ (1 : ℝ)) x) =
        α idx * triHeight := fun idx _ ↦ by
      rw [integral_const_mul, integral_indicator (measurableSet_triTile idx)]
      simp [Measure.real, volume_triTile, htri_nn]
    rw [Finset.sum_congr rfl hterm]
    push_cast
    have hsplit : ∀ idx : TriIndex,
        (α idx : ℂ) * (triHeight : ℂ) =
        ((if idx.1 = finToTriKind 0 then ((α idx : ℝ) : ℂ) else 0) +
         (if idx.1 = finToTriKind 1 then ((α idx : ℝ) : ℂ) else 0)) * (triHeight : ℂ) :=
      fun idx ↦ by
        cases idx.1 <;> simp [finToTriKind_zero, finToTriKind_one]
    simp_rw [hsplit]
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hint_init, ← mul_assoc]
  refine hmain_comb.congr fun n ↦ ?_
  exact (fourier_triScalarDensity_iterate S hα (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) n).symm

end Papers.arxiv_2501_00182

end

