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

public import Papers.arxiv_2501_00182.TriangleTiling
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Transfer Matrix `E`, Preimage Shifts, and Spatial Convolution Discrepancy (`Λ = 4`)

This module formalizes the `2 × 2` Dirac transfer matrix `E`, geometric shift correspondence,
and spatial Dirac convolution Perron–Frobenius operator `perronFrobeniusTri4` for the `Λ = 4`
equilateral triangle map of Section 3 (`arXiv:2501.00182v1`, equations `(6)` and explicit kernels
`E₁₁, E₂₁, E₁₂, E₂₂`). All proofs rely exclusively on standard Lean axioms.

## Main declarations

* `shifts11`, `shifts21`, `shifts12`, `shifts22`, `triShifts`, `shiftVec`: Integer and spatial
  shifts of the `10 + 6 + 6 + 10` preimage branches.
* `diracKernelTri`, `transferMatrixTri4`, `integral_diracKernelTri`, `diracKernelTri_row_sum`,
  `diracKernelTri_zero_one_eq_map`, `diracKernelTri_one_one_eq_map`: The `2 × 2` Dirac measure
  matrix `E` and its vertical reflection symmetries.
* `triMap4_preimage_centers`: Exact 1-to-1 characterization of `(triMap 4)⁻¹({y})` over any open
  tile `triInterior idx`.
* `perronFrobeniusTri4`, `triCellDensity`, `perronFrobeniusTri4_triCellDensity`,
  `perronFrobeniusTri4_const`: Spatial Dirac convolution operator `(E * ρ)_k` (`Nizheq:5`) and its
  evaluation at tile centers.
* `perronFrobeniusTri4_not_const_on_triInterior`: Counterexample showing `perronFrobeniusTri4`
  fails to preserve piecewise constancy off tile centers (`Nizheq:5` spatial erratum).

## Formalization Notes

* `main.tex`, lines 179–186 (`Nizheq:5`): Because upward and downward triangles are vertically
  inverted (`T_down = -T_up`), the spatial convolution `perronFrobeniusTri4 (triCellDensity α)`
  equals `triCellStep α idx` at `triCenter idx` (`perronFrobeniusTri4_triCellDensity`) but is not
  constant on `triInterior idx` (`perronFrobeniusTri4_not_const_on_triInterior`). The genuine
  affine-pullback Perron–Frobenius operator `perronFrobeniusTri4Spatial` and `Measure.map`
  pushforward are formalized in `TriangleEvolution.lean`. See `README.md#formalization-notes` Item
  2.
-/

public section

namespace Papers.arxiv_2501_00182

/-! ### 1. Transfer Matrix `E` for `Λ = 4` and Symmetries -/

/-- The 10 integer shifts `(s₁, s₂)` representing `(x₁, x₂ / h)` in `E₁₁` (lines 196–198). -/
def shifts11 : List (ℤ × ℤ) :=
  [(-3, -3), (-1, -3), (1, -3), (3, -3),
   (-2, 0), (0, 0), (2, 0),
   (-1, 3), (1, 3),
   (0, 6)]

/-- The 6 integer shifts `(s₁, s₂)` representing `(x₁, x₂ / h)` in `E₂₁` (lines 201–202). -/
def shifts21 : List (ℤ × ℤ) :=
  [(-2, -2), (0, -2), (2, -2),
   (-1, 1), (1, 1),
   (0, 4)]

/-- The 6 integer shifts in `E₁₂(x₁, x₂) = E₂₁(x₁, -x₂)` (line 213). -/
def shifts12 : List (ℤ × ℤ) :=
  shifts21.map (fun p ↦ (p.1, -p.2))

/-- The 10 integer shifts in `E₂₂(x₁, x₂) = E₁₁(x₁, -x₂)` (line 213). -/
def shifts22 : List (ℤ × ℤ) :=
  shifts11.map (fun p ↦ (p.1, -p.2))

theorem shifts11_def :
    shifts11 = [(-3, -3), (-1, -3), (1, -3), (3, -3),
      (-2, 0), (0, 0), (2, 0), (-1, 3), (1, 3), (0, 6)] := by
  dsimp [shifts11]

theorem shifts21_def :
    shifts21 = [(-2, -2), (0, -2), (2, -2), (-1, 1), (1, 1), (0, 4)] := by
  dsimp [shifts21]

@[simp] theorem shifts11_length : shifts11.length = 10 := by dsimp [shifts11]
@[simp] theorem shifts21_length : shifts21.length = 6 := by dsimp [shifts21]
@[simp] theorem shifts12_length : shifts12.length = 6 := by simp [shifts12, shifts21]
@[simp] theorem shifts22_length : shifts22.length = 10 := by simp [shifts22, shifts11]

theorem shifts11_nodup : shifts11.Nodup := by decide
theorem shifts21_nodup : shifts21.Nodup := by decide
theorem shifts12_nodup : shifts12.Nodup := by decide
theorem shifts22_nodup : shifts22.Nodup := by decide

/-- Matrix of shift lists indexed by target/source triangle types `(k, j) ∈ Fin 2 × Fin 2`. -/
def triShifts : Fin 2 → Fin 2 → List (ℤ × ℤ)
  | 0, 0 => shifts11
  | 0, 1 => shifts12
  | 1, 0 => shifts21
  | 1, 1 => shifts22

@[simp] theorem triShifts_zero_zero : triShifts 0 0 = shifts11 := by dsimp [triShifts]
@[simp] theorem triShifts_zero_one : triShifts 0 1 = shifts12 := by dsimp [triShifts]
@[simp] theorem triShifts_one_zero : triShifts 1 0 = shifts21 := by dsimp [triShifts]
@[simp] theorem triShifts_one_one : triShifts 1 1 = shifts22 := by dsimp [triShifts]

theorem triShifts_zero_one_eq :
    triShifts 0 1 = (triShifts 1 0).map (fun p ↦ (p.1, -p.2)) := by
  dsimp [triShifts, shifts12]

theorem triShifts_one_one_eq :
    triShifts 1 1 = (triShifts 0 0).map (fun p ↦ (p.1, -p.2)) := by
  dsimp [triShifts, shifts22]

/-- Spatial shift vector `(s₁, s₂ h) ∈ ℝ × ℝ` associated with `(s₁, s₂) ∈ ℤ × ℤ`. -/
noncomputable def shiftVec (s : ℤ × ℤ) : ℝ × ℝ :=
  ((s.1 : ℝ), (s.2 : ℝ) * triThirdHeight)

@[simp] theorem shiftVec_fst (s : ℤ × ℤ) : (shiftVec s).1 = s.1 := by dsimp [shiftVec]

@[simp] theorem shiftVec_snd (s : ℤ × ℤ) :
    (shiftVec s).2 = (s.2 : ℝ) * triThirdHeight := by
  dsimp [shiftVec]

/-- Entry `(k, j)` of the `2 × 2` discrete Dirac transfer matrix `E` for `Λ = 4`
(lines 196–213): `E_{kj} = (1 / 16) ∑_{s ∈ shifts_{kj}} δ_{(s₁, s₂ h)}`. -/
noncomputable def diracKernelTri (k j : Fin 2) : MeasureTheory.Measure (ℝ × ℝ) :=
  ((1 / 16 : ENNReal)) •
    ((triShifts k j).map (fun s ↦ MeasureTheory.Measure.dirac (shiftVec s))).sum

/-- The `2 × 2` discrete transfer matrix `E` (`Nizheq:5`). -/
noncomputable def transferMatrixTri4 :
    Matrix (Fin 2) (Fin 2) (MeasureTheory.Measure (ℝ × ℝ)) :=
  Matrix.of diracKernelTri

@[simp]
theorem transferMatrixTri4_apply (k j : Fin 2) :
    transferMatrixTri4 k j = diracKernelTri k j := by
  dsimp [transferMatrixTri4]

private lemma integrable_list_sum_dirac {E : Type*} [NormedAddCommGroup E]
    (f : ℝ × ℝ → E) (l : List (ℝ × ℝ)) :
    MeasureTheory.Integrable f (l.map MeasureTheory.Measure.dirac).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (MeasureTheory.integrable_dirac (by simp)).add_measure ih

/-- Integration against `diracKernelTri k j` evaluates to the `(1 / 16)`-weighted sum over
`triShifts k j`. -/
theorem integral_diracKernelTri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k j : Fin 2) (f : ℝ × ℝ → E) :
    ∫ x, f x ∂diracKernelTri k j =
      (1 / 16 : ℝ) • ((triShifts k j).map (fun s ↦ f (shiftVec s))).sum := by
  rw [diracKernelTri, MeasureTheory.integral_smul_measure]
  have hsum :
      ∫ x, f x ∂((triShifts k j).map (fun s ↦ MeasureTheory.Measure.dirac (shiftVec s))).sum =
        ((triShifts k j).map (fun s ↦ f (shiftVec s))).sum := by
    induction (triShifts k j) with
    | nil => simp
    | cons s ss ih =>
      have hss : (ss.map (fun s₀ ↦ MeasureTheory.Measure.dirac (shiftVec s₀))).sum =
          ((ss.map shiftVec).map MeasureTheory.Measure.dirac).sum := by
        rw [List.map_map]; rfl
      simp only [List.map_cons, List.sum_cons]
      rw [MeasureTheory.integral_add_measure, MeasureTheory.integral_dirac, ih]
      · exact MeasureTheory.integrable_dirac (by simp)
      · rw [hss]; exact integrable_list_sum_dirac f (ss.map shiftVec)
  rw [hsum]
  norm_num

private lemma list_sum_dirac_univ (l : List (ℝ × ℝ)) :
    (l.map MeasureTheory.Measure.dirac).sum Set.univ = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, FunLike.coe_add, Pi.add_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem diracKernelTri_univ (k j : Fin 2) :
    diracKernelTri k j Set.univ = ((triShifts k j).length : ENNReal) / 16 := by
  rw [diracKernelTri, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hmap :
      ((triShifts k j).map (fun s ↦ MeasureTheory.Measure.dirac (shiftVec s))).sum Set.univ =
        (((triShifts k j).map shiftVec).map MeasureTheory.Measure.dirac).sum Set.univ := by
    rw [List.map_map]; rfl
  rw [hmap, list_sum_dirac_univ, List.length_map, one_div, ENNReal.div_eq_inv_mul]

theorem diracKernelTri_row_sum (k : Fin 2) :
    diracKernelTri k 0 Set.univ + diracKernelTri k 1 Set.univ = 1 := by
  rw [diracKernelTri_univ, diracKernelTri_univ]
  fin_cases k
  · change ((10 : ENNReal) / 16) + ((6 : ENNReal) / 16) = 1
    rw [← ENNReal.add_div, show (10 : ENNReal) + 6 = 16 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  · change ((6 : ENNReal) / 16) + ((10 : ENNReal) / 16) = 1
    rw [← ENNReal.add_div, show (6 : ENNReal) + 10 = 16 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]

theorem diracKernelTri_zero_one_eq_map :
    diracKernelTri 0 1 = (diracKernelTri 1 0).map (fun x ↦ (x.1, -x.2)) := by
  have hm : Measurable (fun x : ℝ × ℝ ↦ (x.1, -x.2)) := measurable_fst.prodMk measurable_snd.neg
  rw [diracKernelTri, diracKernelTri, triShifts_zero_one_eq, MeasureTheory.Measure.map_smul]
  · congr 1
    induction (triShifts 1 0) with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [MeasureTheory.Measure.map_add _ _ hm, MeasureTheory.Measure.map_dirac, ih]
      congr 2; ext <;> simp [shiftVec]
  exact hm.aemeasurable

theorem diracKernelTri_one_one_eq_map :
    diracKernelTri 1 1 = (diracKernelTri 0 0).map (fun x ↦ (x.1, -x.2)) := by
  have hm : Measurable (fun x : ℝ × ℝ ↦ (x.1, -x.2)) := measurable_fst.prodMk measurable_snd.neg
  rw [diracKernelTri, diracKernelTri, triShifts_one_one_eq, MeasureTheory.Measure.map_smul]
  · congr 1
    induction (triShifts 0 0) with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [MeasureTheory.Measure.map_add _ _ hm, MeasureTheory.Measure.map_dirac, ih]
      congr 2; ext <;> simp [shiftVec]
  exact hm.aemeasurable

/-! ### 2. Exact `Λ = 4` Preimage Correspondence and Spatial Convolution Operator (`Nizheq:5`) -/

private lemma even_two_mul_add_one_iff (n : ℤ) : ¬ Even (2 * n + 1) := by
  intro h
  rcases h with ⟨m, hm⟩
  omega

private lemma shift_mod_six_of_mem {k j : Fin 2} {s : ℤ × ℤ} (hs : s ∈ triShifts k j) :
    (k = 0 → j = 0 → s.2 % 6 = if Even s.1 then 0 else 3) ∧
    (k = 0 → j = 1 → s.2 % 6 = if Even s.1 then 2 else 5) ∧
    (k = 1 → j = 0 → s.2 % 6 = if Even s.1 then 4 else 1) ∧
    (k = 1 → j = 1 → s.2 % 6 = if Even s.1 then 0 else 3) := by
  rcases s with ⟨s₁, s₂⟩
  fin_cases k <;> fin_cases j
  · simp only [triShifts, shifts11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide
  · simp only [triShifts, shifts12, shifts21, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide
  · simp only [triShifts, shifts21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide
  · simp only [triShifts, shifts22, shifts11, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide

private lemma centerY_mod_six (k : TriKind) (p q : ℤ) :
    (triCenterY k p q) % 6 =
      match k with
      | .up => if Even p then 1 else 4
      | .down => if Even p then 5 else 2 := by
  cases k <;> simp [triCenterY_up, triCenterY_down] <;> split_ifs <;> omega

theorem exists_center_of_shift {idx : TriIndex} {j : Fin 2}
    {s : ℤ × ℤ} (hs : s ∈ triShifts (triKindToFin idx.1) j) :
    ∃ idx' : TriIndex, idx'.1 = finToTriKind j ∧
      triCenter idx' =
        ((triCenter idx).1 - (shiftVec s).1, (triCenter idx).2 - (shiftVec s).2) := by
  rcases idx with ⟨kind, p, q⟩
  rcases s with ⟨s₁, s₂⟩
  let k' : TriKind := finToTriKind j
  let p' : ℤ := p - s₁
  let y' : ℤ := triCenterY kind p q - s₂
  let q' : ℤ := (y' - (match k' with
      | .up => if Even p' then 1 else -2
      | .down => if Even p' then -1 else 2)) / 6
  have hy'_eq : triCenterY k' p' q' = y' := by
    have hsm := shift_mod_six_of_mem hs
    have hp_mod := centerY_mod_six kind p q
    have hdiv : (y' - (match k' with
        | .up => if Even p' then 1 else -2
        | .down => if Even p' then -1 else 2)) % 6 = 0 := by
      dsimp [y', k', p'] at hsm hp_mod ⊢
      rcases Int.even_or_odd p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases Int.even_or_odd s₁ with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have hp : Even (a + a) := ⟨a, rfl⟩
        have hs1 : Even (b + b) := ⟨b, rfl⟩
        have hp' : Even (a + a - (b + b)) := ⟨a - b, by ring⟩
        simp only [hp, hs1, hp', ↓reduceIte] at hsm hp_mod ⊢
        cases kind <;> fin_cases j <;> simp_all <;> omega
      · have hp : Even (a + a) := ⟨a, rfl⟩
        have hs1 : ¬ Even (2 * b + 1) := even_two_mul_add_one_iff b
        have hp' : ¬ Even (a + a - (2 * b + 1)) := by
          intro h; rcases h with ⟨c, hc⟩; omega
        simp only [hp, hs1, hp', ↓reduceIte] at hsm hp_mod ⊢
        cases kind <;> fin_cases j <;> simp_all <;> omega
      · have hp : ¬ Even (2 * a + 1) := even_two_mul_add_one_iff a
        have hs1 : Even (b + b) := ⟨b, rfl⟩
        have hp' : ¬ Even (2 * a + 1 - (b + b)) := by
          intro h; rcases h with ⟨c, hc⟩; omega
        simp only [hp, hs1, hp', ↓reduceIte] at hsm hp_mod ⊢
        cases kind <;> fin_cases j <;> simp_all <;> omega
      · have hp : ¬ Even (2 * a + 1) := even_two_mul_add_one_iff a
        have hs1 : ¬ Even (2 * b + 1) := even_two_mul_add_one_iff b
        have hp' : Even (2 * a + 1 - (2 * b + 1)) := ⟨a - b, by omega⟩
        simp only [hp, hs1, hp', ↓reduceIte] at hsm hp_mod ⊢
        cases kind <;> fin_cases j <;> simp_all <;> omega
    dsimp only [q', k'] at hdiv ⊢
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      by_cases hp' : Even p' <;>
      simp only [finToTriKind_zero, finToTriKind_one, triCenterY_up, triCenterY_down,
        hp', ↓reduceIte] at hdiv ⊢ <;> omega
  refine ⟨(k', p', q'), rfl, ?_⟩
  ext
  · cases k' <;> cases kind <;>
      simp [triCenter_up, triCenter_down, triCenterUp_fst, triCenterDown_fst, p', shiftVec]
  · rw [triCenter_snd_eq_triCenterY, triCenter_snd_eq_triCenterY]
    simp only [hy'_eq, shiftVec_snd]
    dsimp [y']; push_cast; ring

private lemma shift_bounds_mem {k j : Fin 2} {s : ℤ × ℤ}
    (hmod :
      (k = 0 → j = 0 → s.2 % 6 = if Even s.1 then 0 else 3) ∧
      (k = 0 → j = 1 → s.2 % 6 = if Even s.1 then 2 else 5) ∧
      (k = 1 → j = 0 → s.2 % 6 = if Even s.1 then 4 else 1) ∧
      (k = 1 → j = 1 → s.2 % 6 = if Even s.1 then 0 else 3))
    (hb :
      (k = 0 → j = 0 → -5 ≤ s.2 ∧ s.2 ≤ 9 ∧ s.2 - 3 * s.1 ≤ 11 ∧ s.2 + 3 * s.1 ≤ 11) ∧
      (k = 1 → j = 0 → -4 ≤ s.2 ∧ s.2 ≤ 9 ∧ s.2 - 3 * s.1 ≤ 9 ∧ s.2 + 3 * s.1 ≤ 9) ∧
      (k = 0 → j = 1 → s.2 ≤ 4 ∧ -9 ≤ s.2 + 3 * s.1 ∧ -9 ≤ s.2 - 3 * s.1) ∧
      (k = 1 → j = 1 → s.2 ≤ 5 ∧ -11 ≤ s.2 + 3 * s.1 ∧ -11 ≤ s.2 - 3 * s.1)) :
    s ∈ triShifts k j := by
  rcases s with ⟨s₁, s₂⟩
  rcases hmod with ⟨hm00, hm01, hm10, hm11⟩
  rcases hb with ⟨hb00, hb10, hb01, hb11⟩
  fin_cases k <;> fin_cases j
  · simp only [triShifts, shifts11, List.mem_cons, List.not_mem_nil, or_false]
    have hm := hm00 rfl rfl
    rcases hb00 rfl rfl with ⟨h1, h1u, h2, h3⟩
    by_cases hs1 : Even s₁
    · simp only [hs1, ↓reduceIte] at hm
      rcases hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -2 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ s₂ = 0) ∨
        (s₁ = 2 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ s₂ = 6)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · simp only [hs1, ↓reduceIte] at hm
      rcases Int.not_even_iff_odd.mp hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -3 ∧ s₂ = -3) ∨ (s₁ = -1 ∧ s₂ = -3) ∨ (s₁ = 1 ∧ s₂ = -3) ∨
        (s₁ = 3 ∧ s₂ = -3) ∨ (s₁ = -1 ∧ s₂ = 3) ∨ (s₁ = 1 ∧ s₂ = 3)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp only [triShifts, shifts12, shifts21, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    have hm := hm01 rfl rfl
    rcases hb01 rfl rfl with ⟨h1, h2, h3⟩
    by_cases hs1 : Even s₁
    · simp only [hs1, ↓reduceIte] at hm
      rcases hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -2 ∧ s₂ = 2) ∨ (s₁ = 0 ∧ s₂ = 2) ∨
        (s₁ = 2 ∧ s₂ = 2) ∨ (s₁ = 0 ∧ s₂ = -4)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · simp only [hs1, ↓reduceIte] at hm
      rcases Int.not_even_iff_odd.mp hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -1 ∧ s₂ = -1) ∨ (s₁ = 1 ∧ s₂ = -1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp only [triShifts, shifts21, List.mem_cons, List.not_mem_nil, or_false]
    have hm := hm10 rfl rfl
    rcases hb10 rfl rfl with ⟨h1, h1u, h2, h3⟩
    by_cases hs1 : Even s₁
    · simp only [hs1, ↓reduceIte] at hm
      rcases hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -2 ∧ s₂ = -2) ∨ (s₁ = 0 ∧ s₂ = -2) ∨
        (s₁ = 2 ∧ s₂ = -2) ∨ (s₁ = 0 ∧ s₂ = 4)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · simp only [hs1, ↓reduceIte] at hm
      rcases Int.not_even_iff_odd.mp hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -1 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp only [triShifts, shifts22, shifts11, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    have hm := hm11 rfl rfl
    rcases hb11 rfl rfl with ⟨h1, h2, h3⟩
    by_cases hs1 : Even s₁
    · simp only [hs1, ↓reduceIte] at hm
      rcases hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -2 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ s₂ = 0) ∨
        (s₁ = 2 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ s₂ = -6)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · simp only [hs1, ↓reduceIte] at hm
      rcases Int.not_even_iff_odd.mp hs1 with ⟨a, ha⟩
      rcases (by omega : (s₁ = -3 ∧ s₂ = 3) ∨ (s₁ = -1 ∧ s₂ = 3) ∨ (s₁ = 1 ∧ s₂ = 3) ∨
        (s₁ = 3 ∧ s₂ = 3) ∨ (s₁ = -1 ∧ s₂ = -3) ∨ (s₁ = 1 ∧ s₂ = -3)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma mem_triShifts_bounds {k j : Fin 2} {s : ℤ × ℤ} (hs : s ∈ triShifts k j) :
    (k = 0 → j = 0 → -3 ≤ s.2 ∧ s.2 - 3 * s.1 ≤ 6 ∧ s.2 + 3 * s.1 ≤ 6) ∧
    (k = 1 → j = 0 → -2 ≤ s.2 ∧ s.2 - 3 * s.1 ≤ 4 ∧ s.2 + 3 * s.1 ≤ 4) ∧
    (k = 0 → j = 1 → s.2 ≤ 2 ∧ -4 ≤ s.2 + 3 * s.1 ∧ -4 ≤ s.2 - 3 * s.1) ∧
    (k = 1 → j = 1 → s.2 ≤ 3 ∧ -6 ≤ s.2 + 3 * s.1 ∧ -6 ≤ s.2 - 3 * s.1) := by
  rcases s with ⟨s₁, s₂⟩
  fin_cases k <;> fin_cases j
  · simp only [triShifts, shifts11, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide
  · simp only [triShifts, shifts12, shifts21, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide
  · simp only [triShifts, shifts21, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide
  · simp only [triShifts, shifts22, shifts11, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> decide

/-- Exact preimage characterization for `Λ = 4`: for any target triangle `idx` and any interior
point `y ∈ triInterior idx`, the preimages `x` with `triMap 4 x = y` are in 1-to-1
correspondence with the 16 shifts `s ∈ triShifts (triKindToFin idx.1) j` (`j ∈ {0, 1}`), located
at center `c' = triCenter idx - shiftVec s`. -/
theorem triMap4_preimage_centers {idx : TriIndex} {y : ℝ × ℝ} (hy : y ∈ triInterior idx)
    (x : ℝ × ℝ) :
    triMap 4 x = y ↔
      ∃ j : Fin 2, ∃ s ∈ triShifts (triKindToFin idx.1) j,
        (locateTri x).1 = finToTriKind j ∧
        triCenter (locateTri x) =
          ((triCenter idx).1 - (shiftVec s).1, (triCenter idx).2 - (shiftVec s).2) ∧
        x = ((triCenter (locateTri x)).1 + (y.1 - (triCenter (locateTri x)).1) / 4,
             (triCenter (locateTri x)).2 + (y.2 - (triCenter (locateTri x)).2) / 4) := by
  have hh : 0 < triThirdHeight := triThirdHeight_pos
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  rcases idx with ⟨kind, p, q⟩
  set c := triCenter (kind, p, q)
  set u₁ := y.1 - c.1
  set v₂ := (y.2 - c.2) / triThirdHeight
  have hu₂ : y.2 - (triCenter (kind, p, q)).2 = v₂ * triThirdHeight := by
    dsimp [v₂, c]; field_simp [hne]
  have hy_bounds :
      (kind = .up → -1 < v₂ ∧ v₂ - 3 * u₁ < 2 ∧ v₂ + 3 * u₁ < 2) ∧
      (kind = .down → v₂ < 1 ∧ -2 < v₂ + 3 * u₁ ∧ -2 < v₂ - 3 * u₁) := by
    cases kind
    · rw [mem_triInterior_up] at hy; dsimp only at hy
      rcases hy with ⟨h1, h2, h3⟩
      dsimp [u₁, v₂, c] at *
      simp only [reduceCtorEq, false_implies, true_implies, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_div_cancel₀ (y.2 - (triCenter (.up, p, q)).2) hne]
    · rw [mem_triInterior_down] at hy; dsimp only at hy
      rcases hy with ⟨h1, h2, h3⟩
      dsimp [u₁, v₂, c] at *
      simp only [reduceCtorEq, false_implies, true_implies, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_div_cancel₀ (y.2 - (triCenter (.down, p, q)).2) hne]
  constructor
  · intro hmap
    set idx' := locateTri x
    set c' := triCenter idx'
    have hx_mem : x ∈ triTile idx' := mem_triTile_locateTri x
    have hx_eq : x = (c'.1 + (y.1 - c'.1) / 4, c'.2 + (y.2 - c'.2) / 4) := by
      rw [triMap_def, tileCenter2D_def, dilateFrom_def] at hmap
      have h1 : c'.1 + 4 * (x.1 - c'.1) = y.1 := congrArg Prod.fst hmap
      have h2 : c'.2 + 4 * (x.2 - c'.2) = y.2 := congrArg Prod.snd hmap
      ext <;> dsimp <;> linarith
    let s₁ : ℤ := p - idx'.2.1
    let s₂ : ℤ := triCenterY kind p q - triCenterY idx'.1 idx'.2.1 idx'.2.2
    have hc_diff1 : c.1 - c'.1 = (s₁ : ℝ) := by
      dsimp [c, c', s₁]
      rcases idx' with ⟨k', p', q'⟩
      cases kind <;> cases k' <;>
        simp [triCenter_up, triCenter_down, triCenterUp_fst, triCenterDown_fst]
    have hc_diff2 : c.2 - c'.2 = (s₂ : ℝ) * triThirdHeight := by
      dsimp [c, c', s₂]
      rw [triCenter_snd_eq_triCenterY, triCenter_snd_eq_triCenterY]
      push_cast
      ring
    have hs_in : (s₁, s₂) ∈ triShifts (triKindToFin kind) (triKindToFin idx'.1) := by
      apply shift_bounds_mem
      · rcases idx' with ⟨k', p', q'⟩
        have hp1 := centerY_mod_six kind p q
        have hp2 := centerY_mod_six k' p' q'
        dsimp [s₁, s₂]
        rcases Int.even_or_odd p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
          rcases Int.even_or_odd p' with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · have hp : Even (a + a) := ⟨a, rfl⟩
          have hp' : Even (b + b) := ⟨b, rfl⟩
          have hs1 : Even (a + a - (b + b)) := ⟨a - b, by ring⟩
          simp only [hp, hp', hs1, ↓reduceIte] at hp1 hp2 ⊢
          cases kind <;> cases k' <;> simp_all <;> omega
        · have hp : Even (a + a) := ⟨a, rfl⟩
          have hp' : ¬ Even (2 * b + 1) := even_two_mul_add_one_iff b
          have hs1 : ¬ Even (a + a - (2 * b + 1)) := by
            intro h; rcases h with ⟨c, hc⟩; omega
          simp only [hp, hp', hs1, ↓reduceIte] at hp1 hp2 ⊢
          cases kind <;> cases k' <;> simp_all <;> omega
        · have hp : ¬ Even (2 * a + 1) := even_two_mul_add_one_iff a
          have hp' : Even (b + b) := ⟨b, rfl⟩
          have hs1 : ¬ Even (2 * a + 1 - (b + b)) := by
            intro h; rcases h with ⟨c, hc⟩; omega
          simp only [hp, hp', hs1, ↓reduceIte] at hp1 hp2 ⊢
          cases kind <;> cases k' <;> simp_all <;> omega
        · have hp : ¬ Even (2 * a + 1) := even_two_mul_add_one_iff a
          have hp' : ¬ Even (2 * b + 1) := even_two_mul_add_one_iff b
          have hs1 : Even (2 * a + 1 - (2 * b + 1)) := ⟨a - b, by omega⟩
          simp only [hp, hp', hs1, ↓reduceIte] at hp1 hp2 ⊢
          cases kind <;> cases k' <;> simp_all <;> omega
      · have hy_c'1 : y.1 - c'.1 = (s₁ : ℝ) + u₁ := by dsimp [u₁]; linarith
        have hy_c'2 : y.2 - c'.2 = ((s₂ : ℝ) + v₂) * triThirdHeight := by
          calc
            y.2 - c'.2 = (c.2 - c'.2) + (y.2 - (triCenter (kind, p, q)).2) := by dsimp [c]; ring
            _ = ((s₂ : ℝ) + v₂) * triThirdHeight := by rw [hc_diff2, hu₂]; ring
        have hx_c'1 : x.1 - c'.1 = ((s₁ : ℝ) + u₁) / 4 := by rw [hx_eq]; dsimp; linarith
        have hx_c'2 : x.2 - c'.2 = (((s₂ : ℝ) + v₂) / 4) * triThirdHeight := by
          rw [hx_eq]; dsimp; rw [hy_c'2]; ring
        cases hkind' : idx'.1
        · simp only [triKindToFin_up]
          have htile' : -triThirdHeight ≤ x.2 - c'.2 ∧
              (x.2 - c'.2) - 3 * triThirdHeight * (x.1 - c'.1) ≤ 2 * triThirdHeight ∧
              (x.2 - c'.2) + 3 * triThirdHeight * (x.1 - c'.1) ≤ 2 * triThirdHeight := by
            have hidx_eq : idx' = (.up, idx'.2.1, idx'.2.2) := Prod.ext hkind' rfl
            have hc'_eq : triCenter (.up, idx'.2.1, idx'.2.2) = c' :=
              congrArg triCenter hidx_eq.symm
            rw [hidx_eq, mem_triTile_up] at hx_mem
            dsimp only at hx_mem
            rw [hc'_eq] at hx_mem
            exact ⟨hx_mem.1, hx_mem.2.1, hx_mem.2.2.1⟩
          have hb1 : -4 ≤ (s₂ : ℝ) + v₂ := by nlinarith [htile'.1]
          have hb2 : ((s₂ : ℝ) - 3 * (s₁ : ℝ)) + (v₂ - 3 * u₁) ≤ 8 := by nlinarith [htile'.2.1]
          have hb3 : ((s₂ : ℝ) + 3 * (s₁ : ℝ)) + (v₂ + 3 * u₁) ≤ 8 := by nlinarith [htile'.2.2]
          cases kind
          · simp only [triKindToFin_up]
            rcases hy_bounds.1 rfl with ⟨ha1, ha2, ha3⟩
            refine ⟨fun _ _ ↦ ⟨by exact_mod_cast (by linarith : (-6 : ℝ) < s₂),
              Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) < 10)),
              Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) - 3 * s₁ < 12)),
              Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) + 3 * s₁ < 12))⟩,
              fun _ _ ↦ by omega, fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩
          · simp only [triKindToFin_down]
            rcases hy_bounds.2 rfl with ⟨ha1, ha2, ha3⟩
            refine ⟨fun _ _ ↦ by omega,
              fun _ _ ↦ ⟨by exact_mod_cast (by linarith : (-5 : ℝ) < s₂),
                Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) < 10)),
                Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) - 3 * s₁ < 10)),
                Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) + 3 * s₁ < 10))⟩,
              fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩
        · simp only [triKindToFin_down]
          have htile' : x.2 - c'.2 < triThirdHeight ∧
              -2 * triThirdHeight < (x.2 - c'.2) + 3 * triThirdHeight * (x.1 - c'.1) ∧
              -2 * triThirdHeight < (x.2 - c'.2) - 3 * triThirdHeight * (x.1 - c'.1) := by
            have hidx_eq : idx' = (.down, idx'.2.1, idx'.2.2) := Prod.ext hkind' rfl
            have hc'_eq : triCenter (.down, idx'.2.1, idx'.2.2) = c' :=
              congrArg triCenter hidx_eq.symm
            rw [hidx_eq, mem_triTile_down_eq_interior, mem_triInterior_down] at hx_mem
            dsimp only at hx_mem
            rw [hc'_eq] at hx_mem
            exact hx_mem
          have hb1 : (s₂ : ℝ) + v₂ < 4 := by nlinarith [htile'.1]
          have hb2 : -8 < ((s₂ : ℝ) + 3 * (s₁ : ℝ)) + (v₂ + 3 * u₁) := by nlinarith [htile'.2.1]
          have hb3 : -8 < ((s₂ : ℝ) - 3 * (s₁ : ℝ)) + (v₂ - 3 * u₁) := by nlinarith [htile'.2.2]
          cases kind
          · simp only [triKindToFin_up]
            rcases hy_bounds.1 rfl with ⟨ha1, ha2, ha3⟩
            refine ⟨fun _ _ ↦ by omega, fun _ _ ↦ by omega,
              fun _ _ ↦ ⟨Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) < 5)),
                by exact_mod_cast (by linarith : (-10 : ℝ) < s₂ + 3 * s₁),
                by exact_mod_cast (by linarith : (-10 : ℝ) < s₂ - 3 * s₁)⟩,
              fun _ _ ↦ by omega⟩
          · simp only [triKindToFin_down]
            rcases hy_bounds.2 rfl with ⟨ha1, ha2, ha3⟩
            refine ⟨fun _ _ ↦ by omega, fun _ _ ↦ by omega, fun _ _ ↦ by omega,
              fun _ _ ↦ ⟨Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (s₂ : ℝ) < 6)),
                by exact_mod_cast (by linarith : (-12 : ℝ) < s₂ + 3 * s₁),
                by exact_mod_cast (by linarith : (-12 : ℝ) < s₂ - 3 * s₁)⟩⟩
    refine ⟨triKindToFin idx'.1, (s₁, s₂), hs_in,
      (finToTriKind_triKindToFin idx'.1).symm, ?_, hx_eq⟩
    ext
    · dsimp [shiftVec]; linarith
    · dsimp [shiftVec]; linarith
  · rintro ⟨j, s, hs, hk', hc', hx_eq⟩
    obtain ⟨idx', hidx'_kind, hidx'_center⟩ := exists_center_of_shift hs
    obtain ⟨hb00, hb10, hb01, hb11⟩ := mem_triShifts_bounds hs
    have hx_mem_idx' : x ∈ triTile idx' := by
      have hc_eq : triCenter idx' = triCenter (locateTri x) := hidx'_center.trans hc'.symm
      have hy_c'1 : y.1 - (triCenter idx').1 = (s.1 : ℝ) + u₁ := by
        rw [hidx'_center]; dsimp [u₁, shiftVec]; ring
      have hy_c'2 : y.2 - (triCenter idx').2 = ((s.2 : ℝ) + v₂) * triThirdHeight := by
        calc
          y.2 - (triCenter idx').2 =
              ((triCenter (kind, p, q)).2 - (triCenter idx').2) +
                (y.2 - (triCenter (kind, p, q)).2) := by ring
          _ = ((s.2 : ℝ) + v₂) * triThirdHeight := by
              rw [hidx'_center, hu₂]; dsimp [shiftVec]; ring
      have hx_c'1 : x.1 - (triCenter idx').1 = ((s.1 : ℝ) + u₁) / 4 := by
        rw [hx_eq, ← hc_eq]; dsimp; linarith
      have hx_c'2 : x.2 - (triCenter idx').2 = (((s.2 : ℝ) + v₂) / 4) * triThirdHeight := by
        rw [hx_eq, ← hc_eq]; dsimp; rw [hy_c'2]; ring
      cases kind <;> rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · rcases hy_bounds.1 rfl with ⟨ha1, ha2, ha3⟩
        rcases hb00 (by simp) rfl with ⟨hs1, hs2, hs3⟩
        have hs1' : (-3 : ℝ) ≤ s.2 := by exact_mod_cast hs1
        have hs2' : (s.2 : ℝ) - 3 * s.1 ≤ 6 := by exact_mod_cast hs2
        have hs3' : (s.2 : ℝ) + 3 * s.1 ≤ 6 := by exact_mod_cast hs3
        have hidx'_eq : idx' = (.up, idx'.2.1, idx'.2.2) :=
          Prod.ext (hidx'_kind.trans finToTriKind_zero) rfl
        rw [hidx'_eq] at hx_c'1 hx_c'2
        rw [hidx'_eq, mem_triTile_up]; dsimp only
        refine ⟨by rw [hx_c'2]; nlinarith only [hh, ha1, hs1'],
          by rw [hx_c'1, hx_c'2]; nlinarith only [hh, ha2, hs2'],
          by rw [hx_c'1, hx_c'2]; nlinarith only [hh, ha3, hs3'], ?_, ?_⟩ <;> intro h <;>
          have hsnd := congrArg Prod.snd h <;> rw [hx_c'2] at hsnd <;>
          nlinarith only [hh, ha1, hs1', hsnd]
      · rcases hy_bounds.1 rfl with ⟨ha1, ha2, ha3⟩
        rcases hb01 (by simp) rfl with ⟨hs1, hs2, hs3⟩
        have hs1' : (s.2 : ℝ) ≤ 2 := by exact_mod_cast hs1
        have hs2' : (-4 : ℝ) ≤ s.2 + 3 * s.1 := by exact_mod_cast hs2
        have hs3' : (-4 : ℝ) ≤ s.2 - 3 * s.1 := by exact_mod_cast hs3
        have hidx'_eq : idx' = (.down, idx'.2.1, idx'.2.2) :=
          Prod.ext (hidx'_kind.trans finToTriKind_one) rfl
        rw [hidx'_eq] at hx_c'1 hx_c'2
        rw [hidx'_eq, mem_triTile_down_eq_interior, mem_triInterior_down]; dsimp only
        rw [hx_c'1, hx_c'2]
        exact ⟨by nlinarith only [hh, ha2, ha3, hs1'],
          by nlinarith only [hh, ha1, ha2, hs2'],
          by nlinarith only [hh, ha1, ha3, hs3']⟩
      · rcases hy_bounds.2 rfl with ⟨ha1, ha2, ha3⟩
        rcases hb10 (by simp) rfl with ⟨hs1, hs2, hs3⟩
        have hs1' : (-2 : ℝ) ≤ s.2 := by exact_mod_cast hs1
        have hs2' : (s.2 : ℝ) - 3 * s.1 ≤ 4 := by exact_mod_cast hs2
        have hs3' : (s.2 : ℝ) + 3 * s.1 ≤ 4 := by exact_mod_cast hs3
        have hidx'_eq : idx' = (.up, idx'.2.1, idx'.2.2) :=
          Prod.ext (hidx'_kind.trans finToTriKind_zero) rfl
        rw [hidx'_eq] at hx_c'1 hx_c'2
        rw [hidx'_eq, mem_triTile_up]; dsimp only
        refine ⟨by rw [hx_c'2]; nlinarith only [hh, ha2, ha3, hs1'],
          by rw [hx_c'1, hx_c'2]; nlinarith only [hh, ha1, ha2, hs2'],
          by rw [hx_c'1, hx_c'2]; nlinarith only [hh, ha1, ha3, hs3'], ?_, ?_⟩ <;> intro h <;>
          have hsnd := congrArg Prod.snd h <;> rw [hx_c'2] at hsnd <;>
          nlinarith only [hh, ha2, ha3, hs1', hsnd]
      · rcases hy_bounds.2 rfl with ⟨ha1, ha2, ha3⟩
        rcases hb11 (by simp) rfl with ⟨hs1, hs2, hs3⟩
        have hs1' : (s.2 : ℝ) ≤ 3 := by exact_mod_cast hs1
        have hs2' : (-6 : ℝ) ≤ s.2 + 3 * s.1 := by exact_mod_cast hs2
        have hs3' : (-6 : ℝ) ≤ s.2 - 3 * s.1 := by exact_mod_cast hs3
        have hidx'_eq : idx' = (.down, idx'.2.1, idx'.2.2) :=
          Prod.ext (hidx'_kind.trans finToTriKind_one) rfl
        rw [hidx'_eq] at hx_c'1 hx_c'2
        rw [hidx'_eq, mem_triTile_down_eq_interior, mem_triInterior_down]; dsimp only
        rw [hx_c'1, hx_c'2]
        exact ⟨by nlinarith only [hh, ha1, hs1'],
          by nlinarith only [hh, ha2, hs2'],
          by nlinarith only [hh, ha3, hs3']⟩
    have hloc : locateTri x = idx' := (eq_locateTri_of_mem_triTile hx_mem_idx').symm
    rw [triMap_def, tileCenter2D_def, hloc]
    rw [hx_eq, hloc]
    ext <;> rw [dilateFrom_def] <;> ring

/-- Two-component discrete convolution Perron–Frobenius operator `(E * ρ)_k(x)` for `Λ = 4`
(`Nizheq:5`, equation `(6)`), convolving component densities `ρ : Fin 2 → ℝ × ℝ → ℝ` with
the `2 × 2` Dirac kernel matrix `diracKernelTri`. -/
noncomputable def perronFrobeniusTri4 (ρ : Fin 2 → ℝ × ℝ → ℝ) (k : Fin 2) (x : ℝ × ℝ) : ℝ :=
  ∑ j : Fin 2, ∫ z, ρ j (x.1 - z.1, x.2 - z.2) ∂diracKernelTri k j

/-- Explicit finite-sum form of `perronFrobeniusTri4` (`Nizheq:5`). -/
theorem perronFrobeniusTri4_eq_sum (ρ : Fin 2 → ℝ × ℝ → ℝ) (k : Fin 2) (x : ℝ × ℝ) :
    perronFrobeniusTri4 ρ k x =
      (1 / 16 : ℝ) * ∑ j : Fin 2,
        ((triShifts k j).map fun s ↦
          ρ j (x.1 - (shiftVec s).1, x.2 - (shiftVec s).2)).sum := by
  dsimp [perronFrobeniusTri4]
  simp only [integral_diracKernelTri, smul_eq_mul, ← Finset.mul_sum]

/-- Two-component piecewise-constant cell density `ρ = (ρ⁽¹⁾, ρ⁽²⁾)` induced by tile-level
values `α : TriIndex → ℝ`, supported on upward (`0`) and downward (`1`) triangles. -/
noncomputable def triCellDensity (α : TriIndex → ℝ) (k : Fin 2) (x : ℝ × ℝ) : ℝ :=
  if (locateTri x).1 = finToTriKind k then α (locateTri x) else 0

theorem triCellDensity_def (α : TriIndex → ℝ) (k : Fin 2) (x : ℝ × ℝ) :
    triCellDensity α k x =
      if (locateTri x).1 = finToTriKind k then α (locateTri x) else 0 := by
  dsimp [triCellDensity]

/-- Action of `perronFrobeniusTri4` at a tile center `triCenter idx`: averages the cell values
`α` over the exact 16 preimage tiles under `triMap 4` (`10` upward and `6` downward). -/
theorem perronFrobeniusTri4_triCellDensity (α : TriIndex → ℝ) (idx : TriIndex) :
    perronFrobeniusTri4 (triCellDensity α) (triKindToFin idx.1) (triCenter idx) =
      (1 / 16 : ℝ) * ∑ j : Fin 2,
        ((triShifts (triKindToFin idx.1) j).map fun s ↦
          α (locateTri ((triCenter idx).1 - (shiftVec s).1,
            (triCenter idx).2 - (shiftVec s).2))).sum := by
  rw [perronFrobeniusTri4_eq_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  refine List.map_congr_left fun s hs ↦ ?_
  obtain ⟨idx', hkind', hc'⟩ := exists_center_of_shift hs
  have hloc : locateTri ((triCenter idx).1 - (shiftVec s).1,
      (triCenter idx).2 - (shiftVec s).2) = idx' := by rw [← hc', locateTri_triCenter]
  dsimp [triCellDensity]; rw [hloc, hkind']; simp

/-- Stationary uniform density invariance: if `ρ` takes the same constant value `c₀` on both
triangle types, then `perronFrobeniusTri4 ρ k x = c₀`. -/
theorem perronFrobeniusTri4_const (c₀ : ℝ) (k : Fin 2) (x : ℝ × ℝ) :
    perronFrobeniusTri4 (fun _ _ ↦ c₀) k x = c₀ := by
  rw [perronFrobeniusTri4_eq_sum]
  fin_cases k <;>
    simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, triShifts_zero_zero,
      triShifts_zero_one, triShifts_one_zero, triShifts_one_one, shifts11, shifts12, shifts21,
      shifts22, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    ring

/-- Counterexample refuting spatial invariance of the literal Dirac convolution `(E * ρ)₁` in
`Nizheq:5` (`main.tex:179–186`): for `α` equal to `0` on `.up` tiles and `1` on `.down` tiles,
both `triCenter (.up, 0, 0)` and `(0, (5 / 2) * triThirdHeight)` lie in `triInterior (.up, 0, 0)`,
yet `perronFrobeniusTri4 (triCellDensity α) 0` takes values `3 / 8` and `0` respectively. -/
theorem perronFrobeniusTri4_not_const_on_triInterior :
    let α : TriIndex → ℝ := fun idx ↦ match idx.1 with | .up => 0 | .down => 1
    let y₀ := triCenter (.up, 0, 0)
    let y₁ : ℝ × ℝ := (0, (5 / 2 : ℝ) * triThirdHeight)
    y₀ ∈ triInterior (.up, 0, 0) ∧
    y₁ ∈ triInterior (.up, 0, 0) ∧
    perronFrobeniusTri4 (triCellDensity α) 0 y₀ = 3 / 8 ∧
    perronFrobeniusTri4 (triCellDensity α) 0 y₁ = 0 ∧
    perronFrobeniusTri4 (triCellDensity α) 0 y₀ ≠
      perronFrobeniusTri4 (triCellDensity α) 0 y₁ := by
  intro α y₀ y₁
  have hh := triThirdHeight_pos
  have hy₀_in : y₀ ∈ triInterior (.up, 0, 0) := triCenter_mem_triInterior (.up, 0, 0)
  have hy₁_in : y₁ ∈ triInterior (.up, 0, 0) := by
    rw [mem_triInterior_up]
    have hc : triCenter (.up, 0, 0) = (0, triThirdHeight) := by
      simp [triCenter_up, triCenterUp_def]
    rw [hc]; dsimp only [y₁]; refine ⟨by linarith, by linarith, by linarith⟩
  have hval0 : perronFrobeniusTri4 (triCellDensity α) 0 y₀ = 3 / 8 := by
    have hctr := perronFrobeniusTri4_triCellDensity α (.up, 0, 0)
    simp only [triKindToFin_up] at hctr
    rw [hctr, Fin.sum_univ_two, triShifts_zero_zero, triShifts_zero_one]
    have hmap0 : ∀ s ∈ shifts11,
        α (locateTri (y₀.1 - (shiftVec s).1, y₀.2 - (shiftVec s).2)) = 0 := fun s hs ↦ by
      obtain ⟨idx', hkind, hc'⟩ := exists_center_of_shift (idx := (.up, 0, 0)) (j := 0)
        (by simpa [triKindToFin_up] using hs)
      rw [show locateTri (y₀.1 - (shiftVec s).1, y₀.2 - (shiftVec s).2) = idx' by
        rw [← hc', locateTri_triCenter]]
      dsimp [α]; rw [hkind, finToTriKind_zero]
    have hmap1 : ∀ s ∈ shifts12,
        α (locateTri (y₀.1 - (shiftVec s).1, y₀.2 - (shiftVec s).2)) = 1 := fun s hs ↦ by
      obtain ⟨idx', hkind, hc'⟩ := exists_center_of_shift (idx := (.up, 0, 0)) (j := 1)
        (by simpa [triKindToFin_up] using hs)
      rw [show locateTri (y₀.1 - (shiftVec s).1, y₀.2 - (shiftVec s).2) = idx' by
        rw [← hc', locateTri_triCenter]]
      dsimp [α]; rw [hkind, finToTriKind_one]
    rw [List.map_congr_left hmap0, List.map_congr_left hmap1]
    simp only [shifts11, shifts12, shifts21, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num
  have hval1 : perronFrobeniusTri4 (triCellDensity α) 0 y₁ = 0 := by
    rw [perronFrobeniusTri4_eq_sum, Fin.sum_univ_two, triShifts_zero_zero, triShifts_zero_one]
    have hup_mem : ∀ (p q : ℤ) (z : ℝ × ℝ),
        z.1 = (p : ℝ) →
        z.2 = ((if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ) - 1 / 2) * triThirdHeight →
        locateTri z = (.up, p, q) := by
      intro p q z hz1 hz2
      symm; refine eq_locateTri_of_mem_triTile ?_
      rw [mem_triTile_up]; dsimp only
      have hc1 : (triCenter (.up, p, q)).1 = (p : ℝ) := by
        simp [triCenter_up, triCenterUp_fst]
      have hc2 : (triCenter (.up, p, q)).2 =
          ((if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ)) * triThirdHeight := by
        simp only [triCenter_up, triCenterUp_snd]; split_ifs <;> ring
      rw [hc1, hc2, hz1, hz2]
      have hsub : z.1 - (p : ℝ) = 0 := by rw [hz1, sub_self]
      have hy_sub : ((if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ) - 1 / 2) * triThirdHeight -
          ((if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ)) * triThirdHeight =
          (-1 / 2 : ℝ) * triThirdHeight := by ring
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> intro heq <;>
        have hsnd := congrArg Prod.snd heq <;> linarith
    have hs0 : ∀ s ∈ shifts11,
        triCellDensity α 0 (y₁.1 - (shiftVec s).1, y₁.2 - (shiftVec s).2) = 0 := fun s _ ↦ by
      dsimp [triCellDensity, α]
      split_ifs with h
      · rw [h, finToTriKind_zero]
      · rfl
    have hloc12 : ∀ s ∈ shifts12,
        (locateTri (y₁.1 - (shiftVec s).1, y₁.2 - (shiftVec s).2)).1 = .up := by
      intro s hs
      simp only [shifts12, shifts21, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hup_mem 2 0 _ (by simp [y₁, shiftVec]) (by simp [y₁, shiftVec, even_two]; ring)]
      · rw [hup_mem 0 0 _ (by simp [y₁, shiftVec]) (by simp [y₁, shiftVec]; ring)]
      · rw [hup_mem (-2) 0 _ (by simp [y₁, shiftVec])
          (by simp [y₁, shiftVec, show Even (-2 : ℤ) from ⟨-1, rfl⟩]; ring)]
      · rw [hup_mem 1 1 _ (by simp [y₁, shiftVec]) (by simp [y₁, shiftVec]; ring)]
      · rw [hup_mem (-1) 1 _ (by simp [y₁, shiftVec]) (by simp [y₁, shiftVec]; ring)]
      · rw [hup_mem 0 1 _ (by simp [y₁, shiftVec]) (by simp [y₁, shiftVec]; ring)]
    have hs1 : ∀ s ∈ shifts12,
        triCellDensity α 1 (y₁.1 - (shiftVec s).1, y₁.2 - (shiftVec s).2) = 0 := fun s hs ↦ by
      dsimp [triCellDensity]; rw [hloc12 s hs]; simp [finToTriKind_one]
    rw [List.map_congr_left hs0, List.map_congr_left hs1]
    simp only [shifts11, shifts12, shifts21, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num
  exact ⟨hy₀_in, hy₁_in, hval0, hval1, by rw [hval0, hval1]; norm_num⟩

end Papers.arxiv_2501_00182
