module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Jeneva Clark, "Grationality, With a
   Spoon", arXiv:2508.08267 (v1), https://arxiv.org/abs/2508.08267. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08267.Carpets
public import Papers.arxiv_2508_08267.NicePolygon

/-!
# Non-Grationality of `3`, `5`, and `6` via Carpet Overlap and Dissection Descent

Formalization of Example 2 (`\label{ex: 3}`, `3` is not grational via `carpets_theorem`),
Example 3 (`\label{ex: 5}`, `5` is not grational via regular-pentagon diagonal proportions and
dissection), and the hexagonal non-grationality analysis (`n = 6`, Subsection 2.5, including the
Case-1 divisibility note at `article-template.tex:339` and the sharp `√3`-rescaled descent) from
L. Jeneva Clark, *Grationality, With a Spoon* (`arXiv:2508.08267v1`).

## Main declarations

* `Papers.«arxiv-2508.08267».three_descent_step`, `not_isGrational_three`: equilateral-triangle
  carpet overlap descent (`a' = 2a - 3b`, `b' = 2b - a`) derived from `carpets_theorem`.
* `Papers.«arxiv-2508.08267».pentagonDiagonal`, `pentagonDiagonal_def`,
  `dist_nicePolygon_five_zero_two`, `pentagonDiagonal_golden_ratio`,
  `sq_eq_five_mul_sq_of_pentagonDiagonal_eq`, `pentagonDiagonal_eq_half_sum`,
  `pentagon_small_diagonal_eq`, `pentagon_small_side_eq`, `pentagon_small_side_of_proportion`,
  `five_descent_step`, `not_isGrational_five`: pentagon diagonal proportion, `a² = 5 b²`,
  dissection side identity `(3b² - ab)/(a + b) = a - 2b`, and descent
  (`a' = 5b - 2a`, `b' = a - 2b`).
* `Papers.«arxiv-2508.08267».dist_nicePolygon_six_zero_two`, `dist_nicePolygon_six_zero_three`,
  `hexagon_shortDiagonal_not_int_mul_three_side`, `hexagon_longDiagonal_not_int_mul_three_side`,
  `hexagon_unit_diagonals_not_int_mul_three`, `six_descent_step`, `not_isGrational_six`: exact
  short (`s√3`) and long (`2s`) hexagon diagonals, refutations of `3b`-divisibility
  (`article-template.tex:339`), unit-hexagon witness, and sharp descent (`a' = 3(a - 2b)`,
  `b' = 3b - a`).

## Source correspondence

* Subsection 2.5 (`\label{ex: 3}`, Figures 8–12): `three_descent_step`, `not_isGrational_three`.
* Subsection 2.5 (`\label{ex: 5}`, Figures 14–26): `pentagonDiagonal`, `pentagonDiagonal_def`,
  `dist_nicePolygon_five_zero_two`, `pentagonDiagonal_golden_ratio`,
  `sq_eq_five_mul_sq_of_pentagonDiagonal_eq`, `pentagonDiagonal_eq_half_sum`,
  `pentagon_small_diagonal_eq`, `pentagon_small_side_eq`, `pentagon_small_side_of_proportion`,
  `five_descent_step`, `not_isGrational_five`.
* Subsection 2.5 (`n = 6` discussion, Figures 34–41, 49): `dist_nicePolygon_six_zero_two`,
  `dist_nicePolygon_six_zero_three`, `hexagon_shortDiagonal_not_int_mul_three_side`,
  `hexagon_longDiagonal_not_int_mul_three_side`, `hexagon_unit_diagonals_not_int_mul_three`,
  `six_descent_step`, `not_isGrational_six`.

## Formalization Notes

* Subsection 2.5 (`article-template.tex:339`, `arXiv:2508.08267v1`): in the `n = 6` rhombus
  dissection (Figure 49), after finding the rearranged hexagon's side length `(d / (3b))(3b - a)`,
  the prose claims: *"The proof then required showing `d` to be divisible by `3b` via hexagonal
  tiling and similar triangles."* For any nice `6`-gon of side `b ≥ 1`, the short diagonal is
  `d = b√3` (`d / (3b) = 1 / √3 ∉ ℤ`) and the long diagonal is `2b` (`2b / (3b) = 2 / 3 ∉ ℤ`), so
  neither diagonal is an integer multiple of `3b` (`hexagon_shortDiagonal_not_int_mul_three_side`,
  `hexagon_longDiagonal_not_int_mul_three_side`, `hexagon_unit_diagonals_not_int_mul_three`).
  Rescaling both `(d / (3b))(3b - a) = (3b - a) / √3` and the central uncarpeted hexagon side
  `√3 (a - 2b) = 3(a - 2b) / √3` by `√3` yields positive integers `a' = 3(a - 2b)` and
  `b' = 3b - a` with `(a')² = 6 (b')²` (`six_descent_step`), proving `not_isGrational_six`.
-/

public section

namespace Papers.arxiv_2508_08267

open MeasureTheory Set
open scoped Real EuclideanGeometry Pointwise

private lemma norm_polar_sub_sq (r α β : ℝ) :
    ‖((r * Real.cos α) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin α) • EuclideanSpace.basisFun (Fin 2) ℝ 1) -
      ((r * Real.cos β) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin β) • EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ ^ 2 =
      r ^ 2 * (2 - 2 * Real.cos (β - α)) := by
  rw [show ((r * Real.cos α) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin α) • EuclideanSpace.basisFun (Fin 2) ℝ 1) -
      ((r * Real.cos β) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin β) • EuclideanSpace.basisFun (Fin 2) ℝ 1) =
    (r * (Real.cos α - Real.cos β)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (r * (Real.sin α - Real.sin β)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 by module,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    smul_eq_mul, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
    zero_add]
  nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β, Real.cos_sub β α, sq_nonneg r]

section CaseThree

private def stdSimplex2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

private noncomputable def sim2 (c₀ c₁ r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (!₂[c₀, c₁] : EuclideanSpace ℝ (Fin 2)) +ᵥ r • stdSimplex2

private lemma mem_sim2_pos (c₀ c₁ : ℝ) {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sim2 c₀ c₁ r ↔ c₀ ≤ p 0 ∧ c₁ ≤ p 1 ∧ p 0 + p 1 ≤ c₀ + c₁ + r := by
  rw [sim2, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [stdSimplex2, mem_ofPred_eq, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, inv_mul_eq_div]
  rw [le_div_iff₀ hr, zero_mul, sub_nonneg, le_div_iff₀ hr, zero_mul, sub_nonneg, ← add_div,
    div_le_one hr]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩⟩

private lemma mem_sim2_neg (c₀ c₁ : ℝ) {s : ℝ} (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sim2 c₀ c₁ (-s) ↔ p 0 ≤ c₀ ∧ p 1 ≤ c₁ ∧ c₀ + c₁ - s ≤ p 0 + p 1 := by
  rw [sim2, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    Set.mem_smul_set_iff_inv_smul_mem₀ (neg_ne_zero.mpr hs.ne')]
  simp only [stdSimplex2, mem_ofPred_eq, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, inv_neg, neg_mul, inv_mul_eq_div]
  rw [show -((p 0 - c₀) / s) = (c₀ - p 0) / s by ring,
    show -((p 1 - c₁) / s) = (c₁ - p 1) / s by ring,
    le_div_iff₀ hs, zero_mul, sub_nonneg, le_div_iff₀ hs, zero_mul, sub_nonneg,
    ← add_div, div_le_one hs]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩⟩

private lemma measurableSet_sim2_pos (c₀ c₁ : ℝ) {r : ℝ} (hr : 0 < r) :
    MeasurableSet (sim2 c₀ c₁ r) := by
  rw [show sim2 c₀ c₁ r =
      {p : EuclideanSpace ℝ (Fin 2) | c₀ ≤ p 0 ∧ c₁ ≤ p 1 ∧ p 0 + p 1 ≤ c₀ + c₁ + r} from
    ext (mem_sim2_pos c₀ c₁ hr)]
  exact ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
        continuous_const))).measurableSet

private lemma measurableSet_stdSimplex2 : MeasurableSet stdSimplex2 := by
  have h := measurableSet_sim2_pos 0 0 one_pos
  have hz : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  rwa [sim2, one_smul, hz, zero_vadd] at h

private lemma volume_line_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
  have hv : v ≠ 0 := fun h ↦ by
    rcases hab with ha | hb
    · exact ha (by simpa [v] using congrArg (fun x ↦ x 0) h)
    · exact hb (by simpa [v] using congrArg (fun x ↦ x 1) h)
  have hset : {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} =
      {p : EuclideanSpace ℝ (Fin 2) | inner ℝ v p = c} := by
    ext p
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    rfl
  rw [hset]
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {p | inner ℝ v p = c}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_right, inner_sub_right,
          inner_smul_right] at hp₁ hp₂ hp₃ ⊢
        linear_combination r * (hp₁ - hp₂) + hp₃ }
  have hne : S ≠ ⊤ := by
    intro htop
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hmem : ((c / ‖v‖ ^ 2 + 1) • v) ∈ S := htop.symm ▸ Set.mem_univ _
    change inner ℝ v ((c / ‖v‖ ^ 2 + 1) • v) = c at hmem
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_add_one hv2,
      div_mul_cancel₀ _ hv2] at hmem
    exact hv2 (by linarith)
  exact Measure.addHaar_affineSubspace volume S hne

private lemma volume_stdSimplex2_eq :
    volume stdSimplex2 ≠ ⊤ ∧ volume.real stdSimplex2 = 1 / 2 := by
  have hS₂_meas : MeasurableSet (sim2 1 1 (-1)) := by
    rw [show sim2 1 1 (-1) =
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 1 ∧ p 1 ≤ 1 ∧ 1 ≤ p 0 + p 1} from
      ext fun p ↦ by simpa using mem_sim2_neg 1 1 one_pos p]
    exact ((isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        (isClosed_le continuous_const
          ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))))).measurableSet
  let sq : Set (EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.ofLp) ⁻¹' Set.pi univ (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1)
  have hunion : stdSimplex2 ∪ sim2 1 1 (-1) = sq := by
    ext p
    rw [mem_union, mem_sim2_neg 1 1 one_pos]
    simp only [stdSimplex2, sq, mem_preimage, mem_pi, mem_univ, true_implies, Fin.forall_fin_two,
      mem_Icc, mem_ofPred_eq]
    constructor
    · rintro (⟨h0, h1, hsum⟩ | ⟨h0, h1, hsum⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0, h01⟩, ⟨h1, h11⟩⟩
      rcases le_total (p 0 + p 1) 1 with hsum | hsum
      · exact Or.inl ⟨h0, h1, hsum⟩
      · exact Or.inr ⟨h01, h11, by linarith⟩
  have hinter_null : volume (stdSimplex2 ∩ sim2 1 1 (-1)) = 0 := by
    refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_)
      (volume_line_eq_zero 1 1 1 (Or.inl one_ne_zero))
    rw [stdSimplex2, mem_ofPred_eq] at hp1
    rw [mem_sim2_neg 1 1 one_pos] at hp2
    simp only [mem_ofPred_eq, one_mul]
    linarith [hp1.2.2, hp2.2.2]
  have hsq_vol : volume sq = 1 := by
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
      Measure.pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Icc]
  have hS₂_vol : volume (sim2 1 1 (-1)) = volume stdSimplex2 := by
    simp only [sim2, measure_vadd, Measure.addHaar_smul, finrank_euclideanSpace_fin]; norm_num
  have hfin : volume stdSimplex2 ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hsq_vol]; exact ENNReal.one_ne_top)
      (measure_mono (hunion ▸ subset_union_left))
  have hadd := measure_union_add_inter (μ := volume) stdSimplex2 hS₂_meas
  rw [hunion, hsq_vol, hinter_null, add_zero, hS₂_vol] at hadd
  have hreal_add : volume.real stdSimplex2 + volume.real stdSimplex2 = 1 := by
    rw [measureReal_def, ← ENNReal.toReal_add hfin hfin, ← hadd, ENNReal.toReal_one]
  exact ⟨hfin, by linarith⟩

private lemma volume_real_sim2 (c₀ c₁ r : ℝ) : volume.real (sim2 c₀ c₁ r) = r ^ 2 / 2 := by
  rw [sim2, measureReal_def, measure_vadd, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def,
    volume_stdSimplex2_eq.2, abs_of_nonneg (sq_nonneg r)]
  ring

private lemma volume_sim2_ne_top (c₀ c₁ r : ℝ) : volume (sim2 c₀ c₁ r) ≠ ⊤ := by
  rw [sim2, measure_vadd, Measure.addHaar_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_stdSimplex2_eq.1

private lemma exists_pair_of_card_filter_fin3_eq_two (P : Fin 3 → Prop) [DecidablePred P]
    (hcard : (Finset.univ.filter P).card = 2) :
    (P 0 ∧ P 1) ∨ (P 0 ∧ P 2) ∨ (P 1 ∧ P 2) := by
  by_contra h
  have hle : (Finset.univ.filter P).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      fin_cases a <;> fin_cases b <;> tauto
  omega

private lemma carpets_simplex2_identity (ρ : ℝ) (hρ_half : 1 / 2 < ρ)
    (hρ_two_thirds : ρ < 2 / 3) (hρ_sq : 3 * ρ ^ 2 = 1) :
    3 * ((2 * ρ - 1) ^ 2 / 2) = (2 - 3 * ρ) ^ 2 / 2 := by
  classical
  have hρ_pos : 0 < ρ := by linarith
  have h2ρ1_pos : 0 < 2 * ρ - 1 := by linarith
  have h23ρ_pos : 0 < 2 - 3 * ρ := by linarith
  let C : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![sim2 (1 - ρ) 0 ρ, sim2 0 (1 - ρ) ρ, sim2 0 0 ρ]
  have hC_meas : ∀ i : Fin 3, MeasurableSet (C i) := fun i ↦ by
    fin_cases i
    · exact measurableSet_sim2_pos (1 - ρ) 0 hρ_pos
    · exact measurableSet_sim2_pos 0 (1 - ρ) hρ_pos
    · exact measurableSet_sim2_pos 0 0 hρ_pos
  have hCR : ∀ i : Fin 3, C i ⊆ stdSimplex2 := fun i p hp ↦ by
    fin_cases i <;> dsimp [C] at hp <;> rw [mem_sim2_pos _ _ hρ_pos] at hp
    · exact ⟨by linarith [hp.1], hp.2.1, by linarith [hp.2.2]⟩
    · exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
  have harea : ∑ i : Fin 3, volume.real (C i) = volume.real stdSimplex2 := by
    rw [Fin.sum_univ_three]
    dsimp [C]
    rw [volume_real_sim2, volume_real_sim2, volume_real_sim2, volume_stdSimplex2_eq.2]
    linarith [hρ_sq]
  have htriple : ∀ p, ¬ (p ∈ C 0 ∧ p ∈ C 1 ∧ p ∈ C 2) := by
    rintro p ⟨hp0, hp1, hp2⟩
    dsimp [C] at hp0 hp1 hp2
    rw [mem_sim2_pos _ _ hρ_pos] at hp0 hp1 hp2
    linarith [hp0.1, hp1.2.1, hp2.2.2]
  have hatmost2_all : ∀ p, carpetLayerCount C p ≤ 2 := by
    intro p
    by_contra hgt
    have hcard : (Finset.univ.filter fun i : Fin 3 ↦ p ∈ C i).card = 3 := by
      have hle : (Finset.univ.filter fun i : Fin 3 ↦ p ∈ C i).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans (by simp)
      rw [carpetLayerCount_def] at hgt; omega
    have huniv : Finset.univ.filter (fun i : Fin 3 ↦ p ∈ C i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hm : ∀ i : Fin 3, p ∈ C i := fun i ↦ by
      have hi : i ∈ Finset.univ.filter (fun j : Fin 3 ↦ p ∈ C j) := by
        rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    exact htriple p ⟨hm 0, hm 1, hm 2⟩
  have hcarpets := carpets_theorem volume measurableSet_stdSimplex2
    volume_stdSimplex2_eq.1 hC_meas hCR harea
    (Filter.Eventually.of_forall fun p _ ↦ hatmost2_all p)
  have h01 : C 0 ∩ C 1 = sim2 (1 - ρ) (1 - ρ) (2 * ρ - 1) := by
    ext p; dsimp [C]; rw [mem_inter_iff, mem_sim2_pos _ _ hρ_pos, mem_sim2_pos _ _ hρ_pos,
      mem_sim2_pos _ _ h2ρ1_pos]
    exact ⟨fun ⟨⟨a, _, c⟩, ⟨_, b, _⟩⟩ ↦ ⟨a, b, by linarith⟩,
      fun ⟨a, b, c⟩ ↦ ⟨⟨a, by linarith, by linarith⟩, ⟨by linarith, b, by linarith⟩⟩⟩
  have h02 : C 0 ∩ C 2 = sim2 (1 - ρ) 0 (2 * ρ - 1) := by
    ext p; dsimp [C]; rw [mem_inter_iff, mem_sim2_pos _ _ hρ_pos, mem_sim2_pos _ _ hρ_pos,
      mem_sim2_pos _ _ h2ρ1_pos]
    exact ⟨fun ⟨⟨a, b, _⟩, ⟨_, _, c⟩⟩ ↦ ⟨a, b, by linarith⟩,
      fun ⟨a, b, c⟩ ↦ ⟨⟨a, b, by linarith⟩, ⟨by linarith, b, by linarith⟩⟩⟩
  have h12 : C 1 ∩ C 2 = sim2 0 (1 - ρ) (2 * ρ - 1) := by
    ext p; dsimp [C]; rw [mem_inter_iff, mem_sim2_pos _ _ hρ_pos, mem_sim2_pos _ _ hρ_pos,
      mem_sim2_pos _ _ h2ρ1_pos]
    exact ⟨fun ⟨⟨a, b, _⟩, ⟨_, _, c⟩⟩ ↦ ⟨a, b, by linarith⟩,
      fun ⟨a, b, c⟩ ↦ ⟨⟨a, b, by linarith⟩, ⟨a, by linarith, by linarith⟩⟩⟩
  have hdoubly_eq :
      doublyCarpetedRegion stdSimplex2 C = (C 0 ∩ C 1) ∪ (C 0 ∩ C 2) ∪ (C 1 ∩ C 2) := by
    ext p
    simp only [doublyCarpetedRegion_def, mem_sep_iff, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨_, hcard⟩
      rw [carpetLayerCount_def] at hcard
      rcases exists_pair_of_card_filter_fin3_eq_two (fun i ↦ p ∈ C i) hcard with
        ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨h0, h1⟩)
      · exact Or.inl (Or.inr ⟨h0, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
    · have hpair : ∀ {i j : Fin 3}, i ≠ j → p ∈ C i → p ∈ C j →
          p ∈ stdSimplex2 ∧ carpetLayerCount C p = 2 := by
        intro i j hij hpi hpj
        have h2 : 1 < (Finset.univ.filter (fun k : Fin 3 ↦ p ∈ C k)).card :=
          Finset.one_lt_card.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩,
             j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩, hij⟩
        have hle := hatmost2_all p
        rw [carpetLayerCount_def] at hle ⊢
        exact ⟨hCR i hpi, by omega⟩
      rintro ((⟨h0, h1⟩ | ⟨h0, h2⟩) | ⟨h1, h2⟩)
      · exact hpair (by decide) h0 h1
      · exact hpair (by decide) h0 h2
      · exact hpair (by decide) h1 h2
  have hdisj01_02 : Disjoint (C 0 ∩ C 1) (C 0 ∩ C 2) :=
    Set.disjoint_left.mpr fun p ⟨h0, h1⟩ ⟨_, h2⟩ ↦ htriple p ⟨h0, h1, h2⟩
  have hdisj012_12 : Disjoint ((C 0 ∩ C 1) ∪ (C 0 ∩ C 2)) (C 1 ∩ C 2) :=
    Set.disjoint_left.mpr fun p hp ⟨h1, h2⟩ ↦ by
      rcases hp with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact htriple p ⟨h0, h1, h2⟩
  have hdoubly_area :
      volume.real (doublyCarpetedRegion stdSimplex2 C) = 3 * ((2 * ρ - 1) ^ 2 / 2) := by
    rw [hdoubly_eq,
      measureReal_union hdisj012_12 ((hC_meas 1).inter (hC_meas 2))
        (measure_union_ne_top (h01 ▸ volume_sim2_ne_top _ _ _) (h02 ▸ volume_sim2_ne_top _ _ _))
        (h12 ▸ volume_sim2_ne_top _ _ _),
      measureReal_union hdisj01_02 ((hC_meas 0).inter (hC_meas 2))
        (h01 ▸ volume_sim2_ne_top _ _ _) (h02 ▸ volume_sim2_ne_top _ _ _),
      h01, h02, h12, volume_real_sim2, volume_real_sim2, volume_real_sim2]
    ring
  let bdLines : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | 1 * p 0 + 0 * p 1 = 1 - ρ} ∪ {p | 0 * p 0 + 1 * p 1 = 1 - ρ} ∪
      {p | 1 * p 0 + 1 * p 1 = ρ}
  have hbd_null : volume bdLines = 0 :=
    measure_union_null
      (measure_union_null (volume_line_eq_zero 1 0 (1 - ρ) (Or.inl one_ne_zero))
        (volume_line_eq_zero 0 1 (1 - ρ) (Or.inr one_ne_zero)))
      (volume_line_eq_zero 1 1 ρ (Or.inl one_ne_zero))
  have huncarp_eq :
      uncarpetedRegion stdSimplex2 C = sim2 (1 - ρ) (1 - ρ) (-(2 - 3 * ρ)) \ bdLines := by
    ext p
    rw [uncarpetedRegion_def, mem_sdiff, mem_sdiff, mem_sim2_neg (1 - ρ) (1 - ρ) h23ρ_pos]
    simp only [mem_iUnion, bdLines, mem_union, mem_ofPred_eq, stdSimplex2, one_mul, zero_mul,
      add_zero, zero_add]
    constructor
    · rintro ⟨hpS, hnot⟩
      have h0 : p 0 < 1 - ρ := lt_of_not_ge fun h ↦
        hnot ⟨0, (mem_sim2_pos _ _ hρ_pos p).mpr ⟨h, hpS.2.1, by linarith [hpS.2.2]⟩⟩
      have h1 : p 1 < 1 - ρ := lt_of_not_ge fun h ↦
        hnot ⟨1, (mem_sim2_pos _ _ hρ_pos p).mpr ⟨hpS.1, h, by linarith [hpS.2.2]⟩⟩
      have h2 : ρ < p 0 + p 1 := lt_of_not_ge fun h ↦
        hnot ⟨2, (mem_sim2_pos _ _ hρ_pos p).mpr ⟨hpS.1, hpS.2.1, by linarith⟩⟩
      exact ⟨⟨h0.le, h1.le, by linarith⟩, fun h ↦ by rcases h with (h | h) | h <;> linarith⟩
    · rintro ⟨⟨h0, h1, h2⟩, hne⟩
      refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i <;> dsimp [C] at hi <;> rw [mem_sim2_pos _ _ hρ_pos] at hi
      · exact hne (Or.inl (Or.inl (le_antisymm h0 hi.1)))
      · exact hne (Or.inl (Or.inr (le_antisymm h1 hi.2.1)))
      · exact hne (Or.inr (le_antisymm (by linarith [hi.2.2]) (by linarith)))
  have huncarp_area : volume.real (uncarpetedRegion stdSimplex2 C) = (2 - 3 * ρ) ^ 2 / 2 := by
    rw [measureReal_def, huncarp_eq, measure_sdiff_null hbd_null, ← measureReal_def,
      volume_real_sim2]
    ring
  rw [hdoubly_area, huncarp_area] at hcarpets
  exact hcarpets

/-- **Equilateral Triangle Carpet Descent** (`\label{ex: 3}`): overlaying three nice `3`-gons of
side `b` in the corners of a nice `3`-gon of side `a` (`a² = 3 b²`) yields `3b < 2a < 4b` and,
via `carpets_theorem`, three doubly carpeted equilateral triangles of side `b' = 2b - a` and one
uncarpeted equilateral triangle of side `a' = 2a - 3b` with `Area(P_{a'}) = 3 * Area(P_{b'})`. -/
theorem three_descent_step {a b : ℕ} (hb : 1 ≤ b)
    (heq : a ^ 2 = 3 * b ^ 2) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ a' < a ∧ b' < b ∧
      a' = 2 * a - 3 * b ∧ b' = 2 * b - a ∧
      volume.real ((nicePolygon 3 a' 0 0).hull ℝ) =
        3 * volume.real ((nicePolygon 3 b' 0 0).hull ℝ) ∧
      a' ^ 2 = 3 * b' ^ 2 := by
  have hba : b < a := by nlinarith
  have ha2b : a < 2 * b := by nlinarith
  have h3b2a : 3 * b < 2 * a := by nlinarith
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  set ρ : ℝ := (b : ℝ) / a
  have hρ_half : 1 / 2 < ρ := (lt_div_iff₀ ha_pos).mpr
    (by linarith [show (a : ℝ) < 2 * (b : ℝ) from by exact_mod_cast ha2b])
  have hρ_two_thirds : ρ < 2 / 3 := (div_lt_iff₀ ha_pos).mpr
    (by linarith [show 3 * (b : ℝ) < 2 * (a : ℝ) from by exact_mod_cast h3b2a])
  have hρ_sq : 3 * ρ ^ 2 = 1 := by
    have heq_r : (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 := by exact_mod_cast heq
    dsimp [ρ]; field_simp [ha_pos.ne']; linarith
  have hreal_sq : (2 * (a : ℝ) - 3 * b) ^ 2 = 3 * (2 * (b : ℝ) - a) ^ 2 := by
    have hmul := congrArg (fun t ↦ 2 * (a : ℝ) ^ 2 * t)
      (carpets_simplex2_identity ρ hρ_half hρ_two_thirds hρ_sq)
    dsimp [ρ] at hmul
    have hlhs : 2 * (a : ℝ) ^ 2 * (3 * ((2 * ((b : ℝ) / a) - 1) ^ 2 / 2)) =
        3 * (2 * (b : ℝ) - a) ^ 2 := by field_simp [ha_pos.ne']
    have hrhs : 2 * (a : ℝ) ^ 2 * ((2 - 3 * ((b : ℝ) / a)) ^ 2 / 2) =
        (2 * (a : ℝ) - 3 * b) ^ 2 := by field_simp [ha_pos.ne']
    linarith
  let a' := 2 * a - 3 * b
  let b' := 2 * b - a
  have ha'_pos : 1 ≤ a' := by omega
  have hb'_pos : 1 ≤ b' := by omega
  have hquad'_r : (a' : ℝ) ^ 2 = 3 * (b' : ℝ) ^ 2 := by
    dsimp only [a', b']
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    exact hreal_sq
  have hquad' : a' ^ 2 = 3 * b' ^ 2 := by exact_mod_cast hquad'_r
  refine ⟨a', b', ha'_pos, hb'_pos, by omega, by omega, rfl, rfl, ?_, hquad'⟩
  rw [measureReal_hull_nicePolygon (by decide) ha'_pos 0 0,
    measureReal_hull_nicePolygon (by decide) hb'_pos 0 0]
  push_cast
  rw [hquad'_r]
  ring

/-- **Example 2** (`\label{ex: 3}`): `3` is not grational. -/
theorem not_isGrational_three : ¬ IsGrational 3 := by
  intro h
  obtain ⟨_, a, b, ha, hb, heq⟩ := (isGrational_iff_exists_side_ratio 3).mp h
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    obtain ⟨a', b', ha', hb', hlt, _, _, _, _, heq'⟩ := three_descent_step hb heq.symm
    exact ih a' hlt b' ha' hb' heq'.symm

end CaseThree

section CaseFive

/-- Diagonal length `b * (1 + √5) / 2` of a regular pentagon of side length `b`. -/
noncomputable def pentagonDiagonal (b : ℝ) : ℝ :=
  b * (1 + Real.sqrt 5) / 2

/-- Definitional unfolding of `pentagonDiagonal`. -/
theorem pentagonDiagonal_def (b : ℝ) :
    pentagonDiagonal b = b * (1 + Real.sqrt 5) / 2 := by
  unfold pentagonDiagonal
  rfl

/-- Diagonal length `dist (poly 0) (poly 2)` of `nicePolygon 5 s c θ₀` equals
`pentagonDiagonal s`. -/
theorem dist_nicePolygon_five_zero_two (s : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    dist (nicePolygon 5 s c θ₀ ⟨0, by decide⟩) (nicePolygon 5 s c θ₀ ⟨2, by decide⟩) =
      pentagonDiagonal s := by
  have hsin5 : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  set r : ℝ := (s : ℝ) / (2 * Real.sin (Real.pi / 5))
  have hv0 : nicePolygon 5 s c θ₀ ⟨0, by decide⟩ - c =
      (r * Real.cos θ₀) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin θ₀) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simp [nicePolygon_def, Polygon.regular_def, Polygon.regularOfBasis_apply, r, vadd_eq_add]
  have hv2 : nicePolygon 5 s c θ₀ ⟨2, by decide⟩ - c =
      (r * Real.cos (θ₀ + 4 * Real.pi / 5)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin (θ₀ + 4 * Real.pi / 5)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simp only [nicePolygon_def, Polygon.regular_def, Polygon.regularOfBasis_apply, r, vadd_eq_add,
      add_sub_cancel_right]
    congr 2 <;> congr 1 <;> ring_nf
  have hsq : dist (nicePolygon 5 s c θ₀ ⟨0, by decide⟩) (nicePolygon 5 s c θ₀ ⟨2, by decide⟩) ^ 2 =
      pentagonDiagonal s ^ 2 := by
    rw [dist_eq_norm,
      show nicePolygon 5 s c θ₀ ⟨0, by decide⟩ - nicePolygon 5 s c θ₀ ⟨2, by decide⟩ =
        (nicePolygon 5 s c θ₀ ⟨0, by decide⟩ - c) - (nicePolygon 5 s c θ₀ ⟨2, by decide⟩ - c) by
        abel,
      hv0, hv2, norm_polar_sub_sq,
      show θ₀ + 4 * Real.pi / 5 - θ₀ = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul,
      show 2 - 2 * (2 * Real.cos (2 * Real.pi / 5) ^ 2 - 1) =
        4 * Real.sin (2 * Real.pi / 5) ^ 2 by nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi / 5)],
      show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul,
      Real.cos_pi_div_five, pentagonDiagonal_def]
    dsimp [r]; field_simp [hsin5.ne']; ring
  exact (sq_eq_sq₀ dist_nonneg (by rw [pentagonDiagonal_def]; positivity)).mp hsq

/-- **Similar-Triangles Diagonal Proportion** (`\label{ex: 5}`): `d / b = b / (d - b)` for
`b > 0`. -/
theorem pentagonDiagonal_golden_ratio {b : ℝ} (hb : 0 < b) :
    pentagonDiagonal b / b = b / (pentagonDiagonal b - b) := by
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : 1 + Real.sqrt 5 - 2 ≠ 0 := by linarith
  rw [pentagonDiagonal_def]
  field_simp [hb.ne', hne]
  nlinarith

/-- **Quadratic Relation from Diagonal Identity** (`\label{ex: 5}`): if
`pentagonDiagonal b = (a + b) / 2` with `b > 0`, then `a² = 5 b²`. -/
theorem sq_eq_five_mul_sq_of_pentagonDiagonal_eq {a b : ℝ} (hb : 0 < b)
    (hd : pentagonDiagonal b = (a + b) / 2) : a ^ 2 = 5 * b ^ 2 := by
  have hgr := pentagonDiagonal_golden_ratio hb
  rw [hd] at hgr
  have hne : (a + b) / 2 - b ≠ 0 := by
    intro h0
    have hab : (a + b) / 2 = b := sub_eq_zero.mp h0
    rw [h0, div_zero, hab, div_self hb.ne'] at hgr
    exact one_ne_zero hgr
  rw [div_eq_div_iff hb.ne' hne] at hgr
  linarith

/-- **Extended-Side Diagonal Identity** (`\label{ex: 5}`): `pentagonDiagonal b = (a + b) / 2` when
`a, b > 0` and `a² = 5 b²`. -/
theorem pentagonDiagonal_eq_half_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a ^ 2 = 5 * b ^ 2) :
    pentagonDiagonal b = (a + b) / 2 := by
  have ha_eq : a = b * Real.sqrt 5 := by
    refine (sq_eq_sq₀ ha.le (by positivity)).mp ?_
    rw [heq, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [pentagonDiagonal_def, ha_eq]
  ring

/-- **Small Doubly-Carpeted Pentagon Diagonal** (`\label{ex: 5}`):
`pentagonDiagonal b - (a - b) = (3b - a) / 2` when `a, b > 0` and `a² = 5 b²`. -/
theorem pentagon_small_diagonal_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a ^ 2 = 5 * b ^ 2) :
    pentagonDiagonal b - (a - b) = (3 * b - a) / 2 := by
  rw [pentagonDiagonal_eq_half_sum ha hb heq]
  ring

/-- **Small Doubly-Carpeted Pentagon Side Length** (`\label{ex: 5}`):
`(3b² - ab) / (a + b) = a - 2b` when `a, b > 0` and `a² = 5 b²`. -/
theorem pentagon_small_side_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a ^ 2 = 5 * b ^ 2) :
    (3 * b ^ 2 - a * b) / (a + b) = a - 2 * b := by
  have hab_pos : 0 < a + b := by linarith
  have hasub_pos : 0 < a - b := by nlinarith
  have hdiff_ne : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  calc
    (3 * b ^ 2 - a * b) / (a + b)
      = ((3 * b ^ 2 - a * b) * (a - b)) / ((a + b) * (a - b)) := by
          field_simp [hab_pos.ne', hasub_pos.ne']
    _ = (b * (4 * a * b - 3 * b ^ 2 - a ^ 2)) / (a ^ 2 - b ^ 2) := by ring
    _ = (b * (4 * a * b - 8 * b ^ 2)) / (4 * b ^ 2) := by rw [heq]; ring
    _ = a - 2 * b := by field_simp [hb.ne']; ring

/-- **Small Doubly-Carpeted Pentagon Side via Similarity Proportion** (`\label{ex: 5}`):
`x / ((3b - a) / 2) = b / ((a + b) / 2)` implies `x = a - 2b` when `a, b > 0` and `a² = 5 b²`. -/
theorem pentagon_small_side_of_proportion {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a ^ 2 = 5 * b ^ 2)
    (hprop : x / ((3 * b - a) / 2) = b / ((a + b) / 2)) :
    x = a - 2 * b := by
  have hab_pos : 0 < a + b := by linarith
  have hab2_ne : (a + b) / 2 ≠ 0 := by positivity
  have h3ba2_ne : (3 * b - a) / 2 ≠ 0 := by
    have hlt : a < 3 * b := by nlinarith
    linarith
  rw [div_eq_div_iff h3ba2_ne hab2_ne] at hprop
  have hx : x = (3 * b ^ 2 - a * b) / (a + b) := by
    rw [eq_div_iff hab_pos.ne']; linarith
  rw [hx, pentagon_small_side_eq ha hb heq]

/-- **Regular Pentagon Carpet-and-Dissection Descent** (`\label{ex: 5}`): given `1 ≤ b` and
`a² = 5 b²`, `a' = 5b - 2a` and `b' = a - 2b` satisfy `1 ≤ a' < a`, `1 ≤ b' < b`,
`Area(P_{a'}) = 5 * Area(P_{b'})`, and `(a')² = 5 (b')²`. -/
theorem five_descent_step {a b : ℕ} (hb : 1 ≤ b)
    (heq : a ^ 2 = 5 * b ^ 2) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ a' < a ∧ b' < b ∧
      a' = 5 * b - 2 * a ∧ b' = a - 2 * b ∧
      volume.real ((nicePolygon 5 a' 0 0).hull ℝ) =
        5 * volume.real ((nicePolygon 5 b' 0 0).hull ℝ) ∧
      a' ^ 2 = 5 * b' ^ 2 := by
  have h2ba : 2 * b < a := by nlinarith
  have ha3b : a < 3 * b := by nlinarith
  have h2a5b : 2 * a < 5 * b := by nlinarith
  have h5b3a : 5 * b < 3 * a := by nlinarith
  let a' := 5 * b - 2 * a
  let b' := a - 2 * b
  have ha'_pos : 1 ≤ a' := by omega
  have hb'_pos : 1 ≤ b' := by omega
  have hquad' : a' ^ 2 = 5 * b' ^ 2 := by
    dsimp only [a', b']
    zify [show 2 * a ≤ 5 * b by omega, show 2 * b ≤ a by omega] at *
    nlinarith
  refine ⟨a', b', ha'_pos, hb'_pos, by omega, by omega, rfl, rfl, ?_, hquad'⟩
  rw [measureReal_hull_nicePolygon (by decide) ha'_pos 0 0,
    measureReal_hull_nicePolygon (by decide) hb'_pos 0 0]
  have hquad'_r : (a' : ℝ) ^ 2 = 5 * (b' : ℝ) ^ 2 := by exact_mod_cast hquad'
  push_cast
  rw [hquad'_r]
  ring

/-- **Example 3** (`\label{ex: 5}`): `5` is not grational. -/
theorem not_isGrational_five : ¬ IsGrational 5 := by
  intro h
  obtain ⟨_, a, b, ha, hb, heq⟩ := (isGrational_iff_exists_side_ratio 5).mp h
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    obtain ⟨a', b', ha', hb', hlt, _, _, _, _, heq'⟩ := five_descent_step hb heq.symm
    exact ih a' hlt b' ha' hb' heq'.symm

end CaseFive

section CaseSix

private lemma dist_nicePolygon_six_zero_sq (s : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (k : Fin 6) :
    dist (nicePolygon 6 s c θ₀ ⟨0, by decide⟩) (nicePolygon 6 s c θ₀ k) ^ 2 =
      (s : ℝ) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * (k : ℕ) / 6)) := by
  have hr : (s : ℝ) / (2 * Real.sin (Real.pi / 6)) = (s : ℝ) := by
    rw [Real.sin_pi_div_six]; ring
  have hv0 : nicePolygon 6 s c θ₀ ⟨0, by decide⟩ - c =
      ((s : ℝ) * Real.cos θ₀) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ((s : ℝ) * Real.sin θ₀) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simp only [nicePolygon_def, Polygon.regular_def, Polygon.regularOfBasis_apply,
      CharP.cast_eq_zero, mul_zero, zero_div, add_zero, vadd_eq_add, add_sub_cancel_right]
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, hr]
  have hvk : nicePolygon 6 s c θ₀ k - c =
      ((s : ℝ) * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / 6)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ((s : ℝ) * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / 6)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simp only [nicePolygon_def, Polygon.regular_def, Polygon.regularOfBasis_apply,
      vadd_eq_add, add_sub_cancel_right]
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, hr]
  rw [dist_eq_norm,
    show nicePolygon 6 s c θ₀ ⟨0, by decide⟩ - nicePolygon 6 s c θ₀ k =
      (nicePolygon 6 s c θ₀ ⟨0, by decide⟩ - c) - (nicePolygon 6 s c θ₀ k - c) by abel,
    hv0, hvk, norm_polar_sub_sq,
    show θ₀ + 2 * Real.pi * (k : ℕ) / 6 - θ₀ = 2 * Real.pi * (k : ℕ) / 6 by ring]

/-- Short diagonal length `dist (poly 0) (poly 2)` of `nicePolygon 6 s c θ₀` equals `s * √3`. -/
theorem dist_nicePolygon_six_zero_two (s : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    dist (nicePolygon 6 s c θ₀ ⟨0, by decide⟩) (nicePolygon 6 s c θ₀ ⟨2, by decide⟩) =
      (s : ℝ) * Real.sqrt 3 := by
  have hsq : dist (nicePolygon 6 s c θ₀ ⟨0, by decide⟩) (nicePolygon 6 s c θ₀ ⟨2, by decide⟩) ^ 2 =
      ((s : ℝ) * Real.sqrt 3) ^ 2 := by
    rw [dist_nicePolygon_six_zero_sq]
    have hcos : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 6) = -(1 / 2) := by
      simp only [Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 / 6 = 2 * (Real.pi / 3) by ring,
        Real.cos_two_mul, Real.cos_pi_div_three]
      norm_num
    rw [hcos, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- Long diagonal length `dist (poly 0) (poly 3)` of `nicePolygon 6 s c θ₀` equals `2 * s`. -/
theorem dist_nicePolygon_six_zero_three (s : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    dist (nicePolygon 6 s c θ₀ ⟨0, by decide⟩) (nicePolygon 6 s c θ₀ ⟨3, by decide⟩) =
      2 * (s : ℝ) := by
  have hsq : dist (nicePolygon 6 s c θ₀ ⟨0, by decide⟩) (nicePolygon 6 s c θ₀ ⟨3, by decide⟩) ^ 2 =
      (2 * (s : ℝ)) ^ 2 := by
    rw [dist_nicePolygon_six_zero_sq]
    simp only [Nat.cast_ofNat]
    rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi]
    ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- **Refutation of Short-Diagonal Divisibility (`article-template.tex:339`)**: for any nice `6`-gon
of side `b ≥ 1`, its short diagonal `d = b * √3` is never an integer multiple of `3 * b`. -/
theorem hexagon_shortDiagonal_not_int_mul_three_side {b : ℕ} (hb : 1 ≤ b)
    (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    ¬ ∃ m : ℤ,
      dist (nicePolygon 6 b c θ₀ ⟨0, by decide⟩)
        (nicePolygon 6 b c θ₀ ⟨2, by decide⟩) = (m : ℝ) * (3 * (b : ℝ)) := by
  rintro ⟨m, hm⟩
  rw [dist_nicePolygon_six_zero_two] at hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hsqrt3 : Real.sqrt 3 = (m : ℝ) * 3 := by
    have hmul : (b : ℝ) * Real.sqrt 3 = (b : ℝ) * ((m : ℝ) * 3) := by linarith
    exact mul_left_cancel₀ hb_pos.ne' hmul
  have hsq : (3 : ℤ) * m ^ 2 = 1 := by
    have hreal : (3 : ℝ) * (m : ℝ) ^ 2 = 1 := by
      have : ((m : ℝ) * 3) ^ 2 = 3 := by rw [← hsqrt3, Real.sq_sqrt (by norm_num)]
      linarith
    exact_mod_cast hreal
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with h | h <;> omega

/-- **Refutation of Long-Diagonal Divisibility (`article-template.tex:339`)**: for any nice `6`-gon
of side `b ≥ 1`, its long diagonal `2 * b` is never an integer multiple of `3 * b`. -/
theorem hexagon_longDiagonal_not_int_mul_three_side {b : ℕ} (hb : 1 ≤ b)
    (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    ¬ ∃ m : ℤ,
      dist (nicePolygon 6 b c θ₀ ⟨0, by decide⟩)
        (nicePolygon 6 b c θ₀ ⟨3, by decide⟩) = (m : ℝ) * (3 * (b : ℝ)) := by
  rintro ⟨m, hm⟩
  rw [dist_nicePolygon_six_zero_three] at hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hint : (3 : ℤ) * m = 2 := by
    have hmul : (b : ℝ) * 2 = (b : ℝ) * ((m : ℝ) * 3) := by linarith
    have h2 : (2 : ℝ) = (m : ℝ) * 3 := mul_left_cancel₀ hb_pos.ne' hmul
    exact_mod_cast (by linarith : (3 : ℝ) * (m : ℝ) = 2)
  omega

/-- Non-vacuity witness for `article-template.tex:339`: `nicePolygon 6 1 0 0` is a nice `6`-gon
whose short (`√3`) and long (`2`) diagonals are neither integer multiples of `3`. -/
theorem hexagon_unit_diagonals_not_int_mul_three :
    IsNicePolygon (nicePolygon 6 1 0 0) ∧
      (¬ ∃ m : ℤ,
        dist (nicePolygon 6 1 0 0 ⟨0, by decide⟩)
          (nicePolygon 6 1 0 0 ⟨2, by decide⟩) = (m : ℝ) * (3 * ((1 : ℕ) : ℝ))) ∧
      (¬ ∃ m : ℤ,
        dist (nicePolygon 6 1 0 0 ⟨0, by decide⟩)
          (nicePolygon 6 1 0 0 ⟨3, by decide⟩) = (m : ℝ) * (3 * ((1 : ℕ) : ℝ))) :=
  ⟨isNicePolygon_nicePolygon (by decide) (by decide) 0 0,
    hexagon_shortDiagonal_not_int_mul_three_side (by decide) 0 0,
    hexagon_longDiagonal_not_int_mul_three_side (by decide) 0 0⟩

/-- **Repaired Hexagonal Geometric-Ratio Descent** (Subsection 2.5, Figures 34–41, 49): given
`1 ≤ b` and `a² = 6 b²`, rescaling the doubly carpeted hexagon side
`(d / (3b))(3b - a) = (3b - a) / √3` (`d = b√3`) and central uncarpeted hexagon side
`√3 (a - 2b) = 3(a - 2b) / √3` by `√3` gives `a' = 3(a - 2b)` and `b' = 3b - a` with
`1 ≤ a' < a`, `1 ≤ b' < b`, `Area(P_{a'}) = 6 * Area(P_{b'})`, and `(a')² = 6 (b')²`. -/
theorem six_descent_step {a b : ℕ} (hb : 1 ≤ b)
    (heq : a ^ 2 = 6 * b ^ 2) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ a' < a ∧ b' < b ∧
      a' = 3 * (a - 2 * b) ∧ b' = 3 * b - a ∧
      volume.real ((nicePolygon 6 a' 0 0).hull ℝ) =
        6 * volume.real ((nicePolygon 6 b' 0 0).hull ℝ) ∧
      a' ^ 2 = 6 * b' ^ 2 := by
  have h2ba : 2 * b < a := by nlinarith
  have ha3b : a < 3 * b := by nlinarith
  let a' := 3 * (a - 2 * b)
  let b' := 3 * b - a
  have ha'_pos : 1 ≤ a' := by omega
  have hb'_pos : 1 ≤ b' := by omega
  have hquad'_r : (a' : ℝ) ^ 2 = 6 * (b' : ℝ) ^ 2 := by
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hd := dist_nicePolygon_six_zero_two b 0 0
    have hs_doubly :
        (dist (nicePolygon 6 b 0 0 ⟨0, by decide⟩) (nicePolygon 6 b 0 0 ⟨2, by decide⟩) /
          (3 * (b : ℝ))) * (3 * (b : ℝ) - a) = (b' : ℝ) / Real.sqrt 3 := by
      dsimp only [b']; rw [hd, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hb_pos.ne', hsqrt3_pos.ne']; rw [hsq3]
    have hs_uncarp : Real.sqrt 3 * ((a : ℝ) - 2 * b) = (a' : ℝ) / Real.sqrt 3 := by
      dsimp only [a']; rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hsqrt3_pos.ne']; rw [hsq3]; ring
    have heq_r : (a : ℝ) ^ 2 = 6 * (b : ℝ) ^ 2 := by exact_mod_cast heq
    have ha'_sq : (a' : ℝ) ^ 2 = 9 * ((a : ℝ) - 2 * b) ^ 2 := by
      have h1 : (a' : ℝ) = Real.sqrt 3 * (Real.sqrt 3 * ((a : ℝ) - 2 * b)) := by
        rw [hs_uncarp, mul_div_cancel₀ _ hsqrt3_pos.ne']
      rw [h1, mul_pow, mul_pow, hsq3]; ring
    have hb'_sq : (b' : ℝ) ^ 2 = (3 * (b : ℝ) - a) ^ 2 := by
      dsimp only [b']; rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hquad' : a' ^ 2 = 6 * b' ^ 2 := by exact_mod_cast hquad'_r
  refine ⟨a', b', ha'_pos, hb'_pos, by omega, by omega, rfl, rfl, ?_, hquad'⟩
  rw [measureReal_hull_nicePolygon (by decide) ha'_pos 0 0,
    measureReal_hull_nicePolygon (by decide) hb'_pos 0 0]
  push_cast
  rw [hquad'_r]
  ring

/-- **Hexagonal Case** (Subsection 2.5, Figures 34–41, 49): `6` is not grational. -/
theorem not_isGrational_six : ¬ IsGrational 6 := by
  intro h
  obtain ⟨_, a, b, ha, hb, heq⟩ := (isGrational_iff_exists_side_ratio 6).mp h
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    obtain ⟨a', b', ha', hb', hlt, _, _, _, _, heq'⟩ := six_descent_step hb heq.symm
    exact ih a' hlt b' ha' hb' heq'.symm

end CaseSix

end Papers.arxiv_2508_08267
