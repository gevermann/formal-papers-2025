module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkeun Oh, "On decoupling and
   restriction estimates", arXiv:2503.14276 (arXiv:2503.14276v1),
   https://arxiv.org/abs/2503.14276, DOI: https://doi.org/10.1017/s030500412510145x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14276.DecouplingStep

/-!
# Formalization Notes Counterexamples and Sharp Repairs

Machine-checked counterexamples and sharp repairs for the three mathematical inaccuracies in
`main.tex` (`arXiv:2503.14276v1`):

1. **Dimension-dependent constants in Lemma 2.2 (`main.tex:409, 439`)**:
   the paper claims `L⁻¹(τ) ⊆ 𝓝(16 R⁻¹)` and `|(L ∘ L₁)⁻¹(ζ)_{2d-1} - P(...)| ≤ 10 R^{2a₂ - 1}`
   with constants `16` and `10` independent of `d`. For `m = 50` (`d = 51`, `2m = 100`), `R = 100`,
   `a₁ = a₂ = 1 / 2`, `v ≡ 1`, `c ≡ 9`, and `ζ = (c₀, P(901/1000)) ∈ τ`, both claims fail. The
   sharp dimension-dependent bounds `(1 + 3 √(2 m)) R⁻¹` and `(m + 1 + 3 √(2 m)) R^{2a₂ - 2a₁}`
   hold uniformly.
2. **Reversed rescaling composition (`main.tex:413`)**:
   the formula `Ĝ(ξ) := F̂(L₁ L(ξ))` swaps the order of `L` and `L₁`; concrete non-commuting
   evaluation at `0` shows `L₁ (L 0) ≠ L (L₁ 0)`, whereas `L (L₁ ξ)` is the true pullback.
3. **Non-integral iteration count `[ε⁻¹ / 2]` (`main.tex:372-386`)**:
   starting from `α₁`, `K := ⌊ε⁻¹ / 2⌋` steps of Lemma 2.2 reach `α_{K+1}` whose lead block
   `(K + 1) * ε` exceeds `1 / 2` (violating `a₁ ≤ 1 / 2` if continued), while passing from `α_K`
   to `(1/2, ..., 1/2)` via triangle + Hölder costs `(1 - 1/p) * ∑ k, (1/2 - (α_K)_k)`, which
   strictly exceeds both `C * ε` and the full margin `C * ε + (1 - 2 * K * ε) * m * (1/2 - 1/p)`
   whenever `ε⁻¹ / 2 ∉ ℤ` (e.g. `ε = 2 / 5`, `K = 1`, `m = 1`). Replacing `ε` by a commensurate
   step `δ = 1 / (2 * K)` (`1 ≤ K : ℕ`) yields exact endpoint `K * δ = 1 / 2` and total loss `≤ ε`.
-/

public section
noncomputable section
namespace Papers.arxiv_2503_14276

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-- Counterexample to `main.tex:409` (`16 R⁻¹`) and `main.tex:439` (`10 R^{2a₂ - 1}`):
for `m = 50` (`2m = 100`, ambient `ℝ¹⁰¹`), `v ≡ 1`, `R = 100`, `a₁ = a₂ = 1/2`, `c ≡ 9`,
`ζ = ((9/10, ..., 9/10), P(901/1000, ..., 901/1000))` belongs to the grid piece `τ`, yet
`L⁻¹(ζ)` lies at Euclidean distance at least `1801 / 10000 > 16 / 100` from `ℋ_v^{100}` and
`(L ∘ L₁)⁻¹(ζ)` has vertical offset `1801 / 100 > 10 = 10 R^{2a₂ - 1}`. -/
theorem erratum_lem22_constants_counterexample :
    let m : ℕ := 50
    let v : Fin (2 * m) → ℝ := fun _ ↦ 1
    let a₁ : ℝ := 1 / 2
    let a₂ : ℝ := 1 / 2
    let R : ℝ := 100
    let α := blockScaleVec (m := m) a₁ a₂
    let c : Fin (2 * m) → ℤ := fun _ ↦ 9
    let c₀ : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun k ↦ (c k : ℝ) * R ^ (-α k)
    let η' : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun _ ↦ 901 / 1000
    let ζ : EuclideanSpace ℝ (Fin (2 * m + 1)) := hpSnoc c₀ (hpQuadForm v η')
    let hs : R ^ (-a₂) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < R) _).ne'
    let L : EuclideanSpace ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1)) :=
      fun y ↦ shearCLE v c₀ y + hpLift v c₀
    let A := (parabDilCLE (2 * m) hs).trans (shearCLE v c₀)
    let b := hpLift v c₀
    let ξ_G0 : EuclideanSpace ℝ (Fin (2 * m + 1)) := hpSnoc 0 (1801 / 10000)
    let ξ_G : EuclideanSpace ℝ (Fin (2 * m + 1)) := hpSnoc 0 (1801 / 100)
    IsSignVec v ∧
      0 ≤ a₂ ∧ a₂ ≤ a₁ ∧ a₁ ≤ 1 / 2 ∧ 1 ≤ R ∧
      ζ ∈ hpGridPiece v α R c ∧
      L ξ_G0 = ζ ∧
      ξ_G0 ∉ hpNbhd v (16 * R⁻¹) ∧
      A ξ_G + b = ζ ∧
      10 * R ^ (2 * a₂ - 1) < |hpLastCoord ξ_G - hpQuadForm v (hpHorizProj ξ_G)| := by
  intro m v a₁ a₂ R α c c₀ η' ζ hs L A b ξ_G0 ξ_G
  have hv : IsSignVec v := fun _ ↦ Or.inr rfl
  have hR_pow : (100 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 10 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hR_pow2 : ((100 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 100 := by
    rw [hR_pow]; norm_num
  have hc₀_coord : ∀ k : Fin (2 * m), c₀ k = 9 / 10 := fun k ↦ by
    have hαk : α k = 1 / 2 := by simp [α, a₁, a₂, blockScaleVec_def]
    change (9 : ℝ) * (100 : ℝ) ^ (-α k) = 9 / 10
    rw [hαk, hR_pow]; norm_num
  have hc₀_cube : c₀ ∈ hpUnitCube (2 * m) := fun k ↦ by
    rw [hc₀_coord k]; norm_num
  have hη'_cube : η' ∈ hpUnitCube (2 * m) := fun k ↦ by
    change (901 / 1000 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    norm_num
  have hζ_box : hpHorizProj ζ ∈ hpGridBox α R c := fun k ↦ by
    have hαk : α k = 1 / 2 := by simp [α, a₁, a₂, blockScaleVec_def]
    dsimp only [ζ]
    rw [hpHorizProj_hpSnoc, hαk, hR_pow, hc₀_coord k]
    change (9 / 10 : ℝ) ∈ Set.Icc ((9 : ℝ) * (1 / 10)) (((9 : ℝ) + 1) * (1 / 10))
    norm_num
  have hζ_nbhd : ζ ∈ hpNbhd v R⁻¹ := by
    rw [mem_hpNbhd_iff]
    refine (Metric.infDist_le_dist_of_mem
      (⟨η', hη'_cube, rfl⟩ : hpLift v η' ∈ hpParaboloid v)).trans ?_
    have hdist_sq : dist ζ (hpLift v η') ^ 2 = (1 / 100 : ℝ) ^ 2 := by
      dsimp only [ζ]
      rw [dist_eq_norm, hpLift_def,
        show hpSnoc c₀ (hpQuadForm v η') - hpSnoc η' (hpQuadForm v η') =
          hpSnoc (c₀ - η') 0 by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp,
        norm_sq_hpSnoc, zero_pow two_ne_zero, add_zero, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ k : Fin (2 * m), ‖(c₀ - η') k‖ ^ 2 = (1 / 1000 : ℝ) ^ 2 := fun k ↦ by
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc₀_coord k]
        change (9 / 10 - 901 / 1000 : ℝ) ^ 2 = (1 / 1000 : ℝ) ^ 2
        norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num [m]
    have hdist_eq : dist ζ (hpLift v η') = 1 / 100 :=
      (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hdist_sq
    rw [hdist_eq]; norm_num [R]
  have hζ_mem : ζ ∈ hpGridPiece v α R c := ⟨hζ_box, hζ_nbhd⟩
  have hQ_diff : hpQuadForm v η' - hpQuadForm v c₀ = 1801 / 10000 := by
    rw [hpQuadForm_def, hpQuadForm_def]
    have hη_sum : (∑ k : Fin (2 * m), v k * η' k ^ 2) = 100 * (901 / 1000 : ℝ) ^ 2 := by
      simp [v, η', Finset.sum_const, nsmul_eq_mul, m]
    have hc_sum : (∑ k : Fin (2 * m), v k * c₀ k ^ 2) = 100 * (9 / 10 : ℝ) ^ 2 := by
      have ht : ∀ k : Fin (2 * m), v k * c₀ k ^ 2 = (9 / 10 : ℝ) ^ 2 := fun k ↦ by
        simp [v, hc₀_coord k]
      simp [ht, Finset.sum_const, nsmul_eq_mul, m]
    rw [hη_sum, hc_sum]; norm_num
  have hL_eq : L ξ_G0 = ζ := by
    dsimp only [L, ξ_G0, ζ]
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [← hpLastCoord_apply, map_add, shearCLE_hpLastCoord, hpLastCoord_hpSnoc,
        hpHorizProj_hpSnoc, inner_zero_left, add_zero, hpLastCoord_hpLift,
        ← hpLastCoord_apply (hpSnoc c₀ (hpQuadForm v η')), hpLastCoord_hpSnoc]
      linarith [hQ_diff]
    · rw [← hpHorizProj_apply, map_add, shearCLE_hpHorizProj, hpHorizProj_hpSnoc,
        hpHorizProj_hpLift, zero_add]
      change c₀ j = hpHorizProj (hpSnoc c₀ (hpQuadForm v η')) j
      rw [hpHorizProj_hpSnoc]
  have hA_eq : A ξ_G + b = ζ := by
    dsimp only [A, b, ξ_G, ζ]
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [← hpLastCoord_apply, map_add, ContinuousLinearEquiv.trans_apply, shearCLE_hpLastCoord,
        parabDilCLE_hpLastCoord, parabDilCLE_hpHorizProj, hpHorizProj_hpSnoc, smul_zero,
        inner_zero_left, add_zero, hpLastCoord_hpSnoc, hpLastCoord_hpLift,
        ← hpLastCoord_apply (hpSnoc c₀ (hpQuadForm v η')), hpLastCoord_hpSnoc]
      have hs2 : (R ^ (-a₂)) ^ 2 = 1 / 100 := hR_pow2
      rw [hs2]
      linarith [hQ_diff]
    · rw [← hpHorizProj_apply, map_add, ContinuousLinearEquiv.trans_apply, shearCLE_hpHorizProj,
        parabDilCLE_hpHorizProj, hpHorizProj_hpSnoc, smul_zero, hpHorizProj_hpLift, zero_add]
      change c₀ j = hpHorizProj (hpSnoc c₀ (hpQuadForm v η')) j
      rw [hpHorizProj_hpSnoc]
  have hdist_G0 : 1801 / 10000 ≤ Metric.infDist ξ_G0 (hpParaboloid v) := by
    refine (Metric.le_infDist (hpParaboloid_nonempty v)).mpr fun z hz ↦ ?_
    obtain ⟨y', _, rfl⟩ := hz
    let t : ℝ := 1801 / 10000
    have hq_norm : hpQuadForm v y' = ‖y'‖ ^ 2 := by
      rw [hpQuadForm_def, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [v, Real.norm_eq_abs, sq_abs]
    have hsq : t ^ 2 ≤ dist ξ_G0 (hpLift v y') ^ 2 := by
      dsimp only [ξ_G0]
      rw [dist_eq_norm, hpLift_def,
        show hpSnoc (0 : EuclideanSpace ℝ (Fin (2 * m))) t - hpSnoc y' (hpQuadForm v y') =
          hpSnoc (-y') (t - hpQuadForm v y') by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp,
        norm_sq_hpSnoc, norm_neg, hq_norm]
      have h12 : 0 ≤ 1 - 2 * t := by norm_num [t]
      nlinarith [sq_nonneg (‖y'‖ ^ 2), sq_nonneg ‖y'‖]
    exact (sq_le_sq₀ (by norm_num [t]) dist_nonneg).mp hsq
  have hnot_nbhd : ξ_G0 ∉ hpNbhd v (16 * R⁻¹) := by
    rw [mem_hpNbhd_iff, not_le]
    have h16 : 16 * R⁻¹ < 1801 / 10000 := by norm_num [R]
    exact h16.trans_le hdist_G0
  have hvert_G : 10 * R ^ (2 * a₂ - 1) < |hpLastCoord ξ_G - hpQuadForm v (hpHorizProj ξ_G)| := by
    simp only [ξ_G, hpLastCoord_hpSnoc, hpHorizProj_hpSnoc, hpQuadForm_zero, sub_zero, R, a₂]
    norm_num
  refine ⟨hv, by norm_num [a₂], by norm_num [a₁, a₂], by norm_num [a₁], by norm_num [R],
    hζ_mem, hL_eq, hnot_nbhd, hA_eq, hvert_G⟩

/-- Sharp vertical bound for `L⁻¹(ζ)` and `(L ∘ L₁)⁻¹(ζ)` repairing `main.tex:409` and
`main.tex:439` with dimension-dependent constants `1 + 3 √(2 m)` and `m + 1 + 3 √(2 m)`. -/
theorem erratum_lem22_constants_repair {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ} (hv : IsSignVec v)
    {a₁ a₂ R : ℝ} (ha₁ : a₁ ≤ 1 / 2) (hR : 1 ≤ R) (c : Fin (2 * m) → ℤ)
    {ξ_G0 ξ_G : EuclideanSpace ℝ (Fin (2 * m + 1))} :
    let α := blockScaleVec (m := m) a₁ a₂
    let c₀ : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun k ↦ (c k : ℝ) * R ^ (-α k)
    let hs : R ^ (-a₂) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _).ne'
    let A := (parabDilCLE (2 * m) hs).trans (shearCLE v c₀)
    let b := hpLift v c₀
    (shearCLE v c₀ ξ_G0 + hpLift v c₀ ∈ hpGridPiece v α R c →
      |hpLastCoord ξ_G0 - hpQuadForm v (hpHorizProj ξ_G0)| ≤
        (1 + 3 * Real.sqrt (2 * m)) * R⁻¹) ∧
    (A ξ_G + b ∈ hpGridPiece v α R c →
      hpSplitLeft ξ_G ∈ hpGridBox (fun _ : Fin m ↦ a₁ - a₂) R 0 ∧
      hpSplitRight ξ_G ∈ hpNbhd (rightSignBlock v)
        (((m : ℝ) + 1 + 3 * Real.sqrt (2 * m)) * R ^ (2 * a₂ - 2 * a₁))) := by
  intro α c₀ hs A b
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ lemTauPreimage_subset hm hv ha₁ hR c hmem⟩
  have hinv := lemTauAffine_sub_hpQuadForm v c₀ one_ne_zero ξ_G0
  have hpar : shearCLE v c₀ (parabDilCLE (2 * m) one_ne_zero ξ_G0) + hpLift v c₀ =
      shearCLE v c₀ ξ_G0 + hpLift v c₀ := by
    congr 1; congr 1
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [← hpLastCoord_apply, parabDilCLE_hpLastCoord, one_pow, one_mul, hpLastCoord_apply]
    · rw [← hpHorizProj_apply, parabDilCLE_hpHorizProj, one_smul, hpHorizProj_apply]
  have hnbhd := abs_sub_hpQuadForm_le_of_mem_hpNbhd (m := 2 * m) hv (inv_le_one_of_one_le₀ hR)
    (mem_hpGridPiece_iff.mp hmem).2
  rw [← hpar, hinv, one_pow, one_mul] at hnbhd
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnbhd

/-- Counterexample to `main.tex:413`: `L₁ (L 0) ≠ L (L₁ 0)` because translation by `c₀ ≠ 0` and
anisotropic dilation `L₁` do not commute. -/
theorem erratum_rescaling_composition_order :
    let v : Fin 2 → ℝ := ![1, 1]
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun ξ ↦ shearCLE v c₀ ξ + hpLift v c₀
    let hs : (4 : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
    let L₁ := parabDilCLE 2 hs
    L₁ (L 0) ≠ L (L₁ 0) := by
  intro v c₀ L hs L₁ h_eq
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h_eq
  have hs_val : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h_lhs : L₁ (L 0) 0 = 1 / 2 := by
    change (L₁ (shearCLE v c₀ 0 + hpLift v c₀)) (0 : Fin 2).castSucc = 1 / 2
    rw [← hpHorizProj_apply, parabDilCLE_hpHorizProj, map_add, shearCLE_hpHorizProj,
      hpHorizProj_hpLift, map_zero, zero_add, PiLp.smul_apply, smul_eq_mul, hs_val]
    change (1 / 2 : ℝ) * (c₀ 0) = 1 / 2
    simp [c₀]
  have h_rhs : L (L₁ 0) 0 = 1 := by
    change (shearCLE v c₀ (L₁ 0) + hpLift v c₀) (0 : Fin 2).castSucc = 1
    rw [PiLp.add_apply, map_zero, map_zero, PiLp.zero_apply, zero_add, ← hpHorizProj_apply,
      hpHorizProj_hpLift]
    simp [c₀]
  rw [h_lhs, h_rhs] at h0
  norm_num at h0

/-- Counterexample to `main.tex:372-386`: for `m = 1` and `ε = 2 / 5`, `K := ⌊ε⁻¹ / 2⌋ = 1`
satisfies `2 * K * ε < 1`; applying Lemma 2.2 `K` times from `α₁` lands at `α_{K+1}` whose lead
coordinate exceeds `1 / 2`, while passing from `α_K` to `(1/2, 1/2)` via triangle + Hölder
for any `p ≥ 2` costs `(1 - 1/p) * ∑ k, (1/2 - (α_K)_k)`, strictly exceeding both `C * ε`
and the remaining exponent margin `C * ε + (1 - 2 * K * ε) * 1 * (1/2 - 1/p)` (`C = 1 - 1/p`). -/
theorem erratum_iteration_floor_counterexample :
    let m : ℕ := 1
    let ε : ℝ := 2 / 5
    let K : ℕ := Nat.floor (ε⁻¹ / 2)
    K = 1 ∧
      2 * (K : ℝ) * ε < 1 ∧
      1 / 2 < alphaIterVec m ε (K + 1) (rightBlockIdx 0) ∧
      (∀ k : Fin (2 * m), alphaIterVec m ε K k ≤ halfScaleVec (2 * m) k) ∧
      (∀ p : ℝ, 2 ≤ p →
        let C : ℝ := (m : ℝ) * (1 - 1 / p)
        let triExp : ℝ :=
          (1 - 1 / p) * ∑ k : Fin (2 * m), (1 / 2 - alphaIterVec m ε K k)
        C * ε < triExp ∧
          C * ε + (1 - 2 * (K : ℝ) * ε) * (m : ℝ) * (1 / 2 - 1 / p) < triExp) := by
  intro m ε K
  have hK : K = 1 := by
    dsimp only [K, ε]
    have hval : ((2 / 5 : ℝ)⁻¹ / 2) = 5 / 4 := by norm_num
    rw [hval]
    exact Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hsum : (∑ k : Fin (2 * m), (1 / 2 - alphaIterVec m ε K k)) = 3 / 5 := by
    rw [hK, sum_fin_two_mul]
    simp only [m, Fin.sum_univ_one, alphaIterVec_one, blockScaleVec_left,
      blockScaleVec_right, ε]
    norm_num
  refine ⟨hK, by rw [hK]; norm_num [ε], ?_, ?_, ?_⟩
  · rw [hK, alphaIterVec_even ε (by decide : Even 2), blockScaleVec_right]
    norm_num [ε]
  · rw [hK, forall_fin_two_mul]
    simp only [alphaIterVec_one, blockScaleVec_left, blockScaleVec_right,
      halfScaleVec_apply, ε]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · intro p hp C triExp
    have hp_pos : 0 < p := by linarith
    have h1p_pos : 0 < 1 - 1 / p := by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp
      linarith
    have htri : triExp = (3 / 5 : ℝ) * (1 - 1 / p) := by
      dsimp only [triExp]
      rw [hsum]; ring
    have hC_eq : C * ε = (2 / 5 : ℝ) * (1 - 1 / p) := by
      dsimp only [C, m, ε]; push_cast; ring
    have hrem : C * ε + (1 - 2 * (K : ℝ) * ε) * (m : ℝ) * (1 / 2 - 1 / p) =
        (3 / 5 : ℝ) * (1 - 1 / p) - 1 / 10 := by
      rw [hK, hC_eq]
      dsimp only [m, ε]; push_cast; ring
    rw [htri, hrem, hC_eq]
    exact ⟨by nlinarith, by linarith⟩

/-- Sharp iteration schedule repair: for any `1 ≤ m` and `1 ≤ K : ℕ`, taking commensurate step
`δ = 1 / (2 * K)` guarantees `K * δ = 1 / 2`, every component of `alphaIterVec m δ K` lies in
`[0, 1 / 2]`, and the lead block reaches `1 / 2` exactly. -/
theorem erratum_iteration_sharp_repair {m K : ℕ} (hK1 : 1 ≤ K) :
    let δ : ℝ := 1 / (2 * (K : ℝ))
    (K : ℝ) * δ = 1 / 2 ∧
      (∀ k : Fin (2 * m), alphaIterVec m δ K k ≤ 1 / 2) ∧
      (∀ i : Fin m, alphaIterVec m δ K (if Even K then rightBlockIdx i else leftBlockIdx i) =
        1 / 2) := by
  intro δ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hKδ : (K : ℝ) * δ = 1 / 2 := by dsimp [δ]; field_simp [hK_pos.ne']
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hKm1_le : ((K : ℝ) - 1) * δ ≤ 1 / 2 := by
    calc ((K : ℝ) - 1) * δ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ = 1 / 2 := hKδ
  refine ⟨hKδ, ?_, ?_⟩
  · rw [forall_fin_two_mul]
    by_cases hev : Even K
    · rw [alphaIterVec_even δ hev]
      exact ⟨fun _ ↦ by simp only [blockScaleVec_left]; exact hKm1_le,
        fun _ ↦ by simp only [blockScaleVec_right]; exact hKδ.le⟩
    · rw [alphaIterVec_odd δ (Nat.not_even_iff_odd.mp hev)]
      exact ⟨fun _ ↦ by simp only [blockScaleVec_left]; exact hKδ.le,
        fun _ ↦ by simp only [blockScaleVec_right]; exact hKm1_le⟩
  · intro i
    by_cases hev : Even K
    · simp [hev, alphaIterVec_even δ hev, hKδ]
    · simp [hev, alphaIterVec_odd δ (Nat.not_even_iff_odd.mp hev), hKδ]

end Papers.arxiv_2503_14276
end
