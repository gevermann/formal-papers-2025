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

public import Papers.arxiv_2501_00182.HexagonEvolution

/-!
# 2D Hexagon Fourier Conjugacy and Continuous Diffusion CLT (`Nizheq:*`)

Formalization of the two-dimensional Fourier-domain conjugacy and continuous rescaled Central Limit
Theorem for the odd-`Λ = 2m + 1 ≥ 3` regular hexagonal tiling in Section 3 of Irina L. Nizhnik,
*Deterministic diffusion in dynamical systems with a tiled phase space* (`arXiv:2501.00182v1`,
lines 283–284), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `hexSupportStep`, `hexSupportIter`:
  Finite-support propagation of compactly supported hexagon-sector weights under `hexCellStep m`.
* `hexShapeFactor`, `hexShapeFactor_zero`, `continuous_hexShapeFactor`:
  Six reference-sector triangle shape factors
  `Φ_s(λ) = ∫_{hexSector0 s} exp(i λ·x) dx` around the origin with `Φ_s(0, 0) = √3`.
* `fourier_hexCellStep_iterate_components`, `fourier_hexScalarDensity_iterate`:
  Exact `n`-step discrete hexagon-center and continuous 2D Fourier conjugacy:
  the hexagon-center Fourier sum `(vₙ(λ))` evolves via `(fourierMatrixHex m lam)^n *ᵥ v₀(λ)`,
  and `∫_{ℝ²} e^{i λ·x} (hexScalarDensity ((hexCellStep m)^[n] α) x) dx =
    ∑ s : Fin 6, vₙ(λ) s * hexShapeFactor s lam`.
* `tendsto_fourier_hex_evolution_rescaled`, `tendsto_fourier_hex3_evolution_rescaled`:
  End-to-end rescaled `n`-step continuous 2D Fourier Central Limit Theorem directly on
  `hexScalarDensity ((hexCellStep m)^[n] α)` / `(hexMap (2 * m + 1))^[n]` pushforward densities:
  `∫_{ℝ²} e^{i (λ/√n)·x} ρₙ(x) dx → exp(-hexEffDiffCoeff m * ‖λ‖²) * ∫_{ℝ²} ρ₀(x) dx`.

## Source correspondence

* Section 3 (final paragraph, lines 283–284): exact odd-`Λ` hexagon Fourier conjugacy and
  continuous diffusion limit on spatial pushforward densities.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Finite-Support Propagation under `hexCellStep` -/

private noncomputable def hexTargetFromChild (idx' : (ℤ × ℤ) × Fin 6)
    (item : (ℤ × ℤ) × Fin 6) : (ℤ × ℤ) × Fin 6 :=
  (uvToPQ ((pqToUV idx'.1.1 idx'.1.2).1 + (pqToUV item.1.1 item.1.2).1)
          ((pqToUV idx'.1.1 idx'.1.2).2 + (pqToUV item.1.1 item.1.2).2), item.2)

private lemma hexTargetFromChild_spec (idx' item : (ℤ × ℤ) × Fin 6) :
    (hexTargetFromChild idx' item).2 = item.2 ∧
    pqToUV (hexTargetFromChild idx' item).1.1 (hexTargetFromChild idx' item).1.2 =
      ((pqToUV idx'.1.1 idx'.1.2).1 + (pqToUV item.1.1 item.1.2).1,
       (pqToUV idx'.1.1 idx'.1.2).2 + (pqToUV item.1.1 item.1.2).2) := by
  refine ⟨rfl, pqToUV_uvToPQ ?_⟩
  have h1 := pqToUV_sub_mod_three idx'.1.1 idx'.1.2
  have h2 := pqToUV_sub_mod_three item.1.1 item.1.2
  omega

private lemma hexPreimageIndex_eq_iff_target (idx' idx : (ℤ × ℤ) × Fin 6) {s : Fin 6}
    {item : (ℤ × ℤ) × Fin 6} :
    hexPreimageIndex idx s item = idx' → idx.2 = item.2 →
      idx = hexTargetFromChild idx' item := by
  intro hpre hs_eq
  obtain ⟨h2, huv_pre⟩ := hexPreimageIndex_spec idx s item
  rw [hpre] at huv_pre
  have h1_eq : (pqToUV idx.1.1 idx.1.2).1 =
      (pqToUV idx'.1.1 idx'.1.2).1 + (pqToUV item.1.1 item.1.2).1 := by
    have ha := congrArg Prod.fst huv_pre; dsimp only at ha; omega
  have h2_eq : (pqToUV idx.1.1 idx.1.2).2 =
      (pqToUV idx'.1.1 idx'.1.2).2 + (pqToUV item.1.1 item.1.2).2 := by
    have hb := congrArg Prod.snd huv_pre; dsimp only at hb; omega
  have huv_tar := (hexTargetFromChild_spec idx' item).2
  have hpq : idx.1 = (hexTargetFromChild idx' item).1 := by
    have hinv := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) (show pqToUV idx.1.1 idx.1.2 =
      pqToUV (hexTargetFromChild idx' item).1.1 (hexTargetFromChild idx' item).1.2 by
      rw [huv_tar]; exact Prod.ext h1_eq h2_eq)
    simpa [uvToPQ_pqToUV] using hinv
  exact Prod.ext hpq (hs_eq.trans (hexTargetFromChild_spec idx' item).1.symm)

private lemma hexTargetFromChild_preimage (idx' : (ℤ × ℤ) × Fin 6) (s : Fin 6)
    (item : (ℤ × ℤ) × Fin 6) :
    hexPreimageIndex (hexTargetFromChild idx' item) s item = (idx'.1, s) := by
  obtain ⟨_, huv⟩ := hexPreimageIndex_spec (hexTargetFromChild idx' item) s item
  rw [(hexTargetFromChild_spec idx' item).2] at huv
  have h1 : (pqToUV (hexPreimageIndex (hexTargetFromChild idx' item) s item).1.1
      (hexPreimageIndex (hexTargetFromChild idx' item) s item).1.2).1 =
      (pqToUV idx'.1.1 idx'.1.2).1 := by
    have ha := congrArg Prod.fst huv; dsimp only at ha; omega
  have h2 : (pqToUV (hexPreimageIndex (hexTargetFromChild idx' item) s item).1.1
      (hexPreimageIndex (hexTargetFromChild idx' item) s item).1.2).2 =
      (pqToUV idx'.1.1 idx'.1.2).2 := by
    have hb := congrArg Prod.snd huv; dsimp only at hb; omega
  have hpq := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) (Prod.ext h1 h2)
  rw [uvToPQ_pqToUV, uvToPQ_pqToUV] at hpq
  exact Prod.ext hpq (hexPreimageIndex_spec _ s item).1

/-- Single-step finite support bound containing every sector index `idx` that can receive weight
from `S : Finset ((ℤ × ℤ) × Fin 6)` under `hexCellStep m`. -/
def hexSupportStep (m : ℕ) (S : Finset ((ℤ × ℤ) × Fin 6)) : Finset ((ℤ × ℤ) × Fin 6) :=
  S.biUnion fun idx' ↦ ((hexShifts m idx'.2).map (hexTargetFromChild idx')).toFinset

/-- `n`-step finite support cover `hexSupportIter m S n` for `(hexCellStep m)^[n] α`. -/
def hexSupportIter (m : ℕ) (S : Finset ((ℤ × ℤ) × Fin 6)) : ℕ → Finset ((ℤ × ℤ) × Fin 6)
  | 0 => S
  | n + 1 => hexSupportStep m (hexSupportIter m S n)

private lemma hexCellStep_eq_zero_of_not_mem (m : ℕ) {S : Finset ((ℤ × ℤ) × Fin 6)}
    {α : (ℤ × ℤ) × Fin 6 → ℝ} (hα : ∀ idx, idx ∉ S → α idx = 0)
    {idx : (ℤ × ℤ) × Fin 6} (hnot : idx ∉ hexSupportStep m S) :
    hexCellStep m α idx = 0 := by
  rw [hexCellStep_def]
  have hsum_zero : ∀ s : Fin 6,
      ((hexShifts m s).map fun item ↦
        if item.2 = idx.2 then α (hexPreimageIndex idx s item) else 0).sum = 0 := by
    intro s
    have hmap0 : ((hexShifts m s).map fun item ↦
        if item.2 = idx.2 then α (hexPreimageIndex idx s item) else 0) =
        ((hexShifts m s).map fun _ ↦ (0 : ℝ)) := by
      refine List.map_congr_left fun item hmem ↦ ?_
      split_ifs with hs_eq
      · apply hα
        intro hmem_pre
        apply hnot
        rw [hexSupportStep, Finset.mem_biUnion]
        refine ⟨hexPreimageIndex idx s item, hmem_pre, ?_⟩
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨item, ?_, (hexPreimageIndex_eq_iff_target _ idx rfl hs_eq.symm).symm⟩
        simpa [hexPreimageIndex_spec] using hmem
      · rfl
    rw [hmap0]
    induction (hexShifts m s) with
    | nil => simp
    | cons _ _ _ => simp
  simp [hsum_zero]

private lemma hexCellStep_iterate_eq_zero_of_not_mem (m : ℕ)
    {S : Finset ((ℤ × ℤ) × Fin 6)} {α : (ℤ × ℤ) × Fin 6 → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (n : ℕ) {idx : (ℤ × ℤ) × Fin 6}
    (hnot : idx ∉ hexSupportIter m S n) :
    ((hexCellStep m)^[n] α) idx = 0 := by
  induction n generalizing idx with
  | zero => exact hα idx hnot
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact hexCellStep_eq_zero_of_not_mem m (fun _ h ↦ ih h) hnot

/-! ### 2. Hexagon Sector Shape Factors and Piecewise-Constant Fourier Integral -/

private lemma integrable_finset_sum_hex {E : Type*} [NormedAddCommGroup E]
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

private lemma integral_finset_sum_hex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (I : Finset ι) {f : ι → (ℝ × ℝ) → E}
    (hf : ∀ i ∈ I, Integrable (f i) volume) :
    (∫ x : ℝ × ℝ, ∑ i ∈ I, f i x) = ∑ i ∈ I, ∫ x : ℝ × ℝ, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a I))
      (integrable_finset_sum_hex I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_hex {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {ι : Type*} (I : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hexTile_eq_translate_hexSector0 (idx : (ℤ × ℤ) × Fin 6) :
    hexTile idx = (fun y : ℝ × ℝ ↦
      (y.1 + (hexCenter idx.1.1 idx.1.2).1, y.2 + (hexCenter idx.1.1 idx.1.2).2)) ''
      hexSector0 idx.2 := by
  have hc0_all : ∀ s : Fin 6, (hexSectorCenter s).1 = (triCenter (hexBaseTri s)).1 + 1 ∧
      (hexSectorCenter s).2 = (triCenter (hexBaseTri s)).2 := by
    have hm1 : ¬ Even (-1 : ℤ) := by decide
    have hm2 : Even (-2 : ℤ) := by decide
    have hz : Even (0 : ℤ) := by decide
    rintro ⟨v, hv⟩
    match v, hv with
    | 0, _ =>
      rw [show (⟨0, _⟩ : Fin 6) = 0 from rfl, hexSectorCenter_zero, hexBaseTri_zero, triCenter_down]
      simp [hm1]
    | 1, _ =>
      rw [show (⟨1, _⟩ : Fin 6) = 1 from rfl, hexSectorCenter_one, hexBaseTri_one, triCenter_up]
      simp [hm2]; norm_num
    | 2, _ =>
      rw [show (⟨2, _⟩ : Fin 6) = 2 from rfl, hexSectorCenter_two, hexBaseTri_two, triCenter_down]
      simp [hm2]; norm_num
    | 3, _ =>
      rw [show (⟨3, _⟩ : Fin 6) = 3 from rfl, hexSectorCenter_three, hexBaseTri_three, triCenter_up]
      simp [hm1]
    | 4, _ =>
      rw [show (⟨4, _⟩ : Fin 6) = 4 from rfl, hexSectorCenter_four, hexBaseTri_four, triCenter_down]
      simp [hz]
    | 5, _ =>
      rw [show (⟨5, _⟩ : Fin 6) = 5 from rfl, hexSectorCenter_five, hexBaseTri_five, triCenter_up]
      simp [hz]
  have hc0 := hc0_all idx.2
  have hc : triCenter (hexToTriIndex idx) =
      ((triCenter (hexBaseTri idx.2)).1 + (hexCenter idx.1.1 idx.1.2).1,
       (triCenter (hexBaseTri idx.2)).2 + (hexCenter idx.1.1 idx.1.2).2) := by
    rw [triCenter_hexToTriIndex]
    ext
    · dsimp; linarith [hc0.1]
    · dsimp; linarith [hc0.2]
  have hk : (hexToTriIndex idx).1 = (hexBaseTri idx.2).1 := hexToTriIndex_fst idx
  rcases hidx : hexToTriIndex idx with ⟨k₁, p₁, q₁⟩
  rcases hbase : hexBaseTri idx.2 with ⟨k₀, p₀, q₀⟩
  have hk_eq : k₁ = k₀ := by
    have := hk
    rw [hidx, hbase] at this
    exact this
  rw [← hk_eq] at hbase
  rw [hidx, hbase] at hc
  have hdiff_c : ∀ y : ℝ × ℝ,
      ((y.1 + (hexCenter idx.1.1 idx.1.2).1 - 1) - (triCenter (k₁, p₁, q₁)).1 =
        (y.1 - 1) - (triCenter (k₁, p₀, q₀)).1) ∧
      ((y.2 + (hexCenter idx.1.1 idx.1.2).2) - (triCenter (k₁, p₁, q₁)).2 =
        y.2 - (triCenter (k₁, p₀, q₀)).2) := by
    intro y; rw [hc]; constructor <;> dsimp <;> ring
  ext x
  rw [Set.mem_image]
  constructor
  · intro hx
    refine ⟨(x.1 - (hexCenter idx.1.1 idx.1.2).1, x.2 - (hexCenter idx.1.1 idx.1.2).2), ?_,
      by ext <;> dsimp <;> ring⟩
    rw [hexSector0_eq_hexTile, hexTile_def, Set.mem_ofPred_eq, hexToTriIndex_zero_zero, hbase]
    rw [hexTile_def, Set.mem_ofPred_eq, hidx] at hx
    have hdiff := hdiff_c (x.1 - (hexCenter idx.1.1 idx.1.2).1, x.2 - (hexCenter idx.1.1 idx.1.2).2)
    have hdiff1 : x.1 - (hexCenter idx.1.1 idx.1.2).1 + (hexCenter idx.1.1 idx.1.2).1 - 1 =
        x.1 - 1 := by ring
    have hdiff2 : x.2 - (hexCenter idx.1.1 idx.1.2).2 + (hexCenter idx.1.1 idx.1.2).2 = x.2 := by
      ring
    rw [hdiff1, hdiff2] at hdiff
    cases k₁
    · rw [mem_triTile_up] at hx ⊢
      simpa only [hdiff.1, hdiff.2] using hx
    · rw [mem_triTile_down_eq_interior, mem_triInterior_down] at hx ⊢
      simpa only [hdiff.1, hdiff.2] using hx
  · rintro ⟨y, hy, rfl⟩
    rw [hexSector0_eq_hexTile, hexTile_def, Set.mem_ofPred_eq, hexToTriIndex_zero_zero, hbase] at hy
    rw [hexTile_def, Set.mem_ofPred_eq, hidx]
    have hdiff := hdiff_c y
    cases k₁
    · rw [mem_triTile_up] at hy ⊢
      simpa only [hdiff.1, hdiff.2] using hy
    · rw [mem_triTile_down_eq_interior, mem_triInterior_down] at hy ⊢
      simpa only [hdiff.1, hdiff.2] using hy

private lemma integrableOn_hexSector0_exp (s : Fin 6) (lam : ℝ × ℝ) :
    IntegrableOn (fun y : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (y.1 : ℂ) + (lam.2 : ℂ) * (y.2 : ℂ))))
      (hexSector0 s) volume := by
  have hvol : volume (hexSector0 s) < ⊤ := by
    rw [hexSector0_eq_hexTile, volume_hexTile]; exact ENNReal.ofReal_lt_top
  refine Measure.integrableOn_of_bounded hvol.ne ?_ (M := 1) ?_
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_fst)).add (continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_snd))))).aestronglyMeasurable
  · filter_upwards with y
    have hre : (Complex.I * ((lam.1 : ℂ) * (y.1 : ℂ) + (lam.2 : ℂ) * (y.2 : ℂ))).re = 0 := by
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma integrableOn_hexTile_exp (idx : (ℤ × ℤ) × Fin 6) (lam : ℝ × ℝ) :
    IntegrableOn (fun x : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))))
      (hexTile idx) volume := by
  have hvol : volume (hexTile idx) < ⊤ := by
    rw [volume_hexTile]; exact ENNReal.ofReal_lt_top
  refine Measure.integrableOn_of_bounded hvol.ne ?_ (M := 1) ?_
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_fst)).add (continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_snd))))).aestronglyMeasurable
  · filter_upwards with x
    have hre : (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))).re = 0 := by
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Sector shape factor `Φ_s(λ) = ∫_{hexSector0 s} exp(i λ·y) dy` around the origin of the central
regular hexagon, satisfying `Φ_s(0, 0) = √3`. -/
def hexShapeFactor (s : Fin 6) (lam : ℝ × ℝ) : ℂ :=
  ∫ y in hexSector0 s,
    Complex.exp (Complex.I * ((lam.1 : ℂ) * (y.1 : ℂ) + (lam.2 : ℂ) * (y.2 : ℂ)))

theorem hexShapeFactor_zero (s : Fin 6) : hexShapeFactor s (0, 0) = (triHeight : ℂ) := by
  have h0 : volume (hexSector0 s) = ENNReal.ofReal triHeight := by
    rw [hexSector0_eq_hexTile, volume_hexTile]
  have htri_nn : 0 ≤ triHeight := by rw [triHeight_def]; positivity
  dsimp [hexShapeFactor]
  simp only [zero_mul, add_zero, mul_zero, Complex.exp_zero,
    MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, Measure.real,
    h0, ENNReal.toReal_ofReal htri_nn]

theorem continuous_hexShapeFactor (s : Fin 6) : Continuous (hexShapeFactor s) := by
  have h0 : volume (hexSector0 s) = ENNReal.ofReal triHeight := by
    rw [hexSector0_eq_hexTile, volume_hexTile]
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun lam y ↦
    Complex.exp (Complex.I * ((lam.1 : ℂ) * (y.1 : ℂ) + (lam.2 : ℂ) * (y.2 : ℂ)))
  have hF_cont : ∀ y : ℝ × ℝ, Continuous (fun lam : ℝ × ℝ ↦ F lam y) := fun y ↦
    Complex.continuous_exp.comp (continuous_const.mul
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have hF_meas : ∀ lam : ℝ × ℝ, AEStronglyMeasurable (F lam) (volume.restrict (hexSector0 s)) :=
    fun lam ↦ (Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_fst)).add (continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_snd))))).aestronglyMeasurable
  have hF_bd : ∀ lam : ℝ × ℝ, ∀ᵐ y ∂(volume.restrict (hexSector0 s)), ‖F lam y‖ ≤ (1 : ℝ) :=
    fun lam ↦ Eventually.of_forall fun y ↦ by
      have hre : (Complex.I * ((lam.1 : ℂ) * (y.1 : ℂ) + (lam.2 : ℂ) * (y.2 : ℂ))).re = 0 := by
        simp
      dsimp [F]; rw [Complex.norm_exp, hre, Real.exp_zero]
  have hbound_int : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (volume.restrict (hexSector0 s)) := by
    refine integrableOn_const (by rw [h0]; exact ENNReal.ofReal_ne_top)
  exact MeasureTheory.continuous_of_dominated hF_meas hF_bd hbound_int
    (Eventually.of_forall fun y ↦ hF_cont y)

private lemma integral_hexTile_exp (idx : (ℤ × ℤ) × Fin 6) (lam : ℝ × ℝ) :
    (∫ x in hexTile idx,
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ)))) =
    Complex.exp (Complex.I *
      ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
       (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2)) * hexShapeFactor idx.2 lam := by
  let c := hexCenter idx.1.1 idx.1.2
  have htrans : Measure.map (fun y : ℝ × ℝ ↦ (y.1 + c.1, y.2 + c.2)) volume = volume := by
    have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
    change Measure.map (Prod.map (fun t ↦ t + c.1) (fun t ↦ t + c.2)) volume = volume
    rw [hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
      (measurable_add_const c.1) (measurable_add_const c.2),
      map_add_right_eq_self, map_add_right_eq_self]
  have hmeas_add : Measurable (fun y : ℝ × ℝ ↦ (y.1 + c.1, y.2 + c.2)) :=
    (measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const)
  have hpre : (fun y : ℝ × ℝ ↦ (y.1 + c.1, y.2 + c.2)) ⁻¹' hexTile idx = hexSector0 idx.2 := by
    rw [hexTile_eq_translate_hexSector0]
    ext y
    constructor
    · rintro ⟨y', hy', heq⟩
      have h1 : y'.1 = y.1 := by have ha := congrArg Prod.fst heq; dsimp at ha; linarith
      have h2 : y'.2 = y.2 := by have hb := congrArg Prod.snd heq; dsimp at hb; linarith
      have : y' = y := Prod.ext h1 h2
      rwa [← this]
    · intro hy
      exact ⟨y, hy, rfl⟩
  let g : ℝ × ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ)))
  have hcont : Continuous g := Complex.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_fst)).add (continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_snd))))
  have hset_map : ∫ x in hexTile idx, g x ∂volume =
      ∫ y in hexSector0 idx.2, g (y.1 + c.1, y.2 + c.2) ∂volume := by
    calc ∫ x in hexTile idx, g x ∂volume
        = ∫ x in hexTile idx, g x ∂Measure.map (fun y : ℝ × ℝ ↦ (y.1 + c.1, y.2 + c.2)) volume := by
          rw [htrans]
      _ = ∫ y in (fun y : ℝ × ℝ ↦ (y.1 + c.1, y.2 + c.2)) ⁻¹' hexTile idx,
            g (y.1 + c.1, y.2 + c.2) ∂volume := by
          rw [setIntegral_map (measurableSet_hexTile idx) hcont.aestronglyMeasurable
            hmeas_add.aemeasurable]
      _ = ∫ y in hexSector0 idx.2, g (y.1 + c.1, y.2 + c.2) ∂volume := by
          rw [hpre]
  rw [hset_map, hexShapeFactor, ← MeasureTheory.integral_const_mul]
  have hmeas_sec : MeasurableSet (hexSector0 idx.2) := by
    rw [hexSector0_eq_hexTile]; exact measurableSet_hexTile ((0, 0), idx.2)
  refine setIntegral_congr_fun hmeas_sec fun y _ ↦ ?_
  dsimp only [g, c]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma hexScalarDensity_eq_finset_sum {S : Finset ((ℤ × ℤ) × Fin 6)}
    {β : (ℤ × ℤ) × Fin 6 → ℝ} (hβ : ∀ idx, idx ∉ S → β idx = 0) (x : ℝ × ℝ) :
    hexScalarDensity β x = ∑ idx ∈ S, β idx * (hexTile idx).indicator (fun _ ↦ 1) x := by
  by_cases hx : locateHex x ∈ S
  · rw [Finset.sum_eq_single (locateHex x)
      (fun idx _ hne ↦ by
        rw [Set.indicator_of_notMem (fun hm ↦ hne (eq_locateHex_of_mem_hexTile hm)), mul_zero])
      (fun hnot ↦ absurd hx hnot),
      Set.indicator_of_mem (mem_hexTile_locateHex x), mul_one, hexScalarDensity_def]
  · rw [hexScalarDensity_def, hβ (locateHex x) hx, Finset.sum_eq_zero fun idx hidx ↦ by
      have hne : idx ≠ locateHex x := fun h ↦ hx (h ▸ hidx)
      rw [Set.indicator_of_notMem (fun hm ↦ hne (eq_locateHex_of_mem_hexTile hm)), mul_zero]]

private lemma integrable_hexTile_exp_mul (idx : (ℤ × ℤ) × Fin 6) (lam : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
        (((hexTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) volume := by
  have hint := (integrableOn_hexTile_exp idx lam).integrable_indicator (measurableSet_hexTile idx)
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ hexTile idx
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-! ### 3. Exact `n`-Step Fourier Conjugacy for `hexCellStep` and `hexScalarDensity` -/

private lemma list_map_mul_const_hex {α : Type*} (l : List α) (g : α → ℂ) (c : ℂ) :
    (l.map g).sum * c = (l.map fun s ↦ g s * c).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private lemma fourier_hexCellStep_step (m : ℕ) (S : Finset ((ℤ × ℤ) × Fin 6))
    {β : (ℤ × ℤ) × Fin 6 → ℝ} (hβ : ∀ idx, idx ∉ S → β idx = 0) (lam : ℝ × ℝ) :
    (fun s' : Fin 6 ↦ ∑ idx ∈ hexSupportStep m S,
      if idx.2 = s' then
        ((hexCellStep m β idx : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
           (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
      else 0) =
    Matrix.mulVec (fourierMatrixHex m lam)
      (fun s : Fin 6 ↦ ∑ idx' ∈ S,
        if idx'.2 = s then
          ((β idx' : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (hexCenter idx'.1.1 idx'.1.2).1 +
             (lam.2 : ℂ) * (hexCenter idx'.1.1 idx'.1.2).2))
        else 0) := by
  ext s'
  rw [Matrix.mulVec, dotProduct]
  let w : ((ℤ × ℤ) × Fin 6) → ℂ := fun idx ↦
    ((β idx : ℝ) : ℂ) * Complex.exp (Complex.I *
      ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
       (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
  let ph : ((ℤ × ℤ) × Fin 6) → ℂ := fun item ↦
    Complex.exp (Complex.I *
      ((lam.1 : ℂ) * (hexCenter item.1.1 item.1.2).1 +
       (lam.2 : ℂ) * (hexCenter item.1.1 item.1.2).2))
  have hcast_step : ∀ idx : (ℤ × ℤ) × Fin 6,
      ((hexCellStep m β idx : ℝ) : ℂ) = (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ∑ s : Fin 6,
        ((hexShifts m s).map fun item ↦
          if item.2 = idx.2 then ((β (hexPreimageIndex idx s item) : ℝ) : ℂ) else 0).sum := by
    intro idx
    rw [hexCellStep_def]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    induction (hexShifts m s) with
    | nil => simp
    | cons item items ih =>
      simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, ih]
      split_ifs <;> simp
  have hsplit_idx : ∀ idx : (ℤ × ℤ) × Fin 6,
      (if idx.2 = s' then
        ((hexCellStep m β idx : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
           (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
      else 0) =
      ∑ s : Fin 6, if idx.2 = s' then
        (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ((hexShifts m s).map fun item ↦
          if item.2 = s' then
            ph item * (if hexPreimageIndex idx s item ∈ S then
              w (hexPreimageIndex idx s item) else 0)
          else 0).sum
      else 0 := fun idx ↦ by
    by_cases hs' : idx.2 = s'
    · simp only [hs', ↓reduceIte, hcast_step idx, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_assoc, list_map_mul_const_hex]
      refine congrArg ((1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ·)
        (congrArg List.sum (List.map_congr_left fun item _ ↦ ?_))
      by_cases hm : item.2 = s'
      · simp only [hm, ↓reduceIte]
        obtain ⟨_, huv_pre⟩ := hexPreimageIndex_spec idx s item
        have hctr_sum : (pqToUV idx.1.1 idx.1.2).1 =
            (pqToUV (hexPreimageIndex idx s item).1.1
              (hexPreimageIndex idx s item).1.2).1 + (pqToUV item.1.1 item.1.2).1 ∧
            (pqToUV idx.1.1 idx.1.2).2 =
            (pqToUV (hexPreimageIndex idx s item).1.1
              (hexPreimageIndex idx s item).1.2).2 + (pqToUV item.1.1 item.1.2).2 := by
          have ha := congrArg Prod.fst huv_pre
          have hb := congrArg Prod.snd huv_pre
          dsimp only at ha hb
          exact ⟨by omega, by omega⟩
        have hctr := hexCenter_add_uv hctr_sum.1 hctr_sum.2
        have hexp : Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
             (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2)) =
            ph item * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (hexCenter (hexPreimageIndex idx s item).1.1
                (hexPreimageIndex idx s item).1.2).1 +
               (lam.2 : ℂ) * (hexCenter (hexPreimageIndex idx s item).1.1
                (hexPreimageIndex idx s item).1.2).2)) := by
          dsimp only [ph]
          rw [← Complex.exp_add, hctr]
          congr 1; push_cast; ring
        by_cases hmem : hexPreimageIndex idx s item ∈ S
        · simp only [hmem, ↓reduceIte, w, hexp]; ring
        · simp only [hmem, ↓reduceIte, hβ _ hmem, Complex.ofReal_zero, zero_mul, mul_zero]
      · simp [hm]
    · simp [hs']
  simp_rw [hsplit_idx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let termFn : ((ℤ × ℤ) × Fin 6) → ((ℤ × ℤ) × Fin 6) → ℂ := fun idx item ↦
    if item.2 = s' then
      ph item * (if hexPreimageIndex idx s item ∈ S then w (hexPreimageIndex idx s item) else 0)
    else 0
  have hsum_list_pull : ∀ l : List ((ℤ × ℤ) × Fin 6),
      (∑ idx ∈ hexSupportStep m S,
        if idx.2 = s' then
          (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * (l.map (termFn idx)).sum
        else 0) =
      (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * (l.map fun item ↦
        ∑ idx ∈ hexSupportStep m S,
          if idx.2 = s' then termFn idx item else 0).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons it l' ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hsplit : (∑ idx ∈ hexSupportStep m S,
          if idx.2 = s' then
            (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * termFn idx it +
              (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * (l'.map (termFn idx)).sum
          else 0) =
          (∑ idx ∈ hexSupportStep m S,
            if idx.2 = s' then
              (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * termFn idx it
            else 0) +
          (∑ idx ∈ hexSupportStep m S,
            if idx.2 = s' then
              (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * (l'.map (termFn idx)).sum
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> ring
      have hhd : (∑ idx ∈ hexSupportStep m S,
          if idx.2 = s' then
            (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * termFn idx it
          else 0) =
          (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ∑ idx ∈ hexSupportStep m S,
            if idx.2 = s' then termFn idx it else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> ring
      rw [hsplit, hhd, ih]
  have hterm_pull : ∀ item : (ℤ × ℤ) × Fin 6,
      (∑ idx ∈ hexSupportStep m S, if idx.2 = s' then termFn idx item else 0) =
      (if item.2 = s' then ph item else 0) *
      ∑ idx ∈ hexSupportStep m S,
        if idx.2 = s' then
          (if hexPreimageIndex idx s item ∈ S then w (hexPreimageIndex idx s item) else 0)
        else 0 := fun item ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [termFn]
    split_ifs <;> ring
  have hbij : ∀ item ∈ hexShifts m s, item.2 = s' →
      (∑ idx ∈ hexSupportStep m S,
        if idx.2 = s' then
          (if hexPreimageIndex idx s item ∈ S then w (hexPreimageIndex idx s item) else 0)
        else 0) =
      ∑ idx' ∈ S, if idx'.2 = s then w idx' else 0 := by
    intro item hmem hm
    have hfilt1 : (∑ idx ∈ hexSupportStep m S,
        if idx.2 = s' then
          (if hexPreimageIndex idx s item ∈ S then w (hexPreimageIndex idx s item) else 0)
        else 0) =
        ∑ idx ∈ (hexSupportStep m S).filter (fun idx ↦
            idx.2 = s' ∧ hexPreimageIndex idx s item ∈ S),
          w (hexPreimageIndex idx s item) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases h1 : idx.2 = s' <;> by_cases h2 : hexPreimageIndex idx s item ∈ S <;>
        simp [h1, h2]
    have hfilt2 : (∑ idx' ∈ S, if idx'.2 = s then w idx' else 0) =
        ∑ idx' ∈ S.filter (fun idx' ↦ idx'.2 = s), w idx' := by
      rw [Finset.sum_filter]
    rw [hfilt1, hfilt2]
    refine Finset.sum_bij (fun idx _ ↦ hexPreimageIndex idx s item) ?_ ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_filter] at hidx ⊢
      exact ⟨hidx.2.2, (hexPreimageIndex_spec idx s item).1⟩
    · intro idx₁ h₁ idx₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      have hspec1 := (hexPreimageIndex_spec idx₁ s item).2
      have hspec2 := (hexPreimageIndex_spec idx₂ s item).2
      rw [heq] at hspec1
      have huv1 : (pqToUV idx₁.1.1 idx₁.1.2).1 = (pqToUV idx₂.1.1 idx₂.1.2).1 := by
        have ha := congrArg Prod.fst (hspec1.symm.trans hspec2); dsimp at ha; omega
      have huv2 : (pqToUV idx₁.1.1 idx₁.1.2).2 = (pqToUV idx₂.1.1 idx₂.1.2).2 := by
        have hb := congrArg Prod.snd (hspec1.symm.trans hspec2); dsimp at hb; omega
      have hpq := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) (Prod.ext huv1 huv2)
      rw [uvToPQ_pqToUV, uvToPQ_pqToUV] at hpq
      exact Prod.ext hpq (h₁.2.1.trans h₂.2.1.symm)
    · intro idx' hidx'
      rw [Finset.mem_filter] at hidx'
      let idx := hexTargetFromChild idx' item
      have hidx_s' : idx.2 = s' := (hexTargetFromChild_spec idx' item).1.trans hm
      have hpre_eq : hexPreimageIndex idx s item = idx' := by
        rw [hexTargetFromChild_preimage]
        exact Prod.ext rfl hidx'.2.symm
      refine ⟨idx, Finset.mem_filter.mpr ⟨?_, hidx_s', ?_⟩, hpre_eq⟩
      · rw [hexSupportStep, Finset.mem_biUnion]
        refine ⟨idx', hidx'.1, List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨item, ?_, rfl⟩)⟩
        simpa [hidx'.2] using hmem
      · rw [hpre_eq]; exact hidx'.1
    · intro idx _; rfl
  have hsum_congr : ((hexShifts m s).map fun item ↦
      (if item.2 = s' then ph item else 0) *
        ∑ idx ∈ hexSupportStep m S,
          if idx.2 = s' then
            (if hexPreimageIndex idx s item ∈ S then w (hexPreimageIndex idx s item) else 0)
          else 0).sum =
      ((hexShifts m s).map fun item ↦ if item.2 = s' then ph item else 0).sum *
        ∑ idx' ∈ S, if idx'.2 = s then w idx' else 0 := by
    have hm1 : ((hexShifts m s).map fun item ↦
        (if item.2 = s' then ph item else 0) *
          ∑ idx ∈ hexSupportStep m S,
            if idx.2 = s' then
              (if hexPreimageIndex idx s item ∈ S then w (hexPreimageIndex idx s item) else 0)
            else 0) =
        ((hexShifts m s).map fun item ↦
          (if item.2 = s' then ph item else 0) *
            ∑ idx' ∈ S, if idx'.2 = s then w idx' else 0) := by
      refine List.map_congr_left fun item hmem ↦ ?_
      by_cases hm : item.2 = s'
      · simp only [hm, ↓reduceIte, hbij item hmem hm]
      · simp [hm]
    rw [hm1, list_map_mul_const_hex]
  change (∑ idx ∈ hexSupportStep m S,
      if idx.2 = s' then (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
        ((hexShifts m s).map (termFn idx)).sum else 0) =
    fourierMatrixHex m lam s' s * ∑ idx' ∈ S, if idx'.2 = s then w idx' else 0
  rw [hsum_list_pull (hexShifts m s), List.map_congr_left (fun item _ ↦ hterm_pull item),
    hsum_congr, fourierMatrixHex_apply, mul_assoc]
  congr 3
  refine List.map_congr_left fun item _ ↦ ?_
  dsimp only [ph]
  split_ifs
  · push_cast; rfl
  · rfl

/-- Exact `n`-step discrete 2D Fourier recurrence for hexagon-sector cell weights under
`(hexCellStep m)^[n]` (`Nizheq:*`): the 6-component vector of sector-grouped center Fourier sums
evolves via `(fourierMatrixHex m lam)^n *ᵥ v₀`. -/
theorem fourier_hexCellStep_iterate_components (m : ℕ) (S : Finset ((ℤ × ℤ) × Fin 6))
    {α : (ℤ × ℤ) × Fin 6 → ℝ} (hα : ∀ idx, idx ∉ S → α idx = 0)
    (lam : ℝ × ℝ) (n : ℕ) :
    (fun s' : Fin 6 ↦ ∑ idx ∈ hexSupportIter m S n,
      if idx.2 = s' then
        ((((hexCellStep m)^[n] α) idx : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
           (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
      else 0) =
    Matrix.mulVec (fourierMatrixHex m lam ^ n)
      (fun s : Fin 6 ↦ ∑ idx ∈ S,
        if idx.2 = s then
          ((α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
            ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
             (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
        else 0) := by
  induction n with
  | zero =>
    simp [hexSupportIter, Matrix.one_mulVec]
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, hexSupportIter]
    simp_rw [Function.iterate_succ_apply']
    exact fourier_hexCellStep_step m (hexSupportIter m S r)
      (fun idx hnot ↦ hexCellStep_iterate_eq_zero_of_not_mem m hα r hnot) lam

/-- Exact `n`-step continuous 2D Fourier transform of the hexagon spatial pushforward density
`hexScalarDensity ((hexCellStep m)^[n] α)` matching `Measure.map ((hexMap (2*m+1))^[n])`,
expressed via `(fourierMatrixHex m lam)^n` weighted by the six reference-sector shape factors
`hexShapeFactor s lam`. -/
theorem fourier_hexScalarDensity_iterate (m : ℕ) (S : Finset ((ℤ × ℤ) × Fin 6))
    {α : (ℤ × ℤ) × Fin 6 → ℝ} (hα : ∀ idx, idx ∉ S → α idx = 0)
    (lam : ℝ × ℝ) (n : ℕ) :
    (∫ x : ℝ × ℝ,
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
        (hexScalarDensity ((hexCellStep m)^[n] α) x : ℂ)) =
    ∑ s : Fin 6,
      (Matrix.mulVec (fourierMatrixHex m lam ^ n)
        (fun s₀ : Fin 6 ↦ ∑ idx ∈ S,
          if idx.2 = s₀ then
            ((α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
               (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
          else 0) s) * hexShapeFactor s lam := by
  have hsupp : ∀ idx, idx ∉ hexSupportIter m S n → ((hexCellStep m)^[n] α) idx = 0 :=
    fun idx hnot ↦ hexCellStep_iterate_eq_zero_of_not_mem m hα n hnot
  have hfun_eq : (fun x : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
        (hexScalarDensity ((hexCellStep m)^[n] α) x : ℂ)) =
      fun x : ℝ × ℝ ↦ ∑ idx ∈ hexSupportIter m S n,
        ((((hexCellStep m)^[n] α) idx : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
            (((hexTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) := by
    ext x
    rw [hexScalarDensity_eq_finset_sum hsupp x]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  have hint_term : ∀ idx : (ℤ × ℤ) × Fin 6,
      Integrable (fun x : ℝ × ℝ ↦
        ((((hexCellStep m)^[n] α) idx : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
            (((hexTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))) volume :=
    fun idx ↦ (integrable_hexTile_exp_mul idx lam).const_mul _
  rw [hfun_eq, integral_finset_sum_hex _ fun idx _ ↦ hint_term idx]
  have hterm_val : ∀ idx : (ℤ × ℤ) × Fin 6,
      (∫ x : ℝ × ℝ,
        ((((hexCellStep m)^[n] α) idx : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
            (((hexTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))) =
      ((((hexCellStep m)^[n] α) idx : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
           (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2)) *
        hexShapeFactor idx.2 lam := fun idx ↦ by
    rw [integral_const_mul]
    have hind_eq : (fun x : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) *
          (((hexTile idx).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) =
        (hexTile idx).indicator (fun x : ℝ × ℝ ↦
          Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ)))) := by
      ext x
      by_cases hx : x ∈ hexTile idx
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hind_eq, MeasureTheory.integral_indicator (measurableSet_hexTile idx),
      integral_hexTile_exp, mul_assoc]
  rw [Finset.sum_congr rfl fun idx _ ↦ hterm_val idx]
  have hcomp := fourier_hexCellStep_iterate_components m S hα lam n
  have hsplit_idx : ∀ idx : (ℤ × ℤ) × Fin 6,
      ((((hexCellStep m)^[n] α) idx : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
           (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2)) *
        hexShapeFactor idx.2 lam =
      ∑ s : Fin 6,
        (if idx.2 = s then
          ((((hexCellStep m)^[n] α) idx : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((lam.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
               (lam.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
        else 0) * hexShapeFactor s lam := fun idx ↦ by
    rw [Finset.sum_eq_single idx.2
      (fun s _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp
  simp_rw [hsplit_idx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, congrFun hcomp s]

/-! ### 4. End-to-End Rescaled Continuous 2D Hexagon Diffusion CLT -/

/-- End-to-end rescaled `n`-step continuous 2D Fourier Central Limit Theorem on the odd-`Λ` regular
hexagonal tiling (`Λ = 2m + 1`, `1 ≤ m`): for any finitely supported initial sector weights `α`
supported in `S`, the rescaled 2D Fourier transform of the `n`-step spatial pushforward density
`hexScalarDensity ((hexCellStep m)^[n] α)` (corresponding to `Measure.map ((hexMap (2*m+1))^[n])`)
converges as `n → ∞` to `exp(-hexEffDiffCoeff m * ‖λ‖²) * ∫_{ℝ²} hexScalarDensity α(x) dx`. -/
theorem tendsto_fourier_hex_evolution_rescaled (m : ℕ) (hm : 1 ≤ m)
    (S : Finset ((ℤ × ℤ) × Fin 6)) {α : (ℤ × ℤ) × Fin 6 → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (lam : ℝ × ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x : ℝ × ℝ,
          Complex.exp (Complex.I *
            (((lam.1 / Real.sqrt n : ℝ) : ℂ) * (x.1 : ℂ) +
             ((lam.2 / Real.sqrt n : ℝ) : ℂ) * (x.2 : ℂ))) *
            (hexScalarDensity ((hexCellStep m)^[n] α) x : ℂ))
      atTop
      (nhds (Complex.exp (-(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) *
        ((∫ x : ℝ × ℝ, hexScalarDensity α x : ℝ) : ℂ))) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ by
      have hb : max b 0 ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hb⟩
  have hlam_n : Tendsto (fun n : ℕ ↦ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
      atTop (nhds (0, 0)) :=
    (tendsto_const_nhds.div_atTop hsqrt).prodMk_nhds (tendsto_const_nhds.div_atTop hsqrt)
  let c₀ : Fin 6 → ℂ := fun s ↦ ∑ idx ∈ S, if idx.2 = s then ((α idx : ℝ) : ℂ) else 0
  let v₀ : (ℝ × ℝ) → Fin 6 → ℂ := fun ξ s ↦
    ∑ idx ∈ S, if idx.2 = s then
      ((α idx : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((ξ.1 : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
         (ξ.2 : ℂ) * (hexCenter idx.1.1 idx.1.2).2))
    else 0
  have hv₀_cont : ∀ s : Fin 6, Continuous (fun ξ : ℝ × ℝ ↦ v₀ ξ s) := fun s ↦
    continuous_finset_sum_hex _ fun idx _ ↦ by
      by_cases hs : idx.2 = s
      · simp only [hs, ↓reduceIte]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (((Complex.continuous_ofReal.comp continuous_fst).mul
            continuous_const).add ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const))))
      · simp only [hs, ↓reduceIte]
        exact continuous_const
  have hv₀_zero : ∀ s : Fin 6, v₀ (0, 0) s = c₀ s := fun s ↦ by
    dsimp [v₀, c₀]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> simp
  have hv₀_lim : ∀ s : Fin 6,
      Tendsto (fun n : ℕ ↦ v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s)
        atTop (nhds (c₀ s)) := fun s ↦ by
    rw [← hv₀_zero s]
    exact ((hv₀_cont s).tendsto (0, 0)).comp hlam_n
  have hmatrix_bound : ∀ (n : ℕ) (s' s : Fin 6),
      ‖(fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n) s' s‖ ≤ 1 := by
    intro n
    have hstep1 : ∀ (ξ : ℝ × ℝ) (s : Fin 6),
        ∑ s' : Fin 6, ‖fourierMatrixHex m ξ s' s‖ ≤ 1 := fun ξ s ↦ by
      let phase : (ℤ × ℤ) × Fin 6 → ℂ := fun item ↦ Complex.exp (Complex.I *
        ((ξ.1 * (hexCenter item.1.1 item.1.2).1 +
          ξ.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ))
      have hlist_bd : ∀ l : List ((ℤ × ℤ) × Fin 6),
          ∑ s' : Fin 6, ‖(l.map fun item ↦ if item.2 = s' then phase item else 0).sum‖ ≤
            (l.length : ℝ) := fun l ↦ by
        induction l with
        | nil => simp
        | cons it l' ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have htri : ∑ s' : Fin 6,
              ‖(if it.2 = s' then phase it else 0) +
                (l'.map fun item ↦ if item.2 = s' then phase item else 0).sum‖ ≤
              ∑ s' : Fin 6,
                (‖if it.2 = s' then phase it else 0‖ +
                 ‖(l'.map fun item ↦ if item.2 = s' then phase item else 0).sum‖) :=
            Finset.sum_le_sum fun s' _ ↦ norm_add_le _ _
          have hhead : ∑ s' : Fin 6, ‖if it.2 = s' then phase it else 0‖ = 1 := by
            rw [Finset.sum_eq_single it.2
              (fun s' _ hne ↦ by simp [hne.symm])
              (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
            simp only [↓reduceIte, phase]
            have hre : (Complex.I *
                ((ξ.1 * (hexCenter it.1.1 it.1.2).1 +
                  ξ.2 * (hexCenter it.1.1 it.1.2).2 : ℝ) : ℂ)).re = 0 := by simp
            rw [Complex.norm_exp, hre, Real.exp_zero]
          rw [Finset.sum_add_distrib, hhead] at htri
          linarith
      have hcL : ‖(1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ))‖ =
          1 / ((2 * (m : ℝ) + 1) ^ 2) := by
        have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 := by positivity
        rw [one_div, norm_inv, show ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ) =
          (((2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div]
      calc ∑ s' : Fin 6, ‖fourierMatrixHex m ξ s' s‖
          = (1 / ((2 * (m : ℝ) + 1) ^ 2)) * ∑ s' : Fin 6,
              ‖((hexShifts m s).map fun item ↦ if item.2 = s' then Complex.exp (Complex.I *
                ((ξ.1 * (hexCenter item.1.1 item.1.2).1 +
                  ξ.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0).sum‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [fourierMatrixHex_apply, norm_mul, hcL]
        _ ≤ (1 / ((2 * (m : ℝ) + 1) ^ 2)) * ((hexShifts m s).length : ℝ) :=
            mul_le_mul_of_nonneg_left (hlist_bd (hexShifts m s)) (by positivity)
        _ = 1 := by
            rw [hexShifts_length]
            have hne : (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            push_cast
            field_simp [hne]
    have hpow_col : ∀ (k : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ),
        (∀ s : Fin 6, ∑ s' : Fin 6, ‖M s' s‖ ≤ 1) →
        ∀ s : Fin 6, ∑ s' : Fin 6, ‖(M ^ k) s' s‖ ≤ 1 := by
      intro k M hM
      induction k with
      | zero =>
        intro s; fin_cases s <;> simp [Fin.sum_univ_six]
      | succ r ih =>
        intro s
        rw [pow_succ]
        calc ∑ s' : Fin 6, ‖(M ^ r * M) s' s‖
            = ∑ s' : Fin 6, ‖∑ l : Fin 6, (M ^ r) s' l * M l s‖ := by
              refine Finset.sum_congr rfl fun s' _ ↦ by rw [Matrix.mul_apply]
          _ ≤ ∑ s' : Fin 6, ∑ l : Fin 6, ‖(M ^ r) s' l‖ * ‖M l s‖ :=
              Finset.sum_le_sum fun s' _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul])
          _ = ∑ l : Fin 6, (∑ s' : Fin 6, ‖(M ^ r) s' l‖) * ‖M l s‖ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]
          _ ≤ ∑ l : Fin 6, 1 * ‖M l s‖ :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (ih l) (norm_nonneg _)
          _ ≤ 1 := by simpa using hM s
    intro s' s
    have hcol := hpow_col n (fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
      (hstep1 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) s
    exact (Finset.single_le_sum (f := fun s' ↦ ‖(fourierMatrixHex m _ ^ n) s' s‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s')).trans hcol
  let E : ℕ → Matrix (Fin 6) (Fin 6) ℂ := fun n ↦
    fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n
  let w : ℕ → Fin 6 → ℂ := fun n ↦
    Matrix.mulVec (E n) (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
  let u : ℕ → Fin 6 → ℂ := fun n ↦ Matrix.mulVec (E n) c₀
  have hw_u_diff : ∀ s' : Fin 6, Tendsto (fun n : ℕ ↦ w n s' - u n s') atTop (nhds 0) :=
    fun s' ↦ by
    have hdiff_eq : ∀ n : ℕ, w n s' - u n s' =
        ∑ s : Fin 6, E n s' s * (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s - c₀ s) := by
      intro n
      dsimp [w, u, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hlim0 : ∀ s : Fin 6, Tendsto (fun n : ℕ ↦
        v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s - c₀ s) atTop (nhds 0) := fun s ↦
      sub_self (c₀ s) ▸ (hv₀_lim s).sub tendsto_const_nhds
    have hterm_lim : ∀ s : Fin 6, Tendsto (fun n : ℕ ↦
        E n s' s * (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s - c₀ s))
        atTop (nhds 0) := fun s ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim0 s) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right, norm_mul]
      have hdn : ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s - c₀ s‖ < ε := by
        simpa [dist_zero_right] using hN n hn
      calc ‖E n s' s‖ * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s - c₀ s‖
          ≤ 1 * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s - c₀ s‖ :=
            mul_le_mul_of_nonneg_right (hmatrix_bound n s' s) (norm_nonneg _)
        _ < ε := by linarith
    have hsum6 : Tendsto (fun n : ℕ ↦ ∑ s : Fin 6,
        E n s' s * (v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s - c₀ s))
        atTop (nhds 0) := by
      simp_rw [Fin.sum_univ_six]
      simpa using (((((hterm_lim 0).add (hterm_lim 1)).add (hterm_lim 2)).add
        (hterm_lim 3)).add (hterm_lim 4)).add (hterm_lim 5)
    exact hsum6.congr fun n ↦ (hdiff_eq n).symm
  have hspec := tendsto_fourier_hex_rescaled m hm lam c₀
  have hw_sum : Tendsto (fun n : ℕ ↦ ∑ s' : Fin 6, w n s') atTop
      (nhds (Complex.exp (-(hexEffDiffCoeff m : ℂ) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) * ∑ s : Fin 6, c₀ s)) := by
    have hdiff_sum : Tendsto (fun n : ℕ ↦ ∑ s' : Fin 6, (w n s' - u n s')) atTop (nhds 0) := by
      simp_rw [Fin.sum_univ_six]
      simpa using (((((hw_u_diff 0).add (hw_u_diff 1)).add (hw_u_diff 2)).add
        (hw_u_diff 3)).add (hw_u_diff 4)).add (hw_u_diff 5)
    simpa only [zero_add] using (hdiff_sum.add hspec).congr fun n ↦ by
      dsimp only [w, u, E]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      ring
  have hphi_lim : ∀ s : Fin 6,
      Tendsto (fun n : ℕ ↦ hexShapeFactor s (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
        atTop (nhds (triHeight : ℂ)) := fun s ↦ by
    rw [← hexShapeFactor_zero s]
    exact ((continuous_hexShapeFactor s).tendsto (0, 0)).comp hlam_n
  have hmain_comb : Tendsto (fun n : ℕ ↦
      ∑ s : Fin 6, w n s * hexShapeFactor s (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) atTop
      (nhds ((Complex.exp (-(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) *
        ∑ s : Fin 6, c₀ s) * (triHeight : ℂ))) := by
    have h_bd : ∀ (s' : Fin 6) (n : ℕ), ‖w n s'‖ ≤ ∑ idx ∈ S, ‖α idx‖ := fun s' n ↦ by
      dsimp [w, Matrix.mulVec, dotProduct]
      have hv_sum : ∑ s : Fin 6, ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s‖ ≤
          ∑ idx ∈ S, ‖α idx‖ := by
        calc ∑ s : Fin 6, ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s‖
            ≤ ∑ s : Fin 6, ∑ idx ∈ S, if idx.2 = s then ‖α idx‖ else 0 := by
              refine Finset.sum_le_sum fun s _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
              split_ifs
              · rw [norm_mul, Complex.norm_real]
                have hre : (Complex.I *
                    (((lam.1 / Real.sqrt n : ℝ) : ℂ) * (hexCenter idx.1.1 idx.1.2).1 +
                     ((lam.2 / Real.sqrt n : ℝ) : ℂ) * (hexCenter idx.1.1 idx.1.2).2)).re =
                    0 := by simp
                rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
              · simp
          _ = ∑ idx ∈ S, ∑ s : Fin 6, if idx.2 = s then ‖α idx‖ else 0 := Finset.sum_comm
          _ = ∑ idx ∈ S, ‖α idx‖ := by
              refine Finset.sum_congr rfl fun idx _ ↦ ?_
              rw [Finset.sum_eq_single idx.2
                (fun s _ hne ↦ by simp [hne.symm])
                (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
              simp
      calc ‖∑ s : Fin 6, E n s' s * v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s‖
          ≤ ∑ s : Fin 6, ‖E n s' s‖ * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by rw [norm_mul])
        _ ≤ ∑ s : Fin 6, 1 * ‖v₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s‖ :=
            Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_right (hmatrix_bound n s' s) (norm_nonneg _)
        _ ≤ ∑ idx ∈ S, ‖α idx‖ := by simpa using hv_sum
    have hd_phi : ∀ s : Fin 6, Tendsto (fun n : ℕ ↦
        w n s * (hexShapeFactor s (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) - (triHeight : ℂ)))
        atTop (nhds 0) := fun s ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := (∑ idx ∈ S, ‖α idx‖) + 1
      have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        zero_lt_one
      have hsub : Tendsto (fun n : ℕ ↦
          hexShapeFactor s (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) - (triHeight : ℂ))
          atTop (nhds 0) := sub_self (triHeight : ℂ) ▸ (hphi_lim s).sub tendsto_const_nhds
      rw [Metric.tendsto_atTop] at hsub
      obtain ⟨N, hN⟩ := hsub (ε / M) (div_pos hε hM)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right, norm_mul]
      have hMle : ‖w n s‖ < M := lt_of_le_of_lt (h_bd s n) (lt_add_one _)
      have hdn : ‖hexShapeFactor s (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) -
          (triHeight : ℂ)‖ < ε / M := by simpa [dist_zero_right] using hN n hn
      calc ‖w n s‖ * ‖hexShapeFactor s _ - (triHeight : ℂ)‖
          ≤ M * ‖hexShapeFactor s _ - (triHeight : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hMle.le (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hdn hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    have hhd_sum : Tendsto (fun n : ℕ ↦ ∑ s : Fin 6,
        w n s * (hexShapeFactor s (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) - (triHeight : ℂ)))
        atTop (nhds 0) := by
      simp_rw [Fin.sum_univ_six]
      simpa using (((((hd_phi 0).add (hd_phi 1)).add (hd_phi 2)).add
        (hd_phi 3)).add (hd_phi 4)).add (hd_phi 5)
    have hcomb := hhd_sum.add (hw_sum.mul_const (triHeight : ℂ))
    simpa only [zero_add] using hcomb.congr fun n ↦ by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hint_init : ((∫ x : ℝ × ℝ, hexScalarDensity α x : ℝ) : ℂ) =
      (∑ s : Fin 6, c₀ s) * (triHeight : ℂ) := by
    have hfun_eq : (fun x : ℝ × ℝ ↦ hexScalarDensity α x) =
        fun x : ℝ × ℝ ↦ ∑ idx ∈ S, α idx * (hexTile idx).indicator (fun _ ↦ 1) x := by
      ext x; exact hexScalarDensity_eq_finset_sum hα x
    have hint_tile : ∀ idx : (ℤ × ℤ) × Fin 6,
        Integrable (fun x : ℝ × ℝ ↦ α idx * (hexTile idx).indicator (fun _ ↦ 1) x) volume :=
      fun idx ↦
        ((integrableOn_const (by
          rw [volume_hexTile]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          (measurableSet_hexTile idx)).const_mul _
    rw [hfun_eq, integral_finset_sum_hex _ fun idx _ ↦ hint_tile idx]
    have htri_nn : 0 ≤ triHeight := by rw [triHeight_def]; positivity
    have hterm : ∀ idx ∈ S,
        (∫ x : ℝ × ℝ, α idx * (hexTile idx).indicator (fun _ ↦ (1 : ℝ)) x) =
        α idx * triHeight := fun idx _ ↦ by
      rw [integral_const_mul, integral_indicator (measurableSet_hexTile idx)]
      simp [Measure.real, volume_hexTile, htri_nn]
    rw [Finset.sum_congr rfl hterm]
    push_cast
    have hsplit : ∀ idx : (ℤ × ℤ) × Fin 6,
        (α idx : ℂ) * (triHeight : ℂ) =
        (∑ s : Fin 6, if idx.2 = s then ((α idx : ℝ) : ℂ) else 0) * (triHeight : ℂ) := fun idx ↦ by
      rw [Finset.sum_eq_single idx.2
        (fun s _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp
    simp_rw [hsplit]
    rw [← Finset.sum_mul, Finset.sum_comm]
  rw [hint_init, ← mul_assoc]
  refine hmain_comb.congr fun n ↦ ?_
  exact (fourier_hexScalarDensity_iterate m S hα (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) n).symm

/-- End-to-end rescaled `n`-step continuous 2D Fourier Central Limit Theorem for the `Λ = 3`
(`m = 1`) regular hexagonal tiling directly on `hexScalarDensity ((hexCellStep 1)^[n] α)`,
with diffusion coefficient `2` matching `tendsto_fourier_hex3_rescaled`. -/
theorem tendsto_fourier_hex3_evolution_rescaled
    (S : Finset ((ℤ × ℤ) × Fin 6)) {α : (ℤ × ℤ) × Fin 6 → ℝ}
    (hα : ∀ idx, idx ∉ S → α idx = 0) (lam : ℝ × ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x : ℝ × ℝ,
          Complex.exp (Complex.I *
            (((lam.1 / Real.sqrt n : ℝ) : ℂ) * (x.1 : ℂ) +
             ((lam.2 / Real.sqrt n : ℝ) : ℂ) * (x.2 : ℂ))) *
            (hexScalarDensity ((hexCellStep 1)^[n] α) x : ℂ))
      atTop
      (nhds (Complex.exp (-(2 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) *
        ((∫ x : ℝ × ℝ, hexScalarDensity α x : ℝ) : ℂ))) := by
  have h := tendsto_fourier_hex_evolution_rescaled 1 le_rfl S hα lam
  rwa [hexEffDiffCoeff_one] at h

end Papers.arxiv_2501_00182

end

