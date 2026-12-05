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
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.PlanarRestriction
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Decoupling

import PaperLib.Analysis.Fourier.HyperbolicParaboloid.BoxProjection
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Main Iteration, Theorem 1.3, Theorem 1.2, and Planar-to-3D Corollaries

Iterative decoupling bootstrap and main theorems of `arXiv:2503.14276v1`:

* `Papers.arxiv_2503_14276.conjecture_1_1_for`, `Papers.arxiv_2503_14276.conjecture_1_1`:
  Conjecture 1.1, the Fourier restriction conjecture for the
  (hyperbolic) paraboloid.
* `Papers.arxiv_2503_14276.theorem_1_3_for`, `Papers.arxiv_2503_14276.theorem_1_3`,
  `Papers.arxiv_2503_14276.theorem_1_3_elliptic`: Theorem 1.3 for a
  fixed sign vector, for all sign vectors in `ℝ^{2 * m + 1}`, and for the elliptic paraboloid.
* `Papers.arxiv_2503_14276.theorem_1_2`: Theorem 1.2, unconditional
  Bourgain–Demeter `ℓ^p(L^p)` decoupling `HpLpDecouplingAt m` for `m ≥ 1`.
* `Papers.arxiv_2503_14276.decoupling_r3_of_fefferman`: alternative proof of `ℓ^p(L^p)`
  decoupling in `ℝ³` (`HpLpDecouplingAt 2`, `2 ≤ p ≤ 4`) from Fefferman's planar restriction
  theorem `hyperbolicParaboloidRestrictionConjectureAt_one` and `theorem_1_3`.
* `Papers.arxiv_2503_14276.isAnisotropicLpDecoupling_schwartz`,
  `Papers.arxiv_2503_14276.theorem_1_2_schwartz`,
  `Papers.arxiv_2503_14276.theorem_1_3_schwartz`: literal Fourier integral `(1.4)`
  formulation on Schwartz functions `𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)`.
* `Papers.arxiv_2503_14276.main_theorem_witness`,
  `Papers.arxiv_2503_14276.prop_2_1_lemma_2_2_witness`: concrete non-vacuity and
  Hessian-indefiniteness witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14276v1`):
* Section 1: Conjecture 1.1, `(1.4)`, Theorem 1.2,
  Theorem 1.3, and the `d = 2` (`ℝ³`) Fefferman consequence
  (`main.tex:301-302`).
* Section 2: Proof of Theorem 1.3 by iterating Lemma 2.2 (`main.tex:350-387`).

## Formalization Notes

* `main.tex:372-386` iterates with step `ε` `⌊ε⁻¹ / 2⌋` times starting from `α₁`: this lands
  at `α_{K+1}` whose lead block exceeds `1 / 2`, and passing from `α_K` to `(1/2, ..., 1/2)` by
  triangle + Hölder exceeds the stated exponent budget whenever `ε⁻¹ / 2 ∉ ℤ`. The proof here
  picks `K : ℕ` (`1 ≤ K`) and steps by `δ := 1 / (2 * K)` so that `K * δ = 1 / 2` holds
  identically and every intermediate step satisfies `a₁ ≤ 1 / 2` (see `Errata.lean` and
  `README.md`).
-/

public section
noncomputable section
namespace Papers.arxiv_2503_14276

open MeasureTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap FourierTransform

/-! ### Helper estimates for finite-overlap global summation -/

private theorem card_Icc_ceil_sub_one_floor_add_one_le_three (s : ℝ) :
    (Finset.Icc ⌈s - 1⌉ ⌊s + 1⌋).card ≤ 3 := by
  rw [Int.card_Icc]
  have hup : (⌊s + 1⌋ : ℝ) ≤ s + 1 := Int.floor_le (s + 1)
  have hlow : s - 1 ≤ (⌈s - 1⌉ : ℝ) := Int.le_ceil (s - 1)
  have hcast : ((⌊s + 1⌋ - ⌈s - 1⌉ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by push_cast; linarith
  exact Int.toNat_le.mpr (by have := Int.cast_lt.mp hcast; omega)

private theorem ennreal_rpow_sum_mul {ι : Type*} (s : Finset ι) (d : ℝ≥0∞) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, (d * f i) ^ p) ^ (1 / p) = d * (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hsum : (∑ i ∈ s, (d * f i) ^ p) = d ^ p * ∑ i ∈ s, f i ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ENNReal.mul_rpow_of_nonneg d (f i) hp.le
  rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private theorem gridCollection_overlap_card_le {d : ℕ} {v α β : Fin d → ℝ}
    (hαβ : ∀ k, α k ≤ β k) {R : ℝ} (hR : 1 ≤ R)
    {θ : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hθ : θ ∈ hpGridCollection v β R)
    (P : Set (EuclideanSpace ℝ (Fin (d + 1))) → Prop) [DecidablePred P]
    (hP : ∀ τ, P τ → (τ ∩ θ).Nonempty) :
    ((hpGridCollection v α R).filter P).card ≤ 3 ^ d := by
  classical
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨e, _, rfl⟩ := (mem_hpGridCollection_iff hR_pos).mp hθ
  let c_of : Set (EuclideanSpace ℝ (Fin (d + 1))) → Fin d → ℤ := fun τ ↦
    if h : τ ∈ hpGridCollection v α R then ((mem_hpGridCollection_iff hR_pos).mp h).choose else 0
  have hc_eq : ∀ τ (hτ : τ ∈ hpGridCollection v α R),
      τ = hpGridPiece v α R (c_of τ) := fun τ hτ ↦ by
    dsimp only [c_of]; split_ifs
    exact ((mem_hpGridCollection_iff hR_pos).mp hτ).choose_spec.2
  let J : Finset (Fin d → ℤ) := Fintype.piFinset fun k : Fin d ↦
    let w := (e k : ℝ) * R ^ (α k - β k)
    Finset.Icc ⌈w - 1⌉ ⌊w + 1⌋
  have hsub : ((hpGridCollection v α R).filter P) ⊆ J.image (hpGridPiece v α R) := by
    intro τ hτ
    obtain ⟨hτ𝓤, hPτ⟩ := Finset.mem_filter.mp hτ
    obtain ⟨ξ, hξτ, hξθ⟩ := hP τ hPτ
    refine Finset.mem_image.mpr ⟨c_of τ, Fintype.mem_piFinset.mpr fun k ↦
      Finset.mem_Icc.mpr ?_, (hc_eq τ hτ𝓤).symm⟩
    have hc_box := (mem_hpGridPiece_iff.mp (hc_eq τ hτ𝓤 ▸ hξτ)).1 k
    have he_box := (mem_hpGridPiece_iff.mp hξθ).1 k
    rw [hpHorizProj_apply, Set.mem_Icc] at hc_box he_box
    have hpos : 0 < R ^ (α k) := Real.rpow_pos_of_pos hR_pos _
    have hc_lo := mul_le_mul_of_nonneg_right hc_box.1 hpos.le
    have hc_hi := mul_le_mul_of_nonneg_right hc_box.2 hpos.le
    have he_lo := mul_le_mul_of_nonneg_right he_box.1 hpos.le
    have he_hi := mul_le_mul_of_nonneg_right he_box.2 hpos.le
    have hpow_a : R ^ (-α k) * R ^ (α k) = 1 := by
      rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
    have hpow_ba : R ^ (-β k) * R ^ (α k) = R ^ (α k - β k) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    simp only [mul_assoc, hpow_a, hpow_ba, mul_one] at hc_lo hc_hi he_lo he_hi
    have hrpow_le1 : R ^ (α k - β k) ≤ 1 := by
      simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hR (sub_nonpos.mpr (hαβ k))
    have he_add : ((e k : ℝ) + 1) * R ^ (α k - β k) ≤ (e k : ℝ) * R ^ (α k - β k) + 1 := by
      nlinarith
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  calc ((hpGridCollection v α R).filter P).card
      ≤ (J.image (hpGridPiece v α R)).card := Finset.card_le_card hsub
    _ ≤ J.card := Finset.card_image_le
    _ = ∏ k : Fin d, (Finset.Icc ⌈(e k : ℝ) * R ^ (α k - β k) - 1⌉
          ⌊(e k : ℝ) * R ^ (α k - β k) + 1⌋).card := Fintype.card_piFinset _
    _ ≤ ∏ _k : Fin d, 3 :=
        Finset.prod_le_prod fun _ _ ↦ card_Icc_ceil_sub_one_floor_add_one_le_three _
    _ = 3 ^ d := by simp

private theorem ennreal_grid_sum_comm_bound {d : ℕ} {v α β : Fin d → ℝ}
    (hαβ : ∀ k, α k ≤ β k) {R : ℝ} (hR : 1 ≤ R)
    (P : Set (EuclideanSpace ℝ (Fin (d + 1))) → Set (EuclideanSpace ℝ (Fin (d + 1))) → Prop)
    [∀ τ θ, Decidable (P τ θ)]
    (hP : ∀ τ θ, P τ θ → (τ ∩ θ).Nonempty)
    (a_lhs : {τ // τ ∈ hpGridCollection v α R} → ℝ≥0∞)
    (g : {τ // τ ∈ hpGridCollection v α R} → {θ // θ ∈ hpGridCollection v β R} → ℝ≥0∞)
    (f_rhs : {θ // θ ∈ hpGridCollection v β R} → ℝ≥0∞)
    (D_s C_s_pow : ℝ≥0∞)
    (hterm : ∀ τ : {τ // τ ∈ hpGridCollection v α R},
      a_lhs τ ≤ D_s * ∑ θ ∈ (hpGridCollection v β R).attach,
        if P τ.1 θ.1 then g τ θ else 0)
    (hstrip : ∀ τ : {τ // τ ∈ hpGridCollection v α R},
      ∀ θ : {θ // θ ∈ hpGridCollection v β R}, g τ θ ≤ C_s_pow * f_rhs θ) :
    ∑ τ ∈ (hpGridCollection v α R).attach, a_lhs τ ≤
      D_s * (((3 ^ d : ℕ) : ℝ≥0∞) * C_s_pow *
        ∑ θ ∈ (hpGridCollection v β R).attach, f_rhs θ) := by
  classical
  let 𝓤 := hpGridCollection v α R
  let 𝓥 := hpGridCollection v β R
  calc ∑ τ ∈ 𝓤.attach, a_lhs τ
      ≤ ∑ τ ∈ 𝓤.attach, D_s * ∑ θ ∈ 𝓥.attach, if P τ.1 θ.1 then g τ θ else 0 :=
        Finset.sum_le_sum fun τ _ ↦ hterm τ
    _ = D_s * ∑ τ ∈ 𝓤.attach, ∑ θ ∈ 𝓥.attach, if P τ.1 θ.1 then g τ θ else 0 :=
        (Finset.mul_sum _ _ _).symm
    _ = D_s * ∑ θ ∈ 𝓥.attach, ∑ τ ∈ 𝓤.attach, if P τ.1 θ.1 then g τ θ else 0 := by
        rw [Finset.sum_comm]
    _ ≤ D_s * ∑ θ ∈ 𝓥.attach, ((3 ^ d : ℕ) : ℝ≥0∞) * (C_s_pow * f_rhs θ) := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun θ _ ↦ ?_)
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum fun τ _ ↦ hstrip τ θ).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul' (Nat.cast_le.mpr ?_) le_rfl
        have hmap_sub :
            (𝓤.attach.filter (fun τ ↦ P τ.1 θ.1)).image Subtype.val ⊆ 𝓤.filter (P · θ.1) := by
          intro τ hτ
          rcases Finset.mem_image.mp hτ with ⟨w, hw, rfl⟩
          exact Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact (Finset.card_le_card hmap_sub).trans
          (gridCollection_overlap_card_le hαβ hR θ.2 (P · θ.1) fun τ h ↦ hP τ θ.1 h)
    _ = D_s * (((3 ^ d : ℕ) : ℝ≥0∞) * C_s_pow * ∑ θ ∈ 𝓥.attach, f_rhs θ) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ ↦ by ring

/-! ### Global summation step, base case, and final scale monotonicity -/

private theorem global_step_of_piece_step {m : ℕ} {v α β : Fin (2 * m) → ℝ}
    {p E_n Δ : ℝ} (hp1 : 1 < p) (hαβ : ∀ k, α k ≤ β k)
    (hprev : IsAnisotropicLpDecoupling v α p E_n)
    (hstep : ∃ C_s : ℝ, 0 < C_s ∧
      ∀ {R : ℝ}, 1 ≤ R →
        ∀ {τ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))},
          τ ∈ hpGridCollection v α R →
          ∀ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))),
            HasFourierSupport τ G →
              eLpNorm G (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (C_s * R ^ Δ) *
                  (∑ θ ∈ (hpGridCollection v β R).attach,
                    eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) G)
                      (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) :
    IsAnisotropicLpDecoupling v β p (E_n + Δ) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  rw [isAnisotropicLpDecoupling_iff] at hprev ⊢
  obtain ⟨C_prev, hCprev_pos, hdec_prev⟩ := hprev
  obtain ⟨C_s, hCs_pos, hpiece⟩ := hstep
  obtain ⟨C_strip, hCstrip_pos, hCstrip⟩ := exists_eLpNorm_freqProj_hpCoordStrip_le (d := 2 * m + 1)
    (p := ENNReal.ofReal p) (ENNReal.one_lt_ofReal.mpr hp1) ENNReal.ofReal_ne_top
  let C_tot : ℝ := C_prev * C_s * (C_strip : ℝ) * ((3 ^ (2 * m) : ℕ) : ℝ) ^ (1 / p)
  have hCtot_pos : 0 < C_tot := by
    dsimp [C_tot]
    have hCs : (0 : ℝ) < C_strip := NNReal.coe_pos.mpr hCstrip_pos
    positivity
  refine ⟨C_tot, hCtot_pos, fun {R} hR F hF ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let 𝓤 := hpGridCollection v α R
  let 𝓥 := hpGridCollection v β R
  let c_of : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) → Fin (2 * m) → ℤ := fun τ ↦
    if h : τ ∈ 𝓤 then ((mem_hpGridCollection_iff hR_pos).mp h).choose else 0
  have hc_eq : ∀ τ (hτ : τ ∈ 𝓤), τ = hpGridPiece v α R (c_of τ) := fun τ hτ ↦ by
    dsimp only [c_of]; split_ifs
    exact ((mem_hpGridCollection_iff hR_pos).mp hτ).choose_spec.2
  let a_lhs : 𝓤 → ℝ≥0∞ := fun τ ↦
    eLpNorm (freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) F)
      (ENNReal.ofReal p) volume ^ p
  let g_pair : 𝓤 → 𝓥 → ℝ≥0∞ := fun τ θ ↦
    eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2)
      (freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) F))
      (ENNReal.ofReal p) volume ^ p
  let f_rhs : 𝓥 → ℝ≥0∞ := fun θ ↦
    eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
      (ENNReal.ofReal p) volume ^ p
  have hterm_pow : ∀ τ : 𝓤,
      a_lhs τ ≤ ENNReal.ofReal (C_s * R ^ Δ) ^ p *
        ∑ θ ∈ 𝓥.attach, if (τ.1 ∩ θ.1).Nonempty then g_pair τ θ else 0 := by
    intro τ
    let Fτ := freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) F
    have hFτ_supp : HasFourierSupport τ.1 Fτ :=
      hasFourierSupport_freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) F
    have hpow := ENNReal.rpow_le_rpow (hpiece hR τ.2 Fτ hFτ_supp) hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    refine hpow.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hne : (τ.1 ∩ θ.1).Nonempty
    · simp [hne, g_pair, Fτ]
    · simp only [hne, ↓reduceIte]
      have hemp : θ.1 ∩ τ.1 = ∅ := by
        rw [Set.inter_comm]
        exact Set.not_nonempty_iff_eq_empty.mp hne
      have hdisj : volume (θ.1 ∩ τ.1) = 0 := by rw [hemp, measure_empty]
      have h0 : freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) Fτ = 0 :=
        freqProj_eq_zero_of_disjoint (measurableSet_of_mem_hpGridCollection θ.2) hFτ_supp hdisj
      rw [h0, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume), eLpNorm_zero,
        ENNReal.zero_rpow_of_pos hp_pos]
  have hproj_bound : ∀ τ : 𝓤, ∀ θ : 𝓥, g_pair τ θ ≤ (C_strip : ℝ≥0∞) ^ p * f_rhs θ := by
    intro τ θ
    let Fθ := freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F
    have hcomm : freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2)
          (freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) F) =
        freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) Fθ :=
      ContinuousLinearMap.ext_iff.mp (freqProj_comp_comm _ _ _ _) F
    let I₀ : Finset (Fin (2 * m + 1)) := Finset.univ.map Fin.castSuccEmb
    let a₀ : Fin (2 * m + 1) → ℝ := Fin.snoc (fun i ↦ (c_of τ.1 i : ℝ) * R ^ (-α i)) 0
    let b₀ : Fin (2 * m + 1) → ℝ := Fin.snoc (fun i ↦ ((c_of τ.1 i : ℝ) + 1) * R ^ (-α i)) 0
    let S_box : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
      {ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) | hpHorizProj ξ ∈ hpGridBox α R (c_of τ.1)}
    have hSbox_eq : S_box = hpCoordStrip I₀ a₀ b₀ := hpGridBox_cyl_eq_hpCoordStrip α R (c_of τ.1)
    have hSbox_meas : MeasurableSet S_box := by
      rw [hSbox_eq]
      exact measurableSet_hpCoordStrip _ _ _
    have hτ_eq : τ.1 = S_box ∩ hpNbhd v R⁻¹ := by
      rw [hc_eq τ.1 τ.2, hpGridPiece_def]
    have hFθ_nbhd : HasFourierSupport (hpNbhd v R⁻¹) Fθ :=
      (hasFourierSupport_freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F).mono
        (subset_hpNbhd_of_mem_hpGridCollection θ.2)
    have hτ_Fθ : freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) Fθ =
        freqProj S_box hSbox_meas Fθ := by
      have hinter := freqProj_freqProj_eq_inter S_box (hpNbhd v R⁻¹) hSbox_meas
        (measurableSet_hpNbhd v R⁻¹) Fθ
      rw [freqProj_eq_self_of_hasFourierSupport (measurableSet_hpNbhd v R⁻¹) hFθ_nbhd] at hinter
      have hproj_eq : freqProj (S_box ∩ hpNbhd v R⁻¹)
            (hSbox_meas.inter (measurableSet_hpNbhd v R⁻¹)) Fθ =
          freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) Fθ := by
        have hc := freqProj_congr_ae
          (hSbox_meas.inter (measurableSet_hpNbhd v R⁻¹))
          (measurableSet_of_mem_hpGridCollection τ.2)
          (by rw [← hτ_eq, symmDiff_self, Set.bot_eq_empty, measure_empty])
        exact congrArg (fun T ↦ T Fθ) hc
      exact (hinter.trans hproj_eq).symm
    have hstrip_le : eLpNorm (freqProj S_box hSbox_meas Fθ) (ENNReal.ofReal p) volume ≤
        (C_strip : ℝ≥0∞) * eLpNorm Fθ (ENNReal.ofReal p) volume := by
      have hc := freqProj_congr_ae hSbox_meas (measurableSet_hpCoordStrip I₀ a₀ b₀)
        (by rw [hSbox_eq, symmDiff_self, Set.bot_eq_empty, measure_empty])
      rw [congrArg (fun T ↦ T Fθ) hc]
      exact hCstrip I₀ a₀ b₀ Fθ
    have hnorm_le : eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2)
          (freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) F))
          (ENNReal.ofReal p) volume ≤
        (C_strip : ℝ≥0∞) * eLpNorm Fθ (ENNReal.ofReal p) volume := by
      rw [hcomm, hτ_Fθ]
      exact hstrip_le
    have hpow := ENNReal.rpow_le_rpow hnorm_le hp_pos.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hpow
  have hsum_all := ennreal_grid_sum_comm_bound hαβ hR (fun τ θ ↦ (τ ∩ θ).Nonempty)
    (fun _ _ h ↦ h) a_lhs g_pair f_rhs (ENNReal.ofReal (C_s * R ^ Δ) ^ p)
    ((C_strip : ℝ≥0∞) ^ p) hterm_pow hproj_bound
  have hsum_rpow := ENNReal.rpow_le_rpow hsum_all (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hsum_rpow
  have hCsR_nn : 0 ≤ C_s * R ^ Δ := mul_nonneg hCs_pos.le (Real.rpow_nonneg hR_pos.le _)
  have hconst_prod :
      ENNReal.ofReal (C_prev * R ^ E_n) *
          (ENNReal.ofReal (C_s * R ^ Δ) *
            (((3 ^ (2 * m) : ℕ) : ℝ≥0∞) ^ (1 / p) * (C_strip : ℝ≥0∞))) =
        ENNReal.ofReal (C_tot * R ^ (E_n + Δ)) := by
    rw [← ENNReal.ofReal_natCast (3 ^ (2 * m)),
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← ENNReal.ofReal_mul hCsR_nn,
      ← ENNReal.ofReal_mul (mul_nonneg hCprev_pos.le (Real.rpow_nonneg hR_pos.le _))]
    congr 1
    dsimp [C_tot]
    rw [Real.rpow_add hR_pos]
    ring
  calc eLpNorm F (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (C_prev * R ^ E_n) * (∑ τ ∈ 𝓤.attach, a_lhs τ) ^ (1 / p) :=
        hdec_prev hR F hF
    _ ≤ ENNReal.ofReal (C_prev * R ^ E_n) *
          (ENNReal.ofReal (C_s * R ^ Δ) *
            (((3 ^ (2 * m) : ℕ) : ℝ≥0∞) ^ (1 / p) * (C_strip : ℝ≥0∞) *
              (∑ θ ∈ 𝓥.attach, f_rhs θ) ^ (1 / p))) :=
          mul_le_mul' le_rfl hsum_rpow
    _ = ENNReal.ofReal (C_tot * R ^ (E_n + Δ)) *
          (∑ θ ∈ 𝓥.attach, f_rhs θ) ^ (1 / p) := by
          rw [← hconst_prod]; ring

private theorem base_case_alphaIter_one {m : ℕ} (v : Fin (2 * m) → ℝ) {p δ : ℝ}
    (hp1 : 1 < p) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    IsAnisotropicLpDecoupling v (alphaIterVec m δ 1) p ((m : ℝ) * (1 - 1 / p) * δ) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have h1p_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := div_le_one_of_le₀ hp1.le hp_pos.le
    linarith
  let C : ℝ := ((5 ^ (2 * m) : ℕ) : ℝ) ^ (1 - 1 / p)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  rw [isAnisotropicLpDecoupling_iff]
  refine ⟨C, hC_pos, fun {R} hR F hF ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hcov : volume (hpNbhd v R⁻¹ \ ⋃ θ ∈ hpGridCollection v (alphaIterVec m δ 1) R, θ) = 0 := by
    rw [hpGridCollection_biUnion_eq v (alphaIterVec m δ 1) hR_pos, Set.sdiff_self, measure_empty]
  have hbound := eLpNorm_le_card_rpow_sum_freqProj hp_ge1 ENNReal.ofReal_ne_top
    (hpGridCollection v (alphaIterVec m δ 1) R)
    (fun _ hθ ↦ measurableSet_of_mem_hpGridCollection hθ)
    (fun _ h1 _ h2 hne ↦ volume_inter_eq_zero_of_ne_mem_hpGrid h1 h2 hne) hcov hF
  rw [ENNReal.toReal_ofReal hp_pos.le] at hbound
  have hcard : ((hpGridCollection v (alphaIterVec m δ 1) R).card : ℝ) ≤
      ((5 ^ (2 * m) : ℕ) : ℝ) * R ^ ((m : ℝ) * δ) := by
    have hle := card_hpGridCollection_le v
      (alphaIterVec_mem_Icc hδ_pos.le (le_refl 1) (by push_cast; linarith)) hR
    have hprod : (∏ k : Fin (2 * m), R ^ (alphaIterVec m δ 1 k)) = R ^ ((m : ℝ) * δ) := by
      rw [alphaIterVec_one, prod_rpow_blockScaleVec δ 0 hR_pos, add_zero]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, hprod] using hle
  have hcard_rpow : ((hpGridCollection v (alphaIterVec m δ 1) R).card : ℝ≥0∞) ^ (1 - 1 / p) ≤
      ENNReal.ofReal (C * R ^ ((m : ℝ) * (1 - 1 / p) * δ)) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) h1p_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard h1p_nn
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hR_pos.le _),
      ← Real.rpow_mul hR_pos.le] at hrpow
    refine hrpow.trans_eq ?_
    dsimp [C]
    congr 2
    ring
  exact hbound.trans (mul_le_mul' hcard_rpow le_rfl)

private theorem final_mono_to_halfScale {m : ℕ} (v : Fin (2 * m) → ℝ) {p : ℝ} (hp1 : 1 < p)
    {K : ℕ} (hK1 : 1 ≤ K) {E_K : ℝ} :
    let δ : ℝ := 1 / (2 * (K : ℝ))
    IsAnisotropicLpDecoupling v (alphaIterVec m δ K) p E_K →
      IsAnisotropicLpDecoupling v (halfScaleVec (2 * m)) p
        (E_K + (m : ℝ) * (1 - 1 / p) * δ) := by
  intro δ hprev
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hKδ : (K : ℝ) * δ = 1 / 2 := by
    dsimp [δ]; field_simp [hK_pos.ne']
  have hKm1_le : ((K : ℝ) - 1) * δ ≤ 1 / 2 := by
    calc ((K : ℝ) - 1) * δ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ = 1 / 2 := hKδ
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have h1p_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := div_le_one_of_le₀ hp1.le hp_pos.le
    linarith
  rw [isAnisotropicLpDecoupling_iff] at hprev ⊢
  obtain ⟨C_prev, hCprev_pos, hdec_prev⟩ := hprev
  obtain ⟨C_mono, hCmono_pos, hmono⟩ := eLpNorm_hpGridCollection_mono_le (2 * m) hp1
  refine ⟨C_prev * C_mono, mul_pos hCprev_pos hCmono_pos, fun {R} hR F hF ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hαβ : ∀ k : Fin (2 * m), alphaIterVec m δ K k ≤ halfScaleVec (2 * m) k := by
    rw [forall_fin_two_mul]
    by_cases hev : Even K
    · rw [alphaIterVec_even δ hev]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [blockScaleVec_left, halfScaleVec_apply]; exact hKm1_le
      · simp only [blockScaleVec_right, halfScaleVec_apply]; exact hKδ.le
    · rw [alphaIterVec_odd δ (Nat.not_even_iff_odd.mp hev)]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [blockScaleVec_left, halfScaleVec_apply]; exact hKδ.le
      · simp only [blockScaleVec_right, halfScaleVec_apply]; exact hKm1_le
  have hprod : (∏ k : Fin (2 * m), R ^ (halfScaleVec (2 * m) k - alphaIterVec m δ K k)) =
      R ^ ((m : ℝ) * δ) := by
    rw [prod_fin_two_mul]
    have hdiff : 1 / 2 - ((K : ℝ) - 1) * δ = δ := by linarith [hKδ]
    by_cases hev : Even K
    · rw [alphaIterVec_even δ hev]
      have hL : (∏ i : Fin m, R ^ (halfScaleVec (2 * m) (leftBlockIdx i) -
          blockScaleVec (((K : ℝ) - 1) * δ) ((K : ℝ) * δ) (leftBlockIdx i))) =
          R ^ ((m : ℝ) * δ) := by
        simp only [halfScaleVec_apply, blockScaleVec_left, hdiff, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
        congr 1; ring
      have hR_p : (∏ i : Fin m, R ^ (halfScaleVec (2 * m) (rightBlockIdx i) -
          blockScaleVec (((K : ℝ) - 1) * δ) ((K : ℝ) * δ) (rightBlockIdx i))) = 1 := by
        simp [halfScaleVec_apply, blockScaleVec_right, hKδ]
      rw [hL, hR_p, mul_one]
    · rw [alphaIterVec_odd δ (Nat.not_even_iff_odd.mp hev)]
      have hL : (∏ i : Fin m, R ^ (halfScaleVec (2 * m) (leftBlockIdx i) -
          blockScaleVec ((K : ℝ) * δ) (((K : ℝ) - 1) * δ) (leftBlockIdx i))) = 1 := by
        simp [halfScaleVec_apply, blockScaleVec_left, hKδ]
      have hR_p : (∏ i : Fin m, R ^ (halfScaleVec (2 * m) (rightBlockIdx i) -
          blockScaleVec ((K : ℝ) * δ) (((K : ℝ) - 1) * δ) (rightBlockIdx i))) =
          R ^ ((m : ℝ) * δ) := by
        simp only [halfScaleVec_apply, blockScaleVec_right, hdiff, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
        congr 1; ring
      rw [hL, hR_p, one_mul]
  have hm_f := hmono v (alphaIterVec m δ K) (halfScaleVec (2 * m)) hαβ hR hF
  rw [hprod, ← Real.rpow_mul hR_pos.le] at hm_f
  have hmul_c : ENNReal.ofReal (C_prev * R ^ E_K) *
        ENNReal.ofReal (C_mono * R ^ ((m : ℝ) * δ * (1 - 1 / p))) =
      ENNReal.ofReal (C_prev * C_mono * R ^ (E_K + (m : ℝ) * (1 - 1 / p) * δ)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hCprev_pos.le (Real.rpow_nonneg hR_pos.le _))]
    congr 1
    rw [show (m : ℝ) * δ * (1 - 1 / p) = (m : ℝ) * (1 - 1 / p) * δ by ring,
      show C_prev * R ^ E_K * (C_mono * R ^ ((m : ℝ) * (1 - 1 / p) * δ)) =
        C_prev * C_mono * (R ^ E_K * R ^ ((m : ℝ) * (1 - 1 / p) * δ)) by ring,
      ← Real.rpow_add hR_pos]
  calc eLpNorm F (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (C_prev * R ^ E_K) * _ := hdec_prev hR F hF
    _ ≤ ENNReal.ofReal (C_prev * R ^ E_K) *
          (ENNReal.ofReal (C_mono * R ^ ((m : ℝ) * δ * (1 - 1 / p))) * _) :=
        mul_le_mul' le_rfl hm_f
    _ = _ := by rw [← mul_assoc, hmul_c]

/-! ### Main theorems (Theorem 1.3, Theorem 1.2, and `ℝ³` corollary) -/

/-- **Theorem 1.3** for a fixed sign vector `v : Fin (2 * m) → ℝ`:
for `1 ≤ m`, assuming the hyperbolic paraboloid restriction conjecture in `ℝ^{m + 1}` for
both sign blocks `rightSignBlock v` and `leftSignBlock v`, `ℓ^p(L^p)` decoupling holds for
`hpParaboloid v` in `ℝ^{2 * m + 1}` across `2 ≤ p ≤ 2 + 4 / (2 * m)`. -/
theorem theorem_1_3_for {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ}
    (hConjR : HyperbolicParaboloidRestrictionConjectureFor m (rightSignBlock v))
    (hConjL : HyperbolicParaboloidRestrictionConjectureFor m (leftSignBlock v)) :
    HpLpDecouplingFor (2 * m) v := by
  rw [hpLpDecouplingFor_iff]
  intro _ hv p ε hp2 hp_hi hε
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have h1p_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := div_le_one_of_le₀ hp1.le hp_pos.le
    linarith
  have h1p_le1 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  have h12_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
    linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / (2 * ((m : ℝ) + 1)))
  let K : ℕ := K₀ + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le K₀)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  let δ : ℝ := 1 / (2 * (K : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]
    linarith
  have hδ_le_one : δ ≤ 1 := hδ_le_half.trans (by norm_num)
  let ε' : ℝ := ε / (2 * (K : ℝ))
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  let Δ : ℝ := 2 * δ * (m : ℝ) * (1 / 2 - 1 / p) + ε'
  obtain ⟨C_R, hCR_pos, hlem_R⟩ := lemma_2_2_for hm hv hConjR hp2 hp_hi hε'_pos
  obtain ⟨C_L, hCL_pos, hlem_L⟩ := lemma_2_2_for hm (isSignVec_swapSignVec hv)
    (by simpa only [rightSignBlock_swapSignVec] using hConjL) hp2 hp_hi hε'_pos
  let E : ℕ → ℝ := fun n ↦
    (m : ℝ) * (1 - 1 / p) * δ + ((n - 1 : ℕ) : ℝ) * Δ
  have hind : ∀ n : ℕ, 1 ≤ n → n ≤ K →
      IsAnisotropicLpDecoupling v (alphaIterVec m δ n) p (E n) := by
    intro n hn1 hnK
    induction n, hn1 using Nat.le_induction with
    | base =>
      simpa only [E, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] using
        base_case_alphaIter_one v hp1 hδ_pos hδ_le_one
    | succ n hn1 ih =>
      have hnK' : n ≤ K := Nat.le_of_succ_le hnK
      have hih := ih hnK'
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have ha₂_nn : 0 ≤ ((n : ℝ) - 1) * δ :=
        mul_nonneg (by linarith) hδ_pos.le
      have ha₂₁ : ((n : ℝ) - 1) * δ ≤ (n : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      have ha₁ : (n : ℝ) * δ ≤ 1 / 2 := by
        have hn_le_K : (n : ℝ) ≤ K := by exact_mod_cast hnK'
        calc (n : ℝ) * δ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_right hn_le_K hδ_pos.le
          _ = 1 / 2 := by dsimp [δ]; field_simp [hK_pos.ne']
      have hΔ_eq : (2 * ((n : ℝ) * δ) - 2 * (((n : ℝ) - 1) * δ)) * (m : ℝ) * (1 / 2 - 1 / p) +
          ε' = Δ := by
        dsimp [Δ]; ring
      have hEn_eq : E (n + 1) = E n + Δ := by
        dsimp [E]
        have hsub : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hn1, Nat.cast_one]; ring
        rw [hsub]; ring
      rw [hEn_eq]
      by_cases hev : Even n
      · have hodd_succ : Odd (n + 1) := hev.add_one
        have hprev_swap : IsAnisotropicLpDecoupling (swapSignVec v)
            (blockScaleVec ((n : ℝ) * δ) (((n : ℝ) - 1) * δ)) p (E n) := by
          rw [isAnisotropicLpDecoupling_swapSignVec_iff]
          rwa [← alphaIterVec_even δ hev]
        have hstep_swap : IsAnisotropicLpDecoupling (swapSignVec v)
            (blockScaleVec ((n : ℝ) * δ) (2 * ((n : ℝ) * δ) - (((n : ℝ) - 1) * δ))) p
            (E n + Δ) := by
          refine global_step_of_piece_step hp1 ?_ hprev_swap
            ⟨C_L, hCL_pos, fun {R} hR {τ} hτ G hG ↦ ?_⟩
          · rw [forall_fin_two_mul]
            exact ⟨fun _ ↦ by simp, fun _ ↦ by simp; linarith⟩
          · simpa only [hΔ_eq] using hlem_L ha₂_nn ha₂₁ ha₁ hR hτ G hG
        have hback : IsAnisotropicLpDecoupling v
            (blockScaleVec (2 * ((n : ℝ) * δ) - (((n : ℝ) - 1) * δ)) ((n : ℝ) * δ)) p
            (E n + Δ) :=
          (isAnisotropicLpDecoupling_swapSignVec_iff _ _ _ _ _).mp hstep_swap
        have hα_succ : alphaIterVec m δ (n + 1) =
            blockScaleVec (2 * ((n : ℝ) * δ) - (((n : ℝ) - 1) * δ)) ((n : ℝ) * δ) := by
          rw [alphaIterVec_odd δ hodd_succ]
          congr 1 <;> (push_cast; ring)
        rwa [hα_succ]
      · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
        have hev_succ : Even (n + 1) := hodd.add_one
        have hprev_n : IsAnisotropicLpDecoupling v
            (blockScaleVec ((n : ℝ) * δ) (((n : ℝ) - 1) * δ)) p (E n) := by
          rwa [← alphaIterVec_odd δ hodd]
        have hstep_n : IsAnisotropicLpDecoupling v
            (blockScaleVec ((n : ℝ) * δ) (2 * ((n : ℝ) * δ) - (((n : ℝ) - 1) * δ))) p
            (E n + Δ) := by
          refine global_step_of_piece_step hp1 ?_ hprev_n
            ⟨C_R, hCR_pos, fun {R} hR {τ} hτ G hG ↦ ?_⟩
          · rw [forall_fin_two_mul]
            exact ⟨fun _ ↦ by simp, fun _ ↦ by simp; linarith⟩
          · simpa only [hΔ_eq] using hlem_R ha₂_nn ha₂₁ ha₁ hR hτ G hG
        have hα_succ : alphaIterVec m δ (n + 1) =
            blockScaleVec ((n : ℝ) * δ) (2 * ((n : ℝ) * δ) - (((n : ℝ) - 1) * δ)) := by
          rw [alphaIterVec_even δ hev_succ]
          congr 1 <;> (push_cast; ring)
        rwa [hα_succ]
  have hfinal := final_mono_to_halfScale v hp1 hK1 (hind K hK1 le_rfl)
  refine hfinal.mono_exp ?_
  have h2mδ : 2 * (m : ℝ) * (1 - 1 / p) * δ ≤ ε / 2 := by
    have hK_eq : 1 / ((K : ℝ)) = 1 / ((K₀ : ℝ) + 1) := by
      have : (K : ℝ) = (K₀ : ℝ) + 1 := by dsimp [K]; push_cast; ring
      rw [this]
    have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have h1 : 2 * (m : ℝ) * (1 - 1 / p) * δ = (m : ℝ) * (1 - 1 / p) * (1 / (K : ℝ)) := by
      dsimp [δ]; ring
    rw [h1, hK_eq]
    calc (m : ℝ) * (1 - 1 / p) * (1 / ((K₀ : ℝ) + 1))
        ≤ (m : ℝ) * 1 * (ε / (2 * ((m : ℝ) + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1p_le1 (Nat.cast_nonneg m)) hK₀.le
            (by positivity) (mul_nonneg (Nat.cast_nonneg m) zero_le_one)
      _ ≤ ((m : ℝ) + 1) * (ε / (2 * ((m : ℝ) + 1))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = ε / 2 := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm1]
  have hKm1_eps : ((K - 1 : ℕ) : ℝ) * ε' ≤ ε / 2 := by
    have hle : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    calc ((K - 1 : ℕ) : ℝ) * ε' ≤ (K : ℝ) * ε' := mul_le_mul_of_nonneg_right hle hε'_pos.le
      _ = ε / 2 := by dsimp [ε']; field_simp [hK_pos.ne']
  have hKm1_main : ((K - 1 : ℕ) : ℝ) * (2 * δ * (m : ℝ) * (1 / 2 - 1 / p)) ≤
      (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) * (1 / 2 - 1 / p) := by
    have hle : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    calc ((K - 1 : ℕ) : ℝ) * (2 * δ * (m : ℝ) * (1 / 2 - 1 / p))
        ≤ (K : ℝ) * (2 * δ * (m : ℝ) * (1 / 2 - 1 / p)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) * (1 / 2 - 1 / p) := by
          dsimp [δ]; push_cast; field_simp [hK_pos.ne']
  dsimp [E, Δ]
  linarith [h2mδ, hKm1_eps, hKm1_main]

/-- **Theorem 1.3**: for `1 ≤ m` (`d = m + 1`),
`HyperbolicParaboloidRestrictionConjectureAt m` implies `HpLpDecouplingAt (2 * m)` in `ℝ^{2d - 1}`
(equivalently `ℝ^{2 * m + 1}`). -/
theorem theorem_1_3 {m : ℕ} (hm : 1 ≤ m)
    (hConj : HyperbolicParaboloidRestrictionConjectureAt m) :
    HpLpDecouplingAt (2 * m) := by
  rw [hpLpDecouplingAt_iff]
  exact fun v ↦ theorem_1_3_for hm (hConj (rightSignBlock v)) (hConj (leftSignBlock v))

/-- **Theorem 1.2** (`\label{0224.thm12}`, Bourgain–Demeter `\cite{MR3736493}`): unconditional
`ℓ^p(L^p)` decoupling for the hyperbolic paraboloid `ℋ_v^m` in `ℝ^{m + 1}` (`m ≥ 1`) across the
full range `2 ≤ p ≤ 2 + 4 / m`. -/
theorem theorem_1_2 (m : ℕ) : HpLpDecouplingAt m := by
  rw [hpLpDecouplingAt_iff]
  intro v
  rw [hpLpDecouplingFor_iff]
  intro hm hv p ε hp2 hp_hi hε
  rw [isAnisotropicLpDecoupling_iff]
  have hdec := hp_lp_decoupling hm hv hp2 hp_hi hε
  have hexp : halfScaleVec m = hpHalfScaleExp m :=
    funext fun i ↦ (halfScaleVec_apply i).trans (hpHalfScaleExp_apply m i).symm
  rwa [hexp]

/-- **Alternative proof of `ℝ³` decoupling via Fefferman's theorem (`main.tex:301-302`):**
combining Fefferman's planar restriction theorem `hyperbolicParaboloidRestrictionConjectureAt_one`
with `theorem_1_3` yields `HpLpDecouplingAt 2` (`2 ≤ p ≤ 4`) in `ℝ³`. -/
theorem decoupling_r3_of_fefferman : HpLpDecouplingAt 2 :=
  theorem_1_3 (m := 1) (le_refl 1) hyperbolicParaboloidRestrictionConjectureAt_one

/-- Non-vacuity and Hessian-indefiniteness witness for `decoupling_r3_of_fefferman` and
`theorem_1_2` on the `ℝ³` saddle `ξ₃ = ξ₁² - ξ₂²` (`v = ![1, -1]`) at `p = 4`, `R = 16`. -/
theorem main_theorem_witness :
    let v : Fin 2 → ℝ := ![1, -1]
    let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := locBump (by norm_num : (0 : ℝ) < 16) 0
    let F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := g.toLp 2 volume
    F ≠ 0 ∧
      HasFourierSupport (hpNbhd v (16 : ℝ)⁻¹) F ∧
      0 < eLpNorm F (ENNReal.ofReal 4) volume ∧
      (∑ θ ∈ (hpGridCollection v (halfScaleVec 2) 16).attach,
          eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
            (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) < ∞ ∧
      (∃ C : ℝ, 0 < C ∧ eLpNorm F (ENNReal.ofReal 4) volume ≤
        ENNReal.ofReal (C * (16 : ℝ) ^ (1 / 2 - 1 / (4 : ℝ) + (1 / 8 : ℝ))) *
          (∑ θ ∈ (hpGridCollection v (halfScaleVec 2) 16).attach,
            eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
              (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ))) := by
  dsimp only
  obtain ⟨_, hF_ne, hF_supp, hF_pos, hsum_lt⟩ := hp_lp_decoupling_saddle_witness
  have hexp : halfScaleVec 2 = hpHalfScaleExp 2 :=
    funext fun i ↦ (halfScaleVec_apply i).trans (hpHalfScaleExp_apply 2 i).symm
  rw [hexp]
  refine ⟨hF_ne, hF_supp, hF_pos, hsum_lt, ?_⟩
  have hdec_fn := (hpLpDecouplingFor_iff 2 ![1, -1]).mp
    ((hpLpDecouplingAt_iff 2).mp decoupling_r3_of_fefferman ![1, -1]) (by decide) isSignVec_saddle
    (p := 4) (ε := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  rw [isAnisotropicLpDecoupling_iff] at hdec_fn
  obtain ⟨C, hC_pos, hdec⟩ := hdec_fn
  refine ⟨C, hC_pos, ?_⟩
  have hest := hdec (by norm_num : (1 : ℝ) ≤ 16) _ hF_supp
  rw [hexp] at hest
  simpa [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) * (1 / 2 - 1 / (4 : ℝ)) + 1 / 8 =
      1 / 2 - 1 / 4 + 1 / 8 by norm_num] using hest

/-- **Conjecture 1.1** (`\label{0224.thm11}`, Stein's restriction conjecture `\cite{MR545235}`)
for a fixed sign vector `v : Fin m → ℝ` in `ℝ^{m + 1}` (`d = m + 1`). -/
abbrev conjecture_1_1_for (m : ℕ) (v : Fin m → ℝ) : Prop :=
  HyperbolicParaboloidRestrictionConjectureFor m v

/-- **Conjecture 1.1** (`\label{0224.thm11}`, Stein's restriction conjecture `\cite{MR545235}`)
in `ℝ^{m + 1}` (`d = m + 1`) across all sign vectors `v : Fin m → ℝ`. -/
abbrev conjecture_1_1 (m : ℕ) : Prop :=
  HyperbolicParaboloidRestrictionConjectureAt m

/-- **Theorem 1.3** for the elliptic paraboloid (`v ≡ 1`): for `1 ≤ m`,
Conjecture 1.1 for the elliptic paraboloid in `ℝ^{m + 1}` implies Theorem 1.2 for the elliptic
paraboloid in `ℝ^{2 * m + 1}`. -/
theorem theorem_1_3_elliptic {m : ℕ} (hm : 1 ≤ m)
    (hConj : conjecture_1_1_for m (fun _ : Fin m ↦ (1 : ℝ))) :
    HpLpDecouplingFor (2 * m) (fun _ : Fin (2 * m) ↦ (1 : ℝ)) :=
  theorem_1_3_for hm
    (by simpa [rightSignBlock_def] using hConj)
    (by simpa [leftSignBlock_def] using hConj)

/-- Literal Fourier-integral `(1.4)` formulation of `IsAnisotropicLpDecoupling` for Schwartz
functions `F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)` whose Fourier transform has `tsupport`
contained in `hpNbhd v R⁻¹`. -/
theorem isAnisotropicLpDecoupling_schwartz {m : ℕ} {v α : Fin m → ℝ} (hv : IsSignVec v)
    {p expR : ℝ} (hdec : IsAnisotropicLpDecoupling v α p expR) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        tsupport (𝓕 (F : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆ hpNbhd v R⁻¹ →
          eLpNorm (F : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * R ^ expR) *
              (∑ θ ∈ (hpGridCollection v α R).attach,
                eLpNorm (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
                  ∫ ξ in θ.1, 𝐞 ⟪x, ξ⟫ • 𝓕 (F : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ξ)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  rw [isAnisotropicLpDecoupling_iff] at hdec
  obtain ⟨C, hC, hest⟩ := hdec
  refine ⟨C, hC, fun {R} hR F hF ↦ ?_⟩
  have hsupp := (freqProj_schwartz_toLp (measurableSet_hpNbhd v R⁻¹) F hF).1
  have hbound := hest hR (F.toLp 2 volume) hsupp
  rw [eLpNorm_congr_ae (F.coeFn_toLp 2 volume)] at hbound
  refine hbound.trans_eq ?_
  congr 1; congr 1
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  congr 1
  refine eLpNorm_congr_ae ?_
  have hrepr := freqProj_integral_repr_of_isBounded
    (measurableSet_of_mem_hpGridCollection θ.2)
    (isCompact_of_mem_hpGridCollection hv θ.2).isBounded (F.toLp 2 volume)
  have hf_ae : ⇑(𝓕 (F.toLp 2 volume) : Lp ℂ 2 volume) =ᵐ[volume]
      𝓕 (F : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 F).coeFn_toLp 2 volume] with ξ hξ
    simpa [SchwartzMap.fourier_coe] using hξ
  filter_upwards [hrepr] with x hx
  rw [hx]
  refine setIntegral_congr_ae₀ (measurableSet_of_mem_hpGridCollection θ.2).nullMeasurableSet ?_
  filter_upwards [hf_ae] with ξ hξ _
  rw [hξ]

/-- Literal Fourier-integral `(1.4)` formulation of **Theorem 1.2** for
Schwartz functions. -/
theorem theorem_1_2_schwartz {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} (hv : IsSignVec v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 4 / (m : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        tsupport (𝓕 (F : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆ hpNbhd v R⁻¹ →
          eLpNorm (F : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * R ^ ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε)) *
              (∑ θ ∈ (hpGridCollection v (halfScaleVec m) R).attach,
                eLpNorm (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
                  ∫ ξ in θ.1, 𝐞 ⟪x, ξ⟫ • 𝓕 (F : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ξ)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p) :=
  isAnisotropicLpDecoupling_schwartz hv
    ((hpLpDecouplingFor_iff m v).mp ((hpLpDecouplingAt_iff m).mp (theorem_1_2 m) v)
      hm hv hp2 hp_hi hε)

/-- Literal Fourier-integral `(1.4)` formulation of **Theorem 1.3** for
Schwartz functions. -/
theorem theorem_1_3_schwartz {m : ℕ} (hm : 1 ≤ m) (hConj : conjecture_1_1 m)
    {v : Fin (2 * m) → ℝ} (hv : IsSignVec v)
    {p ε : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 4 / ((2 * m : ℕ) : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin (2 * m + 1)), ℂ),
        tsupport (𝓕 (F : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ)) ⊆ hpNbhd v R⁻¹ →
          eLpNorm (F : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C * R ^ ((1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) * (1 / 2 - 1 / p) + ε)) *
              (∑ θ ∈ (hpGridCollection v (halfScaleVec (2 * m)) R).attach,
                eLpNorm (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
                  ∫ ξ in θ.1, 𝐞 ⟪x, ξ⟫ • 𝓕 (F : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ) ξ)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p) :=
  isAnisotropicLpDecoupling_schwartz hv
    ((hpLpDecouplingFor_iff (2 * m) v).mp
      ((hpLpDecouplingAt_iff (2 * m)).mp (theorem_1_3 hm hConj) v) (by omega) hv hp2 hp_hi hε)

/-- Non-vacuity witness for Proposition 2.1 (`prop_2_1`) and Lemma 2.2 (`lemma_2_2_for`) in
dimension `d = 2` (`m = 1`, `2 * m = 2`) using Fefferman's theorem
`hyperbolicParaboloidRestrictionConjectureAt_one`. -/
theorem prop_2_1_lemma_2_2_witness :
    (∃ F₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      F₁ ≠ 0 ∧ HasFourierSupport (hpNbhd (![1] : Fin 1 → ℝ) (4 : ℝ)⁻¹) F₁ ∧
      0 < eLpNorm F₁ (ENNReal.ofReal 4) volume ∧
      ∃ C₁ : ℝ, 0 < C₁ ∧ eLpNorm F₁ (ENNReal.ofReal 4) volume ≤
        ENNReal.ofReal (C₁ * (4 : ℝ) ^ ((1 : ℝ) * (1 / 2 - 1 / (4 : ℝ)) + 1 / 8)) *
          (∑ γ ∈ (hpGridCollection (![1] : Fin 1 → ℝ) (unitScaleVec 1) 4).attach,
            eLpNorm (freqProj γ.1 (measurableSet_of_mem_hpGridCollection γ.2) F₁)
              (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ))) ∧
    (∃ τ ∈ hpGridCollection (![1, -1] : Fin 2 → ℝ) (blockScaleVec (m := 1) (1 / 4) 0) 16,
      ∃ F₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
        F₂ ≠ 0 ∧ HasFourierSupport τ F₂ ∧ 0 < eLpNorm F₂ (ENNReal.ofReal 4) volume ∧
        ∃ C₂ : ℝ, 0 < C₂ ∧ eLpNorm F₂ (ENNReal.ofReal 4) volume ≤
          ENNReal.ofReal (C₂ * (16 : ℝ) ^
            ((2 * (1 / 4 : ℝ) - 2 * 0) * (1 : ℝ) * (1 / 2 - 1 / (4 : ℝ)) + 1 / 8)) *
            (∑ θ ∈ (hpGridCollection (![1, -1] : Fin 2 → ℝ)
                (blockScaleVec (m := 1) (1 / 4) (2 * (1 / 4) - 0)) 16).attach,
              eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F₂)
                (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ))) := by
  constructor
  · let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (4 : ℝ)⁻¹
    let g : EuclideanSpace ℝ (Fin 2) → ℂ := S.indicator fun _ ↦ (1 : ℂ)
    have hg_asm : AEStronglyMeasurable g volume :=
      aestronglyMeasurable_const.indicator measurableSet_ball
    have hg_mem2 : MemLp g 2 volume := by
      refine memLp_iff.mpr ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_asm,
        ENNReal.toReal_ofNat, one_div]
      have hint_eq : (∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℝ)) = volume S := by
        have hfn : (fun ξ ↦ ‖g ξ‖ₑ ^ (2 : ℝ)) = S.indicator fun _ ↦ (1 : ℝ≥0∞) := by
          ext ξ
          by_cases hξ : ξ ∈ S <;> simp [g, hξ]
        rw [hfn, lintegral_indicator measurableSet_ball]
        simp [S]
      rw [hint_eq]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne
    let gLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hg_mem2.toLp g
    let F₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := 𝓕⁻ gLp
    have hFg : (𝓕 F₁ : Lp ℂ 2 volume) = gLp := FourierInvPair.fourier_fourierInv_eq gLp
    have hF1_ne : F₁ ≠ 0 := by
      intro h0
      have hsupp0 : HasFourierSupport (∅ : Set (EuclideanSpace ℝ (Fin 2))) (0 : Lp ℂ 2 volume) :=
        HasFourierSupport.zero ∅
      rw [← h0, hasFourierSupport_iff, hFg] at hsupp0
      have hg_ae0 : (⇑gLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] 0 := by
        filter_upwards [hsupp0] with ξ hξ
        exact hξ (Set.notMem_empty ξ)
      have hae0 : g =ᵐ[volume] 0 := hg_mem2.coeFn_toLp.symm.trans hg_ae0
      have hvol0 : volume S = 0 := by
        refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp hae0)
        simp [g, hξ]
      exact (Metric.measure_ball_pos volume 0 (by norm_num)).ne' hvol0
    have hS_sub : S ⊆ hpNbhd (![1] : Fin 1 → ℝ) (4 : ℝ)⁻¹ := by
      intro ξ hξ
      rw [mem_hpNbhd_iff]
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ hpParaboloid (![1] : Fin 1 → ℝ) :=
        ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [← hpLastCoord_apply, hpLift_def, hpQuadForm_zero, hpLastCoord_hpSnoc]; rfl
          · simp [hpLift_def, hpQuadForm_zero]⟩
      exact (Metric.infDist_le_dist_of_mem h0_mem).trans (Metric.mem_ball.mp hξ).le
    have hF1_supp : HasFourierSupport (hpNbhd (![1] : Fin 1 → ℝ) (4 : ℝ)⁻¹) F₁ := by
      rw [hasFourierSupport_iff, hFg]
      filter_upwards [hg_mem2.coeFn_toLp] with ξ hξ hnot
      rw [hξ]
      exact Set.indicator_of_notMem (fun hS ↦ hnot (hS_sub hS)) _
    have hF1_pos : 0 < eLpNorm F₁ (ENNReal.ofReal 4) volume := by
      have hq0 : ENNReal.ofReal 4 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      refine pos_iff_ne_zero.mpr fun h0 ↦ hF1_ne ?_
      have hae0 : ⇑F₁ =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hq0).mp h0
      refine Lp.ext ?_
      filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))]
        with x hx hz
      exact hx.trans hz.symm
    have hprop := prop_2_1 (m := 1) (le_refl 1) (isSignVec_ones 1)
      (hyperbolicParaboloidRestrictionConjectureAt_one _)
      (p := 4) (ε := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
    rw [isAnisotropicLpDecoupling_iff] at hprop
    obtain ⟨C₁, hC1_pos, hest₁⟩ := hprop
    have hv1 : (fun _ : Fin 1 ↦ (1 : ℝ)) = ![1] := funext fun i ↦ by fin_cases i; rfl
    rw [hv1] at hest₁
    refine ⟨F₁, hF1_ne, hF1_supp, by simpa using hF1_pos, C₁, hC1_pos, ?_⟩
    simpa using hest₁ (by norm_num : (1 : ℝ) ≤ 4) F₁ hF1_supp
  · let v : Fin (2 * 1) → ℝ := ![1, -1]
    let α : Fin (2 * 1) → ℝ := blockScaleVec (1 / 4) 0
    let F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
      (locBump (by norm_num : (0 : ℝ) < 16) 0).toLp 2 volume
    obtain ⟨_, hF_ne, hF_supp, _, _⟩ := hp_lp_decoupling_saddle_witness
    have hsum := freqProj_hpGridCollection_sum v α (by norm_num : (0 : ℝ) < 16) hF_supp
    have hex : ∃ τ ∈ (hpGridCollection v α 16).attach,
        freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) F ≠ 0 := by
      by_contra h_all
      push Not at h_all
      have h0 : F = 0 := hsum.trans (Finset.sum_eq_zero fun τ hτ ↦ h_all τ hτ)
      exact hF_ne h0
    obtain ⟨⟨τ, hτ⟩, _, hFτ_ne⟩ := hex
    let F₂ := freqProj τ (measurableSet_of_mem_hpGridCollection hτ) F
    have hF2_supp : HasFourierSupport τ F₂ :=
      hasFourierSupport_freqProj τ (measurableSet_of_mem_hpGridCollection hτ) F
    have hF2_pos : 0 < eLpNorm F₂ (ENNReal.ofReal 4) volume := by
      have hq0 : ENNReal.ofReal 4 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      refine pos_iff_ne_zero.mpr fun h0 ↦ hFτ_ne ?_
      have hae0 : ⇑F₂ =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hq0).mp h0
      refine Lp.ext ?_
      filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))]
        with x hx hz
      exact hx.trans hz.symm
    obtain ⟨C₂, hC2_pos, hlem⟩ := lemma_2_2_for (m := 1) (le_refl 1) isSignVec_saddle
      (hyperbolicParaboloidRestrictionConjectureAt_one (rightSignBlock v))
      (p := 4) (ε' := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨τ, hτ, F₂, hFτ_ne, hF2_supp, hF2_pos, C₂, hC2_pos, ?_⟩
    simpa using hlem (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 16) hτ F₂ hF2_supp

end Papers.arxiv_2503_14276
end
