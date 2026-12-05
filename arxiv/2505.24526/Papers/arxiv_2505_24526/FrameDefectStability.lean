module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.ProjectionConvergence

/-!
# Quantitative Bukh–Cox Frame-Defect Stability Near the Maximal Projection Constant

This module develops quantitative stability estimates for `1`-tight frames in `EuclideanSpace 𝕜
(Fin n)` (`2 ≤ n`) whose coherence approaches `konigTomczakBound 𝕜 n`: Frobenius rank-one
norm-squared expansion, phase-aligned distance identities, Bukh–Cox defect dichotomy, and existence
of approximating sequences of weighted tight frames with vanishing total defect when
`maxProjectionConstant 𝕜 n = konigTomczakBound 𝕜 n`, for Tomasz Kobos, *Spaces with the maximal
projection constant revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.sum_norm_sq_rankOne`: Frobenius squared norm of a real linear
  combination of rank-one outer products `rankOneMatrix (z a)`.
- `Papers.arxiv_2505_24526.norm_inner_sub_le_of_unit`,
  `Papers.arxiv_2505_24526.exists_unit_smul_sub_norm_sq`,
  `Papers.arxiv_2505_24526.abs_sq_sub_sq_le_two_mul`,
  `Papers.arxiv_2505_24526.abs_inner_sq_sub_sq_le`: inner-product perturbation and phase-aligned
  unit vector distance estimates.
- `Papers.arxiv_2505_24526.abs_sub_le_or_one_sub_le_of_defect_le`: Bukh–Cox defect dichotomy
  forcing `|x - φ| ≤ γ` or `1 - x ≤ γ`.
- `Papers.arxiv_2505_24526.frame_defect_bound_of_coherence`: quantitative defect bound on
  normalized tight-frame vectors from near-optimal coherence.
- `Papers.arxiv_2505_24526.exists_seq_frame_small_defect`: sequence of normalized tight frames
  with vanishing total Bukh–Cox defect when `maxProjectionConstant 𝕜 n = konigTomczakBound 𝕜 n`.

## Source correspondence

Corresponds to the stability half of Theorem 1.1 (`\label{twrbound}`, lines 113–129) and the
approximation machinery for Remark 2.1 (`\label{remprojconst}`, lines 298–302) and Theorem 1.2
(`\label{twrchar}`, lines 135–139) in `MaxProjConstRevised.tex`
(`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate

/-! ### 1. Rank-One Frobenius Identity and Inner-Product Perturbation Estimates -/

section StabilityHelpers

/-- Frobenius squared norm of a real linear combination of rank-one matrices `rankOneMatrix (z a)`.
-/
theorem sum_norm_sq_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {κ : Type*} [Fintype κ]
    (b : κ → ℝ) (z : κ → EuclideanSpace 𝕜 (Fin n)) :
    ∑ r : Fin n, ∑ s : Fin n, ‖(∑ a : κ, b a • rankOneMatrix (z a)) r s‖ ^ 2 =
      ∑ a : κ, ∑ a' : κ, b a * b a' * ‖⟪z a', z a⟫_𝕜‖ ^ 2 := by
  let M : Matrix (Fin n) (Fin n) 𝕜 := ∑ a : κ, b a • rankOneMatrix (z a)
  have hMrs (r s : Fin n) : M r s = ∑ a : κ, (b a : 𝕜) * (z a r * star (z a s)) := by
    simp [M, Matrix.sum_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
  have hterm (r s : Fin n) : ((‖M r s‖ ^ 2 : ℝ) : 𝕜) =
      ∑ a : κ, ∑ a' : κ, ((b a * b a' : ℝ) : 𝕜) * (z a r * star (z a' r)) *
        (star (z a s) * z a' s) := by
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj (M r s), hMrs r s, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp only [map_mul, RCLike.conj_ofReal, ← RCLike.star_def, star_star]; ring
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  change ((∑ r : Fin n, ∑ s : Fin n, ‖M r s‖ ^ 2 : ℝ) : 𝕜) = _
  simp only [RCLike.ofReal_sum, hterm]
  have hswap (r : Fin n) :
      (∑ s : Fin n, ∑ a : κ, ∑ a' : κ, ((b a * b a' : ℝ) : 𝕜) * (z a r * star (z a' r)) *
        (star (z a s) * z a' s)) =
      ∑ a : κ, ∑ a' : κ, ∑ s : Fin n, ((b a * b a' : ℝ) : 𝕜) * (z a r * star (z a' r)) *
        (star (z a s) * z a' s) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have hr_in : ∑ r : Fin n, z a r * star (z a' r) = ⟪z a', z a⟫_𝕜 := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have hs_in : ∑ s : Fin n, star (z a s) * z a' s = conj ⟪z a', z a⟫_𝕜 := by
    rw [PiLp.inner_apply, map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      simp [RCLike.inner_apply, ← RCLike.star_def]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hr_in, hs_in, mul_assoc, RCLike.mul_conj,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]

/-- Inner-product modulus perturbation bound when `‖x₂‖ = 1` and `‖y₁‖ = 1`. -/
theorem norm_inner_sub_le_of_unit {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x₁ x₂ y₁ y₂ : E} (hx₂ : ‖x₂‖ = 1) (hy₁ : ‖y₁‖ = 1) :
    |‖⟪x₁, y₁⟫_𝕜‖ - ‖⟪x₂, y₂⟫_𝕜‖| ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
  have hid : ⟪x₁, y₁⟫_𝕜 - ⟪x₂, y₂⟫_𝕜 = ⟪x₁ - x₂, y₁⟫_𝕜 + ⟪x₂, y₁ - y₂⟫_𝕜 := by
    rw [inner_sub_left, inner_sub_right]; ring
  refine (abs_norm_sub_norm_le _ _).trans (hid ▸ (norm_add_le _ _).trans ?_)
  calc ‖⟪x₁ - x₂, y₁⟫_𝕜‖ + ‖⟪x₂, y₁ - y₂⟫_𝕜‖
      ≤ ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by rw [hy₁, hx₂, mul_one, one_mul]

/-- Best phase-aligned Euclidean distance squared between two unit vectors `x` and `y`. -/
theorem exists_unit_smul_sub_norm_sq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ η : 𝕜, ‖η‖ = 1 ∧ ‖x - η • y‖ ^ 2 = 2 - 2 * ‖⟪x, y⟫_𝕜‖ := by
  refine ⟨scalarSign ⟪x, y⟫_𝕜, norm_scalarSign _, ?_⟩
  have hη_inner : RCLike.re (scalarSign ⟪x, y⟫_𝕜 * ⟪x, y⟫_𝕜) = ‖⟪x, y⟫_𝕜‖ := by
    rw [scalarSign_mul_self, RCLike.ofReal_re]
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [map_sub, inner_self_eq_norm_sq, norm_smul, norm_scalarSign, one_mul, hx, hy, one_pow]
  have hxy : RCLike.re ⟪x, scalarSign ⟪x, y⟫_𝕜 • y⟫_𝕜 = ‖⟪x, y⟫_𝕜‖ := by
    rw [inner_smul_right]; exact hη_inner
  have hyx : RCLike.re ⟪scalarSign ⟪x, y⟫_𝕜 • y, x⟫_𝕜 = ‖⟪x, y⟫_𝕜‖ := by
    rw [← inner_conj_symm, RCLike.conj_re, hxy]
  rw [hxy, hyx]; ring

/-- Elementary squared difference bound `|a ^ 2 - b ^ 2| ≤ 2 * γ` on `[0, 1]`. -/
theorem abs_sq_sub_sq_le_two_mul {a b γ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (h : |a - b| ≤ γ) : |a ^ 2 - b ^ 2| ≤ 2 * γ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
  exact mul_le_mul (by linarith) h (abs_nonneg _) two_pos.le

/-- Perturbation bound `|‖⟪v, z⟫_𝕜‖ ^ 2 - ‖⟪c, z⟫_𝕜‖ ^ 2| ≤ 2 * ‖v - c‖` for unit vectors. -/
theorem abs_inner_sq_sub_sq_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v c z : E} (hv : ‖v‖ = 1) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    |‖⟪v, z⟫_𝕜‖ ^ 2 - ‖⟪c, z⟫_𝕜‖ ^ 2| ≤ 2 * ‖v - c‖ := by
  have hsub := norm_inner_sub_le_of_unit (𝕜 := 𝕜) (hx₂ := hc) (hy₁ := hz) (x₁ := v) (y₂ := z)
  rw [sub_self, norm_zero, add_zero] at hsub
  exact abs_sq_sub_sq_le_two_mul (norm_nonneg _)
    ((norm_inner_le_norm v z).trans_eq (by rw [hv, hz, one_mul])) (norm_nonneg _)
    ((norm_inner_le_norm c z).trans_eq (by rw [hc, hz, one_mul])) hsub

/-- Quantitative Bukh–Cox defect dichotomy on `[0, 1]`. -/
theorem abs_sub_le_or_one_sub_le_of_defect_le {x φ γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hγ : 0 < γ)
    (hdef : (x - φ) ^ 2 - ((x ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 ≤ γ ^ 3 / 4) :
    |x - φ| ≤ γ ∨ 1 - x ≤ γ := by
  by_contra h; rw [not_or, not_le, not_le] at h; rw [bukhCox_defect_eq x φ hφ0] at hdef
  have hsq : γ ^ 2 < (x - φ) ^ 2 := by nlinarith [abs_nonneg (x - φ), sq_abs (x - φ)]
  have hprod : γ ^ 3 < (x - φ) ^ 2 * (1 - x) := by
    rw [pow_succ]; exact mul_lt_mul' hsq.le h.2 hγ.le ((pow_pos hγ 2).trans hsq)
  have hnum : γ ^ 3 < (x - φ) ^ 2 * (1 - x) * (1 + x + 2 * φ) :=
    hprod.trans_le (le_mul_of_one_le_right (by positivity) (by linarith))
  have hlow : γ ^ 3 / 4 < (x - φ) ^ 2 * (1 - x) * (1 + x + 2 * φ) / (1 + φ) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have h4 : γ ^ 3 * (1 + φ) ^ 2 ≤ γ ^ 3 * 4 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hγ.le 3)
    have h1 : γ ^ 3 * 4 < (x - φ) ^ 2 * (1 - x) * (1 + x + 2 * φ) * 4 := by gcongr
    linarith
  linarith

private lemma real_mul_sub_mul_le_abs {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) :
    a₁ * a₂ - b₁ * b₂ ≤ |a₁ - b₁| * a₂ + b₁ * |a₂ - b₂| := by
  nlinarith [le_abs_self (a₁ - b₁), le_abs_self (a₂ - b₂)]

end StabilityHelpers

/-! ### 2. Defect Bound and Near-Optimal Sequence of Tight Frames -/

section FrameDefectStability

/-- Quantitative stability bound converting near-optimal coherence (`konigTomczakBound 𝕜 n - ε₀ <
coherence`) of a finite `1`-tight frame into a weighted unit-vector Parseval frame with small
total Bukh–Cox defect. -/
theorem frame_defect_bound_of_coherence {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (hn : 2 ≤ n)
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht0 : ∀ i, 0 ≤ t i) (htn : ∑ i : Fin N, (t i) ^ 2 = 1)
    {ε₀ : ℝ} (_hε₀ : 0 ≤ ε₀)
    (hC_gt : konigTomczakBound 𝕜 n - ε₀ <
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) :
    let I := {i : Fin N // u i ≠ 0}
    let v : I → EuclideanSpace 𝕜 (Fin n) := fun i ↦ (‖u i.1‖⁻¹ : ℝ) • u i.1
    let α : I → ℝ := fun i ↦ ‖u i.1‖ ^ 2 / (n : ℝ)
    let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
    let β : ℝ := φ ^ 2 - (1 - φ) ^ 2 / (Matrix.gerzonBound 𝕜 n : ℝ)
    Nonempty I ∧ (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 ≤ α i) ∧ (∑ i : I, α i = 1) ∧
      (∀ z : EuclideanSpace 𝕜 (Fin n),
        ∑ i : I, α i * ‖⟪v i, z⟫_𝕜‖ ^ 2 = (1 / (n : ℝ)) * ‖z‖ ^ 2) ∧
      ∑ i : I, ∑ j : I, α i * α j *
        ((‖⟪v j, v i⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v j, v i⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2) ≤
        (2 * φ / (n : ℝ)) * ε₀ + 2 * √((4 * φ / ((n : ℝ) * β)) * ε₀) := by
  classical
  intro I v α φ β
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hβ_pos : 0 < β := bukhCox_coeff_pos 𝕜 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hNe : Nonempty I := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hsum0 : ∑ i : Fin N, ‖u i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hi0 : u i = 0 := by by_contra hne; exact hemp.false ⟨i, hne⟩
      rw [hi0, norm_zero, zero_pow two_ne_zero]
    rw [hu.sum_norm_sq] at hsum0; linarith
  have hsum_I_eq (f : Fin N → ℝ) (hf : ∀ i, u i = 0 → f i = 0) :
      ∑ i : I, f i.1 = ∑ i : Fin N, f i := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ u i ≠ 0) (fun _ ↦ by simp) f]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hf i (by simpa using hi)
  have hsum_u : ∑ i : I, ‖u i.1‖ ^ 2 = (n : ℝ) :=
    (hsum_I_eq (fun i ↦ ‖u i‖ ^ 2) (fun _ hi ↦ by simp [hi])).trans hu.sum_norm_sq
  have hα_sum : ∑ i : I, α i = 1 := by
    dsimp [α]; rw [← Finset.sum_div, hsum_u, div_self hn_pos.ne']
  have hframe (z : EuclideanSpace 𝕜 (Fin n)) :
      ∑ i : I, α i * ‖⟪v i, z⟫_𝕜‖ ^ 2 = (1 / (n : ℝ)) * ‖z‖ ^ 2 := by
    have hterm (i : I) : α i * ‖⟪v i, z⟫_𝕜‖ ^ 2 = (1 / (n : ℝ)) * ‖⟪u i.1, z⟫_𝕜‖ ^ 2 := by
      have hv_in : ‖⟪v i, z⟫_𝕜‖ = ‖u i.1‖⁻¹ * ‖⟪u i.1, z⟫_𝕜‖ := by
        dsimp [v]; rw [← algebraMap_smul 𝕜 (‖u i.1‖⁻¹ : ℝ), inner_smul_left, norm_mul,
          RCLike.norm_conj, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      dsimp [α]; rw [hv_in, mul_pow]; field_simp [norm_ne_zero_iff.mpr i.2, hn_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hsum_I_eq (fun i ↦ ‖⟪u i, z⟫_𝕜‖ ^ 2) (fun _ hi ↦ by simp [hi]), hu.sum_norm_inner_sq z]
  refine ⟨hNe, fun i ↦ norm_inv_norm_smul i.2, fun _ ↦ by dsimp [α]; positivity,
    hα_sum, hframe, ?_⟩
  let w_wt : I → ℝ := fun i ↦ t i.1 * ‖u i.1‖
  let df (x : ℝ) : ℝ := (x - φ) ^ 2 - ((x ^ 2 - φ ^ 2) / (1 + φ)) ^ 2
  let d_term : I × I → ℝ := fun p ↦ w_wt p.1 * w_wt p.2 * df ‖⟪v p.2, v p.1⟫_𝕜‖
  obtain ⟨⟨hr_pos, hr_le⟩, hd_nonneg, _, hsand⟩ :=
    coherence_bukhCox_sandwich hn hu ht0 Summable.of_finite
  simp only [tsum_fintype, Fintype.sum_prod_type] at hsand
  set W_sum : ℝ := ∑ i : I, w_wt i
  set S_t : ℝ := ∑ i : I, (t i.1) ^ 2
  have hSt_le : S_t ≤ 1 := by
    have h1 : S_t = ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≠ 0), (t i) ^ 2 :=
      (Finset.sum_subtype _ (fun _ ↦ by simp) (fun i ↦ (t i) ^ 2)).symm
    rw [h1, ← htn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hW_sq_le : W_sum ^ 2 ≤ S_t * (n : ℝ) := by
    have h := sq_tsum_mul_norm_le_of_hasTightFrameConstant
      (hasTightFrameConstant_subtype_ne_zero hu) (fun i ↦ ht0 i.1) Summable.of_finite
    simpa [tsum_fintype, W_sum, S_t, w_wt] using h
  have hW_le_n : W_sum ^ 2 ≤ (n : ℝ) :=
    hW_sq_le.trans (by simpa using mul_le_mul_of_nonneg_right hSt_le hn_pos.le)
  have hKT : 2 * φ * konigTomczakBound 𝕜 n = 1 + β * (n : ℝ) := by
    have hkt := konigTomczakBound_eq_bukhCox_formula 𝕜 hn
    change konigTomczakBound 𝕜 n = 1 / (2 * φ) + ((n : ℝ) / (2 * φ)) * β at hkt
    rw [hkt]; field_simp [hφ_pos.ne']
  have hgap_nonneg : 0 ≤ ((1 - φ) ^ 2 /
      (Module.finrank ℝ (Submodule.span ℝ (insert (oneHermitian 𝕜 n)
        (Set.range fun i : I ↦ rankOneHermitian (v i)))) : ℝ) -
      (1 - φ) ^ 2 / (Matrix.gerzonBound 𝕜 n : ℝ)) * W_sum ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _)
      (Nat.cast_pos.mpr hr_pos) (Nat.cast_le.mpr hr_le))) (sq_nonneg _)
  have hD_nonneg : 0 ≤ ∑ i : I, ∑ j : I, d_term (i, j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hd_nonneg (i, j)
  have hsand' : 2 * φ * (konigTomczakBound 𝕜 n - ε₀) + ∑ i : I, ∑ j : I, d_term (i, j) ≤
      1 + β * W_sum ^ 2 := by
    have h1 : 2 * φ * (konigTomczakBound 𝕜 n - ε₀) ≤
        2 * φ * ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by gcongr
    change _ ≤ S_t + β * W_sum ^ 2 at hsand; linarith
  have hD_le : ∑ i : I, ∑ j : I, d_term (i, j) ≤ 2 * φ * ε₀ := by
    have hWβ : β * W_sum ^ 2 ≤ β * (n : ℝ) := mul_le_mul_of_nonneg_left hW_le_n hβ_pos.le
    linarith
  have hnW_le : (n : ℝ) - W_sum ^ 2 ≤ (2 * φ / β) * ε₀ := by
    have h1 : β * ((n : ℝ) - W_sum ^ 2) ≤ 2 * φ * ε₀ := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀' hβ_pos]; linarith
  have hW_nonneg : 0 ≤ W_sum := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht0 i.1) (norm_nonneg _)
  have hW_le_sqrt : W_sum ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hW_le_n
  have hdiff_sq : ∑ i : I, (√(n : ℝ) * t i.1 - ‖u i.1‖) ^ 2 ≤ (4 * φ / β) * ε₀ := by
    have hexp : ∑ i : I, (√(n : ℝ) * t i.1 - ‖u i.1‖) ^ 2 =
        (n : ℝ) * S_t - 2 * √(n : ℝ) * W_sum + (n : ℝ) := by
      have hterm (i : I) : (√(n : ℝ) * t i.1 - ‖u i.1‖) ^ 2 =
          (n : ℝ) * (t i.1) ^ 2 - 2 * √(n : ℝ) * w_wt i + ‖u i.1‖ ^ 2 := by
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        dsimp [w_wt]; linear_combination (t i.1) ^ 2 * hsq
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hsum_u]
    have hsqrt_le : √(n : ℝ) * (√(n : ℝ) - W_sum) ≤ (n : ℝ) - W_sum ^ 2 := by
      have h1 : (√(n : ℝ) - W_sum) * √(n : ℝ) ≤ (√(n : ℝ) - W_sum) * (√(n : ℝ) + W_sum) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hW_le_sqrt)
      have h2 : (√(n : ℝ) - W_sum) * (√(n : ℝ) + W_sum) = (n : ℝ) - W_sum ^ 2 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hn_pos.le]
      linarith
    have hsqrt_exp : √(n : ℝ) * (√(n : ℝ) - W_sum) = (n : ℝ) - √(n : ℝ) * W_sum := by
      rw [mul_sub, ← sq, Real.sq_sqrt hn_pos.le]
    have hns : (n : ℝ) * S_t ≤ (n : ℝ) := by nlinarith
    have hmul : 2 * √(n : ℝ) * W_sum = 2 * (√(n : ℝ) * W_sum) := mul_assoc _ _ _
    have h42 : (4 * φ / β) * ε₀ = 2 * ((2 * φ / β) * ε₀) := by ring
    rw [hexp]; linarith [hmul, h42]
  let Δ : ℝ := ∑ i : I, |w_wt i / √(n : ℝ) - α i|
  have hΔ_sq : Δ ^ 2 ≤ (4 * φ / ((n : ℝ) * β)) * ε₀ := by
    have hterm_eq (i : I) : |w_wt i / √(n : ℝ) - α i| =
        (‖u i.1‖ / (n : ℝ)) * |√(n : ℝ) * t i.1 - ‖u i.1‖| := by
      have h1 : w_wt i / √(n : ℝ) - α i =
          (‖u i.1‖ / (n : ℝ)) * (√(n : ℝ) * t i.1 - ‖u i.1‖) := by
        dsimp [w_wt, α]
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
        linear_combination (t i.1 * ‖u i.1‖) * hsq.symm
      rw [h1, abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hn_pos.le)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : I ↦ ‖u i.1‖ / (n : ℝ)) (fun i : I ↦ |√(n : ℝ) * t i.1 - ‖u i.1‖|)
    have hsum_un : ∑ i : I, (‖u i.1‖ / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      simp_rw [div_pow, ← Finset.sum_div, hsum_u]; field_simp [hn_pos.ne']
    simp_rw [sq_abs] at hcs; rw [hsum_un] at hcs
    rw [show Δ = ∑ i : I, (‖u i.1‖ / (n : ℝ)) * |√(n : ℝ) * t i.1 - ‖u i.1‖| from
      Finset.sum_congr rfl fun i _ ↦ hterm_eq i]
    calc (∑ i : I, (‖u i.1‖ / (n : ℝ)) * |√(n : ℝ) * t i.1 - ‖u i.1‖|) ^ 2
        ≤ (1 / (n : ℝ)) * ∑ i : I, (√(n : ℝ) * t i.1 - ‖u i.1‖) ^ 2 := hcs
      _ ≤ (1 / (n : ℝ)) * ((4 * φ / β) * ε₀) := by gcongr
      _ = (4 * φ / ((n : ℝ) * β)) * ε₀ := by field_simp
  have hΔ_le : Δ ≤ √((4 * φ / ((n : ℝ) * β)) * ε₀) := Real.le_sqrt_of_sq_le hΔ_sq
  have hW_div_le : ∑ i : I, w_wt i / √(n : ℝ) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one (Real.sqrt_pos.mpr hn_pos)]; exact hW_le_sqrt
  have hcs (i j : I) : ‖⟪v j, v i⟫_𝕜‖ ≤ 1 :=
    (norm_inner_le_norm _ _).trans_eq (by rw [norm_inv_norm_smul j.2, norm_inv_norm_smul i.2,
      one_mul])
  have hdef_le1 (i j : I) : df ‖⟪v j, v i⟫_𝕜‖ ≤ 1 := by
    have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
    have hdiff_abs : |‖⟪v j, v i⟫_𝕜‖ - φ| ≤ 1 :=
      abs_le.mpr ⟨by linarith [norm_nonneg ⟪v j, v i⟫_𝕜], by linarith [hcs i j]⟩
    have hsq1 : (‖⟪v j, v i⟫_𝕜‖ - φ) ^ 2 ≤ 1 := by
      rw [← sq_abs (‖⟪v j, v i⟫_𝕜‖ - φ)]
      exact pow_le_one₀ (abs_nonneg _) hdiff_abs
    dsimp [df]; linarith [sq_nonneg ((‖⟪v j, v i⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ))]
  have hDn : (∑ i : I, ∑ j : I, d_term (i, j)) / (n : ℝ) =
      ∑ i : I, ∑ j : I, (w_wt i / √(n : ℝ)) * (w_wt j / √(n : ℝ)) * df ‖⟪v j, v i⟫_𝕜‖ := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [d_term]; rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le]; ring
  have hdiff_sum : ∑ i : I, ∑ j : I, α i * α j * df ‖⟪v j, v i⟫_𝕜‖ ≤
      (∑ i : I, ∑ j : I, d_term (i, j)) / (n : ℝ) + 2 * Δ := by
    have hsum_err : ∑ i : I, ∑ j : I, α i * α j * df ‖⟪v j, v i⟫_𝕜‖ -
        (∑ i : I, ∑ j : I, d_term (i, j)) / (n : ℝ) ≤ 2 * Δ := by
      rw [hDn, ← Finset.sum_sub_distrib]
      have hrow (i : I) : ∑ j : I, α i * α j * df ‖⟪v j, v i⟫_𝕜‖ -
          ∑ j : I, (w_wt i / √(n : ℝ)) * (w_wt j / √(n : ℝ)) * df ‖⟪v j, v i⟫_𝕜‖ =
          ∑ j : I, (α i * α j - (w_wt i / √(n : ℝ)) * (w_wt j / √(n : ℝ))) *
            df ‖⟪v j, v i⟫_𝕜‖ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
      simp_rw [hrow]
      calc ∑ i : I, ∑ j : I, (α i * α j - (w_wt i / √(n : ℝ)) * (w_wt j / √(n : ℝ))) *
            df ‖⟪v j, v i⟫_𝕜‖
          ≤ ∑ i : I, ∑ j : I, (|α i - w_wt i / √(n : ℝ)| * α j +
              (w_wt i / √(n : ℝ)) * |α j - w_wt j / √(n : ℝ)|) * 1 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul (real_mul_sub_mul_le_abs
                (div_nonneg (mul_nonneg (ht0 i.1) (norm_nonneg _)) (Real.sqrt_nonneg _))
                (div_nonneg (sq_nonneg _) hn_pos.le))
                (hdef_le1 i j) (bukhCox_defect_nonneg (norm_nonneg _) (hcs i j) hφ_pos)
                (add_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) hn_pos.le))
                  (mul_nonneg (div_nonneg (mul_nonneg (ht0 i.1) (norm_nonneg _))
                    (Real.sqrt_nonneg _)) (abs_nonneg _)))
        _ = (∑ i : I, |w_wt i / √(n : ℝ) - α i|) * (∑ j : I, α j) +
              (∑ i : I, w_wt i / √(n : ℝ)) * (∑ j : I, |w_wt j / √(n : ℝ) - α j|) := by
            simp_rw [mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              abs_sub_comm]
        _ ≤ Δ * 1 + 1 * Δ := by rw [hα_sum]; gcongr
        _ = 2 * Δ := by ring
    linarith
  calc ∑ i : I, ∑ j : I, α i * α j * df ‖⟪v j, v i⟫_𝕜‖
      ≤ (∑ i : I, ∑ j : I, d_term (i, j)) / (n : ℝ) + 2 * Δ := hdiff_sum
    _ ≤ (2 * φ * ε₀) / (n : ℝ) + 2 * √((4 * φ / ((n : ℝ) * β)) * ε₀) := by gcongr
    _ = (2 * φ / (n : ℝ)) * ε₀ + 2 * √((4 * φ / ((n : ℝ) * β)) * ε₀) := by ring

/-- Sequence of finite unit-vector Parseval frames with vanishing total Bukh–Cox defect when
`maxProjectionConstant 𝕜 n = konigTomczakBound 𝕜 n` (`2 ≤ n`). -/
theorem exists_seq_frame_small_defect {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (hmax : maxProjectionConstant 𝕜 n = konigTomczakBound 𝕜 n) :
    ∃ (I : ℕ → Type) (_ : ∀ k, Fintype (I k)) (_ : ∀ k, Nonempty (I k))
      (v : ∀ k, I k → EuclideanSpace 𝕜 (Fin n)) (α : ∀ k, I k → ℝ) (D_seq : ℕ → ℝ),
      (∀ k i, ‖v k i‖ = 1) ∧ (∀ k i, 0 ≤ α k i) ∧ (∀ k, ∑ i : I k, α k i = 1) ∧
      (∀ k (z : EuclideanSpace 𝕜 (Fin n)),
        ∑ i : I k, α k i * ‖⟪v k i, z⟫_𝕜‖ ^ 2 = (1 / (n : ℝ)) * ‖z‖ ^ 2) ∧
      (∀ k, ∑ i : I k, ∑ j : I k, α k i * α k j *
        ((‖⟪v k j, v k i⟫_𝕜‖ - Matrix.welchMaxCoherence 𝕜 n) ^ 2 -
          ((‖⟪v k j, v k i⟫_𝕜‖ ^ 2 - Matrix.welchMaxCoherence 𝕜 n ^ 2) /
            (1 + Matrix.welchMaxCoherence 𝕜 n)) ^ 2) ≤ D_seq k) ∧
      Filter.Tendsto D_seq Filter.atTop (nhds 0) := by
  classical
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let β : ℝ := φ ^ 2 - (1 - φ) ^ 2 / (Matrix.gerzonBound 𝕜 n : ℝ)
  have hstep (k : ℕ) :
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
        (v : I → EuclideanSpace 𝕜 (Fin n)) (α : I → ℝ),
        (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 ≤ α i) ∧ (∑ i : I, α i = 1) ∧
        (∀ z : EuclideanSpace 𝕜 (Fin n),
          ∑ i : I, α i * ‖⟪v i, z⟫_𝕜‖ ^ 2 = (1 / (n : ℝ)) * ‖z‖ ^ 2) ∧
        ∑ i : I, ∑ j : I, α i * α j *
          ((‖⟪v j, v i⟫_𝕜‖ - φ) ^ 2 - ((‖⟪v j, v i⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2) ≤
          (2 * φ / (n : ℝ)) * (1 / ((k : ℝ) + 1)) +
            2 * √((4 * φ / ((n : ℝ) * β)) * (1 / ((k : ℝ) + 1))) := by
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_maxRelProjectionConstant 𝕜 n))
      (1 / ((k : ℝ) + 1)) hε
    let N : ℕ := max n N₀
    have hN_dist := hN₀ N (le_max_right n N₀)
    rw [hmax, Real.dist_eq, abs_sub_lt_iff] at hN_dist
    obtain ⟨u, t, hu, ht0, htn, hmax_f⟩ := exists_isMax_frame_coherence 𝕜 (by omega)
      (le_max_left n N₀)
    have hsup := maxRelProjectionConstant_eq_sSup_frame_coherence 𝕜 (by omega) (le_max_left n N₀)
    rw [sSup_frame_coherence_of_isMax hu ht0 htn hmax_f] at hsup
    obtain ⟨hNe, hv, hα0, hα1, hfr, hdef⟩ :=
      frame_defect_bound_of_coherence hn hu ht0 htn hε.le (by rw [← hsup]; linarith)
    exact ⟨{i : Fin N // u i ≠ 0}, inferInstance, hNe, _, _, hv, hα0, hα1, hfr, hdef⟩
  choose I hF hNe v α hv hα0 hα1 hfr hdef using hstep
  refine ⟨I, hF, hNe, v, α, _, hv, hα0, hα1, hfr, hdef, ?_⟩
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop
      tendsto_const_nhds)
  simpa using (hinv.const_mul (2 * φ / (n : ℝ))).add
    (((hinv.const_mul (4 * φ / ((n : ℝ) * β))).sqrt).const_mul 2)

end FrameDefectStability

end Papers.arxiv_2505_24526
