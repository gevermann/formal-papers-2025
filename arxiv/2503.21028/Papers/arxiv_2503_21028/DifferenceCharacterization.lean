module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Bertin, T. Zaïmi, "A
   characterization of the distances between Pisot numbers generating the same number field",
   arXiv:2503.21028, https://arxiv.org/abs/2503.21028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21028.MinkowskiApprox
public import Papers.arxiv_2503_21028.PisotEnumeration

/-!
# Characterization of Pisot Differences, Relative Density of `\epsilon`-Pisot Numbers, and Bounds

Formalization of Corollary 1, Corollary 4, the full difference-set characterization from the
Abstract, finiteness of the consecutive difference set `C_K`, and the concluding Remark upper
bounds from Bertin and Zaïmi, *A characterization of the distances between Pisot numbers generating
the same number field* (`arXiv:2503.21028v1`, Sections 1 and 2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_21028.corollary_one`: Corollary 1 (`E_K = D_K`) for every real number field
  `(K, σ₁)`.
* `Papers.arxiv_2503_21028.pisotSet_sub_pisotSet_characterization`: the Abstract characterization
  identifying `\wp_K - \wp_K` with the algebraic integers `β ∈ 𝓞 K` whose remaining conjugates
  satisfy `w β < 2`.
* `Papers.arxiv_2503_21028.one_mem_pisotDiffSet`: `1 ∈ D_K`.
* `Papers.arxiv_2503_21028.infinite_pisotSet_representations_of_mem_candidates`: every element
  of `E_K` has infinitely many representations as a difference of two elements of `\wp_K`.
* `Papers.arxiv_2503_21028.epsPisotSet_isRhoDenseIn_Ioi_of_parallelepipedBound`,
  `Papers.arxiv_2503_21028.epsPisotSet_rat_isRhoDenseIn`,
  `Papers.arxiv_2503_21028.corollary_four`,
  `Papers.arxiv_2503_21028.pisotSet_isRelativelyDenseIn`: Corollary 4 establishing relative
  density of `\wp_K^{(\epsilon)}` (and `\wp_K`) in `[1, ∞)`, and `2c`-density in `(0, ∞)` when
  `d ≥ 2`.
* `Papers.arxiv_2503_21028.pisotSeq_zero_le_two_mul_basisMinkowskiConst`,
  `Papers.arxiv_2503_21028.le_two_mul_basisMinkowskiConst_of_mem_consecutivePisotDiffs`,
  `Papers.arxiv_2503_21028.consecutivePisotDiffs_finite`,
  `Papers.arxiv_2503_21028.pisotSeq_zero_le_two_mul_remarkBound`,
  `Papers.arxiv_2503_21028.sInf_pisotSet_le_two_mul_remarkBound`,
  `Papers.arxiv_2503_21028.le_two_mul_remarkBound_of_mem_consecutivePisotDiffs`,
  `Papers.arxiv_2503_21028.sSup_consecutivePisotDiffs_le_two_mul_remarkBound`: Remark upper
  bounds `\min \wp_K ≤ 2 B_K`, `\sup C_K ≤ 2 B_K`, and finiteness of `C_K`.

## Source correspondence

* `main.tex` (`arXiv:2503.21028v1`), Abstract, Section 1
  (Corollary 1, Corollary 4, `1 ∈ D_K`, finiteness of `C_K`), and Section 2 (Proof of Corollary 1,
  Proof of Corollary 4, and Remark).

## Formalization Notes

In the Remark of `arXiv:2503.21028v1` (`main.tex:543-550`), letting `ε → 1⁻` in `\min \wp_K ≤ 2c`
and `\max C_K ≤ 2c` yields the upper bound `2 * B_K` rather than `B_K`.
-/

public section

open NumberField NumberField.InfinitePlace
open scoped NumberField Pointwise

namespace Papers.arxiv_2503_21028

section CorollaryOne

private lemma exists_pisot_rep_in_Icc_of_candidate {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K) {β : 𝓞 K}
    (hwβ : ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (β : K) < 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x₁ : ℝ, 1 + max 0 (σ₁ (β : K)) < x₁ - c →
        ∃ θ : 𝓞 K,
          σ₁ (θ : K) ∈ Set.Icc (x₁ - c) (x₁ + c) ∧
          σ₁ (θ : K) ∈ pisotSet K σ₁ ∧
          σ₁ ((θ - β : 𝓞 K) : K) ∈ pisotSet K σ₁ := by
  classical
  obtain ⟨w₀, hw₀⟩ := nonempty_ne_realPlace σ₁ hd
  let S : Finset (InfinitePlace K) := Finset.univ.erase (realPlace σ₁)
  have hS : S.Nonempty := ⟨w₀, Finset.mem_erase.mpr ⟨hw₀, Finset.mem_univ w₀⟩⟩
  let ρ_max : ℝ := S.sup' hS (fun w ↦ w (β : K))
  have hρ_lt : ρ_max < 2 := (Finset.sup'_lt_iff hS).mpr fun w hw ↦ hwβ w (Finset.mem_erase.mp hw).1
  have hw_le : ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (β : K) ≤ ρ_max := fun w hw ↦
    Finset.le_sup' (fun w ↦ w (β : K)) (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
  let ε : ℝ := (1 - ρ_max / 2) / 2
  have hε_eq : ε = (1 - ρ_max / 2) / 2 := rfl
  have hε : 0 < ε := by linarith
  let x_real : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} → ℝ :=
    fun w ↦ embedding_of_isReal w.prop.1 (β : K) / 2
  let x_cplx : {w : InfinitePlace K // IsComplex w} → ℂ :=
    fun w ↦ w.val.embedding (β : K) / 2
  have hε_real : ∀ w, Set.Icc (x_real w - ε) (x_real w + ε) ⊆ Set.Ioo (-1) 1 := by
    intro w y hy
    have hnorm : |embedding_of_isReal w.prop.1 (β : K)| = w.val (β : K) := by
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
    have hx_le : |x_real w| ≤ ρ_max / 2 := by
      dsimp only [x_real]
      rw [abs_div, abs_of_pos (zero_lt_two (α := ℝ)), hnorm]
      linarith [hw_le w.val w.prop.2]
    have h1 := abs_le.mp hx_le
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hε_cplx : ∀ w, Metric.closedBall (x_cplx w) ε ⊆ Metric.ball 0 1 := by
    intro w z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖x_cplx w‖ ≤ ρ_max / 2 := by
      dsimp only [x_cplx]
      rw [norm_div, Complex.norm_ofNat, norm_embedding_eq]
      linarith [hw_le w.val (ne_of_isReal_isComplex (realPlace_isReal σ₁) w.prop).symm]
    calc ‖z‖ = ‖(z - x_cplx w) + x_cplx w‖ := by ring_nf
      _ ≤ ‖z - x_cplx w‖ + ‖x_cplx w‖ := norm_add_le _ _
      _ ≤ ε + ρ_max / 2 := add_le_add hz hnorm
      _ < 1 := by linarith
  obtain ⟨c, hc, _, hthm⟩ := theorem_one σ₁ hd hε
  refine ⟨c, hc, fun x₁ hx₁ ↦ ?_⟩
  obtain ⟨θ, hθ_mem, hθ_real, hθ_cplx, hθ_lt⟩ := hthm x_real x_cplx hε_real hε_cplx x₁
  have h1_lt_θ : 1 < σ₁ (θ : K) := by
    have hmax := le_max_left (0 : ℝ) (σ₁ (β : K))
    linarith [hθ_mem.1]
  have h1_lt_sub : 1 < σ₁ ((θ - β : 𝓞 K) : K) := by
    have hsub : σ₁ ((θ - β : 𝓞 K) : K) = σ₁ (θ : K) - σ₁ (β : K) := by simp
    have hmax := le_max_right (0 : ℝ) (σ₁ (β : K))
    rw [hsub]
    linarith [hθ_mem.1]
  have hθ_pis : σ₁ (θ : K) ∈ pisotSet K σ₁ :=
    (mem_pisotSet_of_ringOfIntegers_iff θ).mpr ⟨h1_lt_θ, hθ_lt⟩
  have hsub_pis : σ₁ ((θ - β : 𝓞 K) : K) ∈ pisotSet K σ₁ := by
    refine (mem_pisotSet_of_ringOfIntegers_iff (θ - β)).mpr ⟨h1_lt_sub, fun w hw ↦ ?_⟩
    rcases isReal_or_isComplex w with hw_real | hw_cplx
    · let u : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} := ⟨w, hw_real, hw⟩
      have hreal : |embedding_of_isReal hw_real (β : K) / 2 -
          embedding_of_isReal hw_real (θ : K)| ≤ ε := hθ_real u
      have hβ_abs : |embedding_of_isReal hw_real (β : K)| ≤ ρ_max := by
        rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
        exact hw_le w hw
      have h1 := abs_le.mp hreal
      have h2 := abs_le.mp hβ_abs
      have hw_eq : w ((θ - β : 𝓞 K) : K) =
          |embedding_of_isReal hw_real (θ : K) - embedding_of_isReal hw_real (β : K)| := by
        rw [← norm_embedding_of_isReal hw_real, Real.norm_eq_abs]
        simp only [map_sub]
      rw [hw_eq, abs_lt]
      exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    · let u : {w : InfinitePlace K // IsComplex w} := ⟨w, hw_cplx⟩
      have hcplx : ‖w.embedding (β : K) / 2 - w.embedding (θ : K)‖ ≤ ε := hθ_cplx u
      have hβ_norm : ‖w.embedding (β : K) / 2‖ ≤ ρ_max / 2 := by
        rw [norm_div, Complex.norm_ofNat, norm_embedding_eq]
        linarith [hw_le w hw]
      have hw_eq : w ((θ - β : 𝓞 K) : K) = ‖w.embedding (θ : K) - w.embedding (β : K)‖ := by
        rw [← norm_embedding_eq]
        simp only [map_sub]
      rw [hw_eq]
      calc ‖w.embedding (θ : K) - w.embedding (β : K)‖
          = ‖-(w.embedding (β : K) / 2 - w.embedding (θ : K)) - w.embedding (β : K) / 2‖ := by
            ring_nf
        _ ≤ ‖-(w.embedding (β : K) / 2 - w.embedding (θ : K))‖ + ‖w.embedding (β : K) / 2‖ :=
            norm_sub_le _ _
        _ = ‖w.embedding (β : K) / 2 - w.embedding (θ : K)‖ + ‖w.embedding (β : K) / 2‖ := by
            rw [norm_neg]
        _ ≤ ε + ρ_max / 2 := add_le_add hcplx hβ_norm
        _ < 1 := by linarith
  exact ⟨θ, hθ_mem, hθ_pis, hsub_pis⟩

/-- For every real number field `(K, σ₁)`, the candidate difference set `E_K` coincides with the
positive difference set `D_K` of Pisot generators of `K`. -/
theorem corollary_one {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) :
    pisotDiffCandidates K σ₁ = pisotDiffSet K σ₁ := by
  have hd_pos : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · rw [pisotDiffCandidates_eq_rat_of_finrank_eq_one σ₁ hd1.symm,
      pisotDiffSet_eq_rat_of_finrank_eq_one σ₁ hd1.symm,
      pisotDiffCandidates_rat, pisotDiffSet_rat]
  · refine Set.Subset.antisymm ?_ (pisotDiffSet_subset_candidates σ₁)
    intro x hx
    rw [mem_pisotDiffCandidates_iff] at hx
    obtain ⟨β, rfl, hpos, hwβ⟩ := hx
    obtain ⟨c, _, hrep⟩ := exists_pisot_rep_in_Icc_of_candidate σ₁ hd2 hwβ
    have hx₁ : 1 + max 0 (σ₁ (β : K)) < (2 * σ₁ (β : K) + 1 + c) - c := by
      rw [max_eq_right hpos.le]
      linarith
    obtain ⟨θ, _, hθ_pis, hsub_pis⟩ := hrep (2 * σ₁ (β : K) + 1 + c) hx₁
    have hsub_eq : σ₁ (θ : K) - σ₁ ((θ - β : 𝓞 K) : K) = σ₁ (β : K) := by simp
    have hlt : σ₁ ((θ - β : 𝓞 K) : K) < σ₁ (θ : K) := by linarith
    rw [← hsub_eq]
    exact sub_mem_pisotDiffSet hθ_pis hsub_pis hlt

/-- The full difference set `\wp_K - \wp_K` consists precisely of the images `σ₁ β` of algebraic
integers `β ∈ 𝓞 K` whose remaining Galois conjugates have modulus `< 2`. -/
theorem pisotSet_sub_pisotSet_characterization {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) :
    pisotSet K σ₁ - pisotSet K σ₁ =
      {x : ℝ | ∃ β : 𝓞 K, σ₁ (β : K) = x ∧
        ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (β : K) < 2} := by
  rw [pisotSet_sub_pisotSet_eq, ← corollary_one σ₁]
  ext x
  simp only [Set.mem_union, Set.mem_neg, Set.mem_singleton_iff, mem_pisotDiffCandidates_iff,
    Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ((⟨β, hβ, _, hw⟩ | rfl) | ⟨β, hβ, _, hw⟩)
    · refine ⟨-β, ?_, fun w hw' ↦ ?_⟩
      · simp [hβ]
      · simpa [← norm_embedding_eq] using hw w hw'
    · refine ⟨0, by simp, fun w _ ↦ ?_⟩
      simp only [map_zero]
      norm_num
    · exact ⟨β, hβ, hw⟩
  · rintro ⟨β, rfl, hw⟩
    rcases lt_trichotomy (σ₁ (β : K)) 0 with hlt | h0 | hgt
    · refine Or.inl (Or.inl ⟨-β, by simp, by linarith, fun w hw' ↦ ?_⟩)
      simpa [← norm_embedding_eq] using hw w hw'
    · exact Or.inl (Or.inr h0)
    · exact Or.inr ⟨β, rfl, hgt, hw⟩

/-- For every real number field `(K, σ₁)`, `1` belongs to the positive difference set `D_K`. -/
theorem one_mem_pisotDiffSet {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) :
    (1 : ℝ) ∈ pisotDiffSet K σ₁ := by
  rw [← corollary_one σ₁, mem_pisotDiffCandidates_iff]
  refine ⟨1, by simp, zero_lt_one, fun w _ ↦ ?_⟩
  simp only [map_one]
  norm_num

/-- Every element `x ∈ E_K` can be written in infinitely many ways as a difference `y - (y - x)`
of two elements of `\wp_K`. -/
theorem infinite_pisotSet_representations_of_mem_candidates {K : Type*} [Field K]
    [NumberField K] (σ₁ : K →+* ℝ) {x : ℝ} (hx : x ∈ pisotDiffCandidates K σ₁) :
    {y : ℝ | y ∈ pisotSet K σ₁ ∧ y - x ∈ pisotSet K σ₁}.Infinite := by
  have hd_pos : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · rw [pisotDiffCandidates_eq_rat_of_finrank_eq_one σ₁ hd1.symm, pisotDiffCandidates_rat] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [pisotSet_eq_rat_of_finrank_eq_one σ₁ hd1.symm, pisotSet_rat]
    let f : ℕ → ℝ := fun n ↦ ((n + k + 2 : ℕ) : ℝ)
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have hnat : m + k + 2 = n + k + 2 := Nat.cast_injective hmn
      omega
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨n + k + 2, by omega, rfl⟩, ⟨n + 2, by omega, ?_⟩⟩
    dsimp only [f]
    push_cast
    ring
  · rw [mem_pisotDiffCandidates_iff] at hx
    obtain ⟨β, rfl, _, hwβ⟩ := hx
    obtain ⟨c, _, hrep⟩ := exists_pisot_rep_in_Icc_of_candidate σ₁ hd2 hwβ
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    let x₁ : ℝ := max (1 + max 0 (σ₁ (β : K))) M + c + 1
    have hx₁ : 1 + max 0 (σ₁ (β : K)) < x₁ - c := by
      dsimp only [x₁]
      have := le_max_left (1 + max 0 (σ₁ (β : K))) M
      linarith
    have hM_lt : M < x₁ - c := by
      dsimp only [x₁]
      have := le_max_right (1 + max 0 (σ₁ (β : K))) M
      linarith
    obtain ⟨θ, hθ_mem, hθ_pis, hsub_pis⟩ := hrep x₁ hx₁
    have hmem : σ₁ (θ : K) ∈ {y : ℝ | y ∈ pisotSet K σ₁ ∧ y - σ₁ (β : K) ∈ pisotSet K σ₁} := by
      refine ⟨hθ_pis, ?_⟩
      simpa using hsub_pis
    have hle : σ₁ (θ : K) ≤ M := hM hmem
    linarith [hθ_mem.1]

end CorollaryOne

section CorollaryFour

/-- For a real number field `K` of degree `d ≥ 2`, basis parallelepiped bounds `ρ`, `0 < ε ≤ 1`,
and `0 < ε' < ε`, the set `\wp_K^{(\epsilon)}` of `\epsilon`-Pisot generators is `2c`-dense in
`(0, ∞)` where `c = basisMinkowskiConst K ρ ε'`. -/
theorem epsPisotSet_isRhoDenseIn_Ioi_of_parallelepipedBound {K : Type*} [Field K]
    [NumberField K] {ι : Type*} [Fintype ι] (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ)
    {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε'0 : 0 < ε') (hε'lt : ε' < ε) :
    IsRhoDenseIn (2 * basisMinkowskiConst K ρ ε') (epsPisotSet K σ₁ ε) (Set.Ioi 0) := by
  classical
  have hρ_pos : ∀ w, 0 < ρ w := (isParallelepipedBound_iff.mp hρ).1
  let c : ℝ := basisMinkowskiConst K ρ ε'
  have hc : 0 < c := basisMinkowskiConst_pos hρ_pos hε'0
  rw [isRhoDenseIn_iff]
  refine ⟨by linarith, fun r hr ↦ ?_⟩
  have hr_nonneg : 0 ≤ r := by
    by_contra hr_neg
    push Not at hr_neg
    have hmem : min 0 (r + 2 * c) ∈ Set.Ioc r (r + 2 * c) :=
      ⟨lt_min hr_neg (by linarith), min_le_right _ _⟩
    exact (min_le_left (0 : ℝ) (r + 2 * c)).not_gt (hr hmem)
  let ε'' : ℝ := (ε' + ε) / 2
  have hε''_eq : ε'' = (ε' + ε) / 2 := rfl
  have hε''0 : 0 < ε'' := div_pos (add_pos hε'0 hε0) zero_lt_two
  have hε'_lt : ε' < ε'' := by linarith
  have hε''_lt : ε'' < ε := by linarith
  have hε''_lt1 : ε'' < 1 := hε''_lt.trans_le hε1
  let c'' : ℝ := basisMinkowskiConst K ρ ε''
  have hc''_lt : c'' < c := by
    dsimp only [c'', c]
    rw [basisMinkowskiConst_eq_remarkBound_div, basisMinkowskiConst_eq_remarkBound_div]
    have hpow_lt : ε' ^ (Module.finrank ℚ K - 1) < ε'' ^ (Module.finrank ℚ K - 1) :=
      pow_lt_pow_left₀ hε'_lt hε'0.le (by omega)
    exact div_lt_div_of_pos_left (remarkBound_pos hρ_pos) (pow_pos hε'0 _) hpow_lt
  have hε_real :
      ∀ _w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        Set.Icc ((0 : ℝ) - ε'') ((0 : ℝ) + ε'') ⊆ Set.Ioo (-1) 1 := by
    intro _ y hy
    simp only [zero_sub, zero_add, Set.mem_Icc] at hy
    exact ⟨by linarith, by linarith⟩
  have hε_cplx :
      ∀ _w : {w : InfinitePlace K // IsComplex w},
        Metric.closedBall (0 : ℂ) ε'' ⊆ Metric.ball 0 1 := by
    intro _ z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hε''_lt1
  obtain ⟨⟨w₀, hw₀⟩, θ, hθ_mem, hθ_real, hθ_cplx, hθ_lt1⟩ :=
    theorem_one_of_parallelepipedBound σ₁ hd hρ hε''0 (fun _ ↦ 0) (fun _ ↦ 0) hε_real hε_cplx
      (r + c)
  have hθ_gt_r : r < σ₁ (θ : K) := by linarith [hθ_mem.1, hc''_lt]
  have hθ_le : σ₁ (θ : K) ≤ r + 2 * c := by linarith [hθ_mem.2, hc''_lt]
  have hθ_pos : 0 < σ₁ (θ : K) := lt_of_le_of_lt hr_nonneg hθ_gt_r
  have hθ_ne : θ ≠ 0 := by
    intro h0
    subst h0
    simp at hθ_pos
  have hw_lt_eps : ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) < ε := by
    intro w hw
    rcases isReal_or_isComplex w with hw_real | hw_cplx
    · have hreal : |0 - embedding_of_isReal hw_real (θ : K)| ≤ ε'' :=
        hθ_real ⟨w, hw_real, hw⟩
      rw [zero_sub, abs_neg, ← Real.norm_eq_abs, norm_embedding_of_isReal] at hreal
      exact hreal.trans_lt hε''_lt
    · have hcplx : ‖(0 : ℂ) - w.embedding (θ : K)‖ ≤ ε'' := hθ_cplx ⟨w, hw_cplx⟩
      rw [zero_sub, norm_neg, norm_embedding_eq] at hcplx
      exact hcplx.trans_lt hε''_lt
  let w₁ : InfinitePlace K := realPlace σ₁
  have hnorm_ge : (1 : ℝ) ≤ ((|Algebra.norm ℚ (θ : K)| : ℚ) : ℝ) := by
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ θ| :=
      Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hθ_ne)
    have h2 : ((Algebra.norm ℤ θ : ℤ) : ℚ) = Algebra.norm ℚ (θ : K) :=
      Algebra.coe_norm_int θ
    have h3 : (1 : ℝ) ≤ ((|Algebra.norm ℤ θ| : ℤ) : ℝ) := by exact_mod_cast h1
    have h4 : (((|Algebra.norm ℤ θ| : ℤ) : ℚ) : ℝ) = ((|Algebra.norm ℚ (θ : K)| : ℚ) : ℝ) := by
      push_cast [h2]
      rfl
    rwa [← Rat.cast_intCast, h4] at h3
  have hother_lt : (∏ w ∈ Finset.univ.erase w₁, w (θ : K) ^ mult w) < 1 := by
    have hw₀_mem : w₀ ∈ Finset.univ.erase w₁ :=
      Finset.mem_erase.mpr ⟨hw₀, Finset.mem_univ w₀⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase w₁) _ hw₀_mem]
    have hw₀_pow_lt : w₀ (θ : K) ^ mult w₀ < 1 :=
      pow_lt_one₀ (apply_nonneg w₀ _) (hθ_lt1 w₀ hw₀) NumberField.InfinitePlace.mult_ne_zero
    have hrest_le :
        (∏ w ∈ (Finset.univ.erase w₁).erase w₀, w (θ : K) ^ mult w) ≤ 1 := by
      calc (∏ w ∈ (Finset.univ.erase w₁).erase w₀, w (θ : K) ^ mult w)
          ≤ ∏ _w ∈ (Finset.univ.erase w₁).erase w₀, (1 : ℝ) := by
            gcongr with w hw
            have hne₁ : w ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
            exact pow_le_one₀ (apply_nonneg w _) (hθ_lt1 w hne₁).le
        _ = 1 := Finset.prod_const_one
    calc w₀ (θ : K) ^ mult w₀ * ∏ w ∈ (Finset.univ.erase w₁).erase w₀, w (θ : K) ^ mult w
        ≤ w₀ (θ : K) ^ mult w₀ * 1 :=
          mul_le_mul_of_nonneg_left hrest_le (by positivity)
      _ = w₀ (θ : K) ^ mult w₀ := mul_one _
      _ < 1 := hw₀_pow_lt
  have hw₁_eq : w₁ (θ : K) ^ mult w₁ = σ₁ (θ : K) := by
    rw [(realPlace_isReal σ₁).mult_eq_one, pow_one, realPlace_apply, abs_of_pos hθ_pos]
  have hprod :
      (1 : ℝ) ≤ σ₁ (θ : K) * ∏ w ∈ Finset.univ.erase w₁, w (θ : K) ^ mult w := by
    calc (1 : ℝ) ≤ ((|Algebra.norm ℚ (θ : K)| : ℚ) : ℝ) := hnorm_ge
      _ = ∏ w : InfinitePlace K, w (θ : K) ^ mult w :=
          (NumberField.InfinitePlace.prod_eq_abs_norm (θ : K)).symm
      _ = w₁ (θ : K) ^ mult w₁ * ∏ w ∈ Finset.univ.erase w₁, w (θ : K) ^ mult w := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₁)]
      _ = σ₁ (θ : K) * ∏ w ∈ Finset.univ.erase w₁, w (θ : K) ^ mult w := by
          rw [hw₁_eq]
  have h1_lt : 1 < σ₁ (θ : K) := by
    calc (1 : ℝ) ≤ σ₁ (θ : K) * ∏ w ∈ Finset.univ.erase w₁, w (θ : K) ^ mult w := hprod
      _ < σ₁ (θ : K) * 1 := mul_lt_mul_of_pos_left hother_lt hθ_pos
      _ = σ₁ (θ : K) := mul_one _
  exact ⟨σ₁ (θ : K), (mem_epsPisotSet_of_le_one_iff hε1 θ).mpr ⟨h1_lt, hw_lt_eps⟩, hθ_gt_r, hθ_le⟩

/-- Over `ℚ`, `\wp_ℚ^{(\epsilon)}` is `1`-dense in `[1, ∞)` for every `ε : ℝ`. -/
theorem epsPisotSet_rat_isRhoDenseIn (ε : ℝ) :
    IsRhoDenseIn 1 (epsPisotSet ℚ (algebraMap ℚ ℝ) ε) (Set.Ici 1) := by
  rw [isRhoDenseIn_iff, epsPisotSet_rat]
  refine ⟨zero_lt_one, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := by
    by_contra hlt
    push Not at hlt
    have hmem : min (r + 1) ((r + 1) / 2) ∈ Set.Ioc r (r + 1) :=
      ⟨lt_min (by linarith) (by linarith), min_le_left _ _⟩
    have hge : (1 : ℝ) ≤ min (r + 1) ((r + 1) / 2) := hr hmem
    have hle : min (r + 1) ((r + 1) / 2) ≤ (r + 1) / 2 := min_le_right _ _
    linarith
  let n : ℕ := ⌊r⌋₊ + 1
  have hfl : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr1)
  refine ⟨(n : ℝ), ⟨n, by omega, rfl⟩, ?_, ?_⟩
  · dsimp only [n]
    push_cast
    exact Nat.lt_floor_add_one r
  · dsimp only [n]
    push_cast
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ r)]

/-- For every real number field `(K, σ₁)` and every `ε ∈ (0, 1]`, the set `\wp_K^{(\epsilon)}`
of `\epsilon`-Pisot generators of `K` is relatively dense in `[1, ∞)`. -/
theorem corollary_four {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsRelativelyDenseIn (epsPisotSet K σ₁ ε) (Set.Ici 1) := by
  rw [isRelativelyDenseIn_iff]
  have hd_pos : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · rw [epsPisotSet_eq_rat_of_finrank_eq_one σ₁ hd1.symm]
    exact ⟨1, epsPisotSet_rat_isRhoDenseIn ε⟩
  · obtain ⟨ρ, hρ⟩ := exists_parallelepipedBound K
    have hdense := isRhoDenseIn_iff.mp
      (epsPisotSet_isRhoDenseIn_Ioi_of_parallelepipedBound σ₁ hd2 hρ hε0 hε1
        (half_pos hε0) (half_lt_self hε0))
    refine ⟨2 * basisMinkowskiConst K ρ (ε / 2), isRhoDenseIn_iff.mpr ⟨hdense.1, fun r hr ↦ ?_⟩⟩
    exact hdense.2 r (hr.trans fun _ hx ↦ zero_lt_one.trans_le hx)

/-- For every real number field `(K, σ₁)`, the set `\wp_K` of Pisot generators of `K` is
relatively dense in `[1, ∞)`. -/
theorem pisotSet_isRelativelyDenseIn {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) :
    IsRelativelyDenseIn (pisotSet K σ₁) (Set.Ici 1) := by
  rw [← epsPisotSet_one_eq_pisotSet σ₁]
  exact corollary_four σ₁ zero_lt_one le_rfl

end CorollaryFour

section RemarkBounds

/-- For a real number field `K` of degree `d ≥ 2`, basis parallelepiped bounds `ρ`, and
`ε ∈ (0, 1)`, the smallest Pisot generator `\min \wp_K` satisfies `\min \wp_K ≤ 2c` where
`c = basisMinkowskiConst K ρ ε`. -/
theorem pisotSeq_zero_le_two_mul_basisMinkowskiConst {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    pisotSeq K σ₁ 0 ≤ 2 * basisMinkowskiConst K ρ ε := by
  have hdense :=
    epsPisotSet_isRhoDenseIn_Ioi_of_parallelepipedBound σ₁ hd hρ zero_lt_one le_rfl hε0 hε1
  rw [epsPisotSet_one_eq_pisotSet, isRhoDenseIn_iff] at hdense
  obtain ⟨x, hx_pis, _, hx_le⟩ := hdense.2 0 (fun _ hy ↦ hy.1)
  calc pisotSeq K σ₁ 0 ≤ x := pisotSeq_zero_le hx_pis
    _ ≤ 0 + 2 * basisMinkowskiConst K ρ ε := hx_le
    _ = 2 * basisMinkowskiConst K ρ ε := zero_add _

/-- For a real number field `K` of degree `d ≥ 2`, basis parallelepiped bounds `ρ`, and
`ε ∈ (0, 1)`, every consecutive difference `x ∈ C_K` satisfies `x ≤ 2c` where
`c = basisMinkowskiConst K ρ ε`. -/
theorem le_two_mul_basisMinkowskiConst_of_mem_consecutivePisotDiffs {K : Type*} [Field K]
    [NumberField K] {ι : Type*} [Fintype ι] (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {x : ℝ} (hx : x ∈ consecutivePisotDiffs K σ₁) :
    x ≤ 2 * basisMinkowskiConst K ρ ε := by
  rw [mem_consecutivePisotDiffs_iff] at hx
  obtain ⟨n, rfl⟩ := hx
  have hdense :=
    epsPisotSet_isRhoDenseIn_Ioi_of_parallelepipedBound σ₁ hd hρ zero_lt_one le_rfl hε0 hε1
  rw [epsPisotSet_one_eq_pisotSet, isRhoDenseIn_iff] at hdense
  obtain ⟨y, hy_pis, hy_gt, hy_le⟩ :=
    hdense.2 (pisotSeq K σ₁ n) (fun _ hz ↦ (pisotSeq_pos σ₁ n).trans hz.1)
  have hsucc_le : pisotSeq K σ₁ (n + 1) ≤ y := pisotSeq_succ_le_of_lt hy_pis hy_gt
  linarith

/-- For every real number field `(K, σ₁)`, the set `C_K` of differences of consecutive Pisot
generators of `K` is finite. -/
theorem consecutivePisotDiffs_finite {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) :
    (consecutivePisotDiffs K σ₁).Finite := by
  have hd_pos : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · rw [consecutivePisotDiffs_eq_rat_of_finrank_eq_one σ₁ hd1.symm, consecutivePisotDiffs_rat]
    exact Set.finite_singleton 1
  · obtain ⟨ρ, hρ⟩ := exists_parallelepipedBound K
    let M : ℝ := 2 * basisMinkowskiConst K ρ (1 / 2)
    refine (pisotDiffCandidates_inter_Icc_finite (σ₁ := σ₁) 0 M).subset fun x hx ↦ ?_
    exact ⟨consecutivePisotDiffs_subset_candidates σ₁ hx,
      (pos_of_mem_consecutivePisotDiffs hx).le,
      le_two_mul_basisMinkowskiConst_of_mem_consecutivePisotDiffs σ₁ hd2 hρ
        (by norm_num) (by norm_num) hx⟩

private lemma le_of_forall_le_div_pow_lt_one {a B : ℝ} {m : ℕ} (hB : 0 < B) (hm : 1 ≤ m)
    (hle : ∀ ε : ℝ, 0 < ε → ε < 1 → a ≤ B / ε ^ m) :
    a ≤ B := by
  by_contra hlt
  push Not at hlt
  have ha : 0 < a := hB.trans hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let t : ℝ := (a - B) / (2 * a * (m : ℝ))
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  let ε : ℝ := 1 - t
  have hε0 : 0 < ε := by linarith
  have hε1 : ε < 1 := by linarith
  have hbern : 1 - (m : ℝ) * t ≤ ε ^ m := by
    have h := one_add_mul_le_pow (a := -t) (by linarith : (-2 : ℝ) ≤ -t) m
    simpa [ε, sub_eq_add_neg, mul_neg] using h
  have hbound : a ≤ B / ε ^ m := hle ε hε0 hε1
  have ha_le : a * ε ^ m ≤ B := (le_div_iff₀ (pow_pos hε0 m)).mp hbound
  have hmt : (m : ℝ) * t = (a - B) / (2 * a) := by
    dsimp only [t]
    field_simp
  have hgt : B < a * (1 - (m : ℝ) * t) := by
    rw [hmt]
    have heq : a * (1 - (a - B) / (2 * a)) = (a + B) / 2 := by
      field_simp
      ring
    linarith
  have hle' : a * (1 - (m : ℝ) * t) ≤ a * ε ^ m :=
    mul_le_mul_of_nonneg_left hbern ha.le
  linarith

/-- Letting `ε → 1⁻`, the smallest Pisot generator `\min \wp_K` satisfies
`pisotSeq K σ₁ 0 ≤ 2 * remarkBound K ρ` for any `K` of degree `d ≥ 2` and parallelepiped bounds
`ρ`. -/
theorem pisotSeq_zero_le_two_mul_remarkBound {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ) :
    pisotSeq K σ₁ 0 ≤ 2 * remarkBound K ρ := by
  have hρ_pos : ∀ w, 0 < ρ w := (isParallelepipedBound_iff.mp hρ).1
  refine le_of_forall_le_div_pow_lt_one (m := Module.finrank ℚ K - 1)
    (mul_pos zero_lt_two (remarkBound_pos hρ_pos)) (by omega) fun ε hε0 hε1 ↦ ?_
  have h := pisotSeq_zero_le_two_mul_basisMinkowskiConst σ₁ hd hρ hε0 hε1
  rwa [basisMinkowskiConst_eq_remarkBound_div, ← mul_div_assoc] at h

/-- Letting `ε → 1⁻`, `sInf (pisotSet K σ₁) ≤ 2 * remarkBound K ρ` for any `K` of degree `d ≥ 2`
and parallelepiped bounds `ρ`. -/
theorem sInf_pisotSet_le_two_mul_remarkBound {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ) :
    sInf (pisotSet K σ₁) ≤ 2 * remarkBound K ρ := by
  rw [← pisotSeq_zero_eq_sInf]
  exact pisotSeq_zero_le_two_mul_remarkBound σ₁ hd hρ

/-- Letting `ε → 1⁻`, every consecutive difference `x ∈ C_K` satisfies `x ≤ 2 * remarkBound K ρ`
for any `K` of degree `d ≥ 2` and parallelepiped bounds `ρ`. -/
theorem le_two_mul_remarkBound_of_mem_consecutivePisotDiffs {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ)
    {x : ℝ} (hx : x ∈ consecutivePisotDiffs K σ₁) :
    x ≤ 2 * remarkBound K ρ := by
  have hρ_pos : ∀ w, 0 < ρ w := (isParallelepipedBound_iff.mp hρ).1
  refine le_of_forall_le_div_pow_lt_one (m := Module.finrank ℚ K - 1)
    (mul_pos zero_lt_two (remarkBound_pos hρ_pos)) (by omega) fun ε hε0 hε1 ↦ ?_
  have h := le_two_mul_basisMinkowskiConst_of_mem_consecutivePisotDiffs σ₁ hd hρ hε0 hε1 hx
  rwa [basisMinkowskiConst_eq_remarkBound_div, ← mul_div_assoc] at h

/-- Letting `ε → 1⁻`, the supremum of `C_K` satisfies
`sSup (consecutivePisotDiffs K σ₁) ≤ 2 * remarkBound K ρ` for any `K` of degree `d ≥ 2` and
parallelepiped bounds `ρ`. -/
theorem sSup_consecutivePisotDiffs_le_two_mul_remarkBound {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {ω : Module.Basis ι ℤ (𝓞 K)} {ρ : InfinitePlace K → ℝ} (hρ : IsParallelepipedBound ω ρ) :
    sSup (consecutivePisotDiffs K σ₁) ≤ 2 * remarkBound K ρ :=
  csSup_le (consecutivePisotDiffs_nonempty σ₁) fun _ hx ↦
    le_two_mul_remarkBound_of_mem_consecutivePisotDiffs σ₁ hd hρ hx

end RemarkBounds

end Papers.arxiv_2503_21028
