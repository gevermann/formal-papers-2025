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

public import Papers.arxiv_2505_24526.ProjectionConstants

/-!
# Maximal ETF Sign Identity and Balanced Zonotope Inclusion

This module formalizes the sign-sum identity for maximal equiangular tight frames (ETFs) and the
sharp inclusion between the absolutely convex hull of a maximal ETF and its rescaled balanced
zonotope in `EuclideanSpace 𝕜 (Fin n)` (`n ≥ 2`) for Tomasz Kobos, *Spaces with the maximal
projection constant revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.IsMaximalETF.eq_smul_sum_scalarSign`: sign-sum representation of each
  vector in a maximal ETF with scaling constant $n / (d_{\mathbb{K}}(n) \delta_{\mathbb{K}}(n))$.
- `Papers.arxiv_2505_24526.IsMaximalETF.convexHull_balancedHull_subset_scaled_balancedZonotope`:
  inclusion of `convexHull ℝ (balancedHull 𝕜 (Set.range w))` in the rescaled balanced zonotope.
- `Papers.arxiv_2505_24526.IsMaximalETF.convexHull_balancedHull_eq_scaled_balancedZonotope_iff`:
  characterization that equality holds if and only if `n = 2 ∧ (RCLike.I : 𝕜) = 0`.

## Source correspondence

Corresponds to Section 3 (Lemmas 3.1 and 3.2) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`):
- Lemma 3.1 (`\label{lemwj}`, lines 310–315): `IsMaximalETF.eq_smul_sum_scalarSign`.
- Lemma 3.2 (`\label{lemincl}`, lines 331–336):
  `IsMaximalETF.convexHull_balancedHull_subset_scaled_balancedZonotope`,
  `IsMaximalETF.convexHull_balancedHull_eq_scaled_balancedZonotope_iff`.

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate Pointwise

/-! ### 1. Sign-Sum Representation of Maximal ETF Vectors -/

section SignSum

private lemma inner_self_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {u : E} (hu : ‖u‖ = 1) : ⟪u, u⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]

/-- Every vector $w_j$ of a maximal equiangular tight frame $w$ in $\mathbb{K}^n$ (`2 ≤ n`) equals
$\frac{n}{d_{\mathbb{K}}(n) \delta_{\mathbb{K}}(n)} \sum_i \mathrm{sgn}\langle w_i, w_j \rangle
w_i$, where $\langle w_i, w_j \rangle$ in the Euclidean first-linear convention is `⟪w j, w i⟫_𝕜`.
-/
theorem IsMaximalETF.eq_smul_sum_scalarSign {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    (j : Fin (Matrix.gerzonBound 𝕜 n)) :
    w j = (((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n) : ℝ) : 𝕜) •
      ∑ i : Fin (Matrix.gerzonBound 𝕜 n), scalarSign ⟪w j, w i⟫_𝕜 • w i := by
  classical
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let δ : ℝ := konigTomczakBound 𝕜 n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hδ_pos : 0 < δ := konigTomczakBound_pos 𝕜 (by omega)
  have htf := (hasTightFrameConstant_fintype_iff.mp (hw.hasTightFrameConstant (by omega))) (w j)
  rw [← Finset.smul_sum] at htf
  have hsum_inner : ∑ i : Fin d, ⟪w i, w j⟫_𝕜 • w i = (((d : ℝ) / n : ℝ) : 𝕜) • w j := by
    have hmul : ((d : ℝ) / n) * ((n : ℝ) / d) = 1 := by field_simp [hn_pos.ne', hd_pos.ne']
    calc ∑ i : Fin d, ⟪w i, w j⟫_𝕜 • w i
        = ((((d : ℝ) / n) * ((n : ℝ) / d) : ℝ) : 𝕜) • ∑ i : Fin d, ⟪w i, w j⟫_𝕜 • w i := by
          rw [hmul, RCLike.ofReal_one, one_smul]
      _ = (((d : ℝ) / n : ℝ) : 𝕜) • w j := by rw [RCLike.ofReal_mul, mul_smul, htf]
  have hdiag : ⟪w j, w j⟫_𝕜 = 1 := inner_self_of_norm_eq_one (hw.norm_eq_one j)
  have hoff : ∑ i ∈ Finset.univ.erase j, ⟪w i, w j⟫_𝕜 • w i =
      (φ : 𝕜) • ∑ i ∈ Finset.univ.erase j, scalarSign ⟪w j, w i⟫_𝕜 • w i := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hinner : ⟪w i, w j⟫_𝕜 = (φ : 𝕜) * scalarSign ⟪w j, w i⟫_𝕜 := by
      calc ⟪w i, w j⟫_𝕜
          = (‖⟪w i, w j⟫_𝕜‖ : 𝕜) * star (scalarSign ⟪w i, w j⟫_𝕜) :=
            (norm_mul_star_scalarSign _).symm
        _ = (φ : 𝕜) * scalarSign ⟪w j, w i⟫_𝕜 := by
            rw [hw.norm_inner_of_ne (Finset.ne_of_mem_erase hi), star_scalarSign,
              RCLike.star_def, inner_conj_symm]
    rw [hinner, mul_smul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag, one_smul, hoff] at hsum_inner
  let T : EuclideanSpace 𝕜 (Fin n) := ∑ i ∈ Finset.univ.erase j, scalarSign ⟪w j, w i⟫_𝕜 • w i
  have hφT : (φ : 𝕜) • T = ((((d : ℝ) - n) / n : ℝ) : 𝕜) • w j := by
    have hsub : (φ : 𝕜) • T = (((d : ℝ) / n : ℝ) : 𝕜) • w j - (1 : 𝕜) • w j := by
      rw [one_smul]; exact eq_sub_of_add_eq' hsum_inner
    rw [hsub, ← sub_smul, ← RCLike.ofReal_one, ← RCLike.ofReal_sub]
    congr 2; field_simp [hn_pos.ne']
  have hT : T = ((((d : ℝ) - n) / ((n : ℝ) * φ) : ℝ) : 𝕜) • w j := by
    have hφ_ne : (φ : 𝕜) ≠ 0 := by exact_mod_cast hφ_pos.ne'
    calc T = ((φ : 𝕜)⁻¹ * (φ : 𝕜)) • T := by rw [inv_mul_cancel₀ hφ_ne, one_smul]
      _ = (φ : 𝕜)⁻¹ • ((((d : ℝ) - n) / n : ℝ) : 𝕜) • w j := by rw [mul_smul, hφT]
      _ = ((((d : ℝ) - n) / ((n : ℝ) * φ) : ℝ) : 𝕜) • w j := by
          rw [smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
          congr 2; field_simp [hn_pos.ne', hφ_pos.ne']
  have hfull : ∑ i : Fin d, scalarSign ⟪w j, w i⟫_𝕜 • w i =
      ((((d : ℝ) - n + (n : ℝ) * φ) / ((n : ℝ) * φ) : ℝ) : 𝕜) • w j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag, scalarSign_one]
    change (1 : 𝕜) • w j + T = _
    rw [hT, ← add_smul, ← RCLike.ofReal_one, ← RCLike.ofReal_add]
    congr 2; field_simp [hn_pos.ne', hφ_pos.ne']; ring
  have hfactor :
      ((n : ℝ) / ((d : ℝ) * δ)) * (((d : ℝ) - n + (n : ℝ) * φ) / ((n : ℝ) * φ)) = 1 := by
    calc ((n : ℝ) / ((d : ℝ) * δ)) * (((d : ℝ) - n + (n : ℝ) * φ) / ((n : ℝ) * φ))
        = ((d : ℝ) - n + (n : ℝ) * φ) / ((d : ℝ) * δ * φ) := by
          field_simp [hn_pos.ne', hd_pos.ne', hδ_pos.ne', hφ_pos.ne']
      _ = 1 := etf_sign_sum_factor_eq_one 𝕜 hn
  rw [hfull, smul_smul, ← RCLike.ofReal_mul, hfactor, RCLike.ofReal_one, one_smul]

end SignSum

/-! ### 2. Balanced Zonotope Inclusion -/

section Inclusion

private lemma balanced_real_smul_balancedZonotope {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {ι : Type*} [Fintype ι]
    (c : ℝ) (x : ι → E) : Balanced 𝕜 (c • balancedZonotope 𝕜 x) := by
  rintro a ha _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; dsimp only
  have hcomm : a • (c • z) = c • (a • z) := by
    rw [← algebraMap_smul 𝕜 c z, ← algebraMap_smul 𝕜 c (a • z), RCLike.algebraMap_eq_ofReal,
      smul_smul, smul_smul, mul_comm]
  rw [hcomm]
  exact Set.smul_mem_smul_set (balanced_balancedZonotope x a ha (Set.smul_mem_smul_set hz))

/-- For any maximal ETF $w$ in $\mathbb{K}^n$ (`2 ≤ n`), the absolutely convex hull
`convexHull ℝ (balancedHull 𝕜 (Set.range w))` is contained in the rescaled balanced zonotope
$\frac{n}{d_{\mathbb{K}}(n) \delta_{\mathbb{K}}(n)} Z(w)$. -/
theorem IsMaximalETF.convexHull_balancedHull_subset_scaled_balancedZonotope {𝕜 : Type*}
    [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w) :
    convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
      ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
        balancedZonotope 𝕜 w := by
  let C : ℝ := (n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)
  have hrange : Set.range w ⊆ C • balancedZonotope 𝕜 w := by
    rintro _ ⟨j, rfl⟩
    let z := ∑ i : Fin (Matrix.gerzonBound 𝕜 n), scalarSign ⟪w j, w i⟫_𝕜 • w i
    have hz : z ∈ balancedZonotope 𝕜 w := mem_balancedZonotope_iff.mpr
      ⟨fun i ↦ scalarSign ⟪w j, w i⟫_𝕜, fun i ↦ norm_scalarSign_le_one _, rfl⟩
    have hwj : w j = C • z := by
      rw [← algebraMap_smul 𝕜 C z, RCLike.algebraMap_eq_ofReal]
      exact hw.eq_smul_sum_scalarSign hn j
    rw [hwj]; exact Set.smul_mem_smul_set hz
  exact convexHull_min
    ((balanced_real_smul_balancedZonotope C w).balancedHull_subset_of_subset hrange)
    ((convex_balancedZonotope w).smul C)

end Inclusion

/-! ### 3. Equality Characterization ($n = 2$ and $\mathbb{K} = \mathbb{R}$) -/

section EqualityCharacterization

private lemma eq_ofReal_re_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0)
    (z : 𝕜) : (RCLike.re z : 𝕜) = z := by simpa [hI] using RCLike.re_add_im z

private lemma abs_sub_add_abs_sub_le_one {a b c : ℝ} (ha : |a| ≤ 1 / 2) (hc : |c| ≤ 1 / 2)
    (hab : a ≤ b) (hbc : b ≤ c) : |a - b| + |c - b| ≤ 1 := by
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  linarith [(abs_le.mp ha).1, (abs_le.mp hc).2]

private lemma exists_median_fin_three (r : Fin 3 → ℝ) (hr : ∀ k, |r k| ≤ 1 / 2) :
    ∃ m : Fin 3, (∑ k : Fin 3, |r k - r m|) ≤ 1 := by
  rcases le_total (r 0) (r 1) with h01 | h10
  · rcases le_total (r 1) (r 2) with h12 | h21
    · exact ⟨1, by have := abs_sub_add_abs_sub_le_one (hr 0) (hr 2) h01 h12
                   rw [Fin.sum_univ_three, sub_self, abs_zero]; linarith⟩
    · rcases le_total (r 0) (r 2) with h02 | h20
      · exact ⟨2, by have := abs_sub_add_abs_sub_le_one (hr 0) (hr 1) h02 h21
                     rw [Fin.sum_univ_three, sub_self, abs_zero]; linarith⟩
      · exact ⟨0, by have := abs_sub_add_abs_sub_le_one (hr 2) (hr 1) h20 h01
                     rw [Fin.sum_univ_three, sub_self, abs_zero]; linarith⟩
  · rcases le_total (r 2) (r 1) with h21 | h12
    · exact ⟨1, by have := abs_sub_add_abs_sub_le_one (hr 2) (hr 0) h21 h10
                   rw [Fin.sum_univ_three, sub_self, abs_zero]; linarith⟩
    · rcases le_total (r 0) (r 2) with h02 | h20
      · exact ⟨0, by have := abs_sub_add_abs_sub_le_one (hr 1) (hr 2) h10 h02
                     rw [Fin.sum_univ_three, sub_self, abs_zero]; linarith⟩
      · exact ⟨2, by have := abs_sub_add_abs_sub_le_one (hr 1) (hr 0) h12 h20
                     rw [Fin.sum_univ_three, sub_self, abs_zero]; linarith⟩

private lemma eq_scaled_balancedZonotope_of_two_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0)
    {w : Fin (Matrix.gerzonBound 𝕜 2) → EuclideanSpace 𝕜 (Fin 2)} (hw : IsMaximalETF 𝕜 w) :
    convexHull ℝ (balancedHull 𝕜 (Set.range w)) =
      (((2 : ℕ) : ℝ) / ((Matrix.gerzonBound 𝕜 2 : ℝ) * konigTomczakBound 𝕜 2)) •
        balancedZonotope 𝕜 w := by
  have hd : Matrix.gerzonBound 𝕜 2 = 3 := Matrix.gerzonBound_of_I_eq_zero hI 2
  have hsqrt4 : √(((2 : ℕ) : ℝ) + 2) = 2 := by
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hC : ((2 : ℕ) : ℝ) / ((Matrix.gerzonBound 𝕜 2 : ℝ) * konigTomczakBound 𝕜 2) = 1 / 2 := by
    rw [hd, konigTomczakBound_of_I_eq_zero hI, hsqrt4]; norm_num
  refine Set.Subset.antisymm
    (hw.convexHull_balancedHull_subset_scaled_balancedZonotope (by decide)) ?_
  rw [hC]
  let e : Fin 3 ≃ Fin (Matrix.gerzonBound 𝕜 2) := (finCongr hd).symm
  let η : Fin 3 → 𝕜 := fun k ↦ if k = 0 then 1 else -scalarSign ⟪w (e 0), w (e k)⟫_𝕜
  have hη_norm : ∀ k : Fin 3, ‖η k‖ = 1 := fun k ↦ by
    by_cases hk : k = 0
    · simp [η, hk]
    · simp [η, hk]
  have hη_ne : ∀ k : Fin 3, η k ≠ 0 :=
    fun k ↦ norm_ne_zero_iff.mp (by rw [hη_norm k]; exact one_ne_zero)
  let w' : Fin 3 → EuclideanSpace 𝕜 (Fin 2) := fun k ↦ η k • w (e k)
  have hw'_sum : ∑ k : Fin 3, w' k = 0 := by
    have hsign := hw.eq_smul_sum_scalarSign (by decide) (e 0)
    rw [hC, ← e.sum_comp (fun i ↦ scalarSign ⟪w (e 0), w i⟫_𝕜 • w i), Fin.sum_univ_three] at hsign
    have h0 : scalarSign ⟪w (e 0), w (e 0)⟫_𝕜 • w (e 0) = w' 0 := by
      rw [inner_self_of_norm_eq_one (hw.norm_eq_one (e 0)), scalarSign_one, one_smul]; simp [w', η]
    have hk : ∀ k : Fin 3, k ≠ 0 → scalarSign ⟪w (e 0), w (e k)⟫_𝕜 • w (e k) = -w' k :=
      fun k hne ↦ by simp [w', η, hne]
    have hcoe : ((1 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) := by push_cast; rfl
    rw [h0, hk 1 (by decide), hk 2 (by decide), show w (e 0) = w' 0 by simp [w', η], hcoe] at hsign
    have h2 := congrArg ((2 : 𝕜) • ·) hsign
    rw [two_smul 𝕜 (w' 0), smul_smul (2 : 𝕜) (1 / 2 : 𝕜),
      show (2 : 𝕜) * (1 / 2 : 𝕜) = 1 by norm_num, one_smul] at h2
    rw [Fin.sum_univ_three]
    exact (by abel : w' 0 + w' 1 + w' 2 = (w' 0 + w' 0) - (w' 0 + -w' 1 + -w' 2)).trans
      (sub_eq_zero.mpr h2)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, ha, rfl⟩ := mem_balancedZonotope_iff.mp hz; dsimp only
  have _ : Nonempty (Fin (Matrix.gerzonBound 𝕜 2)) := ⟨e 0⟩
  rw [mem_convexHull_balancedHull_fintype_iff]
  let b : Fin 3 → 𝕜 := fun k ↦ (1 / 2 : 𝕜) * a (e k) * (η k)⁻¹
  let r : Fin 3 → ℝ := fun k ↦ RCLike.re (b k)
  have hb_eq : ∀ k : Fin 3, (r k : 𝕜) = b k := fun k ↦ eq_ofReal_re_of_I_eq_zero hI (b k)
  have hr_le : ∀ k : Fin 3, |r k| ≤ 1 / 2 := fun k ↦ by
    have hhalf : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by simp
    rw [← RCLike.norm_ofReal (K := 𝕜), hb_eq k, show b k = (1 / 2 : 𝕜) * a (e k) * (η k)⁻¹ from rfl,
      norm_mul, norm_mul, norm_inv, hhalf, hη_norm k, inv_one, mul_one]
    linarith [ha (e k)]
  obtain ⟨m, hm⟩ := exists_median_fin_three r hr_le
  refine ⟨fun i ↦ ((r (e.symm i) - r m : ℝ) : 𝕜) * η (e.symm i), ?_, ?_⟩
  · rw [← e.sum_comp]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le hm
    dsimp only; rw [e.symm_apply_apply, norm_mul, hη_norm k, mul_one, RCLike.norm_ofReal]
  · rw [← e.sum_comp]
    have hcongr : (∑ k : Fin 3, (((r (e.symm (e k)) - r m : ℝ) : 𝕜) * η (e.symm (e k))) •
          w (e k)) = ∑ k : Fin 3, ((r k : 𝕜) - (r m : 𝕜)) • w' k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [e.symm_apply_apply, RCLike.ofReal_sub, mul_smul]
    have hsplit : (∑ k : Fin 3, ((r k : 𝕜) - (r m : 𝕜)) • w' k) =
        (∑ k : Fin 3, b k • w' k) - (r m : 𝕜) • ∑ k : Fin 3, w' k := by
      simp_rw [sub_smul, hb_eq, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hcongr, hsplit, hw'_sum, smul_zero, sub_zero, ← algebraMap_smul 𝕜 (1 / 2 : ℝ),
      RCLike.algebraMap_eq_ofReal, Finset.smul_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((1 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) by push_cast; rfl]; dsimp [b, w']
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hη_ne k), mul_one, ← mul_smul]

private lemma eq_sup_norm_inner_of_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    (heq : convexHull ℝ (balancedHull 𝕜 (Set.range w)) =
      ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) • balancedZonotope 𝕜 w)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    have _ : Nonempty (Fin (Matrix.gerzonBound 𝕜 n)) :=
      ⟨⟨0, Nat.zero_lt_of_lt (Matrix.one_lt_gerzonBound 𝕜 (by omega))⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖⟪w i, x⟫_𝕜‖) =
      ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) *
        ∑ i : Fin (Matrix.gerzonBound 𝕜 n), ‖⟪w i, x⟫_𝕜‖ := by
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  let i₀ : Fin d := ⟨0, by omega⟩
  have _ : Nonempty (Fin d) := ⟨i₀⟩
  let C : ℝ := (n : ℝ) / ((d : ℝ) * konigTomczakBound 𝕜 n)
  have hC_pos : 0 < C := div_pos (Nat.cast_pos.mpr (by omega))
    (mul_pos (Nat.cast_pos.mpr (by omega)) (konigTomczakBound_pos 𝕜 (by omega)))
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ‖⟪w i, x⟫_𝕜‖)
  have hS_nonneg : 0 ≤ S := (norm_nonneg ⟪w i₀, x⟫_𝕜).trans
    (Finset.le_sup' (f := fun i : Fin d ↦ ‖⟪w i, x⟫_𝕜‖) (Finset.mem_univ i₀))
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
  · calc ‖⟪w j, x⟫_𝕜‖
        = C * ‖∑ i : Fin d, conj (scalarSign ⟪w j, w i⟫_𝕜) * ⟪w i, x⟫_𝕜‖ := by
          nth_rw 1 [hw.eq_smul_sum_scalarSign hn j]
          rw [inner_smul_left, norm_mul, RCLike.conj_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg hC_pos.le, sum_inner]; simp_rw [inner_smul_left]; rfl
      _ ≤ C * ∑ i : Fin d, ‖conj (scalarSign ⟪w j, w i⟫_𝕜) * ⟪w i, x⟫_𝕜‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ C * ∑ i : Fin d, ‖⟪w i, x⟫_𝕜‖ := by
          gcongr with i; rw [norm_mul, RCLike.norm_conj]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_scalarSign_le_one _)
  · let z : EuclideanSpace 𝕜 (Fin n) := ∑ i : Fin d, scalarSign ⟪x, w i⟫_𝕜 • w i
    have hy_mem : C • z ∈ convexHull ℝ (balancedHull 𝕜 (Set.range w)) := by
      rw [heq]; exact Set.smul_mem_smul_set (mem_balancedZonotope_iff.mpr
        ⟨fun i ↦ scalarSign ⟪x, w i⟫_𝕜, fun i ↦ norm_scalarSign_le_one _, rfl⟩)
    obtain ⟨α, hα_le, hα_eq⟩ := mem_convexHull_balancedHull_fintype_iff.mp hy_mem
    have hy_inner : ‖⟪C • z, x⟫_𝕜‖ = C * ∑ i : Fin d, ‖⟪w i, x⟫_𝕜‖ := by
      rw [← algebraMap_smul 𝕜 C z, RCLike.algebraMap_eq_ofReal, inner_smul_left, RCLike.conj_ofReal]
      have hz_inner : ⟪z, x⟫_𝕜 = ((∑ i : Fin d, ‖⟪w i, x⟫_𝕜‖ : ℝ) : 𝕜) := by
        dsimp [z]; rw [sum_inner, RCLike.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_smul_left, ← RCLike.star_def, star_scalarSign, RCLike.star_def, inner_conj_symm,
            scalarSign_mul_self]
      rw [hz_inner, ← RCLike.ofReal_mul, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg hC_pos.le (Finset.sum_nonneg fun i _ ↦ norm_nonneg _))]
    rw [← hy_inner, ← hα_eq, sum_inner]
    calc ‖∑ i : Fin d, ⟪α i • w i, x⟫_𝕜‖
        ≤ ∑ i : Fin d, ‖⟪α i • w i, x⟫_𝕜‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖α i‖ * ‖⟪w i, x⟫_𝕜‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, norm_mul, RCLike.norm_conj]
      _ ≤ ∑ i : Fin d, ‖α i‖ * S := by
          gcongr with i
          exact Finset.le_sup' (f := fun j : Fin d ↦ ‖⟪w j, x⟫_𝕜‖) (Finset.mem_univ i)
      _ = (∑ i : Fin d, ‖α i‖) * S := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * S := mul_le_mul_of_nonneg_right hα_le hS_nonneg
      _ = S := one_mul S

private lemma exists_phase_aligned_etf {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w)
    (i₀ : Fin (Matrix.gerzonBound 𝕜 n)) :
    ∃ w' : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n),
      (∀ i, ‖w' i‖ = 1) ∧ (∀ i x, ‖⟪w' i, x⟫_𝕜‖ = ‖⟪w i, x⟫_𝕜‖) ∧
      (∀ i, i ≠ i₀ → ⟪w' i, w' i₀⟫_𝕜 = (Matrix.welchMaxCoherence 𝕜 n : 𝕜)) ∧
      (∀ i, i ≠ i₀ → ⟪w' i₀, w' i - (Matrix.welchMaxCoherence 𝕜 n : 𝕜) • w' i₀⟫_𝕜 = 0) ∧
      (∀ i, i ≠ i₀ → ‖w' i - (Matrix.welchMaxCoherence 𝕜 n : 𝕜) • w' i₀‖ ^ 2 =
        1 - Matrix.welchMaxCoherence 𝕜 n ^ 2) := by
  classical
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let η : Fin (Matrix.gerzonBound 𝕜 n) → 𝕜 :=
    fun i ↦ if i = i₀ then 1 else scalarSign ⟪w i₀, w i⟫_𝕜
  have hη_norm : ∀ i, ‖η i‖ = 1 := fun i ↦ by
    by_cases hi : i = i₀
    · simp [η, hi]
    · simp [η, hi]
  obtain ⟨w', hw'_def⟩ : ∃ w' : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n),
      ∀ i, w' i = η i • w i := ⟨fun i ↦ η i • w i, fun _ ↦ rfl⟩
  have hw'0 : w' i₀ = w i₀ := by simp [hw'_def, η]
  have hw'_norm : ∀ i, ‖w' i‖ = 1 := fun i ↦ by
    rw [hw'_def, norm_smul, hη_norm i, one_mul, hw.norm_eq_one i]
  have hw'_inner_norm : ∀ i x, ‖⟪w' i, x⟫_𝕜‖ = ‖⟪w i, x⟫_𝕜‖ := fun i x ↦ by
    rw [hw'_def, inner_smul_left, norm_mul, RCLike.norm_conj, hη_norm i, one_mul]
  have hw'_inner_i0 : ∀ i, i ≠ i₀ → ⟪w' i, w' i₀⟫_𝕜 = (φ : 𝕜) := fun i hi ↦ by
    have hηi : η i = scalarSign ⟪w i₀, w i⟫_𝕜 := by simp [η, hi]
    rw [hw'0, hw'_def i, inner_smul_left, hηi, ← RCLike.star_def, star_scalarSign, RCLike.star_def,
      inner_conj_symm, scalarSign_mul_self, hw.norm_inner_of_ne hi]
  have hsymm : ∀ i, i ≠ i₀ → ⟪w' i₀, w' i⟫_𝕜 = (φ : 𝕜) := fun i hi ↦ by
    rw [← inner_conj_symm, hw'_inner_i0 i hi, RCLike.conj_ofReal]
  have hw'_orth : ∀ i, i ≠ i₀ → ⟪w' i₀, w' i - (φ : 𝕜) • w' i₀⟫_𝕜 = 0 := fun i hi ↦ by
    rw [inner_sub_right, inner_smul_right, hsymm i hi, inner_self_of_norm_eq_one (hw'_norm i₀),
      mul_one, sub_self]
  refine ⟨w', hw'_norm, hw'_inner_norm, hw'_inner_i0, hw'_orth, fun i hi ↦ ?_⟩
  have hcalc : ⟪w' i - (φ : 𝕜) • w' i₀, w' i - (φ : 𝕜) • w' i₀⟫_𝕜 = ((1 - φ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
      inner_self_of_norm_eq_one (hw'_norm i), inner_self_of_norm_eq_one (hw'_norm i₀),
      hw'_inner_i0 i hi, hsymm i hi]
    push_cast; ring
  have hre := congrArg RCLike.re hcalc
  rwa [inner_self_eq_norm_sq, RCLike.ofReal_re] at hre

private lemma sup_norm_inner_add_eq_one {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} [Nonempty (Fin d)]
    {w' : Fin d → EuclideanSpace 𝕜 (Fin n)} {i₀ : Fin d} {φ : ℝ}
    (hw'0 : ‖w' i₀‖ = 1) (hw'_i0 : ∀ j, j ≠ i₀ → ⟪w' j, w' i₀⟫_𝕜 = (φ : 𝕜))
    {u : EuclideanSpace 𝕜 (Fin n)} (hu : ⟪w' i₀, u⟫_𝕜 = 0)
    (hbound : ∀ j, j ≠ i₀ → ‖(φ : 𝕜) + ⟪w' j, u⟫_𝕜‖ ≤ 1) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖⟪w' j, w' i₀ + u⟫_𝕜‖) = 1 := by
  have hi0 : ‖⟪w' i₀, w' i₀ + u⟫_𝕜‖ = 1 := by
    rw [inner_add_right, hu, add_zero, inner_self_of_norm_eq_one hw'0, norm_one]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
    (hi0 ▸ Finset.le_sup' (f := fun j : Fin d ↦ ‖⟪w' j, w' i₀ + u⟫_𝕜‖) (Finset.mem_univ i₀))
  by_cases hj : j = i₀
  · rw [hj, hi0]
  · rw [inner_add_right, hw'_i0 j hj]; exact hbound j hj

private lemma false_of_phase_aligned_I_ne_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {w' : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)}
    {i₀ i₁ : Fin (Matrix.gerzonBound 𝕜 n)} (hi₁₀ : i₁ ≠ i₀) (hw'_norm : ∀ i, ‖w' i‖ = 1)
    (hw'_inner_i0 : ∀ i, i ≠ i₀ → ⟪w' i, w' i₀⟫_𝕜 = (Matrix.welchMaxCoherence 𝕜 n : 𝕜))
    (hp_orth : ⟪w' i₀, w' i₁ - (Matrix.welchMaxCoherence 𝕜 n : 𝕜) • w' i₀⟫_𝕜 = 0)
    (hp_sq : ‖w' i₁ - (Matrix.welchMaxCoherence 𝕜 n : 𝕜) • w' i₀‖ ^ 2 =
      1 - Matrix.welchMaxCoherence 𝕜 n ^ 2)
    (hdual : have _ : Nonempty (Fin (Matrix.gerzonBound 𝕜 n)) := ⟨i₀⟩
      ∀ x : EuclideanSpace 𝕜 (Fin n),
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖⟪w' j, x⟫_𝕜‖) =
          ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) *
            ∑ j : Fin (Matrix.gerzonBound 𝕜 n), ‖⟪w' j, x⟫_𝕜‖) : False := by
  classical
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let C : ℝ := (n : ℝ) / ((d : ℝ) * konigTomczakBound 𝕜 n)
  have _ : Nonempty (Fin d) := ⟨i₀⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  have hC_pos : 0 < C := div_pos hn_pos (mul_pos hd_pos (konigTomczakBound_pos 𝕜 (by omega)))
  have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
    (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
  have hnormI : ‖(RCLike.I : 𝕜)‖ = 1 := by
    have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by rw [RCLike.norm_sq_eq_def, RCLike.I_re, himI]; ring
    nlinarith [norm_nonneg (RCLike.I : 𝕜)]
  let p : EuclideanSpace 𝕜 (Fin n) := w' i₁ - (φ : 𝕜) • w' i₀
  have hp_pos : 0 < ‖p‖ := by
    have hpos : 0 < ‖p‖ ^ 2 := by change 0 < ‖w' i₁ - (φ : 𝕜) • w' i₀‖ ^ 2; rw [hp_sq]; nlinarith
    nlinarith [norm_nonneg p]
  let v : EuclideanSpace 𝕜 (Fin n) := ((RCLike.I : 𝕜) * ((‖p‖⁻¹ : ℝ) : 𝕜)) • p
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_smul, norm_mul, hnormI, one_mul, RCLike.norm_ofReal, abs_inv,
      abs_of_nonneg (norm_nonneg p), inv_mul_cancel₀ hp_pos.ne']
  have hv_orth : ⟪w' i₀, v⟫_𝕜 = 0 := by dsimp [v]; rw [inner_smul_right, hp_orth, mul_zero]
  have hv_i1 : ⟪w' i₁, v⟫_𝕜 = ((‖p‖ : ℝ) : 𝕜) * (RCLike.I : 𝕜) := by
    have hw'1_eq : w' i₁ = p + (φ : 𝕜) • w' i₀ := by simp [p]
    rw [hw'1_eq, inner_add_left, inner_smul_left, hv_orth, mul_zero, add_zero]
    dsimp [v]; rw [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_assoc]
    have hcancel : ((‖p‖⁻¹ : ℝ) : 𝕜) * (‖p‖ : 𝕜) ^ 2 = (‖p‖ : 𝕜) := by
      rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul]; congr 1; field_simp [hp_pos.ne']
    rw [hcancel, mul_comm]
  let t : ℝ := (1 - φ) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  let x₁ : EuclideanSpace 𝕜 (Fin n) := w' i₀ + (t : 𝕜) • v
  let x₂ : EuclideanSpace 𝕜 (Fin n) := w' i₀ - (t : 𝕜) • v
  have hsum_sign : ∀ s_sign : ℝ, |s_sign| = 1 →
      C * (∑ j : Fin d, ‖⟪w' j, w' i₀ + ((s_sign * t : ℝ) : 𝕜) • v⟫_𝕜‖) = 1 := by
    intro s_sign hs_sign
    refine (hdual _).symm.trans (sup_norm_inner_add_eq_one (hw'_norm i₀) hw'_inner_i0
      (by rw [inner_smul_right, hv_orth, mul_zero]) fun j _ ↦ ?_)
    rw [inner_smul_right]
    calc ‖(φ : 𝕜) + ((s_sign * t : ℝ) : 𝕜) * ⟪w' j, v⟫_𝕜‖
        ≤ ‖(φ : 𝕜)‖ + ‖((s_sign * t : ℝ) : 𝕜) * ⟪w' j, v⟫_𝕜‖ := norm_add_le _ _
      _ = φ + t * ‖⟪w' j, v⟫_𝕜‖ := by
          rw [RCLike.norm_ofReal, abs_of_pos hφ_pos, norm_mul, RCLike.norm_ofReal, abs_mul,
            hs_sign, one_mul, abs_of_pos ht_pos]
      _ ≤ φ + t * (‖w' j‖ * ‖v‖) := by gcongr; exact norm_inner_le_norm (w' j) v
      _ = φ + (1 - φ) / 2 := by rw [hw'_norm j, hv_norm, mul_one, mul_one]
      _ ≤ 1 := by linarith
  have hsum1 : C * (∑ j : Fin d, ‖⟪w' j, x₁⟫_𝕜‖) = 1 := by
    simpa [x₁] using hsum_sign 1 (by norm_num)
  have hsum2 : C * (∑ j : Fin d, ‖⟪w' j, x₂⟫_𝕜‖) = 1 := by
    have hx₂ : x₂ = w' i₀ + (((-1 : ℝ) * t : ℝ) : 𝕜) • v := by
      dsimp [x₂]; rw [neg_one_mul, RCLike.ofReal_neg, neg_smul, sub_eq_add_neg]
    rw [hx₂]; exact hsum_sign (-1) (by norm_num)
  have hupper : C * (∑ j : Fin d, (‖⟪w' j, x₁⟫_𝕜‖ + ‖⟪w' j, x₂⟫_𝕜‖)) = 2 := by
    rw [Finset.sum_add_distrib, mul_add, hsum1, hsum2]; norm_num
  have hi0_eq : ‖⟪w' i₀, x₁⟫_𝕜‖ + ‖⟪w' i₀, x₂⟫_𝕜‖ = 2 := by
    dsimp [x₁, x₂]
    rw [inner_add_right, inner_sub_right, inner_smul_right, hv_orth, mul_zero, add_zero, sub_zero,
      inner_self_of_norm_eq_one (hw'_norm i₀), norm_one]; norm_num
  have hoff_ge : ∀ j ∈ Finset.univ.erase i₀,
      2 * φ ≤ ‖⟪w' j, x₁⟫_𝕜‖ + ‖⟪w' j, x₂⟫_𝕜‖ := fun j hj ↦ by
    have hadd : ⟪w' j, x₁⟫_𝕜 + ⟪w' j, x₂⟫_𝕜 = ((2 * φ : ℝ) : 𝕜) := by
      dsimp [x₁, x₂]
      rw [inner_add_right, inner_sub_right, hw'_inner_i0 j (Finset.ne_of_mem_erase hj)]
      push_cast; ring
    calc 2 * φ = ‖((2 * φ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
      _ = ‖⟪w' j, x₁⟫_𝕜 + ⟪w' j, x₂⟫_𝕜‖ := by rw [hadd]
      _ ≤ ‖⟪w' j, x₁⟫_𝕜‖ + ‖⟪w' j, x₂⟫_𝕜‖ := norm_add_le _ _
  have hnorm_im : ∀ b : ℝ, b ≠ 0 → φ < ‖(φ : 𝕜) + (b : 𝕜) * (RCLike.I : 𝕜)‖ := fun b hb ↦ by
    let z : 𝕜 := (φ : 𝕜) + (b : 𝕜) * (RCLike.I : 𝕜)
    have hre : RCLike.re z = φ := by
      dsimp [z]; rw [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_re, RCLike.I_re,
        RCLike.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have him : RCLike.im z = b := by
      dsimp [z]; rw [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re, himI,
        RCLike.ofReal_im, RCLike.I_re, mul_zero, add_zero, zero_add, mul_one]
    have hsq : φ ^ 2 < ‖z‖ ^ 2 := by
      rw [RCLike.norm_sq_eq_def, hre, him]; nlinarith [mul_self_pos.mpr hb]
    nlinarith [norm_nonneg z]
  have hi1_gt : 2 * φ < ‖⟪w' i₁, x₁⟫_𝕜‖ + ‖⟪w' i₁, x₂⟫_𝕜‖ := by
    have htp : t * ‖p‖ ≠ 0 := (mul_pos ht_pos hp_pos).ne'
    have hx1_i1 : ⟪w' i₁, x₁⟫_𝕜 = (φ : 𝕜) + ((t * ‖p‖ : ℝ) : 𝕜) * (RCLike.I : 𝕜) := by
      dsimp [x₁]; rw [inner_add_right, inner_smul_right, hw'_inner_i0 i₁ hi₁₀, hv_i1,
        RCLike.ofReal_mul, mul_assoc]
    have hx2_i1 : ⟪w' i₁, x₂⟫_𝕜 = (φ : 𝕜) + ((-(t * ‖p‖) : ℝ) : 𝕜) * (RCLike.I : 𝕜) := by
      dsimp [x₂]; rw [inner_sub_right, inner_smul_right, hw'_inner_i0 i₁ hi₁₀, hv_i1,
        RCLike.ofReal_neg, RCLike.ofReal_mul, neg_mul, ← sub_eq_add_neg, mul_assoc]
    linarith [hx1_i1 ▸ hnorm_im (t * ‖p‖) htp,
      hx2_i1 ▸ hnorm_im (-(t * ‖p‖)) (neg_ne_zero.mpr htp)]
  have hsum_erase_lt : ((d : ℝ) - 1) * (2 * φ) <
      ∑ j ∈ Finset.univ.erase i₀, (‖⟪w' j, x₁⟫_𝕜‖ + ‖⟪w' j, x₂⟫_𝕜‖) := by
    have hcard : ((Finset.univ.erase i₀).card : ℝ) = (d : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    calc ((d : ℝ) - 1) * (2 * φ)
        = ∑ _j ∈ Finset.univ.erase i₀, (2 * φ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ < ∑ j ∈ Finset.univ.erase i₀, (‖⟪w' j, x₁⟫_𝕜‖ + ‖⟪w' j, x₂⟫_𝕜‖) :=
          Finset.sum_lt_sum hoff_ge ⟨i₁, Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ _⟩, hi1_gt⟩
  have hsum_lt : 2 * (((d : ℝ) - 1) * φ + 1) <
      ∑ j : Fin d, (‖⟪w' j, x₁⟫_𝕜‖ + ‖⟪w' j, x₂⟫_𝕜‖) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi0_eq]; linarith
  have hC_etf : C * (((d : ℝ) - 1) * φ + 1) = 1 := by
    dsimp only [C, d, φ]; rw [konigTomczakBound_eq_etf_formula 𝕜 hn]
    have hpos_etf :
        0 < ((Matrix.gerzonBound 𝕜 n : ℝ) - 1) * Matrix.welchMaxCoherence 𝕜 n + 1 := by
      have : (1 : ℝ) < Matrix.gerzonBound 𝕜 n := by exact_mod_cast hd_gt
      nlinarith
    field_simp [hn_pos.ne', hd_pos.ne', hpos_etf.ne']
  have := mul_lt_mul_of_pos_left hsum_lt hC_pos
  nlinarith [hC_etf, hupper]

/-- For any maximal ETF $w$ in $\mathbb{K}^n$ (`2 ≤ n`), the inclusion
$\mathrm{absconv}(w) \subseteq \frac{n}{d_{\mathbb{K}}(n) \delta_{\mathbb{K}}(n)} Z(w)$ is an
equality if and only if $n = 2$ and $\mathbb{K}$ is real (`(RCLike.I : 𝕜) = 0`). -/
theorem IsMaximalETF.convexHull_balancedHull_eq_scaled_balancedZonotope_iff {𝕜 : Type*}
    [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)} (hw : IsMaximalETF 𝕜 w) :
    convexHull ℝ (balancedHull 𝕜 (Set.range w)) =
      ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
        balancedZonotope 𝕜 w ↔
      n = 2 ∧ (RCLike.I : 𝕜) = 0 := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨hn2, hI⟩ ↦ by
    subst hn2; exact eq_scaled_balancedZonotope_of_two_of_I_eq_zero hI hw⟩
  let d : ℕ := Matrix.gerzonBound 𝕜 n
  let φ : ℝ := Matrix.welchMaxCoherence 𝕜 n
  let C : ℝ := (n : ℝ) / ((d : ℝ) * konigTomczakBound 𝕜 n)
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hφ_lt : φ < 1 := Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)
  have hC_pos : 0 < C := div_pos (Nat.cast_pos.mpr (by omega))
    (mul_pos (Nat.cast_pos.mpr (by omega)) (konigTomczakBound_pos 𝕜 (by omega)))
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := Fin.ne_of_val_ne Nat.one_ne_zero
  have _ : Nonempty (Fin d) := ⟨i₀⟩
  obtain ⟨w', hw'_norm, hw'_inner_norm, hw'_inner_i0, hw'_orth, hp_sq⟩ :=
    exists_phase_aligned_etf hw i₀
  have hdual : ∀ x : EuclideanSpace 𝕜 (Fin n),
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖⟪w' j, x⟫_𝕜‖) =
        C * ∑ j : Fin d, ‖⟪w' j, x⟫_𝕜‖ := fun x ↦ by
    simpa [← hw'_inner_norm] using eq_sup_norm_inner_of_eq hn hw heq x
  by_cases hI : (RCLike.I : 𝕜) = 0
  · refine ⟨?_, hI⟩
    by_contra hn_ne
    have hn3 : 3 ≤ n := by omega
    have hφ_lt_half : φ < 1 / 2 := by
      dsimp [φ]; rw [Matrix.welchMaxCoherence_of_I_eq_zero hI]
      have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      exact one_div_lt_one_div_of_lt two_pos ((Real.lt_sqrt (by positivity)).mpr (by linarith))
    let p : EuclideanSpace 𝕜 (Fin n) := w' i₁ - (φ : 𝕜) • w' i₀
    have hp_orth : ⟪w' i₀, p⟫_𝕜 = 0 := hw'_orth i₁ hi₁₀
    let s : Finset (Fin d) := Finset.univ.erase i₀
    have hs_ne : s.Nonempty := ⟨i₁, Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ _⟩⟩
    have hi1_p_pos : 0 < ‖⟪w' i₁, p⟫_𝕜‖ := by
      have hw'1_eq : w' i₁ = p + (φ : 𝕜) • w' i₀ := by simp [p]
      rw [hw'1_eq, inner_add_left, inner_smul_left, hp_orth, mul_zero, add_zero,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal, hp_sq i₁ hi₁₀,
        abs_of_pos (by nlinarith)]
      nlinarith
    obtain ⟨j_star, hj_star, hM_eq⟩ := Finset.exists_mem_eq_sup' hs_ne (fun j ↦ ‖⟪w' j, p⟫_𝕜‖)
    let M : ℝ := s.sup' hs_ne (fun j ↦ ‖⟪w' j, p⟫_𝕜‖)
    have hM_pos : 0 < M := hi1_p_pos.trans_le
      (Finset.le_sup' (f := fun j ↦ ‖⟪w' j, p⟫_𝕜‖) (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ _⟩))
    let v : EuclideanSpace 𝕜 (Fin n) := if 0 ≤ RCLike.re ⟪w' j_star, p⟫_𝕜 then p else -p
    have hv_orth : ⟪w' i₀, v⟫_𝕜 = 0 := by dsimp [v]; split_ifs <;> simp [hp_orth]
    let r : Fin d → ℝ := fun j ↦ RCLike.re ⟪w' j, v⟫_𝕜
    have hr_coe : ∀ j, (r j : 𝕜) = ⟪w' j, v⟫_𝕜 :=
      fun j ↦ eq_ofReal_re_of_I_eq_zero hI ⟪w' j, v⟫_𝕜
    have hr_abs : ∀ j ∈ s, |r j| ≤ M := fun j hj ↦ by
      have hnorm_eq : |r j| = ‖⟪w' j, p⟫_𝕜‖ := by
        rw [← RCLike.norm_ofReal (K := 𝕜), hr_coe j]; dsimp [v]; split_ifs <;> simp
      exact hnorm_eq.trans_le (Finset.le_sup' (f := fun k ↦ ‖⟪w' k, p⟫_𝕜‖) hj)
    have hr_star : r j_star = M := by
      have hnorm_star : |RCLike.re ⟪w' j_star, p⟫_𝕜| = M := by
        rw [← RCLike.norm_ofReal (K := 𝕜), eq_ofReal_re_of_I_eq_zero hI]; exact hM_eq.symm
      dsimp [r, v]; split_ifs with hnonneg
      · rwa [abs_of_nonneg hnonneg] at hnorm_star
      · rw [inner_neg_right, map_neg]; rwa [abs_of_nonpos (le_of_not_ge hnonneg)] at hnorm_star
    let t₀ : ℝ := φ / M
    let T : ℝ := (1 - φ) / M
    have ht₀_pos : 0 < t₀ := div_pos hφ_pos hM_pos
    have ht₀_lt_T : t₀ < T := div_lt_div_of_pos_right (by linarith) hM_pos
    let g : ℝ → ℝ := fun t ↦ ∑ j ∈ s, |φ - t * r j|
    have hg_const : ∀ t : ℝ, 0 ≤ t → t ≤ T → g t = (1 - C) / C := fun t ht0 htT ↦ by
      let x_t : EuclideanSpace 𝕜 (Fin n) := w' i₀ + ((-t : ℝ) : 𝕜) • v
      have hi0_xt : ‖⟪w' i₀, x_t⟫_𝕜‖ = 1 := by
        dsimp [x_t]; rw [inner_add_right, inner_smul_right, hv_orth, mul_zero, add_zero,
          inner_self_of_norm_eq_one (hw'_norm i₀), norm_one]
      have hj_xt : ∀ j ∈ s, ‖⟪w' j, x_t⟫_𝕜‖ = |φ - t * r j| := fun j hj ↦ by
        dsimp [x_t]
        rw [inner_add_right, inner_smul_right, hw'_inner_i0 j (Finset.ne_of_mem_erase hj),
          ← hr_coe j, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, neg_mul, ← sub_eq_add_neg,
          RCLike.norm_ofReal]
      have hsup_xt :
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖⟪w' j, x_t⟫_𝕜‖) = 1 :=
        sup_norm_inner_add_eq_one (hw'_norm i₀) hw'_inner_i0
          (by rw [inner_smul_right, hv_orth, mul_zero]) fun j hj ↦ by
            have hjs : j ∈ s := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
            rw [← hw'_inner_i0 j hj, ← inner_add_right]; change ‖⟪w' j, x_t⟫_𝕜‖ ≤ 1
            rw [hj_xt j hjs]
            have hmul : t * |r j| ≤ T * M :=
              mul_le_mul htT (hr_abs j hjs) (abs_nonneg _) (ht0.trans htT)
            have hTM : T * M = 1 - φ := div_mul_cancel₀ (1 - φ) hM_pos.ne'
            calc |φ - t * r j|
                ≤ |φ| + |-(t * r j)| := by rw [sub_eq_add_neg]; exact abs_add_le _ _
              _ = φ + t * |r j| := by rw [abs_of_pos hφ_pos, abs_neg, abs_mul, abs_of_nonneg ht0]
              _ ≤ 1 := by linarith
      have hd_xt := hdual x_t
      rw [hsup_xt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi0_xt] at hd_xt
      have hsum_eq : ∑ j ∈ s, ‖⟪w' j, x_t⟫_𝕜‖ = g t := Finset.sum_congr rfl hj_xt
      change 1 = C * (1 + ∑ j ∈ s, ‖⟪w' j, x_t⟫_𝕜‖) at hd_xt
      rw [hsum_eq] at hd_xt; rw [eq_div_iff hC_pos.ne']; linarith
    let h : ℝ := min t₀ (T - t₀) / 2
    have hh_pos : 0 < h := div_pos (lt_min ht₀_pos (sub_pos.mpr ht₀_lt_T)) two_pos
    have hh_le_t0 : h ≤ t₀ := by have := min_le_left t₀ (T - t₀); dsimp [h]; linarith
    have hh_le_T : t₀ + h ≤ T := by have := min_le_right t₀ (T - t₀); dsimp [h]; linarith
    have hdiff_zero : g (t₀ + h) + g (t₀ - h) - 2 * g t₀ = 0 := by
      rw [hg_const (t₀ + h) (by linarith) hh_le_T,
        hg_const (t₀ - h) (by linarith) (by linarith), hg_const t₀ ht₀_pos.le ht₀_lt_T.le]; ring
    have hdiff_sum : g (t₀ + h) + g (t₀ - h) - 2 * g t₀ =
        ∑ j ∈ s, (|φ - (t₀ + h) * r j| + |φ - (t₀ - h) * r j| - 2 * |φ - t₀ * r j|) := by
      dsimp [g]; rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_nonneg : ∀ j ∈ s,
        0 ≤ |φ - (t₀ + h) * r j| + |φ - (t₀ - h) * r j| - 2 * |φ - t₀ * r j| := fun j _ ↦ by
      have hmid : (φ - (t₀ + h) * r j) + (φ - (t₀ - h) * r j) = 2 * (φ - t₀ * r j) := by ring
      have htri := abs_add_le (φ - (t₀ + h) * r j) (φ - (t₀ - h) * r j)
      rw [hmid, abs_mul, abs_of_pos two_pos] at htri; linarith
    have hstar_term : |φ - (t₀ + h) * r j_star| + |φ - (t₀ - h) * r j_star| -
        2 * |φ - t₀ * r j_star| = 2 * h * M := by
      have ht0M : t₀ * M = φ := div_mul_cancel₀ φ hM_pos.ne'
      rw [hr_star, show φ - (t₀ + h) * M = -(h * M) by rw [add_mul, ht0M]; ring,
        show φ - (t₀ - h) * M = h * M by rw [sub_mul, ht0M]; ring,
        show φ - t₀ * M = 0 by rw [ht0M, sub_self],
        abs_neg, abs_of_pos (mul_pos hh_pos hM_pos), abs_zero]; ring
    have hle_sum := Finset.single_le_sum hterm_nonneg hj_star
    rw [hstar_term, ← hdiff_sum, hdiff_zero] at hle_sum
    linarith [mul_pos (mul_pos two_pos hh_pos) hM_pos]
  · exact False.elim (false_of_phase_aligned_I_ne_zero hI hn hi₁₀ hw'_norm hw'_inner_i0
      (hw'_orth i₁ hi₁₀) (hp_sq i₁ hi₁₀) hdual)

end EqualityCharacterization

end Papers.arxiv_2505_24526
