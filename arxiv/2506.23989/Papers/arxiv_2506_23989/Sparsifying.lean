module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23989.Defs

/-!
# Section 4: Sparsifying the Matrix (`arXiv:2506.23989`)

This module proves all four lemmas of Section 4 of Balla, Hambardzumyan, and Tomon
(`arXiv:2506.23989`) under standard Lean axioms with explicit universal constants:

* **Lemma 4.1 (`lemma_disc`)**: Grothendieck discrepancy lower bound
  `c * ε ^ 2 * |M| / γ ≤ rectDiscrepancy M` for any Boolean matrix `M` with `gamma2 M ≤ γ` and
  `matrixDensity M ≤ 1 - ε`.
* **Lemma 4.2 (`lemma_half_sized`)**: every matrix `M` on nonempty index sets contains a
  half-sized submatrix `M[S × T]` (`|S| ≥ |m| / 2`, `|T| ≥ |n| / 2`) of density at most
  `p(M) - c₀ * disc(M) / (|m| * |n|)`.
* **Lemma 4.3 (`lemma_disc_decrement`)**: combining Lemmas 4.1 and 4.2 yields a single-step
  multiplicative density decrement `p(M[S × T]) ≤ (1 - c * ε ^ 2 / γ) * p(M)`.
* **Lemma 4.4 (`lemma_sparsifying`)**: iterating Lemma 4.3 and pruning high-degree rows and
  columns produces a submatrix of size at least `δ^{C γ / ε^2} |m| × δ^{C γ / ε^2} |n|` in which
  every row has at most `δ |T|` ones and every column has at most `δ |S|` ones.
-/

public section

open scoped BigOperators
open PaperLib PaperLib.Matrix

namespace Papers.arxiv_2506_23989

variable {m n : Type*}

/-- **Lemma 4.1 (`lemma:disc`)**: there exists an absolute constant `c > 0` (explicitly
`c = 1 / (8 * krivineConst)`) such that for every Boolean matrix `M ∈ {0, 1}^{m × n}`, `γ > 0`,
and `ε ∈ (0, 1]` with `gamma2 M ≤ γ` and `matrixDensity M ≤ 1 - ε` (in particular whenever
`ε ∈ (0, 1/2)` and `matrixDensity M ≤ 1/2`), we have
`c * ε ^ 2 * oneCount M / γ ≤ rectDiscrepancy M`. -/
theorem lemma_disc [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) (hγ : gamma2 M ≤ γ)
    (hp : matrixDensity M ≤ 1 - ε) :
    (1 / (8 * krivineConst)) * ε ^ 2 * oneCount M / γ ≤ rectDiscrepancy M := by
  have hkc : 0 < krivineConst := krivineConst_pos
  by_cases hM0 : M = 0
  · subst hM0; simp [oneCount_eq_sum, rectDiscrepancy_nonneg]
  have hγ1 : 1 ≤ γ := (one_le_gamma2_of_boolean_ne_zero hM hM0).trans hγ
  set p := matrixDensity M
  have hp_bounds := hM.matrixDensity_mem_Icc
  let N : Matrix m n ℝ := M - p • onesMatrix m n
  have hγN : gamma2 N ≤ 2 * γ := by
    calc gamma2 N ≤ gamma2 M + gamma2 (p • onesMatrix m n) := gamma2_sub_le _ _
      _ = gamma2 M + |p| * gamma2 (onesMatrix m n) := by rw [gamma2_smul]
      _ ≤ γ + 1 * 1 :=
        add_le_add hγ (mul_le_mul (by rw [abs_of_nonneg hp_bounds.1]; exact hp_bounds.2)
          ((show onesMatrix m n = Matrix.of fun _ _ ↦ 1 by ext; simp) ▸ gamma2_ones_le_one)
          (gamma2_nonneg _) zero_le_one)
      _ ≤ 2 * γ := by linarith
  have hN_sq : ε ^ 2 * oneCount M ≤ ∑ i : m, ∑ j : n, N i j ^ 2 := by
    simp only [oneCount_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases hM i j with h0 | h1
    · simp [N, h0, sq_nonneg]
    · simp only [N, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one,
        h1]
      have h1p : ε ≤ 1 - p := by linarith
      nlinarith
  have hgroth := sum_sq_le_four_mul_krivineConst_mul_cutNorm_mul_gamma2 N
  have hcut : cutNorm N = rectDiscrepancy M := rfl
  rw [hcut] at hgroth
  have hcomb : ε ^ 2 * oneCount M ≤ 8 * krivineConst * γ * rectDiscrepancy M :=
    hN_sq.trans <| hgroth.trans <| by
      have h := mul_le_mul_of_nonneg_left hγN
        (mul_nonneg (by positivity : 0 ≤ 4 * krivineConst) (rectDiscrepancy_nonneg M))
      linarith
  rw [div_le_iff₀ hγ0]
  have hpos8 : 0 < 8 * krivineConst := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hpos8.le)
  calc 1 / (8 * krivineConst) * ε ^ 2 * oneCount M
      = (8 * krivineConst)⁻¹ * (ε ^ 2 * oneCount M) := by ring
    _ ≤ (8 * krivineConst)⁻¹ * (8 * krivineConst * γ * rectDiscrepancy M) := hmul
    _ = rectDiscrepancy M * γ := by field_simp [hpos8.ne']

/-- One-dimensional half-subset averaging lemma: if `∑ x ∈ A, f x ≤ -δ` and `∑ x, f x ≤ δ / 4`
with `0 ≤ δ`, then some subset `S` of exact size `(Fintype.card α + 1) / 2` satisfies
`∑ x ∈ S, f x ≤ -δ / 12`. -/
private theorem exists_half_subset_sum_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (A : Finset α) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∑ x ∈ A, f x ≤ -δ) (htot : ∑ x : α, f x ≤ δ / 4) :
    ∃ S : Finset α, S.card = (Fintype.card α + 1) / 2 ∧ ∑ x ∈ S, f x ≤ -δ / 12 := by
  classical
  set N₀ := Fintype.card α
  have hN₀ : 1 ≤ N₀ := Fintype.card_pos
  set k := (N₀ + 1) / 2
  have hk_pos : 1 ≤ k := by omega
  have hk_le : k ≤ N₀ := by omega
  have hpow_avg : ∀ (U : Finset α) (r : ℕ), r ≤ U.card →
      (∑ R ∈ U.powersetCard r, ∑ x ∈ R, f x) * (U.card : ℝ) =
        ((U.card.choose r : ℝ) * (r : ℝ)) * (∑ x ∈ U, f x) := by
    intro U r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    have hUpos : 1 ≤ U.card := by omega
    have hcount : ∀ x ∈ U, ((U.powersetCard r).filter (x ∈ ·)).card =
        (U.card - 1).choose (r - 1) := fun x hx ↦ by
      have herase : (U.erase x).card = U.card - 1 := Finset.card_erase_of_mem hx
      rw [← herase, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun R _ ↦ R.erase x)
        (fun R hR ↦ by
          obtain ⟨hRU, hxR⟩ := Finset.mem_filter.mp hR
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hRU
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase x hsub, by rw [Finset.card_erase_of_mem hxR, hcard]⟩)
        (fun R₁ h₁ R₂ h₂ heq ↦ by
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq])
        (fun T hT ↦ by
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
          have hxT : x ∉ T := fun h ↦ Finset.notMem_erase x U (hsub h)
          refine ⟨insert x T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset_iff.mpr ⟨hx, hsub.trans (Finset.erase_subset x U)⟩,
              by rw [Finset.card_insert_of_notMem hxT, hcard]; omega⟩,
            Finset.mem_insert_self x T⟩, Finset.erase_insert hxT⟩)
    have hswap : (∑ R ∈ U.powersetCard r, ∑ x ∈ R, f x) =
        ((U.card - 1).choose (r - 1) : ℝ) * ∑ x ∈ U, f x := by
      calc ∑ R ∈ U.powersetCard r, ∑ x ∈ R, f x
          = ∑ R ∈ U.powersetCard r, ∑ x ∈ U, if x ∈ R then f x else 0 :=
            Finset.sum_congr rfl fun R hR ↦ by
              rw [← Finset.sum_filter,
                Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hR).1]
        _ = ∑ x ∈ U, ∑ R ∈ U.powersetCard r, if x ∈ R then f x else 0 := Finset.sum_comm
        _ = ∑ x ∈ U, ((U.card - 1).choose (r - 1) : ℝ) * f x :=
            Finset.sum_congr rfl fun x hx ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, hcount x hx, nsmul_eq_mul]
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hbinom : (U.card - 1).choose (r - 1) * U.card = U.card.choose r * r := by
      have h1 := Nat.add_one_mul_choose_eq (U.card - 1) (r - 1)
      have hu1 : U.card - 1 + 1 = U.card := by omega
      have hr1 : r - 1 + 1 = r := by omega
      rw [hu1, hr1] at h1
      linarith
    have hbinom_r : ((U.card - 1).choose (r - 1) : ℝ) * (U.card : ℝ) =
        (U.card.choose r : ℝ) * (r : ℝ) := by exact_mod_cast hbinom
    rw [hswap]
    linear_combination (∑ x ∈ U, f x) * hbinom_r
  by_cases hkA : k ≤ A.card
  · -- Sample a uniform `k`-subset `S ⊆ A`.
    let ℱ := A.powersetCard k
    have hcardℱ : 0 < (ℱ.card : ℝ) := by
      rw [Finset.card_powersetCard]; exact_mod_cast Nat.choose_pos hkA
    obtain ⟨S, hSℱ, hSmin⟩ := ℱ.exists_min_image (fun R ↦ ∑ x ∈ R, f x)
      (Finset.card_pos.mp (by exact_mod_cast hcardℱ))
    refine ⟨S, (Finset.mem_powersetCard.mp hSℱ).2, ?_⟩
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    have hrat : (1 / 2 : ℝ) ≤ (k : ℝ) / (A.card : ℝ) := by
      rw [div_le_div_iff₀ two_pos hApos]
      have hAN : A.card ≤ N₀ := Finset.card_le_univ A
      exact_mod_cast (show 1 * A.card ≤ k * 2 by omega)
    have havg : (∑ R ∈ ℱ, ∑ x ∈ R, f x) = (ℱ.card : ℝ) * (((k : ℝ) / A.card) * ∑ x ∈ A, f x) := by
      have h := hpow_avg A k hkA
      rw [← Finset.card_powersetCard] at h
      field_simp [hApos.ne']; linarith
    have hmin_le : (ℱ.card : ℝ) * (∑ x ∈ S, f x) ≤ ∑ R ∈ ℱ, ∑ x ∈ R, f x := by
      simpa using Finset.card_nsmul_le_sum ℱ (fun R ↦ ∑ x ∈ R, f x) _ hSmin
    rw [havg] at hmin_le
    have hle1 : ∑ x ∈ S, f x ≤ ((k : ℝ) / A.card) * ∑ x ∈ A, f x :=
      le_of_mul_le_mul_left hmin_le hcardℱ
    have hle2 : ((k : ℝ) / A.card) * ∑ x ∈ A, f x ≤ ((k : ℝ) / A.card) * (-δ) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  · -- `A.card < k`: extend `A` by a uniform `(k - A.card)`-subset of `Aᶜ`.
    push Not at hkA
    by_cases hN1 : N₀ = 1
    · have hk1 : k = 1 := by omega
      have hAemp : A = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hAemp, Finset.sum_empty] at hA
      have hδ0 : δ = 0 := by linarith
      exact ⟨Finset.univ, by rw [Finset.card_univ, show Fintype.card α = N₀ from rfl, hN1, hk1],
        by simpa [hδ0] using htot⟩
    have hN2 : 2 ≤ N₀ := by omega
    set r := k - A.card
    have hAc_card : Aᶜ.card = N₀ - A.card := by
      have := Finset.card_add_card_compl A
      change A.card + Aᶜ.card = N₀ at this; omega
    have hr_le : r ≤ Aᶜ.card := by omega
    have hAc_pos : (0 : ℝ) < Aᶜ.card := by exact_mod_cast (show 0 < Aᶜ.card by omega)
    let ℱ := Aᶜ.powersetCard r
    have hcardℱ : 0 < (ℱ.card : ℝ) := by
      rw [Finset.card_powersetCard]; exact_mod_cast Nat.choose_pos hr_le
    let g : Finset α → ℝ := fun R ↦ (∑ x ∈ A, f x) + ∑ x ∈ R, f x
    obtain ⟨R, hRℱ, hRmin⟩ := ℱ.exists_min_image g (Finset.card_pos.mp (by exact_mod_cast hcardℱ))
    have hRdisj : Disjoint A R :=
      disjoint_compl_right.mono_right (Finset.mem_powersetCard.mp hRℱ).1
    have hRcard : R.card = r := (Finset.mem_powersetCard.mp hRℱ).2
    refine ⟨A ∪ R, by rw [Finset.card_union_of_disjoint hRdisj, hRcard]; omega, ?_⟩
    rw [Finset.sum_union hRdisj]
    set θ : ℝ := (r : ℝ) / (Aᶜ.card : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hAc_pos).mpr (by exact_mod_cast hr_le)
    have h1θ : (1 / 3 : ℝ) ≤ 1 - θ := by
      have hsub : 1 - θ = ((N₀ - k : ℕ) : ℝ) / (Aᶜ.card : ℝ) := by
        rw [eq_div_iff hAc_pos.ne']
        have hnat : (N₀ - k) + r = Aᶜ.card := by omega
        have hnat_r : ((N₀ - k : ℕ) : ℝ) + (r : ℝ) = (Aᶜ.card : ℝ) := by exact_mod_cast hnat
        simp only [θ, sub_mul, one_mul, div_mul_cancel₀ _ hAc_pos.ne']
        linarith
      rw [hsub, div_le_div_iff₀ (by norm_num) hAc_pos]
      exact_mod_cast (show 1 * Aᶜ.card ≤ (N₀ - k) * 3 by omega)
    have havg : (∑ T ∈ ℱ, g T) =
        (ℱ.card : ℝ) * ((1 - θ) * (∑ x ∈ A, f x) + θ * (∑ x : α, f x)) := by
      simp only [g, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h := hpow_avg Aᶜ r hr_le
      rw [← Finset.card_powersetCard] at h
      have hRsum : (∑ T ∈ ℱ, ∑ x ∈ T, f x) = (ℱ.card : ℝ) * (θ * ∑ x ∈ Aᶜ, f x) := by
        simp only [θ]; field_simp [hAc_pos.ne']; linarith
      have hcompl : (∑ x ∈ A, f x) + (∑ x ∈ Aᶜ, f x) = ∑ x : α, f x :=
        Finset.sum_add_sum_compl A f
      rw [hRsum, ← hcompl]; ring
    have hmin_le : (ℱ.card : ℝ) * g R ≤ ∑ T ∈ ℱ, g T := by
      simpa using Finset.card_nsmul_le_sum ℱ g (g R) hRmin
    rw [havg] at hmin_le
    have hle := le_of_mul_le_mul_left hmin_le hcardℱ
    have hb1 : (1 - θ) * (∑ x ∈ A, f x) ≤ (1 - θ) * (-δ) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have hb2 : θ * (∑ x : α, f x) ≤ θ * (δ / 4) := mul_le_mul_of_nonneg_left htot hθ0
    change g R ≤ -δ / 12
    nlinarith

/-- Explicit positive constant `c_half = 1 / 20736` in Lemma 4.2 (`lemma:half_sized`). -/
@[expose] noncomputable def halfSizedConst : ℝ := 1 / 20736

/-- **Lemma 4.2 (`lemma:half_sized`)**: for every real matrix `M ∈ ℝ^{m × n}` on nonempty finite
index sets `m` and `n`, there exist `S : Finset m` and `T : Finset n` with
`|m| / 2 ≤ S.card`, `|n| / 2 ≤ T.card`, and
`matrixDensity (M[S × T]) ≤ matrixDensity M - halfSizedConst * rectDiscrepancy M / (|m| * |n|)`. -/
theorem lemma_half_sized [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (M : Matrix m n ℝ) :
    ∃ (S : Finset m) (T : Finset n),
      (Fintype.card m : ℝ) / 2 ≤ (S.card : ℝ) ∧
      (Fintype.card n : ℝ) / 2 ≤ (T.card : ℝ) ∧
      matrixDensity (M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)) ≤
        matrixDensity M -
          halfSizedConst * rectDiscrepancy M / ((Fintype.card m : ℝ) * Fintype.card n) := by
  classical
  set p := matrixDensity M
  set D := rectDiscrepancy M
  have hD : 0 ≤ D := rectDiscrepancy_nonneg M
  let N : Matrix m n ℝ := M - p • onesMatrix m n
  let rectN : Finset m → Finset n → ℝ := fun A B ↦ ∑ i ∈ A, ∑ j ∈ B, N i j
  have hN_tot : rectN Finset.univ Finset.univ = 0 := by
    simp only [rectN, N, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul,
      mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul := matrixDensity_mul_card M
    change oneCount M - (Fintype.card m : ℝ) * ((Fintype.card n : ℝ) * p) = 0
    linarith
  have hex_neg : ∃ (A₀ : Finset m) (B₀ : Finset n), rectN A₀ B₀ ≤ -D / 3 := by
    obtain ⟨A, B, hAB⟩ := exists_rect_eq_cutNorm N
    have hAB' : |rectN A B| = D := hAB
    have h4 : rectN A B + rectN A Bᶜ + rectN Aᶜ B + rectN Aᶜ Bᶜ = 0 := by
      have hr : ∀ X : Finset m, rectN X B + rectN X Bᶜ = rectN X Finset.univ := fun X ↦ by
        simp only [rectN, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_sum_compl B (N i)
      have hc : rectN A Finset.univ + rectN Aᶜ Finset.univ = rectN Finset.univ Finset.univ :=
        Finset.sum_add_sum_compl A fun i ↦ ∑ j : n, N i j
      linarith [hr A, hr Aᶜ, hc, hN_tot]
    rcases abs_cases (rectN A B) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · by_contra hall; push Not at hall
      linarith [hall A Bᶜ, hall Aᶜ B, hall Aᶜ Bᶜ]
    · exact ⟨A, B, by linarith⟩
  have hfrom_row : ∀ (X : Finset m) {η : ℝ}, 0 ≤ η → rectN X Finset.univ ≤ -η →
      ∃ (S : Finset m) (T : Finset n),
        S.card = (Fintype.card m + 1) / 2 ∧ T.card = (Fintype.card n + 1) / 2 ∧
        rectN S T ≤ -η / 144 := by
    intro X η hη hX
    obtain ⟨S, hSc, hS⟩ := exists_half_subset_sum_le (fun i ↦ ∑ j : n, N i j) X hη hX
      (by change rectN Finset.univ Finset.univ ≤ _; linarith)
    have hStot : ∑ j : n, ∑ i ∈ S, N i j ≤ -(η / 12) := by rw [Finset.sum_comm]; linarith
    obtain ⟨T, hTc, hT⟩ := exists_half_subset_sum_le (fun j ↦ ∑ i ∈ S, N i j) Finset.univ
      (by positivity : 0 ≤ η / 12) hStot (by linarith)
    refine ⟨S, T, hSc, hTc, ?_⟩
    have hsw : rectN S T = ∑ x ∈ T, ∑ i ∈ S, N i x := Finset.sum_comm
    linarith
  have hfrom_col : ∀ (Y : Finset n) {η : ℝ}, 0 ≤ η → rectN Finset.univ Y ≤ -η →
      ∃ (S : Finset m) (T : Finset n),
        S.card = (Fintype.card m + 1) / 2 ∧ T.card = (Fintype.card n + 1) / 2 ∧
        rectN S T ≤ -η / 144 := by
    intro Y η hη hY
    have hY' : ∑ j ∈ Y, ∑ i : m, N i j ≤ -η := by rw [Finset.sum_comm]; exact hY
    have htot' : ∑ j : n, ∑ i : m, N i j ≤ η / 4 := by
      rw [Finset.sum_comm]; change rectN Finset.univ Finset.univ ≤ _; linarith
    obtain ⟨T, hTc, hT⟩ := exists_half_subset_sum_le (fun j ↦ ∑ i : m, N i j) Y hη hY' htot'
    have hTtot : ∑ i : m, ∑ j ∈ T, N i j ≤ -(η / 12) := by
      have hsw : (∑ i : m, ∑ j ∈ T, N i j) = ∑ j ∈ T, ∑ i : m, N i j := Finset.sum_comm
      linarith
    obtain ⟨S, hSc, hS⟩ := exists_half_subset_sum_le (fun i ↦ ∑ j ∈ T, N i j) Finset.univ
      (by positivity : 0 ≤ η / 12) hTtot (by linarith)
    exact ⟨S, T, hSc, hTc, by linarith⟩
  have hex_ST : ∃ (S : Finset m) (T : Finset n),
      S.card = (Fintype.card m + 1) / 2 ∧ T.card = (Fintype.card n + 1) / 2 ∧
      rectN S T ≤ -halfSizedConst * D := by
    unfold halfSizedConst
    obtain ⟨A₀, B₀, hA₀B₀⟩ := hex_neg
    by_cases hrow : (D / 3) / 4 ≤ rectN A₀ Finset.univ
    · have hAc : rectN A₀ᶜ Finset.univ ≤ -(D / 12) := by
        have := Finset.sum_add_sum_compl A₀ fun i ↦ ∑ j : n, N i j
        change rectN A₀ Finset.univ + rectN A₀ᶜ Finset.univ = rectN Finset.univ Finset.univ at this
        linarith
      obtain ⟨S, T, hSc, hTc, hST⟩ := hfrom_row A₀ᶜ (by positivity) hAc
      exact ⟨S, T, hSc, hTc, by linarith⟩
    · push Not at hrow
      have hB₀ : ∑ j ∈ B₀, ∑ i ∈ A₀, N i j ≤ -(D / 3) := by rw [Finset.sum_comm]; linarith
      have htotB : ∑ j : n, ∑ i ∈ A₀, N i j ≤ (D / 3) / 4 := by
        rw [Finset.sum_comm]; exact hrow.le
      obtain ⟨T, hTc, hT⟩ := exists_half_subset_sum_le (fun j ↦ ∑ i ∈ A₀, N i j) B₀
        (by positivity) hB₀ htotB
      have hA₀T : rectN A₀ T ≤ -(D / 36) := by
        have hsw : rectN A₀ T = ∑ x ∈ T, ∑ i ∈ A₀, N i x := Finset.sum_comm
        linarith
      by_cases hcol : (D / 36) / 4 ≤ rectN Finset.univ T
      · have hTc_neg : rectN Finset.univ Tᶜ ≤ -(D / 144) := by
          have : rectN Finset.univ T + rectN Finset.univ Tᶜ = rectN Finset.univ Finset.univ := by
            simp only [rectN, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_sum_compl T (N i)
          linarith
        obtain ⟨S, T', hSc, hTc', hST'⟩ := hfrom_col Tᶜ (by positivity) hTc_neg
        exact ⟨S, T', hSc, hTc', by linarith⟩
      · push Not at hcol
        obtain ⟨S, hSc, hS⟩ := exists_half_subset_sum_le (fun i ↦ ∑ j ∈ T, N i j) A₀
          (by positivity) hA₀T hcol.le
        exact ⟨S, T, hSc, hTc, by linarith⟩
  obtain ⟨S, T, hSc, hTc, hST⟩ := hex_ST
  have hm1 : 1 ≤ Fintype.card m := Fintype.card_pos
  have hn1 : 1 ≤ Fintype.card n := Fintype.card_pos
  have hShalf : (Fintype.card m : ℝ) / 2 ≤ (S.card : ℝ) := by
    have : Fintype.card m ≤ S.card * 2 := by omega
    have hr : (Fintype.card m : ℝ) ≤ (S.card : ℝ) * 2 := by exact_mod_cast this
    linarith
  have hThalf : (Fintype.card n : ℝ) / 2 ≤ (T.card : ℝ) := by
    have : Fintype.card n ≤ T.card * 2 := by omega
    have hr : (Fintype.card n : ℝ) ≤ (T.card : ℝ) * 2 := by exact_mod_cast this
    linarith
  refine ⟨S, T, hShalf, hThalf, ?_⟩
  have hST_pos : (0 : ℝ) < (S.card : ℝ) * T.card := by
    have hSp : 0 < S.card := by omega
    have hTp : 0 < T.card := by omega
    positivity
  have hmn_pos : (0 : ℝ) < (Fintype.card m : ℝ) * Fintype.card n := by positivity
  have hST_le_mn : (S.card : ℝ) * T.card ≤ (Fintype.card m : ℝ) * Fintype.card n :=
    mul_le_mul (by exact_mod_cast Finset.card_le_univ S) (by exact_mod_cast Finset.card_le_univ T)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdens_eq : matrixDensity (M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)) =
      p + rectN S T / ((S.card : ℝ) * T.card) := by
    have hNsum : rectN S T = rectSum M S T - p * ((S.card : ℝ) * T.card) := by
      simp only [rectN, rectSum_eq_sum, N, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply,
        smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe, hNsum]
    have hSp' : (S.card : ℝ) ≠ 0 := fun h ↦ by simp [h] at hST_pos
    have hTp' : (T.card : ℝ) ≠ 0 := fun h ↦ by simp [h] at hST_pos
    field_simp [hSp', hTp']; ring
  rw [hdens_eq]
  have hdiv : halfSizedConst * D / ((Fintype.card m : ℝ) * Fintype.card n) ≤
      halfSizedConst * D / ((S.card : ℝ) * T.card) :=
    div_le_div_of_nonneg_left (by unfold halfSizedConst; positivity) hST_pos hST_le_mn
  have hneg_div : rectN S T / ((S.card : ℝ) * T.card) ≤
      -(halfSizedConst * D / ((S.card : ℝ) * T.card)) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hST_pos.le
  linarith

/-- Explicit universal constant `c_dec = halfSizedConst / (8 * krivineConst) > 0` in Lemma 4.3. -/
noncomputable def discDecrementConst : ℝ :=
  halfSizedConst / (8 * krivineConst)

/-- Positivity of `discDecrementConst`. -/
theorem discDecrementConst_pos : 0 < discDecrementConst := by
  unfold discDecrementConst halfSizedConst
  exact div_pos (by norm_num) (mul_pos (by norm_num) krivineConst_pos)

/-- **Lemma 4.3 (`lemma:disc_decrement`)**: for every Boolean matrix `M ∈ {0, 1}^{m × n}` on
nonempty finite index sets with `gamma2 M ≤ γ` (`γ > 0`) and `matrixDensity M ≤ 1 - ε`
(`ε > 0`, in particular when `ε ∈ (0, 1/2)` and `matrixDensity M ≤ 1/2`), there exist
`S : Finset m` and `T : Finset n` with `|m| / 2 ≤ S.card`, `|n| / 2 ≤ T.card`, and
`matrixDensity (M[S × T]) ≤ (1 - discDecrementConst * ε ^ 2 / γ) * matrixDensity M`. -/
theorem lemma_disc_decrement [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε)
    (hγ : gamma2 M ≤ γ) (hp : matrixDensity M ≤ 1 - ε) :
    ∃ (S : Finset m) (T : Finset n),
      (Fintype.card m : ℝ) / 2 ≤ (S.card : ℝ) ∧
      (Fintype.card n : ℝ) / 2 ≤ (T.card : ℝ) ∧
      matrixDensity (M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)) ≤
        (1 - discDecrementConst * ε ^ 2 / γ) * matrixDensity M := by
  obtain ⟨S, T, hS, hT, hdens⟩ := lemma_half_sized M
  refine ⟨S, T, hS, hT, hdens.trans ?_⟩
  have hdisc := lemma_disc hM hγ0 hε0 hγ hp
  have hmn : (0 : ℝ) < (Fintype.card m : ℝ) * Fintype.card n := by positivity
  have hmul : halfSizedConst * ((1 / (8 * krivineConst)) * ε ^ 2 * oneCount M / γ) /
      ((Fintype.card m : ℝ) * Fintype.card n) ≤
      halfSizedConst * rectDiscrepancy M / ((Fintype.card m : ℝ) * Fintype.card n) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdisc (by unfold halfSizedConst; norm_num)) hmn.le
  have halg : matrixDensity M -
      halfSizedConst * ((1 / (8 * krivineConst)) * ε ^ 2 * oneCount M / γ) /
        ((Fintype.card m : ℝ) * Fintype.card n) =
      (1 - discDecrementConst * ε ^ 2 / γ) * matrixDensity M := by
    simp only [discDecrementConst, matrixDensity_eq_div]
    have hkc : krivineConst ≠ 0 := krivineConst_pos.ne'
    field_simp [hγ0.ne', hmn.ne', hkc]
  linarith

/-- Iterating `lemma_disc_decrement` `I` times on a nonempty Boolean matrix. -/
private theorem iterate_disc_decrement [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε)
    (hγ : gamma2 M ≤ γ) (hp : matrixDensity M ≤ 1 - ε) :
    ∀ I : ℕ, ∃ (S : Finset m) (T : Finset n),
      (2 : ℝ) ^ (-(I : ℝ)) * (Fintype.card m : ℝ) ≤ (S.card : ℝ) ∧
      (2 : ℝ) ^ (-(I : ℝ)) * (Fintype.card n : ℝ) ≤ (T.card : ℝ) ∧
      matrixDensity (M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)) ≤
        Real.exp (-(I : ℝ) * (discDecrementConst * ε ^ 2 / γ)) * matrixDensity M := by
  intro I
  induction I with
  | zero =>
    refine ⟨Finset.univ, Finset.univ, by simp, by simp, ?_⟩
    have heq : matrixDensity (M.submatrix (fun i : (Finset.univ : Finset m) ↦ i.1)
        (fun j : (Finset.univ : Finset n) ↦ j.1)) = matrixDensity M := by
      simp [matrixDensity_eq_div, oneCount_eq_sum]
    simp [heq]
  | succ k ih =>
    obtain ⟨S, T, hSc, hTc, hpk⟩ := ih
    have hSpos : 0 < S.card := by
      have : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hSc
      exact_mod_cast this
    have hTpos : 0 < T.card := by
      have : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hTc
      exact_mod_cast this
    have : Nonempty S := Finset.Nonempty.to_subtype (Finset.card_pos.mp hSpos)
    have : Nonempty T := Finset.Nonempty.to_subtype (Finset.card_pos.mp hTpos)
    let Mk := M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)
    have hMk_bool : IsBooleanMatrix Mk := hM.submatrix _ _
    have hMk_γ : gamma2 Mk ≤ γ := (gamma2_submatrix_le M _ _).trans hγ
    have hexp_le : Real.exp (-(k : ℝ) * (discDecrementConst * ε ^ 2 / γ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr <| by
        have : 0 ≤ (k : ℝ) * (discDecrementConst * ε ^ 2 / γ) :=
          mul_nonneg (Nat.cast_nonneg k) (div_nonneg
            (mul_nonneg discDecrementConst_pos.le (sq_nonneg ε)) hγ0.le)
        linarith
    have hMk_p : matrixDensity Mk ≤ 1 - ε :=
      hpk.trans ((mul_le_of_le_one_left hM.matrixDensity_mem_Icc.1 hexp_le).trans hp)
    obtain ⟨S₁, T₁, hS₁, hT₁, hp₁⟩ := lemma_disc_decrement hMk_bool hγ0 hε0 hMk_γ hMk_p
    classical
    let S' : Finset m := S₁.image Subtype.val
    let T' : Finset n := T₁.image Subtype.val
    have hS'c : S'.card = S₁.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hT'c : T'.card = T₁.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hpow2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(k : ℝ)) / 2 := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring
    have hdens_eq : matrixDensity (M.submatrix (fun i : S' ↦ i.1) (fun j : T' ↦ j.1)) =
        matrixDensity (Mk.submatrix (fun i : S₁ ↦ i.1) (fun j : T₁ ↦ j.1)) := by
      simp only [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, hS'c, hT'c,
        rectSum_eq_sum, S', T']
      congr 1
      rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h]
      exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_image fun _ _ _ _ h ↦ Subtype.val_injective h
    refine ⟨S', T', ?_, ?_, ?_⟩
    · rw [hS'c, hpow2]
      simp only [Fintype.card_coe] at hS₁; linarith
    · rw [hT'c, hpow2]
      simp only [Fintype.card_coe] at hT₁; linarith
    · rw [hdens_eq]
      set α := discDecrementConst * ε ^ 2 / γ
      have h1sub : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
      have hstep : matrixDensity (Mk.submatrix (fun i : S₁ ↦ i.1) (fun j : T₁ ↦ j.1)) ≤
          Real.exp (-α) * matrixDensity Mk := by
        by_cases hnn : 0 ≤ 1 - α
        · exact hp₁.trans (mul_le_mul_of_nonneg_right h1sub hMk_bool.matrixDensity_mem_Icc.1)
        · exact hp₁.trans <|
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) hMk_bool.matrixDensity_mem_Icc.1).trans
              (mul_nonneg (Real.exp_pos _).le hMk_bool.matrixDensity_mem_Icc.1)
      calc matrixDensity (Mk.submatrix (fun i : S₁ ↦ i.1) (fun j : T₁ ↦ j.1))
          ≤ Real.exp (-α) * (Real.exp (-(k : ℝ) * α) * matrixDensity M) :=
            hstep.trans (mul_le_mul_of_nonneg_left hpk (Real.exp_pos _).le)
        _ = Real.exp (-((k + 1 : ℕ) : ℝ) * α) * matrixDensity M := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Explicit universal constant `C_sp > 0` in Lemma 4.4 (`lemma:sparsifying`). -/
noncomputable def sparsifyingConst : ℝ :=
  4 / discDecrementConst + 2

/-- Positivity of `sparsifyingConst`. -/
theorem sparsifyingConst_pos : 0 < sparsifyingConst := by
  unfold sparsifyingConst; linarith [div_pos (by norm_num : (0 : ℝ) < 4) discDecrementConst_pos]

/-- **Lemma 4.4 (`lemma:sparsifying`, Sparsifying Lemma)**: for every Boolean matrix
`M ∈ {0, 1}^{m × n}`, `γ > 0`, `ε ∈ (0, 1/2)`, and `δ ∈ (0, 1/2)` with `gamma2 M ≤ γ` and
`matrixDensity M ≤ 1 - ε`, there exist `S : Finset m` and `T : Finset n` with
`δ ^ (sparsifyingConst * γ / ε ^ 2) * |m| ≤ S.card`,
`δ ^ (sparsifyingConst * γ / ε ^ 2) * |n| ≤ T.card`, such that every row `i ∈ S` has at most
`δ * T.card` ones in `T` and every column `j ∈ T` has at most `δ * S.card` ones in `S`. -/
theorem lemma_sparsifying [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {γ ε δ : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : gamma2 M ≤ γ) (hp : matrixDensity M ≤ 1 - ε) :
    ∃ (S : Finset m) (T : Finset n),
      δ ^ (sparsifyingConst * γ / ε ^ 2) * (Fintype.card m : ℝ) ≤ (S.card : ℝ) ∧
      δ ^ (sparsifyingConst * γ / ε ^ 2) * (Fintype.card n : ℝ) ≤ (T.card : ℝ) ∧
      (∀ i ∈ S, ∑ j ∈ T, M i j ≤ δ * (T.card : ℝ)) ∧
      (∀ j ∈ T, ∑ i ∈ S, M i j ≤ δ * (S.card : ℝ)) := by
  classical
  have hC : 0 < sparsifyingConst := sparsifyingConst_pos
  have hδpow_le : δ ^ (sparsifyingConst * γ / ε ^ 2) ≤ 1 :=
    Real.rpow_le_one hδ0.le (by linarith) (by positivity)
  by_cases hM0 : M = 0
  · refine ⟨Finset.univ, Finset.univ, ?_, ?_, ?_, ?_⟩
    · simpa using mul_le_of_le_one_left (Nat.cast_nonneg (Fintype.card m)) hδpow_le
    · simpa using mul_le_of_le_one_left (Nat.cast_nonneg (Fintype.card n)) hδpow_le
    · intro i _; rw [hM0]; simp only [Matrix.zero_apply, Finset.sum_const_zero]; positivity
    · intro j _; rw [hM0]; simp only [Matrix.zero_apply, Finset.sum_const_zero]; positivity
  have : Nonempty m := by
    by_contra hm; rw [not_nonempty_iff] at hm; exact hM0 (by ext i; exact hm.elim i)
  have : Nonempty n := by
    by_contra hn; rw [not_nonempty_iff] at hn; exact hM0 (by ext _ j; exact hn.elim j)
  have hγ1 : 1 ≤ γ := (one_le_gamma2_of_boolean_ne_zero hM hM0).trans hγ
  have hcd : 0 < discDecrementConst := discDecrementConst_pos
  set α : ℝ := discDecrementConst * ε ^ 2 / γ
  have hα : 0 < α := by positivity
  have h8δ : 1 < 8 / δ := by rw [one_lt_div hδ0]; linarith
  have hlog8 : 0 < Real.log (8 / δ) := Real.log_pos h8δ
  let I : ℕ := Nat.ceil (Real.log (8 / δ) / α)
  obtain ⟨S₀, T₀, hS₀c, hT₀c, hpI⟩ := iterate_disc_decrement hM hγ0 hε0 hγ hp I
  have hS₀_pos : (0 : ℝ) < S₀.card := lt_of_lt_of_le (by positivity) hS₀c
  have hT₀_pos : (0 : ℝ) < T₀.card := lt_of_lt_of_le (by positivity) hT₀c
  have hpI_le : matrixDensity (M.submatrix (fun i : S₀ ↦ i.1) (fun j : T₀ ↦ j.1)) ≤ δ / 8 := by
    have hIge : Real.log (8 / δ) ≤ (I : ℝ) * α :=
      (div_le_iff₀ hα).mp (Nat.le_ceil _)
    have hexp : Real.exp (-(I : ℝ) * α) ≤ δ / 8 := by
      have h1 : Real.exp (-(I : ℝ) * α) ≤ Real.exp (-Real.log (8 / δ)) :=
        Real.exp_le_exp.mpr (by linarith)
      rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
    exact hpI.trans ((mul_le_mul_of_nonneg_left
      hM.matrixDensity_mem_Icc.2 (Real.exp_pos _).le).trans (by rwa [mul_one]))
  have hrect_le : rectSum M S₀ T₀ ≤ (δ / 8) * ((S₀.card : ℝ) * T₀.card) := by
    rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
      div_le_iff₀ (mul_pos hS₀_pos hT₀_pos)] at hpI_le
    exact hpI_le
  -- Prune rows with `> (δ / 4) * T₀.card` ones and columns with `> (δ / 4) * S₀.card` ones.
  let S : Finset m := S₀.filter fun i ↦ ∑ j ∈ T₀, M i j ≤ (δ / 4) * T₀.card
  let T : Finset n := T₀.filter fun j ↦ ∑ i ∈ S₀, M i j ≤ (δ / 4) * S₀.card
  have hSc : (S₀.card : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hpart : ((S₀ \ S).card : ℝ) + (S.card : ℝ) = S₀.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S₀)
    have hbad : ((S₀ \ S).card : ℝ) * ((δ / 4) * T₀.card) ≤ rectSum M S₀ T₀ := by
      have h1 : ((S₀ \ S).card : ℝ) * ((δ / 4) * T₀.card) ≤
          ∑ i ∈ S₀ \ S, ∑ j ∈ T₀, M i j := by
        simpa using Finset.card_nsmul_le_sum (S₀ \ S) (fun i ↦ ∑ j ∈ T₀, M i j)
          ((δ / 4) * T₀.card) fun i hi ↦ by
            obtain ⟨hiS₀, hiS⟩ := Finset.mem_sdiff.mp hi
            exact le_of_not_ge fun hle ↦ hiS (Finset.mem_filter.mpr ⟨hiS₀, hle⟩)
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hM.nonneg i j)
    have hmul : ((S₀ \ S).card : ℝ) * (δ * T₀.card) ≤ ((S₀.card : ℝ) / 2) * (δ * T₀.card) := by
      linarith
    have hle := le_of_mul_le_mul_right hmul (mul_pos hδ0 hT₀_pos)
    linarith
  have hTc : (T₀.card : ℝ) / 2 ≤ (T.card : ℝ) := by
    have hpart : ((T₀ \ T).card : ℝ) + (T.card : ℝ) = T₀.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T₀)
    have hbad : ((T₀ \ T).card : ℝ) * ((δ / 4) * S₀.card) ≤ rectSum M S₀ T₀ := by
      have h1 : ((T₀ \ T).card : ℝ) * ((δ / 4) * S₀.card) ≤
          ∑ j ∈ T₀ \ T, ∑ i ∈ S₀, M i j := by
        simpa using Finset.card_nsmul_le_sum (T₀ \ T) (fun j ↦ ∑ i ∈ S₀, M i j)
          ((δ / 4) * S₀.card) fun j hj ↦ by
            obtain ⟨hjT₀, hjT⟩ := Finset.mem_sdiff.mp hj
            exact le_of_not_ge fun hle ↦ hjT (Finset.mem_filter.mpr ⟨hjT₀, hle⟩)
      have h2 : (∑ j ∈ T₀ \ T, ∑ i ∈ S₀, M i j) ≤ ∑ j ∈ T₀, ∑ i ∈ S₀, M i j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun j _ _ ↦ Finset.sum_nonneg fun i _ ↦ hM.nonneg i j
      have h3 : (∑ j ∈ T₀, ∑ i ∈ S₀, M i j) = rectSum M S₀ T₀ := Finset.sum_comm
      linarith
    have hmul : ((T₀ \ T).card : ℝ) * (δ * S₀.card) ≤ ((T₀.card : ℝ) / 2) * (δ * S₀.card) := by
      linarith
    have hle := le_of_mul_le_mul_right hmul (mul_pos hδ0 hS₀_pos)
    linarith
  -- Compare `δ ^ (C * γ / ε ^ 2)` with `2 ^ (-(I : ℝ)) / 2 = 2 ^ (-(I + 1 : ℝ))`.
  have hpow_le : δ ^ (sparsifyingConst * γ / ε ^ 2) ≤ (2 : ℝ) ^ (-(I : ℝ)) / 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog1δ : Real.log 2 < Real.log (1 / δ) :=
      Real.log_lt_log two_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hlog8_le : Real.log (8 / δ) ≤ 4 * Real.log (1 / δ) := by
      rw [show (8 / δ : ℝ) = 2 ^ 3 * (1 / δ) by ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; linarith
    have hI_le : (I : ℝ) + 1 ≤
      (sparsifyingConst * γ / ε ^ 2) * (Real.log (1 / δ) / Real.log 2) := by
      have hceil : (I : ℝ) < Real.log (8 / δ) / α + 1 := Nat.ceil_lt_add_one (by positivity)
      have hratio : Real.log (8 / δ) / α =
        (γ / (discDecrementConst * ε ^ 2)) * Real.log (8 / δ) := by
        simp only [α]; field_simp [hγ0.ne', hcd.ne', hε0.ne']
      have hγε : 4 < γ / ε ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hε0)]
        have : ε ^ 2 < 1 / 4 := by nlinarith
        linarith
      have h1ratio : 1 < Real.log (1 / δ) / Real.log 2 := (one_lt_div hlog2).mpr hlog1δ
      have hterm1 : (γ / (discDecrementConst * ε ^ 2)) * Real.log (8 / δ) ≤
          ((4 / discDecrementConst) * γ / ε ^ 2) * (Real.log (1 / δ) / Real.log 2) := by
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
        have hdiv_ge : Real.log (1 / δ) ≤ Real.log (1 / δ) / Real.log 2 :=
          (le_div_iff₀ hlog2).mpr (mul_le_of_le_one_right (by linarith) hlog2_le1)
        calc (γ / (discDecrementConst * ε ^ 2)) * Real.log (8 / δ)
            ≤ (γ / (discDecrementConst * ε ^ 2)) * (4 * Real.log (1 / δ)) :=
              mul_le_mul_of_nonneg_left hlog8_le (by positivity)
          _ = ((4 / discDecrementConst) * γ / ε ^ 2) * Real.log (1 / δ) := by ring
          _ ≤ ((4 / discDecrementConst) * γ / ε ^ 2) * (Real.log (1 / δ) / Real.log 2) :=
              mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
      have hterm2 : (2 : ℝ) ≤ (2 * γ / ε ^ 2) * (Real.log (1 / δ) / Real.log 2) := by
        have : (8 : ℝ) < (2 * γ / ε ^ 2) := by
          rw [show 2 * γ / ε ^ 2 = 2 * (γ / ε ^ 2) by ring]; linarith
        nlinarith
      have hsplit : (sparsifyingConst * γ / ε ^ 2) * (Real.log (1 / δ) / Real.log 2) =
          ((4 / discDecrementConst) * γ / ε ^ 2) * (Real.log (1 / δ) / Real.log 2) +
            (2 * γ / ε ^ 2) * (Real.log (1 / δ) / Real.log 2) := by
        unfold sparsifyingConst; ring
      linarith
    have hexp_eq1 : δ ^ (sparsifyingConst * γ / ε ^ 2) =
        Real.exp (-(sparsifyingConst * γ / ε ^ 2) * Real.log (1 / δ)) := by
      rw [Real.rpow_def_of_pos hδ0, one_div, Real.log_inv]; congr 1; ring
    have hexp_eq2 : (2 : ℝ) ^ (-(I : ℝ)) / 2 = Real.exp (-((I : ℝ) + 1) * Real.log 2) := by
      have : (2 : ℝ) ^ (-(I : ℝ)) / 2 = (2 : ℝ) ^ (-((I : ℝ) + 1)) := by
        rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring
      rw [this, Real.rpow_def_of_pos two_pos]; congr 1; ring
    rw [hexp_eq1, hexp_eq2]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hI_le hlog2.le
    rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
    linarith
  refine ⟨S, T, ?_, ?_, ?_, ?_⟩
  · calc δ ^ (sparsifyingConst * γ / ε ^ 2) * (Fintype.card m : ℝ)
        ≤ ((2 : ℝ) ^ (-(I : ℝ)) / 2) * (Fintype.card m : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ ≤ (S₀.card : ℝ) / 2 := by linarith
      _ ≤ (S.card : ℝ) := hSc
  · calc δ ^ (sparsifyingConst * γ / ε ^ 2) * (Fintype.card n : ℝ)
        ≤ ((2 : ℝ) ^ (-(I : ℝ)) / 2) * (Fintype.card n : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ ≤ (T₀.card : ℝ) / 2 := by linarith
      _ ≤ (T.card : ℝ) := hTc
  · intro i hi
    calc ∑ j ∈ T, M i j ≤ ∑ j ∈ T₀, M i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T₀)
            fun j _ _ ↦ hM.nonneg i j
      _ ≤ (δ / 4) * T₀.card := (Finset.mem_filter.mp hi).2
      _ ≤ (δ / 2) * T.card := by nlinarith
      _ ≤ δ * T.card := by nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
  · intro j hj
    calc ∑ i ∈ S, M i j ≤ ∑ i ∈ S₀, M i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S₀)
            fun i _ _ ↦ hM.nonneg i j
      _ ≤ (δ / 4) * S₀.card := (Finset.mem_filter.mp hj).2
      _ ≤ (δ / 2) * S.card := by nlinarith
      _ ≤ δ * S.card := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

end Papers.arxiv_2506_23989
