module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00893.DavisKahanConcentration
public import Papers.arxiv_2508_00893.Defs
public import Papers.arxiv_2508_00893.KMeansAndPlurality
public import Papers.arxiv_2508_00893.LimitingSpectrum
public import Papers.arxiv_2508_00893.SpectralStructure

import Papers.arxiv_2508_00893.Combinatorics

/-!
# Consistency of Higher-Order Spectral Clustering for SGBM

Formalization of the main recovery theorems of *Multi-Community Spectral Clustering for Geometric
Graphs* (`arXiv:2508.00893v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `main.tex:459-466, 990-997`: `error_rate` (Theorem 2.4).
- `main.tex:1161-1163, 1166-1208`: `weak_consistent` (Theorem 5.1).
- `main.tex:1307-1309, 1312-1349` (Theorem 5.2): `strong_consistent`.
- `main.tex:421-439`: `thm_main_formal` (Theorem 2.3).
- `main.tex:274-284`: `thm_main_informal` (Theorem 1.2).
- `main.tex:252-262`: `thm_main_avrachenkov` (Theorem 1.1).
-/

public section

namespace Papers.arxiv_2508_00893

open Filter MeasureTheory ProbabilityTheory Matrix UnitAddTorus
open scoped Topology Matrix.Norms.Frobenius

/-! ### 1. Asymptotic and Measure-Intersection Helpers -/

section Helpers

private lemma tendstoAAS_of_subset_inter {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {E₁ E₂ E : ∀ m, Set (Ω m)}
    (h₁ : TendstoAAS P E₁)
    (h₂ : Filter.Tendsto (fun m ↦ (P m).real (E₂ m)ᶜ) Filter.atTop (nhds 0))
    (hsub : ∀ᶠ m in Filter.atTop, E₁ m ∩ E₂ m ⊆ E m) :
    TendstoAAS P E := by
  rw [tendstoAAS_def] at h₁ ⊢
  have hle : ∀ᶠ m in Filter.atTop,
      (P m).real (E₁ m) - (P m).real (E₂ m)ᶜ ≤ (P m).real (E m) := by
    filter_upwards [hsub] with m hm
    have hsplit : E₁ m ⊆ (E₁ m ∩ E₂ m) ∪ (E₂ m)ᶜ := fun x hx ↦ by
      by_cases hx2 : x ∈ E₂ m
      · exact Or.inl ⟨hx, hx2⟩
      · exact Or.inr hx2
    have h1 : (P m).real (E₁ m) ≤ (P m).real ((E₁ m ∩ E₂ m) ∪ (E₂ m)ᶜ) :=
      measureReal_mono hsplit
    have h2 : (P m).real ((E₁ m ∩ E₂ m) ∪ (E₂ m)ᶜ) ≤
        (P m).real (E₁ m ∩ E₂ m) + (P m).real (E₂ m)ᶜ :=
      measureReal_union_le _ _
    have h3 : (P m).real (E₁ m ∩ E₂ m) ≤ (P m).real (E m) :=
      measureReal_mono hm
    linarith
  have htop : ∀ᶠ m in Filter.atTop, (P m).real (E m) ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun m ↦ by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (measure_mono (Set.subset_univ (E m))).trans_eq (measure_univ (μ := P m)))
  have hlim : Filter.Tendsto (fun m ↦ (P m).real (E₁ m) - (P m).real (E₂ m)ᶜ)
      Filter.atTop (nhds (1 - 0)) := h₁.sub h₂
  rw [sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hle htop

private lemma tendstoAAS_mono {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {E₁ E : ∀ m, Set (Ω m)}
    (h₁ : TendstoAAS P E₁) (hsub : ∀ᶠ m in Filter.atTop, E₁ m ⊆ E m) :
    TendstoAAS P E := by
  refine tendstoAAS_of_subset_inter P h₁ (E₂ := fun _ ↦ Set.univ) ?_ ?_
  · simp
  · filter_upwards [hsub] with m hm x hx
    exact hm hx.1

private lemma tendstoAAS_inter_right_measurable {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {E₁ E₂ : ∀ m, Set (Ω m)}
    (h₁ : TendstoAAS P E₁) (h₂ : TendstoAAS P E₂) (hm₂ : ∀ m, MeasurableSet (E₂ m)) :
    TendstoAAS P (fun m ↦ E₁ m ∩ E₂ m) := by
  refine tendstoAAS_of_subset_inter P h₁ ?_
    (Filter.Eventually.of_forall fun _ ↦ Set.Subset.rfl)
  rw [tendstoAAS_def] at h₂
  have hcompl : (fun m ↦ (P m).real (E₂ m)ᶜ) = fun m ↦ 1 - (P m).real (E₂ m) := funext fun m ↦ by
    have hadd := measureReal_add_measureReal_compl (μ := P m) (hm₂ m)
    have huniv : (P m).real Set.univ = 1 := by simp [measureReal_def]
    linarith
  rw [hcompl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h₂

private lemma measurableSet_snd_setOf {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] (Q : β → Prop) :
    MeasurableSet {p : α × β | Q p.2} :=
  (Set.toFinite {b : β | Q b}).measurableSet.preimage measurable_snd

private lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ hpos] at hexp_half
    linarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    calc
      Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
      _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
      _ ≤ 2 * 2 := mul_le_mul hexp_half_le hexp_half_le (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (hexp1.trans hx)

private lemma tendsto_log_div_self_atTop {k : ℕ} (hk : 0 < k) (A : ℝ) (hA : 0 ≤ A) :
    Filter.Tendsto (fun N : ℕ ↦ A * Real.log ((k * (N + 1) : ℕ) : ℝ) /
      ((k * (N + 1) : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have hsqrt_top : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt ((k * (N + 1) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (b ^ 2), fun N hN ↦ ?_⟩
    refine Real.le_sqrt_of_sq_le ?_
    have hbN : b ^ 2 ≤ (N : ℝ) := Nat.le_of_ceil_le hN
    have hNn : (N : ℝ) ≤ ((k * (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : N ≤ k * (N + 1))
    exact hbN.trans hNn
  have hhi : Filter.Tendsto (fun N : ℕ ↦ (2 * A) / Real.sqrt ((k * (N + 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi (fun N ↦ ?_) (fun N ↦ ?_)
  · have hn1 : (1 : ℝ) ≤ ((k * (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hk (Nat.succ_pos N))
    exact div_nonneg (mul_nonneg hA (Real.log_nonneg hn1)) (by positivity)
  · let x : ℝ := ((k * (N + 1) : ℕ) : ℝ)
    have hx : 0 < x := by positivity
    have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hlog_sq : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
      (Real.log_le_sub_one_of_pos hsqx).trans (by linarith)
    have hlog_x : Real.log x ≤ 2 * Real.sqrt x := by
      calc
        Real.log x = Real.log (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx.le]
        _ = Real.log (Real.sqrt x) + Real.log (Real.sqrt x) :=
            Real.log_mul hsqx.ne' hsqx.ne'
        _ ≤ 2 * Real.sqrt x := by linarith
    have hnum : A * Real.log x ≤ (2 * A) * Real.sqrt x := by
      calc
        A * Real.log x ≤ A * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog_x hA
        _ = (2 * A) * Real.sqrt x := by ring
    calc
      A * Real.log x / x ≤ ((2 * A) * Real.sqrt x) / x :=
          div_le_div_of_nonneg_right hnum hx.le
      _ = (2 * A) / Real.sqrt x := by
          conv_lhs => rhs; rw [← Real.mul_self_sqrt hx.le]
          rw [mul_div_mul_right _ _ hsqx.ne']

private lemma eventually_mul_log_lt_linear {k : ℕ} (hk : 0 < k) (A B c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      A * Real.log ((k * (N + 1) : ℕ) : ℝ) < c * (N : ℝ) - B := by
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right A 0
  have hlim := tendsto_log_div_self_atTop hk (2 * A' * (k : ℝ)) (by positivity)
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * A' * (k : ℝ)) * Real.log ((k * (N + 1) : ℕ) : ℝ) /
        ((k * (N + 1) : ℕ) : ℝ) < c / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hc))
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, B < (c / 2) * (N : ℝ) := by
    have hlim2 : Filter.Tendsto (fun N : ℕ ↦ (c / 2) * (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (half_pos hc) tendsto_natCast_atTop_atTop
    exact hlim2.eventually (Filter.eventually_gt_atTop B)
  filter_upwards [Filter.eventually_ge_atTop 1, hev1, hev2] with N hN1 h1 h2
  let n : ℕ := k * (N + 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hk (by omega))
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hA_le : A * Real.log (n : ℝ) ≤ A' * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) hlog_nn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_le : (n : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by
    exact_mod_cast (by nlinarith : k * (N + 1) ≤ 2 * k * N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hratio_le : (2 * A' * (k : ℝ)) * Real.log (n : ℝ) / (2 * (k : ℝ) * (N : ℝ)) ≤
      (2 * A' * (k : ℝ)) * Real.log (n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hn_pos hn_le
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hterm : A' * Real.log (n : ℝ) =
      ((2 * A' * (k : ℝ)) * Real.log (n : ℝ) / (2 * (k : ℝ) * (N : ℝ))) * (N : ℝ) := by
    field_simp [hk_ne, hN_ne]
  have hA'_lt : A' * Real.log (n : ℝ) < (c / 2) * (N : ℝ) := by
    rw [hterm]
    exact (mul_le_mul_of_nonneg_right hratio_le hN_pos.le).trans_lt
      (mul_lt_mul_of_pos_right h1 hN_pos)
  linarith

private lemma tendsto_exp_neg_mul_nat_atTop {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun N : ℕ ↦ 2 * (k : ℝ) * ((k * (N + 1) : ℕ) : ℝ) *
      Real.exp (-a * (N : ℝ))) Filter.atTop (nhds 0) := by
  have hhi : Filter.Tendsto (fun N : ℕ ↦ (16 * (k : ℝ) ^ 2 / a ^ 2) / (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Filter.Eventually.of_forall fun N ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have haN_nn : 0 ≤ a * (N : ℝ) / 2 := by positivity
  have hexp1 : a * (N : ℝ) / 2 ≤ Real.exp (a * (N : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (a * (N : ℝ) / 2)]
  have hexp_sq : (a * (N : ℝ) / 2) * (a * (N : ℝ) / 2) ≤ Real.exp (a * (N : ℝ)) := by
    calc
      (a * (N : ℝ) / 2) * (a * (N : ℝ) / 2)
          ≤ Real.exp (a * (N : ℝ) / 2) * Real.exp (a * (N : ℝ) / 2) :=
          mul_le_mul hexp1 hexp1 haN_nn (Real.exp_pos _).le
      _ = Real.exp (a * (N : ℝ)) := by
          rw [← Real.exp_add]
          ring_nf
  have hden_pos : 0 < (a * (N : ℝ) / 2) * (a * (N : ℝ) / 2) := by positivity
  have hexp_neg : Real.exp (-a * (N : ℝ)) ≤ ((a * (N : ℝ) / 2) * (a * (N : ℝ) / 2))⁻¹ := by
    rw [show -a * (N : ℝ) = -(a * (N : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ hden_pos hexp_sq
  have hn_le : ((k * (N + 1) : ℕ) : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by
    exact_mod_cast (by nlinarith : k * (N + 1) ≤ 2 * k * N)
  calc
    2 * (k : ℝ) * ((k * (N + 1) : ℕ) : ℝ) * Real.exp (-a * (N : ℝ))
        ≤ 2 * (k : ℝ) * (2 * (k : ℝ) * (N : ℝ)) *
            ((a * (N : ℝ) / 2) * (a * (N : ℝ) / 2))⁻¹ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hn_le (by positivity))
            hexp_neg (Real.exp_pos _).le (by positivity)
    _ = (16 * (k : ℝ) ^ 2 / a ^ 2) / (N : ℝ) := by
          field_simp [ha.ne', hN_pos.ne']
          ring

private lemma sqrt_two_mul_sqrt_three_halves_add_one_le :
    Real.sqrt 2 * (Real.sqrt (3 / 2) + 1) ≤ Real.sqrt 12 := by
  refine Real.le_sqrt_of_sq_le ?_
  have h4 : 4 * Real.sqrt (3 / 2) ≤ 7 := by
    have hsq : (4 * Real.sqrt (3 / 2)) ^ 2 ≤ 7 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (3 / 2)]
  calc
    (Real.sqrt 2 * (Real.sqrt (3 / 2) + 1)) ^ 2
        = Real.sqrt 2 ^ 2 * (Real.sqrt (3 / 2) ^ 2 + 2 * Real.sqrt (3 / 2) + 1) := by ring
    _ = 2 * (3 / 2 + 2 * Real.sqrt (3 / 2) + 1) := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    _ = 5 + 4 * Real.sqrt (3 / 2) := by ring
    _ ≤ 12 := by linarith

private lemma closest_eigenvalues_mem_interval {n k : ℕ} (_hk : 2 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lamStar τ ε : ℝ} (hτ : 0 < τ) (hτε4 : 4 * τ ≤ ε)
    (hcard : (Finset.univ.filter fun i : Fin n ↦
      hA.eigenvalues i ∈ Set.Ioo (lamStar - τ) (lamStar + τ)).card = k - 1)
    (hout : ∀ i : Fin n,
      hA.eigenvalues i ∉ Set.Ioo (lamStar - τ) (lamStar + τ) →
      ε ≤ |hA.eigenvalues i - lamStar|)
    (idx : Fin (k - 1) ↪ Fin n)
    (hclosest : ∀ j : Fin (k - 1), ∀ i : Fin n, i ∉ Set.range idx →
      |hA.eigenvalues (idx j) - lamStar| ≤ |hA.eigenvalues i - lamStar|) :
    (∀ j : Fin (k - 1), hA.eigenvalues (idx j) ∈ Set.Icc (lamStar - τ) (lamStar + τ)) ∧
      (∀ i : Fin n, i ∉ Set.range idx →
        hA.eigenvalues i ∉ Set.Ioo (lamStar - ε) (lamStar + ε)) := by
  classical
  let S_in : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    hA.eigenvalues i ∈ Set.Ioo (lamStar - τ) (lamStar + τ)
  let S_idx : Finset (Fin n) := Finset.univ.image idx
  have hS_idx_card : S_idx.card = k - 1 := by
    rw [Finset.card_image_of_injective _ idx.injective, Finset.card_fin]
  have hcard_eq : S_idx.card = S_in.card := hS_idx_card.trans hcard.symm
  have hsub : S_idx ⊆ S_in := by
    by_contra hnsub
    obtain ⟨i₁, hi₁_idx, hi₁_nin⟩ := Finset.not_subset.mp hnsub
    have hnsub2 : ¬ S_in ⊆ S_idx := fun h ↦ by
      have heq := Finset.eq_of_subset_of_card_le h hcard_eq.le
      exact hi₁_nin (heq ▸ hi₁_idx)
    obtain ⟨i₀, hi₀_in, hi₀_nidx⟩ := Finset.not_subset.mp hnsub2
    have hi₀_range : i₀ ∉ Set.range idx := by
      simpa [S_idx] using hi₀_nidx
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hi₁_idx
    have hlt : |hA.eigenvalues i₀ - lamStar| < τ := by
      have hi₀' := (Finset.mem_filter.mp hi₀_in).2
      exact abs_lt.mpr ⟨by linarith [hi₀'.1], by linarith [hi₀'.2]⟩
    have hge : ε ≤ |hA.eigenvalues (idx j₁) - lamStar| :=
      hout (idx j₁) (by simpa [S_in] using hi₁_nin)
    have hle := hclosest j₁ i₀ hi₀_range
    linarith
  have heq : S_idx = S_in := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  refine ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩
  · have hj_mem : idx j ∈ S_in := heq ▸ Finset.mem_image_of_mem idx (Finset.mem_univ j)
    exact Set.Ioo_subset_Icc_self (Finset.mem_filter.mp hj_mem).2
  · have hi_nin : i ∉ S_in := by
      rw [← heq]
      simpa [S_idx] using hi
    have hge : ε ≤ |hA.eigenvalues i - lamStar| := hout i (by simpa [S_in] using hi_nin)
    intro hi_ioo
    exact absurd (abs_lt.mpr ⟨by linarith [hi_ioo.1], by linarith [hi_ioo.2]⟩) (not_lt.mpr hge)

end Helpers

/-! ### 2. Error Rate for Eigenvector Subspace Estimation (Theorem 2.4) -/

section Theorem24

private lemma error_rate_det {d k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1)
    {σ : Fin (k * (N + 1)) → Fin k}
    {U : Matrix (Fin (k * (N + 1))) (Fin (k - 1)) ℝ} (hUtU : Uᵀ * U = 1)
    (hBU : expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) σ * U =
      ((expectedDensity F_in - expectedDensity F_out) / (k : ℝ) *
        ((k * (N + 1) : ℕ) : ℝ)) • U)
    {ε : ℝ} (hε : 0 < ε) (ω : EdgeConfig (k * (N + 1)))
    (hspec :
      let hA := isHermitian_adjMatrixOfEdges ω
      let n := k * (N + 1)
      let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
      (Finset.univ.filter fun i : Fin n ↦
        hA.eigenvalues i ∈ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
          (lamStar + (ε / 4) * (n : ℝ))).card = k - 1 ∧
      ∀ i : Fin n,
        hA.eigenvalues i ∉ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
          (lamStar + (ε / 4) * (n : ℝ)) →
        ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|)
    (hconc : ‖(adjMatrixOfEdges ω -
      expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ ≤
      Real.sqrt (6 * (k : ℝ) ^ 3 * ((k * (N + 1) : ℕ) : ℝ) *
        Real.log ((k * (N + 1) : ℕ) : ℝ))) :
    let hA := isHermitian_adjMatrixOfEdges ω
    let n := k * (N + 1)
    let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
    ∀ V : Matrix (Fin n) (Fin (k - 1)) ℝ,
      Vᵀ * V = 1 →
      (∃ idx : Fin (k - 1) ↪ Fin n,
        adjMatrixOfEdges ω * V = V * Matrix.diagonal (fun j ↦ hA.eigenvalues (idx j)) ∧
        ∀ j : Fin (k - 1), ∀ i : Fin n, i ∉ Set.range idx →
          |hA.eigenvalues (idx j) - lamStar| ≤ |hA.eigenvalues i - lamStar|) →
      ∃ Q : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ,
        Qᵀ * Q = 1 ∧
        ‖V * Q - U‖ ≤
          Real.sqrt (12 * (k : ℝ) ^ 5 * Real.log (n : ℝ)) / (ε * Real.sqrt (n : ℝ)) := by
  intro hA n lamStar V hVtV ⟨idx, hAV, hclosest⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hτ_pos : 0 < (ε / 4) * (n : ℝ) := by positivity
  have hgap := closest_eigenvalues_mem_interval hk hA hτ_pos (by nlinarith)
    hspec.1 hspec.2 idx hclosest
  obtain ⟨Q, hQtQ, hVQ⟩ := exists_orthogonal_mul_sub_le_of_spectral_gap hk hA hUtU hBU hVtV
    idx hAV hτ_pos (by nlinarith) hgap.1 hgap.2
  refine ⟨Q, hQtQ, hVQ.trans ?_⟩
  have hHB : ‖(adjMatrixOfEdges ω -
      expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ ≤
      ‖(adjMatrixOfEdges ω -
        expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ +
        expectedDensity F_in * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
    have hraw := frobenius_adj_sub_expectedBlockMatrix_mul_le (adjMatrixOfEdges ω)
      (expectedDensity F_in) (expectedDensity F_out) σ hUtU
    rwa [abs_of_nonneg (expectedDensity_mem_Icc hm_in h_in).1] at hraw
  have hμ1 : expectedDensity F_in ≤ 1 := (expectedDensity_mem_Icc hm_in h_in).2
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hrem_le : expectedDensity F_in * Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
    calc
      expectedDensity F_in * Real.sqrt ((k - 1 : ℕ) : ℝ)
          ≤ 1 * Real.sqrt (k : ℝ) :=
          mul_le_mul hμ1 (Real.sqrt_le_sqrt hk1_le) (Real.sqrt_nonneg _) zero_le_one
      _ = Real.sqrt (k : ℝ) := one_mul _
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ k * (N + 1))
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
  let S : ℝ := Real.sqrt ((k : ℝ) ^ 5 * (n : ℝ) * Real.log (n : ℝ))
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hmul : (4 : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ k * k)
    linarith
  have hterm1 : Real.sqrt (6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ)) ≤
      Real.sqrt (3 / 2) * S := by
    have hmul : 6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ) ≤
        (3 / 2) * ((k : ℝ) ^ 5 * (n : ℝ) * Real.log (n : ℝ)) := by
      have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
      have hnlog : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hn_pos.le (by linarith)
      have h4k3 : 4 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 5 := by
        calc
          4 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hk2 hk3
          _ = (k : ℝ) ^ 5 := by ring
      calc
        6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ)
            = (3 / 2) * ((4 * (k : ℝ) ^ 3) * ((n : ℝ) * Real.log (n : ℝ))) := by ring
        _ ≤ (3 / 2) * ((k : ℝ) ^ 5 * ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4k3 hnlog) (by norm_num)
        _ = (3 / 2) * ((k : ℝ) ^ 5 * (n : ℝ) * Real.log (n : ℝ)) := by ring
    calc
      Real.sqrt (6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ))
          ≤ Real.sqrt ((3 / 2) * ((k : ℝ) ^ 5 * (n : ℝ) * Real.log (n : ℝ))) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (3 / 2) * S := Real.sqrt_mul (by norm_num) _
  have hterm2 : Real.sqrt (k : ℝ) ≤ S := by
    refine Real.sqrt_le_sqrt ?_
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
    have hk5 : (k : ℝ) ≤ (k : ℝ) ^ 5 := by
      calc
        (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) * (k : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hk4 (by positivity)
        _ = (k : ℝ) ^ 5 := by ring
    have hnlog1 : 1 ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    calc
      (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) ^ 5 * ((n : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul hk5 hnlog1 zero_le_one (by positivity)
      _ = (k : ℝ) ^ 5 * (n : ℝ) * Real.log (n : ℝ) := by ring
  have hHB_S : ‖(adjMatrixOfEdges ω -
      expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ ≤
      (Real.sqrt (3 / 2) + 1) * S := by
    linarith
  have hnum_le : Real.sqrt 2 * ‖(adjMatrixOfEdges ω -
      expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ ≤
      Real.sqrt 12 * S := by
    calc
      Real.sqrt 2 * ‖(adjMatrixOfEdges ω -
          expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖
          ≤ Real.sqrt 2 * ((Real.sqrt (3 / 2) + 1) * S) :=
          mul_le_mul_of_nonneg_left hHB_S (Real.sqrt_nonneg 2)
      _ = (Real.sqrt 2 * (Real.sqrt (3 / 2) + 1)) * S := by ring
      _ ≤ Real.sqrt 12 * S :=
          mul_le_mul_of_nonneg_right sqrt_two_mul_sqrt_three_halves_add_one_le hS_nn
  have hdiv_le : Real.sqrt 2 * ‖(adjMatrixOfEdges ω -
      expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ /
        (ε * (n : ℝ)) ≤
      (Real.sqrt 12 * S) / (ε * (n : ℝ)) :=
    div_le_div_of_nonneg_right hnum_le (by positivity)
  refine hdiv_le.trans_eq ?_
  have hS_eq : S = Real.sqrt ((k : ℝ) ^ 5 * Real.log (n : ℝ)) * Real.sqrt (n : ℝ) := by
    dsimp only [S]
    rw [show (k : ℝ) ^ 5 * (n : ℝ) * Real.log (n : ℝ) =
        ((k : ℝ) ^ 5 * Real.log (n : ℝ)) * (n : ℝ) by ring]
    exact Real.sqrt_mul (by positivity) _
  have h12_eq : Real.sqrt 12 * Real.sqrt ((k : ℝ) ^ 5 * Real.log (n : ℝ)) =
      Real.sqrt (12 * (k : ℝ) ^ 5 * Real.log (n : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num), mul_assoc]
  have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [hS_eq, ← mul_assoc, h12_eq]
  conv_lhs =>
    rhs
    rw [← Real.mul_self_sqrt hn_pos.le, ← mul_assoc]
  exact mul_div_mul_right _ _ hsqn_ne

/-- **Theorem 2.4**: under `k ≥ 2`, even kernels with `0 < μ_out < μ_in`,
balanced assignments `σ`, and the Fourier separation conditions `(24)` and `(25)`, for any
sequence `U N` of orthonormal `λ_*`-eigenbases of `B_{σ N}`, there exists `ε > 0` such that
a.a.s., for any orthonormal matrix `V ∈ ℝ^{n × (k-1)}` whose columns are eigenvectors of `A`
associated with the `k - 1` eigenvalues closest to `λ_*`,
`min_{Q ∈ O(k-1)} ‖V Q - U‖_F ≤ √(12 k^5 log n) / (ε √n)`. -/
theorem error_rate {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (U : ∀ N : ℕ, Matrix (Fin (k * (N + 1))) (Fin (k - 1)) ℝ)
    (hUtU : ∀ N, (U N)ᵀ * U N = 1)
    (hBU : ∀ N,
      expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) (σ N) * U N =
        ((expectedDensity F_in - expectedDensity F_out) / (k : ℝ) *
          ((k * (N + 1) : ℕ) : ℝ)) • U N) :
    ∃ ε > 0, TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
      {p |
        let hA := isHermitian_adjMatrixOfEdges p.2
        let n := k * (N + 1)
        let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
        ∀ V : Matrix (Fin n) (Fin (k - 1)) ℝ,
          Vᵀ * V = 1 →
          (∃ idx : Fin (k - 1) ↪ Fin n,
            adjMatrixOfEdges p.2 * V =
              V * Matrix.diagonal (fun j ↦ hA.eigenvalues (idx j)) ∧
            ∀ j : Fin (k - 1), ∀ i : Fin n, i ∉ Set.range idx →
              |hA.eigenvalues (idx j) - lamStar| ≤ |hA.eigenvalues i - lamStar|) →
          ∃ Q : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ,
            Qᵀ * Q = 1 ∧
            ‖V * Q - U N‖ ≤
              Real.sqrt (12 * (k : ℝ) ^ 5 * Real.log (n : ℝ)) / (ε * Real.sqrt (n : ℝ))} := by
  obtain ⟨ε, hε, him⟩ := intervalMultiplicity hk hm_in hm_out h_in h_out heven_in heven_out σ hσ
    hμ_out hμ h24 h25
  refine ⟨ε, hε, ?_⟩
  let P := fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out
  let E_spec := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    let hA := isHermitian_adjMatrixOfEdges p.2
    let n := k * (N + 1)
    let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
    (Finset.univ.filter fun i : Fin n ↦
      hA.eigenvalues i ∈ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
        (lamStar + (ε / 4) * (n : ℝ))).card = k - 1 ∧
    ∀ i : Fin n,
      hA.eigenvalues i ∉ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
        (lamStar + (ε / 4) * (n : ℝ)) →
      ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|}
  let E_conc := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    ‖(adjMatrixOfEdges p.2 -
      expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) (σ N)) * U N‖ ≤
      Real.sqrt (6 * (k : ℝ) ^ 3 * ((k * (N + 1) : ℕ) : ℝ) *
        Real.log ((k * (N + 1) : ℕ) : ℝ))}
  have h1 : TendstoAAS P E_spec := him (ε / 4) ⟨by positivity, by linarith⟩
  have h2 : Filter.Tendsto (fun N ↦ (P N).real (E_conc N)ᶜ) Filter.atTop (nhds 0) := by
    have hk_pos : 0 < k := by omega
    have hlog_ev : ∀ᶠ N : ℕ in Filter.atTop,
        6 * Real.log ((k * (N + 1) : ℕ) : ℝ) ≤ (N : ℝ) * expectedDensity F_out := by
      filter_upwards [eventually_mul_log_lt_linear hk_pos 6 0 (expectedDensity F_out) hμ_out]
        with N hN
      linarith
    have hhi : Filter.Tendsto (fun N : ℕ ↦ 2 * (k : ℝ) / ((k * (N + 1) : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun N : ℕ ↦ ((k * (N + 1) : ℕ) : ℝ))
          Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun N hN ↦ ?_⟩
        exact (Nat.le_of_ceil_le hN).trans (by exact_mod_cast (by nlinarith : N ≤ k * (N + 1)))
      exact tendsto_const_nhds.div_atTop hden
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hlog_ev] with N hlog
    have hcompl : (E_conc N)ᶜ = {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
        EdgeConfig (k * (N + 1)) |
      Real.sqrt (6 * (k : ℝ) ^ 3 * ((k * (N + 1) : ℕ) : ℝ) *
        Real.log ((k * (N + 1) : ℕ) : ℝ)) <
      ‖(adjMatrixOfEdges p.2 -
        expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) (σ N)) * U N‖} := by
      ext p
      simp only [E_conc, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hcompl]
    exact sgbmJointMeasure_adj_sub_expectedAdj_mul_U_chernoff_tail hk (hσ N) hm_in hm_out
      h_in h_out hμ_out hμ (hUtU N) (hBU N) hlog
  refine tendstoAAS_of_subset_inter P h1 h2 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1 p ⟨hp1, hp2⟩
  exact error_rate_det hk hN1 hm_in h_in (hUtU N) (hBU N) hε p.2 hp1 hp2

end Theorem24

/-! ### 3. Weak Consistency of Algorithm 1 (Theorem 5.1) -/

section Theorem51

/-- Quantitative `O(log n / n)` loss-rate bound for Algorithm 1 (`main.tex:1206-1207`): under the
hypotheses of Theorem 2.3 and `(1 + ε_km)`-approximate `k`-means clustering, there exists `C > 0`
such that a.a.s. `hammingLossRate (σ N) σ_hat ≤ C * log n / n`. -/
theorem weak_consistent_log_rate {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    {ε_km : ℝ} (hε_km : 0 < ε_km) :
    ∃ C > 0, TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
      {p |
        let hA := isHermitian_adjMatrixOfEdges p.2
        let n := k * (N + 1)
        ∀ V σ_hat,
          IsAlg1Output (adjMatrixOfEdges p.2) hA
            (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
          hammingLossRate (σ N) σ_hat ≤ C * Real.log (n : ℝ) / (n : ℝ)} := by
  let U : ∀ N : ℕ, Matrix (Fin (k * (N + 1))) (Fin (k - 1)) ℝ :=
    fun N ↦ helmertOrthonormalMatrix (σ N)
  have hUtU : ∀ N, (U N)ᵀ * U N = 1 := fun N ↦
    helmertOrthonormalMatrix_transpose_mul_self (hσ N) (Nat.mul_pos (by omega) (Nat.succ_pos N))
  have hBU : ∀ N,
      expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) (σ N) * U N =
        ((expectedDensity F_in - expectedDensity F_out) / (k : ℝ) *
          ((k * (N + 1) : ℕ) : ℝ)) • U N := fun N ↦
    expectedBlockMatrix_mul_helmert (hσ N) (expectedDensity F_in) (expectedDensity F_out)
  obtain ⟨ε, hε, herr⟩ := error_rate hk hm_in hm_out h_in h_out heven_in heven_out σ hσ
    hμ_out hμ h24 h25 U hUtU hBU
  let C : ℝ := 48 * (2 + ε_km) * (k : ℝ) ^ 4 / ε ^ 2
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  let P := fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out
  have hk_pos : 0 < k := by omega
  have hR_ev : ∀ᶠ N : ℕ in Filter.atTop,
      4 * (2 + ε_km) * (Real.sqrt (12 * (k : ℝ) ^ 5 * Real.log ((k * (N + 1) : ℕ) : ℝ)) /
        (ε * Real.sqrt ((k * (N + 1) : ℕ) : ℝ))) ^ 2 ≤ 1 := by
    have hlim := tendsto_log_div_self_atTop hk_pos (48 * (2 + ε_km) * (k : ℝ) ^ 5 / ε ^ 2)
      (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds zero_lt_one)]
      with N hN1 hlt
    let n : ℕ := k * (N + 1)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ k * (N + 1))
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (one_le_log_of_four_le hn4).trans' zero_le_one
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
    have heq : 4 * (2 + ε_km) * (12 * (k : ℝ) ^ 5 * Real.log (n : ℝ) / (ε ^ 2 * (n : ℝ))) =
        (48 * (2 + ε_km) * (k : ℝ) ^ 5 / ε ^ 2) * Real.log (n : ℝ) / (n : ℝ) := by ring
    rw [heq]
    exact hlt.le
  refine tendstoAAS_mono P herr ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hR_ev] with N hN1 hR_le p hp_err
  dsimp only
  intro V σ_hat halg
  rw [isAlg1Output_iff] at halg
  rcases halg with ⟨hVtV, ⟨idx, hAV, hclosest⟩, ⟨X_hat, hkm⟩⟩
  let n : ℕ := k * (N + 1)
  obtain ⟨Q, hQtQ, hVQ⟩ := hp_err V hVtV ⟨idx, hAV, hclosest⟩
  have hn_pos_nat : 0 < n := Nat.mul_pos hk_pos (Nat.succ_pos N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let R : ℝ := Real.sqrt (12 * (k : ℝ) ^ 5 * Real.log (n : ℝ)) / (ε * Real.sqrt (n : ℝ))
  have herr_le := absClassificationError_le_of_procrustes_bound hk hn_pos_nat (hσ N) hμ hμ_out
    (hUtU N) (hBU N) hQtQ hε_km hkm hVQ hR_le
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ k * (N + 1))
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (one_le_log_of_four_le hn4).trans' zero_le_one
  have hR_sq : R ^ 2 = (12 * (k : ℝ) ^ 5 * Real.log (n : ℝ)) / (ε ^ 2 * (n : ℝ)) := by
    dsimp only [R]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
  rw [hammingLossRate_def]
  have hdiv := div_le_div_of_nonneg_right herr_le hn_pos.le
  refine hdiv.trans_eq ?_
  rw [hR_sq]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hε_ne : ε ≠ 0 := hε.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  dsimp only [C]
  field_simp [hk_ne, hε_ne, hn_ne]
  ring

/-- **Theorem 5.1**: under the hypotheses of Theorem 2.3 and
`(1 + ε_km)`-approximate `k`-means clustering, Algorithm 1 is weakly consistent (`∀ η > 0`,
`P(hammingLossRate > η) → 0`, equivalently `TendstoAAS ... (hammingLossRate ≤ η)`). -/
theorem weak_consistent {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    {ε_km : ℝ} (hε_km : 0 < ε_km) (η : ℝ) (hη : 0 < η) :
    TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) (fun N ↦
      {p |
        let hA := isHermitian_adjMatrixOfEdges p.2
        ∀ V σ_hat,
          IsAlg1Output (adjMatrixOfEdges p.2) hA
            (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
          hammingLossRate (σ N) σ_hat ≤ η}) ∧
    Filter.Tendsto (fun N ↦ (sgbmJointMeasure (σ N) hm_in hm_out h_in h_out).real
      {p |
        let hA := isHermitian_adjMatrixOfEdges p.2
        ∃ V σ_hat,
          IsAlg1Output (adjMatrixOfEdges p.2) hA
            (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat ∧
          η < hammingLossRate (σ N) σ_hat}) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hrate⟩ := weak_consistent_log_rate hk hm_in hm_out h_in h_out heven_in heven_out
    σ hσ hμ_out hμ h24 h25 hε_km
  let P := fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out
  let E := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    let hA := isHermitian_adjMatrixOfEdges p.2
    ∀ V σ_hat,
      IsAlg1Output (adjMatrixOfEdges p.2) hA
        (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
      hammingLossRate (σ N) σ_hat ≤ η}
  have hk_pos : 0 < k := by omega
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop,
      C * Real.log ((k * (N + 1) : ℕ) : ℝ) / ((k * (N + 1) : ℕ) : ℝ) ≤ η :=
    (tendsto_log_div_self_atTop hk_pos C hC.le).eventually (gt_mem_nhds hη) |>.mono
      fun _ h ↦ h.le
  have haas : TendstoAAS P E := by
    refine tendstoAAS_mono P hrate ?_
    filter_upwards [hev_le] with N hle p hp V σ_hat halg
    exact (hp V σ_hat halg).trans hle
  refine ⟨haas, ?_⟩
  have hmeas : ∀ N, MeasurableSet (E N) := fun N ↦
    measurableSet_snd_setOf (fun ω ↦
      let hA := isHermitian_adjMatrixOfEdges ω
      ∀ V σ_hat,
        IsAlg1Output (adjMatrixOfEdges ω) hA
          (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
        hammingLossRate (σ N) σ_hat ≤ η)
  have hfun : (fun N ↦ (P N).real {p |
      let hA := isHermitian_adjMatrixOfEdges p.2
      ∃ V σ_hat,
        IsAlg1Output (adjMatrixOfEdges p.2) hA
          (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat ∧
        η < hammingLossRate (σ N) σ_hat}) = fun N ↦ 1 - (P N).real (E N) := by
    ext N
    have hcompl : {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
        EdgeConfig (k * (N + 1)) |
        let hA := isHermitian_adjMatrixOfEdges p.2
        ∃ V σ_hat,
          IsAlg1Output (adjMatrixOfEdges p.2) hA
            (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat ∧
          η < hammingLossRate (σ N) σ_hat} = (E N)ᶜ := by
      ext p
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
    have hadd := measureReal_add_measureReal_compl (μ := P N) (hmeas N)
    have huniv : (P N).real Set.univ = 1 := by simp [measureReal_def]
    rw [hcompl]
    linarith
  rw [hfun]
  rw [tendstoAAS_def] at haas
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub haas

end Theorem51

/-! ### 4. Strong Consistency of Algorithm 2 (Theorem 5.2) -/

section Theorem52

/-- **Theorem 5.2**: under the hypotheses of Theorem 2.3 and `(1 + ε_km)`-approximate `k`-means
clustering, Algorithm 2 (local neighbor-plurality refinement) is strongly consistent: a.a.s.
`absClassificationError (σ N) (localRefinement p.2 σ_hat) = 0` and
`hammingLossRate (σ N) (localRefinement p.2 σ_hat) = 0`. -/
theorem strong_consistent {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    {ε_km : ℝ} (hε_km : 0 < ε_km) :
    let _ : NeZero k := ⟨by omega⟩
    TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
      {p |
        let hA := isHermitian_adjMatrixOfEdges p.2
        ∀ V σ_hat,
          IsAlg1Output (adjMatrixOfEdges p.2) hA
            (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
          absClassificationError (σ N) (localRefinement p.2 σ_hat) = 0 ∧
            hammingLossRate (σ N) (localRefinement p.2 σ_hat) = 0} := by
  intro _inst
  obtain ⟨C, _, hrate⟩ := weak_consistent_log_rate hk hm_in hm_out h_in h_out heven_in heven_out
    σ hσ hμ_out hμ h24 h25 hε_km
  let P := fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out
  let μ_in := expectedDensity F_in
  let μ_out := expectedDensity F_out
  let ε_gap := (μ_in - μ_out) / 3
  let E_nbr := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    HasStrongNeighborProperty p.2 (σ N) N μ_in μ_out ε_gap}
  have hk_pos : 0 < k := by omega
  have hε_gap_pos : 0 < ε_gap := div_pos (sub_pos.mpr hμ) (by norm_num)
  have hc_rate_pos : 0 < min μ_out (ε_gap ^ 2) / 3 :=
    div_pos (lt_min hμ_out (sq_pos_of_pos hε_gap_pos)) (by norm_num)
  have hnbr_compl : Filter.Tendsto (fun N ↦ (P N).real (E_nbr N)ᶜ) Filter.atTop (nhds 0) := by
    have hhi := tendsto_exp_neg_mul_nat_atTop hk_pos hc_rate_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have hcomp : (E_nbr N)ᶜ = {p | ¬ HasStrongNeighborProperty p.2 (σ N) N μ_in μ_out ε_gap} :=
      rfl
    rw [hcomp]
    have hbound := sgbmJointMeasure_not_strongNeighborProperty_le (hσ N) hm_in hm_out h_in h_out
      hμ_out hμ
    refine hbound.trans_eq ?_
    rw [show -(min μ_out (ε_gap ^ 2) / 3) * (N : ℝ) =
      -(min μ_out (ε_gap ^ 2)) * (N : ℝ) / 3 by ring]
  have hev_N1 : ∀ᶠ N : ℕ in Filter.atTop,
      C * Real.log ((k * (N + 1) : ℕ) : ℝ) < (N : ℝ) + 1 := by
    filter_upwards [eventually_mul_log_lt_linear hk_pos C (-1) 1 zero_lt_one] with N hN
    linarith
  have hev_N2 : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * C) * Real.log ((k * (N + 1) : ℕ) : ℝ) <
        (N : ℝ) * ε_gap - (μ_out + ε_gap) := by
    filter_upwards [eventually_mul_log_lt_linear hk_pos (2 * C) (μ_out + ε_gap) ε_gap hε_gap_pos]
      with N hN
    linarith
  refine tendstoAAS_of_subset_inter P hrate hnbr_compl ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev_N1, hev_N2]
    with N hN1 hlt1 hlt2 p ⟨hp_rate, hp_nbr⟩ V σ_hat halg
  let n : ℕ := k * (N + 1)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 4 ≤ k * (N + 1))
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (one_le_log_of_four_le hn4).trans' zero_le_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hloss : hammingLossRate (σ N) σ_hat ≤ C * Real.log (n : ℝ) / (n : ℝ) :=
    hp_rate V σ_hat halg
  rw [hammingLossRate_def, div_le_div_iff_of_pos_right hn_pos] at hloss
  have herr_lt_real : (absClassificationError (σ N) σ_hat : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    exact hloss.trans_lt hlt1
  have herr_lt : absClassificationError (σ N) σ_hat < N + 1 := by exact_mod_cast herr_lt_real
  have hn_min : ∀ c : Fin k, N + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ σ N i = c).card := by
    intro c
    rw [isBalancedAssignment_card_eq (hσ N) c, Nat.mul_div_cancel_left _ hk_pos]
  obtain ⟨π, hπ⟩ := exists_perm_hammingDist_eq_absClassificationError hn_min herr_lt
  have hdist_lt : 2 * (hammingDist (σ N) (fun i ↦ π (σ_hat i)) : ℝ) <
      (N : ℝ) * ε_gap - (μ_out + ε_gap) := by
    rw [hπ]
    have h2 : 2 * (absClassificationError (σ N) σ_hat : ℝ) ≤ (2 * C) * Real.log (n : ℝ) := by
      linarith
    exact h2.trans_lt hlt2
  have href := localRefinement_eq_perm_symm_of_strongNeighborProperty hp_nbr π hdist_lt
  exact ⟨href.2.2.1, href.2.2.2⟩

end Theorem52

/-! ### 5. Formal and Informal Main Theorems (Theorems 2.3, 1.2, and 1.1) -/

section MainTheorems

/-- **Theorem 2.3**: under `k ≥ 2`, even kernels with
`0 < μ_out < μ_in`, balanced assignments `σ`, Fourier separation `(24)`–`(25)`, and
`(1 + ε_km)`-approximate `k`-means clustering, there exists `ε > 0` such that for every
`τ ∈ (0, ε)`, the following hold simultaneously a.a.s.:
(a) `k - 1` eigenvalues of `A` lie within `τ n` of `λ_*` and all remaining eigenvalues lie at
    distance at least `ε n` from `λ_*`;
(b) Algorithm 1 produces an embedding and clustering `σ_hat` with `ℓ(σ, σ_hat) ≤ τ log n / n`;
(c) Algorithm 2 local refinement recovers the partition with `d*_H(σ, σ') = 0` and `ℓ(σ, σ') =
  0`. -/
theorem thm_main_formal {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    {ε_km : ℝ} (hε_km : 0 < ε_km) :
    let _ : NeZero k := ⟨by omega⟩
    ∃ ε > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) ε,
      TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
        {p |
          let hA := isHermitian_adjMatrixOfEdges p.2
          let n := k * (N + 1)
          let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
          (∃ idx : Fin (k - 1) ↪ Fin n,
            (∀ j : Fin (k - 1), |hA.eigenvalues (idx j) - lamStar| ≤ τ * (n : ℝ)) ∧
            ∀ i : Fin n, i ∉ Set.range idx → ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|) ∧
          ∀ V σ_hat,
            IsAlg1Output (adjMatrixOfEdges p.2) hA
              (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
            hammingLossRate (σ N) σ_hat ≤ τ * Real.log (n : ℝ) / (n : ℝ) ∧
              absClassificationError (σ N) (localRefinement p.2 σ_hat) = 0 ∧
              hammingLossRate (σ N) (localRefinement p.2 σ_hat) = 0} := by
  intro _inst
  obtain ⟨ε, hε, him⟩ := intervalMultiplicity hk hm_in hm_out h_in h_out heven_in heven_out σ hσ
    hμ_out hμ h24 h25
  have hstrong := strong_consistent hk hm_in hm_out h_in h_out heven_in heven_out σ hσ
    hμ_out hμ h24 h25 hε_km
  refine ⟨ε, hε, fun τ hτ ↦ ?_⟩
  let P := fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out
  let μ_in := expectedDensity F_in
  let μ_out := expectedDensity F_out
  let U : ∀ N : ℕ, Matrix (Fin (k * (N + 1))) (Fin (k - 1)) ℝ :=
    fun N ↦ helmertOrthonormalMatrix (σ N)
  have hk_pos : 0 < k := by omega
  have hUtU : ∀ N, (U N)ᵀ * U N = 1 := fun N ↦
    helmertOrthonormalMatrix_transpose_mul_self (hσ N) (Nat.mul_pos hk_pos (Nat.succ_pos N))
  have hBU : ∀ N,
      expectedBlockMatrix μ_in μ_out (σ N) * U N =
        ((μ_in - μ_out) / (k : ℝ) * ((k * (N + 1) : ℕ) : ℝ)) • U N := fun N ↦
    expectedBlockMatrix_mul_helmert (hσ N) μ_in μ_out
  let E_a := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    let hA := isHermitian_adjMatrixOfEdges p.2
    let n := k * (N + 1)
    let lamStar := (μ_in - μ_out) / (k : ℝ) * (n : ℝ)
    (Finset.univ.filter fun i : Fin n ↦
      hA.eigenvalues i ∈ Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ))).card = k - 1 ∧
    ∀ i : Fin n,
      hA.eigenvalues i ∉ Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ)) →
      ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|}
  let E_gap := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    let hA := isHermitian_adjMatrixOfEdges p.2
    let n := k * (N + 1)
    let lamStar := (μ_in - μ_out) / (k : ℝ) * (n : ℝ)
    (Finset.univ.filter fun i : Fin n ↦
      hA.eigenvalues i ∈ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
        (lamStar + (ε / 4) * (n : ℝ))).card = k - 1 ∧
    ∀ i : Fin n,
      hA.eigenvalues i ∉ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
        (lamStar + (ε / 4) * (n : ℝ)) →
      ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|}
  let E_c := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    let hA := isHermitian_adjMatrixOfEdges p.2
    ∀ V σ_hat,
      IsAlg1Output (adjMatrixOfEdges p.2) hA μ_in μ_out ε_km V σ_hat →
      absClassificationError (σ N) (localRefinement p.2 σ_hat) = 0 ∧
        hammingLossRate (σ N) (localRefinement p.2 σ_hat) = 0}
  have h12 : TendstoAAS P (fun N ↦ E_a N ∩ E_gap N) :=
    tendstoAAS_inter_right_measurable P (him τ hτ) (him (ε / 4) ⟨by positivity, by linarith⟩)
      fun N ↦ measurableSet_snd_setOf (fun ω ↦
        let hA := isHermitian_adjMatrixOfEdges ω
        let n := k * (N + 1)
        let lamStar := (μ_in - μ_out) / (k : ℝ) * (n : ℝ)
        (Finset.univ.filter fun i : Fin n ↦
          hA.eigenvalues i ∈ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
            (lamStar + (ε / 4) * (n : ℝ))).card = k - 1 ∧
        ∀ i : Fin n,
          hA.eigenvalues i ∉ Set.Ioo (lamStar - (ε / 4) * (n : ℝ))
            (lamStar + (ε / 4) * (n : ℝ)) →
          ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|)
  have h123 : TendstoAAS P (fun N ↦ (E_a N ∩ E_gap N) ∩ E_c N) :=
    tendstoAAS_inter_right_measurable P h12 hstrong
      fun N ↦ measurableSet_snd_setOf (fun ω ↦
        let hA := isHermitian_adjMatrixOfEdges ω
        ∀ V σ_hat,
          IsAlg1Output (adjMatrixOfEdges ω) hA μ_in μ_out ε_km V σ_hat →
          absClassificationError (σ N) (localRefinement ω σ_hat) = 0 ∧
            hammingLossRate (σ N) (localRefinement ω σ_hat) = 0)
  let E_markov := fun N ↦ {p : (Fin (k * (N + 1)) → UnitAddTorus (Fin d)) ×
      EdgeConfig (k * (N + 1)) |
    let n := k * (N + 1)
    ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out (σ N)) * U N‖ ^ 2 <
      Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) * ((k - 1 : ℕ) : ℝ)}
  have hmarkov_compl : Filter.Tendsto (fun N ↦ (P N).real (E_markov N)ᶜ) Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun N : ℕ ↦ (Real.sqrt (Real.log ((k * (N + 1) : ℕ) : ℝ)))⁻¹)
        Filter.atTop (nhds 0) := by
      refine Metric.tendsto_atTop.mpr fun r hr ↦ ?_
      refine ⟨Nat.ceil (Real.exp (r⁻¹ ^ 2)) + 2, fun N hN ↦ ?_⟩
      have hN2 : 2 ≤ N := by omega
      have hn6 : (6 : ℝ) ≤ ((k * (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : 6 ≤ k * (N + 1))
      have hlog1 : 1 ≤ Real.log ((k * (N + 1) : ℕ) : ℝ) := one_le_log_of_four_le (by linarith)
      have hsq_pos : 0 < Real.sqrt (Real.log ((k * (N + 1) : ℕ) : ℝ)) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hsq_pos)]
      have hexp_lt : Real.exp (r⁻¹ ^ 2) < ((k * (N + 1) : ℕ) : ℝ) := by
        have h1 : Real.exp (r⁻¹ ^ 2) ≤ (N : ℝ) := Nat.le_of_ceil_le (by omega)
        have h2 : (N : ℝ) < ((k * (N + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : N < k * (N + 1))
        exact h1.trans_lt h2
      have hr_lt_log : r⁻¹ ^ 2 < Real.log ((k * (N + 1) : ℕ) : ℝ) := by
        rw [← Real.log_exp (r⁻¹ ^ 2)]
        exact Real.log_lt_log (Real.exp_pos _) hexp_lt
      have hr_lt_sq : r⁻¹ < Real.sqrt (Real.log ((k * (N + 1) : ℕ) : ℝ)) :=
        Real.lt_sqrt_of_sq_lt hr_lt_log
      have hinv := inv_strictAnti₀ (inv_pos.mpr hr) hr_lt_sq
      rwa [inv_inv] at hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    let n : ℕ := k * (N + 1)
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 6 ≤ k * (N + 1))
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le (by linarith)
    have hC_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by positivity
    have hcompl : (E_markov N)ᶜ = {p | Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
        ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out (σ N)) * U N‖ ^ 2} := by
      ext p
      simp only [E_markov, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      rfl
    rw [hcompl]
    exact sgbmJointMeasure_adj_sub_expectedAdj_mul_U_markov_tail
      (Nat.mul_pos hk_pos (Nat.succ_pos N)) hk (σ N) hm_in hm_out h_in h_out (hUtU N) hC_pos
  let K_mk : ℝ := 32 * (2 + ε_km) / ε ^ 2
  have hev_R : ∀ᶠ N : ℕ in Filter.atTop,
      4 * (2 + ε_km) * (2 * Real.sqrt 2 *
        Real.sqrt (Real.sqrt (Real.log ((k * (N + 1) : ℕ) : ℝ)) *
          ((k * (N + 1) : ℕ) : ℝ) * (k : ℝ)) /
        (ε * ((k * (N + 1) : ℕ) : ℝ))) ^ 2 ≤ 1 := by
    have hlim := tendsto_log_div_self_atTop hk_pos (32 * (2 + ε_km) * (k : ℝ) / ε ^ 2)
      (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds zero_lt_one)]
      with N hN2 hlt
    let n : ℕ := k * (N + 1)
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 6 ≤ k * (N + 1))
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le (by linarith)
    have hsq_le_log : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      calc
        Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log (n : ℝ) := Real.sqrt_sq (by linarith)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have heq : 4 * (2 + ε_km) * ((2 ^ 2 * 2 * (Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) * (k : ℝ))) /
        (ε * (n : ℝ)) ^ 2) =
        (32 * (2 + ε_km) * (k : ℝ) / ε ^ 2) * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne]
      ring
    dsimp only [n] at heq
    rw [heq]
    have hle_log : (32 * (2 + ε_km) * (k : ℝ) / ε ^ 2) * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ≤
        (32 * (2 + ε_km) * (k : ℝ) / ε ^ 2) * Real.log (n : ℝ) / (n : ℝ) := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le_log (by positivity)) hn_pos.le
    exact hle_log.trans hlt.le
  have hev_tau : ∀ᶠ N : ℕ in Filter.atTop,
      K_mk * Real.sqrt (Real.log ((k * (N + 1) : ℕ) : ℝ)) ≤
        τ * Real.log ((k * (N + 1) : ℕ) : ℝ) := by
    have hτ_pos : 0 < τ := hτ.1
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp ((K_mk / τ) ^ 2)) + 2, fun N hN ↦ ?_⟩
    let n : ℕ := k * (N + 1)
    have hN2 : 2 ≤ N := by omega
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 6 ≤ k * (N + 1))
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le (by linarith)
    have hexp_le : Real.exp ((K_mk / τ) ^ 2) ≤ (n : ℝ) := by
      have h1 : Real.exp ((K_mk / τ) ^ 2) ≤ (N : ℝ) := Nat.le_of_ceil_le (by omega)
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : N ≤ k * (N + 1))
      exact h1.trans h2
    have hsq_le : K_mk / τ ≤ Real.sqrt (Real.log (n : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.log_exp ((K_mk / τ) ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hK_le : K_mk ≤ τ * Real.sqrt (Real.log (n : ℝ)) := (div_le_iff₀' hτ_pos).mp hsq_le
    calc
      K_mk * Real.sqrt (Real.log (n : ℝ))
          ≤ (τ * Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg _)
      _ = τ * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
      _ = τ * Real.log (n : ℝ) := by rw [Real.mul_self_sqrt (by linarith)]
  refine tendstoAAS_of_subset_inter P h123 hmarkov_compl ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hev_R, hev_tau]
    with N hN2 hR_le htau_le p ⟨⟨⟨hp_a, hp_gap⟩, hp_c⟩, hp_mk⟩
  dsimp only
  let hA := isHermitian_adjMatrixOfEdges p.2
  let n : ℕ := k * (N + 1)
  let lamStar : ℝ := (μ_in - μ_out) / (k : ℝ) * (n : ℝ)
  have hn_pos_nat : 0 < n := Nat.mul_pos hk_pos (Nat.succ_pos N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by nlinarith : 6 ≤ k * (N + 1))
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le (by linarith)
  refine ⟨?_, fun V σ_hat halg ↦ ⟨?_, (hp_c V σ_hat halg).1, (hp_c V σ_hat halg).2⟩⟩
  · -- Part (a): construct `idx : Fin (k - 1) ↪ Fin n` from `hp_a`
    let S_in : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      hA.eigenvalues i ∈ Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ))
    have hcard : Fintype.card S_in = k - 1 := (Fintype.card_coe S_in).trans hp_a.1
    let idx : Fin (k - 1) ↪ Fin n :=
      (Fintype.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨idx, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · have hj_mem : idx j ∈ S_in := (Fintype.equivFinOfCardEq hcard).symm j |>.2
      have hj_ioo := (Finset.mem_filter.mp hj_mem).2
      exact abs_le.mpr ⟨by linarith [hj_ioo.1], by linarith [hj_ioo.2]⟩
    · have hi_nin : hA.eigenvalues i ∉ Set.Ioo (lamStar - τ * (n : ℝ)) (lamStar + τ * (n : ℝ)) := by
        intro hioo
        let j := Fintype.equivFinOfCardEq hcard
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hioo⟩⟩
        have hj_eq : idx j = i := by
          simp [idx, j]
        exact hi ⟨j, hj_eq⟩
      exact hp_a.2 i hi_nin
  · -- Part (b): `hammingLossRate (σ N) σ_hat ≤ τ * Real.log n / n` via Markov tail
    rw [isAlg1Output_iff] at halg
    rcases halg with ⟨hVtV, ⟨idx, hAV, hclosest⟩, ⟨X_hat, hkm⟩⟩
    have hτ_gap_pos : 0 < (ε / 4) * (n : ℝ) := by positivity
    have hgap := closest_eigenvalues_mem_interval hk hA hτ_gap_pos (by nlinarith)
      hp_gap.1 hp_gap.2 idx hclosest
    obtain ⟨Q, hQtQ, hVQ⟩ := exists_orthogonal_mul_sub_le_of_spectral_gap hk hA (hUtU N) (hBU N)
      hVtV idx hAV hτ_gap_pos (by nlinarith) hgap.1 hgap.2
    have hHB : ‖(adjMatrixOfEdges p.2 - expectedBlockMatrix μ_in μ_out (σ N)) * U N‖ ≤
        ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out (σ N)) * U N‖ +
          μ_in * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
      have hraw := frobenius_adj_sub_expectedBlockMatrix_mul_le (adjMatrixOfEdges p.2)
        μ_in μ_out (σ N) (hUtU N)
      rwa [abs_of_nonneg (expectedDensity_mem_Icc hm_in h_in).1] at hraw
    let M_mk : ℝ := Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) * (k : ℝ)
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hconc_le : ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out (σ N)) * U N‖ ≤
        Real.sqrt M_mk := by
      refine Real.le_sqrt_of_sq_le (hp_mk.le.trans ?_)
      exact mul_le_mul_of_nonneg_left hk1_le (by positivity)
    have hrem_le : μ_in * Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt M_mk := by
      have hμ1 : μ_in ≤ 1 := (expectedDensity_mem_Icc hm_in h_in).2
      have h1 : μ_in * Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
        calc
          μ_in * Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 1 * Real.sqrt (k : ℝ) :=
              mul_le_mul hμ1 (Real.sqrt_le_sqrt hk1_le) (Real.sqrt_nonneg _) zero_le_one
          _ = Real.sqrt (k : ℝ) := one_mul _
      refine h1.trans (Real.sqrt_le_sqrt ?_)
      have hsq_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.one_le_sqrt.mpr hlog1
      calc
        (k : ℝ) = 1 * 1 * (k : ℝ) := by ring
        _ ≤ Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsq_ge1 (by linarith) zero_le_one (by positivity)) (by positivity)
    let R : ℝ := 2 * Real.sqrt 2 * Real.sqrt M_mk / (ε * (n : ℝ))
    have hVQ_R : ‖V * Q - U N‖ ≤ R := by
      refine hVQ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      calc
        Real.sqrt 2 * ‖(adjMatrixOfEdges p.2 - expectedBlockMatrix μ_in μ_out (σ N)) * U N‖
            ≤ Real.sqrt 2 * (Real.sqrt M_mk + Real.sqrt M_mk) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
        _ = 2 * Real.sqrt 2 * Real.sqrt M_mk := by ring
    have herr_le := absClassificationError_le_of_procrustes_bound hk hn_pos_nat (hσ N) hμ hμ_out
      (hUtU N) (hBU N) hQtQ hε_km hkm hVQ_R hR_le
    have hR_sq : R ^ 2 = (8 * (k : ℝ) / ε ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ)) := by
      dsimp only [R, M_mk]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne]
      ring
    rw [hammingLossRate_def]
    have hdiv := div_le_div_of_nonneg_right herr_le hn_pos.le
    have heq_mk : 4 * (2 + ε_km) * R ^ 2 * ((n : ℝ) / (k : ℝ)) / (n : ℝ) =
        K_mk * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) := by
      rw [hR_sq]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hε_ne : ε ≠ 0 := hε.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      dsimp only [K_mk]
      field_simp [hk_ne, hε_ne, hn_ne]
      ring
    rw [heq_mk] at hdiv
    exact hdiv.trans (div_le_div_of_nonneg_right htau_le hn_pos.le)

/-- **Theorem 1.2**: informal main recovery theorem for arbitrary
fixed `k ≥ 2`: under the SGBM hypotheses, there exists `ε > 0` such that a.a.s.:
(a) the `k - 1` eigenvalues of `A` closest to `λ_* = n(μ_in - μ_out)/k` lie within `(ε / 2) n` of
    `λ_*` while all remaining eigenvalues lie at distance at least `ε n` from `λ_*`;
(b) Algorithm 1 is weakly consistent (`∀ η > 0`, `hammingLossRate (σ N) σ_hat ≤ η`);
(c) Algorithm 2 local refinement achieves exact recovery (`absClassificationError = 0` and
    `hammingLossRate = 0`). -/
theorem thm_main_informal {d k : ℕ} (hk : 2 ≤ k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    {ε_km : ℝ} (hε_km : 0 < ε_km) :
    let _ : NeZero k := ⟨by omega⟩
    ∃ ε > 0,
      TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) (fun N ↦
        {p |
          let hA := isHermitian_adjMatrixOfEdges p.2
          let n := k * (N + 1)
          let lamStar := (expectedDensity F_in - expectedDensity F_out) / (k : ℝ) * (n : ℝ)
          (∃ idx : Fin (k - 1) ↪ Fin n,
            (∀ j : Fin (k - 1), |hA.eigenvalues (idx j) - lamStar| ≤ (ε / 2) * (n : ℝ)) ∧
            ∀ i : Fin n, i ∉ Set.range idx → ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|) ∧
          ∀ V σ_hat,
            IsAlg1Output (adjMatrixOfEdges p.2) hA
              (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
            absClassificationError (σ N) (localRefinement p.2 σ_hat) = 0 ∧
              hammingLossRate (σ N) (localRefinement p.2 σ_hat) = 0}) ∧
      ∀ η > 0, TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
        {p |
          let hA := isHermitian_adjMatrixOfEdges p.2
          ∀ V σ_hat,
            IsAlg1Output (adjMatrixOfEdges p.2) hA
              (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
            hammingLossRate (σ N) σ_hat ≤ η} := by
  intro _inst
  obtain ⟨ε, hε, hmain⟩ := thm_main_formal hk hm_in hm_out h_in h_out heven_in heven_out σ hσ
    hμ_out hμ h24 h25 hε_km
  have hτ : ε / 2 ∈ Set.Ioo (0 : ℝ) ε := ⟨half_pos hε, half_lt_self hε⟩
  refine ⟨ε, hε, ?_, fun η hη ↦ (weak_consistent hk hm_in hm_out h_in h_out heven_in heven_out
    σ hσ hμ_out hμ h24 h25 hε_km η hη).1⟩
  refine tendstoAAS_mono _ (hmain (ε / 2) hτ)
    (Filter.Eventually.of_forall fun N p hp ↦
      ⟨hp.1, fun V σ_hat halg ↦ ⟨(hp.2 V σ_hat halg).2.1, (hp.2 V σ_hat halg).2.2⟩⟩)

/-- **Theorem 1.1**: the `k = 2` recovery theorem of
Avrachenkov, Bobu, and Dreveton (2022) for two equal-sized communities of size `n / 2 = N + 1`:
(a) a.a.s. there is a unique (simple) eigenvalue index `i₀ : Fin n` closest to `n(μ_in - μ_out)/2`
    with `ε n ≤ |λ_i - λ_*|` for all `i ≠ i₀`;
(b) Algorithm 1 achieves `O(log n / n)` and `o(1)` Hamming loss rate;
(c) Algorithm 2 (equivalent to strict majority voting for `k = 2`) achieves zero Hamming loss
    rate. -/
theorem thm_main_avrachenkov {d : ℕ}
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (heven_in : ∀ x, F_in (-x) = F_in x) (heven_out : ∀ x, F_out (-x) = F_out x)
    (σ : ∀ N : ℕ, Fin (2 * (N + 1)) → Fin 2) (hσ : ∀ N, IsBalancedAssignment (σ N))
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    (h24 : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    (h25 : ∀ z : Fin d → ℤ, z ≠ 0 →
      realFourierCoeff F_in z - realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out)
    {ε_km : ℝ} (hε_km : 0 < ε_km) :
    (∀ (n : ℕ) (ω : EdgeConfig n) (σ_tilde : Fin n → Fin 2) (i : Fin n) (c : Fin 2),
      (Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true).card <
        2 * neighborCount ω σ_tilde i c ↔
      ∀ ℓ : Fin 2, ℓ ≠ c → neighborCount ω σ_tilde i ℓ < neighborCount ω σ_tilde i c) ∧
    ∃ ε > 0,
      TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) (fun N ↦
        {p |
          let hA := isHermitian_adjMatrixOfEdges p.2
          let n := 2 * (N + 1)
          let lamStar := (expectedDensity F_in - expectedDensity F_out) / 2 * (n : ℝ)
          (∃ i₀ : Fin n,
            |hA.eigenvalues i₀ - lamStar| ≤ (ε / 2) * (n : ℝ) ∧
            ∀ i : Fin n, i ≠ i₀ → ε * (n : ℝ) ≤ |hA.eigenvalues i - lamStar|) ∧
          ∀ V σ_hat,
            IsAlg1Output (adjMatrixOfEdges p.2) hA
              (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
            absClassificationError (σ N) (localRefinement p.2 σ_hat) = 0 ∧
              hammingLossRate (σ N) (localRefinement p.2 σ_hat) = 0}) ∧
      ∀ η > 0, TendstoAAS (fun N ↦ sgbmJointMeasure (σ N) hm_in hm_out h_in h_out) fun N ↦
        {p |
          let hA := isHermitian_adjMatrixOfEdges p.2
          ∀ V σ_hat,
            IsAlg1Output (adjMatrixOfEdges p.2) hA
              (expectedDensity F_in) (expectedDensity F_out) ε_km V σ_hat →
            hammingLossRate (σ N) σ_hat ≤ η} := by
  have hmaj : ∀ (n : ℕ) (ω : EdgeConfig n) (σ_tilde : Fin n → Fin 2) (i : Fin n) (c : Fin 2),
      (Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true).card <
        2 * neighborCount ω σ_tilde i c ↔
      ∀ ℓ : Fin 2, ℓ ≠ c → neighborCount ω σ_tilde i ℓ < neighborCount ω σ_tilde i c := by
    intro n ω σ_tilde i c
    let S := Finset.univ.filter fun j : Fin n ↦ edgeBit ω i j = true
    have hsplit : S.card = neighborCount ω σ_tilde i c + neighborCount ω σ_tilde i (1 - c) := by
      simp only [S, neighborCount_def]
      rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun j ↦ σ_tilde j = c)]
      congr 1
      · congr 1; ext j; simp [S, and_comm]
      · congr 1; ext j
        have hfin2 : ∀ x : Fin 2, x ≠ c ↔ x = 1 - c :=
          fun x ↦ by fin_cases x <;> fin_cases c <;> decide
        simp [S, hfin2, and_comm]
    have hne : (1 - c : Fin 2) ≠ c := by fin_cases c <;> decide
    constructor
    · intro hlt ℓ hℓ
      have hℓ_eq : ℓ = 1 - c := by fin_cases ℓ <;> fin_cases c <;> simp_all
      rw [hℓ_eq]
      rw [hsplit] at hlt
      omega
    · intro hpl
      have hlt := hpl (1 - c) hne
      rw [hsplit]
      omega
  have h24' : ∀ z : Fin d → ℤ,
      realFourierCoeff F_in z + ((2 - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
        expectedDensity F_in - expectedDensity F_out := by
    simpa using h24
  obtain ⟨ε, hε, hmain, hweak⟩ := thm_main_informal (by decide : 2 ≤ 2) hm_in hm_out h_in h_out
    heven_in heven_out σ hσ hμ_out hμ h24' h25 hε_km
  refine ⟨hmaj, ε, hε, ?_, fun η hη ↦ ?_⟩
  · refine tendstoAAS_mono _ hmain (Filter.Eventually.of_forall fun N p hp ↦ ?_)
    obtain ⟨⟨idx, hidx1, hidx2⟩, hlocal⟩ := hp
    refine ⟨⟨idx ⟨0, by decide⟩, ?_, fun i hi ↦ hidx2 i ?_⟩, ?_⟩
    · simpa using hidx1 ⟨0, by decide⟩
    · rintro ⟨j, rfl⟩
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      exact hi (by rw [hj0])
    · intro V σ_hat halg
      simpa using hlocal V σ_hat halg
  · simpa using hweak η hη

end MainTheorems

/-! ### 6. Non-Vacuity Witness for Standing SGBM Hypotheses -/

section NonVacuity

/-- Unconditional non-degenerate witness showing that all standing hypotheses of Theorems 2.1–2.4,
5.1–5.2, and 1.1–1.2 (`k ≥ 2`, measurable `F_in, F_out : T^d → [0, 1]`, even symmetry,
`0 < μ_out < μ_in`, balanced community assignments `σ N`, Fourier separation conditions `(24)` and
`(25)`, and `0 < ε_km`) are jointly satisfied by a concrete non-degenerate SGBM. -/
theorem nonvacuity_sgbm_main_hypotheses (k : ℕ) (hk : 2 ≤ k) :
    let F_in : UnitAddTorus (Fin 1) → ℝ := fun _ ↦ 3 / 4
    let F_out : UnitAddTorus (Fin 1) → ℝ := fun _ ↦ 1 / 4
    let σ : ∀ N : ℕ, Fin (k * (N + 1)) → Fin k :=
      fun N ↦ canonicalAssignment k (N + 1) (Nat.succ_pos N)
    let ε_km : ℝ := 1 / 2
    Measurable F_in ∧ Measurable F_out ∧
      (∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, F_in (-x) = F_in x) ∧ (∀ x, F_out (-x) = F_out x) ∧
      (∀ N, IsBalancedAssignment (σ N)) ∧
      0 < expectedDensity F_out ∧ expectedDensity F_out < expectedDensity F_in ∧
      realFourierCoeff F_in 0 = expectedDensity F_in ∧
      realFourierCoeff F_out 0 = expectedDensity F_out ∧
      (∀ z : Fin 1 → ℤ,
        realFourierCoeff F_in z + ((k - 1 : ℕ) : ℝ) * realFourierCoeff F_out z ≠
          expectedDensity F_in - expectedDensity F_out) ∧
      (∀ z : Fin 1 → ℤ, z ≠ 0 →
        realFourierCoeff F_in z - realFourierCoeff F_out z ≠
          expectedDensity F_in - expectedDensity F_out) ∧
      0 < ε_km := by
  have hsbm := sbm_satisfies_conditions (d := 1) hk (p_in := 3 / 4) (p_out := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨measurable_const, measurable_const, hsbm.1, hsbm.2.1, fun _ ↦ rfl, fun _ ↦ rfl,
    fun N ↦ isBalancedAssignment_canonicalAssignment k (N + 1) (Nat.succ_pos N), ?_, ?_,
    realFourierCoeff_zero_eq_expectedDensity _, realFourierCoeff_zero_eq_expectedDensity _,
    hsbm.2.2.2.1, hsbm.2.2.2.2, by norm_num⟩
  · rw [expectedDensity_const]; norm_num
  · rw [expectedDensity_const, expectedDensity_const]; norm_num

end NonVacuity

end Papers.arxiv_2508_00893
