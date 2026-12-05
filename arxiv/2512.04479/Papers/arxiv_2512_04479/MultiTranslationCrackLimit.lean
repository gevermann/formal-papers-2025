module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.MultiTranslation

/-!
# Crack-Face Condition (B) Along Translated Equilibrium Families

Establishes the uniform limit characterization Condition (B) (`η = 0` on `crackFaces hlam h`) for
contradiction blow-up sequences `u_k = r_k⁻¹ (g_k - T(θ_k))` with moving crack intervals along
multi-component translated equilibria `T(θ_k)` in Theorem 4.4, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2512_04479.crackFace_limit_zero_multi`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.3, Theorem 4.4 (`\label{suffth}`, lines 773–805): cubic nondegeneracy tail
    estimates at the translated component endpoints `a₀_k, b₀_k` yielding Condition (B) on
    `crackFaces`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2512_04479

section MultiTranslationCrackLimit

variable {lam : ℝ}

private lemma monotoneOn_multiTranslationFamily (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i)
    (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    MonotoneOn (invDefVal hlam (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl
      hB1 hB2 hdisj θ)) (Icc 0 lam) := fun x hx y hy hxy ↦ by
  have hk_adm := multiTranslationFamily_mem_admissibleSet hlam hh hq0 hqr hrs hst htl hB1 hB2
    hdisj hθ
  have hk_str := ((mem_admissibleSet_iff hlam _).1 hk_adm).2.2
  have hftc := integral_invDefStrain_eq_sub hlam
    (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) hx hy
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hxy fun z hz ↦
    hk_str z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  linarith

private lemma crackFace_limit_left_tail {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    (hnd : HasNondegenerateCracks hlam h) {N : ℕ} {q r s t : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hqt_eq : ∀ i, q i = r i - δ ∧ t i = s i + δ)
    (hq0 : ∀ i, 0 ≤ q i) (h0q : ∀ i, 0 < q i) (hqr : ∀ i, q i < r i)
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (htl_lt : ∀ i, t i < lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hG_sub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hcr : ∀ i, r i ∈ crackFaces hlam h ∧ s i ∈ crackFaces hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : ℕ → Fin N → ℝ} (hθ_in : ∀ k i, θ k i ∈ Ioo (-δ / 2) (δ / 2))
    {g u : ℕ → BarH2 lam} {r_seq : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r_seq k) (hr_lim : Tendsto r_seq atTop (𝓝 0))
    (hu_norm : ∀ k, ‖u k‖ = 1)
    (hg_eq : ∀ k, g k = multiTranslationFamily hlam h hh q r s t
      hq0 hqr hrs hst htl hB1 hB2 hdisj (θ k) + r_seq k • u k)
    {x_c : ℝ} {z : ℕ → ℝ} (hzIcc : ∀ k, z k ∈ Icc 0 lam)
    (hzStr : ∀ k, invDefStrain hlam (g k) (z k) = 0)
    (hzVal : ∀ k, invDefVal hlam (g k) (z k) = x_c)
    {y_c a₀ b₀ : ℝ} (haIcc : a₀ ∈ Icc 0 y_c) (hbIcc : b₀ ∈ Icc y_c lam)
    (habSub : Icc a₀ b₀ ⊆ brokenSet hlam h)
    (haMin : ∀ a' ∈ Icc 0 y_c, Icc a' y_c ⊆ brokenSet hlam h → a₀ ≤ a')
    (haEnd : a₀ = 0 ∨ a₀ ∈ crackFaces hlam h) (ha0_val : invDefVal hlam h a₀ = x_c)
    (ha_dich : ∀ m : Fin N, a₀ = s m ∨ a₀ ∉ Icc (q m) (t m))
    (a₀_k : ℕ → ℝ) (ha₀k_eq : ∀ k, a₀_k k = if hex : ∃ i, a₀ = s i then a₀ + θ k hex.choose else a₀)
    (ha₀k_Icc : ∀ k, a₀_k k ∈ Icc 0 lam)
    (ha₀k_val : ∀ k, invDefVal hlam (multiTranslationFamily hlam h hh q r s t
      hq0 hqr hrs hst htl hB1 hB2 hdisj (θ k)) (a₀_k k) = x_c) :
    Tendsto (fun k ↦ if z k < a₀_k k then
        |invDefVal hlam (u k) (z k)| +
          ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖ * (a₀_k k - z k) else 0)
      atTop (𝓝 0) := by
  classical
  let T := multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
  have hθ_win : ∀ k i, θ k i ∈ Ioo (q i - r i) (t i - s i) := fun k i ↦
    ⟨by linarith [(hθ_in k i).1, (hqt_eq i).1], by linarith [(hθ_in k i).2, (hqt_eq i).2]⟩
  have hmono_hk : ∀ k, MonotoneOn (invDefVal hlam (T (θ k))) (Icc 0 lam) := fun k ↦
    monotoneOn_multiTranslationFamily hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj (hθ_win k)
  let C_val : ℝ := ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  have hCstr_nn : 0 ≤ C_str := norm_nonneg _
  have hval_bd : ∀ k y, |invDefVal hlam (u k) y| ≤ C_val := fun k y ↦ by
    have h1 := norm_invDefVal_le hlam (u k) y; rw [hu_norm k, mul_one] at h1
    exact Real.norm_eq_abs _ ▸ h1
  have hstr_bd : ∀ k y, |invDefStrain hlam (u k) y| ≤ C_str := fun k y ↦ by
    have h1 := norm_invDefStrain_le hlam (u k) y; rw [hu_norm k, mul_one] at h1
    exact Real.norm_eq_abs _ ▸ h1
  have hdiff_zk : ∀ k,
      invDefVal hlam (T (θ k)) (a₀_k k) - invDefVal hlam (T (θ k)) (z k) =
        r_seq k * invDefVal hlam (u k) (z k) := fun k ↦ by
    have hv := hzVal k; rw [hg_eq k, invDefVal_add, invDefVal_smul, ← ha₀k_val k] at hv; linarith
  have hstr_zk : ∀ k,
      invDefStrain hlam (T (θ k)) (z k) = -r_seq k * invDefStrain hlam (u k) (z k) := fun k ↦ by
    have hs := hzStr k; rw [hg_eq k, invDefStrain_add, invDefStrain_smul] at hs; linarith
  have hstr_rk_bd : ∀ k, invDefStrain hlam (T (θ k)) (z k) ≤ C_str * r_seq k := fun k ↦ by
    rw [hstr_zk k, show -r_seq k * invDefStrain hlam (u k) (z k) =
      r_seq k * (-invDefStrain hlam (u k) (z k)) by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hstr_bd k (z k))) (hr_pos k).le
  by_cases ha0 : a₀ = 0
  · have hno : ¬ ∃ i, a₀ = s i := fun ⟨i, hi⟩ ↦ by linarith [h0q i, hqr i, hrs i]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hak : a₀_k k = 0 := by rw [ha₀k_eq k, dite_eq_right hno, ha0]
    exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.2 (hak ▸ (hzIcc k).1))).symm
  · by_cases hex : ∃ i, a₀ = s i
    · let i := hex.choose
      have has : a₀ = s i := hex.choose_spec
      have hak : ∀ k, a₀_k k = s i + θ k i := fun k ↦ by
        rw [ha₀k_eq k, dite_eq_left hex]; exact congrArg (· + θ k i) has
      let α : ℝ := min (s i - r i) δ
      have hα : 0 < α := lt_min (sub_pos.2 (hrs i)) hδ
      have hIoo : Ioo (s i - α) (s i + α) ⊆ Icc 0 lam := fun y hy ↦
        ⟨(h0q i).le.trans ((hqr i).le.trans
            (by linarith [min_le_left (s i - r i) δ, hy.1])),
         (by linarith [min_le_right (s i - r i) δ, (hqt_eq i).2, hy.2] : y ≤ t i).trans
            (htl i)⟩
      have hBR : Ico (s i) (s i + α) ⊆ brokenSet hlam h := fun y hy ↦
        hB2 i ⟨hy.1, hy.2.trans_le (by linarith [min_le_right (s i - r i) δ, (hqt_eq i).2])⟩
      have hGL : Ioo (s i - α) (s i) ⊆ goodSet hlam h := fun y hy ↦
        hG_sub i ⟨by linarith [min_le_left (s i - r i) δ, hy.1], hy.2⟩
      obtain ⟨c_L, hcL_pos, δ_L, hδL_pos, hδL_lt, _, hval_lt_L, hcub_L⟩ :=
        left_good_cubic_bound hε hWs hlam hm hnd (hcr i).2 hα hIoo hBR hGL
      have hδL_lt_rs : δ_L < s i - r i := hδL_lt.trans_le (min_le_left _ _)
      have hδL_lt_δ : δ_L < δ := hδL_lt.trans_le (min_le_right _ _)
      have ha_sh_Icc : ∀ k, a₀_k k - δ_L ∈ Icc 0 lam := fun k ↦ by
        rw [hak k]
        exact ⟨by linarith [h0q i, hqr i, hδL_lt_rs, (hθ_in k i).1, (hqt_eq i).1],
          by linarith [htl_lt i, (hqt_eq i).2, (hθ_in k i).2, hδL_pos]⟩
      have ha_sh_val : ∀ k,
          invDefVal hlam (T (θ k)) (a₀_k k - δ_L) = invDefVal hlam h (s i - δ_L) := fun k ↦ by
        have hm_qt : a₀_k k - δ_L ∈ Icc (q i) (t i) := by
          rw [hak k]
          exact ⟨by linarith [(hθ_win k i).1, hδL_lt_rs],
            by linarith [(hθ_win k i).2, hδL_pos, hrs i]⟩
        rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          (hθ_win k) i hm_qt, translationFun_def, hak k,
          ite_eq_right (by linarith [(hθ_win k i).1, hδL_lt_rs]),
          ite_eq_right (by linarith [hδL_lt_rs]),
          ite_eq_left (by linarith [hδL_pos])]
        congr 1; ring
      have hres := crack_tail_tendsto (C_val := C_val) (C_str := C_str) (c := c_L) (δ := δ_L)
        (gap := invDefVal hlam h (s i) - invDefVal hlam h (s i - δ_L))
        (r := r_seq) (d := fun k ↦ a₀_k k - z k) (v := fun k ↦ invDefVal hlam (u k) (z k))
        (h_val := fun k ↦ invDefVal hlam (T (θ k)) (a₀_k k) - invDefVal hlam (T (θ k)) (z k))
        (h_str := fun k ↦ invDefStrain hlam (T (θ k)) (z k))
        hcL_pos hCstr_nn (sub_pos.2 hval_lt_L) hr_pos hr_lim
        (fun k _ hk_lt ↦ by
          by_contra hgt; push Not at hgt
          have hle := hmono_hk k (hzIcc k) (ha_sh_Icc k) (by linarith)
          have hs_val : invDefVal hlam h (s i) = x_c := has ▸ ha0_val
          rw [ha_sh_val k] at hle
          rw [ha₀k_val k, hs_val] at hk_lt
          linarith)
        hdiff_zk
        (fun k _ ↦ by
          rw [hdiff_zk k, mul_comm]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hval_bd k (z k))) (hr_pos k).le)
        (fun k _ ↦ hstr_rk_bd k)
        (fun k hdk ↦ nonneg_of_mul_nonneg_right
          (hdiff_zk k ▸ sub_nonneg.2 (hmono_hk k (hzIcc k) (ha₀k_Icc k) (sub_pos.1 hdk).le))
          (hr_pos k))
        (fun k hdk hdle ↦ by
          have hz_qt : z k ∈ Icc (q i) (t i) := by
            rw [hak k] at hdk hdle
            exact ⟨by linarith [(hθ_win k i).1, hδL_lt_rs],
              by linarith [(hθ_win k i).2, hrs i]⟩
          have hzθ_Icc : z k - θ k i ∈ Icc (s i - δ_L) (s i) := by
            rw [hak k] at hdk hdle; exact ⟨by linarith, by linarith⟩
          have hz_val_eq : invDefVal hlam (T (θ k)) (z k) = invDefVal hlam h (z k - θ k i) := by
            rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
              (hθ_win k) i hz_qt, translationFun_def,
              ite_eq_right (by linarith [hzθ_Icc.1, hδL_lt_rs, (hθ_win k i).1]),
              ite_eq_right (by linarith [hzθ_Icc.1, hδL_lt_rs]),
              ite_eq_left (by linarith [hzθ_Icc.2])]
          have hz_str_eq :
              invDefStrain hlam (T (θ k)) (z k) = invDefStrain hlam h (z k - θ k i) := by
            rw [invDefStrain_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2
              hdisj (hθ_win k) i hz_qt, translationStrainFun_def,
              ite_eq_right (by linarith [hzθ_Icc.1, hδL_lt_rs, (hθ_win k i).1]),
              ite_eq_right (by linarith [hzθ_Icc.1, hδL_lt_rs]),
              ite_eq_left (by linarith [hzθ_Icc.2])]
          have hc := hcub_L (z k - θ k i) hzθ_Icc
          have hs_val : invDefVal hlam h (s i) = x_c := has ▸ ha0_val
          rw [show s i - (z k - θ k i) = a₀_k k - z k by rw [hak k]; ring, hs_val] at hc
          rw [ha₀k_val k, hz_val_eq, hz_str_eq]
          exact hc)
      exact hres.congr fun k ↦ by simp only [sub_pos, C_str]
    · have hak : ∀ k, a₀_k k = a₀ := fun k ↦ by rw [ha₀k_eq k, dite_eq_right hex]
      have ha_out : ∀ i, a₀ ∉ Icc (q i) (t i) := fun i ↦
        (ha_dich i).resolve_left fun h' ↦ hex ⟨i, h'⟩
      have ha_face : a₀ ∈ crackFaces hlam h := haEnd.resolve_left ha0
      let S_a : Finset ℝ :=
        insert a₀ (Finset.univ.image fun i ↦ if t i < a₀ then a₀ - t i else 1)
      have hSa_ne : S_a.Nonempty := ⟨a₀, Finset.mem_insert_self a₀ _⟩
      have hSa_pos : ∀ x ∈ S_a, 0 < x := fun x hx ↦ by
        simp only [S_a, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with rfl | ⟨i, rfl⟩
        · exact (crackFaces_subset_Ioo hlam hnd ha_face).1
        · split_ifs with hti <;> [exact sub_pos.2 hti; exact zero_lt_one]
      let d_out : ℝ := (1 / 2) * S_a.inf' hSa_ne id
      have hdout_pos : 0 < d_out := by
        have hinf : 0 < S_a.inf' hSa_ne id := (Finset.lt_inf'_iff hSa_ne).2 hSa_pos
        dsimp [d_out]; exact mul_pos (by norm_num) hinf
      have hout_Icc : ∀ y ∈ Icc (a₀ - d_out) a₀, ∀ i, y ∉ Ioo (q i) (t i) := fun y hy i hmem ↦ by
        have hnot := ha_out i
        rw [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with hlt | hgt
        · linarith [hy.2, hmem.1]
        · have hmem_Sa : a₀ - t i ∈ S_a := Finset.mem_insert_of_mem (Finset.mem_image.2
            ⟨i, Finset.mem_univ i, ite_eq_left (lt_of_not_ge hgt)⟩)
          have hle : d_out ≤ (a₀ - t i) / 2 := by
            have := Finset.inf'_le (s := S_a) id hmem_Sa
            dsimp [d_out, id] at this ⊢; linarith
          linarith [hy.1, hmem.2, hgt]
      obtain ⟨α, hα, hIoo, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd a₀ ha_face
      have hor' : Ico a₀ (a₀ + α) ⊆ brokenSet hlam h ∧ Ioo (a₀ - α) a₀ ⊆ goodSet hlam h := by
        rcases hor with hR | ⟨hBL, _⟩
        · exact hR
        · have ha' : a₀ - α / 2 ∈ Icc 0 y_c :=
            ⟨(hIoo ⟨by linarith, by linarith⟩).1, by linarith [haIcc.2]⟩
          have hsub' : Icc (a₀ - α / 2) y_c ⊆ brokenSet hlam h := fun w hw ↦ by
            rcases le_or_gt w a₀ with hle | hgt
            · exact hBL ⟨by linarith [hw.1], hle⟩
            · exact habSub ⟨hgt.le, hw.2.trans hbIcc.1⟩
          exact False.elim (by linarith [haMin (a₀ - α / 2) ha' hsub'])
      let α' : ℝ := min α d_out
      have hα' : 0 < α' := lt_min hα hdout_pos
      have hIoo' : Ioo (a₀ - α') (a₀ + α') ⊆ Icc 0 lam := fun y hy ↦
        hIoo ⟨by linarith [min_le_left α d_out, hy.1], by linarith [min_le_left α d_out, hy.2]⟩
      have hBR' : Ico a₀ (a₀ + α') ⊆ brokenSet hlam h := fun y hy ↦
        hor'.1 ⟨hy.1, by linarith [min_le_left α d_out, hy.2]⟩
      have hGL' : Ioo (a₀ - α') a₀ ⊆ goodSet hlam h := fun y hy ↦
        hor'.2 ⟨by linarith [min_le_left α d_out, hy.1], hy.2⟩
      obtain ⟨c_L, hcL_pos, δ_L, hδL_pos, hδL_lt, hIcc_Ioo_L, hval_lt_L, hcub_L⟩ :=
        left_good_cubic_bound hε hWs hlam hm hnd ha_face hα' hIoo' hBR' hGL'
      have hδL_lt_out : δ_L < d_out := hδL_lt.trans_le (min_le_right α d_out)
      have ha_sh_val : ∀ k,
          invDefVal hlam (T (θ k)) (a₀ - δ_L) = invDefVal hlam h (a₀ - δ_L) := fun k ↦
        invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          (hθ_win k) (Ioo_subset_Icc_self (hIcc_Ioo_L (left_mem_Icc.2 (by linarith))))
          (hout_Icc _ ⟨by linarith, by linarith⟩)
      have hres := crack_tail_tendsto (C_val := C_val) (C_str := C_str) (c := c_L) (δ := δ_L)
        (gap := invDefVal hlam h a₀ - invDefVal hlam h (a₀ - δ_L))
        (r := r_seq) (d := fun k ↦ a₀_k k - z k) (v := fun k ↦ invDefVal hlam (u k) (z k))
        (h_val := fun k ↦ invDefVal hlam (T (θ k)) (a₀_k k) - invDefVal hlam (T (θ k)) (z k))
        (h_str := fun k ↦ invDefStrain hlam (T (θ k)) (z k))
        hcL_pos hCstr_nn (sub_pos.2 hval_lt_L) hr_pos hr_lim
        (fun k _ hk_lt ↦ by
          by_contra hgt; push Not at hgt
          have hle := hmono_hk k (hzIcc k)
            (Ioo_subset_Icc_self (hIcc_Ioo_L (left_mem_Icc.2 (by linarith))))
            (by rw [hak k] at hgt; linarith)
          rw [ha_sh_val k] at hle
          rw [ha₀k_val k, ha0_val] at hk_lt
          linarith)
        hdiff_zk
        (fun k _ ↦ by
          rw [hdiff_zk k, mul_comm]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hval_bd k (z k))) (hr_pos k).le)
        (fun k _ ↦ hstr_rk_bd k)
        (fun k hdk ↦ nonneg_of_mul_nonneg_right
          (hdiff_zk k ▸ sub_nonneg.2 (hmono_hk k (hzIcc k) (ha₀k_Icc k) (sub_pos.1 hdk).le))
          (hr_pos k))
        (fun k hdk hdle ↦ by
          have hzk_Icc : z k ∈ Icc (a₀ - δ_L) a₀ := by
            rw [hak k] at hdk hdle; exact ⟨by linarith, by linarith⟩
          have hz_out := hout_Icc (z k) ⟨by linarith [hzk_Icc.1], hzk_Icc.2⟩
          have hv := invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2
            hdisj (hθ_win k) (hzIcc k) hz_out
          have hs := invDefStrain_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1
            hB2 hdisj (hθ_win k) (hzIcc k) hz_out
          have hc := hcub_L (z k) hzk_Icc
          rw [ha0_val] at hc
          rw [ha₀k_val k, hv, hs, hak k]
          exact hc)
      exact hres.congr fun k ↦ by simp only [sub_pos, C_str]

private lemma crackFace_limit_right_tail {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    (hnd : HasNondegenerateCracks hlam h) {N : ℕ} {q r s t : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hqt_eq : ∀ i, q i = r i - δ ∧ t i = s i + δ)
    (hq0 : ∀ i, 0 ≤ q i) (h0q : ∀ i, 0 < q i) (hqr : ∀ i, q i < r i)
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (htl_lt : ∀ i, t i < lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hG_sub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hcr : ∀ i, r i ∈ crackFaces hlam h ∧ s i ∈ crackFaces hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : ℕ → Fin N → ℝ} (hθ_in : ∀ k i, θ k i ∈ Ioo (-δ / 2) (δ / 2))
    {g u : ℕ → BarH2 lam} {r_seq : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r_seq k) (hr_lim : Tendsto r_seq atTop (𝓝 0))
    (hu_norm : ∀ k, ‖u k‖ = 1)
    (hg_eq : ∀ k, g k = multiTranslationFamily hlam h hh q r s t
      hq0 hqr hrs hst htl hB1 hB2 hdisj (θ k) + r_seq k • u k)
    {x_c : ℝ} {z : ℕ → ℝ} (hzIcc : ∀ k, z k ∈ Icc 0 lam)
    (hzStr : ∀ k, invDefStrain hlam (g k) (z k) = 0)
    (hzVal : ∀ k, invDefVal hlam (g k) (z k) = x_c)
    {y_c a₀ b₀ : ℝ} (haIcc : a₀ ∈ Icc 0 y_c) (hbIcc : b₀ ∈ Icc y_c lam)
    (habSub : Icc a₀ b₀ ⊆ brokenSet hlam h)
    (hbMax : ∀ b' ∈ Icc y_c lam, Icc y_c b' ⊆ brokenSet hlam h → b' ≤ b₀)
    (hbEnd : b₀ = lam ∨ b₀ ∈ crackFaces hlam h) (hb0_val : invDefVal hlam h b₀ = x_c)
    (hb_dich : ∀ m : Fin N, b₀ = r m ∨ b₀ ∉ Icc (q m) (t m))
    (b₀_k : ℕ → ℝ) (hb₀k_eq : ∀ k, b₀_k k = if hex : ∃ j, b₀ = r j then b₀ + θ k hex.choose else b₀)
    (hb₀k_Icc : ∀ k, b₀_k k ∈ Icc 0 lam)
    (hb₀k_val : ∀ k, invDefVal hlam (multiTranslationFamily hlam h hh q r s t
      hq0 hqr hrs hst htl hB1 hB2 hdisj (θ k)) (b₀_k k) = x_c) :
    Tendsto (fun k ↦ if b₀_k k < z k then
        |invDefVal hlam (u k) (z k)| +
          ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖ * (z k - b₀_k k) else 0)
      atTop (𝓝 0) := by
  classical
  let T := multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
  have hθ_win : ∀ k i, θ k i ∈ Ioo (q i - r i) (t i - s i) := fun k i ↦
    ⟨by linarith [(hθ_in k i).1, (hqt_eq i).1], by linarith [(hθ_in k i).2, (hqt_eq i).2]⟩
  have hmono_hk : ∀ k, MonotoneOn (invDefVal hlam (T (θ k))) (Icc 0 lam) := fun k ↦
    monotoneOn_multiTranslationFamily hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj (hθ_win k)
  let C_val : ℝ := ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  have hCstr_nn : 0 ≤ C_str := norm_nonneg _
  have hval_bd : ∀ k y, |invDefVal hlam (u k) y| ≤ C_val := fun k y ↦ by
    have h1 := norm_invDefVal_le hlam (u k) y; rw [hu_norm k, mul_one] at h1
    exact Real.norm_eq_abs _ ▸ h1
  have hstr_bd : ∀ k y, |invDefStrain hlam (u k) y| ≤ C_str := fun k y ↦ by
    have h1 := norm_invDefStrain_le hlam (u k) y; rw [hu_norm k, mul_one] at h1
    exact Real.norm_eq_abs _ ▸ h1
  have hdiff_zk : ∀ k,
      invDefVal hlam (T (θ k)) (z k) - invDefVal hlam (T (θ k)) (b₀_k k) =
        r_seq k * (-invDefVal hlam (u k) (z k)) := fun k ↦ by
    have hv := hzVal k; rw [hg_eq k, invDefVal_add, invDefVal_smul, ← hb₀k_val k] at hv; linarith
  have hstr_zk : ∀ k,
      invDefStrain hlam (T (θ k)) (z k) = -r_seq k * invDefStrain hlam (u k) (z k) := fun k ↦ by
    have hs := hzStr k; rw [hg_eq k, invDefStrain_add, invDefStrain_smul] at hs; linarith
  have hstr_rk_bd : ∀ k, invDefStrain hlam (T (θ k)) (z k) ≤ C_str * r_seq k := fun k ↦ by
    rw [hstr_zk k, show -r_seq k * invDefStrain hlam (u k) (z k) =
      r_seq k * (-invDefStrain hlam (u k) (z k)) by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hstr_bd k (z k))) (hr_pos k).le
  by_cases hbl : b₀ = lam
  · have hno : ¬ ∃ j, b₀ = r j := fun ⟨j, hj⟩ ↦ by linarith [htl_lt j, hrs j, hst j]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hbk : b₀_k k = lam := by rw [hb₀k_eq k, dite_eq_right hno, hbl]
    exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.2 (hbk ▸ (hzIcc k).2))).symm
  · by_cases hex : ∃ j, b₀ = r j
    · let j := hex.choose
      have hbr : b₀ = r j := hex.choose_spec
      have hbk : ∀ k, b₀_k k = r j + θ k j := fun k ↦ by
        rw [hb₀k_eq k, dite_eq_left hex]; exact congrArg (· + θ k j) hbr
      let α : ℝ := min (s j - r j) δ
      have hα : 0 < α := lt_min (sub_pos.2 (hrs j)) hδ
      have hIoo : Ioo (r j - α) (r j + α) ⊆ Icc 0 lam := fun y hy ↦
        ⟨(h0q j).le.trans (by linarith [min_le_right (s j - r j) δ, (hqt_eq j).1, hy.1]),
         (by linarith [min_le_left (s j - r j) δ, hy.2] : y ≤ s j).trans
            ((hst j).le.trans (htl j))⟩
      have hBL : Ioc (r j - α) (r j) ⊆ brokenSet hlam h := fun y hy ↦
        hB1 j ⟨by linarith [min_le_right (s j - r j) δ, (hqt_eq j).1, hy.1], hy.2⟩
      have hGR : Ioo (r j) (r j + α) ⊆ goodSet hlam h := fun y hy ↦
        hG_sub j ⟨hy.1, by linarith [min_le_left (s j - r j) δ, hy.2]⟩
      obtain ⟨c_R, hcR_pos, δ_R, hδR_pos, hδR_lt, _, hval_lt_R, hcub_R⟩ :=
        right_good_cubic_bound hε hWs hlam hm hnd (hcr j).1 hα hIoo hBL hGR
      have hδR_lt_rs : δ_R < s j - r j := hδR_lt.trans_le (min_le_left _ _)
      have hδR_lt_δ : δ_R < δ := hδR_lt.trans_le (min_le_right _ _)
      have hb_sh_Icc : ∀ k, b₀_k k + δ_R ∈ Icc 0 lam := fun k ↦ by
        rw [hbk k]
        exact ⟨by linarith [h0q j, (hqt_eq j).1, (hθ_in k j).1, hδR_pos],
          by linarith [htl_lt j, hst j, hδR_lt_rs, (hθ_in k j).2, (hqt_eq j).2]⟩
      have hb_sh_val : ∀ k,
          invDefVal hlam (T (θ k)) (b₀_k k + δ_R) = invDefVal hlam h (r j + δ_R) := fun k ↦ by
        have hm_qt : b₀_k k + δ_R ∈ Icc (q j) (t j) := by
          rw [hbk k]
          exact ⟨by linarith [(hθ_win k j).1, hδR_pos],
            by linarith [(hθ_win k j).2, hδR_lt_rs]⟩
        rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          (hθ_win k) j hm_qt, translationFun_def, hbk k,
          ite_eq_right (by linarith [(hθ_win k j).1, hδR_pos]),
          ite_eq_right (by linarith [hδR_pos]),
          ite_eq_left (by linarith [hδR_lt_rs])]
        congr 1; ring
      have hres := crack_tail_tendsto (C_val := C_val) (C_str := C_str) (c := c_R) (δ := δ_R)
        (gap := invDefVal hlam h (r j + δ_R) - invDefVal hlam h (r j))
        (r := r_seq) (d := fun k ↦ z k - b₀_k k) (v := fun k ↦ -invDefVal hlam (u k) (z k))
        (h_val := fun k ↦ invDefVal hlam (T (θ k)) (z k) - invDefVal hlam (T (θ k)) (b₀_k k))
        (h_str := fun k ↦ invDefStrain hlam (T (θ k)) (z k))
        hcR_pos hCstr_nn (sub_pos.2 hval_lt_R) hr_pos hr_lim
        (fun k _ hk_lt ↦ by
          by_contra hgt; push Not at hgt
          have hle := hmono_hk k (hb_sh_Icc k) (hzIcc k) (by linarith)
          have hr_val : invDefVal hlam h (r j) = x_c := hbr ▸ hb0_val
          rw [hb_sh_val k] at hle
          rw [hb₀k_val k, hr_val] at hk_lt
          linarith)
        hdiff_zk
        (fun k _ ↦ by
          rw [hdiff_zk k, mul_comm]
          exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hval_bd k (z k))) (hr_pos k).le)
        (fun k _ ↦ hstr_rk_bd k)
        (fun k hdk ↦ nonneg_of_mul_nonneg_right
          (hdiff_zk k ▸ sub_nonneg.2 (hmono_hk k (hb₀k_Icc k) (hzIcc k) (sub_pos.1 hdk).le))
          (hr_pos k))
        (fun k hdk hdle ↦ by
          have hz_qt : z k ∈ Icc (q j) (t j) := by
            rw [hbk k] at hdk hdle
            exact ⟨by linarith [(hθ_win k j).1], by linarith [(hθ_win k j).2, hδR_lt_rs]⟩
          have hzθ_Icc : z k - θ k j ∈ Icc (r j) (r j + δ_R) := by
            rw [hbk k] at hdk hdle; exact ⟨by linarith, by linarith⟩
          have hz_val_eq : invDefVal hlam (T (θ k)) (z k) = invDefVal hlam h (z k - θ k j) := by
            rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
              (hθ_win k) j hz_qt, translationFun_def,
              ite_eq_right (by linarith [hzθ_Icc.1, (hθ_win k j).1]),
              ite_eq_right (by linarith [hzθ_Icc.1, hdk, hbk k]),
              ite_eq_left (by linarith [hzθ_Icc.2, hδR_lt_rs])]
          have hz_str_eq :
              invDefStrain hlam (T (θ k)) (z k) = invDefStrain hlam h (z k - θ k j) := by
            rw [invDefStrain_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2
              hdisj (hθ_win k) j hz_qt, translationStrainFun_def,
              ite_eq_right (by linarith [hzθ_Icc.1, (hθ_win k j).1]),
              ite_eq_right (by linarith [hzθ_Icc.1, hdk, hbk k]),
              ite_eq_left (by linarith [hzθ_Icc.2, hδR_lt_rs])]
          have hc := hcub_R (z k - θ k j) hzθ_Icc
          have hr_val : invDefVal hlam h (r j) = x_c := hbr ▸ hb0_val
          rw [show z k - θ k j - r j = z k - b₀_k k by rw [hbk k]; ring, hr_val] at hc
          rw [hb₀k_val k, hz_val_eq, hz_str_eq]
          exact hc)
      exact hres.congr fun k ↦ by simp only [sub_pos, abs_neg, C_str]
    · have hbk : ∀ k, b₀_k k = b₀ := fun k ↦ by rw [hb₀k_eq k, dite_eq_right hex]
      have hb_out : ∀ j, b₀ ∉ Icc (q j) (t j) := fun j ↦
        (hb_dich j).resolve_left fun h' ↦ hex ⟨j, h'⟩
      have hb_face : b₀ ∈ crackFaces hlam h := hbEnd.resolve_left hbl
      let S_b : Finset ℝ :=
        insert (lam - b₀) (Finset.univ.image fun j ↦ if b₀ < q j then q j - b₀ else 1)
      have hSb_ne : S_b.Nonempty := ⟨lam - b₀, Finset.mem_insert_self (lam - b₀) _⟩
      have hSb_pos : ∀ x ∈ S_b, 0 < x := fun x hx ↦ by
        simp only [S_b, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with rfl | ⟨j, rfl⟩
        · exact sub_pos.2 (crackFaces_subset_Ioo hlam hnd hb_face).2
        · split_ifs with hqj <;> [exact sub_pos.2 hqj; exact zero_lt_one]
      let d_out : ℝ := (1 / 2) * S_b.inf' hSb_ne id
      have hdout_pos : 0 < d_out := by
        have hinf : 0 < S_b.inf' hSb_ne id := (Finset.lt_inf'_iff hSb_ne).2 hSb_pos
        dsimp [d_out]; exact mul_pos (by norm_num) hinf
      have hout_Icc : ∀ y ∈ Icc b₀ (b₀ + d_out), ∀ j, y ∉ Ioo (q j) (t j) := fun y hy j hmem ↦ by
        have hnot := hb_out j
        rw [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with hlt | hgt
        · have hmem_Sb : q j - b₀ ∈ S_b := Finset.mem_insert_of_mem (Finset.mem_image.2
            ⟨j, Finset.mem_univ j, ite_eq_left hlt⟩)
          have hle : d_out ≤ (q j - b₀) / 2 := by
            have := Finset.inf'_le (s := S_b) id hmem_Sb
            dsimp [d_out, id] at this ⊢; linarith
          linarith [hy.2, hmem.1, hlt]
        · linarith [hy.1, hmem.2]
      obtain ⟨α, hα, hIoo, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd b₀ hb_face
      have hor' : Ioc (b₀ - α) b₀ ⊆ brokenSet hlam h ∧ Ioo b₀ (b₀ + α) ⊆ goodSet hlam h := by
        rcases hor with ⟨hBR, _⟩ | hL
        · have hb' : b₀ + α / 2 ∈ Icc y_c lam :=
            ⟨by linarith [hbIcc.1], (hIoo ⟨by linarith, by linarith⟩).2⟩
          have hsub' : Icc y_c (b₀ + α / 2) ⊆ brokenSet hlam h := fun w hw ↦ by
            rcases le_or_gt w b₀ with hle | hgt
            · exact habSub ⟨haIcc.2.trans hw.1, hle⟩
            · exact hBR ⟨hgt.le, by linarith [hw.2]⟩
          exact False.elim (by linarith [hbMax (b₀ + α / 2) hb' hsub'])
        · exact hL
      let α' : ℝ := min α d_out
      have hα' : 0 < α' := lt_min hα hdout_pos
      have hIoo' : Ioo (b₀ - α') (b₀ + α') ⊆ Icc 0 lam := fun y hy ↦
        hIoo ⟨by linarith [min_le_left α d_out, hy.1], by linarith [min_le_left α d_out, hy.2]⟩
      have hBL' : Ioc (b₀ - α') b₀ ⊆ brokenSet hlam h := fun y hy ↦
        hor'.1 ⟨by linarith [min_le_left α d_out, hy.1], hy.2⟩
      have hGR' : Ioo b₀ (b₀ + α') ⊆ goodSet hlam h := fun y hy ↦
        hor'.2 ⟨hy.1, by linarith [min_le_left α d_out, hy.2]⟩
      obtain ⟨c_R, hcR_pos, δ_R, hδR_pos, hδR_lt, hIcc_Ioo_R, hval_lt_R, hcub_R⟩ :=
        right_good_cubic_bound hε hWs hlam hm hnd hb_face hα' hIoo' hBL' hGR'
      have hδR_lt_out : δ_R < d_out := hδR_lt.trans_le (min_le_right α d_out)
      have hb_sh_val : ∀ k,
          invDefVal hlam (T (θ k)) (b₀ + δ_R) = invDefVal hlam h (b₀ + δ_R) := fun k ↦
        invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          (hθ_win k) (Ioo_subset_Icc_self (hIcc_Ioo_R (right_mem_Icc.2 (by linarith))))
          (hout_Icc _ ⟨by linarith, by linarith⟩)
      have hres := crack_tail_tendsto (C_val := C_val) (C_str := C_str) (c := c_R) (δ := δ_R)
        (gap := invDefVal hlam h (b₀ + δ_R) - invDefVal hlam h b₀)
        (r := r_seq) (d := fun k ↦ z k - b₀_k k) (v := fun k ↦ -invDefVal hlam (u k) (z k))
        (h_val := fun k ↦ invDefVal hlam (T (θ k)) (z k) - invDefVal hlam (T (θ k)) (b₀_k k))
        (h_str := fun k ↦ invDefStrain hlam (T (θ k)) (z k))
        hcR_pos hCstr_nn (sub_pos.2 hval_lt_R) hr_pos hr_lim
        (fun k _ hk_lt ↦ by
          by_contra hgt; push Not at hgt
          have hle := hmono_hk k
            (Ioo_subset_Icc_self (hIcc_Ioo_R (right_mem_Icc.2 (by linarith)))) (hzIcc k)
            (by rw [hbk k] at hgt; linarith)
          rw [hb_sh_val k] at hle
          rw [hb₀k_val k, hb0_val] at hk_lt
          linarith)
        hdiff_zk
        (fun k _ ↦ by
          rw [hdiff_zk k, mul_comm]
          exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hval_bd k (z k))) (hr_pos k).le)
        (fun k _ ↦ hstr_rk_bd k)
        (fun k hdk ↦ nonneg_of_mul_nonneg_right
          (hdiff_zk k ▸ sub_nonneg.2 (hmono_hk k (hb₀k_Icc k) (hzIcc k) (sub_pos.1 hdk).le))
          (hr_pos k))
        (fun k hdk hdle ↦ by
          have hzk_Icc : z k ∈ Icc b₀ (b₀ + δ_R) := by
            rw [hbk k] at hdk hdle; exact ⟨by linarith, by linarith⟩
          have hz_out := hout_Icc (z k) ⟨hzk_Icc.1, by linarith [hzk_Icc.2]⟩
          have hv := invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2
            hdisj (hθ_win k) (hzIcc k) hz_out
          have hs := invDefStrain_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1
            hB2 hdisj (hθ_win k) (hzIcc k) hz_out
          have hc := hcub_R (z k) hzk_Icc
          rw [hb0_val] at hc
          rw [hb₀k_val k, hv, hs, hbk k]
          exact hc)
      exact hres.congr fun k ↦ by simp only [sub_pos, abs_neg, C_str]

/-- **Condition (B) along translated equilibrium sequences**: if `g_k = T(θ_k) + r_k u_k` is an
admissible competitor sequence satisfying `crackSet h ⊆ crackSet (g_k)` with `r_k → 0`,
`θ_k → 0` inside `(-δ/2, δ/2)^N`, `‖u_k‖ = 1`, `u_k → w` in `C^1([0, lam])`, and `w' = 0` on
`brokenSet hlam h`, then `w(y_c) = 0` at every crack face `y_c ∈ crackFaces hlam h`. -/
theorem crackFace_limit_zero_multi {ε : ℝ} (hε : 0 < ε) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) (heq : IsEquilibrium ε W_star hlam h)
    (hnd : HasNondegenerateCracks hlam h) {N : ℕ} {q r s t : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hqt_eq : ∀ i, q i = r i - δ ∧ t i = s i + δ)
    (horder : ∀ i, 0 < q i ∧ q i < r i ∧ r i < s i ∧ s i < t i ∧ t i < lam)
    (hB_sub : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h ∧ Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hB_half : ∀ i, 0 < q i - δ / 2 ∧ t i + δ / 2 < lam ∧
      Icc (q i - δ / 2) (r i) ⊆ brokenSet hlam h ∧ Icc (s i) (t i + δ / 2) ⊆ brokenSet hlam h)
    (hG_sub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hcr : ∀ i, r i ∈ crackFaces hlam h ∧ s i ∈ crackFaces hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : ℕ → Fin N → ℝ} (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hθ_in : ∀ k i, θ k i ∈ Ioo (-δ / 2) (δ / 2))
    {g u : ℕ → BarH2 lam} {r_seq : ℕ → ℝ} {w : BarH2 lam}
    (hr_pos : ∀ k, 0 < r_seq k) (hr_lim : Tendsto r_seq atTop (𝓝 0))
    (hu_norm : ∀ k, ‖u k‖ = 1)
    (hg_eq : ∀ k, g k = multiTranslationFamily hlam h hh q r s t
      (fun i ↦ (horder i).1.le) (fun i ↦ (horder i).2.1) (fun i ↦ (horder i).2.2.1)
      (fun i ↦ (horder i).2.2.2.1) (fun i ↦ (horder i).2.2.2.2.le)
      (fun i ↦ (hB_sub i).1) (fun i ↦ (hB_sub i).2) hdisj (θ k) + r_seq k • u k)
    (hg_cr : ∀ k, crackSet hlam h ⊆ crackSet hlam (g k))
    (hval_unif : TendstoUniformlyOn (fun k ↦ invDefVal hlam (u k)) (invDefVal hlam w)
      atTop (Icc 0 lam))
    (hstr_unif : TendstoUniformlyOn (fun k ↦ invDefStrain hlam (u k)) (invDefStrain hlam w)
      atTop (Icc 0 lam))
    (hw_A : ∀ y ∈ brokenSet hlam h, invDefStrain hlam w y = 0) :
    ∀ y_c ∈ crackFaces hlam h, invDefVal hlam w y_c = 0 := by
  classical
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (horder i).1.le
  have hqr : ∀ i, q i < r i := fun i ↦ (horder i).2.1
  have hrs : ∀ i, r i < s i := fun i ↦ (horder i).2.2.1
  have hst : ∀ i, s i < t i := fun i ↦ (horder i).2.2.2.1
  have htl : ∀ i, t i ≤ lam := fun i ↦ (horder i).2.2.2.2.le
  have hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h := fun i ↦ (hB_sub i).1
  have hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h := fun i ↦ (hB_sub i).2
  let T := multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
  have hθ_win : ∀ k i, θ k i ∈ Ioo (q i - r i) (t i - s i) := fun k i ↦
    ⟨by linarith [(hθ_in k i).1, (hqt_eq i).1], by linarith [(hθ_in k i).2, (hqt_eq i).2]⟩
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  have hstr_bd : ∀ k y, |invDefStrain hlam (u k) y| ≤ C_str := fun k y ↦ by
    have h1 := norm_invDefStrain_le hlam (u k) y; rw [hu_norm k, mul_one] at h1
    exact Real.norm_eq_abs _ ▸ h1
  intro y_c hy_c
  let x_c : ℝ := invDefVal hlam h y_c
  obtain ⟨a₀, b₀, haIcc, hbIcc, habSub, haMin, hbMax, haEnd, hbEnd⟩ :=
    broken_component_endpoints hlam h (crackFaces_subset_brokenSet hlam h hy_c)
  have hconst_ab : ∀ z ∈ Icc a₀ b₀, invDefVal hlam h z = x_c := fun z hz ↦ by
    have hzIcc : z ∈ Icc 0 lam := brokenSet_subset_Icc hlam h (habSub hz)
    have hycIcc : y_c ∈ Icc 0 lam :=
      ((mem_brokenSet_iff hlam h y_c).1 (crackFaces_subset_brokenSet hlam h hy_c)).1
    have hftc := integral_invDefStrain_eq_sub hlam h hzIcc hycIcc
    have hint0 : ∫ t in z..y_c, invDefStrain hlam h t = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ by
        have ht_ab : t ∈ Icc a₀ b₀ := by
          rcases le_total z y_c with hle | hle
          · rw [uIcc_of_le hle] at ht; exact ⟨hz.1.trans ht.1, ht.2.trans hbIcc.1⟩
          · rw [uIcc_of_ge hle] at ht; exact ⟨haIcc.2.trans ht.1, ht.2.trans hz.2⟩
        exact ((mem_brokenSet_iff hlam h t).1 (habSub ht_ab)).2,
        intervalIntegral.integral_zero]
    dsimp [x_c]; linarith
  have ha0_val : invDefVal hlam h a₀ = x_c := hconst_ab a₀ (left_mem_Icc.2 (haIcc.2.trans hbIcc.1))
  have hb0_val : invDefVal hlam h b₀ = x_c :=
    hconst_ab b₀ (right_mem_Icc.2 (haIcc.2.trans hbIcc.1))
  have hx_cr : x_c ∈ crackSet hlam h :=
    (mem_crackSet_iff hlam h x_c).2 ⟨y_c, crackFaces_subset_brokenSet hlam h hy_c, rfl⟩
  have hz_ex : ∀ k, ∃ z ∈ brokenSet hlam (g k), invDefVal hlam (g k) z = x_c :=
    fun k ↦ (mem_crackSet_iff hlam (g k) x_c).1 (hg_cr k hx_cr)
  choose z hzB hzVal using hz_ex
  have hzIcc : ∀ k, z k ∈ Icc 0 lam := fun k ↦ ((mem_brokenSet_iff hlam _ _).1 (hzB k)).1
  have hzStr : ∀ k, invDefStrain hlam (g k) (z k) = 0 :=
    fun k ↦ ((mem_brokenSet_iff hlam _ _).1 (hzB k)).2
  have ha_dich : ∀ m : Fin N, a₀ = s m ∨ a₀ ∉ Icc (q m) (t m) := fun m ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨hne, hm_Icc⟩ := hnot
    rcases le_or_gt a₀ (r m) with h1 | h1
    · have hsub_q : Icc (q m - δ / 2) y_c ⊆ brokenSet hlam h := fun z hz ↦ by
        rcases le_or_gt z a₀ with hle | hgt
        · exact (hB_half m).2.2.1 ⟨hz.1, hle.trans h1⟩
        · exact habSub ⟨hgt.le, hz.2.trans hbIcc.1⟩
      have hqm_in : q m - δ / 2 ∈ Icc 0 y_c :=
        ⟨(hB_half m).1.le, by linarith [hm_Icc.1, haIcc.2]⟩
      linarith [haMin (q m - δ / 2) hqm_in hsub_q, hm_Icc.1]
    · rcases lt_or_ge a₀ (s m) with h2 | h2
      · exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h)
          (habSub (left_mem_Icc.2 (haIcc.2.trans hbIcc.1))) (hG_sub m ⟨h1, h2⟩)
      · have hlt : s m < a₀ := lt_of_le_of_ne h2 hne.symm
        have hsub_s : Icc (s m) y_c ⊆ brokenSet hlam h := fun z hz ↦ by
          rcases le_or_gt z a₀ with hle | hgt
          · exact (hB_half m).2.2.2 ⟨hz.1, by linarith [hle, hm_Icc.2]⟩
          · exact habSub ⟨hgt.le, hz.2.trans hbIcc.1⟩
        have hsm_in : s m ∈ Icc 0 y_c := ⟨(horder m).1.le.trans ((hqr m).trans (hrs m)).le,
          hlt.le.trans haIcc.2⟩
        linarith [haMin (s m) hsm_in hsub_s]
  have hb_dich : ∀ m : Fin N, b₀ = r m ∨ b₀ ∉ Icc (q m) (t m) := fun m ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨hne, hm_Icc⟩ := hnot
    rcases le_or_gt (s m) b₀ with h1 | h1
    · have hsub_t : Icc y_c (t m + δ / 2) ⊆ brokenSet hlam h := fun z hz ↦ by
        rcases le_or_gt z b₀ with hle | hgt
        · exact habSub ⟨haIcc.2.trans hz.1, hle⟩
        · exact (hB_half m).2.2.2 ⟨h1.trans hgt.le, hz.2⟩
      have htm_in : t m + δ / 2 ∈ Icc y_c lam :=
        ⟨by linarith [hm_Icc.2, hbIcc.1], (hB_half m).2.1.le⟩
      linarith [hbMax (t m + δ / 2) htm_in hsub_t, hm_Icc.2]
    · rcases lt_or_ge (r m) b₀ with h2 | h2
      · exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h)
          (habSub (right_mem_Icc.2 (haIcc.2.trans hbIcc.1))) (hG_sub m ⟨h2, h1⟩)
      · have hlt : b₀ < r m := lt_of_le_of_ne h2 hne
        have hsub_r : Icc y_c (r m) ⊆ brokenSet hlam h := fun z hz ↦ by
          rcases le_or_gt z b₀ with hle | hgt
          · exact habSub ⟨haIcc.2.trans hz.1, hle⟩
          · exact (hB_half m).2.2.1 ⟨by linarith [hm_Icc.1, hgt], hz.2⟩
        have hrm_in : r m ∈ Icc y_c lam := ⟨hlt.le.trans' hbIcc.1,
          ((hrs m).trans (hst m)).le.trans (htl m)⟩
        linarith [hbMax (r m) hrm_in hsub_r]
  have hs_uniq : ∀ i₁ i₂ : Fin N, a₀ = s i₁ → a₀ = s i₂ → i₁ = i₂ := fun i₁ i₂ h1 h2 ↦ by
    by_contra hne
    have hs_in₁ : a₀ ∈ Icc (q i₁) (t i₁) := h1 ▸ ⟨((hqr i₁).trans (hrs i₁)).le, (hst i₁).le⟩
    have hs_in₂ : a₀ ∈ Icc (q i₂) (t i₂) := h2 ▸ ⟨((hqr i₂).trans (hrs i₂)).le, (hst i₂).le⟩
    exact disjoint_left.1 (hdisj hne) hs_in₁ hs_in₂
  have hr_uniq : ∀ j₁ j₂ : Fin N, b₀ = r j₁ → b₀ = r j₂ → j₁ = j₂ := fun j₁ j₂ h1 h2 ↦ by
    by_contra hne
    have hr_in₁ : b₀ ∈ Icc (q j₁) (t j₁) := h1 ▸ ⟨(hqr j₁).le, ((hrs j₁).trans (hst j₁)).le⟩
    have hr_in₂ : b₀ ∈ Icc (q j₂) (t j₂) := h2 ▸ ⟨(hqr j₂).le, ((hrs j₂).trans (hst j₂)).le⟩
    exact disjoint_left.1 (hdisj hne) hr_in₁ hr_in₂
  have ha_si_b : ∀ i, a₀ = s i → t i + δ / 2 ≤ b₀ := fun i hi ↦ by
    rcases le_or_gt y_c (t i + δ / 2) with hle | hlt
    · have hsub_t : Icc y_c (t i + δ / 2) ⊆ brokenSet hlam h := fun z hz ↦
        (hB_half i).2.2.2 ⟨by linarith [hi, haIcc.2, hz.1], hz.2⟩
      exact hbMax (t i + δ / 2) ⟨hle, (hB_half i).2.1.le⟩ hsub_t
    · exact hlt.le.trans hbIcc.1
  have hb_rj_a : ∀ j, b₀ = r j → a₀ ≤ q j - δ / 2 := fun j hj ↦ by
    rcases le_or_gt (q j - δ / 2) y_c with hle | hlt
    · have hsub_q : Icc (q j - δ / 2) y_c ⊆ brokenSet hlam h := fun z hz ↦
        (hB_half j).2.2.1 ⟨hz.1, by linarith [hj, hbIcc.1, hz.2]⟩
      exact haMin (q j - δ / 2) ⟨(hB_half j).1.le, hle⟩ hsub_q
    · exact haIcc.2.trans hlt.le
  let a₀_k : ℕ → ℝ := fun k ↦ if hex : ∃ i, a₀ = s i then a₀ + θ k hex.choose else a₀
  let b₀_k : ℕ → ℝ := fun k ↦ if hex : ∃ j, b₀ = r j then b₀ + θ k hex.choose else b₀
  have ha₀k_Icc : ∀ k, a₀_k k ∈ Icc 0 lam := fun k ↦ by
    dsimp [a₀_k]; split_ifs with hex
    · exact ⟨by linarith [hex.choose_spec, (horder hex.choose).1, (hqr hex.choose),
            (hrs hex.choose), (hqt_eq hex.choose).1, (hθ_in k hex.choose).1],
        by linarith [hex.choose_spec, (horder hex.choose).2.2.2.2, (hqt_eq hex.choose).2,
            (hθ_in k hex.choose).2]⟩
    · exact ⟨haIcc.1, (haIcc.2.trans hbIcc.1).trans hbIcc.2⟩
  have hb₀k_Icc : ∀ k, b₀_k k ∈ Icc 0 lam := fun k ↦ by
    dsimp [b₀_k]; split_ifs with hex
    · exact ⟨by linarith [hex.choose_spec, (horder hex.choose).1, (hqt_eq hex.choose).1,
          (hθ_in k hex.choose).1],
        by linarith [hex.choose_spec, (horder hex.choose).2.2.2.2, hrs hex.choose,
          hst hex.choose, (hqt_eq hex.choose).2, (hθ_in k hex.choose).2]⟩
    · exact ⟨haIcc.1.trans (haIcc.2.trans hbIcc.1), hbIcc.2⟩
  have ha₀k_le : ∀ k, a₀_k k ≤ b₀_k k := fun k ↦ by
    dsimp [a₀_k, b₀_k]
    by_cases ha : ∃ i, a₀ = s i <;> by_cases hb : ∃ j, b₀ = r j
    · rw [dite_eq_left ha, dite_eq_left hb]
      have hi := ha.choose_spec; have hj := hb.choose_spec
      have hti : t ha.choose + δ / 2 ≤ b₀ := ha_si_b ha.choose hi
      linarith [(hθ_in k ha.choose).2, (hθ_in k hb.choose).1,
        (hqt_eq ha.choose).2, (hqt_eq hb.choose).1]
    · rw [dite_eq_left ha, dite_eq_right hb]
      have hi := ha.choose_spec
      have hti : t ha.choose + δ / 2 ≤ b₀ := ha_si_b ha.choose hi
      linarith [(hθ_in k ha.choose).2, (hqt_eq ha.choose).2]
    · rw [dite_eq_right ha, dite_eq_left hb]
      have hj := hb.choose_spec
      have hqj : a₀ ≤ q hb.choose - δ / 2 := hb_rj_a hb.choose hj
      linarith [(hθ_in k hb.choose).1, (hqt_eq hb.choose).1]
    · rw [dite_eq_right ha, dite_eq_right hb]
      exact haIcc.2.trans hbIcc.1
  have hab_k_prop : ∀ k, ∀ z ∈ Icc (a₀_k k) (b₀_k k),
      invDefVal hlam (T (θ k)) z = x_c := fun k z hz ↦ by
    have hzIcc' : z ∈ Icc 0 lam := ⟨(ha₀k_Icc k).1.trans hz.1, hz.2.trans (hb₀k_Icc k).2⟩
    by_cases hex : ∃ m, z ∈ Ioo (q m) (t m)
    · obtain ⟨m, hm'⟩ := hex
      have hcases : a₀ = s m ∨ b₀ = r m := by
        by_contra hnot; push Not at hnot
        have ha_not_in : a₀_k k ∉ Icc (q m) (t m) := by
          dsimp [a₀_k]; split_ifs with ha
          · have him : ha.choose ≠ m := fun heq ↦ hnot.1 (heq ▸ ha.choose_spec)
            intro hmem
            have ha_in_i : a₀ + θ k ha.choose ∈ Icc (q ha.choose) (t ha.choose) := by
              have hsp := ha.choose_spec
              exact ⟨by linarith [(hθ_in k ha.choose).1, (hqt_eq ha.choose).1, hrs ha.choose],
                by linarith [(hθ_in k ha.choose).2, (hqt_eq ha.choose).2]⟩
            exact disjoint_left.1 (hdisj him) ha_in_i hmem
          · exact (ha_dich m).resolve_left hnot.1
        have hb_not_in : b₀_k k ∉ Icc (q m) (t m) := by
          dsimp [b₀_k]; split_ifs with hb
          · have hjm : hb.choose ≠ m := fun heq ↦ hnot.2 (heq ▸ hb.choose_spec)
            intro hmem
            have hb_in_j : b₀ + θ k hb.choose ∈ Icc (q hb.choose) (t hb.choose) := by
              have hsp := hb.choose_spec
              exact ⟨by linarith [(hθ_in k hb.choose).1, (hqt_eq hb.choose).1],
                by linarith [(hθ_in k hb.choose).2, (hqt_eq hb.choose).2, hrs hb.choose]⟩
            exact disjoint_left.1 (hdisj hjm) hb_in_j hmem
          · exact (hb_dich m).resolve_left hnot.2
        have ha_lt_q : a₀_k k < q m := lt_of_not_ge fun hge ↦
          ha_not_in ⟨hge, hm'.2.le.trans' hz.1⟩
        have ht_lt_b : t m < b₀_k k := lt_of_not_ge fun hge ↦
          hb_not_in ⟨hm'.1.le.trans hz.2, hge⟩
        have ha_lt_r : a₀ < r m := by
          dsimp [a₀_k] at ha_lt_q; split_ifs at ha_lt_q with ha
          · linarith [(hθ_in k ha.choose).1, (hqt_eq m).1]
          · exact ha_lt_q.trans (hqr m)
        have hs_lt_b : s m < b₀ := by
          dsimp [b₀_k] at ht_lt_b; split_ifs at ht_lt_b with hb
          · linarith [(hθ_in k hb.choose).2, (hqt_eq m).2]
          · exact (hst m).trans ht_lt_b
        have hmid_B : (r m + s m) / 2 ∈ brokenSet hlam h :=
          habSub ⟨by linarith [ha_lt_r, hrs m], by linarith [hs_lt_b, hrs m]⟩
        have hmid_G : (r m + s m) / 2 ∈ goodSet hlam h :=
          hG_sub m ⟨by linarith [hrs m], by linarith [hrs m]⟩
        exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h) hmid_B hmid_G
      rcases hcases with has | hbr
      · have hm_lt : s m + θ k m ≤ z := by
          have hex_a : ∃ i, a₀ = s i := ⟨m, has⟩
          have hchoose : hex_a.choose = m := hs_uniq _ _ hex_a.choose_spec has
          have h1 : a₀_k k = s m + θ k m := by
            dsimp [a₀_k]; rw [dite_eq_left hex_a, hchoose, has]
          linarith [hz.1]
        rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          (hθ_win k) m (Ioo_subset_Icc_self hm'), translationFun_def,
          ite_eq_right hm'.1.not_ge, ite_eq_right (by linarith [hm_lt, hrs m])]
        rcases eq_or_lt_of_le hm_lt with heq_s | hgt_s
        · rw [← heq_s, ite_eq_left le_rfl, add_sub_cancel_right, ← has, ha0_val]
        · rw [ite_eq_right hgt_s.not_ge, ite_eq_left hm'.2.le, ← has, ha0_val]
      · have hm_le : z ≤ r m + θ k m := by
          have hex_b : ∃ j, b₀ = r j := ⟨m, hbr⟩
          have hchoose : hex_b.choose = m := hr_uniq _ _ hex_b.choose_spec hbr
          have h1 : b₀_k k = r m + θ k m := by
            dsimp [b₀_k]; rw [dite_eq_left hex_b, hchoose, hbr]
          linarith [hz.2]
        rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          (hθ_win k) m (Ioo_subset_Icc_self hm'), translationFun_def,
          ite_eq_right hm'.1.not_ge, ite_eq_left hm_le, ← hbr, hb0_val]
    · push Not at hex
      have hz_ab : z ∈ Icc a₀ b₀ := by
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          dsimp [a₀_k] at hz; split_ifs at hz with ha
          · exact hex ha.choose ⟨by linarith [hz.1, ha.choose_spec, (hqt_eq ha.choose).1,
                (hθ_in k ha.choose).1, hrs ha.choose],
              by linarith [hlt, ha.choose_spec, hst ha.choose]⟩
          · exact hlt.not_ge hz.1
        · by_contra hlt; push Not at hlt
          dsimp [b₀_k] at hz; split_ifs at hz with hb
          · exact hex hb.choose ⟨by linarith [hlt, hb.choose_spec, hqr hb.choose],
              by linarith [hz.2, hb.choose_spec, (hqt_eq hb.choose).2,
                (hθ_in k hb.choose).2, hrs hb.choose]⟩
          · exact hlt.not_ge hz.2
      rw [invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
        (hθ_win k) hzIcc' hex]
      exact hconst_ab z hz_ab
  have hL_lim := crackFace_limit_left_tail hε hWs hlam hh hm hnd hδ hqt_eq
    hq0 (fun i ↦ (horder i).1) hqr hrs hst htl (fun i ↦ (horder i).2.2.2.2) hB1 hB2 hG_sub
    hcr hdisj hθ_in hr_pos hr_lim hu_norm hg_eq hzIcc hzStr hzVal haIcc hbIcc habSub haMin haEnd
    ha0_val ha_dich a₀_k (fun _ ↦ rfl) ha₀k_Icc
    (fun k ↦ hab_k_prop k (a₀_k k) (left_mem_Icc.2 (ha₀k_le k)))
  have hR_lim := crackFace_limit_right_tail hε hWs hlam hh hm hnd hδ hqt_eq
    hq0 (fun i ↦ (horder i).1) hqr hrs hst htl (fun i ↦ (horder i).2.2.2.2) hB1 hB2 hG_sub
    hcr hdisj hθ_in hr_pos hr_lim hu_norm hg_eq hzIcc hzStr hzVal haIcc hbIcc habSub hbMax hbEnd
    hb0_val hb_dich b₀_k (fun _ ↦ rfl) hb₀k_Icc
    (fun k ↦ hab_k_prop k (b₀_k k) (right_mem_Icc.2 (ha₀k_le k)))
  have ha₀k_tend : Tendsto (fun k ↦ |a₀_k k - a₀|) atTop (𝓝 0) := by
    dsimp [a₀_k]; split_ifs with hex
    · have hθ_i := (continuous_apply hex.choose).tendsto 0 |>.comp hθ_lim
      simpa only [add_sub_cancel_left, Function.comp_def, Pi.zero_apply, abs_zero] using hθ_i.abs
    · simpa only [sub_self, abs_zero] using tendsto_const_nhds
  have hb₀k_tend : Tendsto (fun k ↦ |b₀_k k - b₀|) atTop (𝓝 0) := by
    dsimp [b₀_k]; split_ifs with hex
    · have hθ_j := (continuous_apply hex.choose).tendsto 0 |>.comp hθ_lim
      simpa only [add_sub_cancel_left, Function.comp_def, Pi.zero_apply, abs_zero] using hθ_j.abs
    · simpa only [sub_self, abs_zero] using tendsto_const_nhds
  have hlim_yc : Tendsto (fun k ↦ invDefVal hlam (u k) y_c) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    rw [Metric.tendstoUniformlyOn_iff] at hstr_unif
    have hev_str : ∀ᶠ k in atTop, ∀ t ∈ Icc a₀ b₀,
        |invDefStrain hlam (u k) t| ≤ η / (4 * (lam + 1)) := by
      filter_upwards [hstr_unif (η / (4 * (lam + 1))) (div_pos hη (by positivity))] with k hk t ht
      have ht_B := habSub ht
      have hd := hk t (brokenSet_subset_Icc hlam h ht_B)
      rw [hw_A t ht_B, Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
    have hev_a : ∀ᶠ k in atTop, C_str * |a₀_k k - a₀| < η / 4 :=
      (by simpa using ha₀k_tend.const_mul C_str :
        Tendsto (fun k ↦ C_str * |a₀_k k - a₀|) atTop (𝓝 0)).eventually
          (Iio_mem_nhds (by positivity))
    have hev_b : ∀ᶠ k in atTop, C_str * |b₀_k k - b₀| < η / 4 :=
      (by simpa using hb₀k_tend.const_mul C_str :
        Tendsto (fun k ↦ C_str * |b₀_k k - b₀|) atTop (𝓝 0)).eventually
          (Iio_mem_nhds (by positivity))
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hev_str.and (hev_a.and (hev_b.and
      ((hL_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 4))).and
       (hR_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 4)))))))
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hk_str, hk_a, hk_b, hk_L, hk_R⟩ := hK k hk
    have hstep_bd : ∀ x ∈ Icc 0 lam, ∀ y ∈ Icc 0 lam,
        |invDefVal hlam (u k) y - invDefVal hlam (u k) x| ≤ C_str * |y - x| := fun x hx y hy ↦ by
      have hftc := integral_invDefStrain_eq_sub hlam (u k) hx hy
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
        (f := invDefStrain hlam (u k)) (C := C_str) fun t _ ↦ Real.norm_eq_abs _ ▸ hstr_bd k t
      rwa [hftc, Real.norm_eq_abs] at hnorm
    have hosc : ∀ y₁ ∈ Icc a₀ b₀, ∀ y₂ ∈ Icc a₀ b₀,
        |invDefVal hlam (u k) y₁ - invDefVal hlam (u k) y₂| ≤ η / 4 := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hy₁Icc := brokenSet_subset_Icc hlam h (habSub hy₁)
      have hy₂Icc := brokenSet_subset_Icc hlam h (habSub hy₂)
      have hftc := integral_invDefStrain_eq_sub hlam (u k) hy₂Icc hy₁Icc
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₂) (b := y₁)
        (f := invDefStrain hlam (u k)) (C := η / (4 * (lam + 1))) fun t ht ↦ by
          have ht_ab : t ∈ Icc a₀ b₀ := by
            rcases le_total y₂ y₁ with hle | hle
            · rw [uIoc_of_le hle] at ht; exact ⟨hy₂.1.trans ht.1.le, ht.2.trans hy₁.2⟩
            · rw [uIoc_of_ge hle] at ht; exact ⟨hy₁.1.trans ht.1.le, ht.2.trans hy₂.2⟩
          exact Real.norm_eq_abs _ ▸ hk_str t ht_ab
      rw [hftc, Real.norm_eq_abs] at hnorm
      have hdiff_le : |y₁ - y₂| ≤ lam := by
        rw [abs_sub_le_iff]; constructor <;> linarith [hy₁Icc.1, hy₁Icc.2, hy₂Icc.1, hy₂Icc.2]
      calc |invDefVal hlam (u k) y₁ - invDefVal hlam (u k) y₂|
          ≤ (η / (4 * (lam + 1))) * |y₁ - y₂| := hnorm
        _ ≤ (η / (4 * (lam + 1))) * lam := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ ≤ η / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have hyc_ab : y_c ∈ Icc a₀ b₀ := ⟨haIcc.2, hbIcc.1⟩
    have ha0_ab : a₀ ∈ Icc a₀ b₀ := left_mem_Icc.2 (haIcc.2.trans hbIcc.1)
    have hb0_ab : b₀ ∈ Icc a₀ b₀ := right_mem_Icc.2 (haIcc.2.trans hbIcc.1)
    have ha0_Icc : a₀ ∈ Icc 0 lam := brokenSet_subset_Icc hlam h (habSub ha0_ab)
    have hb0_Icc : b₀ ∈ Icc 0 lam := brokenSet_subset_Icc hlam h (habSub hb0_ab)
    rw [Real.dist_eq, sub_zero]
    rcases lt_or_ge (z k) (a₀_k k) with hlt | hge
    · have hstep1 := hstep_bd (z k) (hzIcc k) (a₀_k k) (ha₀k_Icc k)
      have hstep2 := hstep_bd a₀ ha0_Icc (a₀_k k) (ha₀k_Icc k)
      rw [abs_of_pos (sub_pos.2 hlt)] at hstep1
      rw [abs_sub_comm (invDefVal hlam (u k) (a₀_k k))] at hstep2
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc] at hk_L
      have h1 := abs_sub_le (invDefVal hlam (u k) y_c) (invDefVal hlam (u k) a₀) 0
      have h2 := abs_sub_le (invDefVal hlam (u k) a₀) (invDefVal hlam (u k) (a₀_k k)) 0
      have h3 := abs_sub_le (invDefVal hlam (u k) (a₀_k k)) (invDefVal hlam (u k) (z k)) 0
      simp only [sub_zero] at h1 h2 h3
      linarith [hosc y_c hyc_ab a₀ ha0_ab]
    · rcases lt_or_ge (b₀_k k) (z k) with hgt | hle
      · have hstep1 := hstep_bd (b₀_k k) (hb₀k_Icc k) (z k) (hzIcc k)
        have hstep2 := hstep_bd b₀ hb0_Icc (b₀_k k) (hb₀k_Icc k)
        rw [abs_of_pos (sub_pos.2 hgt)] at hstep1
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hgt hc] at hk_R
        have h1 := abs_sub_le (invDefVal hlam (u k) y_c) (invDefVal hlam (u k) b₀) 0
        have h2 := abs_sub_le (invDefVal hlam (u k) b₀) (invDefVal hlam (u k) (b₀_k k)) 0
        have h3 := abs_sub_le (invDefVal hlam (u k) (b₀_k k)) (invDefVal hlam (u k) (z k)) 0
        simp only [sub_zero] at h1 h2 h3
        rw [abs_sub_comm (invDefVal hlam (u k) (b₀_k k))] at h3
        rw [abs_sub_comm (invDefVal hlam (u k) b₀)] at h2
        linarith [hosc y_c hyc_ab b₀ hb0_ab]
      · have hzk_ab_k : z k ∈ Icc (a₀_k k) (b₀_k k) := ⟨hge, hle⟩
        have hzk0 : invDefVal hlam (u k) (z k) = 0 := by
          have hv := hzVal k
          rw [hg_eq k, invDefVal_add, invDefVal_smul, hab_k_prop k (z k) hzk_ab_k] at hv
          exact (mul_eq_zero.1 (by linarith)).resolve_left (hr_pos k).ne'
        rcases lt_or_ge (z k) a₀ with hz_a | ha_z
        · have hstep := hstep_bd (z k) (hzIcc k) a₀ ha0_Icc
          rw [hzk0, sub_zero, abs_of_pos (sub_pos.2 hz_a)] at hstep
          have hle_ak : a₀ - z k ≤ |a₀_k k - a₀| := by
            rw [abs_sub_comm]; exact (by linarith : a₀ - z k ≤ a₀ - a₀_k k).trans (le_abs_self _)
          have hmul : C_str * (a₀ - z k) ≤ C_str * |a₀_k k - a₀| :=
            mul_le_mul_of_nonneg_left hle_ak (norm_nonneg _)
          have h1 := abs_sub_le (invDefVal hlam (u k) y_c) (invDefVal hlam (u k) a₀) 0
          simp only [sub_zero] at h1
          linarith [hosc y_c hyc_ab a₀ ha0_ab]
        · rcases lt_or_ge b₀ (z k) with hb_z | hz_b
          · have hstep := hstep_bd b₀ hb0_Icc (z k) (hzIcc k)
            rw [hzk0, zero_sub, abs_neg, abs_of_pos (sub_pos.2 hb_z)] at hstep
            have hle_bk : z k - b₀ ≤ |b₀_k k - b₀| :=
              (by linarith : z k - b₀ ≤ b₀_k k - b₀).trans (le_abs_self _)
            have hmul : C_str * (z k - b₀) ≤ C_str * |b₀_k k - b₀| :=
              mul_le_mul_of_nonneg_left hle_bk (norm_nonneg _)
            have h1 := abs_sub_le (invDefVal hlam (u k) y_c) (invDefVal hlam (u k) b₀) 0
            simp only [sub_zero] at h1
            linarith [hosc y_c hyc_ab b₀ hb0_ab]
          · have h1 := hosc y_c hyc_ab (z k) ⟨ha_z, hz_b⟩
            rw [hzk0, sub_zero] at h1; linarith
  exact tendsto_nhds_unique
    (hval_unif.tendsto_at
      ((mem_brokenSet_iff hlam h y_c).1 (crackFaces_subset_brokenSet hlam h hy_c)).1) hlim_yc

end MultiTranslationCrackLimit

end Papers.arxiv_2512_04479

end
