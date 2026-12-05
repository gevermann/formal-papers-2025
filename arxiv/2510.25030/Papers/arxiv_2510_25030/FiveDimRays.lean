module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.PrimitiveRatios

/-! # `n = 5` Ray Extremality, Primitivity, and Non-Primitivity of AF Ratios

This module establishes the extremal-ray and primitive-generator properties of `BR(𝕃_5^+)` from
Section 1 of *Bounded ratios for Lorentzian matrices* (`arXiv:2510.25030v3`):

- **Extremality of the `40` rays**: each ray in `fortyRaysFive` (`30` nondegenerate triangular
  ratios and `10` nondegenerate pentagonal ratios) does not lie in the pointed cone of the
  remaining `39` rays (`fortyRaysFive_extremal`).
- **Primitivity classification on `𝕃_5^+`**: the primitive bounded ratios on `𝕃_5^+` are precisely
  the `40` elements of `fortyRaysFive` (`isPrimitiveRatio_posLorentzian_five_iff`).
- **Alexandrov--Fenchel ratios are not primitive or extremal**: for distinct `i, j : Fin 5`,
  `afRatio i j` is neither primitive nor extremal in `BR(𝕃_5^+)`
  (`not_isPrimitiveRatio_afRatio_five`, `not_extremal_afRatio_five`).

## Main declarations

- `pentFivePair_diag_apply`, `fortyRaysFive_extremal`, `isPrimitiveRatio_posLorentzian_five_iff`,
  `not_isPrimitiveRatio_afRatio_five`, `not_extremal_afRatio_five`

## Source correspondence

- Section 1, Theorem A discussion (`arXiv:2510.25030v3`, lines 228–231, 331–337, 352):
  `fortyRaysFive_extremal`, `isPrimitiveRatio_posLorentzian_five_iff`,
  `not_isPrimitiveRatio_afRatio_five`, `not_extremal_afRatio_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset

/-! ### Dimension `n = 5`: Ray Extremality, Primitivity, and AF Non-Primitivity -/

lemma pentFivePair_diag_apply (l m u : Fin 5) :
    pentFivePair l m (UpperIndex.ofPair u u) = if u = l ∨ u = m then 1 else 0 := by
  simp [pentFivePair_apply]

private lemma pentFivePair_offDiag_self {l m : Fin 5} (hlm : l ≠ m) :
    pentFivePair l m (UpperIndex.ofPair l m) = 1 := by
  by_cases hlt : l ≤ m
  · simp [pentFivePair_apply, UpperIndex.ofPair_of_le hlt, hlm]
  · simp [pentFivePair_apply, UpperIndex.ofPair_of_gt (lt_of_not_ge hlt), hlm.symm]

private lemma triangularRatio_le_zero_of_ne {n : ℕ} {a b d u v : Fin n}
    (hne_ab : UpperIndex.ofPair u v ≠ UpperIndex.ofPair a b)
    (hne_dd : UpperIndex.ofPair u v ≠ UpperIndex.ofPair d d) :
    triangularRatio a b d (UpperIndex.ofPair u v) ≤ 0 := by
  have h1 : (if UpperIndex.ofPair u v = UpperIndex.ofPair a b then (1 : ℝ) else 0) = 0 := by
    simp only [hne_ab, ↓reduceIte]
  have h2 : (if UpperIndex.ofPair u v = UpperIndex.ofPair d d then (1 : ℝ) else 0) = 0 := by
    simp only [hne_dd, ↓reduceIte]
  simp only [triangularRatio_def, Pi.sub_apply, Pi.add_apply, basisVec_apply, h1, h2]
  split_ifs <;> norm_num

/-- Each of the `40` rays in `fortyRaysFive` generates an extremal ray of `BR(𝕃_5^+)`:
no ray lies in the pointed cone of the remaining `39` rays. -/
theorem fortyRaysFive_extremal {r : UpperIndex 5 → ℝ} (hr : r ∈ fortyRaysFive) :
    r ∉ PointedCone.hull ℝ ((fortyRaysFive.erase r : Finset (UpperIndex 5 → ℝ)) :
      Set (UpperIndex 5 → ℝ)) := by
  classical
  intro hr_hull
  rw [PointedCone.mem_hull_set] at hr_hull
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := hr_hull
  have hc_sum0 : ∑ g ∈ c.support, c g • g = r := by
    simpa [Finsupp.sum] using hc_sum
  have hc_sum' : ∑ g ∈ fortyRaysFive.erase r, c g • g = r := by
    conv_rhs => rw [← hc_sum0]
    symm
    refine Finset.sum_subset (fun g hg ↦ Finset.mem_coe.mp (hc_supp hg)) fun g _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
  have hg_diag_nn : ∀ g ∈ fortyRaysFive, ∀ u : Fin 5, 0 ≤ g (UpperIndex.ofPair u u) := by
    intro g hg u
    rw [mem_fortyRaysFive_iff] at hg
    rcases hg with ⟨a, b, d, hab, had, hbd, rfl⟩ |
        ⟨a, b, d, l, m, hab, had, hal, ham, hbd, hbl, hbm, hdl, hdm, hlm, rfl⟩
    · rw [triangularRatio_diag_apply hab had hbd (u := u)]
      split_ifs <;> norm_num
    · rw [pentagonalRatio_eq_pentFivePair hab had hal ham hbd hbl hbm hdl hdm hlm,
        pentFivePair_diag_apply l m u]
      split_ifs <;> norm_num
  rw [mem_fortyRaysFive_iff] at hr
  rcases hr with ⟨i, j, k, hij, hik, hjk, rfl⟩ |
      ⟨i, j, k, l, m, hij, hik, hil, him, hjk, hjl, hjm, hkl, hkm, hlm, rfl⟩
  · have hg_other : ∀ g ∈ fortyRaysFive.erase (triangularRatio i j k),
        c g * g (UpperIndex.ofPair i j) = 0 := fun g hg ↦ by
      have hmem := Finset.mem_erase.mp hg
      by_cases hcg : c g = 0
      · rw [hcg, zero_mul]
      · have hzero_u : ∀ u : Fin 5, u ≠ k → g (UpperIndex.ofPair u u) = 0 := fun u hu ↦ by
          have hd_eval := congrFun hc_sum' (UpperIndex.ofPair u u)
          have hdiag_lhs :
              (∑ x ∈ fortyRaysFive.erase (triangularRatio i j k),
                c x • x) (UpperIndex.ofPair u u) =
              ∑ x ∈ fortyRaysFive.erase (triangularRatio i j k),
                c x * x (UpperIndex.ofPair u u) := by
            simp [Finset.sum_apply, smul_eq_mul]
          rw [hdiag_lhs, triangularRatio_diag_apply hij hik hjk (u := u)] at hd_eval
          simp only [hu, ↓reduceIte] at hd_eval
          have hnn : ∀ x ∈ fortyRaysFive.erase (triangularRatio i j k),
              0 ≤ c x * x (UpperIndex.ofPair u u) := fun x hx ↦
            mul_nonneg (hc_nn x) (hg_diag_nn x (Finset.erase_subset _ _ hx) u)
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hd_eval g hg
          exact (mul_eq_zero.mp hterm).resolve_left hcg
        obtain htri | hpent := (mem_fortyRaysFive_iff g).mp hmem.2
        · obtain ⟨a, b, d, hab, had, hbd, hg_eq⟩ := htri
          have hdk : d = k := by
            by_contra hne
            have h1 := hzero_u d hne
            rw [hg_eq, triangularRatio_diag_apply hab had hbd (u := d)] at h1
            simp only [↓reduceIte] at h1
            norm_num at h1
          subst hdk
          have hne_pair : ({a, b} : Finset (Fin 5)) ≠ {i, j} := fun hp ↦ hmem.1 <| by
            rw [hg_eq]
            exact triangularRatio_eq_of_pair_eq hp
          rw [hg_eq, triangularRatio_offDiag_ofPair hik hjk]
          simp [hne_pair]
        · obtain ⟨a, b, d, l', m', hab, had, hal, ham, hbd, hbl, hbm, hdl, hdm, hlm, hg_eq⟩ := hpent
          exfalso
          have hsub : ({l', m'} : Finset (Fin 5)) ⊆ {k} := by
            intro u hu
            rw [Finset.mem_singleton]
            by_contra hne
            have h1 := hzero_u u hne
            rw [hg_eq, pentagonalRatio_eq_pentFivePair hab had hal ham hbd hbl hbm hdl hdm hlm,
              pentFivePair_diag_apply l' m' u] at h1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            simp [hu] at h1
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hlm, Finset.card_singleton] at hcard
          omega
    have heval := congrFun hc_sum' (UpperIndex.ofPair i j)
    have hsum_eval :
        (∑ g ∈ fortyRaysFive.erase (triangularRatio i j k),
          c g • g) (UpperIndex.ofPair i j) =
        ∑ g ∈ fortyRaysFive.erase (triangularRatio i j k),
          c g * g (UpperIndex.ofPair i j) := by
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum_eval, Finset.sum_eq_zero hg_other,
      triangularRatio_offDiag_ofPair hik hjk] at heval
    simp at heval
  · have hg_other : ∀ g ∈ fortyRaysFive.erase (pentagonalRatio i j k l m),
        c g * g (UpperIndex.ofPair l m) ≤ 0 := fun g hg ↦ by
      have hmem := Finset.mem_erase.mp hg
      by_cases hcg : c g = 0
      · rw [hcg, zero_mul]
      · have hzero_u : ∀ u : Fin 5, u ≠ l → u ≠ m → g (UpperIndex.ofPair u u) = 0 :=
            fun u hul hum ↦ by
          have hd_eval := congrFun hc_sum' (UpperIndex.ofPair u u)
          have hdiag_lhs :
              (∑ x ∈ fortyRaysFive.erase (pentagonalRatio i j k l m),
                c x • x) (UpperIndex.ofPair u u) =
              ∑ x ∈ fortyRaysFive.erase (pentagonalRatio i j k l m),
                c x * x (UpperIndex.ofPair u u) := by
            simp [Finset.sum_apply, smul_eq_mul]
          have hp_u : pentagonalRatio i j k l m (UpperIndex.ofPair u u) = 0 := by
            rw [pentagonalRatio_eq_pentFivePair hij hik hil him hjk hjl hjm hkl hkm hlm,
              pentFivePair_diag_apply l m u]
            simp only [hul, hum, or_self, ↓reduceIte]
          rw [hdiag_lhs, hp_u] at hd_eval
          have hnn : ∀ x ∈ fortyRaysFive.erase (pentagonalRatio i j k l m),
              0 ≤ c x * x (UpperIndex.ofPair u u) := fun x hx ↦
            mul_nonneg (hc_nn x) (hg_diag_nn x (Finset.erase_subset _ _ hx) u)
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hd_eval g hg
          exact (mul_eq_zero.mp hterm).resolve_left hcg
        obtain htri | hpent := (mem_fortyRaysFive_iff g).mp hmem.2
        · obtain ⟨a, b, d, hab, had, hbd, hg_eq⟩ := htri
          have hd_in : d = l ∨ d = m := by
            by_contra hno
            rw [not_or] at hno
            have h1 := hzero_u d hno.1 hno.2
            rw [hg_eq, triangularRatio_diag_apply hab had hbd (u := d)] at h1
            simp only [↓reduceIte] at h1
            norm_num at h1
          have hne_ab : UpperIndex.ofPair l m ≠ UpperIndex.ofPair a b := fun h ↦ by
            rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
            rcases hd_in with rfl | rfl <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact had h1.symm
            · exact hbd h1.symm
            · exact hbd h2.symm
            · exact had h2.symm
          have hne_dd : UpperIndex.ofPair l m ≠ UpperIndex.ofPair d d := fun h ↦ by
            rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hlm (h1.trans h2.symm)
          have hle : g (UpperIndex.ofPair l m) ≤ 0 := by
            rw [hg_eq]
            exact triangularRatio_le_zero_of_ne hne_ab hne_dd
          exact mul_nonpos_of_nonneg_of_nonpos (hc_nn g) hle
        · obtain ⟨a, b, d, l', m', hab, had, hal, ham, hbd, hbl, hbm, hdl, hdm, hlm', hg_eq⟩ :=
            hpent
          exfalso
          have hsub : ({l', m'} : Finset (Fin 5)) ⊆ {l, m} := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            by_contra hno
            rw [not_or] at hno
            have h1 := hzero_u u hno.1 hno.2
            rw [hg_eq, pentagonalRatio_eq_pentFivePair hab had hal ham hbd hbl hbm hdl hdm hlm',
              pentFivePair_diag_apply l' m' u] at h1
            simp [hu] at h1
          have heq_set : ({l', m'} : Finset (Fin 5)) = {l, m} :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_pair hlm, Finset.card_pair hlm'])
          have heq_pair : pentFivePair l' m' = pentFivePair l m := by
            rw [pair_eq_pair_iff] at heq_set
            rcases heq_set with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, pentFivePair_comm]
          apply hmem.1
          rw [hg_eq,
            pentagonalRatio_eq_pentFivePair hab had hal ham hbd hbl hbm hdl hdm hlm',
            heq_pair,
            ← pentagonalRatio_eq_pentFivePair hij hik hil him hjk hjl hjm hkl hkm hlm]
    have heval := congrFun hc_sum' (UpperIndex.ofPair l m)
    have hsum_eval :
        (∑ g ∈ fortyRaysFive.erase (pentagonalRatio i j k l m),
          c g • g) (UpperIndex.ofPair l m) =
        ∑ g ∈ fortyRaysFive.erase (pentagonalRatio i j k l m),
          c g * g (UpperIndex.ofPair l m) := by
      simp [Finset.sum_apply, smul_eq_mul]
    have hp_lm : pentagonalRatio i j k l m (UpperIndex.ofPair l m) = 1 := by
      rw [pentagonalRatio_eq_pentFivePair hij hik hil him hjk hjl hjm hkl hkm hlm,
        pentFivePair_offDiag_self hlm]
    rw [hsum_eval, hp_lm] at heval
    have hsum_le :
        (∑ g ∈ fortyRaysFive.erase (pentagonalRatio i j k l m),
          c g * g (UpperIndex.ofPair l m)) ≤ 0 :=
      Finset.sum_nonpos hg_other
    linarith

private lemma fortyRay_mem_integral_ne_zero {r : UpperIndex 5 → ℝ} (hr : r ∈ fortyRaysFive) :
    r ∈ boundedRatios (posLorentzianSet 5) ∧ IsIntegralRatio r ∧ r ≠ 0 := by
  rcases (mem_fortyRaysFive_iff r).mp hr with ⟨i, j, k, hij, hik, hjk, rfl⟩ |
      ⟨i, j, k, l, m, hij, hik, hil, him, hjk, hjl, hjm, hkl, hkm, hlm, rfl⟩
  · refine ⟨triangularRatio_mem_boundedRatios i j k, isIntegralRatio_triangularRatio i j k, ?_⟩
    intro h0
    have hk := congrFun h0 (UpperIndex.ofPair k k)
    rw [triangularRatio_diag_apply hij hik hjk (u := k), Pi.zero_apply] at hk
    simp only [↓reduceIte] at hk
    norm_num at hk
  · refine ⟨pentagonalRatio_mem_boundedRatios i j k l m, ?_, ?_⟩
    · rw [pentagonalRatio_eq_pentFivePair hij hik hil him hjk hjl hjm hkl hkm hlm]
      intro e
      rw [pentFivePair_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
    · intro h0
      have hl := congrFun h0 (UpperIndex.ofPair l l)
      rw [pentagonalRatio_eq_pentFivePair hij hik hil him hjk hjl hjm hkl hkm hlm,
        pentFivePair_diag_apply l m l, Pi.zero_apply] at hl
      simp at hl

private lemma exists_diag_eq_one_of_mem_fortyRaysFive {r : UpperIndex 5 → ℝ}
    (hr : r ∈ fortyRaysFive) : ∃ u : Fin 5, r (UpperIndex.ofPair u u) = 1 := by
  rcases (mem_fortyRaysFive_iff r).mp hr with
      ⟨i, j, k₀, hij, hik, hjk, rfl⟩ |
      ⟨i, j, k₀, l, m, hij, hik, hil, him, hjk, hjl, hjm, hkl, hkm, hlm, rfl⟩
  · refine ⟨k₀, ?_⟩
    rw [triangularRatio_diag_apply hij hik hjk]
    simp
  · refine ⟨l, ?_⟩
    rw [pentagonalRatio_eq_pentFivePair hij hik hil him hjk hjl hjm hkl hkm hlm,
      pentFivePair_diag_apply l m l]
    simp

/-- The primitive bounded ratios on `𝕃_5^+` are precisely the `40` rays in `fortyRaysFive`
(`30` triangular ratios and `10` pentagonal ratios). -/
theorem isPrimitiveRatio_posLorentzian_five_iff (α : UpperIndex 5 → ℝ) :
    IsPrimitiveRatio (posLorentzianSet 5) α ↔ α ∈ fortyRaysFive := by
  classical
  rw [isPrimitiveRatio_iff]
  constructor
  · rintro ⟨hα, hInt, hne, hext, hprim⟩
    have hα_hull : α ∈ PointedCone.hull ℝ (fortyRaysFive : Set (UpperIndex 5 → ℝ)) := by
      rw [← SetLike.mem_coe, ← boundedRatios_posLorentzian_five_eq_forty_rays]
      exact hα
    rw [PointedCone.mem_hull_set] at hα_hull
    obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := hα_hull
    have hc_sum' : ∑ g ∈ c.support, c g • g = α := by
      simpa [Finsupp.sum] using hc_sum
    have hsupp_ne : c.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      rw [← hc_sum', hempty, Finset.sum_empty]
    obtain ⟨g, hg_supp⟩ := hsupp_ne
    have hcg_pos : 0 < c g :=
      lt_of_le_of_ne (hc_nn g) (Ne.symm (Finsupp.mem_support_iff.mp hg_supp))
    have hg_forty : g ∈ fortyRaysFive := Finset.mem_coe.mp (hc_supp hg_supp)
    obtain ⟨hg_mem, hg_int, hg_ne⟩ := fortyRay_mem_integral_ne_zero hg_forty
    let β : UpperIndex 5 → ℝ := c g • g
    let γ : UpperIndex 5 → ℝ := ∑ x ∈ c.support.erase g, c x • x
    have hβ_mem : β ∈ boundedRatios (posLorentzianSet 5) :=
      (boundedRatiosCone (posLorentzianSet 5) (posLorentzianSet_pos 5)).smul_mem
        (le_of_lt hcg_pos) hg_mem
    have hγ_mem : γ ∈ boundedRatios (posLorentzianSet 5) :=
      Submodule.sum_mem (boundedRatiosCone (posLorentzianSet 5) (posLorentzianSet_pos 5))
        fun x hx ↦
          (boundedRatiosCone (posLorentzianSet 5) (posLorentzianSet_pos 5)).smul_mem
            (hc_nn x) (fortyRay_mem_integral_ne_zero
              (Finset.mem_coe.mp (hc_supp (Finset.erase_subset _ _ hx)))).1
    have hsplit : α = β + γ := by
      rw [← hc_sum', ← Finset.add_sum_erase c.support (fun x ↦ c x • x) hg_supp]
    obtain ⟨k, hk_nn, hk_eq⟩ := hext β γ hβ_mem hγ_mem hsplit
    have hk_pos : 0 < k := lt_of_le_of_ne hk_nn fun hk0 ↦ hg_ne <| by
      have h0 : c g • g = 0 := by rw [← hk0, zero_smul] at hk_eq; exact hk_eq
      have h1 := congrArg ((c g)⁻¹ • ·) h0
      rw [smul_zero, smul_smul, inv_mul_cancel₀ (ne_of_gt hcg_pos), one_smul] at h1
      exact h1
    let t : ℝ := c g / k
    have ht_pos : 0 < t := div_pos hcg_pos hk_pos
    have hα_eq : α = t • g := by
      calc α = k⁻¹ • (k • α) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
        _ = k⁻¹ • (c g • g) := by rw [← hk_eq]
        _ = t • g := by rw [smul_smul, ← div_eq_inv_mul]
    obtain ⟨u, hu⟩ := exists_diag_eq_one_of_mem_fortyRaysFive hg_forty
    have ht_val : t = α (UpperIndex.ofPair u u) := by
      have hev := congrFun hα_eq (UpperIndex.ofPair u u)
      rw [Pi.smul_apply, smul_eq_mul, hu, mul_one] at hev
      exact hev.symm
    obtain ⟨z, hz⟩ := hInt (UpperIndex.ofPair u u)
    have hz_pos : 0 < z := by
      exact_mod_cast (show (0 : ℝ) < (z : ℝ) by linarith [ht_val, hz, ht_pos])
    let q : ℕ := z.toNat
    have hq_pos : 1 ≤ q := by omega
    have hq_eq : (q : ℝ) = t := by
      have hnat : (q : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hz_pos)
      rw [hnat, ← hz, ← ht_val]
    have hα_nat : α = (q : ℝ) • g := by rw [hq_eq, hα_eq]
    have hq_one : q = 1 := hprim q g hq_pos hg_int hα_nat
    rw [hα_nat, hq_one, Nat.cast_one, one_smul]
    exact hg_forty
  · intro hr
    obtain ⟨hmem, hInt, hne⟩ := fortyRay_mem_integral_ne_zero hr
    refine ⟨hmem, hInt, hne, ?_, ?_⟩
    · intro β γ hβ hγ hr_eq
      have hβ_hull : β ∈ PointedCone.hull ℝ (fortyRaysFive : Set (UpperIndex 5 → ℝ)) := by
        rw [← SetLike.mem_coe, ← boundedRatios_posLorentzian_five_eq_forty_rays]
        exact hβ
      have hγ_hull : γ ∈ PointedCone.hull ℝ (fortyRaysFive : Set (UpperIndex 5 → ℝ)) := by
        rw [← SetLike.mem_coe, ← boundedRatios_posLorentzian_five_eq_forty_rays]
        exact hγ
      rw [PointedCone.mem_hull_set] at hβ_hull hγ_hull
      obtain ⟨a, ha_supp, ha_nn, ha_sum⟩ := hβ_hull
      obtain ⟨b, hb_supp, hb_nn, hb_sum⟩ := hγ_hull
      have hβ_eq : ∑ x ∈ fortyRaysFive, a x • x = β := by
        rw [← ha_sum, Finsupp.sum]
        symm
        refine Finset.sum_subset (fun x hx ↦ Finset.mem_coe.mp (ha_supp hx))
          fun x _ hnot ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
      have hγ_eq : ∑ x ∈ fortyRaysFive, b x • x = γ := by
        rw [← hb_sum, Finsupp.sum]
        symm
        refine Finset.sum_subset (fun x hx ↦ Finset.mem_coe.mp (hb_supp hx))
          fun x _ hnot ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
      have hadd_sum : ∑ x ∈ fortyRaysFive, (a x + b x) • x = α := by
        simp_rw [add_smul, Finset.sum_add_distrib, hβ_eq, hγ_eq, hr_eq]
      let t : ℝ := a α + b α
      have hsplit : α = t • α + ∑ x ∈ fortyRaysFive.erase α, (a x + b x) • x := by
        conv_lhs =>
          rw [← hadd_sum, ← Finset.add_sum_erase fortyRaysFive (fun x ↦ (a x + b x) • x) hr]
      let sg : (UpperIndex 5 → ℝ) → ℝ := fun v ↦ ∑ i : Fin 5, v (UpperIndex.ofPair i i)
      have hsg_add : ∀ u v, sg (u + v) = sg u + sg v := fun u v ↦ by
        simp only [sg, Pi.add_apply, Finset.sum_add_distrib]
      have hsg_smul : ∀ (c : ℝ) u, sg (c • u) = c * sg u := fun c u ↦ by
        simp only [sg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have hsg_sum :
          ∀ (s : Finset (UpperIndex 5 → ℝ)) (f : (UpperIndex 5 → ℝ) → UpperIndex 5 → ℝ),
            sg (∑ x ∈ s, f x) = ∑ x ∈ s, sg (f x) := fun s f ↦ by
        simp only [sg, Finset.sum_apply]
        exact Finset.sum_comm
      have hsg_pos : ∀ x ∈ fortyRaysFive, 0 < sg x := fun x hx ↦ by
        obtain ⟨hx_mem, _, hx_ne⟩ := fortyRay_mem_integral_ne_zero hx
        exact diag_sum_pos_of_mem_boundedRatios_ne_zero hx_mem hx_ne
      rcases lt_trichotomy t 1 with ht_lt | ht_eq | ht_gt
      · exfalso
        have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
        have hsum_er : (1 - t) • α = ∑ x ∈ fortyRaysFive.erase α, (a x + b x) • x := by
          ext e
          have he := congrFun hsplit e
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he ⊢
          linarith
        have hα_er : α = ∑ x ∈ fortyRaysFive.erase α, ((a x + b x) / (1 - t)) • x := by
          have hinv := congrArg ((1 - t)⁻¹ • ·) hsum_er
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt h1t_pos), one_smul, Finset.smul_sum] at hinv
          conv_lhs => rw [hinv]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [smul_smul, div_eq_inv_mul]
        have hsum_hull :
            (∑ x ∈ fortyRaysFive.erase α, ((a x + b x) / (1 - t)) • x) ∈
              PointedCone.hull ℝ
                ((fortyRaysFive.erase α : Finset (UpperIndex 5 → ℝ)) :
                  Set (UpperIndex 5 → ℝ)) := by
          refine Submodule.sum_mem _ fun x hx ↦ ?_
          have hnn : 0 ≤ (a x + b x) / (1 - t) :=
            div_nonneg (add_nonneg (ha_nn x) (hb_nn x)) (le_of_lt h1t_pos)
          exact Submodule.smul_mem _ (⟨_, hnn⟩ : Nonneg ℝ) (PointedCone.subset_hull hx)
        rw [← hα_er] at hsum_hull
        exact fortyRaysFive_extremal hr hsum_hull
      · have hsum_er : ∑ x ∈ fortyRaysFive.erase α, (a x + b x) * sg x = 0 := by
          have hs := congrArg sg hsplit
          rw [hsg_add, hsg_smul, hsg_sum] at hs
          have hterm : ∑ x ∈ fortyRaysFive.erase α, sg ((a x + b x) • x) =
              ∑ x ∈ fortyRaysFive.erase α, (a x + b x) * sg x :=
            Finset.sum_congr rfl fun x _ ↦ hsg_smul _ x
          rw [hterm, ht_eq, one_mul] at hs
          linarith
        have hterm_nn : ∀ x ∈ fortyRaysFive.erase α, 0 ≤ (a x + b x) * sg x := fun x hx ↦
          mul_nonneg (add_nonneg (ha_nn x) (hb_nn x))
            (le_of_lt (hsg_pos x (Finset.erase_subset _ _ hx)))
        have ha_er : ∀ x ∈ fortyRaysFive.erase α, a x = 0 := fun x hx ↦ by
          have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_er x hx
          have hsg_ne : sg x ≠ 0 := ne_of_gt (hsg_pos x (Finset.erase_subset _ _ hx))
          have hsum0 : a x + b x = 0 := (mul_eq_zero.mp hz).resolve_right hsg_ne
          linarith [ha_nn x, hb_nn x]
        refine ⟨a α, ha_nn α, ?_⟩
        rw [← hβ_eq, ← Finset.add_sum_erase fortyRaysFive (fun x ↦ a x • x) hr]
        have hz_sum : ∑ x ∈ fortyRaysFive.erase α, a x • x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by rw [ha_er x hx, zero_smul]
        rw [hz_sum, add_zero]
      · exfalso
        have hs := congrArg sg hsplit
        rw [hsg_add, hsg_smul, hsg_sum] at hs
        have hterm : ∑ x ∈ fortyRaysFive.erase α, sg ((a x + b x) • x) =
            ∑ x ∈ fortyRaysFive.erase α, (a x + b x) * sg x :=
          Finset.sum_congr rfl fun x _ ↦ hsg_smul _ x
        rw [hterm] at hs
        have hsum_nn : 0 ≤ ∑ x ∈ fortyRaysFive.erase α, (a x + b x) * sg x :=
          Finset.sum_nonneg fun x hx ↦
            mul_nonneg (add_nonneg (ha_nn x) (hb_nn x))
              (le_of_lt (hsg_pos x (Finset.erase_subset _ _ hx)))
        have hlt : sg α < t * sg α := lt_mul_of_one_lt_left (hsg_pos α hr) ht_gt
        linarith
    · intro k β _ hβ_int heq
      obtain ⟨u, hu⟩ := exists_diag_eq_one_of_mem_fortyRaysFive hr
      obtain ⟨z, hz⟩ := hβ_int (UpperIndex.ofPair u u)
      have hev := congrFun heq (UpperIndex.ofPair u u)
      rw [hu, Pi.smul_apply, smul_eq_mul, hz] at hev
      have hmul : (k : ℤ) * z = 1 := by exact_mod_cast hev.symm
      have hdvd : k ∣ 1 := Int.natCast_dvd.mp ⟨z, hmul.symm⟩
      exact Nat.eq_one_of_dvd_one hdvd

/-- For distinct `i, j : Fin 5`, the Alexandrov--Fenchel ratio `α^{ij}` is bounded on `𝕃_5^+`
but is not primitive on `𝕃_5^+`. -/
theorem not_isPrimitiveRatio_afRatio_five {i j : Fin 5} (hij : i ≠ j) :
    ¬ IsPrimitiveRatio (posLorentzianSet 5) (afRatio i j) := by
  rw [isPrimitiveRatio_posLorentzian_five_iff, mem_fortyRaysFive_iff]
  have haf : afRatio i j (UpperIndex.ofPair i j) = -2 := by
    have hne1 : UpperIndex.ofPair i j ≠ UpperIndex.ofPair i i := fun h ↦ by
      rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hij h2.symm
    have hne2 : UpperIndex.ofPair i j ≠ UpperIndex.ofPair j j := fun h ↦ by
      rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hij h1
    simp only [afRatio_def, basisVec_apply, Pi.sub_apply, Pi.add_apply, nsmul_eq_mul,
      Nat.cast_ofNat, hne1, hne2, ↓reduceIte]
    norm_num
  rintro (⟨a, b, c, hab, hac, _, heq⟩ |
      ⟨a, b, c, l, m, hab, hac, hal, ham, hbc, hbl, hbm, hcl, hcm, hlm, heq⟩)
  · have hval := congrFun heq (UpperIndex.ofPair i j)
    have hne_ac_bc : UpperIndex.ofPair a c ≠ UpperIndex.ofPair b c := fun h ↦ by
      rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
      rcases h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hab h'
      · exact hac h'
    have htri_ge : (-1 : ℝ) ≤ triangularRatio a b c (UpperIndex.ofPair i j) := by
      simp only [triangularRatio_def, Pi.sub_apply, Pi.add_apply, basisVec_apply]
      by_cases hac_eq : UpperIndex.ofPair i j = UpperIndex.ofPair a c
      · have hbc_ne : UpperIndex.ofPair i j ≠ UpperIndex.ofPair b c := fun h ↦
          hne_ac_bc (hac_eq.symm.trans h)
        simp only [hbc_ne, ↓reduceIte]
        simp only [hac_eq, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [hac_eq, ↓reduceIte]
        split_ifs <;> norm_num
    linarith
  · have hval := congrFun heq (UpperIndex.ofPair i j)
    rw [haf, pentagonalRatio_eq_pentFivePair hab hac hal ham hbc hbl hbm hcl hcm hlm,
      pentFivePair_apply] at hval
    split_ifs at hval <;> norm_num at hval

/-- For distinct `i, j : Fin 5`, the Alexandrov--Fenchel ratio `α^{ij}` is not extremal in
`BR(𝕃_5^+)` (`arXiv:2510.25030v3`, Section 1). -/
theorem not_extremal_afRatio_five {i j : Fin 5} (hij : i ≠ j) :
    ¬ (∀ α β : UpperIndex 5 → ℝ,
      α ∈ boundedRatios (posLorentzianSet 5) → β ∈ boundedRatios (posLorentzianSet 5) →
      afRatio i j = α + β → ∃ c : ℝ, 0 ≤ c ∧ α = c • afRatio i j) := by
  intro hext
  have hex_k : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by
    have hcard : ({i, j} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  obtain ⟨c, _, hc⟩ := hext (triangularRatio j k i) (triangularRatio i k j)
    (triangularRatio_mem_boundedRatios j k i) (triangularRatio_mem_boundedRatios i k j)
    (afRatio_eq_triangularRatio_add i j k)
  have h1 := congrFun hc (UpperIndex.ofPair i i)
  have h2 := congrFun hc (UpperIndex.ofPair j j)
  rw [Pi.smul_apply, smul_eq_mul,
    triangularRatio_diag_apply hkj.symm hij.symm hki (u := i)] at h1
  simp only [↓reduceIte] at h1
  rw [Pi.smul_apply, smul_eq_mul,
    triangularRatio_diag_apply hkj.symm hij.symm hki (u := j)] at h2
  simp only [hij.symm, ↓reduceIte] at h2
  have haf_ii : afRatio i j (UpperIndex.ofPair i i) = 1 := by
    have hne1 : UpperIndex.ofPair i i ≠ UpperIndex.ofPair j j := fun h ↦ by
      rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
      rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> exact hij h'
    have hne2 : UpperIndex.ofPair i i ≠ UpperIndex.ofPair i j := fun h ↦ by
      rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
      rcases h with ⟨h', h''⟩ | ⟨h', h''⟩
      · exact hij (h'.symm.trans h'')
      · exact hij (h''.symm.trans h')
    rw [afRatio_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      basisVec_apply, basisVec_apply, basisVec_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
    norm_num
  have haf_jj : afRatio i j (UpperIndex.ofPair j j) = 1 := by
    have hne1 : UpperIndex.ofPair j j ≠ UpperIndex.ofPair i i := fun h ↦ by
      rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
      rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> exact hij h'.symm
    have hne2 : UpperIndex.ofPair j j ≠ UpperIndex.ofPair i j := fun h ↦ by
      rw [ofPair_eq_ofPair_iff, pair_eq_pair_iff] at h
      rcases h with ⟨h', _⟩ | ⟨_, h''⟩
      · exact hij h'.symm
      · exact hij h''.symm
    rw [afRatio_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      basisVec_apply, basisVec_apply, basisVec_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
    norm_num
  rw [haf_ii, mul_one] at h1
  rw [haf_jj, mul_one] at h2
  linarith

end Papers.arxiv_2510_25030
