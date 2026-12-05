module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.MaximalSolutionIBVP
public import Papers.arxiv_2507_21227.MaximalSolutionIBVP2

/-!
# C² Regularity Upgrade Under Corner Compatibility and Appendix B Erratum

Sharp `C^2` equivalence for the free-endpoint rod IBVP (`\label{IBVP}`) under the corner
compatibility `K(0, 0) = K(0, 1) = 0`, together with the explicit Appendix B counterexample
at `K ≡ 1` and its `C^1` characteristic repair, formalized from Simão Correia, José Natário, and
Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».isC2SolutionIBVP_of_isSolutionIBVP`: `C^2` regularity upgrade for
  `IsSolutionIBVP` when `K ∈ C^1` and `K(0, 0) = K(0, 1) = 0`.
- `Papers.«arxiv-2507.21227».exists_isMaximal_isC2SolutionIBVP_of_corner_zero`: maximal `C^2`
  solution of `\eqref{IBVP}` under corner compatibility.
- `Papers.«arxiv-2507.21227».not_exists_isC2SolutionIBVP_const_one`: Appendix B erratum
  counterexample showing no `C^2` solution exists for `K ≡ 1`.
- `Papers.«arxiv-2507.21227».exists_isSolutionIBVP_const_one`: repaired `C^1` maximal
  characteristic solution for `K ≡ 1`.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`, lines 851–1044): Theorem `\ref{GWPBA}`
  and corner compatibility.

## Formalization notes

- Appendix B Theorem `\ref{GWPBA}` (`Expanding_rod.tex:855-857`) claims globally `C^2` solutions
  to `\eqref{IBVP}` on `[0, T) × [0, 1]` for smooth `K`, which fails unless
  `K(0, 0) = K(0, 1) = 0` (`not_exists_isC2SolutionIBVP_const_one`). Maximal existence and the
  blow-up alternative hold unconditionally in `C^1` characteristic form (`MaximalSolutionIBVP.lean`)
  and upgrade to `C^2` under `K(0, 0) = K(0, 1) = 0` (`isC2SolutionIBVP_of_isSolutionIBVP`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

private theorem glueTime_self_eqOn (τ₀ τ₁ : ℝ) (u : ℝ × ℝ → ℝ) :
    Set.EqOn (glueTime τ₀ u u) u (compactStrip 0 τ₁) := by
  intro p hp
  rcases le_or_gt p.1 τ₀ with h | h
  · exact glueTime_left u u h
  · exact glueTime_right u u (fun _ _ ↦ rfl) h.le (mem_compactStrip_iff.mp hp).2

/-- Any `C^1` characteristic solution of `\eqref{IBVP}` with `C^1` curvature `K` satisfying the
corner compatibility `K(0, 0) = 0 ∧ K(0, 1) = 0` is a global `C^2` classical solution on
`[0, T) × [0, 1]`. -/
theorem isC2SolutionIBVP_of_isSolutionIBVP {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip) (hcorner : K (0, 0) = 0 ∧ K (0, 1) = 0)
    {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ} (hu : IsSolutionIBVP K T u) : IsC2SolutionIBVP K T u := by
  have hup : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn
  have hJT := uniqueDiffOn_timeInterval hu.pos_T
  have hc2_compact : ∀ {τ₁ : ℝ}, 0 < τ₁ → τ₁ ∈ timeInterval T →
      ContDiffOn ℝ 2 u (compactStrip 0 τ₁) ∧ SatisfiesWavePDEOn (Set.Icc 0 τ₁) K u := by
    intro τ₁ hτ₁ hτ₁_T
    let N : ℕ := Nat.floor (3 * τ₁) + 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hN_gt : 3 * τ₁ < N := by
      have := Nat.lt_floor_add_one (3 * τ₁); simpa [N] using this
    let δ : ℝ := τ₁ / N
    have hδ_pos : 0 < δ := div_pos hτ₁ hN_pos
    have hδ_small : δ < 1 / 2 := by
      dsimp [δ]; rw [div_lt_iff₀ hN_pos]; linarith
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * δ
    have ht0 : t 0 = 0 := by simp [t]
    have htN : t N = τ₁ := by dsimp [t, δ]; field_simp [hN_pos.ne']
    have ht_lt : ∀ k : ℕ, t k < t (k + 1) := fun k ↦ by dsimp [t]; push_cast; linarith
    have ht_step : ∀ k : ℕ, t (k + 1) - t k < 1 / 2 := fun k ↦ by
      have heq : t (k + 1) - t k = δ := by dsimp [t]; push_cast; ring
      rwa [heq]
    have hstep_ind : ∀ k : ℕ, 1 ≤ k → k ≤ N →
        ContDiffOn ℝ 2 u (compactStrip 0 (t k)) ∧
          SatisfiesWavePDEOn (Set.Icc 0 (t k)) K u := by
      intro k hk1 hkN; induction k with
      | zero => omega
      | succ k ih =>
        have htk_T : t (k + 1) ∈ timeInterval T := Icc_subset_timeInterval hτ₁_T
          ⟨by dsimp [t]; positivity, by
            rw [← htN]; dsimp [t]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN)
              hδ_pos.le⟩
        have hsub_ab : Set.Icc (t k) (t (k + 1)) ⊆ timeInterval T := fun s hs ↦
          Icc_subset_timeInterval htk_T ⟨(by dsimp [t]; positivity : 0 ≤ t k).trans hs.1, hs.2⟩
        have hu_ab : ContDiffOn ℝ 1 u (compactStrip (t k) (t (k + 1))) := by
          rw [compactStrip_def]; exact hup.mono (Set.prod_mono hsub_ab Subset.rfl)
        have hKab : ContDiffOn ℝ 1 K (compactStrip (t k) (t (k + 1))) :=
          hK.mono fun p hp ↦ mem_nonnegHalfPlaneStrip_iff.mpr
            ⟨(by dsimp [t]; positivity : 0 ≤ t k).trans (mem_compactStrip_iff.mp hp).1.1,
              (mem_compactStrip_iff.mp hp).2⟩
        have hw_ab := hu.wave.mono_Icc hJT hup (ht_lt k).le hsub_ab
        have hJab := uniqueDiffOn_Icc (ht_lt k)
        let f : ℝ → ℝ := fun y ↦ u (t k, y)
        let g : ℝ → ℝ := fun y ↦ partialTauOn (Set.Icc (t k) (t (k + 1))) u (t k, y)
        have hcompat_pair : CompatibleInitData .dirichlet f g ∧
            CompatSecondOrder .dirichlet f g K (t k) := by
          by_cases hk0 : k = 0
          · subst hk0; rw [ht0]
            have hz0 : ∀ y ∈ rodInterval, derivWithin (fun _ : ℝ ↦ (0 : ℝ)) rodInterval y = 0 :=
              fun y hy ↦ (hasDerivWithinAt_const y rodInterval (0 : ℝ)).derivWithin
                (uniqueDiffOn_rodInterval y hy)
            have hg_eq : ∀ y ∈ rodInterval, g y = 0 := fun y hy ↦ by
              dsimp [g]
              rw [partialTauOn_mono hJab hJT hsub_ab hup ⟨⟨le_rfl, (ht_lt 0).le⟩, hy⟩, ht0]
              exact hu.init_vel y hy
            have hg1 : ContDiffOn ℝ 1 g rodInterval :=
              (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ hg_eq y hy
            have hf2 : ContDiffOn ℝ 2 f rodInterval :=
              (contDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ by
                dsimp [f]; rw [ht0]; exact hu.init_pos y hy
            have hdf_eq : Set.EqOn (derivWithin f rodInterval) (fun _ ↦ 0) rodInterval :=
              fun y hy ↦ by
                have hf_y : f y = 0 := by dsimp [f]; rw [ht0]; exact hu.init_pos y hy
                have hf_congr : Set.EqOn f (fun _ ↦ (0 : ℝ)) rodInterval := fun z hz ↦ by
                  dsimp [f]; rw [ht0]; exact hu.init_pos z hz
                rw [derivWithin_congr hf_congr hf_y]
                exact hz0 y hy
            have hddf0 : derivWithin (derivWithin f rodInterval) rodInterval 0 = 0 := by
              rw [derivWithin_congr hdf_eq (hdf_eq zero_mem_rodInterval)]
              exact hz0 0 zero_mem_rodInterval
            have hddf1 : derivWithin (derivWithin f rodInterval) rodInterval 1 = 0 := by
              rw [derivWithin_congr hdf_eq (hdf_eq one_mem_rodInterval)]
              exact hz0 1 one_mem_rodInterval
            refine ⟨compatibleInitData_dirichlet_iff.mpr ⟨hf2, hg1,
              by dsimp [f]; rw [ht0]; exact hu.init_pos 0 zero_mem_rodInterval,
              by dsimp [f]; rw [ht0]; exact hu.init_pos 1 one_mem_rodInterval,
              hg_eq 0 zero_mem_rodInterval, hg_eq 1 one_mem_rodInterval⟩, ?_⟩
            rw [compatSecondOrder_dirichlet_iff, hddf0, hddf1, hcorner.1, hcorner.2, zero_mul,
              zero_mul]
            exact ⟨rfl, rfl⟩
          · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            obtain ⟨ih_c2, ih_pde⟩ := ih hk1' (Nat.le_of_succ_le hkN)
            have h0tk : 0 < t k := by dsimp [t]; exact mul_pos (Nat.cast_pos.mpr hk1') hδ_pos
            have hJ0k := uniqueDiffOn_Icc h0tk
            have hsub_0k : Set.Icc 0 (t k) ⊆ timeInterval T := fun s hs ↦
              Icc_subset_timeInterval htk_T ⟨hs.1, hs.2.trans (ht_lt k).le⟩
            obtain ⟨hi, hc2⟩ := compat_slice_of_c2 .dirichlet h0tk ih_c2 ih_pde
              (fun r hr ↦ ⟨hu.bdry_left r (hsub_0k hr), hu.bdry_right r (hsub_0k hr)⟩)
              (τ := t k) ⟨h0tk.le, le_rfl⟩
            have hgeq : ∀ y ∈ rodInterval,
                partialTauOn (Set.Icc 0 (t k)) u (t k, y) = g y := fun y hy ↦ by
              dsimp [g]
              rw [partialTauOn_mono hJ0k hJT hsub_0k hup ⟨⟨h0tk.le, le_rfl⟩, hy⟩,
                partialTauOn_mono hJab hJT hsub_ab hup ⟨⟨le_rfl, (ht_lt k).le⟩, hy⟩]
            have hg1 : ContDiffOn ℝ 1 g rodInterval :=
              ((compatibleInitData_dirichlet_iff.mp hi).2.1).congr fun y hy ↦ (hgeq y hy).symm
            refine ⟨compatibleInitData_dirichlet_iff.mpr
              ⟨(compatibleInitData_dirichlet_iff.mp hi).1,
                hg1, (compatibleInitData_dirichlet_iff.mp hi).2.2.1,
                (compatibleInitData_dirichlet_iff.mp hi).2.2.2.1,
                (hgeq 0 zero_mem_rodInterval).symm.trans
                  (compatibleInitData_dirichlet_iff.mp hi).2.2.2.2.1,
                (hgeq 1 one_mem_rodInterval).symm.trans
                  (compatibleInitData_dirichlet_iff.mp hi).2.2.2.2.2⟩, ?_⟩
            simpa [compatSecondOrder_dirichlet_iff] using
              (compatSecondOrder_dirichlet_iff.mp hc2)
        have hfix := isFixedPt_of_characteristicWave .dirichlet f g (ht_lt k) (ht_step k)
          hKab.continuousOn hu_ab hw_ab
          (fun τ hτ ↦ ⟨hu.bdry_left τ (hsub_ab hτ), hu.bdry_right τ (hsub_ab hτ)⟩)
          hcompat_pair.1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        let uC : C(compactStrip (t k) (t (k + 1)), ℝ) :=
          ⟨fun p ↦ u p.1, hu_ab.continuousOn.domRestrict⟩
        let z := mkCharTuple uC
          ⟨fun p ↦ nullPlusOn (Set.Icc (t k) (t (k + 1))) u p.1,
            (continuousOn_nullPlusOn_compactStrip (ht_lt k) hu_ab).domRestrict⟩
          ⟨fun p ↦ nullMinusOn (Set.Icc (t k) (t (k + 1))) u p.1,
            (continuousOn_nullMinusOn_compactStrip (ht_lt k) hu_ab).domRestrict⟩
        have hz_ext : Set.EqOn (stripExt (ht_lt k).le (z 0)) u
            (compactStrip (t k) (t (k + 1))) := fun p hp ↦ by
          rw [stripExt_eq_apply (ht_lt k).le _ hp]; dsimp [z]; rw [mkCharTuple_zero]; rfl
        have huc2_ab : ContDiffOn ℝ 2 u (compactStrip (t k) (t (k + 1))) :=
          (contDiffOn_two_of_isFixedPt .dirichlet f g (ht_lt k) (ht_step k) hKab.continuousOn
            hKab hcompat_pair.1 hcompat_pair.2 hfix).congr fun p hp ↦ (hz_ext hp).symm
        have hpde_ab : SatisfiesWavePDEOn (Set.Icc (t k) (t (k + 1))) K u := by
          have hpde_z := wavePDE_of_isFixedPt .dirichlet f g (ht_lt k) (ht_step k)
            hKab.continuousOn hKab hcompat_pair.1 hcompat_pair.2 hfix
          rw [satisfiesWavePDEOn_def]; intro p hp
          have hpm : p ∈ compactStrip (t k) (t (k + 1)) := mem_compactStrip_iff.mpr hp
          have hu2_abp : ContDiffOn ℝ 2 u (Set.Icc (t k) (t (k + 1)) ×ˢ rodInterval) := by
            rwa [← compactStrip_def]
          have htsq := partialTauSqOn_strip_eq hJab hJab Subset.rfl hu2_abp
            (fun q hq ↦ hz_ext (mem_compactStrip_iff.mpr hq)) hp
          have hlsq : partialLambdaSq (stripExt (ht_lt k).le (z 0)) p = partialLambdaSq u p := by
            have hcongr : Set.EqOn (partialLambda (stripExt (ht_lt k).le (z 0)))
                (partialLambda u) (Set.Icc (t k) (t (k + 1)) ×ˢ rodInterval) :=
              fun q hq ↦
                partialLambda_strip_eq (fun r hr ↦ hz_ext (mem_compactStrip_iff.mpr hr)) hq
            rw [partialLambdaSq_def, partialLambdaSq_def, partialLambda_def, partialLambda_def]
            exact derivWithin_congr (fun y hy ↦ hcongr ⟨hp.1, hy⟩) (hcongr hp)
          have hpt := (satisfiesWavePDEOn_def _ _ _).mp hpde_z p hp
          rw [htsq, hlsq, hz_ext hpm] at hpt; exact hpt
        by_cases hk0 : k = 0
        · subst hk0; rw [ht0] at huc2_ab hpde_ab; exact ⟨huc2_ab, hpde_ab⟩
        · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          obtain ⟨ih_c2, ih_pde⟩ := ih hk1' (Nat.le_of_succ_le hkN)
          have h0tk : 0 < t k := by dsimp [t]; exact mul_pos (Nat.cast_pos.mpr hk1') hδ_pos
          have hJ0k := uniqueDiffOn_Icc h0tk
          have hsub_0k : Set.Icc 0 (t k) ⊆ timeInterval T := fun s hs ↦
            Icc_subset_timeInterval htk_T ⟨hs.1, hs.2.trans (ht_lt k).le⟩
          obtain ⟨hg_c2, hg_pde, _, _⟩ := glue_c2_pde h0tk (ht_lt k) ih_c2 huc2_ab ih_pde hpde_ab
            (fun _ _ ↦ rfl) fun y hy ↦ by
              rw [partialTauOn_mono hJ0k hJT hsub_0k hup ⟨⟨h0tk.le, le_rfl⟩, hy⟩,
                partialTauOn_mono hJab hJT hsub_ab hup ⟨⟨le_rfl, (ht_lt k).le⟩, hy⟩]
          have hgs := glueTime_self_eqOn (t k) (t (k + 1)) u
          exact ⟨hg_c2.congr fun p hp ↦ (hgs hp).symm,
            (satisfiesWavePDEOn_def _ _ _).mpr fun p hp ↦ by
              have hpm : p ∈ compactStrip 0 (t (k + 1)) := mem_compactStrip_iff.mpr hp
              have hu2_u : ContDiffOn ℝ 2 u (Set.Icc 0 (t (k + 1)) ×ˢ rodInterval) := by
                rw [← compactStrip_def]; exact hg_c2.congr fun q hq ↦ (hgs hq).symm
              have hJ0k1 := uniqueDiffOn_Icc (h0tk.trans (ht_lt k))
              have hcongr_g : Set.EqOn (glueTime (t k) u u) u
                  (Set.Icc 0 (t (k + 1)) ×ˢ rodInterval) := fun q hq ↦
                hgs (mem_compactStrip_iff.mpr hq)
              have htsq := partialTauSqOn_strip_eq hJ0k1 hJ0k1 Subset.rfl hu2_u hcongr_g hp
              have hlsq : partialLambdaSq (glueTime (t k) u u) p = partialLambdaSq u p := by
                have hc : Set.EqOn (partialLambda (glueTime (t k) u u)) (partialLambda u)
                    (Set.Icc 0 (t (k + 1)) ×ˢ rodInterval) := fun q hq ↦
                  partialLambda_strip_eq hcongr_g hq
                rw [partialLambdaSq_def, partialLambdaSq_def, partialLambda_def,
                  partialLambda_def]
                exact derivWithin_congr (fun y hy ↦ hc ⟨hp.1, hy⟩) (hc hp)
              have hpt := (satisfiesWavePDEOn_def _ _ _).mp hg_pde p hp
              rw [htsq, hlsq, hgs hpm] at hpt; exact hpt⟩
    simpa [htN] using hstep_ind N (Nat.succ_pos _) le_rfl
  have hex_up : ∀ {p : ℝ × ℝ}, p ∈ stripDomain T →
      ∃ τ₁ : ℝ, 0 < τ₁ ∧ p.1 < τ₁ ∧ τ₁ ∈ timeInterval T := by
    intro p hp
    have hp0 := (mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hp).1).1
    rcases eq_or_ne T ⊤ with rfl | hne
    · exact ⟨p.1 + 1, by linarith, by linarith, by simp; linarith⟩
    · have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
      have hp_lt : p.1 < T.toReal := by
        have h := (mem_stripDomain_iff.mp hp).1
        rw [hTeq, timeInterval_ofReal] at h; exact h.2
      let τ₁ : ℝ := (p.1 + T.toReal) / 2
      refine ⟨τ₁, by dsimp [τ₁]; linarith [hp0, hp_lt], by dsimp [τ₁]; linarith, ?_⟩
      rw [hTeq, timeInterval_ofReal]
      exact ⟨by dsimp [τ₁]; linarith, by dsimp [τ₁]; linarith⟩
  have hu_c2 : ContDiffOn ℝ 2 u (stripDomain T) := by
    intro p hp
    have hp_m := mem_stripDomain_iff.mp hp
    obtain ⟨τ₁, hτ₁_pos, hpτ₁, hτ₁_T⟩ := hex_up hp
    exact ((hc2_compact hτ₁_pos hτ₁_T).1 p (mem_compactStrip_iff.mpr
      ⟨⟨(mem_timeInterval_iff.mp hp_m.1).1, hpτ₁.le⟩, hp_m.2⟩)).mono_of_mem_nhdsWithin
      (compactStrip_mem_nhdsWithin_stripDomain (T := T) hpτ₁)
  have hpde_T : SatisfiesWavePDEOn (timeInterval T) K u := by
    rw [satisfiesWavePDEOn_def]; intro p hp
    obtain ⟨τ₁, hτ₁_pos, hpτ₁, hτ₁_T⟩ := hex_up (mem_stripDomain_iff.mpr hp)
    obtain ⟨hc2_τ₁, hpde_τ₁⟩ := hc2_compact hτ₁_pos hτ₁_T
    have hsub := Icc_subset_timeInterval hτ₁_T
    have huc2_T : ContDiffOn ℝ 2 u (timeInterval T ×ˢ rodInterval) := by rwa [← stripDomain_def]
    have hpI : p ∈ Set.Icc 0 τ₁ ×ˢ rodInterval :=
      ⟨⟨(mem_timeInterval_iff.mp hp.1).1, hpτ₁.le⟩, hp.2⟩
    rw [← partialTauSqOn_strip_eq (uniqueDiffOn_Icc hτ₁_pos) hJT hsub huc2_T
      (fun _ _ ↦ rfl) hpI]
    exact (satisfiesWavePDEOn_def _ _ _).mp hpde_τ₁ p hpI
  exact ⟨hu.pos_T, hu_c2, hpde_T, hu.init_pos, hu.init_vel, hu.bdry_left, hu.bdry_right⟩

/-- Existence of a maximal `C^2` classical solution to `\eqref{IBVP}` whenever `K ∈ C^1` and
`K(0, 0) = K(0, 1) = 0`. -/
theorem exists_isMaximal_isC2SolutionIBVP_of_corner_zero {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip) (hcorner : K (0, 0) = 0 ∧ K (0, 1) = 0) :
    ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ),
      IsMaximalSolutionIBVP K T u ∧ IsC2SolutionIBVP K T u := by
  obtain ⟨T, u, hmax⟩ := exists_isMaximalSolutionIBVP hK.continuousOn
  exact ⟨T, u, hmax, isC2SolutionIBVP_of_isSolutionIBVP hK hcorner hmax.toIsSolution⟩

/-- **Appendix B Erratum Disproof (`\label{GWPBA}`, `Expanding_rod.tex:855-857`)**: for constant
unit curvature `K ≡ 1` (which satisfies all hypotheses of Theorem `\ref{GWPBA}` and Section 4),
there exists NO `C^2` classical solution on `[0, T) × [0, 1]` for any `T > 0`. -/
theorem not_exists_isC2SolutionIBVP_const_one :
    ¬ ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ), IsC2SolutionIBVP (fun _ ↦ 1) T u := by
  rintro ⟨T, u, hu⟩
  have hc := (corner_curvature_zero_of_isC2SolutionIBVP hu).1
  norm_num at hc

/-- **Appendix B Repaired Statement**: for `K ≡ 1`, there exists a unique maximal `C^1`
characteristic solution `(T, u)` to `\eqref{IBVP}` on `[0, T) × [0, 1]`. -/
theorem exists_isSolutionIBVP_const_one :
    ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ), IsMaximalSolutionIBVP (fun _ ↦ 1) T u :=
  exists_isMaximalSolutionIBVP continuousOn_const

end Papers.arxiv_2507_21227
