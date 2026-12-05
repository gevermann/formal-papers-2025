module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15746.BlockingPath
public import Papers.arxiv_2503_15746.VertAugFinal

/-!
# Polluted Modified Bootstrap Percolation: Repaired Lemma 2.2

This module proves the repaired Section 2 blocking-structure theorem (`\label{lemma:blocking}`,
`main.tex:481-502`) under the vertical corridor hypothesis
`3 * blockHeight m ε p ≤ vertProtHeight k ε p`:
- `IsBlockingWall.blockingStructure_subset_compl_aboveBlocking`: `blockingStructure ⊆ Aᶜ`.
- `IsBlockingWall.mbpFinal_eq_on_compl_aboveBlocking` and
  `mbpFinal_eq_on_compl_aboveBlocking`: standard modified dynamics `mbpFinal ξ_o` and
  `mbpFinal ξ_c` agree on `Aᶜ` when every occupied cluster of `mbpFinal ξ_c` has
  $\ell^\infty$-diameter at most `m / 4`.
- `IsBlockingWall.mbpVertAugFinal_eq_on_compl_aboveBlocking` and
  `mbpVertAugFinal_eq_on_compl_aboveBlocking`: identical agreement for the vertical-pair
  augmented dynamics `mbpVertAugFinal` (`main.tex:514-518`).
-/

public section

namespace Papers.arxiv_2503_15746

open Combinatorics.Grid

section BlockingWallLemmas

variable {m : ℕ} {ξ₀ : (ℤ × ℤ) → SiteState} {x_w y_w y_c : ℤ → ℤ}

private lemma IsBlockingWall.x_strict (hw : IsBlockingWall m ξ₀ x_w y_w y_c) (r : ℤ) :
    x_w r < x_w (r + 1) := by
  have hm5 := hw.hm5; have := hw.x_step r; omega

private lemma IsBlockingWall.y_strict (hw : IsBlockingWall m ξ₀ x_w y_w y_c) (r : ℤ) :
    y_w r < y_w (r + 1) := by
  have := hw.y_step r; omega

private lemma IsBlockingWall.mono_x (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) : x_w r₁ ≤ x_w r₂ :=
  int_strictMono_le hw.x_strict h

private lemma IsBlockingWall.mono_x_lt (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    {r₁ r₂ : ℤ} (h : r₁ < r₂) : x_w r₁ < x_w r₂ :=
  lt_of_lt_of_le (hw.x_strict r₁) (hw.mono_x (by omega))

private lemma IsBlockingWall.mono_y_lt (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    {r₁ r₂ : ℤ} (h : r₁ < r₂) : y_w r₁ < y_w r₂ :=
  lt_of_lt_of_le (hw.y_strict r₁) (int_strictMono_le hw.y_strict (by omega))

/-- The blocking structure lies inside `Aᶜ`. -/
lemma IsBlockingWall.blockingStructure_subset_compl_aboveBlocking
    (hw : IsBlockingWall m ξ₀ x_w y_w y_c) :
    blockingStructure x_w y_w y_c ⊆ (aboveBlocking x_w y_w y_c)ᶜ := by
  intro u hu hA
  rw [mem_blockingStructure_iff] at hu
  rw [mem_aboveBlocking_iff] at hA
  rcases hA with ⟨r, ⟨hx1, hx2, hy⟩ | ⟨hx, hy⟩⟩ <;>
    rcases hu with ⟨s, ⟨hs1, hs2, hsy⟩ | ⟨hs1, hsy1, hsy2⟩⟩
  · have hrs : r = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hw.mono_x (show r + 1 ≤ s by omega); omega
      · have := hw.mono_x (show s + 1 ≤ r by omega); omega
    subst hrs; omega
  · by_cases hlt1 : r < s + 1
    · have h1 := hw.mono_x_lt hlt1
      by_cases hlt2 : s + 1 < r + 1
      · have h2 := hw.mono_x_lt hlt2; omega
      · have := hw.mono_x (show r + 1 ≤ s + 1 by omega); omega
    · have := hw.mono_x (show s + 1 ≤ r by omega); omega
  · have hrs : r = s ∨ r = s + 1 := by
      by_contra hnot
      rcases show r < s ∨ s + 1 < r by omega with hlt | hgt
      · have := hw.mono_x (show r + 1 ≤ s by omega); have := hw.x_strict r; omega
      · have := hw.mono_x_lt hgt; omega
    rcases hrs with rfl | rfl
    · have := hw.y_lt_yc r; omega
    · have := lt_trans (hw.y_strict s) (hw.y_lt_yc (s + 1)); omega
  · have hrs : r = s + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hw.mono_x_lt hlt; omega
      · have := hw.mono_x_lt hgt; omega
    subst hrs; omega

private lemma IsBlockingWall.aboveBlocking_col_iff (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    (r : ℤ) {y : ℤ} :
    (x_w r, y) ∈ aboveBlocking x_w y_w y_c ↔ y_c r < y := by
  rw [mem_aboveBlocking_iff]
  constructor
  · rintro ⟨s, ⟨hx1, hx2, _⟩ | ⟨hx, hy⟩⟩
    · exfalso
      rcases lt_or_gt_of_ne (show r ≠ s by intro h; subst h; omega) with hlt | hgt
      · have := hw.mono_x (show r + 1 ≤ s by omega); have := hw.x_strict r; omega
      · have := hw.mono_x (show s + 1 ≤ r by omega); omega
    · have hrs : r = s := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hw.mono_x_lt hlt; omega
        · have := hw.mono_x_lt hgt; omega
      rwa [hrs]
  · intro hy; exact ⟨r, Or.inr ⟨rfl, hy⟩⟩

private lemma IsBlockingWall.aboveBlocking_strip_iff (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    (r : ℤ) {x y : ℤ} (hx1 : x_w r < x) (hx2 : x < x_w (r + 1)) :
    (x, y) ∈ aboveBlocking x_w y_w y_c ↔ y_w r < y := by
  rw [mem_aboveBlocking_iff]
  constructor
  · rintro ⟨s, ⟨hs1, hs2, hy⟩ | ⟨hsx, _⟩⟩
    · have hrs : r = s := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hw.mono_x (show r + 1 ≤ s by omega); omega
        · have := hw.mono_x (show s + 1 ≤ r by omega); omega
      rwa [hrs]
    · exfalso
      rcases le_or_gt s r with hle | hgt
      · have := hw.mono_x hle; omega
      · have := hw.mono_x (show r + 1 ≤ s by omega); omega
  · intro hy; exact ⟨r, Or.inl ⟨hx1, hx2, hy⟩⟩

private lemma IsBlockingWall.no_occ_V_ball (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    (r : ℤ) {w : ℤ × ℤ} (hw_nA : w ∉ aboveBlocking x_w y_w y_c)
    (hwx : (w.1 - x_w r).natAbs ≤ m / 2) (hwy_lo : y_w (r - 1) - (m / 2 : ℕ) ≤ w.2) :
    overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀ w ≠ .occupied := by
  intro hwo
  have hw0 : ξ₀ w = .occupied := by simpa [hw_nA] using hwo
  have hmh : 2 * (m / 2) + 1 = m := by rcases hw.hm with ⟨s, rfl⟩; omega
  have hm5 := hw.hm5
  have hxm_prev : x_w (r - 1) + (m : ℤ) ≤ x_w r := by
    simpa [show r - 1 + 1 = r by omega] using hw.x_step (r - 1)
  have hxm_next : x_w r + (m : ℤ) ≤ x_w (r + 1) := hw.x_step r
  have hym_prev : y_w (r - 1) < y_w r := by
    simpa [show r - 1 + 1 = r by omega] using hw.y_strict (r - 1)
  have hyc : y_w r < y_c r := hw.y_lt_yc r
  have hwy_hi : w.2 ≤ y_c r := by
    by_cases hweq : w.1 = x_w r
    · by_contra hgt_y
      exact hw_nA (by
        rw [show w = (x_w r, w.2) from Prod.ext hweq rfl]
        exact (hw.aboveBlocking_col_iff r).mpr (by omega))
    · rcases lt_or_gt_of_ne hweq with hlt | hgt
      · have hle : w.2 ≤ y_w (r - 1) := by
          by_contra hgt_y
          have hx1 : x_w (r - 1) < w.1 := by omega
          have hx2 : w.1 < x_w (r - 1 + 1) := by rw [show r - 1 + 1 = r by omega]; exact hlt
          exact hw_nA ((hw.aboveBlocking_strip_iff (r - 1) hx1 hx2).mpr (by omega))
        omega
      · have hle : w.2 ≤ y_w r := by
          by_contra hgt_y
          exact hw_nA ((hw.aboveBlocking_strip_iff r hgt (by omega)).mpr (by omega))
        omega
  exact hw.vert_unocc r w hwx hwy_lo hwy_hi hw0

private lemma IsBlockingWall.no_occ_W_ball (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    (r : ℤ) {w : ℤ × ℤ} (hw_nA : w ∉ aboveBlocking x_w y_w y_c)
    (hwx_lo : x_w r - (m / 2 : ℕ) ≤ w.1) (hwx_hi : w.1 ≤ x_w (r + 1) + (m / 2 : ℕ))
    (hwy : (w.2 - y_w r).natAbs ≤ m / 2) :
    overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀ w ≠ .occupied := by
  intro hwo
  have hw0 : ξ₀ w = .occupied := by simpa [hw_nA] using hwo
  exact hw.horiz_unocc r w hwx_lo hwx_hi hwy hw0

private lemma compl_eq_of_subset
    {ξ₀ : (ℤ × ℤ) → SiteState} {x_w y_w y_c : ℤ → ℤ} (u : ℤ × ℤ)
    (huA : u ∉ aboveBlocking x_w y_w y_c)
    (hinv_S : {v | EventuallyOccupied (overrideOn (aboveBlocking x_w y_w y_c) .occupied ξ₀) v} ⊆
      aboveBlocking x_w y_w y_c ∪
        {v | mbpFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) v = .occupied}) :
    mbpFinal (overrideOn (aboveBlocking x_w y_w y_c) .occupied ξ₀) u =
      mbpFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) u := by
  let A := aboveBlocking x_w y_w y_c
  let ξ_o := overrideOn A .occupied ξ₀
  let ξ_c := overrideOn A .closed ξ₀
  have hfin_le : mbpFinal ξ_c u ≤ mbpFinal ξ_o u :=
    mbpFinal_mono (overrideOn_closed_le_occupied A ξ₀) u
  have huc_eq : ξ_c u = ξ₀ u := overrideOn_of_notMem huA
  have huo_eq : ξ_o u = ξ₀ u := overrideOn_of_notMem huA
  change mbpFinal ξ_o u = mbpFinal ξ_c u
  rcases hc : mbpFinal ξ_c u with _ | _ | _
  · exact mbpFinal_eq_closed_iff.mpr
      (huo_eq.trans (huc_eq.symm.trans (mbpFinal_eq_closed_iff.mp hc)))
  · have hno_occ_c : ¬ EventuallyOccupied ξ_c u := by
      intro hocc; rw [mbpFinal_eq_occupied_iff.mpr hocc] at hc; exact absurd hc (by decide)
    have hno_occ_o : ¬ EventuallyOccupied ξ_o u := fun hocc ↦ by
      rcases hinv_S hocc with hA | hfc
      · exact huA hA
      · exact hno_occ_c (mbpFinal_eq_occupied_iff.mp hfc)
    have huo : ξ_o u ≠ .closed := by
      rw [huo_eq, ← huc_eq]; exact (mbpFinal_eq_openSite_iff.mp hc).1
    exact mbpFinal_eq_openSite_iff.mpr ⟨huo, hno_occ_o⟩
  · exact SiteState.occupied_le_iff.mp (hc ▸ hfin_le)

private lemma vertAug_compl_eq_of_subset
    {ξ₀ : (ℤ × ℤ) → SiteState} {x_w y_w y_c : ℤ → ℤ} (u : ℤ × ℤ)
    (huA : u ∉ aboveBlocking x_w y_w y_c)
    (hinv_S :
      {v | EventuallyVertAugOccupied (overrideOn (aboveBlocking x_w y_w y_c) .occupied ξ₀) v} ⊆
        aboveBlocking x_w y_w y_c ∪
        {v | mbpVertAugFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) v = .occupied}) :
    mbpVertAugFinal (overrideOn (aboveBlocking x_w y_w y_c) .occupied ξ₀) u =
      mbpVertAugFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) u := by
  let A := aboveBlocking x_w y_w y_c
  let ξ_o := overrideOn A .occupied ξ₀
  let ξ_c := overrideOn A .closed ξ₀
  have hfin_le : mbpVertAugFinal ξ_c u ≤ mbpVertAugFinal ξ_o u :=
    mbpVertAugFinal_mono (overrideOn_closed_le_occupied A ξ₀) u
  have huc_eq : ξ_c u = ξ₀ u := overrideOn_of_notMem huA
  have huo_eq : ξ_o u = ξ₀ u := overrideOn_of_notMem huA
  change mbpVertAugFinal ξ_o u = mbpVertAugFinal ξ_c u
  rcases hc : mbpVertAugFinal ξ_c u with _ | _ | _
  · exact mbpVertAugFinal_eq_closed_iff.mpr
      (huo_eq.trans (huc_eq.symm.trans (mbpVertAugFinal_eq_closed_iff.mp hc)))
  · have hno_occ_c : ¬ EventuallyVertAugOccupied ξ_c u := by
      intro hocc; rw [mbpVertAugFinal_eq_occupied_iff.mpr hocc] at hc; exact absurd hc (by decide)
    have hno_occ_o : ¬ EventuallyVertAugOccupied ξ_o u := fun hocc ↦ by
      rcases hinv_S hocc with hA | hfc
      · exact huA hA
      · exact hno_occ_c (mbpVertAugFinal_eq_occupied_iff.mp hfc)
    have huo : ξ_o u ≠ .closed := by
      rw [huo_eq, ← huc_eq]; exact (mbpVertAugFinal_eq_openSite_iff.mp hc).1
    exact mbpVertAugFinal_eq_openSite_iff.mpr ⟨huo, hno_occ_o⟩
  · exact SiteState.occupied_le_iff.mp (hc ▸ hfin_le)

/-- Standard `mbpFinal` blocking theorem on any `IsBlockingWall`. -/
theorem IsBlockingWall.mbpFinal_eq_on_compl_aboveBlocking
    (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    (hdiam : ∀ u v : ℤ × ℤ,
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧
          mbpFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) a = .occupied ∧
          mbpFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) b = .occupied)
        u v → (lInfDistZ2 u v : ℝ) ≤ (m : ℝ) / 4) :
    ∀ u ∉ aboveBlocking x_w y_w y_c,
      mbpFinal (overrideOn (aboveBlocking x_w y_w y_c) .occupied ξ₀) u =
        mbpFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) u := by
  let A := aboveBlocking x_w y_w y_c
  let ξ_o := overrideOn A .occupied ξ₀
  let ξ_c := overrideOn A .closed ξ₀
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hw.hm with ⟨s, rfl⟩; omega
  have hm5 := hw.hm5
  have hdm_lt : ∀ {a b : ℤ × ℤ},
      Relation.ReflTransGen
        (fun p q ↦ gridGraphZ2.Adj p q ∧ mbpFinal ξ_c p = .occupied ∧ mbpFinal ξ_c q = .occupied)
        a b → lInfDistZ2 a b < h := by
    intro a b hab
    have hlt : (m : ℝ) / 4 < (h : ℝ) := by
      have hreal : (m : ℝ) < 4 * (h : ℝ) := by exact_mod_cast (show m < 4 * h by omega)
      linarith
    exact Nat.cast_lt.mp (lt_of_le_of_lt (hdiam a b hab) hlt)
  have hocc_c_not_V_nbr (r : ℤ) {y : ℤ} (hy1 : y_w (r - 1) ≤ y) (hy2 : y ≤ y_c r) :
      mbpFinal ξ_c (x_w r, y) ≠ .occupied := by
    intro hocc
    obtain ⟨v, hv_conn, hv0⟩ := exists_init_occupied_in_final_component hocc
    have hdm := hdm_lt hv_conn
    rw [lInfDistZ2_def] at hdm
    have hv_nA : v ∉ A := fun hvA ↦ by
      have hvc : ξ_c v = .closed := by simp [ξ_c, hvA]
      rw [hvc] at hv0; exact absurd hv0 (by decide)
    exact hw.no_occ_V_ball r hv_nA (by omega) (by omega) hv0
  have hocc_c_not_W_nbr (r : ℤ) {x : ℤ} (hx1 : x_w r ≤ x) (hx2 : x ≤ x_w (r + 1)) :
      mbpFinal ξ_c (x, y_w r) ≠ .occupied := by
    intro hocc
    obtain ⟨v, hv_conn, hv0⟩ := exists_init_occupied_in_final_component hocc
    have hdm := hdm_lt hv_conn
    rw [lInfDistZ2_def] at hdm
    have hv_nA : v ∉ A := fun hvA ↦ by
      have hvc : ξ_c v = .closed := by simp [ξ_c, hvA]
      rw [hvc] at hv0; exact absurd hv0 (by decide)
    exact hw.no_occ_W_ball r hv_nA (by omega) (by omega) (by omega) hv0
  have hinv_S : {v | EventuallyOccupied ξ_o v} ⊆ A ∪ {v | mbpFinal ξ_c v = .occupied} := by
    refine eventuallyOccupied_subset_of_closed (fun v hv ↦ ?_) (fun v hvc hH hV ↦ ?_)
    · by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · right
        have hvc' : ξ_c v = .occupied := by simpa [ξ_c, hvA] using (by simpa [ξ_o, hvA] using hv)
        exact mbpFinal_eq_occupied_iff.mpr (.of_occupied hvc')
    · by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · right
        have hv0c : ξ₀ v ≠ .closed := by simpa [ξ_o, hvA] using hvc
        have hvcc : ξ_c v ≠ .closed := by simpa [ξ_c, hvA] using hv0c
        rcases int_exists_interval_of_strictMono hw.x_strict v.1 with ⟨r, hr1, hr2⟩
        by_cases hv_eq : v.1 = x_w r
        · obtain ⟨vx, vy⟩ := v
          change vx = x_w r at hv_eq; subst hv_eq
          have hvy : vy ≤ y_c r := by
            by_contra hgt; exact hvA ((hw.aboveBlocking_col_iff r).mpr (by omega))
          have hvy_ne : vy ≠ y_c r := fun heq ↦ by apply hv0c; subst heq; exact hw.closed_cap r
          have hN_nA : (x_w r, vy + 1) ∉ A := by
            rw [hw.aboveBlocking_col_iff r]; exact not_lt.mpr (by omega)
          have hS_nA : (x_w r, vy - 1) ∉ A := by
            rw [hw.aboveBlocking_col_iff r]; exact not_lt.mpr (by omega)
          have hxm : x_w (r - 1) + (m : ℤ) ≤ x_w r := by
            simpa [show r - 1 + 1 = r by omega] using hw.x_step (r - 1)
          have hym : y_w (r - 1) + (m : ℤ) < y_w r := by
            simpa [show r - 1 + 1 = r by omega] using hw.y_step (r - 1)
          have hH_left_nA_of (hy : vy ≤ y_w (r - 1)) : (x_w r - 1, vy) ∉ A := by
            have hx1 : x_w (r - 1) < x_w r - 1 := by omega
            have hx2 : x_w r - 1 < x_w (r - 1 + 1) := by rw [show r - 1 + 1 = r by omega]; omega
            rw [hw.aboveBlocking_strip_iff (r - 1) hx1 hx2]; exact not_lt.mpr hy
          have hH_right_nA_of (hy : vy ≤ y_w r) : (x_w r + 1, vy) ∉ A := by
            have hx_next : x_w r + 1 < x_w (r + 1) := by have := hw.x_step r; omega
            rw [hw.aboveBlocking_strip_iff r (by omega) hx_next]; exact not_lt.mpr hy
          have hH_c_of (hy1 : vy ≤ y_w (r - 1)) (hy2 : vy ≤ y_w r) :
              EventuallyOccupied ξ_c (x_w r - 1, vy) ∨
              EventuallyOccupied ξ_c (x_w r + 1, vy) := by
            rcases hH with (hLA | hLc) | (hRA | hRc)
            · exact absurd hLA (hH_left_nA_of hy1)
            · exact Or.inl (mbpFinal_eq_occupied_iff.mp hLc)
            · exact absurd hRA (hH_right_nA_of hy2)
            · exact Or.inr (mbpFinal_eq_occupied_iff.mp hRc)
          by_cases hy_gt : y_w (r - 1) ≤ vy
          · exfalso
            have hV_c_nocc : ¬ (EventuallyOccupied ξ_c (x_w r, vy - 1) ∨
                EventuallyOccupied ξ_c (x_w r, vy + 1)) := by
              rintro (hS | hN)
              · by_cases hy_m1 : y_w (r - 1) ≤ vy - 1
                · exact hocc_c_not_V_nbr r hy_m1 (by omega) (mbpFinal_eq_occupied_iff.mpr hS)
                · have hy_eq : vy = y_w (r - 1) := by omega
                  exact hocc_c_not_V_nbr r (by omega) (by omega)
                    (mbpFinal_eq_occupied_iff.mpr
                      (EventuallyOccupied.of_neighbors hvcc (hH_c_of (by omega) (by omega))
                        (Or.inl hS)))
              · exact hocc_c_not_V_nbr r (by omega) (by omega) (mbpFinal_eq_occupied_iff.mpr hN)
            rcases hV with hS | hN
            · exact hV_c_nocc (Or.inl (mbpFinal_eq_occupied_iff.mp
                (hS.elim (fun hSA ↦ absurd hSA hS_nA) id)))
            · exact hV_c_nocc (Or.inr (mbpFinal_eq_occupied_iff.mp
                (hN.elim (fun hNA ↦ absurd hNA hN_nA) id)))
          · have hV_c : EventuallyOccupied ξ_c (x_w r, vy - 1) ∨
                EventuallyOccupied ξ_c (x_w r, vy + 1) := by
              rcases hV with (hSA | hSc) | (hNA | hNc)
              · exact absurd hSA hS_nA
              · exact Or.inl (mbpFinal_eq_occupied_iff.mp hSc)
              · exact absurd hNA hN_nA
              · exact Or.inr (mbpFinal_eq_occupied_iff.mp hNc)
            exact mbpFinal_eq_occupied_iff.mpr
              (EventuallyOccupied.of_neighbors hvcc (hH_c_of (by omega) (by omega)) hV_c)
        · obtain ⟨vx, vy⟩ := v
          have hvx1 : x_w r < vx := by omega
          have hvx2 : vx < x_w (r + 1) := hr2
          have hvy : vy ≤ y_w r := by
            by_contra hgt; exact hvA ((hw.aboveBlocking_strip_iff r hvx1 hvx2).mpr (by omega))
          have hW_nA : (vx - 1, vy) ∉ A := by
            by_cases hweq : vx - 1 = x_w r
            · rw [show (vx - 1, vy) = (x_w r, vy) from Prod.ext hweq rfl,
                hw.aboveBlocking_col_iff r]
              exact not_lt.mpr (hvy.trans (hw.y_lt_yc r).le)
            · rw [hw.aboveBlocking_strip_iff r (by omega) (by omega)]; exact not_lt.mpr hvy
          have hE_nA : (vx + 1, vy) ∉ A := by
            by_cases hweq : vx + 1 = x_w (r + 1)
            · rw [show (vx + 1, vy) = (x_w (r + 1), vy) from Prod.ext hweq rfl,
                hw.aboveBlocking_col_iff (r + 1)]
              have hlt := lt_trans (hw.mono_y_lt (show r < r + 1 by omega)) (hw.y_lt_yc (r + 1))
              exact not_lt.mpr (hvy.trans hlt.le)
            · rw [hw.aboveBlocking_strip_iff r (by omega) (by omega)]; exact not_lt.mpr hvy
          have hH_c : EventuallyOccupied ξ_c (vx - 1, vy) ∨
              EventuallyOccupied ξ_c (vx + 1, vy) := by
            rcases hH with (hLA | hLc) | (hRA | hRc)
            · exact absurd hLA hW_nA
            · exact Or.inl (mbpFinal_eq_occupied_iff.mp hLc)
            · exact absurd hRA hE_nA
            · exact Or.inr (mbpFinal_eq_occupied_iff.mp hRc)
          by_cases hvy_eq : vy = y_w r
          · exfalso; subst hvy_eq
            rcases hH_c with hL | hR
            · exact hocc_c_not_W_nbr r (by omega) (by omega) (mbpFinal_eq_occupied_iff.mpr hL)
            · exact hocc_c_not_W_nbr r (by omega) (by omega) (mbpFinal_eq_occupied_iff.mpr hR)
          · have hS_nA : (vx, vy - 1) ∉ A := by
              rw [hw.aboveBlocking_strip_iff r hvx1 hvx2]; exact not_lt.mpr (by omega)
            have hN_nA : (vx, vy + 1) ∉ A := by
              rw [hw.aboveBlocking_strip_iff r hvx1 hvx2]; exact not_lt.mpr (by omega)
            have hV_c : EventuallyOccupied ξ_c (vx, vy - 1) ∨
                EventuallyOccupied ξ_c (vx, vy + 1) := by
              rcases hV with (hSA | hSc) | (hNA | hNc)
              · exact absurd hSA hS_nA
              · exact Or.inl (mbpFinal_eq_occupied_iff.mp hSc)
              · exact absurd hNA hN_nA
              · exact Or.inr (mbpFinal_eq_occupied_iff.mp hNc)
            exact mbpFinal_eq_occupied_iff.mpr (EventuallyOccupied.of_neighbors hvcc hH_c hV_c)
  exact fun u huA ↦ compl_eq_of_subset u huA hinv_S

/-- Vertical-pair augmented `mbpVertAugFinal` blocking theorem on any `IsBlockingWall`. -/
theorem IsBlockingWall.mbpVertAugFinal_eq_on_compl_aboveBlocking
    (hw : IsBlockingWall m ξ₀ x_w y_w y_c)
    (hdiam : ∀ u v : ℤ × ℤ,
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧
          mbpVertAugFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) a = .occupied ∧
          mbpVertAugFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) b = .occupied)
        u v → (lInfDistZ2 u v : ℝ) ≤ (m : ℝ) / 4) :
    ∀ u ∉ aboveBlocking x_w y_w y_c,
      mbpVertAugFinal (overrideOn (aboveBlocking x_w y_w y_c) .occupied ξ₀) u =
        mbpVertAugFinal (overrideOn (aboveBlocking x_w y_w y_c) .closed ξ₀) u := by
  let A := aboveBlocking x_w y_w y_c
  let ξ_o := overrideOn A .occupied ξ₀
  let ξ_c := overrideOn A .closed ξ₀
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hw.hm with ⟨s, rfl⟩; omega
  have hm5 := hw.hm5
  have hdm_lt : ∀ {a b : ℤ × ℤ},
      Relation.ReflTransGen
        (fun p q ↦ gridGraphZ2.Adj p q ∧
          mbpVertAugFinal ξ_c p = .occupied ∧ mbpVertAugFinal ξ_c q = .occupied)
        a b → lInfDistZ2 a b < h := by
    intro a b hab
    have hlt : (m : ℝ) / 4 < (h : ℝ) := by
      have hreal : (m : ℝ) < 4 * (h : ℝ) := by exact_mod_cast (show m < 4 * h by omega)
      linarith
    exact Nat.cast_lt.mp (lt_of_le_of_lt (hdiam a b hab) hlt)
  have hocc_c_not_V_nbr (r : ℤ) {y : ℤ} (hy1 : y_w (r - 1) ≤ y) (hy2 : y ≤ y_c r) :
      mbpVertAugFinal ξ_c (x_w r, y) ≠ .occupied := by
    intro hocc
    obtain ⟨v, hv_conn, hv0⟩ := exists_init_occupied_in_vertAug_final_component hocc
    have hdm := hdm_lt hv_conn
    rw [lInfDistZ2_def] at hdm
    have hv_nA : v ∉ A := fun hvA ↦ by
      have hvc : ξ_c v = .closed := by simp [ξ_c, hvA]
      rw [hvc] at hv0; exact absurd hv0 (by decide)
    exact hw.no_occ_V_ball r hv_nA (by omega) (by omega) hv0
  have hocc_c_not_W_nbr (r : ℤ) {x : ℤ} (hx1 : x_w r ≤ x) (hx2 : x ≤ x_w (r + 1)) :
      mbpVertAugFinal ξ_c (x, y_w r) ≠ .occupied := by
    intro hocc
    obtain ⟨v, hv_conn, hv0⟩ := exists_init_occupied_in_vertAug_final_component hocc
    have hdm := hdm_lt hv_conn
    rw [lInfDistZ2_def] at hdm
    have hv_nA : v ∉ A := fun hvA ↦ by
      have hvc : ξ_c v = .closed := by simp [ξ_c, hvA]
      rw [hvc] at hv0; exact absurd hv0 (by decide)
    exact hw.no_occ_W_ball r hv_nA (by omega) (by omega) (by omega) hv0
  have hinv_S :
      {v | EventuallyVertAugOccupied ξ_o v} ⊆ A ∪ {v | mbpVertAugFinal ξ_c v = .occupied} := by
    refine eventuallyVertAugOccupied_subset_of_closed (fun v hv ↦ ?_) (fun v hvc hcond ↦ ?_)
    · by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · right
        have hvc' : ξ_c v = .occupied := by simpa [ξ_c, hvA] using (by simpa [ξ_o, hvA] using hv)
        exact mbpVertAugFinal_eq_occupied_iff.mpr (.of_occupied hvc')
    · by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · right
        have hv0c : ξ₀ v ≠ .closed := by simpa [ξ_o, hvA] using hvc
        have hvcc : ξ_c v ≠ .closed := by simpa [ξ_c, hvA] using hv0c
        rcases int_exists_interval_of_strictMono hw.x_strict v.1 with ⟨r, hr1, hr2⟩
        by_cases hv_eq : v.1 = x_w r
        · obtain ⟨vx, vy⟩ := v
          change vx = x_w r at hv_eq; subst hv_eq
          have hvy : vy ≤ y_c r := by
            by_contra hgt; exact hvA ((hw.aboveBlocking_col_iff r).mpr (by omega))
          have hvy_ne : vy ≠ y_c r := fun heq ↦ by apply hv0c; subst heq; exact hw.closed_cap r
          have hN_nA : (x_w r, vy + 1) ∉ A := by
            rw [hw.aboveBlocking_col_iff r]; exact not_lt.mpr (by omega)
          have hS_nA : (x_w r, vy - 1) ∉ A := by
            rw [hw.aboveBlocking_col_iff r]; exact not_lt.mpr (by omega)
          have hxm : x_w (r - 1) + (m : ℤ) ≤ x_w r := by
            simpa [show r - 1 + 1 = r by omega] using hw.x_step (r - 1)
          have hym : y_w (r - 1) + (m : ℤ) < y_w r := by
            simpa [show r - 1 + 1 = r by omega] using hw.y_step (r - 1)
          have hH_left_nA_of (hy : vy ≤ y_w (r - 1)) : (x_w r - 1, vy) ∉ A := by
            have hx1 : x_w (r - 1) < x_w r - 1 := by omega
            have hx2 : x_w r - 1 < x_w (r - 1 + 1) := by rw [show r - 1 + 1 = r by omega]; omega
            rw [hw.aboveBlocking_strip_iff (r - 1) hx1 hx2]; exact not_lt.mpr hy
          have hH_right_nA_of (hy : vy ≤ y_w r) : (x_w r + 1, vy) ∉ A := by
            have hx_next : x_w r + 1 < x_w (r + 1) := by have := hw.x_step r; omega
            rw [hw.aboveBlocking_strip_iff r (by omega) hx_next]; exact not_lt.mpr hy
          have hV_c_from (hV : (x_w r, vy - 1) ∈ A ∪ {w | mbpVertAugFinal ξ_c w = .occupied} ∨
              (x_w r, vy + 1) ∈ A ∪ {w | mbpVertAugFinal ξ_c w = .occupied}) :
              EventuallyVertAugOccupied ξ_c (x_w r, vy - 1) ∨
              EventuallyVertAugOccupied ξ_c (x_w r, vy + 1) := by
            rcases hV with (hSA | hSc) | (hNA | hNc)
            · exact absurd hSA hS_nA
            · exact Or.inl (mbpVertAugFinal_eq_occupied_iff.mp hSc)
            · exact absurd hNA hN_nA
            · exact Or.inr (mbpVertAugFinal_eq_occupied_iff.mp hNc)
          by_cases hy_gt : y_w (r - 1) ≤ vy
          · exfalso
            rcases hcond with ⟨hH, hV⟩ | ⟨_, hN⟩
            · have hH_c : EventuallyVertAugOccupied ξ_c (x_w r - 1, vy) ∨
                  EventuallyVertAugOccupied ξ_c (x_w r + 1, vy) := by
                rcases hV_c_from hV with hS_c | hN_c
                · by_cases hy_m1 : y_w (r - 1) ≤ vy - 1
                  · exact absurd (mbpVertAugFinal_eq_occupied_iff.mpr hS_c)
                      (hocc_c_not_V_nbr r hy_m1 (by omega))
                  · have hy_eq : vy = y_w (r - 1) := by omega
                    rcases hH with (hLA | hLc) | (hRA | hRc)
                    · exact absurd hLA (hH_left_nA_of (by omega))
                    · exact Or.inl (mbpVertAugFinal_eq_occupied_iff.mp hLc)
                    · exact absurd hRA (hH_right_nA_of (by omega))
                    · exact Or.inr (mbpVertAugFinal_eq_occupied_iff.mp hRc)
                · exact absurd (mbpVertAugFinal_eq_occupied_iff.mpr hN_c)
                    (hocc_c_not_V_nbr r (by omega) (by omega))
              rcases hV_c_from hV with hS_c | hN_c
              · by_cases hy_m1 : y_w (r - 1) ≤ vy - 1
                · exact hocc_c_not_V_nbr r hy_m1 (by omega)
                    (mbpVertAugFinal_eq_occupied_iff.mpr hS_c)
                · have hy_eq : vy = y_w (r - 1) := by omega
                  exact hocc_c_not_V_nbr r (by omega) (by omega)
                    (mbpVertAugFinal_eq_occupied_iff.mpr
                      (EventuallyVertAugOccupied.of_neighbors hvcc hH_c (Or.inl hS_c)))
              · exact hocc_c_not_V_nbr r (by omega) (by omega)
                  (mbpVertAugFinal_eq_occupied_iff.mpr hN_c)
            · have hN_c : EventuallyVertAugOccupied ξ_c (x_w r, vy + 1) :=
                hN.elim (fun hNA ↦ absurd hNA hN_nA) (fun h ↦ mbpVertAugFinal_eq_occupied_iff.mp h)
              exact hocc_c_not_V_nbr r (by omega) (by omega)
                (mbpVertAugFinal_eq_occupied_iff.mpr hN_c)
          · rcases hcond with ⟨hH, hV⟩ | ⟨hS, hN⟩
            · have hH_c : EventuallyVertAugOccupied ξ_c (x_w r - 1, vy) ∨
                  EventuallyVertAugOccupied ξ_c (x_w r + 1, vy) := by
                rcases hH with (hLA | hLc) | (hRA | hRc)
                · exact absurd hLA (hH_left_nA_of (by omega))
                · exact Or.inl (mbpVertAugFinal_eq_occupied_iff.mp hLc)
                · exact absurd hRA (hH_right_nA_of (by omega))
                · exact Or.inr (mbpVertAugFinal_eq_occupied_iff.mp hRc)
              exact mbpVertAugFinal_eq_occupied_iff.mpr
                (EventuallyVertAugOccupied.of_neighbors hvcc hH_c (hV_c_from hV))
            · have hS_c : EventuallyVertAugOccupied ξ_c (x_w r, vy - 1) :=
                hS.elim (fun hSA ↦ absurd hSA hS_nA) (fun h ↦ mbpVertAugFinal_eq_occupied_iff.mp h)
              have hN_c : EventuallyVertAugOccupied ξ_c (x_w r, vy + 1) :=
                hN.elim (fun hNA ↦ absurd hNA hN_nA) (fun h ↦ mbpVertAugFinal_eq_occupied_iff.mp h)
              exact mbpVertAugFinal_eq_occupied_iff.mpr
                (EventuallyVertAugOccupied.of_bothVert hvcc hS_c hN_c)
        · obtain ⟨vx, vy⟩ := v
          have hvx1 : x_w r < vx := by omega
          have hvx2 : vx < x_w (r + 1) := hr2
          have hvy : vy ≤ y_w r := by
            by_contra hgt; exact hvA ((hw.aboveBlocking_strip_iff r hvx1 hvx2).mpr (by omega))
          have hW_nA : (vx - 1, vy) ∉ A := by
            by_cases hweq : vx - 1 = x_w r
            · rw [show (vx - 1, vy) = (x_w r, vy) from Prod.ext hweq rfl,
                hw.aboveBlocking_col_iff r]
              exact not_lt.mpr (hvy.trans (hw.y_lt_yc r).le)
            · rw [hw.aboveBlocking_strip_iff r (by omega) (by omega)]; exact not_lt.mpr hvy
          have hE_nA : (vx + 1, vy) ∉ A := by
            by_cases hweq : vx + 1 = x_w (r + 1)
            · rw [show (vx + 1, vy) = (x_w (r + 1), vy) from Prod.ext hweq rfl,
                hw.aboveBlocking_col_iff (r + 1)]
              have hlt := lt_trans (hw.mono_y_lt (show r < r + 1 by omega)) (hw.y_lt_yc (r + 1))
              exact not_lt.mpr (hvy.trans hlt.le)
            · rw [hw.aboveBlocking_strip_iff r (by omega) (by omega)]; exact not_lt.mpr hvy
          by_cases hvy_eq : vy = y_w r
          · exfalso; subst hvy_eq
            rcases hcond with ⟨hH, _⟩ | ⟨hS, _⟩
            · rcases hH with (hLA | hLc) | (hRA | hRc)
              · exact hW_nA hLA
              · exact hocc_c_not_W_nbr r (by omega) (by omega) hLc
              · exact hE_nA hRA
              · exact hocc_c_not_W_nbr r (by omega) (by omega) hRc
            · have hS_nA : (vx, y_w r - 1) ∉ A := by
                rw [hw.aboveBlocking_strip_iff r hvx1 hvx2]; exact not_lt.mpr (by omega)
              have hSc : mbpVertAugFinal ξ_c (vx, y_w r - 1) = .occupied :=
                hS.elim (fun hSA ↦ absurd hSA hS_nA) id
              obtain ⟨v₀, hv₀_conn, hv₀_occ⟩ := exists_init_occupied_in_vertAug_final_component hSc
              have hdm := hdm_lt hv₀_conn
              rw [lInfDistZ2_def] at hdm
              have hv₀_nA : v₀ ∉ A := fun hvA' ↦ by
                have hvc : ξ_c v₀ = .closed := by simp [ξ_c, hvA']
                rw [hvc] at hv₀_occ; exact absurd hv₀_occ (by decide)
              exact hw.no_occ_W_ball r hv₀_nA (by omega) (by omega) (by omega) hv₀_occ
          · have hS_nA : (vx, vy - 1) ∉ A := by
              rw [hw.aboveBlocking_strip_iff r hvx1 hvx2]; exact not_lt.mpr (by omega)
            have hN_nA : (vx, vy + 1) ∉ A := by
              rw [hw.aboveBlocking_strip_iff r hvx1 hvx2]; exact not_lt.mpr (by omega)
            rcases hcond with ⟨hH, hV⟩ | ⟨hS, hN⟩
            · have hH_c : EventuallyVertAugOccupied ξ_c (vx - 1, vy) ∨
                  EventuallyVertAugOccupied ξ_c (vx + 1, vy) := by
                rcases hH with (hLA | hLc) | (hRA | hRc)
                · exact absurd hLA hW_nA
                · exact Or.inl (mbpVertAugFinal_eq_occupied_iff.mp hLc)
                · exact absurd hRA hE_nA
                · exact Or.inr (mbpVertAugFinal_eq_occupied_iff.mp hRc)
              have hV_c : EventuallyVertAugOccupied ξ_c (vx, vy - 1) ∨
                  EventuallyVertAugOccupied ξ_c (vx, vy + 1) := by
                rcases hV with (hSA | hSc) | (hNA | hNc)
                · exact absurd hSA hS_nA
                · exact Or.inl (mbpVertAugFinal_eq_occupied_iff.mp hSc)
                · exact absurd hNA hN_nA
                · exact Or.inr (mbpVertAugFinal_eq_occupied_iff.mp hNc)
              exact mbpVertAugFinal_eq_occupied_iff.mpr
                (EventuallyVertAugOccupied.of_neighbors hvcc hH_c hV_c)
            · have hS_c : EventuallyVertAugOccupied ξ_c (vx, vy - 1) :=
                hS.elim (fun hSA ↦ absurd hSA hS_nA) (fun h ↦ mbpVertAugFinal_eq_occupied_iff.mp h)
              have hN_c : EventuallyVertAugOccupied ξ_c (vx, vy + 1) :=
                hN.elim (fun hNA ↦ absurd hNA hN_nA) (fun h ↦ mbpVertAugFinal_eq_occupied_iff.mp h)
              exact mbpVertAugFinal_eq_occupied_iff.mpr
                (EventuallyVertAugOccupied.of_bothVert hvcc hS_c hN_c)
  exact fun u huA ↦ vertAug_compl_eq_of_subset u huA hinv_S

end BlockingWallLemmas

/-- **Repaired Lemma 2.2 (`\label{lemma:blocking}`, `main.tex:481-502`)**: under `Odd m`, `m ≥ 5`,
`k ≥ 3`, `3 * blockHeight m ε p ≤ vertProtHeight k ε p`, if `z` is a valid bi-infinite block path
of safe blocks in `ξ₀`, `A` is the region strictly above the blocking structure, and every
`gridGraphZ2`-connected occupied cluster of `mbpFinal ξ_c` has $\ell^\infty$-diameter at most
`m / 4`, then `mbpFinal ξ_o` and `mbpFinal ξ_c` agree on `Aᶜ`. -/
theorem mbpFinal_eq_on_compl_aboveBlocking {m k : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hk3 : 3 ≤ k)
    {ε δ p : ℝ} (hHV : 3 * blockHeight m ε p ≤ vertProtHeight k ε p)
    {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z)
    {ξ₀ : (ℤ × ℤ) → SiteState}
    (hsafe : ∀ i : ℤ, IsSafeBlock m k ε δ p (z i) ξ₀) :
    ∃ x_w y_w y_c : ℤ → ℤ,
      let A := aboveBlocking x_w y_w y_c
      let ξ_o : (ℤ × ℤ) → SiteState := overrideOn A .occupied ξ₀
      let ξ_c : (ℤ × ℤ) → SiteState := overrideOn A .closed ξ₀
      blockingStructure x_w y_w y_c ⊆ Aᶜ ∧
      ((∀ u v : ℤ × ℤ,
        Relation.ReflTransGen
          (fun a b ↦ gridGraphZ2.Adj a b ∧ mbpFinal ξ_c a = .occupied ∧ mbpFinal ξ_c b = .occupied)
          u v → (lInfDistZ2 u v : ℝ) ≤ (m : ℝ) / 4) →
        ∀ u ∉ A, mbpFinal ξ_o u = mbpFinal ξ_c u) := by
  obtain ⟨x_w, y_w, y_c, hw⟩ := exists_isBlockingWall_of_isValidBlockPath hm hm5 hk3 hHV hz hsafe
  exact ⟨x_w, y_w, y_c, hw.blockingStructure_subset_compl_aboveBlocking,
    fun hdiam u huA ↦ hw.mbpFinal_eq_on_compl_aboveBlocking hdiam u huA⟩

/-- **Repaired Lemma 2.2 for vertical-pair augmented dynamics (`main.tex:514-518`)**: under the same
hypotheses, `mbpVertAugFinal ξ_o` and `mbpVertAugFinal ξ_c` agree on `Aᶜ`. -/
theorem mbpVertAugFinal_eq_on_compl_aboveBlocking {m k : ℕ} (hm : Odd m) (hm5 : 5 ≤ m)
    (hk3 : 3 ≤ k) {ε δ p : ℝ} (hHV : 3 * blockHeight m ε p ≤ vertProtHeight k ε p)
    {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z)
    {ξ₀ : (ℤ × ℤ) → SiteState}
    (hsafe : ∀ i : ℤ, IsSafeBlock m k ε δ p (z i) ξ₀) :
    ∃ x_w y_w y_c : ℤ → ℤ,
      let A := aboveBlocking x_w y_w y_c
      let ξ_o : (ℤ × ℤ) → SiteState := overrideOn A .occupied ξ₀
      let ξ_c : (ℤ × ℤ) → SiteState := overrideOn A .closed ξ₀
      blockingStructure x_w y_w y_c ⊆ Aᶜ ∧
      ((∀ u v : ℤ × ℤ,
        Relation.ReflTransGen
          (fun a b ↦ gridGraphZ2.Adj a b ∧
            mbpVertAugFinal ξ_c a = .occupied ∧ mbpVertAugFinal ξ_c b = .occupied)
          u v → (lInfDistZ2 u v : ℝ) ≤ (m : ℝ) / 4) →
        ∀ u ∉ A, mbpVertAugFinal ξ_o u = mbpVertAugFinal ξ_c u) := by
  obtain ⟨x_w, y_w, y_c, hw⟩ := exists_isBlockingWall_of_isValidBlockPath hm hm5 hk3 hHV hz hsafe
  exact ⟨x_w, y_w, y_c, hw.blockingStructure_subset_compl_aboveBlocking,
    fun hdiam u huA ↦ hw.mbpVertAugFinal_eq_on_compl_aboveBlocking hdiam u huA⟩

end Papers.arxiv_2503_15746
