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

public import Papers.arxiv_2503_15746.Droplet
public import Papers.arxiv_2503_15746.StoppingInfection

/-!
# Polluted Modified Bootstrap Percolation: Finite Sealed-Tail Diamond

This module proves the deterministic finite-domain shielding theorem used in Theorem 1.1
(`main.tex:504-518`):
- `loWallFn`: monotone nondecreasing plateau height function associated with an `IsBlockingWallSeg`.
- `topDiamondMin`, `topDiamondEnv`: unified upper-envelope height functions combining NW and NE
  finite blocking-wall segments with left/right boundary caps `(x_L, y_topL)` and `(x_R, y_topR)`.
- `exists_sealed_diamond_blocking`: given four quadrant `IsBlockingWallSeg`s (under `ξ`,
  `negFstCfg ξ`, `negSndCfg ξ`, `negFstNegSndCfg ξ`) stitched at vertical side bars `x_L` and `x_R`,
  if no `19 × 19` lattice square inside the diamond bounding box contains `6` initially occupied
  sites of `ξ`, then `EventuallyVertAugOccupied ξ (0, 0)` implies an initially occupied site of
  `ξ` in `[-8, 8]^2`.
-/

public section

namespace Papers.arxiv_2503_15746

open Combinatorics.Grid

/-- Monotone nondecreasing lower plateau function for a finite `IsBlockingWallSeg` `(R, x_w, y_w,
y_init)`. Equals `y_init` on `x ≤ x_w 0`, `y_w r` on `x_w r < x ≤ x_w (r + 1)`, and `y_w R` on
`x_w R < x`. -/
noncomputable def loWallFn (R : ℕ) (x_w y_w : ℕ → ℤ) (y_init : ℤ) (x : ℤ) : ℤ := by
  classical
  let idxs := (Finset.range (R + 1)).filter fun r ↦ x_w r < x
  exact if h : idxs.Nonempty then y_w (idxs.max' h) else y_init

section LoWallFnLemmas

variable {m : ℕ} {ξ : (ℤ × ℤ) → SiteState} {R : ℕ} {x_w y_w y_c : ℕ → ℤ} {y_init : ℤ}

lemma x_w_strictMono (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init) :
    ∀ {a b : ℕ}, a < b → b ≤ R → x_w a < x_w b := by
  intro a b hab hbR
  induction b with
  | zero => omega
  | succ k ih =>
    have hm5 := hw.hm5
    have hstep := hw.x_step k hbR
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · omega
    · exact lt_of_lt_of_le (ih hlt (Nat.le_of_lt hbR)) (by omega)

lemma x_w_mono (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    {a b : ℕ} (hab : a ≤ b) (hbR : b ≤ R) : x_w a ≤ x_w b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (x_w_strictMono hw hlt hbR).le

lemma y_w_strictMono (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init) :
    ∀ {a b : ℕ}, a < b → b ≤ R → y_w a < y_w b := by
  intro a b hab hbR
  induction b with
  | zero => omega
  | succ k ih =>
    have hm5 := hw.hm5
    have hstep := hw.y_step k hbR
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · omega
    · exact lt_trans (ih hlt (Nat.le_of_lt hbR)) (by omega)

lemma loWallFn_le_of_le (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    (hy_init : y_init < y_w 0) {x₁ x₂ : ℤ} (hx : x₁ ≤ x₂) :
    loWallFn R x_w y_w y_init x₁ ≤ loWallFn R x_w y_w y_init x₂ := by
  classical
  simp only [loWallFn]
  set s₁ := (Finset.range (R + 1)).filter fun r ↦ x_w r < x₁
  set s₂ := (Finset.range (R + 1)).filter fun r ↦ x_w r < x₂
  have hsub : s₁ ⊆ s₂ := fun r hr ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨hr.1, lt_of_lt_of_le hr.2 hx⟩
  by_cases hs1 : s₁.Nonempty
  · have hs2 : s₂.Nonempty := hs1.mono hsub
    simp only [hs1, hs2, ↓reduceDIte]
    have hle_max : s₁.max' hs1 ≤ s₂.max' hs2 :=
      Finset.max'_le s₁ hs1 _ fun a ha ↦ Finset.le_max' s₂ a (hsub ha)
    have hmax2_R : s₂.max' hs2 ≤ R := by
      have hm := (Finset.mem_filter.mp (Finset.max'_mem s₂ hs2)).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rcases Nat.eq_or_lt_of_le hle_max with heq | hlt
    · rw [heq]
    · exact (y_w_strictMono hw hlt hmax2_R).le
  · simp only [hs1, ↓reduceDIte]
    by_cases hs2 : s₂.Nonempty
    · simp only [hs2, ↓reduceDIte]
      have hmax2_R : s₂.max' hs2 ≤ R :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem s₂ hs2)).1)
      rcases Nat.eq_zero_or_pos (s₂.max' hs2) with h0 | hpos
      · rw [h0]; exact hy_init.le
      · exact (lt_trans hy_init (y_w_strictMono hw hpos hmax2_R)).le
    · simp [hs2]

lemma loWallFn_of_le_zero (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    {x : ℤ} (hx : x ≤ x_w 0) : loWallFn R x_w y_w y_init x = y_init := by
  classical
  simp only [loWallFn]
  have hempty : ¬ ((Finset.range (R + 1)).filter fun r ↦ x_w r < x).Nonempty := by
    rintro ⟨r, hr⟩
    rw [Finset.mem_filter, Finset.mem_range] at hr
    have hr0 : x_w 0 ≤ x_w r := x_w_mono hw (Nat.zero_le r) (Nat.lt_succ_iff.mp hr.1)
    omega
  simp [hempty]

lemma loWallFn_of_gt_le (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    {r : ℕ} (hr : r < R) {x : ℤ} (hx1 : x_w r < x) (hx2 : x ≤ x_w (r + 1)) :
    loWallFn R x_w y_w y_init x = y_w r := by
  classical
  simp only [loWallFn]
  set s := (Finset.range (R + 1)).filter fun k ↦ x_w k < x
  have hmem : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx1⟩
  have hs : s.Nonempty := ⟨r, hmem⟩
  simp only [hs, ↓reduceDIte]
  have hle : s.max' hs ≤ r := by
    have hmax := Finset.mem_filter.mp (Finset.max'_mem s hs)
    have hmaxR : s.max' hs ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmax.1)
    by_contra hgt
    have hge : r + 1 ≤ s.max' hs := by omega
    have := x_w_mono hw hge hmaxR
    omega
  have hge : r ≤ s.max' hs := Finset.le_max' s r hmem
  rw [show s.max' hs = r by omega]

lemma loWallFn_ge_y_init (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    (hy_init : y_init < y_w 0) (x : ℤ) :
    y_init ≤ loWallFn R x_w y_w y_init x := by
  by_cases hx : x ≤ x_w 0
  · rw [loWallFn_of_le_zero hw hx]
  · calc y_init = loWallFn R x_w y_w y_init (x_w 0) := (loWallFn_of_le_zero hw le_rfl).symm
      _ ≤ loWallFn R x_w y_w y_init x := loWallFn_le_of_le hw hy_init (le_of_not_ge hx)

lemma loWallFn_cases_of_lt_xR (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    {x : ℤ} (hxR : x < x_w R) :
    (x ≤ x_w 0 ∧ loWallFn R x_w y_w y_init x = y_init) ∨
    (∃ r < R, x_w r < x ∧ x ≤ x_w (r + 1) ∧ loWallFn R x_w y_w y_init x = y_w r) := by
  classical
  by_cases hx0 : x ≤ x_w 0
  · exact Or.inl ⟨hx0, loWallFn_of_le_zero hw hx0⟩
  · right
    set s := (Finset.range (R + 1)).filter fun r ↦ x_w r < x
    have h0 : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos R), by omega⟩
    have hs : s.Nonempty := ⟨0, h0⟩
    set r := s.max' hs
    have hr_mem := Finset.mem_filter.mp (Finset.max'_mem s hs)
    have hrR_le : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
    have hr_lt : r < R := by
      by_contra hge
      have hreq : s.max' hs = R := by omega
      rw [hreq] at hr_mem; omega
    have hxr1 : x ≤ x_w (r + 1) := by
      by_contra hlt
      have hmem1 : r + 1 ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have := Finset.le_max' s (r + 1) hmem1
      omega
    exact ⟨r, hr_lt, hr_mem.2, hxr1, loWallFn_of_gt_le hw hr_lt hr_mem.2 hxr1⟩

lemma loWallFn_at_x_w_eq (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    {r : ℕ} (hr : r ≤ R) :
    loWallFn R x_w y_w y_init (x_w r) = if r = 0 then y_init else y_w (r - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [loWallFn_of_le_zero hw le_rfl]
  · have hm5 := hw.hm5
    have hstep := hw.x_step (r - 1) (by omega)
    have hr1 : r - 1 < R := by omega
    have hr_eq : r - 1 + 1 = r := by omega
    have hne : r ≠ 0 := hrpos.ne'
    simp only [hne, ↓reduceIte]
    rw [hr_eq] at hstep
    exact loWallFn_of_gt_le hw hr1 (x := x_w r) (by omega) (by rw [hr_eq])

lemma loWallFn_at_x_w_lt_y_w (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init)
    (hy_init : y_init < y_w 0) {r : ℕ} (hr : r ≤ R) :
    loWallFn R x_w y_w y_init (x_w r) < y_w r := by
  rw [loWallFn_at_x_w_eq hw hr]
  split_ifs with h0
  · subst h0; exact hy_init
  · exact y_w_strictMono hw (by omega) hr

end LoWallFnLemmas

/-- Lower baseline `min(lo_NW x, lo_NE x)` between the vertical end bars `(x_L, y_topL)` and
`(x_R, y_topR)`. -/
noncomputable def topDiamondMin (x_L x_R y_topL y_topR : ℤ)
    (R_NW : ℕ) (x_NW y_NW : ℕ → ℤ) (y_init_NW : ℤ)
    (R_NE : ℕ) (u_NE y_NE : ℕ → ℤ) (y_init_NE : ℤ) (x : ℤ) : ℤ :=
  if x = x_L then y_topL
  else if x = x_R then y_topR
  else min (loWallFn R_NW x_NW y_NW y_init_NW x) (loWallFn R_NE u_NE y_NE y_init_NE (-x))

/-- Unified upper envelope combining the NW and NE finite blocking-wall segments (including closed
vertical caps `y_c` where the lower curve is active) with end caps `(x_L, y_topL)` and
`(x_R, y_topR)`. -/
noncomputable def topDiamondEnv (x_L x_R y_topL y_topR : ℤ)
    (R_NW : ℕ) (x_NW y_NW yc_NW : ℕ → ℤ) (y_init_NW : ℤ)
    (R_NE : ℕ) (u_NE y_NE yc_NE : ℕ → ℤ) (y_init_NE : ℤ) (x : ℤ) : ℤ := by
  classical
  let lo_NW := loWallFn R_NW x_NW y_NW y_init_NW x
  let lo_NE := loWallFn R_NE u_NE y_NE y_init_NE (-x)
  let base := min lo_NW lo_NE
  let cap_NW :=
    if h : ∃ r ≤ R_NW, x_NW r = x ∧ lo_NW ≤ lo_NE then yc_NW (Classical.choose h) else base
  let cap_NE :=
    if h : ∃ s ≤ R_NE, -u_NE s = x ∧ lo_NE ≤ lo_NW then yc_NE (Classical.choose h) else base
  exact if x = x_L then y_topL else if x = x_R then y_topR else max cap_NW cap_NE

section TopDiamondLemmas

lemma topDiamondEnv_eq_xL (x_L x_R y_topL y_topR : ℤ)
    (R_NW : ℕ) (x_NW y_NW yc_NW : ℕ → ℤ) (y_init_NW : ℤ)
    (R_NE : ℕ) (u_NE y_NE yc_NE : ℕ → ℤ) (y_init_NE : ℤ) :
    topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE x_L = y_topL := by
  classical simp [topDiamondEnv]

lemma topDiamondEnv_eq_xR (x_L x_R y_topL y_topR : ℤ) (hLR : x_L ≠ x_R)
    (R_NW : ℕ) (x_NW y_NW yc_NW : ℕ → ℤ) (y_init_NW : ℤ)
    (R_NE : ℕ) (u_NE y_NE yc_NE : ℕ → ℤ) (y_init_NE : ℤ) :
    topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE x_R = y_topR := by
  classical simp [topDiamondEnv, hLR.symm]

lemma topDiamondMin_def (x_L x_R y_topL y_topR : ℤ)
    (R_NW : ℕ) (x_NW y_NW : ℕ → ℤ) (y_init_NW : ℤ)
    (R_NE : ℕ) (u_NE y_NE : ℕ → ℤ) (y_init_NE : ℤ) (x : ℤ) :
    topDiamondMin x_L x_R y_topL y_topR R_NW x_NW y_NW y_init_NW
      R_NE u_NE y_NE y_init_NE x =
      if x = x_L then y_topL
      else if x = x_R then y_topR
      else min (loWallFn R_NW x_NW y_NW y_init_NW x)
        (loWallFn R_NE u_NE y_NE y_init_NE (-x)) := by rfl

lemma topDiamondMin_ge_of_lower {m : ℕ} {ξ_L ξ_R : (ℤ × ℤ) → SiteState}
    {x_L x_R y_topL y_topR K : ℤ}
    {R_L : ℕ} {x_L_wall y_L_wall yc_L : ℕ → ℤ} {y_init_L : ℤ}
    (hw_L : IsBlockingWallSeg m ξ_L R_L x_L_wall y_L_wall yc_L y_init_L)
    (hy_init_L : y_init_L < y_L_wall 0)
    {R_R : ℕ} {u_R_wall y_R_wall yc_R : ℕ → ℤ} {y_init_R : ℤ}
    (hw_R : IsBlockingWallSeg m ξ_R R_R u_R_wall y_R_wall yc_R y_init_R)
    (hy_init_R : y_init_R < y_R_wall 0)
    (hK_tL : K ≤ y_topL) (hK_tR : K ≤ y_topR)
    (hK_iL : K ≤ y_init_L) (hK_iR : K ≤ y_init_R) (x : ℤ) :
    K ≤ topDiamondMin x_L x_R y_topL y_topR
      R_L x_L_wall y_L_wall y_init_L R_R u_R_wall y_R_wall y_init_R x := by
  unfold topDiamondMin
  split_ifs
  · exact hK_tL
  · exact hK_tR
  · exact le_min
      (hK_iL.trans (loWallFn_ge_y_init hw_L hy_init_L x))
      (hK_iR.trans (loWallFn_ge_y_init hw_R hy_init_R (-x)))

lemma topDiamondEnv_le_bound {m M_w N_h D : ℕ} {ξ_L ξ_R : (ℤ × ℤ) → SiteState}
    {x_L x_R y_topL y_topR : ℤ}
    {R_L : ℕ} {x_L_wall y_L_wall yc_L : ℕ → ℤ} {y_init_L : ℤ}
    (hw_L : IsBlockingWallSeg m ξ_L R_L x_L_wall y_L_wall yc_L y_init_L)
    {R_R : ℕ} {u_R_wall y_R_wall yc_R : ℕ → ℤ} {y_init_R : ℤ}
    (hw_R : IsBlockingWallSeg m ξ_R R_R u_R_wall y_R_wall yc_R y_init_R)
    (hy_tL : y_topL ≤ (N_h : ℤ) * (4 * (D : ℤ) + 10))
    (hy_tR : y_topR ≤ (N_h : ℤ) * (4 * (D : ℤ) + 10))
    (hy_iL : y_init_L ≤ (N_h : ℤ) * (4 * (D : ℤ) + 10))
    (hy_iR : y_init_R ≤ (N_h : ℤ) * (4 * (D : ℤ) + 10))
    (hxR_L : x_R < x_L_wall R_L) (hxL_R : -x_L < u_R_wall R_R)
    (hxL_bd : -(M_w : ℤ) * ((D : ℤ) + 1) ≤ x_L)
    (hxR_bd : x_R ≤ (M_w : ℤ) * ((D : ℤ) + 1))
    (hyc_L : ∀ r ≤ R_L, x_L_wall r ≤ (M_w : ℤ) * ((D : ℤ) + 1) →
      yc_L r < (N_h : ℤ) * (4 * (D : ℤ) + 10))
    (hyc_R : ∀ s ≤ R_R, u_R_wall s ≤ (M_w : ℤ) * ((D : ℤ) + 1) →
      yc_R s < (N_h : ℤ) * (4 * (D : ℤ) + 10))
    {x : ℤ} (hx1 : x_L ≤ x) (hx2 : x ≤ x_R) :
    topDiamondEnv x_L x_R y_topL y_topR
      R_L x_L_wall y_L_wall yc_L y_init_L
      R_R u_R_wall y_R_wall yc_R y_init_R x ≤
      (N_h : ℤ) * (4 * (D : ℤ) + 10) := by
  classical
  set B : ℤ := (N_h : ℤ) * (4 * (D : ℤ) + 10)
  by_cases hxL_eq : x = x_L
  · rw [hxL_eq, topDiamondEnv_eq_xL]; exact hy_tL
  · by_cases hxR_eq : x = x_R
    · rw [hxR_eq, topDiamondEnv_eq_xR x_L x_R y_topL y_topR (by omega)]; exact hy_tR
    · simp only [topDiamondEnv, hxL_eq, hxR_eq, ↓reduceIte]
      have hloL_le : loWallFn R_L x_L_wall y_L_wall y_init_L x ≤ B := by
        rcases loWallFn_cases_of_lt_xR hw_L (x := x) (by omega) with
          ⟨_, h0⟩ | ⟨r, hr, _, hxr1, hrw⟩
        · rwa [h0]
        · rw [hrw]
          have hxr : x_L_wall r ≤ (M_w : ℤ) * ((D : ℤ) + 1) := by
            have := hw_L.x_step r hr; have hm5 := hw_L.hm5; omega
          exact ((hw_L.y_lt_yc r hr.le).trans (hyc_L r hr.le hxr)).le
      have hloR_le : loWallFn R_R u_R_wall y_R_wall y_init_R (-x) ≤ B := by
        rcases loWallFn_cases_of_lt_xR hw_R (x := -x) (by omega) with
          ⟨_, h0⟩ | ⟨s, hs, _, hxs1, hsw⟩
        · rwa [h0]
        · rw [hsw]
          have hxs : u_R_wall s ≤ (M_w : ℤ) * ((D : ℤ) + 1) := by
            have := hw_R.x_step s hs; have hm5 := hw_R.hm5; linarith
          exact ((hw_R.y_lt_yc s hs.le).trans (hyc_R s hs.le hxs)).le
      have hbase_le : min (loWallFn R_L x_L_wall y_L_wall y_init_L x)
          (loWallFn R_R u_R_wall y_R_wall y_init_R (-x)) ≤ B :=
        (min_le_left _ _).trans hloL_le
      refine max_le ?_ ?_
      · split_ifs with hL
        · obtain ⟨hr, hrx, _⟩ := Classical.choose_spec hL
          exact (hyc_L _ hr (by omega)).le
        · exact hbase_le
      · split_ifs with hR
        · obtain ⟨hs, hsx, _⟩ := Classical.choose_spec hR
          exact (hyc_R _ hs (by linarith)).le
        · exact hbase_le

lemma topDiamondMin_le_topDiamondEnv {m : ℕ} {ξ : (ℤ × ℤ) → SiteState}
    {x_L x_R y_topL y_topR : ℤ}
    {R_NW : ℕ} {x_NW y_NW yc_NW : ℕ → ℤ} {y_init_NW : ℤ}
    (hw_NW : IsBlockingWallSeg m ξ R_NW x_NW y_NW yc_NW y_init_NW)
    (hy_init_NW : y_init_NW < y_NW 0)
    {R_NE : ℕ} {u_NE y_NE yc_NE : ℕ → ℤ} {y_init_NE : ℤ}
    {x : ℤ} :
    topDiamondMin x_L x_R y_topL y_topR R_NW x_NW y_NW y_init_NW
      R_NE u_NE y_NE y_init_NE x ≤
    topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE x := by
  classical
  simp only [topDiamondMin, topDiamondEnv]
  by_cases hL : x = x_L
  · simp [hL]
  · by_cases hR : x = x_R
    · simp [hR]
    · simp only [hL, hR, ↓reduceIte, le_max_iff]
      left
      by_cases hNW : ∃ r ≤ R_NW, x_NW r = x ∧
          loWallFn R_NW x_NW y_NW y_init_NW x ≤ loWallFn R_NE u_NE y_NE y_init_NE (-x)
      · simp only [hNW, ↓reduceDIte]
        set r := Classical.choose hNW
        obtain ⟨hr, hrx, _⟩ := Classical.choose_spec hNW
        have hlt := hrx ▸ loWallFn_at_x_w_lt_y_w hw_NW hy_init_NW hr
        exact le_trans (min_le_left _ _) (le_trans hlt.le (hw_NW.y_lt_yc r hr).le)
      · simp only [hNW, ↓reduceDIte, le_refl]

lemma topDiamondEnv_strict_spike_unocc {m : ℕ} {ξ : (ℤ × ℤ) → SiteState}
    {x_L x_R y_topL y_topR : ℤ}
    {R_NW : ℕ} {x_NW y_NW yc_NW : ℕ → ℤ} {y_init_NW : ℤ}
    (hw_NW : IsBlockingWallSeg m ξ R_NW x_NW y_NW yc_NW y_init_NW)
    {R_NE : ℕ} {u_NE y_NE yc_NE : ℕ → ℤ} {y_init_NE : ℤ}
    (hw_NE : IsBlockingWallSeg m (negFstCfg ξ) R_NE u_NE y_NE yc_NE y_init_NE)
    {x y : ℤ} (hx1 : x_L < x) (hx2 : x < x_R)
    (hlo : min (loWallFn R_NW x_NW y_NW y_init_NW x)
      (loWallFn R_NE u_NE y_NE y_init_NE (-x)) < y)
    (hhi : y ≤ topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE x) :
    ξ (x, y) ≠ .occupied ∧
    (y = topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE x → ξ (x, y) = .closed) := by
  classical
  simp only [topDiamondEnv, hx1.ne', hx2.ne, ↓reduceIte] at hhi ⊢
  set lo_NW := loWallFn R_NW x_NW y_NW y_init_NW x
  set lo_NE := loWallFn R_NE u_NE y_NE y_init_NE (-x)
  set base := min lo_NW lo_NE
  have hc_NW :
      ∀ r ≤ R_NW, x_NW r = x → lo_NW ≤ lo_NE →
      lo_NW < y → y ≤ yc_NW r → ξ (x, y) ≠ .occupied ∧ (y = yc_NW r → ξ (x, y) = .closed) := by
    intro r hr hrx _ hlo' hhi'
    refine ⟨?_, fun hy ↦ ?_⟩
    · rw [← hrx]
      refine hw_NW.vert_unocc r hr (x_NW r, y) (by simp) ?_ hhi'
      have hlo_eq : lo_NW = if r = 0 then y_init_NW else y_NW (r - 1) := by
        dsimp only [lo_NW]; rw [← hrx]; exact loWallFn_at_x_w_eq hw_NW hr
      omega
    · have hcap := hw_NW.closed_cap r hr
      rwa [hrx, ← hy] at hcap
  have hc_NE :
      ∀ s ≤ R_NE, -u_NE s = x → lo_NE ≤ lo_NW →
      lo_NE < y → y ≤ yc_NE s → ξ (x, y) ≠ .occupied ∧ (y = yc_NE s → ξ (x, y) = .closed) := by
    intro s hs hsx _ hlo' hhi'
    have hux : u_NE s = -x := by omega
    have hlo_eq : lo_NE = if s = 0 then y_init_NE else y_NE (s - 1) := by
      dsimp only [lo_NE]; rw [← hux]; exact loWallFn_at_x_w_eq hw_NE hs
    have hvu := hw_NE.vert_unocc s hs (u_NE s, y) (by simp) (by omega) hhi'
    refine ⟨fun hocc ↦ hvu ?_, fun hy ↦ ?_⟩
    · simpa [negFstCfg_apply, hux] using hocc
    · have hcap := hw_NE.closed_cap s hs
      simpa [negFstCfg_apply, hux, hy] using hcap
  rcases le_max_iff.mp hhi with h1 | h2
  · by_cases hNW : ∃ r ≤ R_NW, x_NW r = x ∧ lo_NW ≤ lo_NE
    · simp only [hNW, ↓reduceDIte] at h1
      set r := Classical.choose hNW
      obtain ⟨hr, hrx, hle⟩ := Classical.choose_spec hNW
      have hlo' : lo_NW < y := by dsimp only [base] at hlo; rwa [min_eq_left hle] at hlo
      have hres := hc_NW r hr hrx hle hlo' h1
      refine ⟨hres.1, fun hy ↦ ?_⟩
      by_cases hNE : ∃ s ≤ R_NE, -u_NE s = x ∧ lo_NE ≤ lo_NW
      · simp only [hNW, hNE, ↓reduceDIte] at hy
        rcases max_eq_iff.mp hy.symm with ⟨hcap, _⟩ | ⟨hcap, _⟩
        · exact hres.2 hcap.symm
        · set s := Classical.choose hNE
          obtain ⟨hs, hsx, hle_s⟩ := Classical.choose_spec hNE
          have hlo_s : lo_NE < y := by dsimp only [base] at hlo; rwa [min_eq_right hle_s] at hlo
          exact (hc_NE s hs hsx hle_s hlo_s hcap.ge).2 hcap.symm
      · simp only [hNW, hNE, ↓reduceDIte] at hy
        rcases max_eq_iff.mp hy.symm with ⟨hcap, _⟩ | ⟨hcap, _⟩
        · exact hres.2 hcap.symm
        · omega
    · simp only [hNW, ↓reduceDIte] at h1
      exfalso; exact absurd hlo (not_lt.mpr h1)
  · by_cases hNE : ∃ s ≤ R_NE, -u_NE s = x ∧ lo_NE ≤ lo_NW
    · simp only [hNE, ↓reduceDIte] at h2
      set s := Classical.choose hNE
      obtain ⟨hs, hsx, hle⟩ := Classical.choose_spec hNE
      have hlo' : lo_NE < y := by dsimp only [base] at hlo; rwa [min_eq_right hle] at hlo
      have hres := hc_NE s hs hsx hle hlo' h2
      refine ⟨hres.1, fun hy ↦ ?_⟩
      by_cases hNW : ∃ r ≤ R_NW, x_NW r = x ∧ lo_NW ≤ lo_NE
      · simp only [hNW, hNE, ↓reduceDIte] at hy
        rcases max_eq_iff.mp hy.symm with ⟨hcap, _⟩ | ⟨hcap, _⟩
        · set r := Classical.choose hNW
          obtain ⟨hr, hrx, hle_r⟩ := Classical.choose_spec hNW
          have hlo_r : lo_NW < y := by dsimp only [base] at hlo; rwa [min_eq_left hle_r] at hlo
          exact (hc_NW r hr hrx hle_r hlo_r hcap.ge).2 hcap.symm
        · exact hres.2 hcap.symm
      · simp only [hNW, hNE, ↓reduceDIte] at hy
        rcases max_eq_iff.mp hy.symm with ⟨hcap, _⟩ | ⟨hcap, _⟩
        · omega
        · exact hres.2 hcap.symm
    · simp only [hNE, ↓reduceDIte] at h2
      exfalso; exact absurd hlo (not_lt.mpr h2)

lemma topDiamondEnv_plateau_neighbors_gen {m : ℕ} {ξ : (ℤ × ℤ) → SiteState}
    {x_L x_R y_topL y_topR : ℤ}
    {R_NW : ℕ} {x_NW y_NW yc_NW : ℕ → ℤ} {y_init_NW : ℤ}
    (hw_NW : IsBlockingWallSeg m ξ R_NW x_NW y_NW yc_NW y_init_NW)
    (hy_init_NW : y_init_NW < y_NW 0)
    {R_NE : ℕ} {u_NE y_NE yc_NE : ℕ → ℤ} {y_init_NE : ℤ}
    (hw_NE : IsBlockingWallSeg m (negFstCfg ξ) R_NE u_NE y_NE yc_NE y_init_NE)
    (hy_init_NE : y_init_NE < y_NE 0)
    (hxL_NW : x_L + (m : ℤ) ≤ x_NW 0) (hxR_NE : -u_NE 0 + (m : ℤ) ≤ x_R)
    (hxR_NW : x_R < x_NW R_NW) (hxL_NE : -u_NE R_NE < x_L)
    {x : ℤ} (hx1 : x_L < x) (hx2 : x < x_R)
    (hyL_lt : x - 1 = x_L → y_init_NW ≤ y_topL)
    (hyR_lt : x + 1 = x_R → y_init_NE ≤ y_topR) :
    let vy := topDiamondMin x_L x_R y_topL y_topR R_NW x_NW y_NW y_init_NW
      R_NE u_NE y_NE y_init_NE x
    vy ≤ topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE (x - 1) ∧
    vy ≤ topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE (x + 1) := by
  classical
  intro vy
  have hm5 := hw_NW.hm5
  dsimp only [vy, topDiamondMin]
  simp only [hx1.ne', hx2.ne, ↓reduceIte]
  set lo_NW_x := loWallFn R_NW x_NW y_NW y_init_NW x
  set lo_NE_x := loWallFn R_NE u_NE y_NE y_init_NE (-x)
  constructor
  · by_cases hxL1 : x - 1 = x_L
    · rw [hxL1, topDiamondEnv_eq_xL]
      have hx_le : x ≤ x_NW 0 := by omega
      have hlo : lo_NW_x = y_init_NW := loWallFn_of_le_zero hw_NW hx_le
      exact le_trans (min_le_left _ _) (by rw [hlo]; exact hyL_lt hxL1)
    · have hx1_gt : x_L < x - 1 := by omega
      have hx1_lt : x - 1 < x_R := by omega
      set lo_NW_m := loWallFn R_NW x_NW y_NW y_init_NW (x - 1)
      set lo_NE_m := loWallFn R_NE u_NE y_NE y_init_NE (-(x - 1))
      have hNW_mono : lo_NW_m ≤ lo_NW_x := loWallFn_le_of_le hw_NW hy_init_NW (by omega)
      have hNE_mono : lo_NE_x ≤ lo_NE_m := loWallFn_le_of_le hw_NE hy_init_NE (by omega)
      by_cases hjump : min lo_NW_x lo_NE_x ≤ min lo_NW_m lo_NE_m
      · refine le_trans hjump ?_
        have hm := topDiamondMin_le_topDiamondEnv hw_NW hy_init_NW
          (x_L := x_L) (x_R := x_R) (y_topL := y_topL) (y_topR := y_topR)
          (R_NE := R_NE) (u_NE := u_NE) (y_NE := y_NE) (yc_NE := yc_NE) (y_init_NE := y_init_NE)
          (x := x - 1)
        simpa [lo_NW_m, lo_NE_m, topDiamondMin, hx1_gt.ne', hx1_lt.ne] using hm
      · have hlt_m : lo_NW_m < lo_NW_x ∧ lo_NW_m < lo_NE_m := by omega
        rcases loWallFn_cases_of_lt_xR hw_NW (show x - 1 < x_NW R_NW by omega) with
          ⟨hx_le0, hlo_eq⟩ | ⟨r, hrR, hxr1, hxr2, hlo_eq⟩
        · have hx_gt0 : x_NW 0 < x := by
            by_contra hle0
            have := loWallFn_of_le_zero hw_NW (show x ≤ x_NW 0 by omega)
            change lo_NW_x = y_init_NW at this
            omega
          have hxm : x - 1 = x_NW 0 := by omega
          have hcap : lo_NW_m ≤ lo_NE_m := hlt_m.2.le
          have hchoose : ∃ r ≤ R_NW, x_NW r = x - 1 ∧ lo_NW_m ≤ lo_NE_m :=
            ⟨0, Nat.zero_le R_NW, hxm.symm, hcap⟩
          have hr_eq : Classical.choose hchoose = 0 := by
            have hsp := (Classical.choose_spec hchoose).2.1
            by_contra hne0
            have h0lt : 0 < Classical.choose hchoose := Nat.pos_of_ne_zero hne0
            have := x_w_strictMono hw_NW h0lt (Classical.choose_spec hchoose).1
            omega
          have hlo_x : lo_NW_x ≤ y_NW 0 := by
            rcases Nat.eq_zero_or_pos R_NW with rfl | hRpos
            · omega
            · rw [show lo_NW_x = y_NW 0 from
                loWallFn_of_gt_le hw_NW hRpos (by omega) (by
                  have := hw_NW.x_step 0 hRpos; omega)]
          have hy_le : min lo_NW_x lo_NE_x ≤ yc_NW 0 :=
            le_trans (min_le_left _ _) (le_trans hlo_x (hw_NW.y_lt_yc 0 (Nat.zero_le _)).le)
          simp only [topDiamondEnv, hx1_gt.ne', hx1_lt.ne, ↓reduceIte]
          refine le_trans hy_le (le_max_of_le_left ?_)
          dsimp only [lo_NW_m, lo_NE_m] at hchoose
          simp only [hchoose, hr_eq, ↓reduceDIte]
          exact le_rfl
        · have hxm_le : x_NW (r + 1) < x := by
            by_contra hle
            have := loWallFn_of_gt_le hw_NW hrR (x := x) (by omega) (by omega)
            change lo_NW_x = y_NW r at this
            rw [this] at hlt_m
            exact absurd hlt_m.1 (by omega)
          have hxm : x - 1 = x_NW (r + 1) := by omega
          have hcap : lo_NW_m ≤ lo_NE_m := hlt_m.2.le
          have hchoose : ∃ k ≤ R_NW, x_NW k = x - 1 ∧ lo_NW_m ≤ lo_NE_m :=
            ⟨r + 1, by omega, hxm.symm, hcap⟩
          have hr_eq : Classical.choose hchoose = r + 1 := by
            have hsp := Classical.choose_spec hchoose
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := x_w_strictMono hw_NW hlt (by omega)
              omega
            · have := x_w_strictMono hw_NW hgt hsp.1
              omega
          have hlo_x : lo_NW_x ≤ y_NW (r + 1) := by
            rcases Nat.eq_or_lt_of_le (show r + 1 ≤ R_NW by omega) with heq | hr1R
            · rw [heq] at hxm; omega
            · rw [show lo_NW_x = y_NW (r + 1) from
                loWallFn_of_gt_le hw_NW hr1R (by omega) (by
                  have := hw_NW.x_step (r + 1) hr1R; omega)]
          have hy_le : min lo_NW_x lo_NE_x ≤ yc_NW (r + 1) :=
            le_trans (min_le_left _ _) (le_trans hlo_x (hw_NW.y_lt_yc (r + 1) (by omega)).le)
          simp only [topDiamondEnv, hx1_gt.ne', hx1_lt.ne, ↓reduceIte]
          refine le_trans hy_le (le_max_of_le_left ?_)
          dsimp only [lo_NW_m, lo_NE_m] at hchoose
          simp only [hchoose, hr_eq, ↓reduceDIte]
          exact le_rfl
  · by_cases hxR1 : x + 1 = x_R
    · rw [hxR1, topDiamondEnv_eq_xR x_L x_R y_topL y_topR (by omega)]
      have hx_le : -(x) ≤ u_NE 0 := by omega
      have hlo : lo_NE_x = y_init_NE := loWallFn_of_le_zero hw_NE hx_le
      exact le_trans (min_le_right _ _) (by rw [hlo]; exact hyR_lt hxR1)
    · have hx1_gt : x_L < x + 1 := by omega
      have hx1_lt : x + 1 < x_R := by omega
      set lo_NW_p := loWallFn R_NW x_NW y_NW y_init_NW (x + 1)
      set lo_NE_p := loWallFn R_NE u_NE y_NE y_init_NE (-(x + 1))
      have hNW_mono : lo_NW_x ≤ lo_NW_p := loWallFn_le_of_le hw_NW hy_init_NW (by omega)
      have hNE_mono : lo_NE_p ≤ lo_NE_x := loWallFn_le_of_le hw_NE hy_init_NE (by omega)
      by_cases hjump : min lo_NW_x lo_NE_x ≤ min lo_NW_p lo_NE_p
      · refine le_trans hjump ?_
        have hm := topDiamondMin_le_topDiamondEnv hw_NW hy_init_NW
          (x_L := x_L) (x_R := x_R) (y_topL := y_topL) (y_topR := y_topR)
          (R_NE := R_NE) (u_NE := u_NE) (y_NE := y_NE) (yc_NE := yc_NE) (y_init_NE := y_init_NE)
          (x := x + 1)
        simpa [lo_NW_p, lo_NE_p, topDiamondMin, hx1_gt.ne', hx1_lt.ne] using hm
      · have hlt_p : lo_NE_p < lo_NE_x ∧ lo_NE_p < lo_NW_p := by omega
        rcases loWallFn_cases_of_lt_xR hw_NE (show -(x + 1) < u_NE R_NE by omega) with
          ⟨hx_le0, hlo_eq⟩ | ⟨s, hsR, hxs1, hxs2, hlo_eq⟩
        · have hx_gt0 : u_NE 0 < -x := by
            by_contra hle0
            have := loWallFn_of_le_zero hw_NE (show -x ≤ u_NE 0 by omega)
            change lo_NE_x = y_init_NE at this
            omega
          have hxm : -(x + 1) = u_NE 0 := by omega
          have hxm' : -u_NE 0 = x + 1 := by omega
          have hcap : lo_NE_p ≤ lo_NW_p := hlt_p.2.le
          have hchoose : ∃ s ≤ R_NE, -u_NE s = x + 1 ∧ lo_NE_p ≤ lo_NW_p :=
            ⟨0, Nat.zero_le R_NE, hxm', hcap⟩
          have hs_eq : Classical.choose hchoose = 0 := by
            have hsp := (Classical.choose_spec hchoose).2.1
            by_contra hne0
            have h0lt : 0 < Classical.choose hchoose := Nat.pos_of_ne_zero hne0
            have := x_w_strictMono hw_NE h0lt (Classical.choose_spec hchoose).1
            omega
          have hlo_x : lo_NE_x ≤ y_NE 0 := by
            rcases Nat.eq_zero_or_pos R_NE with rfl | hRpos
            · omega
            · rw [show lo_NE_x = y_NE 0 from
                loWallFn_of_gt_le hw_NE hRpos (by omega) (by
                  have := hw_NE.x_step 0 hRpos; omega)]
          have hy_le : min lo_NW_x lo_NE_x ≤ yc_NE 0 :=
            le_trans (min_le_right _ _) (le_trans hlo_x (hw_NE.y_lt_yc 0 (Nat.zero_le _)).le)
          simp only [topDiamondEnv, hx1_gt.ne', hx1_lt.ne, ↓reduceIte]
          refine le_trans hy_le (le_max_of_le_right ?_)
          dsimp only [lo_NW_p, lo_NE_p] at hchoose
          simp only [hchoose, hs_eq, ↓reduceDIte]
          exact le_rfl
        · have hxm_le : u_NE (s + 1) < -x := by
            by_contra hle
            have := loWallFn_of_gt_le hw_NE hsR (x := -x) (by omega) (by omega)
            change lo_NE_x = y_NE s at this
            rw [this] at hlt_p
            exact absurd hlt_p.1 (by omega)
          have hxm' : -u_NE (s + 1) = x + 1 := by omega
          have hcap : lo_NE_p ≤ lo_NW_p := hlt_p.2.le
          have hchoose : ∃ k ≤ R_NE, -u_NE k = x + 1 ∧ lo_NE_p ≤ lo_NW_p :=
            ⟨s + 1, by omega, hxm', hcap⟩
          have hs_eq : Classical.choose hchoose = s + 1 := by
            have hsp := Classical.choose_spec hchoose
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := x_w_strictMono hw_NE hlt (by omega)
              omega
            · have := x_w_strictMono hw_NE hgt hsp.1
              omega
          have hlo_x : lo_NE_x ≤ y_NE (s + 1) := by
            rcases Nat.eq_or_lt_of_le (show s + 1 ≤ R_NE by omega) with heq | hs1R
            · rw [heq] at hxm'; omega
            · rw [show lo_NE_x = y_NE (s + 1) from
                loWallFn_of_gt_le hw_NE hs1R (by omega) (by
                  have := hw_NE.x_step (s + 1) hs1R; omega)]
          have hy_le : min lo_NW_x lo_NE_x ≤ yc_NE (s + 1) :=
            le_trans (min_le_right _ _) (le_trans hlo_x (hw_NE.y_lt_yc (s + 1) (by omega)).le)
          simp only [topDiamondEnv, hx1_gt.ne', hx1_lt.ne, ↓reduceIte]
          refine le_trans hy_le (le_max_of_le_right ?_)
          dsimp only [lo_NW_p, lo_NE_p] at hchoose
          simp only [hchoose, hs_eq, ↓reduceDIte]
          exact le_rfl

lemma loWallFn_ball_unocc {m : ℕ} {ξ : (ℤ × ℤ) → SiteState} (hm19 : 19 ≤ m)
    {x_L x_R : ℤ} {R : ℕ} {x_w y_w y_c : ℕ → ℤ} {y_init : ℤ}
    (hw : IsBlockingWallSeg m ξ R x_w y_w y_c y_init) (hy_init : y_init < y_w 0)
    (h_init_horiz : ∀ w : ℤ × ℤ, x_L - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ x_w 0 + (m / 2 : ℕ) →
      (w.2 - y_init).natAbs ≤ m / 2 → ξ w ≠ .occupied)
    (hxR : x_R < x_w R)
    {vx vy wx wy : ℤ} (hvx1 : x_L ≤ vx) (hvx2 : vx ≤ x_R)
    (hvy_lo : loWallFn R x_w y_w y_init vx ≤ vy)
    (hvy_hi : vy ≤ loWallFn R x_w y_w y_init vx ∨
      ∃ r ≤ R, x_w r = vx ∧ loWallFn R x_w y_w y_init vx ≤ vy ∧ vy ≤ y_c r)
    (hwx1 : x_L ≤ wx) (hwx2 : wx ≤ x_R)
    (hd : lInfDistZ2 (vx, vy) (wx, wy) ≤ 9)
    (hwy : wy ≤ loWallFn R x_w y_w y_init wx ∨
      ∃ r' ≤ R, x_w r' = wx ∧ loWallFn R x_w y_w y_init wx < wy ∧ wy ≤ y_c r') :
    ξ (wx, wy) ≠ .occupied := by
  have hm5 := hw.hm5
  have hdx : (wx - vx).natAbs ≤ 9 := by
    have h := hd; rw [lInfDistZ2_def] at h
    have h1 := (max_le_iff.mp h).1; dsimp at h1; omega
  have hdy : (wy - vy).natAbs ≤ 9 := by
    have h := hd; rw [lInfDistZ2_def] at h
    have h2 := (max_le_iff.mp h).2; dsimp at h2; omega
  have hm_half : 9 ≤ m / 2 := by omega
  rcases hwy with hwy_lo | ⟨r', hr'R, rfl, hwy_gt, hwy_hi⟩
  · rcases loWallFn_cases_of_lt_xR hw (lt_of_le_of_lt hwx2 hxR) with
      ⟨hwx0, hlo_w⟩ | ⟨r', hr'R, hxr1, hxr2, hlo_w⟩
    · rw [hlo_w] at hwy_lo
      rcases loWallFn_cases_of_lt_xR hw (lt_of_le_of_lt hvx2 hxR) with
        ⟨hvx0, hlo_v⟩ | ⟨r, hrR, hvr1, hvr2, hlo_v⟩
      · rcases hvy_hi with hle | ⟨r, hrR, hrx, _, hrc⟩
        · rw [hlo_v] at hvy_lo hle
          have hvy_eq : vy = y_init := le_antisymm hle hvy_lo
          subst hvy_eq
          exact h_init_horiz (wx, wy) (by omega) (by omega) (by omega)
        · have hr0 : r = 0 := by
            by_contra hr_ne
            have := x_w_strictMono hw (Nat.pos_of_ne_zero hr_ne) hrR
            omega
          subst hr0; subst hrx
          rw [loWallFn_of_le_zero hw le_rfl] at hvy_lo
          have hyc0 := hw.y_init_lt_yc0
          exact hw.vert_unocc 0 (Nat.zero_le R) (wx, wy) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)
      · have hr0 : r = 0 := by
          by_contra hr_ne
          have h1R : 1 ≤ R := by omega
          have hstep0 : x_w 0 + (m : ℤ) ≤ x_w 1 := by
            have := hw.x_step 0 h1R; rwa [zero_add] at this
          have hmono := x_w_mono hw (by omega : 1 ≤ r) hrR.le
          omega
        subst hr0
        rw [zero_add] at hvr2
        have hvy_eq : vy = y_w 0 := by
          rcases hvy_hi with hle | ⟨r₂, hr₂R, hr₂x, _, _⟩
          · rw [hlo_v] at hvy_lo hle; exact le_antisymm hle hvy_lo
          · rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂pos
            · omega
            · have h1R : 1 ≤ R := by omega
              have hstep0 : x_w 0 + (m : ℤ) ≤ x_w 1 := by
                have := hw.x_step 0 h1R; rwa [zero_add] at this
              have hmono := x_w_mono hw (by omega : 1 ≤ r₂) hr₂R
              omega
        have hyc0 := hw.y_init_lt_yc0
        exact hw.vert_unocc 0 (Nat.zero_le R) (wx, wy) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)
    · rw [hlo_w] at hwy_lo
      have hstep_r' := hw.x_step r' hr'R
      have hystep_r' := hw.y_step r' hr'R
      have hyc_r' := hw.y_lt_yc r' hr'R.le
      have hyc_succ := hw.y_lt_yc (r' + 1) hr'R
      rcases lt_trichotomy vx (x_w r') with hlt | heq | hgt
      · have hvy_base : (if r' = 0 then y_init else y_w (r' - 1)) ≤ vy := by
          rcases Nat.eq_zero_or_pos r' with rfl | hr'pos
          · rw [loWallFn_of_le_zero hw hlt.le] at hvy_lo; exact hvy_lo
          · have hne : r' ≠ 0 := hr'pos.ne'
            simp only [hne, ↓reduceIte]
            have hstep_prev := hw.x_step (r' - 1) (by omega)
            have hlt1 : r' - 1 < R := by omega
            have hreq : r' - 1 + 1 = r' := by omega
            rw [hreq] at hstep_prev
            have hlo_v := loWallFn_of_gt_le hw hlt1 (x := vx) (by omega)
              (by rw [hreq]; exact hlt.le)
            rwa [hlo_v] at hvy_lo
        exact hw.vert_unocc r' hr'R.le (wx, wy) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)
      · subst heq
        have hlo_eq := loWallFn_at_x_w_eq hw hr'R.le
        rw [hlo_eq] at hvy_lo
        exact hw.vert_unocc r' hr'R.le (wx, wy) (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega)
      · rcases lt_trichotomy vx (x_w (r' + 1)) with hlt2 | heq2 | hgt2
        · have hlo_v := loWallFn_of_gt_le hw hr'R hgt hlt2.le
          have hvy_eq : vy = y_w r' := by
            rcases hvy_hi with hle | ⟨r₂, hr₂R, hr₂x, _, _⟩
            · rw [hlo_v] at hvy_lo hle; exact le_antisymm hle hvy_lo
            · exfalso
              rcases le_or_gt r₂ r' with hle | hgt_r
              · have := x_w_mono hw hle hr'R.le; omega
              · have := x_w_mono hw (by omega : r' + 1 ≤ r₂) hr₂R; omega
          exact hw.horiz_unocc r' hr'R (wx, wy) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)
        · obtain rfl : vx = x_w (r' + 1) := heq2
          have hlo_eq := loWallFn_at_x_w_eq hw (show r' + 1 ≤ R by omega)
          have hne : r' + 1 ≠ 0 := by omega
          have hr1_eq : r' + 1 - 1 = r' := Nat.add_sub_cancel r' 1
          simp only [hne, hr1_eq, ↓reduceIte] at hlo_eq
          rw [hlo_eq] at hvy_lo
          refine hw.vert_unocc (r' + 1) (by omega) (wx, wy) (by dsimp; omega) ?_
            (by dsimp; omega)
          simp only [hne, hr1_eq, ↓reduceIte]
          dsimp
          clear hvy_hi
          omega
        · exfalso
          have hr1_lt : r' + 1 < R := by
            by_contra hge
            have hreq : r' + 1 = R := by omega
            rw [hreq] at hgt2
            omega
          have hstep_next := hw.x_step (r' + 1) hr1_lt
          have hlo_v := loWallFn_of_gt_le hw hr1_lt hgt2 (by omega)
          rw [hlo_v] at hvy_lo
          omega
  · have hlo_eq := loWallFn_at_x_w_eq hw hr'R
    rw [hlo_eq] at hwy_gt
    exact hw.vert_unocc r' hr'R (x_w r', wy) (by simp) (by dsimp; omega) hwy_hi

lemma topDiamondEnv_ball_unocc {m : ℕ} {ξ : (ℤ × ℤ) → SiteState} (hm19 : 19 ≤ m)
    {x_L x_R y_topL y_topR : ℤ}
    {R_NW : ℕ} {x_NW y_NW yc_NW : ℕ → ℤ} {y_init_NW : ℤ}
    (hw_NW : IsBlockingWallSeg m ξ R_NW x_NW y_NW yc_NW y_init_NW)
    (hy_init_NW : y_init_NW < y_NW 0)
    (h_init_NW : ∀ w : ℤ × ℤ, x_L - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ x_NW 0 + (m / 2 : ℕ) →
      (w.2 - y_init_NW).natAbs ≤ m / 2 → ξ w ≠ .occupied)
    (hxR_NW : x_R < x_NW R_NW)
    {R_NE : ℕ} {u_NE y_NE yc_NE : ℕ → ℤ} {y_init_NE : ℤ}
    (hw_NE : IsBlockingWallSeg m (negFstCfg ξ) R_NE u_NE y_NE yc_NE y_init_NE)
    (hy_init_NE : y_init_NE < y_NE 0)
    (h_init_NE : ∀ w : ℤ × ℤ, -x_R - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ u_NE 0 + (m / 2 : ℕ) →
      (w.2 - y_init_NE).natAbs ≤ m / 2 → negFstCfg ξ w ≠ .occupied)
    (hxL_NE : -x_L < u_NE R_NE)
    {vx vy wx wy : ℤ} (hvx1 : x_L < vx) (hvx2 : vx < x_R)
    (hvy_lo : topDiamondMin x_L x_R y_topL y_topR R_NW x_NW y_NW y_init_NW
      R_NE u_NE y_NE y_init_NE vx ≤ vy)
    (hvy_hi : vy ≤ topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE vx)
    (hwx1 : x_L < wx) (hwx2 : wx < x_R)
    (hwy_hi : wy ≤ topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE wx)
    (hd : lInfDistZ2 (vx, vy) (wx, wy) ≤ 9) :
    ξ (wx, wy) ≠ .occupied := by
  classical
  set lo_NW_w := loWallFn R_NW x_NW y_NW y_init_NW wx
  set lo_NE_w := loWallFn R_NE u_NE y_NE y_init_NE (-wx)
  by_cases hspike_w : min lo_NW_w lo_NE_w < wy
  · exact (topDiamondEnv_strict_spike_unocc hw_NW hw_NE hwx1 hwx2 hspike_w hwy_hi).1
  · have hwy_NW : wy ≤ lo_NW_w := le_trans (not_lt.mp hspike_w) (min_le_left _ _)
    have hwy_NE : wy ≤ lo_NE_w := le_trans (not_lt.mp hspike_w) (min_le_right _ _)
    set lo_NW_v := loWallFn R_NW x_NW y_NW y_init_NW vx
    set lo_NE_v := loWallFn R_NE u_NE y_NE y_init_NE (-vx)
    simp only [topDiamondMin, topDiamondEnv, hvx1.ne', hvx2.ne, ↓reduceIte] at hvy_lo hvy_hi
    have hd_neg : lInfDistZ2 (-vx, vy) (-wx, wy) ≤ 9 := by
      rw [lInfDistZ2_def] at hd ⊢; omega
    by_cases hspike_v : vy ≤ min lo_NW_v lo_NE_v
    · have hvy_eq : vy = min lo_NW_v lo_NE_v := le_antisymm hspike_v hvy_lo
      rcases le_total lo_NW_v lo_NE_v with hle | hle
      · rw [min_eq_left hle] at hvy_eq
        exact loWallFn_ball_unocc hm19 hw_NW hy_init_NW h_init_NW hxR_NW
          hvx1.le hvx2.le hvy_eq.ge (Or.inl hvy_eq.le) hwx1.le hwx2.le hd (Or.inl hwy_NW)
      · rw [min_eq_right hle] at hvy_eq
        have hne := loWallFn_ball_unocc hm19 hw_NE hy_init_NE h_init_NE hxL_NE
          (vx := -vx) (vy := vy) (wx := -wx) (wy := wy)
          (by omega) (by omega) hvy_eq.ge (Or.inl hvy_eq.le) (by omega) (by omega)
          hd_neg (Or.inl hwy_NE)
        intro hocc; apply hne; rw [negFstCfg_apply, neg_neg]; exact hocc
    · have hgt_v : min lo_NW_v lo_NE_v < vy := not_le.mp hspike_v
      rcases le_max_iff.mp hvy_hi with h1 | h2
      · by_cases hNW : ∃ r ≤ R_NW, x_NW r = vx ∧ lo_NW_v ≤ lo_NE_v
        · dsimp only [lo_NW_v, lo_NE_v] at hNW
          simp only [hNW, ↓reduceDIte] at h1
          set r := Classical.choose hNW
          obtain ⟨hr, hrx, hle⟩ := Classical.choose_spec hNW
          have hlo_v : lo_NW_v ≤ vy := by rwa [min_eq_left hle] at hvy_lo
          exact loWallFn_ball_unocc hm19 hw_NW hy_init_NW h_init_NW hxR_NW
            hvx1.le hvx2.le hlo_v (Or.inr ⟨r, hr, hrx, hlo_v, h1⟩)
            hwx1.le hwx2.le hd (Or.inl hwy_NW)
        · dsimp only [lo_NW_v, lo_NE_v] at hNW
          simp only [hNW, ↓reduceDIte] at h1
          exact absurd h1 hspike_v
      · by_cases hNE : ∃ s ≤ R_NE, -u_NE s = vx ∧ lo_NE_v ≤ lo_NW_v
        · dsimp only [lo_NW_v, lo_NE_v] at hNE
          simp only [hNE, ↓reduceDIte] at h2
          set s := Classical.choose hNE
          obtain ⟨hs, hsx, hle⟩ := Classical.choose_spec hNE
          have hlo_v : lo_NE_v ≤ vy := by rwa [min_eq_right hle] at hvy_lo
          have hne := loWallFn_ball_unocc hm19 hw_NE hy_init_NE h_init_NE hxL_NE
            (vx := -vx) (vy := vy) (wx := -wx) (wy := wy)
            (by omega) (by omega) hlo_v (Or.inr ⟨s, hs, by dsimp only [s]; omega, hlo_v, h2⟩)
            (by omega) (by omega) hd_neg (Or.inl hwy_NE)
          intro hocc; apply hne; rw [negFstCfg_apply, neg_neg]; exact hocc
        · dsimp only [lo_NW_v, lo_NE_v] at hNE
          simp only [hNE, ↓reduceDIte] at h2
          exact absurd h2 hspike_v

private lemma topDiamondEnv_lt_cap_left {m : ℕ} {ξ : (ℤ × ℤ) → SiteState}
    {x_L x_R y_topL y_topR : ℤ}
    {R_NW : ℕ} {x_NW y_NW yc_NW : ℕ → ℤ} {y_init_NW : ℤ}
    (hw_NW : IsBlockingWallSeg m ξ R_NW x_NW y_NW yc_NW y_init_NW)
    (hxL_NW : x_L + (m / 2 : ℕ) < x_NW 0)
    {R_NE : ℕ} {u_NE y_NE yc_NE : ℕ → ℤ} {y_init_NE : ℤ}
    (hw_NE : IsBlockingWallSeg m (negFstCfg ξ) R_NE u_NE y_NE yc_NE y_init_NE)
    (hy_init_NE : y_init_NE < y_NE 0)
    (hy_topL_lo : y_init_NW < y_topL)
    (hy_topL_hi : y_topL < loWallFn R_NE u_NE y_NE y_init_NE (-(x_L + (m / 2 : ℕ))))
    {x : ℤ} (hx2 : x ≤ x_L + (m / 2 : ℕ)) (hxR : x < x_R) :
    topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE x ≤ y_topL := by
  classical
  by_cases hL : x = x_L
  · rw [hL, topDiamondEnv_eq_xL]
  · simp only [topDiamondEnv, hL, hxR.ne, ↓reduceIte]
    have hNW_eq : loWallFn R_NW x_NW y_NW y_init_NW x = y_init_NW :=
      loWallFn_of_le_zero hw_NW (by omega)
    have hNE_ge : y_topL < loWallFn R_NE u_NE y_NE y_init_NE (-x) :=
      lt_of_lt_of_le hy_topL_hi (loWallFn_le_of_le hw_NE hy_init_NE (by omega))
    have hno_NW : ¬ ∃ r ≤ R_NW, x_NW r = x ∧
        loWallFn R_NW x_NW y_NW y_init_NW x ≤ loWallFn R_NE u_NE y_NE y_init_NE (-x) := by
      rintro ⟨r, hr, hrx, _⟩
      have := x_w_mono hw_NW (Nat.zero_le r) hr
      omega
    have hno_NE : ¬ ∃ s ≤ R_NE, -u_NE s = x ∧
        loWallFn R_NE u_NE y_NE y_init_NE (-x) ≤ loWallFn R_NW x_NW y_NW y_init_NW x := by
      rintro ⟨_, _, _, hle⟩
      omega
    rw [hNW_eq] at hno_NW hno_NE
    rw [hNW_eq]
    simp only [hno_NW, hno_NE, ↓reduceDIte]
    rw [max_self]
    exact le_trans (min_le_left _ _) hy_topL_lo.le

private lemma topDiamondEnv_lt_cap_right {m : ℕ} {ξ : (ℤ × ℤ) → SiteState}
    {x_L x_R y_topL y_topR : ℤ}
    {R_NW : ℕ} {x_NW y_NW yc_NW : ℕ → ℤ} {y_init_NW : ℤ}
    (hw_NW : IsBlockingWallSeg m ξ R_NW x_NW y_NW yc_NW y_init_NW)
    (hy_init_NW : y_init_NW < y_NW 0)
    {R_NE : ℕ} {u_NE y_NE yc_NE : ℕ → ℤ} {y_init_NE : ℤ}
    (hw_NE : IsBlockingWallSeg m (negFstCfg ξ) R_NE u_NE y_NE yc_NE y_init_NE)
    (hxR_NE : x_R - (m / 2 : ℕ) > -u_NE 0)
    (hy_topR_lo : y_init_NE < y_topR)
    (hy_topR_hi : y_topR < loWallFn R_NW x_NW y_NW y_init_NW (x_R - (m / 2 : ℕ)))
    {x : ℤ} (hx1 : x_R - (m / 2 : ℕ) ≤ x) (hxL : x_L < x) :
    topDiamondEnv x_L x_R y_topL y_topR R_NW x_NW y_NW yc_NW y_init_NW
      R_NE u_NE y_NE yc_NE y_init_NE x ≤ y_topR := by
  classical
  by_cases hR : x = x_R
  · rw [hR, topDiamondEnv_eq_xR x_L x_R y_topL y_topR (by omega)]
  · simp only [topDiamondEnv, hxL.ne', hR, ↓reduceIte]
    have hNE_eq : loWallFn R_NE u_NE y_NE y_init_NE (-x) = y_init_NE :=
      loWallFn_of_le_zero hw_NE (by omega)
    have hNW_ge : y_topR < loWallFn R_NW x_NW y_NW y_init_NW x :=
      lt_of_lt_of_le hy_topR_hi (loWallFn_le_of_le hw_NW hy_init_NW hx1)
    have hno_NW : ¬ ∃ r ≤ R_NW, x_NW r = x ∧
        loWallFn R_NW x_NW y_NW y_init_NW x ≤ loWallFn R_NE u_NE y_NE y_init_NE (-x) := by
      rintro ⟨_, _, _, hle⟩
      omega
    have hno_NE : ¬ ∃ s ≤ R_NE, -u_NE s = x ∧
        loWallFn R_NE u_NE y_NE y_init_NE (-x) ≤ loWallFn R_NW x_NW y_NW y_init_NW x := by
      rintro ⟨s, hs, hsx, _⟩
      have := x_w_mono hw_NE (Nat.zero_le s) hs
      omega
    rw [hNE_eq] at hno_NW hno_NE
    rw [hNE_eq]
    simp only [hno_NW, hno_NE, ↓reduceDIte]
    rw [max_self]
    exact le_trans (min_le_right _ _) hy_topR_lo.le

/-- **Finite Sealed-Tail Diamond Blocking Theorem (`main.tex:504-518`)**:
given four quadrant `IsBlockingWallSeg` segments (NW under `ξ`, NE under `negFstCfg ξ`, SW under
`negSndCfg ξ`, SE under `negFstNegSndCfg ξ`) stitched between closed side-bar caps `(x_L, y_botL)`,
`(x_L, y_topL)`, `(x_R, y_botR)`, `(x_R, y_topR)`, if no `19 × 19` lattice square inside the
diamond bounding box contains `6` initially occupied sites of `ξ`, then
`EventuallyVertAugOccupied ξ (0, 0)` forces an initially occupied site of `ξ` inside `[-8, 8]^2`.
-/
theorem exists_sealed_diamond_blocking {m : ℕ} {ξ : (ℤ × ℤ) → SiteState} (hm19 : 19 ≤ m)
    {x_L x_R y_topL y_topR y_botL y_botR y_bot_bound y_top_bound : ℤ}
    (hxLR : x_L + (m : ℤ) ≤ x_R)
    {R_NW : ℕ} {x_NW y_NW yc_NW : ℕ → ℤ} {y_init_NW : ℤ}
    (hw_NW : IsBlockingWallSeg m ξ R_NW x_NW y_NW yc_NW y_init_NW)
    (hy_init_NW : y_init_NW < y_NW 0)
    (hxL_NW : x_L + (m : ℤ) ≤ x_NW 0) (hxR_NW : x_R < x_NW R_NW)
    (h_init_NW : ∀ w : ℤ × ℤ, x_L - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ x_NW 0 + (m / 2 : ℕ) →
      (w.2 - y_init_NW).natAbs ≤ m / 2 → ξ w ≠ .occupied)
    {R_NE : ℕ} {u_NE y_NE yc_NE : ℕ → ℤ} {y_init_NE : ℤ}
    (hw_NE : IsBlockingWallSeg m (negFstCfg ξ) R_NE u_NE y_NE yc_NE y_init_NE)
    (hy_init_NE : y_init_NE < y_NE 0)
    (hxR_NE : -u_NE 0 + (m : ℤ) ≤ x_R) (hxL_NE : -u_NE R_NE < x_L)
    (h_init_NE : ∀ w : ℤ × ℤ, -x_R - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ u_NE 0 + (m / 2 : ℕ) →
      (w.2 - y_init_NE).natAbs ≤ m / 2 → negFstCfg ξ w ≠ .occupied)
    {R_SW : ℕ} {x_SW y_SW yc_SW : ℕ → ℤ} {y_init_SW : ℤ}
    (hw_SW : IsBlockingWallSeg m (negSndCfg ξ) R_SW x_SW y_SW yc_SW y_init_SW)
    (hy_init_SW : y_init_SW < y_SW 0)
    (hxL_SW : x_L + (m : ℤ) ≤ x_SW 0) (hxR_SW : x_R < x_SW R_SW)
    (h_init_SW : ∀ w : ℤ × ℤ, x_L - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ x_SW 0 + (m / 2 : ℕ) →
      (w.2 - y_init_SW).natAbs ≤ m / 2 → negSndCfg ξ w ≠ .occupied)
    {R_SE : ℕ} {u_SE y_SE yc_SE : ℕ → ℤ} {y_init_SE : ℤ}
    (hw_SE : IsBlockingWallSeg m (negFstNegSndCfg ξ) R_SE u_SE y_SE yc_SE y_init_SE)
    (hy_init_SE : y_init_SE < y_SE 0)
    (hxR_SE : -u_SE 0 + (m : ℤ) ≤ x_R) (hxL_SE : -u_SE R_SE < x_L)
    (h_init_SE : ∀ w : ℤ × ℤ, -x_R - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ u_SE 0 + (m / 2 : ℕ) →
      (w.2 - y_init_SE).natAbs ≤ m / 2 → negFstNegSndCfg ξ w ≠ .occupied)
    (hy_topL_lo : y_init_NW < y_topL)
    (hy_topL_hi : y_topL < loWallFn R_NE u_NE y_NE y_init_NE (-(x_L + (m / 2 : ℕ))))
    (hy_topR_lo : y_init_NE < y_topR)
    (hy_topR_hi : y_topR < loWallFn R_NW x_NW y_NW y_init_NW (x_R - (m / 2 : ℕ)))
    (hy_botL_lo : y_init_SW < -y_botL)
    (hy_botL_hi : -y_botL < loWallFn R_SE u_SE y_SE y_init_SE (-(x_L + (m / 2 : ℕ))))
    (hy_botR_lo : y_init_SE < -y_botR)
    (hy_botR_hi : -y_botR < loWallFn R_SW x_SW y_SW y_init_SW (x_R - (m / 2 : ℕ)))
    (hclose_topL : ξ (x_L, y_topL) = .closed) (hclose_botL : ξ (x_L, y_botL) = .closed)
    (hclose_topR : ξ (x_R, y_topR) = .closed) (hclose_botR : ξ (x_R, y_botR) = .closed)
    (hleft_bar : ∀ w : ℤ × ℤ, x_L ≤ w.1 → w.1 ≤ x_L + (m / 2 : ℕ) →
      y_botL ≤ w.2 → w.2 ≤ y_topL → ξ w ≠ .occupied)
    (hright_bar : ∀ w : ℤ × ℤ, x_R - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ x_R →
      y_botR ≤ w.2 → w.2 ≤ y_topR → ξ w ≠ .occupied)
    (hsep : ∀ x y : ℤ, x_L ≤ x → x ≤ x_R → x_L ≤ y → y ≤ x_R → (x - y).natAbs ≤ 1 →
      (-topDiamondMin x_L x_R (-y_botL) (-y_botR)
        R_SW x_SW y_SW y_init_SW R_SE u_SE y_SE y_init_SE x) + 2 ≤
      topDiamondMin x_L x_R y_topL y_topR
        R_NW x_NW y_NW y_init_NW R_NE u_NE y_NE y_init_NE y)
    (horigin : x_L ≤ 0 ∧ 0 ≤ x_R ∧
      -topDiamondEnv x_L x_R (-y_botL) (-y_botR)
        R_SW x_SW y_SW yc_SW y_init_SW R_SE u_SE y_SE yc_SE y_init_SE 0 ≤ 0 ∧
      0 ≤ topDiamondEnv x_L x_R y_topL y_topR
        R_NW x_NW y_NW yc_NW y_init_NW R_NE u_NE y_NE yc_NE y_init_NE 0)
    (hbound : ∀ x : ℤ, x_L ≤ x → x ≤ x_R →
      y_bot_bound ≤ -topDiamondEnv x_L x_R (-y_botL) (-y_botR)
        R_SW x_SW y_SW yc_SW y_init_SW R_SE u_SE y_SE yc_SE y_init_SE x ∧
      topDiamondEnv x_L x_R y_topL y_topR
        R_NW x_NW y_NW yc_NW y_init_NW R_NE u_NE y_NE yc_NE y_init_NE x ≤ y_top_bound)
    (hno6 : ∀ x₀ y₀ : ℤ, x_L - 18 ≤ x₀ → x₀ ≤ x_R → y_bot_bound - 18 ≤ y₀ → y₀ ≤ y_top_bound →
      ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ w = .occupied).card < 6)
    (hocc0 : EventuallyVertAugOccupied ξ (0, 0)) :
    ∃ u : ℤ × ℤ, lInfDistZ2 (0, 0) u ≤ 8 ∧ ξ u = .occupied := by
  classical
  let b_top : ℤ → ℤ := topDiamondEnv x_L x_R y_topL y_topR
    R_NW x_NW y_NW yc_NW y_init_NW R_NE u_NE y_NE yc_NE y_init_NE
  let b_min : ℤ → ℤ := topDiamondMin x_L x_R y_topL y_topR
    R_NW x_NW y_NW y_init_NW R_NE u_NE y_NE y_init_NE
  let b_bot_env : ℤ → ℤ := topDiamondEnv x_L x_R (-y_botL) (-y_botR)
    R_SW x_SW y_SW yc_SW y_init_SW R_SE u_SE y_SE yc_SE y_init_SE
  let b_bot_min : ℤ → ℤ := topDiamondMin x_L x_R (-y_botL) (-y_botR)
    R_SW x_SW y_SW y_init_SW R_SE u_SE y_SE y_init_SE
  let b_bot : ℤ → ℤ := fun x ↦ -b_bot_env x
  let b_bot_max : ℤ → ℤ := fun x ↦ -b_bot_min x
  let Ω : Finset (ℤ × ℤ) :=
    (Finset.Icc x_L x_R ×ˢ Finset.Icc y_bot_bound y_top_bound).filter
      fun w ↦ b_bot w.1 ≤ w.2 ∧ w.2 ≤ b_top w.1
  have hw_SE' : IsBlockingWallSeg m (negFstCfg (negSndCfg ξ)) R_SE u_SE y_SE yc_SE y_init_SE :=
    negFstNegSndCfg_eq_comp ξ ▸ hw_SE
  have h_init_SE' : ∀ w : ℤ × ℤ, -x_R - (m / 2 : ℕ) ≤ w.1 → w.1 ≤ u_SE 0 + (m / 2 : ℕ) →
      (w.2 - y_init_SE).natAbs ≤ m / 2 → negFstCfg (negSndCfg ξ) w ≠ .occupied := by
    simpa [← negFstNegSndCfg_eq_comp] using h_init_SE
  have hmem_Ω {w : ℤ × ℤ} :
      w ∈ Ω ↔ x_L ≤ w.1 ∧ w.1 ≤ x_R ∧ b_bot w.1 ≤ w.2 ∧ w.2 ≤ b_top w.1 := by
    simp only [Ω, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hb := hbound w.1 h1 h2
      exact ⟨⟨⟨h1, h2⟩, hb.1.trans h3, h4.trans hb.2⟩, h3, h4⟩
  have hmem_Ω_mk {x y : ℤ} :
      (x, y) ∈ Ω ↔ x_L ≤ x ∧ x ≤ x_R ∧ b_bot x ≤ y ∧ y ≤ b_top x := hmem_Ω
  let A : Set (ℤ × ℤ) := (Ω : Set (ℤ × ℤ))ᶜ
  let ξ_c : (ℤ × ℤ) → SiteState := overrideOn A .closed ξ
  have hξ_c_closed : ∀ w ∉ Ω, ξ_c w = .closed := fun w hw ↦ overrideOn_of_mem hw
  have hno6_c : ∀ x₀ y₀ : ℤ,
      ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ_c w = .occupied).card < 6 := by
    intro x₀ y₀
    by_contra hge
    have hge6 : 6 ≤ ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ_c w = .occupied).card := by omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega :
      0 < ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ_c w = .occupied).card)
    rw [Finset.mem_filter, mem_rectFinset_iff] at hw₀
    have hw₀_Ω : w₀ ∈ Ω := by
      by_contra hnot
      have hc := hξ_c_closed w₀ hnot
      rw [hc] at hw₀
      exact absurd hw₀.2 (by decide)
    have hw₀_m := hmem_Ω.mp hw₀_Ω
    have hbd := hbound w₀.1 hw₀_m.1 hw₀_m.2.1
    dsimp only [b_bot, b_bot_env, b_top] at hw₀_m
    have hsub : ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ_c w = .occupied) ⊆
        (rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ w = .occupied := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      by_cases hwΩ : w ∈ Ω
      · have heq : ξ_c w = ξ w := overrideOn_of_notMem (show w ∉ A by simpa [A] using hwΩ)
        exact heq ▸ hw.2
      · have hc := hξ_c_closed w hwΩ
        rw [hc] at hw
        exact absurd hw.2 (by decide)
    have hlt := hno6 x₀ y₀ (by omega) (by omega) (by omega) (by omega)
    have := Finset.card_le_card hsub
    omega
  have hdiam_lt_nine : ∀ {u v : ℤ × ℤ},
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧ mbpVertAugFinal ξ_c a = .occupied ∧
          mbpVertAugFinal ξ_c b = .occupied)
        u v → lInfDistZ2 u v ≤ 8 := by
    intro u v huv
    by_contra h9
    obtain ⟨x₀, y₀, hcard⟩ := exists_square_six_occupied_of_vertAug_diam_ge_nine Ω hξ_c_closed
      ⟨u, v, huv, by omega⟩
    exact absurd hcard (not_le.mpr (hno6_c x₀ y₀))
  have hm5 := hw_NW.hm5
  have hmh : 2 * (m / 2) + 1 = m := by rcases hw_NW.hm with ⟨s, rfl⟩; omega
  have hbar_w {w : ℤ × ℤ} (hwΩ : w ∈ Ω) :
      (w.1 ≤ x_L + (m / 2 : ℕ) → ξ w ≠ .occupied) ∧
      (x_R - (m / 2 : ℕ) ≤ w.1 → ξ w ≠ .occupied) := by
    have hm := hmem_Ω.mp hwΩ
    constructor
    · intro hle
      have htop : b_top w.1 ≤ y_topL := topDiamondEnv_lt_cap_left hw_NW (by omega) hw_NE
        hy_init_NE hy_topL_lo hy_topL_hi hle (by omega)
      have hbot_env : b_bot_env w.1 ≤ -y_botL := topDiamondEnv_lt_cap_left hw_SW (by omega) hw_SE'
        hy_init_SE hy_botL_lo hy_botL_hi hle (by omega)
      have hbot : y_botL ≤ b_bot w.1 := by dsimp only [b_bot]; omega
      exact hleft_bar w hm.1 hle (hbot.trans hm.2.2.1) (hm.2.2.2.trans htop)
    · intro hge
      have htop : b_top w.1 ≤ y_topR := topDiamondEnv_lt_cap_right hw_NW hy_init_NW hw_NE
        (by omega) hy_topR_lo hy_topR_hi hge (by omega)
      have hbot_env : b_bot_env w.1 ≤ -y_botR := topDiamondEnv_lt_cap_right hw_SW hy_init_SW hw_SE'
        (by omega) hy_botR_lo hy_botR_hi hge (by omega)
      have hbot : y_botR ≤ b_bot w.1 := by dsimp only [b_bot]; omega
      exact hright_bar w hge hm.2.1 (hbot.trans hm.2.2.1) (hm.2.2.2.trans htop)
  have hno_near_top {vx vy : ℤ} (hvx1 : x_L < vx) (hvx2 : vx < x_R)
      (hvy_lo : b_min vx ≤ vy) (hvy_hi : vy ≤ b_top vx)
      {u : ℤ × ℤ} (hdu : lInfDistZ2 (vx, vy) u ≤ 1) (hu : mbpVertAugFinal ξ_c u = .occupied) :
      False := by
    obtain ⟨w, huw, hw0⟩ := exists_init_occupied_in_vertAug_final_component hu
    have hdw := hdiam_lt_nine huw
    have hd_vw : lInfDistZ2 (vx, vy) w ≤ 9 :=
      (lInfDistZ2_triangle (vx, vy) u w).trans (by omega)
    have hwΩ : w ∈ Ω := by
      by_contra hnot
      have hc := hξ_c_closed w hnot
      rw [hc] at hw0; exact absurd hw0 (by decide)
    have hce : ξ_c w = ξ w := overrideOn_of_notMem (show w ∉ A by simpa [A] using hwΩ)
    have hww0 : ξ w = .occupied := by rwa [hce] at hw0
    have hwm := hmem_Ω.mp hwΩ
    rcases show w.1 = x_L ∨ w.1 = x_R ∨ (x_L < w.1 ∧ w.1 < x_R) by omega with hL | hR | hmid
    · exact (hbar_w hwΩ).1 (by omega) hww0
    · exact (hbar_w hwΩ).2 (by omega) hww0
    · exact topDiamondEnv_ball_unocc hm19 hw_NW hy_init_NW h_init_NW hxR_NW
        hw_NE hy_init_NE h_init_NE (by omega) (y_topL := y_topL) (y_topR := y_topR)
        hvx1 hvx2 hvy_lo hvy_hi hmid.1 hmid.2 hwm.2.2.2 hd_vw hww0
  have hno_near_bot {vx vy : ℤ} (hvx1 : x_L < vx) (hvx2 : vx < x_R)
      (hvy_lo : b_bot vx ≤ vy) (hvy_hi : vy ≤ b_bot_max vx)
      {u : ℤ × ℤ} (hdu : lInfDistZ2 (vx, vy) u ≤ 1) (hu : mbpVertAugFinal ξ_c u = .occupied) :
      False := by
    obtain ⟨w, huw, hw0⟩ := exists_init_occupied_in_vertAug_final_component hu
    have hdw := hdiam_lt_nine huw
    have hd_vw : lInfDistZ2 (vx, vy) w ≤ 9 :=
      (lInfDistZ2_triangle (vx, vy) u w).trans (by omega)
    have hwΩ : w ∈ Ω := by
      by_contra hnot
      have hc := hξ_c_closed w hnot
      rw [hc] at hw0; exact absurd hw0 (by decide)
    have hce : ξ_c w = ξ w := overrideOn_of_notMem (show w ∉ A by simpa [A] using hwΩ)
    have hww0 : ξ w = .occupied := by rwa [hce] at hw0
    have hwm := hmem_Ω.mp hwΩ
    rcases show w.1 = x_L ∨ w.1 = x_R ∨ (x_L < w.1 ∧ w.1 < x_R) by omega with hL | hR | hmid
    · exact (hbar_w hwΩ).1 (by omega) hww0
    · exact (hbar_w hwΩ).2 (by omega) hww0
    · have hdw_neg : lInfDistZ2 (vx, -vy) (w.1, -w.2) ≤ 9 := by
        rw [lInfDistZ2_def] at hd_vw ⊢; omega
      have hne := topDiamondEnv_ball_unocc hm19 hw_SW hy_init_SW h_init_SW hxR_SW
        hw_SE' hy_init_SE h_init_SE' (by omega) (y_topL := -y_botL) (y_topR := -y_botR)
        hvx1 hvx2 (by dsimp only [b_bot_max, b_bot_min] at hvy_hi; omega)
        (by dsimp only [b_bot, b_bot_env] at hvy_lo; omega)
        hmid.1 hmid.2 (by dsimp only [b_bot, b_bot_env] at hwm; omega) hdw_neg
      exact hne (by simpa [negSndCfg_apply] using hww0)
  have hno_side {u : ℤ × ℤ} (hu_occ : mbpVertAugFinal ξ_c u = .occupied)
      (hside : u.1 = x_L ∨ u.1 = x_R) : False := by
    obtain ⟨w, huw, hw0⟩ := exists_init_occupied_in_vertAug_final_component hu_occ
    have hdw := hdiam_lt_nine huw
    rw [lInfDistZ2_def] at hdw
    have hwΩ : w ∈ Ω := by
      by_contra hnot
      have hc := hξ_c_closed w hnot
      rw [hc] at hw0; exact absurd hw0 (by decide)
    have hce : ξ_c w = ξ w := overrideOn_of_notMem (show w ∉ A by simpa [A] using hwΩ)
    have hww0 : ξ w = .occupied := by rwa [hce] at hw0
    rcases hside with hL | hR
    · exact (hbar_w hwΩ).1 (by omega) hww0
    · exact (hbar_w hwΩ).2 (by omega) hww0
  let S : Set (ℤ × ℤ) := A ∪ {v | mbpVertAugFinal ξ_c v = .occupied}
  have h_inv : {v | EventuallyVertAugOccupied ξ v} ⊆ S := by
    refine eventuallyVertAugOccupied_subset_of_closed (fun v hv ↦ ?_) (fun v hvc hcond ↦ ?_)
    · by_cases hvΩ : v ∈ Ω
      · right
        have hvc : ξ_c v = .occupied := by
          dsimp only [ξ_c]
          rw [overrideOn_of_notMem (show v ∉ A by simpa [A] using hvΩ)]
          exact hv
        exact mbpVertAugFinal_eq_occupied_iff.mpr (.of_occupied hvc)
      · exact Or.inl hvΩ
    · by_cases hvΩ : v ∈ Ω
      · right
        obtain ⟨vx, vy⟩ := v
        have hvm := hmem_Ω_mk.mp hvΩ
        have hvc_c : ξ_c (vx, vy) ≠ .closed := by
          dsimp only [ξ_c]
          rw [overrideOn_of_notMem (show (vx, vy) ∉ A by simpa [A] using hvΩ)]
          exact hvc
        have hextract {u : ℤ × ℤ} (huS : u ∈ S) (huΩ : u ∈ Ω) :
            EventuallyVertAugOccupied ξ_c u := by
          rcases huS with huA | hocc
          · exact absurd huΩ huA
          · exact mbpVertAugFinal_eq_occupied_iff.mp hocc
        have hbot_lt_top : ∀ x, x_L ≤ x → x ≤ x_R → b_bot x < b_top x := fun x h1 h2 ↦ by
          have hs := hsep x x h1 h2 h1 h2 (by simp)
          have hb_le : b_bot x ≤ b_bot_max x :=
            neg_le_neg (topDiamondMin_le_topDiamondEnv hw_SW hy_init_SW)
          have ht_le : b_min x ≤ b_top x :=
            topDiamondMin_le_topDiamondEnv hw_NW hy_init_NW
          dsimp only [b_bot_max, b_bot_min, b_min] at hb_le ht_le hs
          omega
        rcases show vx = x_L ∨ vx = x_R ∨ (x_L < vx ∧ vx < x_R) by omega with hL | hR | hmid
        · have hbot_eq : b_bot x_L = y_botL := by
            dsimp only [b_bot, b_bot_env]; rw [topDiamondEnv_eq_xL]; ring
          have htop_eq : b_top x_L = y_topL := topDiamondEnv_eq_xL _ _ _ _ _ _ _ _ _ _ _ _ _ _
          have hy1 : y_botL < vy := by
            by_contra hle
            have : vy = y_botL := by rw [hL] at hvm; omega
            subst this; rw [hL] at hvc; exact hvc hclose_botL
          have hy2 : vy < y_topL := by
            by_contra hle
            have : vy = y_topL := by rw [hL] at hvm; omega
            subst this; rw [hL] at hvc; exact hvc hclose_topL
          have hS_Ω : (x_L, vy - 1) ∈ Ω :=
            hmem_Ω_mk.mpr ⟨le_rfl, by omega, by rw [hbot_eq]; omega, by rw [htop_eq]; omega⟩
          have hN_Ω : (x_L, vy + 1) ∈ Ω :=
            hmem_Ω_mk.mpr ⟨le_rfl, by omega, by rw [hbot_eq]; omega, by rw [htop_eq]; omega⟩
          exfalso
          rw [hL] at hcond
          rcases hcond with ⟨_, hV⟩ | ⟨hS, _⟩
          · rcases hV with hS | hN
            · exact hno_side (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω)) (Or.inl rfl)
            · exact hno_side (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hN hN_Ω)) (Or.inl rfl)
          · exact hno_side (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω)) (Or.inl rfl)
        · have hbot_eq : b_bot x_R = y_botR := by
            dsimp only [b_bot, b_bot_env]
            rw [topDiamondEnv_eq_xR x_L x_R (-y_botL) (-y_botR) (by omega)]; ring
          have htop_eq : b_top x_R = y_topR :=
            topDiamondEnv_eq_xR x_L x_R y_topL y_topR (by omega) _ _ _ _ _ _ _ _ _ _
          have hy1 : y_botR < vy := by
            by_contra hle
            have : vy = y_botR := by rw [hR] at hvm; omega
            subst this; rw [hR] at hvc; exact hvc hclose_botR
          have hy2 : vy < y_topR := by
            by_contra hle
            have : vy = y_topR := by rw [hR] at hvm; omega
            subst this; rw [hR] at hvc; exact hvc hclose_topR
          have hS_Ω : (x_R, vy - 1) ∈ Ω :=
            hmem_Ω_mk.mpr ⟨by omega, le_rfl, by rw [hbot_eq]; omega, by rw [htop_eq]; omega⟩
          have hN_Ω : (x_R, vy + 1) ∈ Ω :=
            hmem_Ω_mk.mpr ⟨by omega, le_rfl, by rw [hbot_eq]; omega, by rw [htop_eq]; omega⟩
          exfalso
          rw [hR] at hcond
          rcases hcond with ⟨_, hV⟩ | ⟨hS, _⟩
          · rcases hV with hS | hN
            · exact hno_side (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω)) (Or.inr rfl)
            · exact hno_side (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hN hN_Ω)) (Or.inr rfl)
          · exact hno_side (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω)) (Or.inr rfl)
        · have hplat_top := topDiamondEnv_plateau_neighbors_gen hw_NW hy_init_NW hw_NE hy_init_NE
            hxL_NW hxR_NE hxR_NW hxL_NE hmid.1 hmid.2
            (fun _ ↦ hy_topL_lo.le) (fun _ ↦ hy_topR_lo.le)
          have hplat_bot := topDiamondEnv_plateau_neighbors_gen hw_SW hy_init_SW hw_SE' hy_init_SE
            hxL_SW hxR_SE hxR_SW hxL_SE hmid.1 hmid.2
            (fun _ ↦ hy_botL_lo.le) (fun _ ↦ hy_botR_lo.le)
          have hbm_le_bt : b_min vx ≤ b_top vx := topDiamondMin_le_topDiamondEnv hw_NW hy_init_NW
          have hbb_le_bm : b_bot vx ≤ b_bot_max vx :=
            neg_le_neg (topDiamondMin_le_topDiamondEnv hw_SW hy_init_SW)
          have hsep0 : b_bot_max vx + 2 ≤ b_min vx :=
            hsep vx vx hmid.1.le hmid.2.le hmid.1.le hmid.2.le (by simp)
          have hsepL : b_bot_max (vx - 1) + 2 ≤ b_min vx :=
            hsep (vx - 1) vx (by omega) (by omega) hmid.1.le hmid.2.le (by simp)
          have hsepR : b_bot_max (vx + 1) + 2 ≤ b_min vx :=
            hsep (vx + 1) vx (by omega) (by omega) hmid.1.le hmid.2.le (by simp)
          have hsep0L : b_bot_max vx + 2 ≤ b_min (vx - 1) :=
            hsep vx (vx - 1) hmid.1.le hmid.2.le (by omega) (by omega) (by simp)
          have hsep0R : b_bot_max vx + 2 ≤ b_min (vx + 1) :=
            hsep vx (vx + 1) hmid.1.le hmid.2.le (by omega) (by omega) (by simp)
          by_cases htop_band : b_min vx ≤ vy
          · exfalso
            have hS_Ω : (vx, vy - 1) ∈ Ω :=
              hmem_Ω_mk.mpr ⟨hmid.1.le, hmid.2.le, by omega, by omega⟩
            by_cases hspike : b_min vx < vy
            · by_cases htop_eq : vy = b_top vx
              · have hmin_lt : min (loWallFn R_NW x_NW y_NW y_init_NW vx)
                    (loWallFn R_NE u_NE y_NE y_init_NE (-vx)) < vy := by
                  dsimp only [b_min, topDiamondMin] at hspike
                  simp only [hmid.1.ne', hmid.2.ne, ↓reduceIte] at hspike
                  exact hspike
                have hhi_le : vy ≤ topDiamondEnv x_L x_R y_topL y_topR
                    R_NW x_NW y_NW yc_NW y_init_NW R_NE u_NE y_NE yc_NE y_init_NE vx :=
                  htop_eq.le
                have hcl := (topDiamondEnv_strict_spike_unocc hw_NW hw_NE hmid.1 hmid.2
                  hmin_lt hhi_le).2 htop_eq
                exact hvc hcl
              · have hN_Ω : (vx, vy + 1) ∈ Ω :=
                  hmem_Ω_mk.mpr ⟨hmid.1.le, hmid.2.le, by omega, by omega⟩
                rcases hcond with ⟨_, hV⟩ | ⟨hS, _⟩
                · rcases hV with hS | hN
                  · exact hno_near_top hmid.1 hmid.2 htop_band hvm.2.2.2
                      (by rw [lInfDistZ2_def]; simp)
                      (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω))
                  · exact hno_near_top hmid.1 hmid.2 htop_band hvm.2.2.2
                      (by rw [lInfDistZ2_def]; simp)
                      (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hN hN_Ω))
                · exact hno_near_top hmid.1 hmid.2 htop_band hvm.2.2.2
                    (by rw [lInfDistZ2_def]; simp)
                    (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω))
            · have hvy_eq : vy = b_min vx := by omega
              have hbm1 : b_bot (vx - 1) ≤ b_bot_max (vx - 1) :=
                neg_le_neg (topDiamondMin_le_topDiamondEnv hw_SW hy_init_SW)
              have hbm2 : b_bot (vx + 1) ≤ b_bot_max (vx + 1) :=
                neg_le_neg (topDiamondMin_le_topDiamondEnv hw_SW hy_init_SW)
              have hW_Ω : (vx - 1, vy) ∈ Ω :=
                hmem_Ω_mk.mpr ⟨by omega, by omega, le_trans hbm1 (by omega), hvy_eq ▸ hplat_top.1⟩
              have hE_Ω : (vx + 1, vy) ∈ Ω :=
                hmem_Ω_mk.mpr ⟨by omega, by omega, le_trans hbm2 (by omega), hvy_eq ▸ hplat_top.2⟩
              rcases hcond with ⟨hH, _⟩ | ⟨hS, _⟩
              · rcases hH with hW | hE
                · exact hno_near_top hmid.1 hmid.2 htop_band hvm.2.2.2
                    (by rw [lInfDistZ2_def]; simp)
                    (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hW hW_Ω))
                · exact hno_near_top hmid.1 hmid.2 htop_band hvm.2.2.2
                    (by rw [lInfDistZ2_def]; simp)
                    (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hE hE_Ω))
              · exact hno_near_top hmid.1 hmid.2 htop_band hvm.2.2.2
                  (by rw [lInfDistZ2_def]; simp)
                  (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω))
          · by_cases hbot_band : vy ≤ b_bot_max vx
            · exfalso
              have hN_Ω : (vx, vy + 1) ∈ Ω :=
                hmem_Ω_mk.mpr ⟨hmid.1.le, hmid.2.le, by omega, by omega⟩
              by_cases hspike : vy < b_bot_max vx
              · by_cases hbot_eq : vy = b_bot vx
                · have hmin_lt : min (loWallFn R_SW x_SW y_SW y_init_SW vx)
                      (loWallFn R_SE u_SE y_SE y_init_SE (-vx)) < -vy := by
                    dsimp only [b_bot_max, b_bot_min, topDiamondMin] at hspike
                    simp only [hmid.1.ne', hmid.2.ne, ↓reduceIte] at hspike
                    omega
                  have hhi_le : -vy ≤ topDiamondEnv x_L x_R (-y_botL) (-y_botR)
                      R_SW x_SW y_SW yc_SW y_init_SW R_SE u_SE y_SE yc_SE y_init_SE vx := by
                    dsimp only [b_bot, b_bot_env] at hbot_eq; omega
                  have hcl := (topDiamondEnv_strict_spike_unocc hw_SW hw_SE' hmid.1 hmid.2
                    hmin_lt hhi_le).2 (by dsimp only [b_bot, b_bot_env] at hbot_eq; omega)
                  exact hvc (by simpa [negSndCfg_apply] using hcl)
                · have hS_Ω : (vx, vy - 1) ∈ Ω :=
                    hmem_Ω_mk.mpr ⟨hmid.1.le, hmid.2.le, by omega, by omega⟩
                  rcases hcond with ⟨_, hV⟩ | ⟨hS, _⟩
                  · rcases hV with hS | hN
                    · exact hno_near_bot hmid.1 hmid.2 hvm.2.2.1 hbot_band
                        (by rw [lInfDistZ2_def]; simp)
                        (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω))
                    · exact hno_near_bot hmid.1 hmid.2 hvm.2.2.1 hbot_band
                        (by rw [lInfDistZ2_def]; simp)
                        (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hN hN_Ω))
                  · exact hno_near_bot hmid.1 hmid.2 hvm.2.2.1 hbot_band
                      (by rw [lInfDistZ2_def]; simp)
                      (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hS hS_Ω))
              · have hvy_eq : vy = b_bot_max vx := by omega
                have hpl1 : b_bot (vx - 1) ≤ b_bot_max vx := by
                  have := hplat_bot.1
                  dsimp only [b_bot, b_bot_env, b_bot_max, b_bot_min] at *; omega
                have hpl2 : b_bot (vx + 1) ≤ b_bot_max vx := by
                  have := hplat_bot.2
                  dsimp only [b_bot, b_bot_env, b_bot_max, b_bot_min] at *; omega
                have hmt1 : b_min (vx - 1) ≤ b_top (vx - 1) :=
                  topDiamondMin_le_topDiamondEnv hw_NW hy_init_NW
                have hmt2 : b_min (vx + 1) ≤ b_top (vx + 1) :=
                  topDiamondMin_le_topDiamondEnv hw_NW hy_init_NW
                have hW_Ω : (vx - 1, vy) ∈ Ω :=
                  hmem_Ω_mk.mpr ⟨by omega, by omega, by omega, le_trans (by omega) hmt1⟩
                have hE_Ω : (vx + 1, vy) ∈ Ω :=
                  hmem_Ω_mk.mpr ⟨by omega, by omega, by omega, le_trans (by omega) hmt2⟩
                rcases hcond with ⟨hH, _⟩ | ⟨_, hN⟩
                · rcases hH with hW | hE
                  · exact hno_near_bot hmid.1 hmid.2 hvm.2.2.1 hbot_band
                      (by rw [lInfDistZ2_def]; simp)
                      (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hW hW_Ω))
                  · exact hno_near_bot hmid.1 hmid.2 hvm.2.2.1 hbot_band
                      (by rw [lInfDistZ2_def]; simp)
                      (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hE hE_Ω))
                · exact hno_near_bot hmid.1 hmid.2 hvm.2.2.1 hbot_band
                    (by rw [lInfDistZ2_def]; simp)
                    (mbpVertAugFinal_eq_occupied_iff.mpr (hextract hN hN_Ω))
            · have hpl1 : b_bot (vx - 1) ≤ b_bot_max vx := by
                have := hplat_bot.1
                dsimp only [b_bot, b_bot_env, b_bot_max, b_bot_min] at *; omega
              have hpl2 : b_bot (vx + 1) ≤ b_bot_max vx := by
                have := hplat_bot.2
                dsimp only [b_bot, b_bot_env, b_bot_max, b_bot_min] at *; omega
              have hpt1 : b_min vx ≤ b_top (vx - 1) := hplat_top.1
              have hpt2 : b_min vx ≤ b_top (vx + 1) := hplat_top.2
              have hW_Ω : (vx - 1, vy) ∈ Ω :=
                hmem_Ω_mk.mpr ⟨by omega, by omega, by omega, le_trans (by omega) hpt1⟩
              have hE_Ω : (vx + 1, vy) ∈ Ω :=
                hmem_Ω_mk.mpr ⟨by omega, by omega, by omega, le_trans (by omega) hpt2⟩
              have hS_Ω : (vx, vy - 1) ∈ Ω :=
                hmem_Ω_mk.mpr ⟨hmid.1.le, hmid.2.le, by omega, by omega⟩
              have hN_Ω : (vx, vy + 1) ∈ Ω :=
                hmem_Ω_mk.mpr ⟨hmid.1.le, hmid.2.le, by omega, by omega⟩
              refine mbpVertAugFinal_eq_occupied_iff.mpr ?_
              rcases hcond with ⟨hH, hV⟩ | ⟨hS, hN⟩
              · exact EventuallyVertAugOccupied.of_neighbors hvc_c
                  (hH.elim (fun h ↦ Or.inl (hextract h hW_Ω)) (fun h ↦ Or.inr (hextract h hE_Ω)))
                  (hV.elim (fun h ↦ Or.inl (hextract h hS_Ω)) (fun h ↦ Or.inr (hextract h hN_Ω)))
              · exact EventuallyVertAugOccupied.of_bothVert hvc_c
                  (hextract hS hS_Ω) (hextract hN hN_Ω)
      · exact Or.inl hvΩ
  have h00_Ω : (0, 0) ∈ Ω := hmem_Ω.mpr horigin
  have h00_occ : mbpVertAugFinal ξ_c (0, 0) = .occupied := by
    rcases h_inv hocc0 with hA | hocc
    · exact absurd h00_Ω hA
    · exact hocc
  obtain ⟨u, hconn, hu_c⟩ := exists_init_occupied_in_vertAug_final_component h00_occ
  have hu_Ω : u ∈ Ω := by
    by_contra hnot
    have hc := hξ_c_closed u hnot
    rw [hc] at hu_c
    exact absurd hu_c (by decide)
  have hce : ξ_c u = ξ u := overrideOn_of_notMem (show u ∉ A by simpa [A] using hu_Ω)
  have hu_ξ : ξ u = .occupied := by rwa [hce] at hu_c
  exact ⟨u, hdiam_lt_nine hconn, hu_ξ⟩

end TopDiamondLemmas

end Papers.arxiv_2503_15746
