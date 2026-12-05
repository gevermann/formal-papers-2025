module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2505_02373.PiecewiseLinear
public import Papers.arxiv_2505_02373.SPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Monotone Guard Envelopes $f(h)$ and $g(h)$ (Lemma 8)

This module proves **Lemma 8** (`lem:ATC.f(h)_properties_time_complexity`, `main.tex:548-565`):
the extreme leftmost-guard function $f(h)$ is piecewise linear and monotone increasing on
$[y(T), \infty)$, the extreme rightmost-guard function $g(h)$ is piecewise linear and monotone
decreasing on $[y(T), \infty)$, and both can be computed in $O(n)$ time.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.computeFFuncM`, `computeGFuncM`: $O(n)$-time algorithms in
  `Cslib.Algorithms.Lean.TimeM` computing the piecewise-linear representations of $f(h)$ and $g(h)$.

## Main results

- `Papers.arxiv_2505_02373.Terrain.fFunc_mono`, `fFunc_strictMono_of_ne_top`: monotonicity of
  $f(h)$ on $[y(T), \infty)$.
- `Papers.arxiv_2505_02373.Terrain.gFunc_anti`, `gFunc_strictAnti_of_ne_bot`: antitonicity of
  $g(h)$ on $[y(T), \infty)$.
- `Papers.arxiv_2505_02373.Terrain.computeFFuncM_correct`, `computeFFuncM_time`,
  `computeFFuncM_length_le`: exactness, `≤ n` pieces, and `≤ 8 * n` tick bound for $f(h)$.
- `Papers.arxiv_2505_02373.Terrain.computeGFuncM_correct`, `computeGFuncM_time`,
  `computeGFuncM_length_le`: exactness, `≤ n` pieces, and `≤ 9 * n` tick bound for $g(h)$.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Terrain-level $O(n)$ computation of $f(h)$ and $g(h)$ (Lemma 8) -/

namespace Terrain

variable (T : Terrain)

/-- Linear-time scan computing $y(T) = \max_i y(v_i)$ in `T.n` ticks. -/
noncomputable def computeMaxYAuxM (k : ℕ) (cur : ℝ) : TimeM ℕ ℝ :=
  if hk : k < T.n then do
    ✓
    computeMaxYAuxM (k + 1) (max cur (T.verts ⟨k, hk⟩).2)
  else
    pure cur
termination_by T.n - k

private lemma computeMaxYAuxM_time (k : ℕ) (cur : ℝ) :
    (T.computeMaxYAuxM k cur).time = T.n - k := by
  induction hrem : T.n - k generalizing k cur with
  | zero =>
    have hnk : ¬ k < T.n := by omega
    rw [computeMaxYAuxM]
    simp only [hnk, ↓reduceDIte, time_pure]
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [computeMaxYAuxM]
    simp only [hk, ↓reduceDIte, time_bind, time_tick]
    have hrec := ih (k + 1) (max cur (T.verts ⟨k, hk⟩).2) (by omega)
    omega

private lemma computeMaxYAuxM_ret (k : ℕ) (cur : ℝ)
    (hge : ∀ i : Fin T.n, i.val < k → (T.verts i).2 ≤ cur)
    (hcur : cur ≤ T.maxY) :
    ⟪T.computeMaxYAuxM k cur⟫ = T.maxY := by
  induction hrem : T.n - k generalizing k cur with
  | zero =>
    have hnk : ¬ k < T.n := by omega
    rw [computeMaxYAuxM]
    simp only [hnk, ↓reduceDIte, ret_pure]
    apply le_antisymm hcur
    obtain ⟨i, hi⟩ := T.exists_vert_y_eq_maxY
    rw [← hi]
    exact hge i (by have := i.isLt; omega)
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [computeMaxYAuxM]
    simp only [hk, ↓reduceDIte, ret_bind]
    apply ih (k + 1) (max cur (T.verts ⟨k, hk⟩).2) _ _ (by omega)
    · intro i hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · exact (hge i hlt).trans (le_max_left _ _)
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hieq]
        exact le_max_right _ _
    · exact max_le hcur (T.vert_y_le_maxY ⟨k, hk⟩)

/-- Compute $y(T) = \max_i y(v_i)$ in at most $n$ ticks. -/
noncomputable def computeMaxYM : TimeM ℕ ℝ :=
  T.computeMaxYAuxM 1 (T.verts ⟨0, by have := T.hn; omega⟩).2

/-- `computeMaxYM` returns `T.maxY`. -/
theorem computeMaxYM_ret : ⟪T.computeMaxYM⟫ = T.maxY := by
  apply T.computeMaxYAuxM_ret 1
  · intro i hi
    have h0 : i = ⟨0, by have := T.hn; omega⟩ := Fin.ext (by simp only; omega)
    rw [h0]
  · exact T.vert_y_le_maxY _

/-- `computeMaxYM` takes at most `T.n` ticks. -/
theorem computeMaxYM_time : (T.computeMaxYM).time ≤ T.n := by
  unfold computeMaxYM
  rw [T.computeMaxYAuxM_time]
  omega

/-- Affine line $h \mapsto \mathrm{rayHitX}(v_i, \pi_n(v_i), h)$ for a vertex $i$ with positive
SPT slope. -/
noncomputable def fVertLine (i p : Fin T.n) : AffineLine :=
  let s := segSlope (T.verts i) (T.verts p)
  ⟨1 / s, (T.verts i).1 - (T.verts i).2 / s⟩

/-- `fVertLine` evaluates to `rayHitX` when `x(v_i) < x(v_p)` and `y(v_i) < y(v_p)`. -/
theorem fVertLine_eval_eq_rayHitX {i p : Fin T.n} (hip : i < p)
    (hy : (T.verts i).2 < (T.verts p).2) (h : ℝ) :
    (T.fVertLine i p).eval h = rayHitX (T.verts i) (T.verts p) h := by
  unfold fVertLine
  rw [AffineLine.eval_eq, rayHitX_eq, segSlope_eq]
  have hdx : (T.verts p).1 - (T.verts i).1 ≠ 0 := (sub_pos.mpr (T.strictMono_x hip)).ne'
  have hdy : (T.verts p).2 - (T.verts i).2 ≠ 0 := (sub_pos.mpr hy).ne'
  field_simp [hdx, hdy]
  ring

/-- Key SPT slope-dominance lemma: if $i < j$ and both have positive $\mathsf{S}_n$-slopes with
$s_j \le s_i$, then $L_i(h) \le L_j(h)$ for all $h \ge y(T)$. -/
theorem fVertLine_le_of_slope_le {i j : Fin T.n} (hi : i.val + 1 < T.n) (hj : j.val + 1 < T.n)
    (hij : i < j)
    (hpos_i : (T.verts i).2 < (T.verts (T.sptRightParent i hi)).2)
    (hpos_j : (T.verts j).2 < (T.verts (T.sptRightParent j hj)).2)
    (hslope : segSlope (T.verts j) (T.verts (T.sptRightParent j hj)) ≤
      segSlope (T.verts i) (T.verts (T.sptRightParent i hi)))
    {h : ℝ} (hh : T.maxY ≤ h) :
    (T.fVertLine i (T.sptRightParent i hi)).eval h ≤
      (T.fVertLine j (T.sptRightParent j hj)).eval h := by
  set pi := T.sptRightParent i hi
  set pj := T.sptRightParent j hj
  set si := segSlope (T.verts i) (T.verts pi)
  set sj := segSlope (T.verts j) (T.verts pj)
  have hsi : 0 < si := by
    simp only [si, segSlope_eq]
    exact div_pos (sub_pos.mpr hpos_i) (sub_pos.mpr (T.strictMono_x (T.sptRightParent_gt i hi)))
  have hsj : 0 < sj := by
    simp only [sj, segSlope_eq]
    exact div_pos (sub_pos.mpr hpos_j) (sub_pos.mpr (T.strictMono_x (T.sptRightParent_gt j hj)))
  have hdx_ij : 0 < (T.verts j).1 - (T.verts i).1 := sub_pos.mpr (T.strictMono_x hij)
  have hbelow : segSlope (T.verts i) (T.verts j) ≤ si := T.sptRightParent_slope_ge i hi hij
  rw [segSlope_eq, div_le_iff₀ hdx_ij] at hbelow
  have hstep1 : (T.verts i).1 + ((T.verts j).2 - (T.verts i).2) / si ≤ (T.verts j).1 := by
    have : ((T.verts j).2 - (T.verts i).2) / si ≤ (T.verts j).1 - (T.verts i).1 :=
      (div_le_iff₀ hsi).mpr (by linarith)
    linarith
  have hhj : 0 ≤ h - (T.verts j).2 := sub_nonneg.mpr ((T.vert_y_le_maxY j).trans hh)
  have hstep2 : (h - (T.verts j).2) / si ≤ (h - (T.verts j).2) / sj :=
    div_le_div_of_nonneg_left hhj hsj hslope
  unfold fVertLine
  rw [AffineLine.eval_eq, AffineLine.eval_eq]
  have h1 : 1 / si * h + ((T.verts i).1 - (T.verts i).2 / si) =
      (T.verts i).1 + ((T.verts j).2 - (T.verts i).2) / si + (h - (T.verts j).2) / si := by
    field_simp [hsi.ne']
    ring
  have h2 : 1 / sj * h + ((T.verts j).1 - (T.verts j).2 / sj) =
      (T.verts j).1 + (h - (T.verts j).2) / sj := by
    field_simp [hsj.ne']
    ring
  linarith

/-- Left-to-right prefix-maximum slope filter producing `fFunc` candidate lines in strictly
decreasing order of `a = 1 / s` (in reverse order before reversing). -/
noncomputable def filterFLinesLoopM (par : Fin T.n → Fin T.n) (k : ℕ) (maxSlope : ℝ)
    (acc : List AffineLine) : TimeM ℕ (List AffineLine) :=
  if hk : k + 1 < T.n then do
    ✓
    let i : Fin T.n := ⟨k, by omega⟩
    let p := par i
    let s := segSlope (T.verts i) (T.verts p)
    if maxSlope < s then
      filterFLinesLoopM par (k + 1) s (T.fVertLine i p :: acc)
    else
      filterFLinesLoopM par (k + 1) maxSlope acc
  else
    pure acc
termination_by T.n - k

private lemma filterFLinesLoopM_time (par : Fin T.n → Fin T.n) (k : ℕ) (maxSlope : ℝ)
    (acc : List AffineLine) :
    (T.filterFLinesLoopM par k maxSlope acc).time ≤ T.n - k := by
  induction hrem : T.n - k generalizing k maxSlope acc with
  | zero =>
    have hnk : ¬ k + 1 < T.n := by omega
    rw [filterFLinesLoopM]
    simp only [hnk, ↓reduceDIte, time_pure]
    omega
  | succ r ih =>
    by_cases hk : k + 1 < T.n
    · rw [filterFLinesLoopM]
      simp only [hk, ↓reduceDIte, time_bind, time_tick]
      set i : Fin T.n := ⟨k, by omega⟩
      split_ifs
      · have hrec := ih (k + 1) (segSlope (T.verts i) (T.verts (par i)))
          (T.fVertLine i (par i) :: acc) (by omega)
        omega
      · have hrec := ih (k + 1) maxSlope acc (by omega)
        omega
    · rw [filterFLinesLoopM]
      simp only [hk, ↓reduceDIte, time_pure]
      omega

private lemma filterFLinesLoopM_len (par : Fin T.n → Fin T.n) (k : ℕ) (maxSlope : ℝ)
    (acc : List AffineLine) :
    ⟪T.filterFLinesLoopM par k maxSlope acc⟫.length ≤ acc.length + (T.n - k) := by
  induction hrem : T.n - k generalizing k maxSlope acc with
  | zero =>
    have hnk : ¬ k + 1 < T.n := by omega
    rw [filterFLinesLoopM]
    simp only [hnk, ↓reduceDIte, ret_pure]
    omega
  | succ r ih =>
    by_cases hk : k + 1 < T.n
    · rw [filterFLinesLoopM]
      simp only [hk, ↓reduceDIte, ret_bind]
      set i : Fin T.n := ⟨k, by omega⟩
      split_ifs
      · have hrec := ih (k + 1) (segSlope (T.verts i) (T.verts (par i)))
          (T.fVertLine i (par i) :: acc) (by omega)
        simp only [List.length_cons] at hrec
        omega
      · have hrec := ih (k + 1) maxSlope acc (by omega)
        omega
    · rw [filterFLinesLoopM]
      simp only [hk, ↓reduceDIte, ret_pure]
      omega

private def FFilterInv (k : ℕ) (maxSlope : ℝ) (acc : List AffineLine) : Prop :=
  0 ≤ maxSlope ∧
  (∀ ℓ ∈ acc, 0 < ℓ.a ∧ ∃ (i : Fin T.n) (hi : i.val + 1 < T.n),
    i.val < k ∧ (T.verts i).2 < (T.verts (T.sptRightParent i hi)).2 ∧
    ℓ = T.fVertLine i (T.sptRightParent i hi)) ∧
  acc.Pairwise (fun ℓ₁ ℓ₂ => ℓ₁.a < ℓ₂.a) ∧
  (∀ ℓ ∈ acc, 1 / maxSlope ≤ ℓ.a) ∧
  (maxSlope = 0 ∨ ∃ (i : Fin T.n) (hi : i.val + 1 < T.n),
    i.val < k ∧ (T.verts i).2 < (T.verts (T.sptRightParent i hi)).2 ∧
    segSlope (T.verts i) (T.verts (T.sptRightParent i hi)) = maxSlope ∧
    T.fVertLine i (T.sptRightParent i hi) ∈ acc) ∧
  (∀ (i : Fin T.n) (hi : i.val + 1 < T.n), i.val < k →
    (T.verts i).2 < (T.verts (T.sptRightParent i hi)).2 →
    segSlope (T.verts i) (T.verts (T.sptRightParent i hi)) ≤ maxSlope ∧
    ∀ h, T.maxY ≤ h → ∃ ℓ ∈ acc, ℓ.eval h ≤ (T.fVertLine i (T.sptRightParent i hi)).eval h)

private lemma filterFLinesLoopM_spec (par : Fin T.n → Fin T.n)
    (hpar : ∀ (j : Fin T.n) (hj : j.val + 1 < T.n), par j = T.sptRightParent j hj)
    (k : ℕ) (maxSlope : ℝ) (acc : List AffineLine) (hinv : T.FFilterInv k maxSlope acc) :
    ∃ maxS, T.FFilterInv (T.n - 1) maxS ⟪T.filterFLinesLoopM par k maxSlope acc⟫ := by
  induction hrem : T.n - k generalizing k maxSlope acc with
  | zero =>
    have hnk : ¬ k + 1 < T.n := by omega
    rw [filterFLinesLoopM]
    simp only [hnk, ↓reduceDIte, ret_pure]
    refine ⟨maxSlope, hinv.1, ?_, hinv.2.2.1, hinv.2.2.2.1, ?_, ?_⟩
    · intro ℓ hℓ
      obtain ⟨ha, i, hi, _, hy, rfl⟩ := hinv.2.1 ℓ hℓ
      exact ⟨ha, i, hi, by omega, hy, rfl⟩
    · rcases hinv.2.2.2.2.1 with h0 | ⟨i, hi, _, hy, hs, hmem⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, hi, by omega, hy, hs, hmem⟩
    · intro i hi _ hy
      exact hinv.2.2.2.2.2 i hi (by omega) hy
  | succ r ih =>
    by_cases hk : k + 1 < T.n
    · rw [filterFLinesLoopM]
      simp only [hk, ↓reduceDIte, ret_bind]
      set i₀ : Fin T.n := ⟨k, by omega⟩
      have hi₀ : i₀.val + 1 < T.n := hk
      have hp : par i₀ = T.sptRightParent i₀ hi₀ := hpar i₀ hi₀
      set s₀ := segSlope (T.verts i₀) (T.verts (par i₀))
      obtain ⟨hms0, hacc_mem, hacc_pw, hacc_ge, hmax_wit, hdom⟩ := hinv
      split_ifs with hsgt
      · have hs0_pos : 0 < s₀ := hms0.trans_lt hsgt
        have hy₀ : (T.verts i₀).2 < (T.verts (T.sptRightParent i₀ hi₀)).2 := by
          have hs0' : 0 < segSlope (T.verts i₀) (T.verts (T.sptRightParent i₀ hi₀)) := by
            rwa [← hp]
          rw [segSlope_eq] at hs0'
          have hdx : 0 < (T.verts (T.sptRightParent i₀ hi₀)).1 - (T.verts i₀).1 :=
            sub_pos.mpr (T.strictMono_x (T.sptRightParent_gt i₀ hi₀))
          linarith [(div_pos_iff_of_pos_right hdx).mp hs0']
        have ha₀ : (T.fVertLine i₀ (par i₀)).a = 1 / s₀ := rfl
        apply ih (k + 1) s₀ (T.fVertLine i₀ (par i₀) :: acc) _ (by omega)
        refine ⟨hs0_pos.le, ?_, ?_, ?_, ?_, ?_⟩
        · intro ℓ hℓ
          rcases List.mem_cons.mp hℓ with rfl | hℓ'
          · exact ⟨by rw [ha₀]; exact one_div_pos.mpr hs0_pos, i₀, hi₀, by simp [i₀], hy₀,
              by rw [hp]⟩
          · obtain ⟨ha, i, hi, hik, hy, rfl⟩ := hacc_mem ℓ hℓ'
            exact ⟨ha, i, hi, by omega, hy, rfl⟩
        · rw [List.pairwise_cons]
          refine ⟨fun ℓ hℓ => ?_, hacc_pw⟩
          rw [ha₀]
          rcases hms0.eq_or_lt with rfl | hms_pos
          · obtain ⟨_, i, hi, hik, hy, rfl⟩ := hacc_mem ℓ hℓ
            have hle0 := (hdom i hi hik hy).1
            have hpos_i : 0 < segSlope (T.verts i) (T.verts (T.sptRightParent i hi)) := by
              rw [segSlope_eq]
              exact div_pos (sub_pos.mpr hy)
                (sub_pos.mpr (T.strictMono_x (T.sptRightParent_gt i hi)))
            linarith
          · exact (one_div_lt_one_div hs0_pos hms_pos).mpr hsgt |>.trans_le (hacc_ge ℓ hℓ)
        · intro ℓ hℓ
          rcases List.mem_cons.mp hℓ with rfl | hℓ'
          · rw [ha₀]
          · rcases hms0.eq_or_lt with rfl | hms_pos
            · obtain ⟨_, i, hi, hik, hy, rfl⟩ := hacc_mem ℓ hℓ'
              have hle0 := (hdom i hi hik hy).1
              have hpos_i : 0 < segSlope (T.verts i) (T.verts (T.sptRightParent i hi)) := by
                rw [segSlope_eq]
                exact div_pos (sub_pos.mpr hy)
                  (sub_pos.mpr (T.strictMono_x (T.sptRightParent_gt i hi)))
              linarith
            · exact ((one_div_lt_one_div hs0_pos hms_pos).mpr hsgt).le.trans (hacc_ge ℓ hℓ')
        · right
          exact ⟨i₀, hi₀, by simp [i₀], hy₀, by rw [← hp], by rw [← hp]; exact List.mem_cons_self⟩
        · intro i hi hik hy
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hlt | heq
          · have ⟨hsl_i, hdom_i⟩ := hdom i hi hlt hy
            refine ⟨hsl_i.trans hsgt.le, fun h hh => ?_⟩
            obtain ⟨ℓ, hℓ, hle⟩ := hdom_i h hh
            exact ⟨ℓ, List.mem_cons_of_mem _ hℓ, hle⟩
          · have hieq : i = i₀ := Fin.ext heq
            subst hieq
            refine ⟨by rw [← hp], fun h _ => ⟨T.fVertLine i₀ (par i₀), List.mem_cons_self,
              by rw [hp]⟩⟩
      · have hsle : s₀ ≤ maxSlope := not_lt.mp hsgt
        apply ih (k + 1) maxSlope acc _ (by omega)
        refine ⟨hms0, ?_, hacc_pw, hacc_ge, ?_, ?_⟩
        · intro ℓ hℓ
          obtain ⟨ha, i, hi, hik, hy, rfl⟩ := hacc_mem ℓ hℓ
          exact ⟨ha, i, hi, by omega, hy, rfl⟩
        · rcases hmax_wit with h0 | ⟨i, hi, hik, hy, hs, hmem⟩
          · exact Or.inl h0
          · exact Or.inr ⟨i, hi, by omega, hy, hs, hmem⟩
        · intro i hi hik hy
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hlt | heq
          · exact hdom i hi hlt hy
          · have hieq : i = i₀ := Fin.ext heq
            subst hieq
            have hsle' : segSlope (T.verts i₀) (T.verts (T.sptRightParent i₀ hi)) ≤ maxSlope := by
              rwa [← hp]
            refine ⟨hsle', fun h hh => ?_⟩
            rcases hmax_wit with rfl | ⟨j, hj, hjk, hyj, hsj, hmemj⟩
            · have hpos_i : 0 < segSlope (T.verts i₀) (T.verts (T.sptRightParent i₀ hi)) := by
                rw [segSlope_eq]
                exact div_pos (sub_pos.mpr hy)
                  (sub_pos.mpr (T.strictMono_x (T.sptRightParent_gt i₀ hi)))
              linarith
            · refine ⟨T.fVertLine j (T.sptRightParent j hj), hmemj, ?_⟩
              exact T.fVertLine_le_of_slope_le hj hi (by change j.val < i₀.val; omega) hyj hy
                (by rw [hsj]; exact hsle') hh
    · rw [filterFLinesLoopM]
      simp only [hk, ↓reduceDIte, ret_pure]
      have hk_ge : T.n - 1 ≤ k := by omega
      refine ⟨maxSlope, hinv.1, ?_, hinv.2.2.1, hinv.2.2.2.1, ?_, ?_⟩
      · intro ℓ hℓ
        obtain ⟨ha, i, hi, _, hy, rfl⟩ := hinv.2.1 ℓ hℓ
        exact ⟨ha, i, hi, by omega, hy, rfl⟩
      · rcases hinv.2.2.2.2.1 with h0 | ⟨i, hi, _, hy, hs, hmem⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i, hi, by omega, hy, hs, hmem⟩
      · intro i hi _ hy
        exact hinv.2.2.2.2.2 i hi (by omega) hy

/-- $O(n)$-time algorithm computing the piecewise-linear representation of $f(h)$ on
$[y(T), \infty)$ (**Lemma 8**, `lem:ATC.f(h)_properties_time_complexity`, `main.tex:548-565`). -/
noncomputable def computeFFuncM : TimeM ℕ (List PLPiece) := do
  let h₀ ← T.computeMaxYM
  let par ← T.computeSptRightM
  let revLines ← T.filterFLinesLoopM par 0 0 []
  let lines ← listReverseM revLines
  lowerEnvelopeM h₀ lines

/-- Running time of `computeFFuncM`: at most $8 n$ ticks ($O(n)$). -/
theorem computeFFuncM_time : (T.computeFFuncM).time ≤ 8 * T.n := by
  unfold computeFFuncM
  simp only [time_bind, listReverseM_time, listReverseM_ret]
  have h1 := T.computeMaxYM_time
  have h2 := T.computeSptRightM_time
  have h3 := T.filterFLinesLoopM_time ⟪T.computeSptRightM⟫ 0 0 []
  have h4 := T.filterFLinesLoopM_len ⟪T.computeSptRightM⟫ 0 0 []
  have h5 := lowerEnvelopeM_time ⟪T.computeMaxYM⟫
    ⟪T.filterFLinesLoopM ⟪T.computeSptRightM⟫ 0 0 []⟫.reverse
  simp only [List.length_nil, zero_add, Nat.sub_zero, List.length_reverse] at h3 h4 h5
  omega

/-- The piecewise-linear representation of $f(h)$ has at most $n$ pieces. -/
theorem computeFFuncM_length_le : ⟪T.computeFFuncM⟫.length ≤ T.n := by
  unfold computeFFuncM
  simp only [ret_bind, listReverseM_ret]
  have h1 := lowerEnvelopeM_length_le ⟪T.computeMaxYM⟫
    ⟪T.filterFLinesLoopM ⟪T.computeSptRightM⟫ 0 0 []⟫.reverse
  have h2 := T.filterFLinesLoopM_len ⟪T.computeSptRightM⟫ 0 0 []
  simp only [List.length_nil, zero_add, Nat.sub_zero, List.length_reverse] at h1 h2
  omega

/-- Exact correctness and structural properties of `computeFFuncM` (**Lemma 8**,
`lem:ATC.f(h)_properties_time_complexity`, `main.tex:548-565`):
the returned list is a valid lower envelope on $[y(T), \infty)$ whose pieces all have positive
slopes (`0 < p.line.a`) and whose evaluation equals `T.fFunc h` for all `h ≥ T.maxY`. -/
theorem computeFFuncM_correct :
    IsValidLowerEnv T.maxY ⟪T.computeFFuncM⟫ ∧
    (∀ p ∈ ⟪T.computeFFuncM⟫, 0 < p.line.a) ∧
    (∀ h, T.maxY ≤ h → evalLowerEnv ⟪T.computeFFuncM⟫ h = T.fFunc h) := by
  unfold computeFFuncM
  simp only [ret_bind, listReverseM_ret, T.computeMaxYM_ret]
  have hinit : T.FFilterInv 0 0 [] :=
    ⟨le_rfl, (fun _ h => nomatch h), List.Pairwise.nil, (fun _ h => nomatch h), Or.inl rfl,
      fun _ _ hi => by omega⟩
  obtain ⟨maxS, _, hacc_mem, hacc_pw, _, _, hdom⟩ :=
    T.filterFLinesLoopM_spec ⟪T.computeSptRightM⟫ T.computeSptRightM_correct 0 0 [] hinit
  set revLines := ⟪T.filterFLinesLoopM ⟪T.computeSptRightM⟫ 0 0 []⟫
  have hlines_pw : revLines.reverse.Pairwise (fun ℓ₁ ℓ₂ => ℓ₂.a < ℓ₁.a) :=
    List.pairwise_reverse.mpr hacc_pw
  obtain ⟨hvalid, hpiece_mem, hnil, heval⟩ := lowerEnvelopeM_spec T.maxY revLines.reverse hlines_pw
  refine ⟨hvalid, ?_, fun h hh => ?_⟩
  · intro p hp
    have hmem_rev : p.line ∈ revLines := List.mem_reverse.mp (hpiece_mem p hp)
    exact (hacc_mem p.line hmem_rev).1
  · rw [T.fFunc_eq_inf_verts]
    apply le_antisymm
    · rw [Finset.le_inf_iff]
      intro i _
      by_cases hi : i.val + 1 < T.n
      · by_cases hy : (T.verts i).2 < (T.verts (T.sptRightParent i hi)).2
        · rw [T.fPoint_vert_eq_rayHitX_sptRight hi hh hy,
            ← T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt i hi) hy]
          obtain ⟨ℓ, hℓ, hle⟩ := (hdom i hi (by omega) hy).2 h hh
          exact ((heval h hh).1 ℓ (List.mem_reverse.mpr hℓ)).trans (WithTop.coe_le_coe.mpr hle)
        · rw [T.fPoint_vert_eq_top_of_sptRight_le hi (not_lt.mp hy)]
          exact le_top
      · have hlast : i = ⟨T.n - 1, by have := T.hn; omega⟩ := by
          apply Fin.ext; have := i.isLt; simp only; omega
        have hv : T.verts i = T.lastVert := by rw [hlast, T.lastVert_eq]
        rw [hv, T.fPoint_lastVert_eq_top]
        exact le_top
    · by_cases hne : revLines.reverse = []
      · have hemp : ⟪lowerEnvelopeM T.maxY revLines.reverse⟫ = [] := hnil.mpr hne
        rw [hemp, evalLowerEnv_nil]
        exact le_top
      · obtain ⟨ℓ, hℓ, heq⟩ := (heval h hh).2 hne
        rw [heq]
        obtain ⟨_, i, hi, _, hy, rfl⟩ := hacc_mem ℓ (List.mem_reverse.mp hℓ)
        have hf_eq : T.fPoint (T.verts i) h =
            ((T.fVertLine i (T.sptRightParent i hi)).eval h : WithTop ℝ) := by
          rw [T.fPoint_vert_eq_rayHitX_sptRight hi hh hy,
            T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt i hi) hy]
        rw [← hf_eq]
        exact Finset.inf_le (Finset.mem_univ i)

/-- **Lemma 8 (monotonicity of $f$)** (`lem:ATC.f(h)_properties_time_complexity`,
`main.tex:548-550`): $f(h)$ is monotone increasing on $[y(T), \infty)$. -/
theorem fFunc_mono {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hle : h₁ ≤ h₂) :
    T.fFunc h₁ ≤ T.fFunc h₂ := by
  obtain ⟨hvalid, hpos, heval⟩ := T.computeFFuncM_correct
  rw [← heval h₁ hh₁, ← heval h₂ (hh₁.trans hle)]
  cases henv : ⟪T.computeFFuncM⟫ with
  | nil => simp [evalLowerEnv_nil]
  | cons p rest =>
    rw [henv] at hvalid hpos
    obtain ⟨q, hq, heq2⟩ := evalLowerEnv_piece_eq (p := p) (rest := rest) (h := h₂)
    rw [heq2, evalLowerEnv_cons]
    have hq_pos : 0 < q.line.a := hpos q hq
    have h1_le : evalPLAux p.line rest h₁ ≤ q.line.eval h₁ :=
      evalPLAux_le_piece hvalid h₁ q hq
    have hmono : q.line.eval h₁ ≤ q.line.eval h₂ := by
      rw [AffineLine.eval_eq, AffineLine.eval_eq]
      nlinarith
    exact WithTop.coe_le_coe.mpr (h1_le.trans hmono)

/-- Strict monotonicity of $f(h)$ whenever $f(h_1) \ne \top$. -/
theorem fFunc_strictMono_of_ne_top {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hlt : h₁ < h₂)
    (hne : T.fFunc h₁ ≠ ⊤) : T.fFunc h₁ < T.fFunc h₂ := by
  obtain ⟨hvalid, hpos, heval⟩ := T.computeFFuncM_correct
  rw [← heval h₁ hh₁] at hne ⊢
  rw [← heval h₂ (hh₁.trans hlt.le)]
  cases henv : ⟪T.computeFFuncM⟫ with
  | nil => simp [evalLowerEnv_nil, henv] at hne
  | cons p rest =>
    rw [henv] at hvalid hpos
    obtain ⟨q, hq, heq2⟩ := evalLowerEnv_piece_eq (p := p) (rest := rest) (h := h₂)
    rw [heq2, evalLowerEnv_cons]
    have hq_pos : 0 < q.line.a := hpos q hq
    have h1_le : evalPLAux p.line rest h₁ ≤ q.line.eval h₁ :=
      evalPLAux_le_piece hvalid h₁ q hq
    have hmono : q.line.eval h₁ < q.line.eval h₂ := by
      rw [AffineLine.eval_eq, AffineLine.eval_eq]
      nlinarith
    exact WithTop.coe_lt_coe.mpr (h1_le.trans_lt hmono)

/-! ### Symmetric $O(n)$ computation and antitonicity of $g(h)$ -/

/-- Negated affine line $h \mapsto -\mathrm{rayHitX}(v_i, \pi_1(v_i), h)$ for a vertex $i$ with
positive left-SPT slope `revSlope (verts i) (verts q) > 0`. Has positive slope `1 / r > 0`. -/
noncomputable def negGVertLine (i q : Fin T.n) : AffineLine :=
  let r := revSlope (T.verts i) (T.verts q)
  ⟨1 / r, -((T.verts i).1 + (T.verts i).2 / r)⟩

/-- `negGVertLine` evaluates to `-rayHitX (verts i) (verts q) h`. -/
theorem negGVertLine_eval_eq_neg_rayHitX {i q : Fin T.n} (hqi : q < i)
    (hy : (T.verts i).2 < (T.verts q).2) (h : ℝ) :
    (T.negGVertLine i q).eval h = -(rayHitX (T.verts i) (T.verts q) h) := by
  unfold negGVertLine
  rw [AffineLine.eval_eq, rayHitX_eq, revSlope_eq]
  have hdx : (T.verts i).1 - (T.verts q).1 ≠ 0 := (sub_pos.mpr (T.strictMono_x hqi)).ne'
  have hdy : (T.verts q).2 - (T.verts i).2 ≠ 0 := (sub_pos.mpr hy).ne'
  field_simp [hdx, hdy]
  ring

/-- Symmetric SPT slope-dominance lemma for $\mathsf{S}_1$: if $j < i$ and both have positive
`revSlope` with $r_j \le r_i$, then `negGVertLine i (π₁ i) ≤ negGVertLine j (π₁ j)` for all
$h \ge y(T)$. -/
theorem negGVertLine_le_of_slope_le {j i : Fin T.n} (hj : 0 < j.val) (hi : 0 < i.val)
    (hji : j < i)
    (hpos_i : (T.verts i).2 < (T.verts (T.sptLeftParent i hi)).2)
    (hpos_j : (T.verts j).2 < (T.verts (T.sptLeftParent j hj)).2)
    (hslope : revSlope (T.verts j) (T.verts (T.sptLeftParent j hj)) ≤
      revSlope (T.verts i) (T.verts (T.sptLeftParent i hi)))
    {h : ℝ} (hh : T.maxY ≤ h) :
    (T.negGVertLine i (T.sptLeftParent i hi)).eval h ≤
      (T.negGVertLine j (T.sptLeftParent j hj)).eval h := by
  set qi := T.sptLeftParent i hi
  set qj := T.sptLeftParent j hj
  set ri := revSlope (T.verts i) (T.verts qi)
  set rj := revSlope (T.verts j) (T.verts qj)
  have hri : 0 < ri := by
    simp only [ri, revSlope_eq]
    exact div_pos (sub_pos.mpr hpos_i) (sub_pos.mpr (T.strictMono_x (T.sptLeftParent_lt i hi)))
  have hrj : 0 < rj := by
    simp only [rj, revSlope_eq]
    exact div_pos (sub_pos.mpr hpos_j) (sub_pos.mpr (T.strictMono_x (T.sptLeftParent_lt j hj)))
  have hdx_ji : 0 < (T.verts i).1 - (T.verts j).1 := sub_pos.mpr (T.strictMono_x hji)
  have hbelow : revSlope (T.verts i) (T.verts j) ≤ ri := T.sptLeftParent_slope_ge i hi hji
  rw [revSlope_eq, div_le_iff₀ hdx_ji] at hbelow
  have hstep1 : (T.verts j).1 ≤ (T.verts i).1 - ((T.verts j).2 - (T.verts i).2) / ri := by
    have : ((T.verts j).2 - (T.verts i).2) / ri ≤ (T.verts i).1 - (T.verts j).1 :=
      (div_le_iff₀ hri).mpr (by linarith)
    linarith
  have hhj : 0 ≤ h - (T.verts j).2 := sub_nonneg.mpr ((T.vert_y_le_maxY j).trans hh)
  have hstep2 : (h - (T.verts j).2) / ri ≤ (h - (T.verts j).2) / rj :=
    div_le_div_of_nonneg_left hhj hrj hslope
  unfold negGVertLine
  rw [AffineLine.eval_eq, AffineLine.eval_eq]
  have h1 : 1 / ri * h + -((T.verts i).1 + (T.verts i).2 / ri) =
      -((T.verts i).1 - ((T.verts j).2 - (T.verts i).2) / ri) + (h - (T.verts j).2) / ri := by
    field_simp [hri.ne']
    ring
  have h2 : 1 / rj * h + -((T.verts j).1 + (T.verts j).2 / rj) =
      -(T.verts j).1 + (h - (T.verts j).2) / rj := by
    field_simp [hrj.ne']
    ring
  linarith

/-- Right-to-left prefix-maximum slope filter producing negated `gFunc` candidate lines in
strictly decreasing order of `a = 1 / r` (in reverse order before reversing). -/
noncomputable def filterGLinesLoopM (par : Fin T.n → Fin T.n) :
    (m : ℕ) → m < T.n → ℝ → List AffineLine → TimeM ℕ (List AffineLine)
  | 0, _, _, acc => pure acc
  | m + 1, hm, maxSlope, acc => do
    ✓
    let i : Fin T.n := ⟨m + 1, hm⟩
    let q := par i
    let r := revSlope (T.verts i) (T.verts q)
    if maxSlope < r then
      filterGLinesLoopM par m (by omega) r (T.negGVertLine i q :: acc)
    else
      filterGLinesLoopM par m (by omega) maxSlope acc

private lemma filterGLinesLoopM_time (par : Fin T.n → Fin T.n) (m : ℕ) (hm : m < T.n)
    (maxSlope : ℝ) (acc : List AffineLine) :
    (T.filterGLinesLoopM par m hm maxSlope acc).time ≤ m := by
  induction m generalizing maxSlope acc with
  | zero => simp [filterGLinesLoopM]
  | succ m ih =>
    simp only [filterGLinesLoopM, time_bind, time_tick]
    set i : Fin T.n := ⟨m + 1, hm⟩
    split_ifs
    · have hrec := ih (by omega) (revSlope (T.verts i) (T.verts (par i)))
        (T.negGVertLine i (par i) :: acc)
      omega
    · have hrec := ih (by omega) maxSlope acc
      omega

private lemma filterGLinesLoopM_len (par : Fin T.n → Fin T.n) (m : ℕ) (hm : m < T.n)
    (maxSlope : ℝ) (acc : List AffineLine) :
    ⟪T.filterGLinesLoopM par m hm maxSlope acc⟫.length ≤ acc.length + m := by
  induction m generalizing maxSlope acc with
  | zero => simp [filterGLinesLoopM]
  | succ m ih =>
    simp only [filterGLinesLoopM, ret_bind]
    set i : Fin T.n := ⟨m + 1, hm⟩
    split_ifs
    · have hrec := ih (by omega) (revSlope (T.verts i) (T.verts (par i)))
        (T.negGVertLine i (par i) :: acc)
      simp only [List.length_cons] at hrec
      omega
    · have hrec := ih (by omega) maxSlope acc
      omega

private def GFilterInv (m : ℕ) (maxSlope : ℝ) (acc : List AffineLine) : Prop :=
  0 ≤ maxSlope ∧
  (∀ ℓ ∈ acc, 0 < ℓ.a ∧ ∃ (i : Fin T.n) (hi : 0 < i.val),
    m < i.val ∧ (T.verts i).2 < (T.verts (T.sptLeftParent i hi)).2 ∧
    ℓ = T.negGVertLine i (T.sptLeftParent i hi)) ∧
  acc.Pairwise (fun ℓ₁ ℓ₂ => ℓ₁.a < ℓ₂.a) ∧
  (∀ ℓ ∈ acc, 1 / maxSlope ≤ ℓ.a) ∧
  (maxSlope = 0 ∨ ∃ (i : Fin T.n) (hi : 0 < i.val),
    m < i.val ∧ (T.verts i).2 < (T.verts (T.sptLeftParent i hi)).2 ∧
    revSlope (T.verts i) (T.verts (T.sptLeftParent i hi)) = maxSlope ∧
    T.negGVertLine i (T.sptLeftParent i hi) ∈ acc) ∧
  (∀ (i : Fin T.n) (hi : 0 < i.val), m < i.val →
    (T.verts i).2 < (T.verts (T.sptLeftParent i hi)).2 →
    revSlope (T.verts i) (T.verts (T.sptLeftParent i hi)) ≤ maxSlope ∧
    ∀ h, T.maxY ≤ h → ∃ ℓ ∈ acc, ℓ.eval h ≤ (T.negGVertLine i (T.sptLeftParent i hi)).eval h)

private lemma filterGLinesLoopM_spec (par : Fin T.n → Fin T.n)
    (hpar : ∀ (j : Fin T.n) (hj : 0 < j.val), par j = T.sptLeftParent j hj)
    (m : ℕ) (hm : m < T.n) (maxSlope : ℝ) (acc : List AffineLine)
    (hinv : T.GFilterInv m maxSlope acc) :
    ∃ maxS, T.GFilterInv 0 maxS ⟪T.filterGLinesLoopM par m hm maxSlope acc⟫ := by
  induction m generalizing maxSlope acc with
  | zero =>
    exact ⟨maxSlope, by simpa [filterGLinesLoopM] using hinv⟩
  | succ m ih =>
    simp only [filterGLinesLoopM, ret_bind]
    set i₀ : Fin T.n := ⟨m + 1, hm⟩
    have hi₀ : 0 < i₀.val := by simp [i₀]
    have hq : par i₀ = T.sptLeftParent i₀ hi₀ := hpar i₀ hi₀
    set r₀ := revSlope (T.verts i₀) (T.verts (par i₀))
    obtain ⟨hms0, hacc_mem, hacc_pw, hacc_ge, hmax_wit, hdom⟩ := hinv
    split_ifs with hrgt
    · have hr0_pos : 0 < r₀ := hms0.trans_lt hrgt
      have hy₀ : (T.verts i₀).2 < (T.verts (T.sptLeftParent i₀ hi₀)).2 := by
        have hr0' : 0 < revSlope (T.verts i₀) (T.verts (T.sptLeftParent i₀ hi₀)) := by
          rwa [← hq]
        rw [revSlope_eq] at hr0'
        have hdx : 0 < (T.verts i₀).1 - (T.verts (T.sptLeftParent i₀ hi₀)).1 :=
          sub_pos.mpr (T.strictMono_x (T.sptLeftParent_lt i₀ hi₀))
        linarith [(div_pos_iff_of_pos_right hdx).mp hr0']
      have ha₀ : (T.negGVertLine i₀ (par i₀)).a = 1 / r₀ := rfl
      apply ih (by omega) r₀ (T.negGVertLine i₀ (par i₀) :: acc)
      refine ⟨hr0_pos.le, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · exact ⟨by rw [ha₀]; exact one_div_pos.mpr hr0_pos, i₀, hi₀, by simp [i₀], hy₀,
            by rw [hq]⟩
        · obtain ⟨ha, i, hi, him, hy, rfl⟩ := hacc_mem ℓ hℓ'
          exact ⟨ha, i, hi, by omega, hy, rfl⟩
      · rw [List.pairwise_cons]
        refine ⟨fun ℓ hℓ => ?_, hacc_pw⟩
        rw [ha₀]
        rcases hms0.eq_or_lt with rfl | hms_pos
        · obtain ⟨_, i, hi, him, hy, rfl⟩ := hacc_mem ℓ hℓ
          have hle0 := (hdom i hi him hy).1
          have hpos_i : 0 < revSlope (T.verts i) (T.verts (T.sptLeftParent i hi)) := by
            rw [revSlope_eq]
            exact div_pos (sub_pos.mpr hy) (sub_pos.mpr (T.strictMono_x (T.sptLeftParent_lt i hi)))
          linarith
        · exact ((one_div_lt_one_div hr0_pos hms_pos).mpr hrgt).trans_le (hacc_ge ℓ hℓ)
      · intro ℓ hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · rw [ha₀]
        · rcases hms0.eq_or_lt with rfl | hms_pos
          · obtain ⟨_, i, hi, him, hy, rfl⟩ := hacc_mem ℓ hℓ'
            have hle0 := (hdom i hi him hy).1
            have hpos_i : 0 < revSlope (T.verts i) (T.verts (T.sptLeftParent i hi)) := by
              rw [revSlope_eq]
              exact div_pos (sub_pos.mpr hy)
                (sub_pos.mpr (T.strictMono_x (T.sptLeftParent_lt i hi)))
            linarith
          · exact ((one_div_lt_one_div hr0_pos hms_pos).mpr hrgt).le.trans (hacc_ge ℓ hℓ')
      · right
        exact ⟨i₀, hi₀, by simp [i₀], hy₀, by rw [← hq], by rw [← hq]; exact List.mem_cons_self⟩
      · intro i hi him hy
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt him) with heq | hgt
        · have hieq : i = i₀ := Fin.ext heq.symm
          subst hieq
          refine ⟨by rw [← hq], fun h _ => ⟨T.negGVertLine i₀ (par i₀), List.mem_cons_self,
            by rw [hq]⟩⟩
        · have ⟨hrl_i, hdom_i⟩ := hdom i hi hgt hy
          refine ⟨hrl_i.trans hrgt.le, fun h hh => ?_⟩
          obtain ⟨ℓ, hℓ, hle⟩ := hdom_i h hh
          exact ⟨ℓ, List.mem_cons_of_mem _ hℓ, hle⟩
    · have hrle : r₀ ≤ maxSlope := not_lt.mp hrgt
      apply ih (by omega) maxSlope acc
      refine ⟨hms0, ?_, hacc_pw, hacc_ge, ?_, ?_⟩
      · intro ℓ hℓ
        obtain ⟨ha, i, hi, him, hy, rfl⟩ := hacc_mem ℓ hℓ
        exact ⟨ha, i, hi, by omega, hy, rfl⟩
      · rcases hmax_wit with h0 | ⟨i, hi, him, hy, hr, hmem⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i, hi, by omega, hy, hr, hmem⟩
      · intro i hi him hy
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt him) with heq | hgt
        · have hieq : i = i₀ := Fin.ext heq.symm
          subst hieq
          have hrle' : revSlope (T.verts i₀) (T.verts (T.sptLeftParent i₀ hi)) ≤ maxSlope := by
            rwa [← hq]
          refine ⟨hrle', fun h hh => ?_⟩
          rcases hmax_wit with rfl | ⟨j, hj, hjm, hyj, hrj, hmemj⟩
          · have hpos_i : 0 < revSlope (T.verts i₀) (T.verts (T.sptLeftParent i₀ hi)) := by
              rw [revSlope_eq]
              exact div_pos (sub_pos.mpr hy)
                (sub_pos.mpr (T.strictMono_x (T.sptLeftParent_lt i₀ hi)))
            linarith
          · refine ⟨T.negGVertLine j (T.sptLeftParent j hj), hmemj, ?_⟩
            exact T.negGVertLine_le_of_slope_le hi hj (by change i₀.val < j.val; omega) hyj hy
              (by rw [hrj]; exact hrle') hh
        · exact hdom i hi hgt hy

/-- $O(n)$-time algorithm computing the piecewise-linear representation of $g(h)$ on
$[y(T), \infty)$ (**Lemma 8**, `lem:ATC.f(h)_properties_time_complexity`, `main.tex:548-565`). -/
noncomputable def computeGFuncM : TimeM ℕ (List PLPiece) := do
  let h₀ ← T.computeMaxYM
  let par ← T.computeSptLeftM
  let revLines ← T.filterGLinesLoopM par (T.n - 1) (by have := T.hn; omega) 0 []
  let lines ← listReverseM revLines
  let negEnv ← lowerEnvelopeM h₀ lines
  listMapM PLPiece.negLine negEnv

/-- Running time of `computeGFuncM`: at most $9 n$ ticks ($O(n)$). -/
theorem computeGFuncM_time : (T.computeGFuncM).time ≤ 9 * T.n := by
  unfold computeGFuncM
  simp only [time_bind, listReverseM_time, listReverseM_ret, listMapM_time]
  have h1 := T.computeMaxYM_time
  have h2 := T.computeSptLeftM_time
  have h3 := T.filterGLinesLoopM_time ⟪T.computeSptLeftM⟫ (T.n - 1) (by have := T.hn; omega) 0 []
  have h4 := T.filterGLinesLoopM_len ⟪T.computeSptLeftM⟫ (T.n - 1) (by have := T.hn; omega) 0 []
  have h5 := lowerEnvelopeM_time ⟪T.computeMaxYM⟫
    ⟪T.filterGLinesLoopM ⟪T.computeSptLeftM⟫ (T.n - 1) (by have := T.hn; omega) 0 []⟫.reverse
  have h6 := lowerEnvelopeM_length_le ⟪T.computeMaxYM⟫
    ⟪T.filterGLinesLoopM ⟪T.computeSptLeftM⟫ (T.n - 1) (by have := T.hn; omega) 0 []⟫.reverse
  simp only [List.length_nil, zero_add, List.length_reverse] at h3 h4 h5 h6
  omega

/-- The piecewise-linear representation of $g(h)$ has at most $n$ pieces. -/
theorem computeGFuncM_length_le : ⟪T.computeGFuncM⟫.length ≤ T.n := by
  unfold computeGFuncM
  simp only [ret_bind, listReverseM_ret, listMapM_ret, List.length_map]
  have h1 := lowerEnvelopeM_length_le ⟪T.computeMaxYM⟫
    ⟪T.filterGLinesLoopM ⟪T.computeSptLeftM⟫ (T.n - 1) (by have := T.hn; omega) 0 []⟫.reverse
  have h2 := T.filterGLinesLoopM_len ⟪T.computeSptLeftM⟫ (T.n - 1) (by have := T.hn; omega) 0 []
  simp only [List.length_nil, zero_add, List.length_reverse] at h1 h2
  omega

/-- Validity of the negated upper envelope for `gFunc`. -/
def IsValidUpperEnv (h₀ : ℝ) (env : List PLPiece) : Prop :=
  IsValidLowerEnv h₀ (env.map PLPiece.negLine)

/-- Unfolding characterization of `IsValidUpperEnv`. -/
theorem isValidUpperEnv_iff (h₀ : ℝ) (env : List PLPiece) :
    IsValidUpperEnv h₀ env ↔ IsValidLowerEnv h₀ (env.map PLPiece.negLine) := Iff.rfl

/-- Exact correctness and structural properties of `computeGFuncM` (**Lemma 8**,
`lem:ATC.f(h)_properties_time_complexity`, `main.tex:548-565`):
the returned list is a valid upper envelope on $[y(T), \infty)$ whose pieces all have negative
slopes (`p.line.a < 0`) and whose evaluation equals `T.gFunc h` for all `h ≥ T.maxY`. -/
theorem computeGFuncM_correct :
    IsValidUpperEnv T.maxY ⟪T.computeGFuncM⟫ ∧
    (∀ p ∈ ⟪T.computeGFuncM⟫, p.line.a < 0) ∧
    (∀ h, T.maxY ≤ h → evalUpperEnv ⟪T.computeGFuncM⟫ h = T.gFunc h) := by
  unfold computeGFuncM
  simp only [ret_bind, listReverseM_ret, listMapM_ret, T.computeMaxYM_ret]
  have hinit : T.GFilterInv (T.n - 1) 0 [] :=
    ⟨le_rfl, (fun _ h => nomatch h), List.Pairwise.nil, (fun _ h => nomatch h), Or.inl rfl,
      fun i _ hi => by have := i.isLt; omega⟩
  obtain ⟨maxS, _, hacc_mem, hacc_pw, _, _, hdom⟩ :=
    T.filterGLinesLoopM_spec ⟪T.computeSptLeftM⟫ T.computeSptLeftM_correct
      (T.n - 1) (by have := T.hn; omega) 0 [] hinit
  set revLines := ⟪T.filterGLinesLoopM ⟪T.computeSptLeftM⟫ (T.n - 1) (by have := T.hn; omega) 0 []⟫
  have hlines_pw : revLines.reverse.Pairwise (fun ℓ₁ ℓ₂ => ℓ₂.a < ℓ₁.a) :=
    List.pairwise_reverse.mpr hacc_pw
  obtain ⟨hvalid, hpiece_mem, hnil, heval⟩ := lowerEnvelopeM_spec T.maxY revLines.reverse hlines_pw
  set negEnv := ⟪lowerEnvelopeM T.maxY revLines.reverse⟫
  have hneg_invol : (negEnv.map PLPiece.negLine).map PLPiece.negLine = negEnv :=
    PLPiece.map_negLine_negLine negEnv
  refine ⟨by unfold IsValidUpperEnv; rwa [hneg_invol], ?_, fun h hh => ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hq_pos : 0 < q.line.a := (hacc_mem q.line (List.mem_reverse.mp (hpiece_mem q hq))).1
    rw [PLPiece.negLine_line, AffineLine.neg_a]
    linarith
  · rw [T.gFunc_eq_sup_verts]
    apply le_antisymm
    · cases hne : negEnv with
      | nil =>
        simp [evalUpperEnv_nil]
      | cons p rest =>
        have hne_lines : revLines.reverse ≠ [] := fun h0 => by
          have := hnil.mpr h0
          rw [hne] at this
          cases this
        obtain ⟨ℓ, hℓ, heq⟩ := (heval h hh).2 hne_lines
        have heq_val : evalPLAux p.line rest h = ℓ.eval h := by
          have : evalLowerEnv negEnv h = (ℓ.eval h : WithTop ℝ) := heq
          rw [hne, evalLowerEnv_cons] at this
          exact WithTop.coe_inj.mp this
        have hup_eq : evalUpperEnv ((p :: rest).map PLPiece.negLine) h =
            ((-(ℓ.eval h) : ℝ) : WithBot ℝ) := by
          simp only [List.map_cons, evalUpperEnv_cons, PLPiece.negLine_line, evalPLAux_negLine,
            heq_val]
        rw [hup_eq]
        obtain ⟨_, i, hi, _, hy, rfl⟩ := hacc_mem ℓ (List.mem_reverse.mp hℓ)
        have hg_eq : T.gPoint (T.verts i) h =
            ((-((T.negGVertLine i (T.sptLeftParent i hi)).eval h) : ℝ) : WithBot ℝ) := by
          rw [T.gPoint_vert_eq_rayHitX_sptLeft hi hh hy,
            T.negGVertLine_eval_eq_neg_rayHitX (T.sptLeftParent_lt i hi) hy, neg_neg]
        rw [← hg_eq]
        exact Finset.le_sup (f := fun j => T.gPoint (T.verts j) h) (Finset.mem_univ i)
    · rw [Finset.sup_le_iff]
      intro i _
      by_cases hi : 0 < i.val
      · by_cases hy : (T.verts i).2 < (T.verts (T.sptLeftParent i hi)).2
        · rw [T.gPoint_vert_eq_rayHitX_sptLeft hi hh hy]
          obtain ⟨ℓ, hℓ, hle⟩ := (hdom i hi hi hy).2 h hh
          have hlow := (heval h hh).1 ℓ (List.mem_reverse.mpr hℓ)
          cases hne : negEnv with
          | nil =>
            have hlines_nil : revLines.reverse = [] := hnil.mp hne
            have : ℓ ∈ ([] : List AffineLine) := hlines_nil ▸ List.mem_reverse.mpr hℓ
            cases this
          | cons p rest =>
            have hlow' : evalPLAux p.line rest h ≤ ℓ.eval h := by
              rw [hne, evalLowerEnv_cons] at hlow
              exact WithTop.coe_le_coe.mp hlow
            simp only [List.map_cons, evalUpperEnv_cons, PLPiece.negLine_line, evalPLAux_negLine]
            apply WithBot.coe_le_coe.mpr
            have hneg_eq := T.negGVertLine_eval_eq_neg_rayHitX (T.sptLeftParent_lt i hi) hy h
            linarith
        · rw [T.gPoint_vert_eq_bot_of_sptLeft_le hi (not_lt.mp hy)]
          exact bot_le
      · have h0 : i = ⟨0, by have := T.hn; omega⟩ := Fin.ext (by simp only; omega)
        have hv : T.verts i = T.firstVert := by rw [h0, T.firstVert_eq]
        rw [hv, T.gPoint_firstVert_eq_bot]
        exact bot_le

/-- **Lemma 8 (antitonicity of $g$)** (`lem:ATC.f(h)_properties_time_complexity`,
`main.tex:548-550`): $g(h)$ is monotone decreasing on $[y(T), \infty)$. -/
theorem gFunc_anti {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hle : h₁ ≤ h₂) :
    T.gFunc h₂ ≤ T.gFunc h₁ := by
  obtain ⟨hvalid, hneg, heval⟩ := T.computeGFuncM_correct
  rw [← heval h₁ hh₁, ← heval h₂ (hh₁.trans hle)]
  cases henv : ⟪T.computeGFuncM⟫ with
  | nil => simp [evalUpperEnv_nil]
  | cons p rest =>
    rw [henv] at hvalid hneg
    have hval1 : evalPLAux p.line rest h₁ =
        -(evalPLAux p.line.neg (rest.map PLPiece.negLine) h₁) := by
      rw [evalPLAux_negLine, neg_neg]
    have hval2 : evalPLAux p.line rest h₂ =
        -(evalPLAux p.line.neg (rest.map PLPiece.negLine) h₂) := by
      rw [evalPLAux_negLine, neg_neg]
    obtain ⟨q, hq, heq2⟩ := evalLowerEnv_piece_eq
      (p := p.negLine) (rest := rest.map PLPiece.negLine) (h := h₂)
    rw [evalLowerEnv_cons, PLPiece.negLine_line] at heq2
    have hq_val : evalPLAux p.line.neg (rest.map PLPiece.negLine) h₂ = q.line.eval h₂ :=
      WithTop.coe_inj.mp heq2
    have h1_le : evalPLAux p.line.neg (rest.map PLPiece.negLine) h₁ ≤ q.line.eval h₁ := by
      simpa only [PLPiece.negLine_line] using evalPLAux_le_piece hvalid h₁ q hq
    have hq_pos : 0 < q.line.a := by
      rcases List.mem_map.mp (show q ∈ (p :: rest).map PLPiece.negLine from hq) with ⟨r, hr, rfl⟩
      rw [PLPiece.negLine_line, AffineLine.neg_a]
      linarith [hneg r hr]
    have hmono : q.line.eval h₁ ≤ q.line.eval h₂ := by
      rw [AffineLine.eval_eq, AffineLine.eval_eq]
      nlinarith
    simp only [evalUpperEnv_cons, hval1, hval2, hq_val]
    exact WithBot.coe_le_coe.mpr (by linarith)

/-- Strict antitonicity of $g(h)$ whenever $g(h_1) \ne \bot$. -/
theorem gFunc_strictAnti_of_ne_bot {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hlt : h₁ < h₂)
    (hne : T.gFunc h₁ ≠ ⊥) : T.gFunc h₂ < T.gFunc h₁ := by
  obtain ⟨hvalid, hneg, heval⟩ := T.computeGFuncM_correct
  rw [← heval h₁ hh₁] at hne ⊢
  rw [← heval h₂ (hh₁.trans hlt.le)]
  cases henv : ⟪T.computeGFuncM⟫ with
  | nil => simp [evalUpperEnv_nil, henv] at hne
  | cons p rest =>
    rw [henv] at hvalid hneg
    have hval1 : evalPLAux p.line rest h₁ =
        -(evalPLAux p.line.neg (rest.map PLPiece.negLine) h₁) := by
      rw [evalPLAux_negLine, neg_neg]
    have hval2 : evalPLAux p.line rest h₂ =
        -(evalPLAux p.line.neg (rest.map PLPiece.negLine) h₂) := by
      rw [evalPLAux_negLine, neg_neg]
    obtain ⟨q, hq, heq2⟩ := evalLowerEnv_piece_eq
      (p := p.negLine) (rest := rest.map PLPiece.negLine) (h := h₂)
    rw [evalLowerEnv_cons, PLPiece.negLine_line] at heq2
    have hq_val : evalPLAux p.line.neg (rest.map PLPiece.negLine) h₂ = q.line.eval h₂ :=
      WithTop.coe_inj.mp heq2
    have h1_le : evalPLAux p.line.neg (rest.map PLPiece.negLine) h₁ ≤ q.line.eval h₁ := by
      simpa only [PLPiece.negLine_line] using evalPLAux_le_piece hvalid h₁ q hq
    have hq_pos : 0 < q.line.a := by
      rcases List.mem_map.mp (show q ∈ (p :: rest).map PLPiece.negLine from hq) with ⟨r, hr, rfl⟩
      rw [PLPiece.negLine_line, AffineLine.neg_a]
      linarith [hneg r hr]
    have hmono : q.line.eval h₁ < q.line.eval h₂ := by
      rw [AffineLine.eval_eq, AffineLine.eval_eq]
      nlinarith
    simp only [evalUpperEnv_cons, hval1, hval2, hq_val]
    exact WithBot.coe_lt_coe.mpr (by linarith)

end Terrain

end Papers.arxiv_2505_02373
