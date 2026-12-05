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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.ATCMultiDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Guard Stage Monotonicity, Polynomial Root Collection, and Stage Invariants

This module provides the foundational building blocks shared by multi-guard interval refinement
(**Lemma 15**) and the iterative $I_{i-1} \to I_i$ step (**Lemma 16**, **Theorems 2–3**):
1. `multiAppendM`, `collectPolyRootsM`, and `poly_sign_const_of_no_roots` for real-RAM root
   collection and constant-sign propagation on root-free altitude intervals.
2. Altitude monotonicity of the recursive greedy stages (`fFuncI_mono`, `gFuncI_anti`,
   `unseen_anti`).
3. `MultiInterval i` and its exact stage invariant `Terrain.ValidMultiInterval`.
4. Exact crossing polynomials `sptCrossPoly`, `vertCrossPoly`, `twoCutCrossPoly`, and
   sign-negativity of `shadowHitAlpha` for both left and right shadow rays.

## Main definitions

- `Papers.arxiv_2505_02373.collectPolyRootsM`: real-RAM root collector over a polynomial list.
- `Papers.arxiv_2505_02373.MultiInterval`: altitude bracket `(lo, hi]` with active
  `RatFuncDeg i (i - 1)` trajectories `fnF`, `fnG`.
- `Papers.arxiv_2505_02373.Terrain.ValidMultiInterval`: exact inductive invariant for $I_i$.
- `Papers.arxiv_2505_02373.Terrain.sptCrossPoly`, `vertCrossPoly`, `twoCutCrossPoly`:
  crossing polynomials for stage refinement.

## Main results

- `Papers.arxiv_2505_02373.collectPolyRootsM_spec`, `poly_sign_const_of_no_roots`.
- `Papers.arxiv_2505_02373.Terrain.fFuncI_mono`, `gFuncI_anti`, `unseen_anti`.
- `Papers.arxiv_2505_02373.Terrain.shadowHitAlpha_neg_of_left_shadow`,
  `shadowHitAlpha_neg_of_right_shadow`.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology

/-! ### Polynomial root collection and sign constancy -/

/-- Linear-time append in `TimeM ℕ`, charging `xs.length` ticks. -/
def multiAppendM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], ys => pure ys
  | x :: xs, ys => do
    ✓
    let rest ← multiAppendM xs ys
    pure (x :: rest)

/-- Specification and exact tick count of `multiAppendM`. -/
theorem multiAppendM_spec {α : Type*} (xs ys : List α) :
    ⟪multiAppendM xs ys⟫ = xs ++ ys ∧ (multiAppendM xs ys).time = xs.length := by
  induction xs with
  | nil => simp [multiAppendM]
  | cons x xs ih => simp [multiAppendM, ih]; omega

/-- Collect all distinct real roots on `(lo, hi)` of a list of real polynomials `ps` into `acc`,
charging at most `∑ P ∈ ps, (2 * P.natDegree + 1)` ticks and adding at most
`∑ P ∈ ps, P.natDegree` roots. -/
noncomputable def collectPolyRootsM (lo : ℝ) (hi : WithTop ℝ) :
    List ℝ[X] → List ℝ → TimeM ℕ (List ℝ)
  | [], acc => pure acc
  | P :: rest, acc => do
    let rs ← polyRootsOnM P lo hi
    let acc' ← multiAppendM rs acc
    collectPolyRootsM lo hi rest acc'

/-- Exact time, length, and completeness bounds for `collectPolyRootsM`. -/
theorem collectPolyRootsM_spec (lo : ℝ) (hi : WithTop ℝ) (d : ℕ) (ps : List ℝ[X])
    (hdeg : ∀ P ∈ ps, P.natDegree ≤ d) (acc : List ℝ) :
    (collectPolyRootsM lo hi ps acc).time ≤ (2 * d + 1) * ps.length ∧
    ⟪collectPolyRootsM lo hi ps acc⟫.length ≤ acc.length + d * ps.length ∧
    (∀ x ∈ acc, x ∈ ⟪collectPolyRootsM lo hi ps acc⟫) ∧
    (∀ P ∈ ps, P ≠ 0 → ∀ r : ℝ, P.eval r = 0 → lo < r → (r : WithTop ℝ) < hi →
      r ∈ ⟪collectPolyRootsM lo hi ps acc⟫) := by
  induction ps generalizing acc with
  | nil => simp [collectPolyRootsM]
  | cons P rest ih =>
    simp only [collectPolyRootsM, time_bind, ret_bind, List.length_cons]
    have hPd : P.natDegree ≤ d := hdeg P List.mem_cons_self
    have hrest_d : ∀ Q ∈ rest, Q.natDegree ≤ d :=
      fun Q hQ => hdeg Q (List.mem_cons_of_mem P hQ)
    set rs := ⟪polyRootsOnM P lo hi⟫
    have hrs_len : rs.length ≤ d := (polyRootsOnM_length_le P lo hi).trans hPd
    have hrs_time : (polyRootsOnM P lo hi).time = P.natDegree + 1 := polyRootsOnM_time P lo hi
    have ⟨happ_ret, happ_time⟩ := multiAppendM_spec rs acc
    have ⟨ht, hl, hsub, hmem⟩ := ih hrest_d (rs ++ acc)
    rw [happ_ret]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrs_time, happ_time]
      have h1 : (2 * d + 1) * (rest.length + 1) = (2 * d + 1) * rest.length + (2 * d + 1) := by
        ring
      omega
    · rw [List.length_append] at hl
      have h1 : d * (rest.length + 1) = d * rest.length + d := by ring
      omega
    · intro x hx; exact hsub x (List.mem_append_right rs hx)
    · intro Q hQ hQne r hr hr1 hr2
      rcases List.mem_cons.mp hQ with rfl | hQr
      · exact hsub r
          (List.mem_append_left acc ((polyRootsOnM_mem hQne lo hi r).mpr ⟨hr, hr1, hr2⟩))
      · exact hmem Q hQr hQne r hr hr1 hr2

/-- Universal constant-sign lemma for any polynomial `P : ℝ[X]` (zero or nonzero) whose roots on
`(lo, hi)` are excluded from the subinterval `(lo', hi') ⊆ (lo, hi)`. -/
theorem poly_sign_const_of_no_roots (P : ℝ[X]) {lo lo' : ℝ} {hi hi' : WithTop ℝ}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (hno : P ≠ 0 → ∀ r : ℝ, P.eval r = 0 → lo < r → (r : WithTop ℝ) < hi →
      r ≤ lo' ∨ hi' ≤ (r : WithTop ℝ))
    {h₁ h₂ : ℝ} (h1a : lo' < h₁) (h1b : (h₁ : WithTop ℝ) < hi')
    (h2a : lo' < h₂) (h2b : (h₂ : WithTop ℝ) < hi') :
    (0 < P.eval h₁ ↔ 0 < P.eval h₂) ∧
    (0 ≤ P.eval h₁ ↔ 0 ≤ P.eval h₂) ∧
    (P.eval h₁ = 0 ↔ P.eval h₂ = 0) := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hne : ∀ h : ℝ, lo' < h → (h : WithTop ℝ) < hi' → P.eval h ≠ 0 := by
      intro h ha hb h0
      rcases hno hP h h0 (hlo.trans_lt ha) (hb.trans_le hhi) with hle | hge
      · exact ha.not_ge hle
      · exact hb.not_ge hge
    have hpos : ∀ a b : ℝ, lo' < a → (a : WithTop ℝ) < hi' →
        lo' < b → (b : WithTop ℝ) < hi' → 0 < P.eval a → 0 < P.eval b := by
      intro a b ha1 ha2 hb1 hb2 hpa
      by_contra hle
      have hnb : P.eval b < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne b hb1 hb2)
      rcases le_or_gt a b with hab | hba
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) from ⟨hnb.le, hpa.le⟩)
        exact hne c (ha1.trans_le hc.1) ((WithTop.coe_le_coe.mpr hc.2).trans_lt hb2) hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hba.le P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) from ⟨hnb.le, hpa.le⟩)
        exact hne c (hb1.trans_le hc.1) ((WithTop.coe_le_coe.mpr hc.2).trans_lt ha2) hc0
    have h1ne := hne h₁ h1a h1b
    have h2ne := hne h₂ h2a h2b
    have hiff_pos : 0 < P.eval h₁ ↔ 0 < P.eval h₂ :=
      ⟨hpos h₁ h₂ h1a h1b h2a h2b, hpos h₂ h₁ h2a h2b h1a h1b⟩
    refine ⟨hiff_pos, ?_, by simp [h1ne, h2ne]⟩
    constructor
    · intro hle; exact (hiff_pos.mp (lt_of_le_of_ne hle h1ne.symm)).le
    · intro hle; exact (hiff_pos.mpr (lt_of_le_of_ne hle h2ne.symm)).le

/-- Helper inequality: for `a ≤ 6 * i * n` with `i < n` and `2 ≤ n`,
`Nat.clog 2 a ≤ 3 * Nat.clog 2 (2 * n)`. -/
theorem clog_mul_le_three_clog {i n a : ℕ} (hn : 2 ≤ n) (hi : i < n) (ha : a ≤ 6 * i * n) :
    Nat.clog 2 a ≤ 3 * Nat.clog 2 (2 * n) := by
  have h1 : a ≤ (2 * n) ^ 3 := by
    have hin : i * n ≤ n * n := Nat.mul_le_mul_right n hi.le
    have h6 : 6 * i * n ≤ 8 * n * n * n := by nlinarith
    have h8 : 8 * n * n * n = (2 * n) ^ 3 := by ring
    omega
  calc Nat.clog 2 a ≤ Nat.clog 2 ((2 * n) ^ 3) := Nat.clog_mono_right 2 h1
    _ ≤ 3 * Nat.clog 2 (2 * n) := by
      have hpow : (2 * n) ^ 3 ≤ (2 ^ Nat.clog 2 (2 * n)) ^ 3 :=
        Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two (2 * n)) 3
      rw [← Nat.pow_mul, mul_comm (Nat.clog 2 (2 * n)) 3] at hpow
      exact Nat.clog_le_of_le_pow hpow

/-- Certified altitude interval `I_i = (lo, hi]` for stage `i ≥ 1` (`main.tex:868-917`), carrying
the exact `RatFuncDeg i (i - 1)` trajectories `fnF` and `fnG` representing $f_i$ and $g_i$. -/
structure MultiInterval (i : ℕ) where
  /-- Lower endpoint $y_i$ of the half-open interval $(y_i, y'_i]$. -/
  lo : ℝ
  /-- Upper endpoint $y'_i \in \mathbb{R} \cup \{+\infty\}$. -/
  hi : WithTop ℝ
  /-- Active $\Pi_{i, i-1}$ rational function representing $f_i(h)$ on `(lo, hi)`. -/
  fnF : RatFuncDeg i (i - 1)
  /-- Active $\Pi_{i, i-1}$ rational function representing $g_i(h)$ on `(lo, hi)`. -/
  fnG : RatFuncDeg i (i - 1)

namespace Terrain

variable (T : Terrain)

/-! ### Altitude monotonicity of recursive greedy stages (`fFuncI`, `gFuncI`, `unseen`) -/

/-- Pointwise altitude monotonicity of `fPoint`: raising $h$ increases `T.fPoint p h`. -/
theorem fPoint_mono_h {p : ℝ × ℝ} {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    T.fPoint p h₁ ≤ T.fPoint p h₂ := by
  rw [T.le_fPoint_iff]
  intro j hxj hyj
  refine (T.fPoint_le_rayHitX (h := h₁) hxj hyj).trans (WithTop.coe_le_coe.mpr ?_)
  rw [rayHitX_eq, rayHitX_eq]
  have hdx : 0 < (T.verts j).1 - p.1 := sub_pos.mpr hxj
  have hdy : 0 < (T.verts j).2 - p.2 := sub_pos.mpr hyj
  have h1 : (h₁ - p.2) * ((T.verts j).1 - p.1) ≤ (h₂ - p.2) * ((T.verts j).1 - p.1) :=
    mul_le_mul_of_nonneg_right (by linarith) hdx.le
  linarith [div_le_div_of_nonneg_right h1 hdy.le]

/-- Pointwise altitude antimonotonicity of `gPoint`: raising $h$ decreases `T.gPoint p h`. -/
theorem gPoint_anti_h {p : ℝ × ℝ} {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    T.gPoint p h₂ ≤ T.gPoint p h₁ := by
  rw [T.gPoint_le_iff]
  intro j hxj hyj
  refine (WithBot.coe_le_coe.mpr ?_).trans (T.rayHitX_le_gPoint (h := h₁) hxj hyj)
  rw [rayHitX_eq, rayHitX_eq]
  have hdx : 0 < p.1 - (T.verts j).1 := sub_pos.mpr hxj
  have hdy : 0 < (T.verts j).2 - p.2 := sub_pos.mpr hyj
  have h1 : (h₂ - p.2) * ((T.verts j).1 - p.1) ≤ (h₁ - p.2) * ((T.verts j).1 - p.1) := by
    nlinarith
  linarith [div_le_div_of_nonneg_right h1 hdy.le]

/-- Simultaneous altitude monotonicity of `greedyStageAux m`: as $h$ increases ($T.\text{maxY} \le
h_1 \le h_2$), the unseen set shrinks, $f_{m+1}(h)$ increases, and $g_{m+1}(h)$ decreases. -/
theorem greedyStageAux_mono_h {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hle : h₁ ≤ h₂) (m : ℕ) :
    (T.greedyStageAux m h₂).2.2 ⊆ (T.greedyStageAux m h₁).2.2 ∧
    (T.greedyStageAux m h₁).1 ≤ (T.greedyStageAux m h₂).1 ∧
    (T.greedyStageAux m h₂).2.1 ≤ (T.greedyStageAux m h₁).2.1 := by
  have hh₂ : T.maxY ≤ h₂ := hh₁.trans hle
  induction m with
  | zero =>
    simp only [T.greedyStageAux_zero]
    exact ⟨Set.Subset.refl _, T.fFunc_mono hh₁ hle, T.gFunc_anti hh₁ hle⟩
  | succ m ih =>
    obtain ⟨hsub_m, hf_m, hg_m⟩ := ih
    have hS_sub : (T.greedyStageAux (m + 1) h₂).2.2 ⊆ (T.greedyStageAux (m + 1) h₁).2.2 := by
      intro p hp
      rw [T.greedyStageAux_succ m h₂] at hp; dsimp only at hp
      rw [T.greedyStageAux_succ m h₁]; dsimp only
      cases hf2 : (T.greedyStageAux m h₂).1 with
      | top => rw [hf2] at hp; exact hp.elim
      | coe fx2 =>
        cases hg2 : (T.greedyStageAux m h₂).2.1 with
        | bot => rw [hf2, hg2] at hp; exact hp.elim
        | coe gx2 =>
          rw [hf2, hg2] at hp
          by_cases hlt2 : fx2 < gx2
          · simp only [hlt2, ↓reduceIte] at hp
            cases hf1 : (T.greedyStageAux m h₁).1 with
            | top => rw [hf1, hf2] at hf_m; simp at hf_m
            | coe fx1 =>
              cases hg1 : (T.greedyStageAux m h₁).2.1 with
              | bot => rw [hg1, hg2] at hg_m; simp at hg_m
              | coe gx1 =>
                have hfx12 : fx1 ≤ fx2 := WithTop.coe_le_coe.mp (hf1 ▸ hf2 ▸ hf_m)
                have hgx21 : gx2 ≤ gx1 := WithBot.coe_le_coe.mp (hg1 ▸ hg2 ▸ hg_m)
                have hlt1 : fx1 < gx1 := by linarith
                simp only [hlt1, ↓reduceIte]
                refine ⟨hsub_m hp.1, ?_⟩
                rintro (hv1 | hv2)
                · apply hp.2; left
                  have hvis1 : T.Visible (fx1, h₁) p := (T.mem_visSet_iff _ _).mp hv1
                  have hvis2 := T.visible_of_add_y_nonneg (sub_nonneg.mpr hle) hvis1
                  have heq : (fx1, h₁ + (h₂ - h₁)) = (fx1, h₂) := by ext <;> [rfl; ring]
                  rw [heq] at hvis2
                  have hgr := (T.guard_location_greedy_recursive (i := m + 1) hh₂).1 fx2 fx1
                    (by rw [T.fFuncI_eq, Nat.add_sub_cancel, hf2]) hfx12
                  by_contra hnot2
                  exact (hgr ⟨by rw [T.unseen_eq, Nat.add_sub_cancel]; exact hp.1, hnot2⟩).2
                    ((T.mem_visSet_iff _ _).mpr hvis2)
                · apply hp.2; right
                  have hvis1 : T.Visible (gx1, h₁) p := (T.mem_visSet_iff _ _).mp hv2
                  have hvis2 := T.visible_of_add_y_nonneg (sub_nonneg.mpr hle) hvis1
                  have heq : (gx1, h₁ + (h₂ - h₁)) = (gx1, h₂) := by ext <;> [rfl; ring]
                  rw [heq] at hvis2
                  have hgr := (T.guard_location_greedy_recursive (i := m + 1) hh₂).2 gx2 gx1
                    (by rw [T.gFuncI_eq, Nat.add_sub_cancel, hg2]) hgx21
                  by_contra hnot2
                  exact (hgr ⟨by rw [T.unseen_eq, Nat.add_sub_cancel]; exact hp.1, hnot2⟩).2
                    ((T.mem_visSet_iff _ _).mpr hvis2)
          · simp only [hlt2, ↓reduceIte] at hp; exact hp.elim
    have ⟨_, hfg1, _, _, _, _⟩ := T.greedyStageAux_invariant hh₁ (m + 1)
    have ⟨_, _, hf_sh2, hg_sh2, _, _⟩ := T.greedyStageAux_invariant hh₂ (m + 1)
    refine ⟨hS_sub, ?_, ?_⟩
    · by_contra hgt
      cases hf2 : (T.greedyStageAux (m + 1) h₂).1 with
      | top => rw [hf2] at hgt; exact hgt le_top
      | coe x2 =>
        cases hf1 : (T.greedyStageAux (m + 1) h₁).1 with
        | top =>
          obtain ⟨q, hq, hqf⟩ := hf_sh2 (x2 + 1)
            (by rw [hf2]; exact WithTop.coe_lt_coe.mpr (by linarith))
          have hq1 := (hfg1 q (hS_sub hq)).1
          rw [hf1] at hq1
          exact not_top_lt ((hq1.trans (T.fPoint_mono_h hle)).trans_lt hqf)
        | coe x1 =>
          have hlt : x2 < x1 := WithTop.coe_lt_coe.mp (hf1 ▸ hf2 ▸ not_le.mp hgt)
          obtain ⟨p, hp, hfp⟩ := hf_sh2 x1 (by rw [hf2]; exact WithTop.coe_lt_coe.mpr hlt)
          have h1 := (hfg1 p (hS_sub hp)).1
          rw [hf1] at h1
          exact hfp.not_ge (h1.trans (T.fPoint_mono_h hle))
    · by_contra hgt
      cases hg1 : (T.greedyStageAux (m + 1) h₁).2.1 with
      | bot =>
        cases hg2 : (T.greedyStageAux (m + 1) h₂).2.1 with
        | bot => rw [hg1, hg2] at hgt; exact hgt le_rfl
        | coe x2 =>
          obtain ⟨q, hq, hqg⟩ := hg_sh2 (x2 - 1)
            (by rw [hg2]; exact WithBot.coe_lt_coe.mpr (by linarith))
          have hq1 := (hfg1 q (hS_sub hq)).2
          rw [hg1] at hq1
          exact not_lt_bot (hqg.trans_le ((T.gPoint_anti_h hle).trans hq1))
      | coe x1 =>
        cases hg2 : (T.greedyStageAux (m + 1) h₂).2.1 with
        | bot => rw [hg2] at hgt; exact hgt bot_le
        | coe x2 =>
          have hlt : x1 < x2 := WithBot.coe_lt_coe.mp (hg1 ▸ hg2 ▸ not_le.mp hgt)
          obtain ⟨p, hp, hgp⟩ := hg_sh2 x1 (by rw [hg2]; exact WithBot.coe_lt_coe.mpr hlt)
          have h1 := (hfg1 p (hS_sub hp)).2
          rw [hg1] at h1
          exact hgp.not_ge ((T.gPoint_anti_h hle).trans h1)

/-- Altitude monotonicity of `T.fFuncI i`. -/
theorem fFuncI_mono (i : ℕ) {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hle : h₁ ≤ h₂) :
    T.fFuncI i h₁ ≤ T.fFuncI i h₂ := by
  rw [T.fFuncI_eq, T.fFuncI_eq]
  exact (T.greedyStageAux_mono_h hh₁ hle (i - 1)).2.1

/-- Altitude antimonotonicity of `T.gFuncI i`. -/
theorem gFuncI_anti (i : ℕ) {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hle : h₁ ≤ h₂) :
    T.gFuncI i h₂ ≤ T.gFuncI i h₁ := by
  rw [T.gFuncI_eq, T.gFuncI_eq]
  exact (T.greedyStageAux_mono_h hh₁ hle (i - 1)).2.2

/-- Altitude antimonotonicity of `T.unseen i`. -/
theorem unseen_anti (i : ℕ) {h₁ h₂ : ℝ} (hh₁ : T.maxY ≤ h₁) (hle : h₁ ≤ h₂) :
    T.unseen i h₂ ⊆ T.unseen i h₁ := by
  rw [T.unseen_eq, T.unseen_eq]
  exact (T.greedyStageAux_mono_h hh₁ hle (i - 1)).1

/-! ### Exact stage interval invariant `ValidMultiInterval` -/

/-- Exact invariant of the stage-$i$ altitude interval $I_i = (\text{lo}, \text{hi}]$
(`main.tex:868-917`) for $k$ guards (`1 ≤ i`, `2 * i ≤ k`). -/
def ValidMultiInterval (k i : ℕ) (I : MultiInterval i) : Prop :=
  T.maxY ≤ I.lo ∧ (I.lo : WithTop ℝ) < I.hi ∧
  I.lo < T.optAltitude k ∧ (T.optAltitude k : WithTop ℝ) ≤ I.hi ∧
  I.fnF.PosOn I.lo I.hi ∧ I.fnG.PosOn I.lo I.hi ∧
  (∀ h : ℝ, I.lo < h → (h : WithTop ℝ) < I.hi →
    T.fFuncI i h = (I.fnF.eval h : WithTop ℝ) ∧
    T.gFuncI i h = (I.fnG.eval h : WithBot ℝ) ∧
    I.fnF.eval h < I.fnG.eval h) ∧
  (∀ h : ℝ, I.lo < h → (h : WithTop ℝ) < I.hi →
    ∀ m : Fin T.n, T.gPoint (T.verts m) h ≠ (I.fnF.eval h : WithBot ℝ) ∧
      T.fPoint (T.verts m) h ≠ (I.fnG.eval h : WithTop ℝ)) ∧
  (∀ h₁ h₂ : ℝ, I.lo < h₁ → (h₁ : WithTop ℝ) < I.hi →
    I.lo < h₂ → (h₂ : WithTop ℝ) < I.hi →
    (∀ m : Fin T.n, (I.fnF.eval h₁ < (T.verts m).1 ↔ I.fnF.eval h₂ < (T.verts m).1) ∧
      ((T.verts m).1 < I.fnG.eval h₁ ↔ (T.verts m).1 < I.fnG.eval h₂)) ∧
    (∀ m : Fin T.n,
      (T.gPoint (T.verts m) h₁ ≤ (I.fnF.eval h₁ : WithBot ℝ) ↔
        T.gPoint (T.verts m) h₂ ≤ (I.fnF.eval h₂ : WithBot ℝ)) ∧
      ((I.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₁ ↔
        (I.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₂)) ∧
    T.fullVisSet i h₁ = T.fullVisSet i h₂ ∧
    T.partialLeftSet i h₁ = T.partialLeftSet i h₂ ∧
    T.partialRightSet i h₁ = T.partialRightSet i h₂)

/-- Characterization of `ValidMultiInterval` across module boundaries. -/
theorem validMultiInterval_iff (k i : ℕ) (I : MultiInterval i) :
    T.ValidMultiInterval k i I ↔
      T.maxY ≤ I.lo ∧ (I.lo : WithTop ℝ) < I.hi ∧
      I.lo < T.optAltitude k ∧ (T.optAltitude k : WithTop ℝ) ≤ I.hi ∧
      I.fnF.PosOn I.lo I.hi ∧ I.fnG.PosOn I.lo I.hi ∧
      (∀ h : ℝ, I.lo < h → (h : WithTop ℝ) < I.hi →
        T.fFuncI i h = (I.fnF.eval h : WithTop ℝ) ∧
        T.gFuncI i h = (I.fnG.eval h : WithBot ℝ) ∧
        I.fnF.eval h < I.fnG.eval h) ∧
      (∀ h : ℝ, I.lo < h → (h : WithTop ℝ) < I.hi →
        ∀ m : Fin T.n, T.gPoint (T.verts m) h ≠ (I.fnF.eval h : WithBot ℝ) ∧
          T.fPoint (T.verts m) h ≠ (I.fnG.eval h : WithTop ℝ)) ∧
      (∀ h₁ h₂ : ℝ, I.lo < h₁ → (h₁ : WithTop ℝ) < I.hi →
        I.lo < h₂ → (h₂ : WithTop ℝ) < I.hi →
        (∀ m : Fin T.n, (I.fnF.eval h₁ < (T.verts m).1 ↔ I.fnF.eval h₂ < (T.verts m).1) ∧
          ((T.verts m).1 < I.fnG.eval h₁ ↔ (T.verts m).1 < I.fnG.eval h₂)) ∧
        (∀ m : Fin T.n,
          (T.gPoint (T.verts m) h₁ ≤ (I.fnF.eval h₁ : WithBot ℝ) ↔
            T.gPoint (T.verts m) h₂ ≤ (I.fnF.eval h₂ : WithBot ℝ)) ∧
          ((I.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₁ ↔
            (I.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts m) h₂)) ∧
        T.fullVisSet i h₁ = T.fullVisSet i h₂ ∧
        T.partialLeftSet i h₁ = T.partialLeftSet i h₂ ∧
        T.partialRightSet i h₁ = T.partialRightSet i h₂) := by rfl

/-! ### Crossing polynomials and shadow denominator sign lemmas -/

/-- Build the degree-`≤ i` polynomial whose zeros are solutions of
`fn.eval h = rayHitX (T.verts m) (T.verts p) h` (`p.2 > m.2`). -/
noncomputable def sptCrossPoly {i : ℕ} (fn : RatFuncDeg i (i - 1)) (m p : Fin T.n) : ℝ[X] :=
  let vm := T.verts m
  let vp := T.verts p
  (C (vm.1 * (vp.2 - vm.2) - vm.2 * (vp.1 - vm.1)) + C (vp.1 - vm.1) * X) * fn.den -
    C (vp.2 - vm.2) * fn.num

/-- Degree bound for `sptCrossPoly`. -/
theorem sptCrossPoly_natDegree_le {i : ℕ} (hi : 1 ≤ i) (fn : RatFuncDeg i (i - 1))
    (m p : Fin T.n) : (T.sptCrossPoly fn m p).natDegree ≤ i := by
  unfold sptCrossPoly
  have hlin : (C ((T.verts m).1 * ((T.verts p).2 - (T.verts m).2) -
      (T.verts m).2 * ((T.verts p).1 - (T.verts m).1)) +
      C ((T.verts p).1 - (T.verts m).1) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X])))
  have h1 : ((C ((T.verts m).1 * ((T.verts p).2 - (T.verts m).2) -
      (T.verts m).2 * ((T.verts p).1 - (T.verts m).1)) +
      C ((T.verts p).1 - (T.verts m).1) * X) * fn.den).natDegree ≤ i :=
    (natDegree_mul_le).trans (by have := fn.den_deg; omega)
  have h2 : (C ((T.verts p).2 - (T.verts m).2) * fn.num).natDegree ≤ i :=
    (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact fn.num_deg)
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

/-- Evaluation identity for `sptCrossPoly`. -/
theorem sptCrossPoly_eval_eq {i : ℕ} (fn : RatFuncDeg i (i - 1)) (m p : Fin T.n)
    {h : ℝ} (hden : 0 < fn.den.eval h) (hy : (T.verts m).2 < (T.verts p).2) :
    (T.sptCrossPoly fn m p).eval h =
      ((T.verts p).2 - (T.verts m).2) * fn.den.eval h *
        (rayHitX (T.verts m) (T.verts p) h - fn.eval h) := by
  unfold sptCrossPoly
  rw [RatFuncDeg.eval_eq, rayHitX_eq]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
  have hdy : (T.verts p).2 - (T.verts m).2 ≠ 0 := (sub_pos.mpr hy).ne'
  field_simp [hdy, hden.ne']
  ring

/-- Build the degree-`≤ i` polynomial `fn.num - C (T.verts m).1 * fn.den` for vertex-crossing
detection. -/
noncomputable def vertCrossPoly {i : ℕ} (fn : RatFuncDeg i (i - 1)) (m : Fin T.n) : ℝ[X] :=
  fn.num - C (T.verts m).1 * fn.den

/-- Degree bound for `vertCrossPoly`. -/
theorem vertCrossPoly_natDegree_le {i : ℕ} (fn : RatFuncDeg i (i - 1)) (m : Fin T.n) :
    (T.vertCrossPoly fn m).natDegree ≤ i := by
  unfold vertCrossPoly
  have h2 : (C (T.verts m).1 * fn.den).natDegree ≤ i :=
    (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; have := fn.den_deg; omega)
  exact (natDegree_sub_le _ _).trans (max_le fn.num_deg h2)

/-- Evaluation identity for `vertCrossPoly`. -/
theorem vertCrossPoly_eval_eq {i : ℕ} (fn : RatFuncDeg i (i - 1)) (m : Fin T.n)
    {h : ℝ} (hden : 0 < fn.den.eval h) :
    (T.vertCrossPoly fn m).eval h = fn.den.eval h * (fn.eval h - (T.verts m).1) := by
  unfold vertCrossPoly
  rw [RatFuncDeg.eval_eq]
  simp only [eval_sub, eval_mul, eval_C]
  field_simp [hden.ne']

/-- Degree-`≤ 2 * i` polynomial `β_L * α_R - β_R * α_L` whose zeros are the exact altitudes where
the left shadow hit point `leftVisCut` and right shadow hit point `rightVisCut` meet on edge `e`. -/
noncomputable def twoCutCrossPoly {i : ℕ} (e : Fin T.numEdges)
    (fnF fnG : RatFuncDeg i (i - 1)) (vL vR : Fin T.n) : ℝ[X] :=
  T.shadowHitBeta e fnF vL * T.shadowHitAlpha e fnG vR -
    T.shadowHitBeta e fnG vR * T.shadowHitAlpha e fnF vL

/-- Unfolding equation for `twoCutCrossPoly`. -/
theorem twoCutCrossPoly_eq {i : ℕ} (e : Fin T.numEdges)
    (fnF fnG : RatFuncDeg i (i - 1)) (vL vR : Fin T.n) :
    T.twoCutCrossPoly e fnF fnG vL vR =
      T.shadowHitBeta e fnF vL * T.shadowHitAlpha e fnG vR -
        T.shadowHitBeta e fnG vR * T.shadowHitAlpha e fnF vL := by rfl

/-- Degree bounds (`≤ i`) for `shadowHitAlpha`, `shadowHitBeta`, and `shadowHitGamma`. -/
theorem shadowHit_natDegree_le_i {i : ℕ} (hi : 1 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg i (i - 1)) (v : Fin T.n) :
    (T.shadowHitAlpha e u v).natDegree ≤ i ∧
    (T.shadowHitBeta e u v).natDegree ≤ i ∧
    (T.shadowHitGamma e u v).natDegree ≤ i := by
  have hd_lin1 : ∀ c : ℝ, (C c - X).natDegree ≤ 1 := fun c =>
    (natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_C]; exact Nat.zero_le _) (by rw [natDegree_X]))
  have hd_lin2 : ∀ c d : ℝ, (C c - C d * X).natDegree ≤ 1 := fun c d =>
    (natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
        ((natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X])))
  refine ⟨?_, ?_, ?_⟩
  · rw [T.shadowHitAlpha_eq]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact u.num_deg))
      ((natDegree_mul_le).trans (by
        have := hd_lin1 ((T.verts v).2 - T.edgeSlope e * (T.verts v).1)
        have := u.den_deg; omega)))
  · rw [T.shadowHitBeta_eq]
    dsimp only
    set m₁ := T.edgeSlope e
    set b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact u.num_deg))
      ((natDegree_mul_le).trans (by
        have := hd_lin2 (b₁ * (T.verts v).1) (T.verts v).1
        have := u.den_deg; omega)))
  · rw [T.shadowHitGamma_eq]
    dsimp only
    set m₁ := T.edgeSlope e
    set b₁ := (T.leftVert e).2 - m₁ * (T.leftVert e).1
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact u.num_deg))
      ((natDegree_mul_le).trans (by
        have := hd_lin2 (b₁ * (T.verts v).2) (b₁ + (T.verts v).1 * m₁)
        have := u.den_deg; omega)))

/-- Degree bound for `twoCutCrossPoly`. -/
theorem twoCutCrossPoly_natDegree_le {i : ℕ} (hi : 1 ≤ i) (e : Fin T.numEdges)
    (fnF fnG : RatFuncDeg i (i - 1)) (vL vR : Fin T.n) :
    (T.twoCutCrossPoly e fnF fnG vL vR).natDegree ≤ 2 * i := by
  unfold twoCutCrossPoly
  have ⟨hαF, hβF, _⟩ := T.shadowHit_natDegree_le_i hi e fnF vL
  have ⟨hαG, hβG, _⟩ := T.shadowHit_natDegree_le_i hi e fnG vR
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_le).trans (by omega))
    ((natDegree_mul_le).trans (by omega)))

/-- Algebraic sign identity: `shadowHitAlpha e u v < 0` for a left shadow ray `(u.eval h, h) → v`
hitting `e` with `u.eval h < v.1` and `segSlope (u.eval h, h) v < edgeSlope e`. -/
theorem shadowHitAlpha_neg_of_left_shadow {d₁ d₂ : ℕ} (e : Fin T.numEdges)
    (u : RatFuncDeg d₁ d₂) (v : Fin T.n) {h : ℝ} (hden : 0 < u.den.eval h)
    (huv : u.eval h < (T.verts v).1)
    (hsl : segSlope (u.eval h, h) (T.verts v) < T.edgeSlope e) :
    (T.shadowHitAlpha e u v).eval h < 0 := by
  rw [T.shadowHitAlpha_eq]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  have hu : u.num.eval h = u.eval h * u.den.eval h := by
    rw [RatFuncDeg.eval_eq]; field_simp [hden.ne']
  rw [hu]
  have h1 : (T.verts v).2 - h < T.edgeSlope e * ((T.verts v).1 - u.eval h) := by
    rw [segSlope_eq, div_lt_iff₀ (sub_pos.mpr huv)] at hsl; exact hsl
  have hfac : T.edgeSlope e * (u.eval h * u.den.eval h) +
      ((T.verts v).2 - T.edgeSlope e * (T.verts v).1 - h) * u.den.eval h =
      u.den.eval h * (((T.verts v).2 - h) - T.edgeSlope e * ((T.verts v).1 - u.eval h)) := by
    ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg hden (by linarith)

/-- Algebraic sign identity: `shadowHitAlpha e u v < 0` for a right shadow ray `(u.eval h, h) → v`
hitting `e` with `v.1 < u.eval h` and `edgeSlope e < -revSlope (u.eval h, h) v`. -/
theorem shadowHitAlpha_neg_of_right_shadow {d₁ d₂ : ℕ} (e : Fin T.numEdges)
    (u : RatFuncDeg d₁ d₂) (v : Fin T.n) {h : ℝ} (hden : 0 < u.den.eval h)
    (hvu : (T.verts v).1 < u.eval h)
    (hsl : T.edgeSlope e < -revSlope (u.eval h, h) (T.verts v)) :
    (T.shadowHitAlpha e u v).eval h < 0 := by
  rw [T.shadowHitAlpha_eq]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  have hu : u.num.eval h = u.eval h * u.den.eval h := by
    rw [RatFuncDeg.eval_eq]; field_simp [hden.ne']
  rw [hu]
  have hdx : 0 < u.eval h - (T.verts v).1 := sub_pos.mpr hvu
  have h1 : revSlope (u.eval h, h) (T.verts v) < -T.edgeSlope e := by linarith
  rw [revSlope_eq, div_lt_iff₀ hdx] at h1
  have hfac : T.edgeSlope e * (u.eval h * u.den.eval h) +
      ((T.verts v).2 - T.edgeSlope e * (T.verts v).1 - h) * u.den.eval h =
      u.den.eval h * (((T.verts v).2 - h) + T.edgeSlope e * (u.eval h - (T.verts v).1)) := by
    ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg hden (by linarith)

end Terrain

end Papers.arxiv_2505_02373
