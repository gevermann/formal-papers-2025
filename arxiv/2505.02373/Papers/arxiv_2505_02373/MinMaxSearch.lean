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
public import Papers.arxiv_2505_02373.ATCOptBasic
public import Papers.arxiv_2505_02373.DavenportSchinzel

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prune-and-Search Min-Max Intersection of Bounded-Degree Rational Envelopes

This file provides a deterministic round-robin halving solver for computing the minimum altitude
`th ∈ [lo, hi]` where $\max_{g \in B} g(h) \le \min_{f \in A} f(h)$ for two nonempty families
$A, B \subseteq \Pi_{i, j}$ on `(lo, hi)` (used in **Theorem 3**, odd $k \ge 3$,
`main.tex:949-959`), running in $O((i + j) (|A| + |B|) \log((i + j)(|A| + |B|)))$ time — strictly
dominated by $O(k^2 \lambda_{k-2}(n) \log n)$ for every odd $k \ge 3$ and $k < n$.

## Main definitions

- `Papers.arxiv_2505_02373.solveMonotoneMinMaxM`: deterministic halving solver for
  $\inf \{h \in (lo, hi] \mid \max_{g \in B} g(h) \le \min_{f \in A} f(h)\}$.

## Main results

- `Papers.arxiv_2505_02373.solveMonotoneMinMaxM_spec`, `solveMonotoneMinMaxM_time`: exact
  threshold characterization and $O((i + j) (|A| + |B|) \log((i + j)(|A| + |B|)))$ tick bound.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology Terrain

/-- Linear-time append of two lists in `TimeM ℕ`, charging `xs.length` ticks. -/
private def mmAppendM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], ys => pure ys
  | x :: xs, ys => do
    ✓
    let rest ← mmAppendM xs ys
    pure (x :: rest)

private lemma mmAppendM_spec {α : Type*} (xs ys : List α) :
    ⟪mmAppendM xs ys⟫ = xs ++ ys ∧ (mmAppendM xs ys).time = xs.length := by
  induction xs with
  | nil => simp [mmAppendM]
  | cons x xs ih => simp [mmAppendM, ih]; omega

/-- Real-RAM evaluation of a single rational function in $\Pi_{i, j}$, charging `i + j + 1` ticks.
-/
private noncomputable def evalRatM {i j : ℕ} (f : RatFuncDeg i j) (h : ℝ) : TimeM ℕ ℝ :=
  ⟨f.eval h, i + j + 1⟩

/-- Compute the minimum of `f.eval h` over `fs` (starting from `cur`) in `TimeM ℕ`. -/
private noncomputable def listMinEvalM {i j : ℕ} (h : ℝ) (cur : ℝ) :
    List (RatFuncDeg i j) → TimeM ℕ ℝ
  | [] => pure cur
  | f :: rest => do
    let v ← evalRatM f h
    listMinEvalM h (min cur v) rest

private lemma listMinEvalM_spec {i j : ℕ} (h cur : ℝ) (fs : List (RatFuncDeg i j)) :
    (∀ y, y ≤ ⟪listMinEvalM h cur fs⟫ ↔ y ≤ cur ∧ ∀ f ∈ fs, y ≤ f.eval h) ∧
    (listMinEvalM h cur fs).time = (i + j + 1) * fs.length := by
  induction fs generalizing cur with
  | nil => simp [listMinEvalM]
  | cons f rest ih =>
    simp only [listMinEvalM, ret_bind, time_bind, List.length_cons]
    have ⟨hspec, htime⟩ := ih (min cur (f.eval h))
    have hev_ret : ⟪evalRatM f h⟫ = f.eval h := rfl
    have hev_time : (evalRatM f h).time = i + j + 1 := rfl
    rw [hev_ret, hev_time]
    refine ⟨fun y => ?_, by rw [htime]; ring⟩
    rw [hspec y, le_min_iff]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Compute the maximum of `g.eval h` over `gs` (starting from `cur`) in `TimeM ℕ`. -/
private noncomputable def listMaxEvalM {i j : ℕ} (h : ℝ) (cur : ℝ) :
    List (RatFuncDeg i j) → TimeM ℕ ℝ
  | [] => pure cur
  | g :: rest => do
    let v ← evalRatM g h
    listMaxEvalM h (max cur v) rest

private lemma listMaxEvalM_spec {i j : ℕ} (h cur : ℝ) (gs : List (RatFuncDeg i j)) :
    (∀ y, ⟪listMaxEvalM h cur gs⟫ ≤ y ↔ cur ≤ y ∧ ∀ g ∈ gs, g.eval h ≤ y) ∧
    (listMaxEvalM h cur gs).time = (i + j + 1) * gs.length := by
  induction gs generalizing cur with
  | nil => simp [listMaxEvalM]
  | cons g rest ih =>
    simp only [listMaxEvalM, ret_bind, time_bind, List.length_cons]
    have ⟨hspec, htime⟩ := ih (max cur (g.eval h))
    have hev_ret : ⟪evalRatM g h⟫ = g.eval h := rfl
    have hev_time : (evalRatM g h).time = i + j + 1 := rfl
    rw [hev_ret, hev_time]
    refine ⟨fun y => ?_, by rw [htime]; ring⟩
    rw [hspec y, max_le_iff]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Exact $O((i + j)(|fs| + |gs|))$ feasibility predicate testing
$\max_{g \in gs} g(h) \le \min_{f \in fs} f(h)$ on nonempty `fs`, `gs`. -/
private noncomputable def evalMinMaxM {i j : ℕ} (fs gs : List (RatFuncDeg i j)) (h : ℝ) :
    TimeM ℕ Bool :=
  match fs, gs with
  | f0 :: frest, g0 :: grest => do
    let vF0 ← evalRatM f0 h
    let minF ← listMinEvalM h vF0 frest
    let vG0 ← evalRatM g0 h
    let maxG ← listMaxEvalM h vG0 grest
    ✓
    pure (decide (maxG ≤ minF))
  | _, _ => pure true

private lemma evalMinMaxM_spec {i j : ℕ} {fs gs : List (RatFuncDeg i j)}
    (hfs : fs ≠ []) (hgs : gs ≠ []) (h : ℝ) :
    (⟪evalMinMaxM fs gs h⟫ = true ↔ ∀ g ∈ gs, ∀ f ∈ fs, g.eval h ≤ f.eval h) ∧
    (evalMinMaxM fs gs h).time ≤ (i + j + 1) * (fs.length + gs.length) + 1 := by
  cases fs with
  | nil => exact (hfs rfl).elim
  | cons f0 frest =>
    cases gs with
    | nil => exact (hgs rfl).elim
    | cons g0 grest =>
      simp only [evalMinMaxM, ret_bind, ret_pure, time_bind, time_tick, time_pure,
        List.length_cons]
      have ⟨hF, hFt⟩ := listMinEvalM_spec h (f0.eval h) frest
      have ⟨hG, hGt⟩ := listMaxEvalM_spec h (g0.eval h) grest
      have hr1 : ⟪evalRatM f0 h⟫ = f0.eval h := rfl
      have hr2 : ⟪evalRatM g0 h⟫ = g0.eval h := rfl
      have ht1 : (evalRatM f0 h).time = i + j + 1 := rfl
      have ht2 : (evalRatM g0 h).time = i + j + 1 := rfl
      rw [hr1, hr2, ht1, ht2, hFt, hGt]
      constructor
      · rw [decide_eq_true_eq, hG]
        constructor
        · rintro ⟨hg0, hgr⟩ g hg f hf
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ((hF (g.eval h)).mp hg0 |> fun ⟨h1, h2⟩ =>
              (List.mem_cons.mp hf).elim (fun he => he ▸ h1) (h2 f))
          · exact ((hF (g.eval h)).mp (hgr g hg') |> fun ⟨h1, h2⟩ =>
              (List.mem_cons.mp hf).elim (fun he => he ▸ h1) (h2 f))
        · intro hall
          refine ⟨(hF _).mpr ⟨hall g0 List.mem_cons_self f0 List.mem_cons_self,
            fun f hf => hall g0 List.mem_cons_self f (List.mem_cons_of_mem _ hf)⟩,
            fun g hg => (hF _).mpr ⟨hall g (List.mem_cons_of_mem _ hg) f0 List.mem_cons_self,
              fun f hf => hall g (List.mem_cons_of_mem _ hg) f (List.mem_cons_of_mem _ hf)⟩⟩
      · have hring : (i + j + 1) + (i + j + 1) * frest.length +
            ((i + j + 1) + (i + j + 1) * grest.length + 1) =
            (i + j + 1) * (frest.length + 1 + (grest.length + 1)) + 1 := by ring
        omega

/-- Collect intersection roots in `(lo, hi)` of disjoint adjacent pairs of a list. -/
private noncomputable def collectPairRootsM {i j : ℕ} (lo : ℝ) (hi : WithTop ℝ) :
    List (RatFuncDeg i j) → List ℝ → TimeM ℕ (List ℝ)
  | [], acc => pure acc
  | [_], acc => pure acc
  | f₁ :: f₂ :: rest, acc => do
    let rs ← polyRootsOnM (f₁.diffPoly f₂) lo hi
    let acc' ← mmAppendM rs acc
    collectPairRootsM lo hi rest acc'

private lemma collectPairRootsM_spec {i j : ℕ} (lo : ℝ) (hi : WithTop ℝ)
    (xs : List (RatFuncDeg i j)) (acc : List ℝ) :
    (collectPairRootsM lo hi xs acc).time ≤ (2 * (i + j) + 1) * (xs.length / 2) ∧
    ⟪collectPairRootsM lo hi xs acc⟫.length ≤ acc.length + (i + j) * (xs.length / 2) ∧
    (∀ r ∈ acc, r ∈ ⟪collectPairRootsM lo hi xs acc⟫) ∧
    (∀ r ∈ ⟪collectPairRootsM lo hi xs acc⟫, r ∈ acc ∨ (lo < r ∧ (r : WithTop ℝ) < hi)) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs acc with
  | ind m ih =>
    cases xs with
    | nil =>
      subst hn
      simp only [collectPairRootsM, time_pure, ret_pure, List.length_nil]
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _, fun _ h => h, fun _ h => Or.inl h⟩
    | cons f₁ tail =>
      cases tail with
      | nil =>
        subst hn
        simp only [collectPairRootsM, time_pure, ret_pure, List.length_singleton]
        exact ⟨Nat.zero_le _, Nat.le_add_right _ _, fun _ h => h, fun _ h => Or.inl h⟩
      | cons f₂ rest =>
        subst hn
        simp only [collectPairRootsM, time_bind, ret_bind]
        set rs := ⟪polyRootsOnM (f₁.diffPoly f₂) lo hi⟫
        have hrs_t : (polyRootsOnM (f₁.diffPoly f₂) lo hi).time ≤ i + j + 1 := by
          rw [polyRootsOnM_time]; exact Nat.add_le_add_right (f₁.diffPoly_natDegree_le f₂) 1
        have hrs_l : rs.length ≤ i + j :=
          (polyRootsOnM_length_le _ _ _).trans (f₁.diffPoly_natDegree_le f₂)
        have ⟨happ_r, happ_t⟩ := mmAppendM_spec rs acc
        set acc' := ⟪mmAppendM rs acc⟫
        have ⟨ht, hl, hsub, hmem⟩ := ih rest.length (by simp) rest acc' rfl
        have hlen' : acc'.length = rs.length + acc.length := by rw [happ_r, List.length_append]
        have hdiv : (f₁ :: f₂ :: rest).length / 2 = rest.length / 2 + 1 := by
          simp only [List.length_cons]; omega
        rw [hdiv]
        refine ⟨?_, ?_, fun r hr => hsub r (by rw [happ_r]; exact List.mem_append_right _ hr),
          fun r hr => ?_⟩
        · have h1 : (2 * (i + j) + 1) * (rest.length / 2 + 1) =
              (2 * (i + j) + 1) * (rest.length / 2) + (2 * (i + j) + 1) := by ring
          omega
        · have h1 : (i + j) * (rest.length / 2 + 1) = (i + j) * (rest.length / 2) + (i + j) := by
            ring
          omega
        · rcases hmem r hr with hr' | hbounds
          · rw [happ_r] at hr'
            rcases List.mem_append.mp hr' with hrrs | hracc
            · right
              exact ⟨(polyRootsOnM_sound _ _ _ hrrs).2.1, (polyRootsOnM_sound _ _ _ hrrs).2.2⟩
            · exact Or.inl hracc
          · exact Or.inr hbounds

/-- Pairwise prune a list of rational functions at sample point `hm`, keeping the smaller (`keepMin
= true`) or larger (`keepMin = false`) of each adjacent pair. -/
private noncomputable def prunePairsM {i j : ℕ} (keepMin : Bool) (hm : ℝ) :
    List (RatFuncDeg i j) → TimeM ℕ (List (RatFuncDeg i j))
  | [] => pure []
  | [f] => pure [f]
  | f₁ :: f₂ :: rest => do
    let v₁ ← evalRatM f₁ hm
    let v₂ ← evalRatM f₂ hm
    let w := if keepMin then (if v₁ ≤ v₂ then f₁ else f₂) else (if v₂ ≤ v₁ then f₁ else f₂)
    let tail ← prunePairsM keepMin hm rest
    pure (w :: tail)

private lemma prunePairsM_spec {i j : ℕ} (keepMin : Bool) (hm : ℝ)
    (xs : List (RatFuncDeg i j)) :
    ⟪prunePairsM keepMin hm xs⟫.length = (xs.length + 1) / 2 ∧
    (∀ f ∈ ⟪prunePairsM keepMin hm xs⟫, f ∈ xs) ∧
    (prunePairsM keepMin hm xs).time ≤ 2 * (i + j + 1) * (xs.length / 2) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind m ih =>
    cases xs with
    | nil => subst hn; simp [prunePairsM]
    | cons f₁ tail =>
      cases tail with
      | nil => subst hn; simp [prunePairsM]
      | cons f₂ rest =>
        subst hn
        simp only [prunePairsM, ret_bind, ret_pure, time_bind, time_pure, List.length_cons]
        have ⟨hlen, hsub, htime⟩ := ih rest.length (by simp) rest rfl
        have ht1 : (evalRatM f₁ hm).time = i + j + 1 := rfl
        have ht2 : (evalRatM f₂ hm).time = i + j + 1 := rfl
        rw [ht1, ht2]
        refine ⟨by omega, fun f hf => ?_, ?_⟩
        · rcases List.mem_cons.mp hf with rfl | hf'
          · split_ifs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub f hf'))
        · have hdiv : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
          rw [hdiv]
          have hring : 2 * (i + j + 1) * (rest.length / 2 + 1) =
              2 * (i + j + 1) * (rest.length / 2) + 2 * (i + j + 1) := by ring
          omega

/-- Key soundness lemma for `prunePairsM`: if `(lo', hi') ⊆ (lo, hi)` contains NO root from
`collectPairRootsM lo hi xs acc`, then `prunePairsM true hm xs` preserves the pointwise minimum
(and `prunePairsM false hm xs` preserves the pointwise maximum) everywhere on `(lo', hi')`! -/
private lemma prunePairsM_preserves_extrema {i j : ℕ} {lo lo' : ℝ} {hi hi' : WithTop ℝ}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (_hlohi' : (lo' : WithTop ℝ) < hi')
    (hm : ℝ) (hm1 : lo' < hm) (hm2 : (hm : WithTop ℝ) < hi')
    (xs : List (RatFuncDeg i j)) (hpos : ∀ f ∈ xs, f.PosOn lo hi)
    (acc : List ℝ)
    (hno : ∀ r ∈ ⟪collectPairRootsM lo hi xs acc⟫, r ≤ lo' ∨ hi' ≤ (r : WithTop ℝ)) :
    (∀ h : ℝ, lo' < h → (h : WithTop ℝ) < hi' → ∀ f ∈ xs,
      ∃ f' ∈ ⟪prunePairsM true hm xs⟫, f'.eval h ≤ f.eval h) ∧
    (∀ h : ℝ, lo' < h → (h : WithTop ℝ) < hi' → ∀ g ∈ xs,
      ∃ g' ∈ ⟪prunePairsM false hm xs⟫, g.eval h ≤ g'.eval h) := by
  -- On root-free `(lo', hi')`, `f₁(hm) ≤ f₂(hm)` extends to all `h ∈ (lo', hi')`.
  have hpair_order : ∀ (f₁ f₂ : RatFuncDeg i j), f₁.PosOn lo hi → f₂.PosOn lo hi →
      (∀ r ∈ ⟪polyRootsOnM (f₁.diffPoly f₂) lo hi⟫, r ≤ lo' ∨ hi' ≤ (r : WithTop ℝ)) →
      f₁.eval hm ≤ f₂.eval hm →
      ∀ h : ℝ, lo' < h → (h : WithTop ℝ) < hi' → f₁.eval h ≤ f₂.eval h := by
    intro f₁ f₂ hp1 hp2 hnor hle_m h h1 h2
    set P := f₁.diffPoly f₂
    have hlo_m : lo < hm := hlo.trans_lt hm1
    have hm_hi : (hm : WithTop ℝ) < hi := hm2.trans_le hhi
    have hlo_h : lo < h := hlo.trans_lt h1
    have hh_hi : (h : WithTop ℝ) < hi := h2.trans_le hhi
    rw [RatFuncDeg.le_iff_diffPoly_nonpos hp1 hp2 hlo_m hm_hi] at hle_m
    rw [RatFuncDeg.le_iff_diffPoly_nonpos hp1 hp2 hlo_h hh_hi]
    by_contra hgt
    have hph : 0 < P.eval h := not_le.mp hgt
    have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hph
    rcases le_or_gt hm h with hmh | hhm
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hmh P.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (P.eval hm) (P.eval h) from ⟨hle_m, hph.le⟩)
      have hc_mem : c ∈ ⟪polyRootsOnM P lo hi⟫ :=
        (polyRootsOnM_mem hP_ne lo hi c).mpr ⟨hc0, hlo_m.trans_le hc.1,
          (WithTop.coe_le_coe.mpr hc.2).trans_lt hh_hi⟩
      rcases hnor c hc_mem with hle | hge
      · linarith [hc.1]
      · exact ((WithTop.coe_le_coe.mpr hc.2).trans_lt h2).not_ge hge
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hhm.le P.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (P.eval hm) (P.eval h) from ⟨hle_m, hph.le⟩)
      have hc_mem : c ∈ ⟪polyRootsOnM P lo hi⟫ :=
        (polyRootsOnM_mem hP_ne lo hi c).mpr ⟨hc0, hlo_h.trans_le hc.1,
          (WithTop.coe_le_coe.mpr hc.2).trans_lt hm_hi⟩
      rcases hnor c hc_mem with hle | hge
      · linarith [hc.1]
      · exact ((WithTop.coe_le_coe.mpr hc.2).trans_lt hm2).not_ge hge
  induction hn : xs.length using Nat.strong_induction_on generalizing xs acc with
  | ind m ih =>
    cases xs with
    | nil => exact ⟨fun _ _ _ _ hf => (List.not_mem_nil hf).elim,
        fun _ _ _ _ hg => (List.not_mem_nil hg).elim⟩
    | cons f₁ tail =>
      cases tail with
      | nil =>
        refine ⟨fun _ _ _ f hf => ⟨f, by simpa [prunePairsM] using hf, le_rfl⟩,
          fun _ _ _ g hg => ⟨g, by simpa [prunePairsM] using hg, le_rfl⟩⟩
      | cons f₂ rest =>
        simp only [collectPairRootsM, ret_bind] at hno
        set rs := ⟪polyRootsOnM (f₁.diffPoly f₂) lo hi⟫
        set acc' := ⟪mmAppendM rs acc⟫
        have ⟨happ_r, _⟩ := mmAppendM_spec rs acc
        have hsub_acc' := (collectPairRootsM_spec lo hi rest acc').2.2.1
        have hnor12 : ∀ r ∈ rs, r ≤ lo' ∨ hi' ≤ (r : WithTop ℝ) := fun r hr =>
          hno r (hsub_acc' r (by
            change r ∈ ⟪mmAppendM rs acc⟫; rw [happ_r]; exact List.mem_append_left _ hr))
        have hnor21 : ∀ r ∈ ⟪polyRootsOnM (f₂.diffPoly f₁) lo hi⟫,
            r ≤ lo' ∨ hi' ≤ (r : WithTop ℝ) := by
          intro r hr
          obtain ⟨hr0, hr1, hr2⟩ := polyRootsOnM_sound _ _ _ hr
          have hP12_ne : f₁.diffPoly f₂ ≠ 0 := by
            intro h0
            have h21 : f₂.diffPoly f₁ = 0 := by
              rw [RatFuncDeg.diffPoly_skew, h0, neg_zero]
            have hlen0 : ⟪polyRootsOnM (f₂.diffPoly f₁) lo hi⟫.length ≤ 0 := by
              simpa [h21] using polyRootsOnM_length_le (f₂.diffPoly f₁) lo hi
            have hnil : ⟪polyRootsOnM (f₂.diffPoly f₁) lo hi⟫ = [] :=
              List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen0)
            rw [hnil] at hr; cases hr
          have hr0' : (f₁.diffPoly f₂).eval r = 0 := by
            have : (f₂.diffPoly f₁).eval r = -((f₁.diffPoly f₂).eval r) := by
              rw [RatFuncDeg.diffPoly_skew, Polynomial.eval_neg]
            linarith
          exact hnor12 r ((polyRootsOnM_mem hP12_ne lo hi r).mpr ⟨hr0', hr1, hr2⟩)
        have hp1 := hpos f₁ List.mem_cons_self
        have hp2 := hpos f₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        have ⟨hih_min, hih_max⟩ := ih rest.length (by simp at hn; omega) rest
          (fun f hf => hpos f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))) acc' hno rfl
        have hr1 : ⟪evalRatM f₁ hm⟫ = f₁.eval hm := rfl
        have hr2 : ⟪evalRatM f₂ hm⟫ = f₂.eval hm := rfl
        constructor
        · intro h h1 h2 f hf
          simp only [prunePairsM, ret_bind, ret_pure, hr1, hr2, ↓reduceIte]
          rcases List.mem_cons.mp hf with rfl | hf1
          · by_cases hle : f.eval hm ≤ f₂.eval hm
            · simp only [hle, ↓reduceIte]; exact ⟨f, List.mem_cons_self, le_rfl⟩
            · simp only [hle, ↓reduceIte]
              exact ⟨f₂, List.mem_cons_self,
                hpair_order f₂ f hp2 hp1 hnor21 (le_of_not_ge hle) h h1 h2⟩
          · rcases List.mem_cons.mp hf1 with rfl | hf2
            · by_cases hle : f₁.eval hm ≤ f.eval hm
              · simp only [hle, ↓reduceIte]
                exact ⟨f₁, List.mem_cons_self, hpair_order f₁ f hp1 hp2 hnor12 hle h h1 h2⟩
              · simp only [hle, ↓reduceIte]; exact ⟨f, List.mem_cons_self, le_rfl⟩
            · obtain ⟨f', hf', hle'⟩ := hih_min h h1 h2 f hf2
              exact ⟨f', List.mem_cons_of_mem _ hf', hle'⟩
        · intro h h1 h2 g hg
          simp only [prunePairsM, ret_bind, ret_pure, hr1, hr2, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hg with rfl | hg1
          · by_cases hle : f₂.eval hm ≤ g.eval hm
            · simp only [hle, ↓reduceIte]; exact ⟨g, List.mem_cons_self, le_rfl⟩
            · simp only [hle, ↓reduceIte]
              exact ⟨f₂, List.mem_cons_self,
                hpair_order g f₂ hp1 hp2 hnor12 (le_of_not_ge hle) h h1 h2⟩
          · rcases List.mem_cons.mp hg1 with rfl | hg2
            · by_cases hle : g.eval hm ≤ f₁.eval hm
              · simp only [hle, ↓reduceIte]
                exact ⟨f₁, List.mem_cons_self, hpair_order g f₁ hp2 hp1 hnor21 hle h h1 h2⟩
              · simp only [hle, ↓reduceIte]; exact ⟨g, List.mem_cons_self, le_rfl⟩
            · obtain ⟨g', hg', hle'⟩ := hih_max h h1 h2 g hg2
              exact ⟨g', List.mem_cons_of_mem _ hg', hle'⟩

/-- Deterministic halving prune-and-search solver for
$\inf \{h \in (lo, hi] \mid \max_{g \in gs} g(h) \le \min_{f \in fs} f(h)\}$ on `(lo, hi)`. -/
noncomputable def solveMonotoneMinMaxM {i j : ℕ} (lo : ℝ) (hi : WithTop ℝ)
    (fs gs : List (RatFuncDeg i j)) : TimeM ℕ (WithTop ℝ) :=
  match fs, gs with
  | [f], [g] => polyThresholdM (f.diffPoly g) lo hi
  | [], _ => pure (lo : WithTop ℝ)
  | _, [] => pure (lo : WithTop ℝ)
  | f0 :: frest, g0 :: grest =>
    if hbase : frest.length = 0 ∧ grest.length = 0 then
      polyThresholdM (f0.diffPoly g0) lo hi
    else do
      let r1 ← collectPairRootsM lo hi (f0 :: frest) []
      let r2 ← collectPairRootsM lo hi (g0 :: grest) r1
      let sorted ← mergeSort r2
      let arr ← listToArrayM sorted
      let idx ← binSearchAuxM arr (fun x => evalMinMaxM (f0 :: frest) (g0 :: grest) x) 0 arr.size
      let lo' := if idx = 0 then lo else arr.getD (idx - 1) lo
      let hi' : WithTop ℝ := if idx < arr.size then (arr.getD idx lo : WithTop ℝ) else hi
      let hm := intervalMid lo' hi'
      let _ ← prunePairsM true hm (f0 :: frest)
      let _ ← prunePairsM false hm (g0 :: grest)
      let fs' := ⟪prunePairsM true hm (f0 :: frest)⟫
      let gs' := ⟪prunePairsM false hm (g0 :: grest)⟫
      solveMonotoneMinMaxM lo' hi' fs' gs'
termination_by (fs.length - 1) + (gs.length - 1)
decreasing_by
  have h1 := (prunePairsM_spec true hm (f0 :: frest)).1
  have h2 := (prunePairsM_spec false hm (g0 :: grest)).1
  dsimp only [hm, lo', hi'] at h1 h2
  rw [h1, h2]
  simp only [List.length_cons]
  omega

/-- Running time of `solveMonotoneMinMaxM`:
$O((i + j) (|fs| + |gs|) \log((i + j + 1) (|fs| + |gs|) + 2))$ ticks! -/
theorem solveMonotoneMinMaxM_time {i j : ℕ} (lo : ℝ) (hi : WithTop ℝ)
    (fs gs : List (RatFuncDeg i j)) :
    (solveMonotoneMinMaxM lo hi fs gs).time ≤
      30 * (i + j + 1) * (fs.length + gs.length + 1) *
        (Nat.clog 2 ((i + j + 1) * (fs.length + gs.length) + 2) + 1) := by
  -- Prove a sharp potential bound in terms of `Φ = (fs.length - 1) + (gs.length - 1)` with fixed
  -- `L`!
  set L := Nat.clog 2 ((i + j + 1) * (fs.length + gs.length) + 2) + 1
  have hgen : ∀ (lo₀ : ℝ) (hi₀ : WithTop ℝ) (A B : List (RatFuncDeg i j)),
      A.length + B.length ≤ fs.length + gs.length →
      (solveMonotoneMinMaxM lo₀ hi₀ A B).time ≤
        2 * (i + j + 1) + 20 * (i + j + 1) * ((A.length - 1) + (B.length - 1)) * L := by
    intro lo₀ hi₀ A B hAB
    induction hΦ : (A.length - 1) + (B.length - 1) using Nat.strong_induction_on
        generalizing lo₀ hi₀ A B with
    | ind Φ ih =>
      have hpoly_t : ∀ (f g : RatFuncDeg i j),
          (polyThresholdM (f.diffPoly g) lo₀ hi₀).time ≤ 2 * (i + j + 1) := by
        intro f g
        have h1 := polyThresholdM_time (f.diffPoly g) lo₀ hi₀
        have hdeg : (f.diffPoly g).natDegree ≤ i + j := f.diffPoly_natDegree_le g
        omega
      cases A with
      | nil => rw [solveMonotoneMinMaxM.eq_def]; simp
      | cons f0 frest =>
        cases B with
        | nil => rw [solveMonotoneMinMaxM.eq_def]; simp
        | cons g0 grest =>
          by_cases hbase : frest.length = 0 ∧ grest.length = 0
          · cases frest with
            | nil =>
              cases grest with
              | nil =>
                rw [solveMonotoneMinMaxM.eq_def]
                exact (hpoly_t f0 g0).trans (Nat.le_add_right _ _)
              | cons _ _ => simp at hbase
            | cons _ _ => simp at hbase
          · have hΦ_pos : 1 ≤ Φ := by simp only [List.length_cons] at hΦ; omega
            have hAB_sum : (f0 :: frest).length + (g0 :: grest).length ≤ 3 * Φ := by
              simp only [List.length_cons] at hΦ ⊢; omega
            have hhalf_sum : (f0 :: frest).length / 2 + (g0 :: grest).length / 2 ≤ Φ := by
              simp only [List.length_cons] at hΦ ⊢; omega
            set r1 := ⟪collectPairRootsM lo₀ hi₀ (f0 :: frest) []⟫
            set r2 := ⟪collectPairRootsM lo₀ hi₀ (g0 :: grest) r1⟫
            set sorted := ⟪mergeSort r2⟫
            set arr := ⟪listToArrayM sorted⟫
            set idx := ⟪binSearchAuxM arr (fun x => evalMinMaxM (f0 :: frest) (g0 :: grest) x)
              0 arr.size⟫
            set lo' := if idx = 0 then lo₀ else arr.getD (idx - 1) lo₀
            set hi' : WithTop ℝ := if idx < arr.size then (arr.getD idx lo₀ : WithTop ℝ) else hi₀
            set hm := intervalMid lo' hi'
            set fs' := ⟪prunePairsM true hm (f0 :: frest)⟫
            set gs' := ⟪prunePairsM false hm (g0 :: grest)⟫
            have hstep_eq : (solveMonotoneMinMaxM lo₀ hi₀ (f0 :: frest) (g0 :: grest)).time =
                (collectPairRootsM lo₀ hi₀ (f0 :: frest) []).time +
                ((collectPairRootsM lo₀ hi₀ (g0 :: grest) r1).time +
                 ((mergeSort r2).time +
                  ((listToArrayM sorted).time +
                   ((binSearchAuxM arr (fun x => evalMinMaxM (f0 :: frest) (g0 :: grest) x)
                      0 arr.size).time +
                    ((prunePairsM true hm (f0 :: frest)).time +
                     ((prunePairsM false hm (g0 :: grest)).time +
                      (solveMonotoneMinMaxM lo' hi' fs' gs').time)))))) := by
              cases frest with
              | nil =>
                cases grest with
                | nil => exact (hbase ⟨rfl, rfl⟩).elim
                | cons _ _ =>
                  rw [solveMonotoneMinMaxM.eq_def]
                  simp only [List.length_nil, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
                    and_false, ↓reduceDIte, time_bind]
                  rfl
              | cons _ _ =>
                rw [solveMonotoneMinMaxM.eq_def]
                simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  false_and, ↓reduceDIte, time_bind]
                rfl
            rw [hstep_eq]
            have ⟨ht1, hl1, _, _⟩ := collectPairRootsM_spec lo₀ hi₀ (f0 :: frest) []
            have ⟨ht2, hl2, _, _⟩ := collectPairRootsM_spec lo₀ hi₀ (g0 :: grest) r1
            have hr2_len : r2.length ≤ (i + j) * Φ := by
              simp only [List.length_nil, zero_add] at hl1
              calc r2.length ≤ r1.length + (i + j) * ((g0 :: grest).length / 2) := hl2
                _ ≤ (i + j) * ((f0 :: frest).length / 2) +
                    (i + j) * ((g0 :: grest).length / 2) := Nat.add_le_add_right hl1 _
                _ = (i + j) * ((f0 :: frest).length / 2 + (g0 :: grest).length / 2) := by ring
                _ ≤ (i + j) * Φ := Nat.mul_le_mul_left _ hhalf_sum
            have hr2_le_big : r2.length ≤ (i + j + 1) * (fs.length + gs.length) + 2 := by
              have h1 : Φ ≤ fs.length + gs.length := by
                simp only [List.length_cons] at hΦ hAB; omega
              calc r2.length ≤ (i + j) * Φ := hr2_len
                _ ≤ (i + j + 1) * (fs.length + gs.length) := Nat.mul_le_mul (by omega) h1
                _ ≤ _ := Nat.le_add_right _ _
            have hclog_r2 : Nat.clog 2 r2.length + 1 ≤ L :=
              Nat.add_le_add_right (Nat.clog_mono_right 2 hr2_le_big) 1
            have hlog_r2 : Nat.log 2 r2.length + 1 ≤ L :=
              (Nat.add_le_add_right (Nat.log_le_clog 2 r2.length) 1).trans hclog_r2
            have hsort_t : (mergeSort r2).time ≤ r2.length * Nat.clog 2 r2.length :=
              mergeSort_time r2
            have hsort_len : sorted.length = r2.length := mergeSort_same_length r2
            have harr_t : (listToArrayM sorted).time = r2.length := by
              rw [listToArrayM_time, hsort_len]
            have harr_sz : arr.size = r2.length := by rw [listToArrayM_size, hsort_len]
            have hbin_t := binSearchAuxM_time arr
              (fun x => evalMinMaxM (f0 :: frest) (g0 :: grest) x)
              ((i + j + 1) * ((f0 :: frest).length + (g0 :: grest).length) + 1)
              (fun _ _ => (evalMinMaxM_spec (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) _).2)
              0 arr.size le_rfl
            have hlog_sz : Nat.log 2 (arr.size - 0) + 1 ≤ L := by
              rw [Nat.sub_zero, harr_sz]; exact hlog_r2
            have ⟨hfs'_l, _, hpr1_t⟩ := prunePairsM_spec true hm (f0 :: frest)
            have ⟨hgs'_l, _, hpr2_t⟩ := prunePairsM_spec false hm (g0 :: grest)
            change fs'.length = ((f0 :: frest).length + 1) / 2 at hfs'_l
            change gs'.length = ((g0 :: grest).length + 1) / 2 at hgs'_l
            have hΦ'_le : (fs'.length - 1) + (gs'.length - 1) ≤ Φ / 2 := by
              simp only [List.length_cons] at hΦ hfs'_l hgs'_l; omega
            have hΦ'_lt : (fs'.length - 1) + (gs'.length - 1) < Φ := by omega
            have hAB' : fs'.length + gs'.length ≤ fs.length + gs.length := by
              simp only [List.length_cons] at hAB hfs'_l hgs'_l; omega
            have hrec := ih ((fs'.length - 1) + (gs'.length - 1)) hΦ'_lt lo' hi' fs' gs' hAB' rfl
            have hL_pos : 1 ≤ L := Nat.succ_pos _
            have hwork1 : (collectPairRootsM lo₀ hi₀ (f0 :: frest) []).time +
                (collectPairRootsM lo₀ hi₀ (g0 :: grest) r1).time ≤
                2 * (i + j + 1) * Φ * L := by
              have ha : (2 * (i + j) + 1) * ((f0 :: frest).length / 2) +
                  (2 * (i + j) + 1) * ((g0 :: grest).length / 2) =
                  (2 * (i + j) + 1) * ((f0 :: frest).length / 2 + (g0 :: grest).length / 2) := by
                ring
              calc _ ≤ (2 * (i + j) + 1) * ((f0 :: frest).length / 2 +
                (g0 :: grest).length / 2) := by
                    omega
                _ ≤ 2 * (i + j + 1) * Φ := Nat.mul_le_mul (by omega) hhalf_sum
                _ ≤ 2 * (i + j + 1) * Φ * L := Nat.le_mul_of_pos_right _ hL_pos
            have hwork2 : (mergeSort r2).time + (listToArrayM sorted).time ≤
                (i + j + 1) * Φ * L := by
              calc (mergeSort r2).time + (listToArrayM sorted).time
                  ≤ r2.length * Nat.clog 2 r2.length + r2.length := by omega
                _ = r2.length * (Nat.clog 2 r2.length + 1) := by ring
                _ ≤ (i + j) * Φ * L := Nat.mul_le_mul hr2_len hclog_r2
                _ ≤ (i + j + 1) * Φ * L :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            have hwork3 : (binSearchAuxM arr
                (fun x => evalMinMaxM (f0 :: frest) (g0 :: grest) x) 0 arr.size).time ≤
                5 * (i + j + 1) * Φ * L := by
              have hC : (i + j + 1) * ((f0 :: frest).length + (g0 :: grest).length) + 1 + 1 ≤
                  5 * (i + j + 1) * Φ := by
                have h1 : (i + j + 1) * ((f0 :: frest).length + (g0 :: grest).length) ≤
                    (i + j + 1) * (3 * Φ) := Nat.mul_le_mul_left _ hAB_sum
                have h2 : 1 ≤ (i + j + 1) * Φ := Nat.mul_pos (by omega) hΦ_pos
                have h3 : (i + j + 1) * (3 * Φ) = 3 * ((i + j + 1) * Φ) := by ring
                have h4 : 5 * (i + j + 1) * Φ = 5 * ((i + j + 1) * Φ) := by ring
                omega
              exact hbin_t.trans (Nat.mul_le_mul hC hlog_sz)
            have hwork4 : (prunePairsM true hm (f0 :: frest)).time +
                (prunePairsM false hm (g0 :: grest)).time ≤ 2 * (i + j + 1) * Φ * L := by
              have h1 : 2 * (i + j + 1) * ((f0 :: frest).length / 2) +
                  2 * (i + j + 1) * ((g0 :: grest).length / 2) =
                  2 * (i + j + 1) * ((f0 :: frest).length / 2 + (g0 :: grest).length / 2) := by
                ring
              calc _ ≤ 2 * (i + j + 1) * ((f0 :: frest).length / 2 + (g0 :: grest).length / 2) := by
                    omega
                _ ≤ 2 * (i + j + 1) * Φ := Nat.mul_le_mul_left _ hhalf_sum
                _ ≤ 2 * (i + j + 1) * Φ * L := Nat.le_mul_of_pos_right _ hL_pos
            have hrec_le : 20 * (i + j + 1) * ((fs'.length - 1) + (gs'.length - 1)) * L ≤
                10 * (i + j + 1) * Φ * L := by
              have h20 : 20 * ((fs'.length - 1) + (gs'.length - 1)) ≤ 10 * Φ := by omega
              calc 20 * (i + j + 1) * ((fs'.length - 1) + (gs'.length - 1)) * L
                  = (20 * ((fs'.length - 1) + (gs'.length - 1))) * ((i + j + 1) * L) := by ring
                _ ≤ (10 * Φ) * ((i + j + 1) * L) := Nat.mul_le_mul_right _ h20
                _ = 10 * (i + j + 1) * Φ * L := by ring
            have hsum_eq : 2 * (i + j + 1) * Φ * L + (i + j + 1) * Φ * L +
                5 * (i + j + 1) * Φ * L + 2 * (i + j + 1) * Φ * L +
                10 * (i + j + 1) * Φ * L = 20 * (i + j + 1) * Φ * L := by ring
            omega
  have h1 := hgen lo hi fs gs le_rfl
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hΦ_le : (fs.length - 1) + (gs.length - 1) ≤ fs.length + gs.length + 1 := by omega
  have hterm1 : 2 * (i + j + 1) ≤ 2 * (i + j + 1) * (fs.length + gs.length + 1) * L := by
    have hmul : 1 ≤ (fs.length + gs.length + 1) * L := Nat.mul_pos (Nat.succ_pos _) hL_pos
    calc 2 * (i + j + 1) = 2 * (i + j + 1) * 1 := by ring
      _ ≤ 2 * (i + j + 1) * ((fs.length + gs.length + 1) * L) := Nat.mul_le_mul_left _ hmul
      _ = 2 * (i + j + 1) * (fs.length + gs.length + 1) * L := by ring
  have hterm2 : 20 * (i + j + 1) * ((fs.length - 1) + (gs.length - 1)) * L ≤
      20 * (i + j + 1) * (fs.length + gs.length + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hΦ_le)
  have htot : 2 * (i + j + 1) * (fs.length + gs.length + 1) * L +
      20 * (i + j + 1) * (fs.length + gs.length + 1) * L ≤
      30 * (i + j + 1) * (fs.length + gs.length + 1) * L := by
    calc _ = 22 * ((i + j + 1) * (fs.length + gs.length + 1) * L) := by ring
      _ ≤ 30 * ((i + j + 1) * (fs.length + gs.length + 1) * L) := Nat.mul_le_mul_right _ (by omega)
      _ = 30 * (i + j + 1) * (fs.length + gs.length + 1) * L := by ring
  omega

/-- Exact correctness of `solveMonotoneMinMaxM`: on `(lo, hi)` (`lo < hi`), for nonempty families
`fs`, `gs` with positive denominators on `(lo, hi)` such that
`∀ g ∈ gs, ∀ f ∈ fs, g.eval h ≤ f.eval h` is upward-closed in `h`, returns `th ∈ [lo, hi]` with
`∀ h ∈ (lo, hi), (∀ g ∈ gs, ∀ f ∈ fs, g.eval h ≤ f.eval h) ↔ th ≤ h`. -/
theorem solveMonotoneMinMaxM_spec {i j : ℕ} {lo : ℝ} {hi : WithTop ℝ}
    (hlohi : (lo : WithTop ℝ) < hi) {fs gs : List (RatFuncDeg i j)}
    (hfs : fs ≠ []) (hgs : gs ≠ [])
    (hposF : ∀ f ∈ fs, f.PosOn lo hi) (hposG : ∀ g ∈ gs, g.PosOn lo hi)
    (hup : ∀ h₁ h₂ : ℝ, lo < h₁ → h₁ ≤ h₂ → (h₂ : WithTop ℝ) < hi →
      (∀ g ∈ gs, ∀ f ∈ fs, g.eval h₁ ≤ f.eval h₁) →
      (∀ g ∈ gs, ∀ f ∈ fs, g.eval h₂ ≤ f.eval h₂)) :
    let th := ⟪solveMonotoneMinMaxM lo hi fs gs⟫
    (lo : WithTop ℝ) ≤ th ∧ th ≤ hi ∧
    ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
      ((∀ g ∈ gs, ∀ f ∈ fs, g.eval h ≤ f.eval h) ↔ th ≤ (h : WithTop ℝ)) := by
  induction hΦ : (fs.length - 1) + (gs.length - 1) using Nat.strong_induction_on
      generalizing lo hi fs gs with
  | ind Φ ih =>
    cases fs with
    | nil => exact (hfs rfl).elim
    | cons f0 frest =>
      cases gs with
      | nil => exact (hgs rfl).elim
      | cons g0 grest =>
        have hbase_proof : frest = [] → grest = [] →
            let th := ⟪polyThresholdM (f0.diffPoly g0) lo hi⟫
            (lo : WithTop ℝ) ≤ th ∧ th ≤ hi ∧
            ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
              ((∀ g ∈ [g0], ∀ f ∈ [f0], g.eval h ≤ f.eval h) ↔ th ≤ (h : WithTop ℝ)) := by
          rintro rfl rfl
          set P := f0.diffPoly g0
          have hP_iff : ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
              ((∀ g ∈ [g0], ∀ f ∈ [f0], g.eval h ≤ f.eval h) ↔ 0 ≤ P.eval h) := by
            intro h h1 h2
            simp only [List.mem_singleton, forall_eq]
            have hle := RatFuncDeg.le_iff_diffPoly_nonpos (hposG g0 List.mem_cons_self)
              (hposF f0 List.mem_cons_self) h1 h2
            have hneg : (g0.diffPoly f0).eval h = -P.eval h := by
              rw [RatFuncDeg.diffPoly_skew, Polynomial.eval_neg]
            rw [hle, hneg]
            constructor <;> intro h' <;> linarith
          have hmonoP : ∀ h₁ h₂ : ℝ, lo < h₁ → h₁ ≤ h₂ → (h₂ : WithTop ℝ) < hi →
              0 ≤ P.eval h₁ → 0 ≤ P.eval h₂ := fun h₁ h₂ ha hle hb hp1 =>
            (hP_iff h₂ (ha.trans_le hle) hb).mp
              (hup h₁ h₂ ha hle hb
                ((hP_iff h₁ ha ((WithTop.coe_le_coe.mpr hle).trans_lt hb)).mpr hp1))
          obtain ⟨ht1, ht2, ht3⟩ := polyThresholdM_spec hlohi hmonoP
          exact ⟨ht1, ht2, fun h h1 h2 => (hP_iff h h1 h2).trans (ht3 h h1 h2)⟩
        by_cases hbase : frest.length = 0 ∧ grest.length = 0
        · cases frest with
          | nil =>
            cases grest with
            | nil =>
              rw [solveMonotoneMinMaxM.eq_def]
              exact hbase_proof rfl rfl
            | cons _ _ => simp at hbase
          | cons _ _ => simp at hbase
        · have hstep_ret : ⟪solveMonotoneMinMaxM lo hi (f0 :: frest) (g0 :: grest)⟫ =
              let r1 := ⟪collectPairRootsM lo hi (f0 :: frest) []⟫
              let r2 := ⟪collectPairRootsM lo hi (g0 :: grest) r1⟫
              let sorted := ⟪mergeSort r2⟫
              let arr := ⟪listToArrayM sorted⟫
              let idx := ⟪binSearchAuxM arr (fun x => evalMinMaxM (f0 :: frest) (g0 :: grest) x)
                0 arr.size⟫
              let lo' := if idx = 0 then lo else arr.getD (idx - 1) lo
              let hi' : WithTop ℝ :=
                if idx < arr.size then (arr.getD idx lo : WithTop ℝ) else hi
              let hm := intervalMid lo' hi'
              let fs' := ⟪prunePairsM true hm (f0 :: frest)⟫
              let gs' := ⟪prunePairsM false hm (g0 :: grest)⟫
              ⟪solveMonotoneMinMaxM lo' hi' fs' gs'⟫ := by
            cases frest with
            | nil =>
              cases grest with
              | nil => exact (hbase ⟨rfl, rfl⟩).elim
              | cons _ _ => rw [solveMonotoneMinMaxM.eq_def]; simp [ret_bind]
            | cons _ _ => rw [solveMonotoneMinMaxM.eq_def]; simp [ret_bind]
          rw [hstep_ret]
          set A := f0 :: frest
          set B := g0 :: grest
          set r1 := ⟪collectPairRootsM lo hi A []⟫
          set r2 := ⟪collectPairRootsM lo hi B r1⟫
          set sorted := ⟪mergeSort r2⟫
          set arr := ⟪listToArrayM sorted⟫
          set idx := ⟪binSearchAuxM arr (fun x => evalMinMaxM A B x) 0 arr.size⟫
          set lo' := if idx = 0 then lo else arr.getD (idx - 1) lo
          set hi' : WithTop ℝ := if idx < arr.size then (arr.getD idx lo : WithTop ℝ) else hi
          set hm := intervalMid lo' hi'
          set fs' := ⟪prunePairsM true hm A⟫
          set gs' := ⟪prunePairsM false hm B⟫
          have ⟨_, _, hsub_r1, hr1_in⟩ := collectPairRootsM_spec lo hi A []
          have ⟨_, _, hsub_r2, hr2_in⟩ := collectPairRootsM_spec lo hi B r1
          have hr2_bounds : ∀ r ∈ r2, lo < r ∧ (r : WithTop ℝ) < hi := by
            intro r hr
            rcases hr2_in r hr with hr1 | hb
            · rcases hr1_in r hr1 with hnil | hb'
              · cases hnil
              · exact hb'
            · exact hb
          have ⟨hsorted, hperm⟩ := mergeSort_correct r2
          have hsorted_pw : sorted.Pairwise (· ≤ ·) := hsorted
          have harr_toList : arr.toList = sorted := listToArrayM_toList sorted
          have harr_sz : arr.size = sorted.length := listToArrayM_size sorted
          have getD_eq : ∀ t d (ht : t < arr.size), arr.getD t d = arr[t]'ht := fun t d ht => by
            simp [Array.getD, ht]
          have harr_mem : ∀ (t : ℕ) (ht : t < arr.size), arr[t]'ht ∈ r2 := fun t ht => by
            have h1 : arr[t]'ht ∈ arr.toList := Array.getElem_mem_toList ht
            rw [harr_toList] at h1
            exact hperm.mem_iff.mp h1
          have harr_mono : ∀ {t₁ t₂ : ℕ} (h1 : t₁ < arr.size) (h2 : t₂ < arr.size),
              t₁ ≤ t₂ → arr[t₁]'h1 ≤ arr[t₂]'h2 := by
            intro t₁ t₂ h1 h2 hle
            rcases hle.eq_or_lt with rfl | hlt
            · exact le_rfl
            · have h1s : t₁ < sorted.length := harr_sz ▸ h1
              have h2s : t₂ < sorted.length := harr_sz ▸ h2
              have hp := List.pairwise_iff_getElem.mp hsorted_pw t₁ t₂ h1s h2s hlt
              have ha1 : arr[t₁]'h1 = sorted[t₁]'h1s := by
                have := congrArg (fun l => l[t₁]?) harr_toList
                simpa [h1, h1s] using this
              have ha2 : arr[t₂]'h2 = sorted[t₂]'h2s := by
                have := congrArg (fun l => l[t₂]?) harr_toList
                simpa [h2, h2s] using this
              rw [ha1, ha2]; exact hp
          have hpred_iff : ∀ x : ℝ, ⟪evalMinMaxM A B x⟫ = true ↔
              ∀ g ∈ B, ∀ f ∈ A, g.eval x ≤ f.eval x :=
            fun x => (evalMinMaxM_spec (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) x).1
          have hlb_eq : idx = lowerBound (fun t => !⟪evalMinMaxM A B (arr.getD t 0)⟫) 0 arr.size :=
            binSearchAuxM_ret arr (fun x => evalMinMaxM A B x) 0 arr.size
          have hlb_mono : ∀ i₁ i₂, 0 ≤ i₁ → i₁ ≤ i₂ → i₂ < arr.size →
              (!⟪evalMinMaxM A B (arr.getD i₂ 0)⟫ = true) →
              (!⟪evalMinMaxM A B (arr.getD i₁ 0)⟫ = true) := by
            intro i₁ i₂ _ h12 hi2 hfalse2
            rw [Bool.not_eq_true'] at hfalse2 ⊢
            by_contra htrue1
            have ht1 : ⟪evalMinMaxM A B (arr.getD i₁ 0)⟫ = true := by
              cases h : ⟪evalMinMaxM A B (arr.getD i₁ 0)⟫ with
              | true => rfl
              | false => exact (htrue1 h).elim
            have hi1 : i₁ < arr.size := lt_of_le_of_lt h12 hi2
            rw [getD_eq i₁ 0 hi1] at ht1
            rw [getD_eq i₂ 0 hi2] at hfalse2
            have h1 := hr2_bounds _ (harr_mem i₁ hi1)
            have h2 := hr2_bounds _ (harr_mem i₂ hi2)
            have ht2 : ⟪evalMinMaxM A B (arr[i₂]'hi2)⟫ = true :=
              (hpred_iff _).mpr (hup _ _ h1.1 (harr_mono hi1 hi2 h12) h2.2 ((hpred_iff _).mp ht1))
            rw [ht2] at hfalse2; cases hfalse2
          obtain ⟨hidx_ge, hidx_le, hidx_lt, hidx_ge_f⟩ :=
            lowerBound_spec (fun t => !⟪evalMinMaxM A B (arr.getD t 0)⟫) hlb_mono
          rw [← hlb_eq] at hidx_ge hidx_le hidx_lt hidx_ge_f
          rw [Nat.max_eq_right (Nat.zero_le _)] at hidx_le
          have hlo_le' : lo ≤ lo' := by
            dsimp only [lo']
            by_cases h0 : idx = 0
            · simp only [h0, ↓reduceIte]; exact le_rfl
            · simp only [h0, ↓reduceIte]
              rw [getD_eq (idx - 1) lo (by omega)]
              exact (hr2_bounds _ (harr_mem (idx - 1) (by omega))).1.le
          have hhi_le' : hi' ≤ hi := by
            dsimp only [hi']
            by_cases hlt : idx < arr.size
            · simp only [hlt, ↓reduceIte]
              rw [getD_eq idx lo hlt]; exact (hr2_bounds _ (harr_mem idx hlt)).2.le
            · simp only [hlt, ↓reduceIte]; exact le_rfl
          have hlo'_false : idx ≠ 0 → ¬ (∀ g ∈ B, ∀ f ∈ A, g.eval lo' ≤ f.eval lo') := by
            intro hne hcov
            have hlt_sz : idx - 1 < arr.size := by omega
            have htrue := hidx_lt (idx - 1) (Nat.zero_le _) (by omega)
            rw [Bool.not_eq_true', getD_eq (idx - 1) 0 hlt_sz] at htrue
            have hlo_eq : lo' = arr[idx - 1]'hlt_sz := by
              dsimp only [lo']; simp only [hne, ↓reduceIte]; exact getD_eq (idx - 1) lo hlt_sz
            rw [hlo_eq] at hcov
            have ht' := (hpred_iff _).mpr hcov
            rw [ht'] at htrue; cases htrue
          have hhi'_true : (hlt : idx < arr.size) →
              ∀ g ∈ B, ∀ f ∈ A, g.eval (arr[idx]'hlt) ≤ f.eval (arr[idx]'hlt) := by
            intro hlt
            have hf := hidx_ge_f idx le_rfl hlt
            rw [Bool.not_eq_false', getD_eq idx 0 hlt] at hf
            exact (hpred_iff _).mp hf
          have hlohi' : (lo' : WithTop ℝ) < hi' := by
            dsimp only [lo', hi']
            by_cases h0 : idx = 0
            · simp only [h0, ↓reduceIte]
              by_cases hlt : 0 < arr.size
              · simp only [hlt, ↓reduceIte]
                rw [getD_eq 0 lo hlt]
                exact WithTop.coe_lt_coe.mpr (hr2_bounds _ (harr_mem 0 hlt)).1
              · simp only [hlt, ↓reduceIte]; exact hlohi
            · simp only [h0, ↓reduceIte]
              have hlt1 : idx - 1 < arr.size := by omega
              rw [getD_eq (idx - 1) lo hlt1]
              by_cases hlt2 : idx < arr.size
              · simp only [hlt2, ↓reduceIte]
                rw [getD_eq idx lo hlt2, WithTop.coe_lt_coe]
                have hle := harr_mono hlt1 hlt2 (by omega)
                refine lt_of_le_of_ne hle fun heq => ?_
                have hfalse := hlo'_false h0
                have hlo_eq : lo' = arr[idx - 1]'hlt1 := by
                  dsimp only [lo']; simp only [h0, ↓reduceIte]; exact getD_eq (idx - 1) lo hlt1
                rw [hlo_eq, heq] at hfalse
                exact hfalse (hhi'_true hlt2)
              · simp only [hlt2, ↓reduceIte]
                exact (hr2_bounds _ (harr_mem (idx - 1) hlt1)).2
          have hno_r2 : ∀ r ∈ r2, r ≤ lo' ∨ hi' ≤ (r : WithTop ℝ) := by
            intro r hr
            have hr_s : r ∈ sorted := hperm.symm.subset hr
            rw [← harr_toList] at hr_s
            obtain ⟨t, ht_l, hrt⟩ := List.getElem_of_mem hr_s
            have ht : t < arr.size := by rwa [Array.length_toList] at ht_l
            have hrt' : arr[t]'ht = r := by simpa [Array.getElem_toList] using hrt
            by_cases ht_lt : t < idx
            · left
              have hne : idx ≠ 0 := by omega
              have hlt1 : idx - 1 < arr.size := by omega
              dsimp only [lo']; simp only [hne, ↓reduceIte]
              rw [getD_eq (idx - 1) lo hlt1, ← hrt']; exact harr_mono ht hlt1 (by omega)
            · right
              have hlt2 : idx < arr.size := by omega
              dsimp only [hi']; simp only [hlt2, ↓reduceIte, WithTop.coe_le_coe]
              rw [getD_eq idx lo hlt2, ← hrt']; exact harr_mono hlt2 ht (by omega)
          have ⟨hm1, hm2⟩ := intervalMid_spec hlohi'
          have ⟨hfs'_l, hfs'_sub, _⟩ := prunePairsM_spec true hm A
          have ⟨hgs'_l, hgs'_sub, _⟩ := prunePairsM_spec false hm B
          change fs'.length = (A.length + 1) / 2 at hfs'_l
          change gs'.length = (B.length + 1) / 2 at hgs'_l
          have hfs'_ne : fs' ≠ [] := List.ne_nil_of_length_pos (by simp [A] at hfs'_l; omega)
          have hgs'_ne : gs' ≠ [] := List.ne_nil_of_length_pos (by simp [B] at hgs'_l; omega)
          have ⟨hpr_min, _⟩ := prunePairsM_preserves_extrema hlo_le' hhi_le' hlohi' hm hm1 hm2 A
            hposF [] (fun r hr => hno_r2 r (hsub_r2 r hr))
          have ⟨_, hpr_max⟩ := prunePairsM_preserves_extrema hlo_le' hhi_le' hlohi' hm hm1 hm2 B
            hposG r1 hno_r2
          have hcov_iff' : ∀ h : ℝ, lo' < h → (h : WithTop ℝ) < hi' →
              ((∀ g ∈ gs', ∀ f ∈ fs', g.eval h ≤ f.eval h) ↔
               (∀ g ∈ B, ∀ f ∈ A, g.eval h ≤ f.eval h)) := by
            intro h h1 h2
            constructor
            · intro hall' g hg f hf
              obtain ⟨f', hf', hff'⟩ := hpr_min h h1 h2 f hf
              obtain ⟨g', hg', hgg'⟩ := hpr_max h h1 h2 g hg
              exact hgg'.trans ((hall' g' hg' f' hf').trans hff')
            · intro hall g hg f hf
              exact hall g (hgs'_sub g hg) f (hfs'_sub f hf)
          have hΦ'_lt : (fs'.length - 1) + (gs'.length - 1) < Φ := by
            simp only [List.length_cons, A, B] at hΦ hfs'_l hgs'_l hbase; omega
          obtain ⟨hth1, hth2, hth3⟩ := ih ((fs'.length - 1) + (gs'.length - 1)) hΦ'_lt hlohi'
            hfs'_ne hgs'_ne
            (fun f hf => (hposF f (hfs'_sub f hf)).mono hlo_le' hhi_le')
            (fun g hg => (hposG g (hgs'_sub g hg)).mono hlo_le' hhi_le')
            (fun h₁ h₂ ha hle hb hcov1 =>
              (hcov_iff' h₂ (ha.trans_le hle) hb).mpr
                (hup h₁ h₂ (hlo_le'.trans_lt ha) hle (hb.trans_le hhi_le')
                  ((hcov_iff' h₁ ha ((WithTop.coe_le_coe.mpr hle).trans_lt hb)).mp hcov1)))
            rfl
          set th := ⟪solveMonotoneMinMaxM lo' hi' fs' gs'⟫
          refine ⟨(WithTop.coe_le_coe.mpr hlo_le').trans hth1, hth2.trans hhi_le',
            fun h h1 h2 => ?_⟩
          rcases lt_trichotomy h lo' with hlt_lo | rfl | hgt_lo
          · have hne : idx ≠ 0 := by
              intro h0; simp only [lo', h0, ↓reduceIte] at hlt_lo; linarith
            constructor
            · intro hcov
              exact (hlo'_false hne (hup h lo' h1 hlt_lo.le
                (hlohi'.trans_le hhi_le') hcov)).elim
            · intro hle
              exact ((WithTop.coe_lt_coe.mpr hlt_lo).not_ge (hth1.trans hle)).elim
          · have hne : idx ≠ 0 := by
              intro h0; simp only [lo', h0, ↓reduceIte] at h1; linarith
            constructor
            · intro hcov; exact (hlo'_false hne hcov).elim
            · intro hle
              exfalso
              have hth_eq : th = (lo' : WithTop ℝ) := le_antisymm hle hth1
              apply hlo'_false hne
              intro g hg f hf
              let s : ℕ → ℝ := fun n => lo' + (hm - lo') / ((n : ℝ) + 1)
              have hs_tend : Tendsto s atTop (𝓝 lo') := by
                have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat
                have h2' := tendsto_const_nhds (x := lo').add (h0.const_mul (hm - lo'))
                simpa [s, div_eq_mul_inv] using h2'
              have hs_le : ∀ n : ℕ, g.eval (s n) ≤ f.eval (s n) := fun n => by
                have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have hs1 : lo' < s n := by dsimp [s]; linarith [div_pos (sub_pos.mpr hm1) hd]
                have hs2 : (s n : WithTop ℝ) < hi' := by
                  have hle' : (hm - lo') / ((n : ℝ) + 1) ≤ hm - lo' :=
                    div_le_self (sub_pos.mpr hm1).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
                  exact (WithTop.coe_le_coe.mpr (by dsimp [s]; linarith)).trans_lt hm2
                have hcov_sn := (hcov_iff' (s n) hs1 hs2).mp
                  ((hth3 (s n) hs1 hs2).mpr (hth_eq ▸ WithTop.coe_le_coe.mpr hs1.le))
                exact hcov_sn g hg f hf
              have hcG := RatFuncDeg.continuousAt_of_posOn (hposG g hg) h1 h2
              have hcF := RatFuncDeg.continuousAt_of_posOn (hposF f hf) h1 h2
              exact le_of_tendsto_of_tendsto (hcG.tendsto.comp hs_tend) (hcF.tendsto.comp hs_tend)
                (Eventually.of_forall hs_le)
          · by_cases hlt_hi : (h : WithTop ℝ) < hi'
            · exact (hcov_iff' h hgt_lo hlt_hi).symm.trans (hth3 h hgt_lo hlt_hi)
            · have hge_hi : hi' ≤ (h : WithTop ℝ) := not_lt.mp hlt_hi
              have hlt_sz : idx < arr.size := by
                by_contra hge
                simp only [hi', hge, ↓reduceIte] at hge_hi
                exact h2.not_ge hge_hi
              have hhi_eq : hi' = (arr[idx]'hlt_sz : WithTop ℝ) := by
                simp only [hi', hlt_sz, ↓reduceIte, getD_eq idx lo hlt_sz]
              rw [hhi_eq, WithTop.coe_le_coe] at hge_hi
              have hcov_hi := hhi'_true hlt_sz
              have harr_lo : lo < arr[idx]'hlt_sz := (hr2_bounds _ (harr_mem idx hlt_sz)).1
              have hcov_h := hup (arr[idx]'hlt_sz) h harr_lo hge_hi h2 hcov_hi
              have hth_h : th ≤ (h : WithTop ℝ) :=
                hth2.trans (hhi_eq ▸ WithTop.coe_le_coe.mpr hge_hi)
              exact iff_of_true hcov_h hth_h

end Papers.arxiv_2505_02373
