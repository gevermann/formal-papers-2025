module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Anastasiou, Piotr Fryzlewicz,
   "Non-parametric multiple change-point detection", arXiv:2504.21379,
   https://arxiv.org/abs/2504.21379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21379.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Contrast Geometry and Monotone Invariance for NPID

Deterministic structural bounds on the NPID expanding-interval algorithm, strict monotone
transformation invariance of the non-parametric CUSUM and NPID outputs, exact population
CUSUM formulas on homogeneous and single change-point segments, Lemma 3 (`lemma_rho_relation`),
and deterministic signal-drop and noise-decomposition inequalities for Theorem 1 in Andreas
Anastasiou and Piotr Fryzlewicz, *"Non-parametric multiple change-point detection"*
(`arXiv:2504.21379`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2504_21379

/-! ### 1. Strict Monotone Transformation Invariance (`main_arxiv.tex:494, 626`) -/

section MonotoneInvariance

private lemma interleaveIntervals_mem_bounds {T lam s e : ℕ} (hse : s < e)
    {isR : Bool} {s' e' : ℕ}
    (hp : (isR, s', e') ∈ interleaveIntervals s e
      (rightEndpoints T lam s e) (leftEndpoints T lam s e)) :
    (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨
      (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) := by
  suffices h : ∀ R L_ep, (∀ x ∈ R, s < x ∧ x ≤ e) → (∀ y ∈ L_ep, s ≤ y ∧ y < e) →
      (isR, s', e') ∈ interleaveIntervals s e R L_ep →
      (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨
        (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) from
    h _ _ (fun _ hx ↦ mem_rightEndpoints_bounds hse hx)
      (fun _ hy ↦ mem_leftEndpoints_bounds hse hy) hp
  intro R
  induction R with
  | nil =>
    intro L_ep _ hL hp'
    induction L_ep with
    | nil => simp at hp'
    | cons y ys ih =>
      simp only [interleaveIntervals_nil_cons, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
      · right; exact ⟨rfl, rfl, hL s' List.mem_cons_self⟩
      · exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail
  | cons x xs ihR =>
    intro L_ep hR hL hp'
    cases L_ep with
    | nil =>
      simp only [interleaveIntervals_cons_nil, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
      · left; exact ⟨rfl, rfl, hR e' List.mem_cons_self⟩
      · exact ihR [] (fun z hz ↦ hR z (List.mem_cons_of_mem x hz))
          (fun _ h ↦ by simp at h) htail
    | cons y ys =>
      simp only [interleaveIntervals_cons_cons, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | htail
      · left; exact ⟨rfl, rfl, hR e' List.mem_cons_self⟩
      · right; exact ⟨rfl, rfl, hL s' List.mem_cons_self⟩
      · exact ihR ys (fun z hz ↦ hR z (List.mem_cons_of_mem x hz))
          (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail

private lemma firstDetection_mem_bounds {X : ℕ → ℝ} {T s e lam : ℕ} {zeta : ℝ}
    {L : MeanDominantNorm (Fin T)} (hse : s < e) {isR : Bool} {s' e' : ℕ}
    (hfd : firstDetection X T s e lam zeta L = some (isR, s', e')) :
    (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨
      (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) := by
  rw [firstDetection_def] at hfd
  exact interleaveIntervals_mem_bounds hse (List.mem_of_find?_eq_some hfd)

/-- Invariance of `nonparamCusum` under any strictly monotone transformation `g : ℝ → ℝ`. -/
theorem nonparamCusum_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (X : ℕ → ℝ) (s b e : ℕ) (u : ℝ) :
    nonparamCusum (fun t ↦ g (X t)) s b e (g u) = nonparamCusum X s b e u := by
  simp only [nonparamCusum_def, hg.le_iff_le]

/-- Invariance of `aggVec` under any strictly monotone transformation `g : ℝ → ℝ`. -/
theorem aggVec_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (X : ℕ → ℝ) (T s b e : ℕ) :
    aggVec (fun t ↦ g (X t)) T s b e = aggVec X T s b e := by
  ext i
  exact nonparamCusum_comp_strictMono hg X s b e (X (i.val + 1))

/-- Invariance of `aggregation` under any strictly monotone transformation `g : ℝ → ℝ`. -/
theorem aggregation_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (X : ℕ → ℝ) (T s e : ℕ) (L : MeanDominantNorm (Fin T)) (b : ℕ) :
    aggregation (fun t ↦ g (X t)) T s e L b = aggregation X T s e L b := by
  rw [aggregation_def _ T s e L b, aggregation_def X T s e L b, aggVec_comp_strictMono hg]

/-- Invariance of `intervalArgmax` under any strictly monotone transformation `g : ℝ → ℝ`. -/
theorem intervalArgmax_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (X : ℕ → ℝ) (T s e : ℕ) (L : MeanDominantNorm (Fin T)) :
    intervalArgmax (fun t ↦ g (X t)) T s e L = intervalArgmax X T s e L := by
  have hfun : aggregation (fun t ↦ g (X t)) T s e L = aggregation X T s e L :=
    funext fun b ↦ aggregation_comp_strictMono hg X T s e L b
  simp only [intervalArgmax_def, hfun]

private lemma firstDetection_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (X : ℕ → ℝ) (T s e lam : ℕ) (zeta : ℝ) (L : MeanDominantNorm (Fin T)) :
    firstDetection (fun t ↦ g (X t)) T s e lam zeta L =
      firstDetection X T s e lam zeta L := by
  simp only [firstDetection_def, aggregation_comp_strictMono hg,
    intervalArgmax_comp_strictMono hg]

/-- Invariance of `npid` under any strictly monotone transformation `g : ℝ → ℝ`. -/
theorem npid_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (X : ℕ → ℝ) (T s e lam : ℕ) (zeta : ℝ) (L : MeanDominantNorm (Fin T)) :
    npid (fun t ↦ g (X t)) T s e lam zeta L = npid X T s e lam zeta L := by
  by_cases hse : s < e
  · cases hfd : firstDetection X T s e lam zeta L with
    | none =>
      have hfd' : firstDetection (fun t ↦ g (X t)) T s e lam zeta L = none :=
        (firstDetection_comp_strictMono hg X T s e lam zeta L).trans hfd
      rw [npid_eq_nil_of_none hse hfd', npid_eq_nil_of_none hse hfd]
    | some p =>
      rcases p with ⟨isR, s', e'⟩
      have hfd' : firstDetection (fun t ↦ g (X t)) T s e lam zeta L = some (isR, s', e') :=
        (firstDetection_comp_strictMono hg X T s e lam zeta L).trans hfd
      rcases firstDetection_mem_bounds hse hfd with
        ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
      · have hbd : e - e' < e - s := by omega
        rw [npid_eq_cons_true hse hfd', npid_eq_cons_true hse hfd,
          intervalArgmax_comp_strictMono hg, npid_comp_strictMono hg X T e' e lam zeta L]
      · have hbd : s' - s < e - s := by omega
        rw [npid_eq_cons_false hse hfd', npid_eq_cons_false hse hfd,
          intervalArgmax_comp_strictMono hg, npid_comp_strictMono hg X T s s' lam zeta L]
  · rw [npid_eq_nil_of_not_lt hse, npid_eq_nil_of_not_lt hse]
termination_by e - s

/-- Invariance of `npidSorted` under any strictly monotone transformation `g : ℝ → ℝ`. -/
theorem npidSorted_comp_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (X : ℕ → ℝ) (T lam : ℕ) (zeta : ℝ) (L : MeanDominantNorm (Fin T)) :
    npidSorted (fun t ↦ g (X t)) T lam zeta L = npidSorted X T lam zeta L := by
  rw [npidSorted_def, npidSorted_def, npid_comp_strictMono hg X T 1 T lam zeta L]

end MonotoneInvariance

/-! ### 2. Deterministic `npid` Structural Bounds (§2.1, §3.1) -/

section NpidStructuralBounds

/-- Length bound for interleaved right/left interval schedules. -/
theorem interleaveIntervals_length_le (s e : ℕ) (R L_ep : List ℕ) :
    (interleaveIntervals s e R L_ep).length ≤ R.length + L_ep.length := by
  induction R generalizing L_ep with
  | nil =>
    induction L_ep with
    | nil => simp
    | cons y ys ih =>
      simp only [interleaveIntervals_nil_cons, List.length_cons] at ih ⊢
      omega
  | cons x xs ihR =>
    cases L_ep with
    | nil =>
      simp only [interleaveIntervals_cons_nil, List.length_cons, List.length_nil, add_zero]
      have h := ihR []
      simp only [List.length_nil, add_zero] at h
      omega
    | cons y ys =>
      simp only [interleaveIntervals_cons_cons, List.length_cons]
      have h := ihR ys
      omega

/-- Length bound `(rightEndpoints T lam s e).length ≤ numBlocks T lam + 1`. -/
theorem rightEndpoints_length_le (T lam s e : ℕ) :
    (rightEndpoints T lam s e).length ≤ numBlocks T lam + 1 := by
  rw [rightEndpoints_def, List.length_append, List.length_singleton]
  have h := List.length_filter_le
    (fun x ↦ decide (s < x ∧ x < e))
    ((List.range' 1 (numBlocks T lam)).map (rightGridPoint T lam))
  rw [List.length_map, List.length_range'] at h
  exact Nat.add_le_add_right h 1

/-- Length bound `(leftEndpoints T lam s e).length ≤ numBlocks T lam + 1`. -/
theorem leftEndpoints_length_le (T lam s e : ℕ) :
    (leftEndpoints T lam s e).length ≤ numBlocks T lam + 1 := by
  rw [leftEndpoints_def, List.length_append, List.length_singleton]
  have h := List.length_filter_le
    (fun x ↦ decide (s < x ∧ x < e))
    ((List.range' 1 (numBlocks T lam)).map (leftGridPoint T lam))
  rw [List.length_map, List.length_range'] at h
  exact Nat.add_le_add_right h 1

/-- Every change-point estimate returned by `npid X T s e lam zeta L` lies in `[s, e)`. -/
theorem npid_mem_Ico {X : ℕ → ℝ} {T s e lam : ℕ} {zeta : ℝ}
    {L : MeanDominantNorm (Fin T)} {b : ℕ} (hb : b ∈ npid X T s e lam zeta L) :
    s ≤ b ∧ b < e := by
  by_cases hse : s < e
  · cases hfd : firstDetection X T s e lam zeta L with
    | none =>
      rw [npid_eq_nil_of_none hse hfd] at hb
      simp at hb
    | some p =>
      rcases p with ⟨isR, s', e'⟩
      rcases firstDetection_mem_bounds hse hfd with
        ⟨rfl, hss', hs, he⟩ | ⟨rfl, hee', hs, he⟩
      · have hbd : e - e' < e - s := by omega
        rw [npid_eq_cons_true hse hfd, List.mem_cons] at hb
        rcases hb with rfl | htail
        · have hm := intervalArgmax_mem (X := X) (T := T) (L := L) (hss' ▸ hs)
          omega
        · have hrec := npid_mem_Ico htail
          omega
      · have hbd : s' - s < e - s := by omega
        rw [npid_eq_cons_false hse hfd, List.mem_cons] at hb
        rcases hb with rfl | htail
        · have hm := intervalArgmax_mem (X := X) (T := T) (L := L) (hee' ▸ he)
          omega
        · have hrec := npid_mem_Ico htail
          omega
  · rw [npid_eq_nil_of_not_lt hse] at hb
    simp at hb
termination_by e - s

/-- Number of detected change-points in `[s, e)` is at most `e - s`. -/
theorem npid_length_le (X : ℕ → ℝ) (T s e lam : ℕ) (zeta : ℝ)
    (L : MeanDominantNorm (Fin T)) :
    (npid X T s e lam zeta L).length ≤ e - s := by
  by_cases hse : s < e
  · cases hfd : firstDetection X T s e lam zeta L with
    | none => rw [npid_eq_nil_of_none hse hfd]; simp
    | some p =>
      rcases p with ⟨isR, s', e'⟩
      rcases firstDetection_mem_bounds hse hfd with
        ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
      · have hbd : e - e' < e - s := by omega
        have ih := npid_length_le X T e' e lam zeta L
        rw [npid_eq_cons_true hse hfd, List.length_cons]
        omega
      · have hbd : s' - s < e - s := by omega
        have ih := npid_length_le X T s s' lam zeta L
        rw [npid_eq_cons_false hse hfd, List.length_cons]
        omega
  · rw [npid_eq_nil_of_not_lt hse]; simp
termination_by e - s

/-- `npid X T s e lam zeta L` contains no duplicate estimates. -/
theorem npid_nodup (X : ℕ → ℝ) (T s e lam : ℕ) (zeta : ℝ)
    (L : MeanDominantNorm (Fin T)) :
    (npid X T s e lam zeta L).Nodup := by
  by_cases hse : s < e
  · cases hfd : firstDetection X T s e lam zeta L with
    | none => rw [npid_eq_nil_of_none hse hfd]; simp
    | some p =>
      rcases p with ⟨isR, s', e'⟩
      rcases firstDetection_mem_bounds hse hfd with
        ⟨rfl, hss', hs, he⟩ | ⟨rfl, hee', hs, he⟩
      · have hbd : e - e' < e - s := by omega
        have ih := npid_nodup X T e' e lam zeta L
        rw [npid_eq_cons_true hse hfd]
        refine List.nodup_cons.mpr ⟨?_, ih⟩
        intro hcon
        have hhead := intervalArgmax_mem (X := X) (T := T) (L := L) (hss' ▸ hs)
        have htail := npid_mem_Ico hcon
        omega
      · have hbd : s' - s < e - s := by omega
        have ih := npid_nodup X T s s' lam zeta L
        rw [npid_eq_cons_false hse hfd]
        refine List.nodup_cons.mpr ⟨?_, ih⟩
        intro hcon
        have hhead := intervalArgmax_mem (X := X) (T := T) (L := L) (hee' ▸ he)
        have htail := npid_mem_Ico hcon
        omega
  · rw [npid_eq_nil_of_not_lt hse]; simp
termination_by e - s

/-- `npidSorted X T lam zeta L` is strictly increasing. -/
theorem npidSorted_pairwise_lt (X : ℕ → ℝ) (T lam : ℕ) (zeta : ℝ)
    (L : MeanDominantNorm (Fin T)) :
    List.Pairwise (· < ·) (npidSorted X T lam zeta L) := by
  have hle : List.Pairwise (· ≤ ·) (npidSorted X T lam zeta L) := by
    simpa only [npidSorted_def, decide_eq_true_eq] using
      List.pairwise_mergeSort' (r := (· ≤ ·)) (npid X T 1 T lam zeta L)
  have hnd : (npidSorted X T lam zeta L).Nodup := by
    rw [npidSorted_def]
    exact List.nodup_mergeSort.mpr (npid_nodup X T 1 T lam zeta L)
  exact ((hle.and hnd).imp fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne)

end NpidStructuralBounds

/-! ### 3. Population CUSUM on Homogeneous and Single-CP Segments -/

section PopulationCusum

/-- Normalized contrast kernel `\rho(r^*, b^*)` (Supplement §S3 Eq. (S8), `main_arxiv.tex:1395`). -/
@[expose] def rho (rStar bStar : ℝ) : ℝ :=
  if bStar ≤ rStar then (1 - rStar) * √bStar / √(1 - bStar)
  else rStar * √(1 - bStar) / √bStar

/-- Definitional expansion of `rho rStar bStar`. -/
theorem rho_def (rStar bStar : ℝ) :
    rho rStar bStar =
      if bStar ≤ rStar then (1 - rStar) * √bStar / √(1 - bStar)
      else rStar * √(1 - bStar) / √bStar := rfl

/-- Evaluation at the true change-point ratio: `\rho(r^*, r^*) = \sqrt{r^*(1 - r^*)}`. -/
theorem rho_self {rStar : ℝ} (hr0 : 0 ≤ rStar) (hr1 : rStar ≤ 1) :
    rho rStar rStar = √(rStar * (1 - rStar)) := by
  rw [rho_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  by_cases h1 : rStar = 1
  · subst h1; simp
  · have hpos : 0 < 1 - rStar := sub_pos.mpr (lt_of_le_of_ne hr1 h1)
    have hsq : 0 < √(1 - rStar) := Real.sqrt_pos.mpr hpos
    rw [Real.sqrt_mul hr0, div_eq_iff hsq.ne', mul_assoc, Real.mul_self_sqrt hpos.le, mul_comm]

/-- Nonnegativity of `rho rStar bStar` when `0 ≤ rStar ≤ 1`. -/
theorem rho_nonneg {rStar : ℝ} (hr0 : 0 ≤ rStar) (hr1 : rStar ≤ 1) (bStar : ℝ) :
    0 ≤ rho rStar bStar := by
  rw [rho_def]
  split_ifs
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · exact div_nonneg (mul_nonneg hr0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- Reflection symmetry `rho (1 - rStar) (1 - bStar) = rho rStar bStar` for `0 ≤ rStar ≤ 1`. -/
theorem rho_one_sub {rStar bStar : ℝ} (hr0 : 0 ≤ rStar) (hr1 : rStar ≤ 1) :
    rho (1 - rStar) (1 - bStar) = rho rStar bStar := by
  rcases lt_trichotomy bStar rStar with hlt | rfl | hgt
  · have h1 : ¬ (1 - bStar ≤ 1 - rStar) := by linarith
    rw [rho_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1, rho_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    simp only [sub_sub_cancel]
  · rw [rho_self (sub_nonneg.mpr hr1) (sub_le_self 1 hr0), rho_self hr0 hr1]
    simp only [sub_sub_cancel, mul_comm]
  · have h1 : 1 - bStar ≤ 1 - rStar := by linarith
    rw [rho_def, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, rho_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    simp only [sub_sub_cancel]

/-- Peak bound `rho rStar bStar ≤ rho rStar rStar` for `0 ≤ rStar ≤ 1`. -/
theorem rho_le_self {rStar : ℝ} (hr0 : 0 ≤ rStar) (hr1 : rStar ≤ 1) (bStar : ℝ) :
    rho rStar bStar ≤ rho rStar rStar := by
  rw [rho_self hr0 hr1, rho_def]
  split_ifs with hle
  · by_cases hb0 : bStar ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos hb0, mul_zero, zero_div]
      exact Real.sqrt_nonneg _
    · have hb_pos : 0 < bStar := lt_of_not_ge hb0
      by_cases hr_eq : rStar = 1
      · subst hr_eq; simp
      · have h1r : 0 < 1 - rStar := sub_pos.mpr (lt_of_le_of_ne hr1 hr_eq)
        have h1b : 0 < 1 - bStar := by linarith
        have hsq : 0 < √(1 - bStar) := Real.sqrt_pos.mpr h1b
        rw [div_le_iff₀ hsq]
        have hmul : ((1 - rStar) * √bStar) ^ 2 ≤
            (√(rStar * (1 - rStar)) * √(1 - bStar)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hb_pos.le,
            Real.sq_sqrt (mul_nonneg hr0 h1r.le), Real.sq_sqrt h1b.le]
          nlinarith [hle]
        exact le_of_sq_le_sq hmul (mul_nonneg (Real.sqrt_nonneg _) hsq.le)
  · have hlt : rStar < bStar := lt_of_not_ge hle
    by_cases hb1 : 1 ≤ bStar
    · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hb1), mul_zero, zero_div]
      exact Real.sqrt_nonneg _
    · have hb_lt : bStar < 1 := lt_of_not_ge hb1
      have h1b : 0 < 1 - bStar := sub_pos.mpr hb_lt
      have hb_pos : 0 < bStar := hr0.trans_lt hlt
      have hsq : 0 < √bStar := Real.sqrt_pos.mpr hb_pos
      rw [div_le_iff₀ hsq]
      have hmul : (rStar * √(1 - bStar)) ^ 2 ≤ (√(rStar * (1 - rStar)) * √bStar) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h1b.le,
          Real.sq_sqrt (mul_nonneg hr0 (sub_nonneg.mpr hr1)), Real.sq_sqrt hb_pos.le]
        nlinarith [hlt]
      exact le_of_sq_le_sq hmul (mul_nonneg (Real.sqrt_nonneg _) hsq.le)

private lemma lemma_rho_relation_real {rStar bStar : ℝ}
    (hr0 : 0 < rStar) (hr1 : rStar < 1) (hb0 : 0 ≤ bStar) (hb1 : bStar ≤ 1) :
    (min (√rStar) (√(1 - rStar)) / 2) * |bStar - rStar| ≤
      rho rStar rStar - rho rStar bStar := by
  have h1r : 0 < 1 - rStar := sub_pos.mpr hr1
  rw [rho_self hr0.le hr1.le, rho_def]
  split_ifs with hle
  · have h1b : 0 < 1 - bStar := by linarith
    have hsqrt_le : √(1 - rStar) ≤ √(1 - bStar) := Real.sqrt_le_sqrt (by linarith)
    have hsqrt_pos : 0 < √(1 - rStar) := Real.sqrt_pos.mpr h1r
    have hrho_le : (1 - rStar) * √bStar / √(1 - bStar) ≤ √(1 - rStar) * √bStar := by
      calc (1 - rStar) * √bStar / √(1 - bStar)
          ≤ (1 - rStar) * √bStar / √(1 - rStar) :=
            div_le_div_of_nonneg_left (mul_nonneg h1r.le (Real.sqrt_nonneg _)) hsqrt_pos hsqrt_le
        _ = √(1 - rStar) * √bStar := by
            rw [div_eq_iff hsqrt_pos.ne', mul_comm (√(1 - rStar)) (√bStar), mul_assoc,
              Real.mul_self_sqrt h1r.le, mul_comm]
    have hdiff : √(rStar * (1 - rStar)) - (1 - rStar) * √bStar / √(1 - bStar) ≥
        √(1 - rStar) * (√rStar - √bStar) := by
      rw [Real.sqrt_mul hr0.le, mul_comm (√rStar) (√(1 - rStar))]
      linarith
    have hsum_le : √rStar + √bStar ≤ 2 := by
      have h1 : √rStar ≤ 1 := Real.sqrt_le_one.mpr hr1.le
      have h2 : √bStar ≤ 1 := Real.sqrt_le_one.mpr hb1
      linarith
    have hrat : (rStar - bStar) / 2 ≤ √rStar - √bStar := by
      have hid : (√rStar - √bStar) * (√rStar + √bStar) = rStar - bStar := by
        calc (√rStar - √bStar) * (√rStar + √bStar)
            = √rStar * √rStar - √bStar * √bStar := by ring
          _ = rStar - bStar := by rw [Real.mul_self_sqrt hr0.le, Real.mul_self_sqrt hb0]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc rStar - bStar = (√rStar - √bStar) * (√rStar + √bStar) := hid.symm
        _ ≤ (√rStar - √bStar) * 2 :=
            mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr (Real.sqrt_le_sqrt hle))
    have habs : |bStar - rStar| = rStar - bStar := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs]
    calc (min (√rStar) (√(1 - rStar)) / 2) * (rStar - bStar)
        ≤ (√(1 - rStar) / 2) * (rStar - bStar) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (by linarith)
      _ = √(1 - rStar) * ((rStar - bStar) / 2) := by ring
      _ ≤ √(1 - rStar) * (√rStar - √bStar) := mul_le_mul_of_nonneg_left hrat hsqrt_pos.le
      _ ≤ √(rStar * (1 - rStar)) - (1 - rStar) * √bStar / √(1 - bStar) := hdiff
  · have hlt : rStar < bStar := lt_of_not_ge hle
    have hsqrt_le : √rStar ≤ √bStar := Real.sqrt_le_sqrt hlt.le
    have hsqrt_pos : 0 < √rStar := Real.sqrt_pos.mpr hr0
    have hrho_le : rStar * √(1 - bStar) / √bStar ≤ √rStar * √(1 - bStar) := by
      calc rStar * √(1 - bStar) / √bStar
          ≤ rStar * √(1 - bStar) / √rStar :=
            div_le_div_of_nonneg_left (mul_nonneg hr0.le (Real.sqrt_nonneg _)) hsqrt_pos hsqrt_le
        _ = √rStar * √(1 - bStar) := by
            rw [div_eq_iff hsqrt_pos.ne', mul_comm (√rStar) (√(1 - bStar)), mul_assoc,
              Real.mul_self_sqrt hr0.le, mul_comm]
    have hdiff : √(rStar * (1 - rStar)) - rStar * √(1 - bStar) / √bStar ≥
        √rStar * (√(1 - rStar) - √(1 - bStar)) := by
      rw [Real.sqrt_mul hr0.le]
      linarith
    have hsum_le : √(1 - rStar) + √(1 - bStar) ≤ 2 := by
      have h1 : √(1 - rStar) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h2 : √(1 - bStar) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      linarith
    have hrat : (bStar - rStar) / 2 ≤ √(1 - rStar) - √(1 - bStar) := by
      have hid : (√(1 - rStar) - √(1 - bStar)) * (√(1 - rStar) + √(1 - bStar)) =
          bStar - rStar := by
        calc (√(1 - rStar) - √(1 - bStar)) * (√(1 - rStar) + √(1 - bStar))
            = √(1 - rStar) * √(1 - rStar) - √(1 - bStar) * √(1 - bStar) := by ring
          _ = (1 - rStar) - (1 - bStar) := by
              rw [Real.mul_self_sqrt h1r.le, Real.mul_self_sqrt (sub_nonneg.mpr hb1)]
          _ = bStar - rStar := by ring
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc bStar - rStar =
            (√(1 - rStar) - √(1 - bStar)) * (√(1 - rStar) + √(1 - bStar)) := hid.symm
        _ ≤ (√(1 - rStar) - √(1 - bStar)) * 2 :=
            mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
    have habs : |bStar - rStar| = bStar - rStar := abs_of_nonneg (by linarith)
    rw [habs]
    calc (min (√rStar) (√(1 - rStar)) / 2) * (bStar - rStar)
        ≤ (√rStar / 2) * (bStar - rStar) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by linarith)
      _ = √rStar * ((bStar - rStar) / 2) := by ring
      _ ≤ √rStar * (√(1 - rStar) - √(1 - bStar)) := mul_le_mul_of_nonneg_left hrat hsqrt_pos.le
      _ ≤ √(rStar * (1 - rStar)) - rStar * √(1 - bStar) / √bStar := hdiff

/-- Lemma 3: linear-in-distance drop of `\rho(r^*, \cdot)` away
from the true change-point ratio `r^*`. -/
theorem lemma_rho_relation {s r_j e : ℕ} (hsr : s ≤ r_j) (hre : r_j < e) :
    let rStar : ℝ := ((r_j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ)
    let C : ℝ := min (√rStar) (√(1 - rStar)) / 2
    0 < C ∧ ∀ b, s ≤ b → b < e →
      let bStar : ℝ := ((b - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ)
      C * |bStar - rStar| ≤ rho rStar rStar - rho rStar bStar := by
  intro rStar C
  have hl : (0 : ℝ) < ((e - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_r : (0 : ℝ) < ((r_j - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_lt : ((r_j - s + 1 : ℕ) : ℝ) < ((e - s + 1 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (by omega)
  have hr0 : 0 < rStar := div_pos hnum_r hl
  have hr1 : rStar < 1 := (div_lt_one hl).mpr hnum_lt
  refine ⟨?_, ?_⟩
  · exact div_pos (lt_min (Real.sqrt_pos.mpr hr0) (Real.sqrt_pos.mpr (sub_pos.mpr hr1)))
      (by norm_num)
  · intro b hsb hbe bStar
    have hb0 : 0 ≤ bStar := div_nonneg (Nat.cast_nonneg _) hl.le
    have hb1 : bStar ≤ 1 := (div_le_one hl).mpr (Nat.cast_le.mpr (by omega))
    exact lemma_rho_relation_real hr0 hr1 hb0 hb1

/-- Predicate that `[s, e]` isolates the `j`-th change-point `r j`
(`r_{j-1} + 1 ≤ s ≤ r_j < e ≤ r_{j+1}`). -/
@[expose] def IsSingleCpInterval (r : ℕ → ℕ) (j s e : ℕ) : Prop :=
  r (j - 1) + 1 ≤ s ∧ s ≤ r j ∧ r j < e ∧ e ≤ r (j + 1)

/-- Unfolding equivalence for `IsSingleCpInterval`. -/
theorem isSingleCpInterval_iff (r : ℕ → ℕ) (j s e : ℕ) :
    IsSingleCpInterval r j s e ↔ r (j - 1) + 1 ≤ s ∧ s ≤ r j ∧ r j < e ∧ e ≤ r (j + 1) :=
  Iff.rfl

/-- Population CUSUM vanishes on any homogeneous interval `[s, e]` inside segment `k`. -/
theorem popCusum_eq_zero_of_same_segment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hP : IsPiecewiseLaw P X T N r segDist) {k s b e : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) (hrs : r (k - 1) + 1 ≤ s) (hsb : s ≤ b)
    (hbe : b < e) (her : e ≤ r k) (u : ℝ) :
    popCusum (fun t ↦ P.map (X t)) s b e u = 0 := by
  refine popCusum_eq_zero_of_const hsb hbe (μ := segDist k) (fun t ht ↦ ?_) u
  rw [Finset.mem_Icc] at ht
  exact hP.2.2.2.2.2 k hk1 hk2 t (hrs.trans ht.1) (ht.2.trans her)

/-- Aggregated population CUSUM norm vanishes on any homogeneous interval `[s, e]`. -/
theorem L_popAggVec_eq_zero_of_same_segment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hP : IsPiecewiseLaw P X T N r segDist) {k s b e : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) (hrs : r (k - 1) + 1 ≤ s) (hsb : s ≤ b)
    (hbe : b < e) (her : e ≤ r k) (L : MeanDominantNorm (Fin T)) (ω : Ω) :
    L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e) = 0 := by
  have hzero : popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e = 0 := by
    ext i
    exact popCusum_eq_zero_of_same_segment hP hk1 hk2 hrs hsb hbe her (X (i.val + 1) ω)
  rw [hzero, L.map_zero]

private lemma popCusum_two_laws {F : ℕ → Measure ℝ} {μ₀ μ₁ : Measure ℝ}
    {s r_j e b : ℕ} (hsr : s ≤ r_j) (hre : r_j < e) (hsb : s ≤ b) (hbe : b < e)
    (hL : ∀ t ∈ Finset.Icc s r_j, F t = μ₀)
    (hR : ∀ t ∈ Finset.Icc (r_j + 1) e, F t = μ₁) (u : ℝ) :
    popCusum F s b e u =
      -(√((e - s + 1 : ℕ) : ℝ) *
        rho (((r_j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ))
          (((b - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ))) *
        (cdf μ₁ u - cdf μ₀ u) := by
  set nL : ℝ := ((r_j - s + 1 : ℕ) : ℝ)
  set nR : ℝ := ((e - r_j : ℕ) : ℝ)
  set mL : ℝ := ((b - s + 1 : ℕ) : ℝ)
  set mR : ℝ := ((e - b : ℕ) : ℝ)
  set l : ℝ := ((e - s + 1 : ℕ) : ℝ)
  have hnL : 0 < nL := Nat.cast_pos.mpr (by omega)
  have hnR : 0 < nR := Nat.cast_pos.mpr (by omega)
  have hmL : 0 < mL := Nat.cast_pos.mpr (by omega)
  have hmR : 0 < mR := Nat.cast_pos.mpr (by omega)
  have hl : 0 < l := Nat.cast_pos.mpr (by omega)
  have hl_n : l = nL + nR := by
    dsimp only [l, nL, nR]
    exact_mod_cast (show e - s + 1 = (r_j - s + 1) + (e - r_j) by omega)
  have hl_m : l = mL + mR := by
    dsimp only [l, mL, mR]
    exact_mod_cast (show e - s + 1 = (b - s + 1) + (e - b) by omega)
  have hbal := cusum_weights_balanced (s := s) hbe
  change mL * √(mR / (mL * l)) = mR * √(mL / (mR * l)) at hbal
  rw [popCusum_def, rho_def]
  have hr_eq : 1 - nL / l = nR / l := by rw [hl_n]; field_simp [hl.ne']; ring
  have hb_eq : 1 - mL / l = mR / l := by rw [hl_m]; field_simp [hl.ne']; ring
  by_cases hbr : b ≤ r_j
  · have hle : mL / l ≤ nL / l := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) hl.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hr_eq, hb_eq]
    have hsumL : ∑ t ∈ Finset.Icc s b, cdf (F t) u = mL * cdf μ₀ u := by
      have heq : ∑ t ∈ Finset.Icc s b, cdf (F t) u = ∑ _ ∈ Finset.Icc s b, cdf μ₀ u :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [hL t (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2.trans hbr⟩)]
      rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show b + 1 - s = b - s + 1 by omega]
    have hsplit : Finset.Icc (b + 1) e = Finset.Icc (b + 1) r_j ∪ Finset.Icc (r_j + 1) e := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (b + 1) r_j) (Finset.Icc (r_j + 1) e) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
    have hsumR : ∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u =
        (nL - mL) * cdf μ₀ u + nR * cdf μ₁ u := by
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : ∑ t ∈ Finset.Icc (b + 1) r_j, cdf (F t) u = (nL - mL) * cdf μ₀ u := by
        have heq : ∑ t ∈ Finset.Icc (b + 1) r_j, cdf (F t) u =
            ∑ _ ∈ Finset.Icc (b + 1) r_j, cdf μ₀ u :=
          Finset.sum_congr rfl fun t ht ↦ by
            rw [hL t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.1 ht).1; omega,
              (Finset.mem_Icc.1 ht).2⟩)]
        rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : ((r_j + 1 - (b + 1) : ℕ) : ℝ) = nL - mL := by
          have : ((r_j + 1 - (b + 1) : ℕ) : ℝ) + mL = nL := by
            dsimp only [mL, nL]
            exact_mod_cast (show r_j + 1 - (b + 1) + (b - s + 1) = r_j - s + 1 by omega)
          linarith
        rw [hcard]
      have h2 : ∑ t ∈ Finset.Icc (r_j + 1) e, cdf (F t) u = nR * cdf μ₁ u := by
        have heq : ∑ t ∈ Finset.Icc (r_j + 1) e, cdf (F t) u =
            ∑ _ ∈ Finset.Icc (r_j + 1) e, cdf μ₁ u :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hR t ht]
        rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
          show e + 1 - (r_j + 1) = e - r_j by omega]
      rw [h1, h2]
    rw [hsumL, hsumR]
    have hcoeff : √l * ((nR / l) * √(mL / l) / √(mR / l)) =
        nR * √(mL / (mR * l)) := by
      rw [Real.sqrt_div hmL.le, Real.sqrt_div hmR.le, Real.sqrt_div hmL.le,
        Real.sqrt_mul hmR.le]
      field_simp [hl.ne', hmL.ne', hmR.ne', (Real.sqrt_pos.mpr hl).ne',
        (Real.sqrt_pos.mpr hmR).ne']
      rw [Real.sq_sqrt hl.le]
    change √(mR / (mL * l)) * (mL * cdf μ₀ u) -
        √(mL / (mR * l)) * ((nL - mL) * cdf μ₀ u + nR * cdf μ₁ u) =
      -(√l * (nR / l * √(mL / l) / √(mR / l))) * (cdf μ₁ u - cdf μ₀ u)
    rw [hcoeff]
    have hbal' : √(mR / (mL * l)) * (mL * cdf μ₀ u) =
        √(mL / (mR * l)) * (mR * cdf μ₀ u) := by
      calc √(mR / (mL * l)) * (mL * cdf μ₀ u)
          = (mL * √(mR / (mL * l))) * cdf μ₀ u := by ring
        _ = (mR * √(mL / (mR * l))) * cdf μ₀ u := by rw [hbal]
        _ = √(mL / (mR * l)) * (mR * cdf μ₀ u) := by ring
    rw [hbal']
    have hnR_eq : mR - (nL - mL) = nR := by linarith
    calc √(mL / (mR * l)) * (mR * cdf μ₀ u) -
          √(mL / (mR * l)) * ((nL - mL) * cdf μ₀ u + nR * cdf μ₁ u)
        = √(mL / (mR * l)) * ((mR - (nL - mL)) * cdf μ₀ u - nR * cdf μ₁ u) := by ring
      _ = √(mL / (mR * l)) * (nR * cdf μ₀ u - nR * cdf μ₁ u) := by rw [hnR_eq]
      _ = -(nR * √(mL / (mR * l))) * (cdf μ₁ u - cdf μ₀ u) := by ring
  · have hlt : r_j < b := lt_of_not_ge hbr
    have hnle : ¬ (mL / l ≤ nL / l) := by
      rw [not_le]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle, hb_eq]
    have hsplit : Finset.Icc s b = Finset.Icc s r_j ∪ Finset.Icc (r_j + 1) b := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc s r_j) (Finset.Icc (r_j + 1) b) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
    have hsumL : ∑ t ∈ Finset.Icc s b, cdf (F t) u =
        nL * cdf μ₀ u + (mL - nL) * cdf μ₁ u := by
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : ∑ t ∈ Finset.Icc s r_j, cdf (F t) u = nL * cdf μ₀ u := by
        have heq : ∑ t ∈ Finset.Icc s r_j, cdf (F t) u = ∑ _ ∈ Finset.Icc s r_j, cdf μ₀ u :=
          Finset.sum_congr rfl fun t ht ↦ by rw [hL t ht]
        rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
          show r_j + 1 - s = r_j - s + 1 by omega]
      have h2 : ∑ t ∈ Finset.Icc (r_j + 1) b, cdf (F t) u = (mL - nL) * cdf μ₁ u := by
        have heq : ∑ t ∈ Finset.Icc (r_j + 1) b, cdf (F t) u =
            ∑ _ ∈ Finset.Icc (r_j + 1) b, cdf μ₁ u :=
          Finset.sum_congr rfl fun t ht ↦ by
            rw [hR t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 ht).1,
              (Finset.mem_Icc.1 ht).2.trans hbe.le⟩)]
        rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : ((b + 1 - (r_j + 1) : ℕ) : ℝ) = mL - nL := by
          have : ((b + 1 - (r_j + 1) : ℕ) : ℝ) + nL = mL := by
            dsimp only [mL, nL]
            exact_mod_cast (show b + 1 - (r_j + 1) + (r_j - s + 1) = b - s + 1 by omega)
          linarith
        rw [hcard]
      rw [h1, h2]
    have hsumR : ∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u = mR * cdf μ₁ u := by
      have heq : ∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u =
          ∑ _ ∈ Finset.Icc (b + 1) e, cdf μ₁ u :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [hR t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.1 ht).1; omega,
            (Finset.mem_Icc.1 ht).2⟩)]
      rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show e + 1 - (b + 1) = e - b by omega]
    rw [hsumL, hsumR]
    have hcoeff : √l * ((nL / l) * √(mR / l) / √(mL / l)) =
        nL * √(mR / (mL * l)) := by
      rw [Real.sqrt_div hmR.le, Real.sqrt_div hmL.le, Real.sqrt_div hmR.le,
        Real.sqrt_mul hmL.le]
      field_simp [hl.ne', hmL.ne', hmR.ne', (Real.sqrt_pos.mpr hl).ne',
        (Real.sqrt_pos.mpr hmL).ne']
      rw [Real.sq_sqrt hl.le]
    change √(mR / (mL * l)) * (nL * cdf μ₀ u + (mL - nL) * cdf μ₁ u) -
        √(mL / (mR * l)) * (mR * cdf μ₁ u) =
      -(√l * (nL / l * √(mR / l) / √(mL / l))) * (cdf μ₁ u - cdf μ₀ u)
    rw [hcoeff]
    have hbal' : √(mL / (mR * l)) * (mR * cdf μ₁ u) =
        √(mR / (mL * l)) * (mL * cdf μ₁ u) := by
      calc √(mL / (mR * l)) * (mR * cdf μ₁ u)
          = (mR * √(mL / (mR * l))) * cdf μ₁ u := by ring
        _ = (mL * √(mR / (mL * l))) * cdf μ₁ u := by rw [← hbal]
        _ = √(mR / (mL * l)) * (mL * cdf μ₁ u) := by ring
    rw [hbal']
    ring

/-- Population CUSUM on a single-change-point interval (Supplement §S3 Eqs. (S7) and (S9),
`main_arxiv.tex:1390, 1400`). -/
theorem popCusum_single_cp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hP : IsPiecewiseLaw P X T N r segDist) {j s b e : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hscp : IsSingleCpInterval r j s e)
    (hsb : s ≤ b) (hbe : b < e) (u : ℝ) :
    popCusum (fun t ↦ P.map (X t)) s b e u =
      -(√((e - s + 1 : ℕ) : ℝ) *
        rho (((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ))
          (((b - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ))) *
        segJump segDist j u := by
  refine popCusum_two_laws hscp.2.1 hscp.2.2.1 hsb hbe ?_ ?_ u
  · intro t ht
    rw [Finset.mem_Icc] at ht
    exact hP.2.2.2.2.2 j hj1 (by omega) t (hscp.1.trans ht.1) ht.2
  · intro t ht
    rw [Finset.mem_Icc] at ht
    exact hP.2.2.2.2.2 (j + 1) (by omega) (by omega) t ht.1 (ht.2.trans hscp.2.2.2)

/-- Aggregated population CUSUM norm on a single-change-point interval. -/
theorem L_popAggVec_single_cp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hP : IsPiecewiseLaw P X T N r segDist) {j s b e : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hscp : IsSingleCpInterval r j s e)
    (hsb : s ≤ b) (hbe : b < e) (L : MeanDominantNorm (Fin T)) (ω : Ω) :
    L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e) =
      √((e - s + 1 : ℕ) : ℝ) *
        rho (((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ))
          (((b - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ)) *
        L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) := by
  set c : ℝ := √((e - s + 1 : ℕ) : ℝ) *
    rho (((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ))
      (((b - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ))
  have hl : (0 : ℝ) < ((e - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr0 : 0 ≤ ((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hl.le
  have hr1 : ((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hl).mpr (Nat.cast_le.mpr (by have := hscp.2.2.1; omega))
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) (rho_nonneg hr0 hr1 _)
  have hvec : popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e =
      (-c) • fun i : Fin T ↦ segJump segDist j (X (i.val + 1) ω) := by
    ext i
    simp only [popAggVec_apply, Pi.smul_apply, smul_eq_mul]
    exact popCusum_single_cp hP hj1 hjN hscp hsb hbe (X (i.val + 1) ω)
  rw [hvec, L.smul (-c), abs_neg, abs_of_nonneg hc]

/-- Aggregated population CUSUM norm evaluated at the true change-point `r j`. -/
theorem L_popAggVec_single_cp_at_rj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hP : IsPiecewiseLaw P X T N r segDist) {j s e : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hscp : IsSingleCpInterval r j s e)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) :
    L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e) =
      √(((r j - s + 1 : ℕ) : ℝ) * ((e - r j : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ)) *
        L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) := by
  rw [L_popAggVec_single_cp hP hj1 hjN hscp hscp.2.1 hscp.2.2.1 L ω]
  congr 1
  have hl : (0 : ℝ) < ((e - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hscp.2.1; omega)
  have hr0 : 0 ≤ ((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hl.le
  have hr1 : ((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hl).mpr (Nat.cast_le.mpr (by have := hscp.2.2.1; omega))
  rw [rho_self hr0 hr1]
  have h1r : 1 - ((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) =
      ((e - r j : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) := by
    have hsum : ((r j - s + 1 : ℕ) : ℝ) + ((e - r j : ℕ) : ℝ) =
        ((e - s + 1 : ℕ) : ℝ) := by
      have := hscp.2.1
      have := hscp.2.2.1
      exact_mod_cast (show r j - s + 1 + (e - r j) = e - s + 1 by omega)
    rw [← hsum]
    field_simp [show ((r j - s + 1 : ℕ) : ℝ) + ((e - r j : ℕ) : ℝ) ≠ 0 by linarith]
    ring
  rw [h1r, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp [hl.ne']

/-- Uniform upper bound `L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) ≤ 1`. -/
theorem L_segJump_le_one {T : ℕ} (L : MeanDominantNorm (Fin T)) {Ω : Type*}
    (X : ℕ → Ω → ℝ) (segDist : ℕ → Measure ℝ) (j : ℕ) (ω : Ω)
    (h1 : IsProbabilityMeasure (segDist j))
    (h2 : IsProbabilityMeasure (segDist (j + 1))) :
    L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) ≤ 1 := by
  refine L.le_of_forall_abs_le zero_le_one fun i ↦ ?_
  have _ : IsProbabilityMeasure (segDist j) := h1
  have _ : IsProbabilityMeasure (segDist (j + 1)) := h2
  have ha0 : 0 ≤ cdf (segDist (j + 1)) (X (i.val + 1) ω) := cdf_nonneg _ _
  have ha1 : cdf (segDist (j + 1)) (X (i.val + 1) ω) ≤ 1 := cdf_le_one _ _
  have hb0 : 0 ≤ cdf (segDist j) (X (i.val + 1) ω) := cdf_nonneg _ _
  have hb1 : cdf (segDist j) (X (i.val + 1) ω) ≤ 1 := cdf_le_one _ _
  rw [segJump_def, abs_le]
  constructor <;> linarith

/-- Elementary harmonic-minimum bound `min a b / 2 ≤ a * b / (a + b)` for `0 < a, b`. -/
theorem min_div_two_le_mul_div_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b / 2 ≤ a * b / (a + b) := by
  have hab : 0 < a + b := add_pos ha hb
  rw [div_le_div_iff₀ (by norm_num) hab]
  rcases le_total a b with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

end PopulationCusum

end Papers.arxiv_2504_21379

end
