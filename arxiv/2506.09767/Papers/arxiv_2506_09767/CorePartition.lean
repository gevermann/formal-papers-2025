module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_09767.CycleNeighbors
import Papers.arxiv_2506_09767.CyclePaths
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Bounded Core, BFS Layer Partition, and Black-Forest Weight Accounting

Formalizes under standard Lean axioms the initial discharging setup for `C_{2ℓ}`-saturated graphs
(`14 ≤ ℓ`): low-degree metric balls, maximal disjoint-ball core construction covering all
degree-two `(2ℓ - 4)`-paths, uniform `O(1)` size bound on the core via the Bondy–Simonovits
even-cycle extremal theorem, distance-layer partition `M, A, B, D_0, D_1, ..., D_{ℓ - 2}`,
designated black parent forest and gray half-edges, and the exact edge-weight identity on `D`.

## Main declarations

* `Papers.arxiv_2506_09767.degCutoff`, `Papers.arxiv_2506_09767.alphaVal`,
  `Papers.arxiv_2506_09767.ballFinset`, `Papers.arxiv_2506_09767.IsLowDegBallCenter`:
  threshold parameters and guarded metric balls in finite simple graphs.
* `Papers.arxiv_2506_09767.CoreSetup`, `Papers.arxiv_2506_09767.exists_coreSetup`:
  maximal disjoint `(ℓ - 1)`-ball core covering every degree-two `(2ℓ - 4)`-path.
* `Papers.arxiv_2506_09767.exists_card_core_le`: uniform upper bound on `cs.core.card`
  depending only on `ℓ` in `C_{2ℓ}`-saturated graphs (`14 ≤ ℓ`).
* `Papers.arxiv_2506_09767.CoreSetup.setA`, `Papers.arxiv_2506_09767.CoreSetup.setB`,
  `Papers.arxiv_2506_09767.CoreSetup.setD0`, `Papers.arxiv_2506_09767.CoreSetup.layerD`,
  `Papers.arxiv_2506_09767.CoreSetup.setD`: distance-layer vertex partition of `G`.
* `Papers.arxiv_2506_09767.CoreSetup.blackParent`,
  `Papers.arxiv_2506_09767.CoreSetup.blackEdges`,
  `Papers.arxiv_2506_09767.CoreSetup.grayEdges`,
  `Papers.arxiv_2506_09767.CoreSetup.grayDeg`, `Papers.arxiv_2506_09767.epsVal`:
  black forest edges, gray half-edge degrees, and pendant-indicator parameter.
* `Papers.arxiv_2506_09767.CoreSetup.subtreeVerts`,
  `Papers.arxiv_2506_09767.CoreSetup.treeChildren`,
  `Papers.arxiv_2506_09767.CoreSetup.subtreeGray`,
  `Papers.arxiv_2506_09767.CoreSetup.vertexWeight`,
  `Papers.arxiv_2506_09767.CoreSetup.treeBeta`,
  `Papers.arxiv_2506_09767.CoreSetup.sum_vertexWeight_setD`: rooted black subtrees `T_v`,
  weight and overweight functions, recursion formulas, and double-counted gray-weight sum.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2 (lines 515–534): `degCutoff`, `alphaVal`, `ballFinset`, `IsLowDegBallCenter`,
  `CoreSetup`, `exists_coreSetup`.
* Section 4.2 (`\label{M2k}`, lines 536–545): `ballFinset_card_le_pow`, `exists_card_core_le`.
* Section 4.2 (lines 548–600, `\eqref{grelation}`, `\eqref{defwt}`, `\eqref{defbeta}`):
  `CoreSetup.setA`..`CoreSetup.setD`, `CoreSetup.blackParent`, `CoreSetup.subtreeGray_eq`,
  `CoreSetup.vertexWeight`, `CoreSetup.treeBeta`, `CoreSetup.sum_vertexWeight_setD`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

/-! ### 1. Parameters, Guarded Metric Balls, and Core Construction -/

/-- Degree cutoff `c = 6ℓ - 5` separating low-degree balls from high-degree vertices. -/
def degCutoff (ℓ : ℕ) : ℕ := 6 * ℓ - 5

theorem degCutoff_def : degCutoff = fun ℓ ↦ 6 * ℓ - 5 := by rfl

@[simp, grind =] theorem degCutoff_apply (ℓ : ℕ) : degCutoff ℓ = 6 * ℓ - 5 := by rfl

/-- Target excess edge-weight unit `α = 1 / (2ℓ - 4)`. -/
noncomputable def alphaVal (ℓ : ℕ) : ℝ := 1 / (2 * (ℓ : ℝ) - 4)

theorem alphaVal_def : alphaVal = fun ℓ : ℕ ↦ 1 / (2 * (ℓ : ℝ) - 4) := by rfl

@[simp, grind =] theorem alphaVal_apply (ℓ : ℕ) : alphaVal ℓ = 1 / (2 * (ℓ : ℝ) - 4) := by rfl

theorem alphaVal_pos {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : 0 < alphaVal ℓ := by
  rw [alphaVal_apply]; have hcast : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  exact div_pos one_pos (by linarith)

theorem sub_two_mul_alphaVal {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ((ℓ - 2 : ℕ) : ℝ) * alphaVal ℓ = 1 / 2 := by
  rw [alphaVal_apply, Nat.cast_sub (by omega)]
  have hcast : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hne : (2 : ℝ) * (ℓ : ℝ) - 4 ≠ 0 := by linarith
  rw [mul_one_div, div_eq_div_iff hne two_ne_zero]; ring

/-- Guarded closed metric ball `{x : V | G.Reachable v x ∧ G.dist v x ≤ r}` around `v`. -/
noncomputable def ballFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (v : V) :
    Finset V := by
  classical exact Finset.univ.filter fun x ↦ G.Reachable v x ∧ G.dist v x ≤ r

@[simp, grind =]
theorem mem_ballFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {v x : V} :
    x ∈ ballFinset G r v ↔ G.Reachable v x ∧ G.dist v x ≤ r := by
  classical simp [ballFinset]

theorem mem_ballFinset_iff_exists_walk {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {v x : V} : x ∈ ballFinset G r v ↔ ∃ p : G.Walk v x, p.length ≤ r := by
  rw [mem_ballFinset]
  refine ⟨fun ⟨hreach, hdist⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨p.reachable, (G.dist_le p).trans hp⟩⟩
  obtain ⟨p, _, hp⟩ := hreach.exists_path_of_dist; exact ⟨p, by omega⟩

theorem self_mem_ballFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (v : V) :
    v ∈ ballFinset G r v := mem_ballFinset_iff_exists_walk.mpr ⟨Walk.nil, Nat.zero_le r⟩

theorem ballFinset_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (v : V) : ballFinset G r₁ v ⊆ ballFinset G r₂ v := fun _ hx ↦ by
  rw [mem_ballFinset] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩

theorem mem_ballFinset_succ_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {v x y : V} (hx : x ∈ ballFinset G r v) (hy : G.Adj x y) :
    y ∈ ballFinset G (r + 1) v := by
  obtain ⟨p, hp⟩ := mem_ballFinset_iff_exists_walk.mp hx
  exact mem_ballFinset_iff_exists_walk.mpr ⟨p.concat hy, by rw [Walk.length_concat]; omega⟩

/-- A vertex `v` is a low-degree ball center when every vertex within distance `ℓ - 2` of `v`
has degree strictly less than `degCutoff ℓ`. -/
def IsLowDegBallCenter (ℓ : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Prop :=
  ∀ x ∈ ballFinset G (ℓ - 2) v, G.degree x < degCutoff ℓ

theorem isLowDegBallCenter_def (ℓ : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    IsLowDegBallCenter ℓ G v = (∀ x ∈ ballFinset G (ℓ - 2) v, G.degree x < degCutoff ℓ) := by rfl

@[simp, grind =]
theorem isLowDegBallCenter_iff {ℓ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} :
    IsLowDegBallCenter ℓ G v ↔ ∀ x ∈ ballFinset G (ℓ - 2) v, G.degree x < degCutoff ℓ := by rfl

private lemma getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  exact hp.support_nodup.getElem_inj_iff.mp heq

private lemma ball_mem_of_deg_two_path {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ u : V} (p : G.Walk u₀ u) (hp : p.IsPath)
    (hplen : p.length = 2 * ℓ - 4) (hpdeg : ∀ z ∈ p.support, G.degree z = 2) :
    IsLowDegBallCenter ℓ G (p.getVert (ℓ - 2)) ∧
      (∀ z ∈ p.support, z ∈ ballFinset G (ℓ - 1) (p.getVert (ℓ - 2))) ∧
      (∀ x ∈ ballFinset G (ℓ - 1) (p.getVert (ℓ - 2)),
        x ∈ p.support ∨ G.Adj u₀ x ∨ G.Adj u x) := by
  classical
  let m := p.getVert (ℓ - 2)
  have hm_mem : m ∈ p.support := p.getVert_mem_support (ℓ - 2)
  let A : G.Walk u₀ m := p.takeUntil m hm_mem; let B : G.Walk m u := p.dropUntil m hm_mem
  have hAB : A.append B = p := p.take_spec hm_mem
  have hAP : A.IsPath := (hAB ▸ hp).of_append_left
  have hBP : B.IsPath := (hAB ▸ hp).of_append_right
  have hAlen : A.length = ℓ - 2 :=
    getVert_inj_of_isPath hp (p.length_takeUntil_le_length hm_mem) (by omega)
      (p.getVert_length_takeUntil hm_mem)
  have hBlen : B.length = ℓ - 2 := by
    have := congrArg Walk.length hAB; rw [Walk.length_append, hAlen, hplen] at this; omega
  have hdisjAB : A.support.Disjoint B.support.tail :=
    ((Walk.isPath_append A B).mp (hAB ▸ hp)).2.2
  have hAnil : ¬A.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hBnil : ¬B.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hArev_nil : ¬A.reverse.Nil := by simpa using hAnil
  have hsnd_ne : A.reverse.snd ≠ B.snd := fun heq ↦ by
    have h1 : A.penultimate ∈ A.support := A.getVert_mem_support (A.length - 1)
    have h2 : B.snd ∈ B.support.tail := B.getVert_mem_tail_support hBnil one_ne_zero
    have hpen_eq : A.penultimate = B.snd := by simpa using heq
    rw [hpen_eq] at h1; exact hdisjAB h1 h2
  have hm_iff := adj_iff_of_degree_eq_two (hpdeg m hm_mem)
    (A.reverse.adj_snd hArev_nil) (B.adj_snd hBnil) hsnd_ne
  have hA_sub : ∀ z ∈ A.support, z ∈ p.support := p.support_takeUntil_subset_support hm_mem
  have hB_sub : ∀ z ∈ B.support, z ∈ p.support := p.support_dropUntil_subset_support hm_mem
  have hbranch : ∀ {endv : V} (C : G.Walk m endv), C.IsPath → ¬C.Nil → C.length = ℓ - 2 →
      (∀ z ∈ C.support, z ∈ p.support) → ∀ {x : V} (Q : G.Walk m x), Q.IsPath → ¬Q.Nil →
      Q.snd = C.snd → (Q.length ≤ ℓ - 2 → x ∈ p.support) ∧
        (Q.length ≤ ℓ - 1 → x ∈ p.support ∨ G.Adj endv x) := by
    intro endv C hCP hCnil hClen hCsub x Q hQ hQnil hsnd
    by_cases hxC : ∃ z ∈ C.support, z ≠ endv ∧ x = z
    · obtain ⟨z, hz, _, rfl⟩ := hxC
      exact ⟨fun _ ↦ hCsub x hz, fun _ ↦ Or.inl (hCsub x hz)⟩
    · push Not at hxC
      obtain ⟨R, hR⟩ := deg_two_path_first_step_forced C hCP hCnil
        (fun z hz _ ↦ hpdeg z (hCsub z hz)) Q hQ hQnil hsnd hxC
      have hRlen : Q.length = (ℓ - 2) + R.length := by rw [hR, Walk.length_append, hClen]
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · exact (Walk.length_eq_zero_iff.mp (by omega : R.length = 0)).eq ▸
          hCsub endv C.end_mem_support
      · rcases (by omega : R.length = 0 ∨ R.length = 1) with h0 | h1
        · exact Or.inl ((Walk.length_eq_zero_iff.mp h0).eq ▸ hCsub endv C.end_mem_support)
        · exact Or.inr (R.adj_of_length_eq_one h1)
  have hwalk_bound : ∀ (x : V) (Q : G.Walk m x), Q.IsPath →
      (Q.length ≤ ℓ - 2 → x ∈ p.support) ∧
      (Q.length ≤ ℓ - 1 → x ∈ p.support ∨ G.Adj u₀ x ∨ G.Adj u x) := by
    intro x Q hQ
    by_cases hQnil : Q.Nil
    · have hxm : m = x := hQnil.eq
      exact ⟨fun _ ↦ hxm ▸ hm_mem, fun _ ↦ Or.inl (hxm ▸ hm_mem)⟩
    · rcases (hm_iff Q.snd).mp (Q.adj_snd hQnil) with hsndA | hsndB
      · obtain ⟨h1, h2⟩ := hbranch A.reverse hAP.reverse hArev_nil
          (by rw [Walk.length_reverse, hAlen]) (fun z hz ↦ hA_sub z (by simpa using hz))
          Q hQ hQnil hsndA
        exact ⟨h1, fun hle ↦ (h2 hle).imp_right Or.inl⟩
      · obtain ⟨h1, h2⟩ := hbranch B hBP hBnil hBlen hB_sub Q hQ hQnil hsndB
        exact ⟨h1, fun hle ↦ (h2 hle).imp_right Or.inr⟩
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨Q, hQ, hQd⟩ := (mem_ballFinset.mp hx).1.exists_path_of_dist
    rw [hpdeg x ((hwalk_bound x Q hQ).1 (hQd.trans_le (mem_ballFinset.mp hx).2)), degCutoff_apply]
    omega
  · rw [← hAB, Walk.mem_support_append_iff] at hz
    rcases hz with hzA | hzB
    · exact mem_ballFinset_iff_exists_walk.mpr ⟨A.reverse.takeUntil z (by simpa using hzA),
        (A.reverse.length_takeUntil_le_length _).trans
          (by rw [Walk.length_reverse, hAlen]; omega)⟩
    · exact mem_ballFinset_iff_exists_walk.mpr ⟨B.takeUntil z hzB,
        (B.length_takeUntil_le_length _).trans (by rw [hBlen]; omega)⟩
  · obtain ⟨Q, hQ, hQd⟩ := (mem_ballFinset.mp hx).1.exists_path_of_dist
    exact (hwalk_bound x Q hQ).2 (hQd.trans_le (mem_ballFinset.mp hx).2)

private lemma disjoint_balls_of_disjoint_deg_two_paths {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G)
    {u₀ u v₀ v : V} (p : G.Walk u₀ u) (hp : p.IsPath) (hplen : p.length = 2 * ℓ - 4)
    (hpdeg : ∀ z ∈ p.support, G.degree z = 2)
    (q : G.Walk v₀ v) (hq : q.IsPath) (hqlen : q.length = 2 * ℓ - 4)
    (hqdeg : ∀ z ∈ q.support, G.degree z = 2)
    (hdisj : List.Disjoint p.support q.support) :
    Disjoint (ballFinset G (ℓ - 1) (p.getVert (ℓ - 2)))
      (ballFinset G (ℓ - 1) (q.getVert (ℓ - 2))) := by
  classical
  rw [Finset.disjoint_left]; intro x hxp hxq
  have hnadj_ends : ∀ {a₁ b₁ a₂ b₂ : V} (P₁ : G.Walk a₁ b₁) (P₂ : G.Walk a₂ b₂),
      P₁.IsPath → P₁.length = 2 * ℓ - 4 → (∀ z ∈ P₁.support, G.degree z = 2) →
      P₂.IsPath → P₂.length = 2 * ℓ - 4 → (∀ z ∈ P₂.support, G.degree z = 2) →
      List.Disjoint P₁.support P₂.support → ¬G.Adj a₁ a₂ := by
    intro a₁ b₁ a₂ b₂ P₁ P₂ hP₁ hP₁l hP₁d hP₂ hP₂l hP₂d hd hadj
    let W : G.Walk b₁ b₂ := P₁.reverse.append (Walk.cons hadj P₂)
    have hW : W.IsPath := by
      refine (Walk.isPath_append _ _).mpr ⟨hP₁.reverse, by simpa using hP₂, fun z hz₁ hz₂ ↦ ?_⟩
      rw [Walk.support_cons, List.tail_cons] at hz₂; exact hd (by simpa using hz₁) hz₂
    have hWd : ∀ z ∈ W.support, G.degree z = 2 := fun z hz ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        Walk.support_cons, List.mem_cons] at hz
      rcases hz with hz₁ | rfl | hz₂
      · exact hP₁d z hz₁
      · exact hP₁d z P₁.start_mem_support
      · exact hP₂d z hz₂
    have hlt := length_lt_of_deg_two_path (by omega : 5 ≤ 2 * ℓ) hG W hW hWd
    simp only [W, Walk.length_append, Walk.length_reverse, Walk.length_cons, hP₁l, hP₂l] at hlt
    omega
  have hnot_mem_adj : ∀ {a₁ b₁ a₂ b₂ : V} (P₁ : G.Walk a₁ b₁) (P₂ : G.Walk a₂ b₂),
      P₁.IsPath → P₁.length = 2 * ℓ - 4 → (∀ z ∈ P₁.support, G.degree z = 2) →
      P₂.IsPath → P₂.length = 2 * ℓ - 4 → (∀ z ∈ P₂.support, G.degree z = 2) →
      List.Disjoint P₁.support P₂.support → x ∈ P₁.support → ¬G.Adj a₂ x := by
    intro a₁ b₁ a₂ b₂ P₁ P₂ hP₁ hP₁l hP₁d hP₂ hP₂l hP₂d hd hx₁ hadj
    by_cases hxa₁ : x = a₁
    · subst x; exact hnadj_ends P₁ P₂ hP₁ hP₁l hP₁d hP₂ hP₂l hP₂d hd hadj.symm
    · by_cases hxb₁ : x = b₁
      · subst x
        exact hnadj_ends P₁.reverse P₂ hP₁.reverse (by simp [hP₁l])
          (fun z hz ↦ hP₁d z (by simpa using hz)) hP₂ hP₂l hP₂d
          (fun z hz₁ hz₂ ↦ hd (by simpa using hz₁) hz₂) hadj.symm
      · exact hd ((internal_deg_two_mem_support hP₁ hx₁ hxa₁ hxb₁ (hP₁d x hx₁)).1 a₂ hadj.symm)
          P₂.start_mem_support
  have hend_orient : ∀ {a b : V} (P : G.Walk a b), P.IsPath → P.length = 2 * ℓ - 4 →
      (∀ z ∈ P.support, G.degree z = 2) → (G.Adj a x ∨ G.Adj b x) →
      ∃ (a' b' : V) (P' : G.Walk a' b'), P'.IsPath ∧ P'.length = 2 * ℓ - 4 ∧
        (∀ z ∈ P'.support, G.degree z = 2) ∧ (∀ z, z ∈ P'.support ↔ z ∈ P.support) ∧
        G.Adj a' x := by
    intro a b P hP hPl hPd hadj
    rcases hadj with hax | hbx
    · exact ⟨a, b, P, hP, hPl, hPd, fun _ ↦ Iff.rfl, hax⟩
    · exact ⟨b, a, P.reverse, hP.reverse, by simp [hPl], fun z hz ↦ hPd z (by simpa using hz),
        fun z ↦ by simp, hbx⟩
  have hbp := (ball_mem_of_deg_two_path hℓ p hp hplen hpdeg).2.2 x hxp
  have hbq := (ball_mem_of_deg_two_path hℓ q hq hqlen hqdeg).2.2 x hxq
  rcases hbp with hxp' | hpend
  · rcases hbq with hxq' | hqend
    · exact hdisj hxp' hxq'
    · obtain ⟨v', v'', q', hq', hq'l, hq'd, hq's, hv'x⟩ := hend_orient q hq hqlen hqdeg hqend
      exact hnot_mem_adj p q' hp hplen hpdeg hq' hq'l hq'd
        (fun z hz₁ hz₂ ↦ hdisj hz₁ ((hq's z).mp hz₂)) hxp' hv'x
  · obtain ⟨u', u'', p', hp', hp'l, hp'd, hp's, hu'x⟩ := hend_orient p hp hplen hpdeg hpend
    rcases hbq with hxq' | hqend
    · exact hnot_mem_adj q p' hq hqlen hqdeg hp' hp'l hp'd
        (fun z hz₁ hz₂ ↦ hdisj ((hp's z).mp hz₂) hz₁) hxq' hu'x
    · obtain ⟨v', v'', q', hq', hq'l, hq'd, hq's, hv'x⟩ := hend_orient q hq hqlen hqdeg hqend
      exact not_common_neighbor_of_disjoint_deg_two_paths (by omega : 7 ≤ 2 * ℓ) hG
        p' hp' hp'l hp'd q' hq' hq'l hq'd
        (fun z hz₁ hz₂ ↦ hdisj ((hp's z).mp hz₁) ((hq's z).mp hz₂)) x ⟨hu'x, hv'x⟩

private lemma exists_maximal_of_measure {α : Type*} {P : α → Prop} {μ : α → ℕ} {N : ℕ}
    (hbound : ∀ a, P a → μ a ≤ N) {a₀ : α} (ha₀ : P a₀) :
    ∃ a, P a ∧ μ a₀ ≤ μ a ∧ ∀ a', P a' → μ a < μ a' → False := by
  classical
  suffices h : ∀ B a, P a → N - μ a ≤ B →
      ∃ b, P b ∧ μ a ≤ μ b ∧ ∀ a', P a' → μ b < μ a' → False from h N a₀ ha₀ (by omega)
  intro B; induction B with
  | zero =>
    exact fun a ha _ ↦ ⟨a, ha, le_rfl, fun a' ha' _ ↦ by
      have := hbound a ha; have := hbound a' ha'; omega⟩
  | succ B ih =>
    intro a ha _
    by_cases hex : ∃ a', P a' ∧ μ a < μ a'
    · obtain ⟨a', ha', hlt⟩ := hex; have := hbound a' ha'
      obtain ⟨b, hb, hleb, hmax⟩ := ih a' ha' (by omega)
      exact ⟨b, hb, hlt.le.trans hleb, hmax⟩
    · exact ⟨a, ha, le_rfl, fun a' ha' hlt ↦ hex ⟨a', ha', hlt⟩⟩

/-- Maximal disjoint-ball core data on a finite simple graph `G`: a set `centers` ($S$) of
low-degree ball centers whose `(ℓ - 1)`-balls are pairwise disjoint, maximal among all low-degree
ball centers, and whose union covers every simple degree-two `(2ℓ - 4)`-path in `G`. -/
structure CoreSetup (ℓ : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  /-- Chosen family `S` of pairwise `(ℓ - 1)`-ball-disjoint low-degree ball centers. -/
  centers : Finset V
  /-- Every vertex in `centers` is a low-degree ball center. -/
  centers_lowDeg : ∀ x ∈ centers, IsLowDegBallCenter ℓ G x
  /-- The closed `(ℓ - 1)`-balls centered at `centers` are pairwise disjoint. -/
  balls_disjoint : (centers : Set V).PairwiseDisjoint (ballFinset G (ℓ - 1))
  /-- Every low-degree ball center outside `centers` has `(ℓ - 1)`-ball meeting the core. -/
  maximal_centers :
    ∀ v : V, IsLowDegBallCenter ℓ G v → v ∉ centers →
      ¬Disjoint (ballFinset G (ℓ - 1) v) (centers.biUnion (ballFinset G (ℓ - 1)))
  /-- Every simple degree-two `(2ℓ - 4)`-path in `G` meets the core. -/
  no_deg_two_path_outside :
    ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length = 2 * ℓ - 4 →
      (∀ z ∈ p.support, G.degree z = 2) →
      ∃ z ∈ p.support, z ∈ centers.biUnion (ballFinset G (ℓ - 1))

/-- Every finite `C_{2ℓ}`-saturated graph (`14 ≤ ℓ`) admits a valid `CoreSetup` obtained by
extending the middle vertices of a maximal vertex-disjoint family of degree-two
`(2ℓ - 4)`-paths. -/
theorem exists_coreSetup {ℓ : ℕ} (hℓ : 14 ≤ ℓ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    Nonempty (CoreSetup ℓ G) := by
  classical
  let PathElem := Σ uv : V × V, G.Walk uv.1 uv.2
  let IsDegTwoPath (e : PathElem) : Prop :=
    e.2.IsPath ∧ e.2.length = 2 * ℓ - 4 ∧ ∀ z ∈ e.2.support, G.degree z = 2
  let usedVerts (L : List PathElem) : Finset V :=
    L.foldr (fun e acc ↦ e.2.support.toFinset ∪ acc) ∅
  have hmem_used : ∀ (L : List PathElem) (x : V),
      x ∈ usedVerts L ↔ ∃ e ∈ L, x ∈ e.2.support := fun L x ↦ by
    induction L <;> simp [usedVerts, *]
  let PackInv (L : List PathElem) : Prop :=
    (∀ e ∈ L, IsDegTwoPath e) ∧
    L.Pairwise (fun e₁ e₂ ↦ List.Disjoint e₁.2.support e₂.2.support)
  obtain ⟨L, ⟨hL, hP⟩, _, hmaxL⟩ := exists_maximal_of_measure
    (P := PackInv) (μ := fun L ↦ (usedVerts L).card) (N := Fintype.card V)
    (fun L _ ↦ card_le_univ _) (a₀ := []) ⟨by simp, List.Pairwise.nil⟩
  let S₀ : Finset V := (L.map fun e ↦ e.2.getVert (ℓ - 2)).toFinset
  have hS₀_low : ∀ x ∈ S₀, IsLowDegBallCenter ℓ G x := fun x hx ↦ by
    simp only [S₀, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨e, heL, rfl⟩ := hx; obtain ⟨hp, hplen, hpdeg⟩ := hL e heL
    exact (ball_mem_of_deg_two_path (by omega) e.2 hp hplen hpdeg).1
  have hS₀_disj : (S₀ : Set V).PairwiseDisjoint (ballFinset G (ℓ - 1)) := by
    have : Std.Symm (fun e₁ e₂ : PathElem ↦ List.Disjoint e₁.2.support e₂.2.support) :=
      ⟨fun _ _ h ↦ h.symm⟩
    intro x hx y hy hxy
    have hx' : x ∈ S₀ := hx; have hy' : y ∈ S₀ := hy
    simp only [S₀, List.mem_toFinset, List.mem_map] at hx' hy'
    obtain ⟨e₁, he₁, hx_eq⟩ := hx'; obtain ⟨e₂, he₂, hy_eq⟩ := hy'
    have hne : e₁ ≠ e₂ := fun heq ↦ hxy (by rw [← hx_eq, ← hy_eq, heq])
    obtain ⟨hp₁, hl₁, hd₁⟩ := hL e₁ he₁; obtain ⟨hp₂, hl₂, hd₂⟩ := hL e₂ he₂
    rw [← hx_eq, ← hy_eq]
    exact disjoint_balls_of_disjoint_deg_two_paths (by omega) hG
      e₁.2 hp₁ hl₁ hd₁ e₂.2 hp₂ hl₂ hd₂ (hP.forall he₁ he₂ hne)
  have hused_sub : usedVerts L ⊆ S₀.biUnion (ballFinset G (ℓ - 1)) := fun z hz ↦ by
    obtain ⟨e, heL, hze⟩ := (hmem_used L z).mp hz; obtain ⟨hp, hl, hd⟩ := hL e heL
    refine mem_biUnion.mpr ⟨e.2.getVert (ℓ - 2), ?_,
      (ball_mem_of_deg_two_path (by omega) e.2 hp hl hd).2.1 z hze⟩
    simp only [S₀, List.mem_toFinset, List.mem_map]; exact ⟨e, heL, rfl⟩
  let CenterInv (S : Finset V) : Prop :=
    S₀ ⊆ S ∧ (∀ x ∈ S, IsLowDegBallCenter ℓ G x) ∧
      (S : Set V).PairwiseDisjoint (ballFinset G (ℓ - 1))
  obtain ⟨S, ⟨hS₀S, hSlow, hSdisj⟩, _, hmaxS⟩ := exists_maximal_of_measure
    (P := CenterInv) (μ := Finset.card) (N := Fintype.card V)
    (fun S _ ↦ card_le_univ _) (a₀ := S₀) ⟨Subset.rfl, hS₀_low, hS₀_disj⟩
  refine ⟨⟨S, hSlow, hSdisj, fun v hvlow hvS hdisj ↦ ?_, fun u v p hp hplen hpdeg ↦ ?_⟩⟩
  · refine hmaxS (insert v S) ⟨hS₀S.trans (subset_insert v S), fun x hx ↦ ?_, ?_⟩
      (by rw [card_insert_of_notMem hvS]; omega)
    · exact (mem_insert.mp hx).elim (fun h ↦ h ▸ hvlow) (hSlow x)
    · rw [coe_insert]
      exact hSdisj.insert fun x hxS _ ↦
        hdisj.mono_right (subset_biUnion_of_mem (ballFinset G (ℓ - 1)) hxS)
  · by_contra hno; push Not at hno
    let e : PathElem := ⟨(u, v), p⟩
    have hnot_used : ∀ z ∈ e.2.support, z ∉ usedVerts L := fun z hz hzu ↦
      hno z hz (biUnion_subset_biUnion_of_subset_left (ballFinset G (ℓ - 1)) hS₀S (hused_sub hzu))
    have hu_not : u ∉ usedVerts L := hnot_used u p.start_mem_support
    have hu_in : u ∈ usedVerts (e :: L) :=
      (hmem_used (e :: L) u).mpr ⟨e, List.mem_cons_self, p.start_mem_support⟩
    have hlt : (usedVerts L).card < (usedVerts (e :: L)).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_right, fun heq ↦ hu_not (heq ▸ hu_in)⟩)
    exact hmaxL (e :: L) ⟨List.forall_mem_cons.mpr ⟨⟨hp, hplen, hpdeg⟩, hL⟩,
      List.pairwise_cons.mpr ⟨fun e' he' z hz₁ hz₂ ↦
        hnot_used z hz₁ ((hmem_used L z).mpr ⟨e', he', hz₂⟩), hP⟩⟩ hlt

/-! ### 2. Uniform Core Size Bound via Bondy–Simonovits -/

/-- The core vertex set `M = ⋃_{x ∈ S} D(x)` of a `CoreSetup`. -/
noncomputable def CoreSetup.core {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (cs : CoreSetup ℓ G) : Finset V :=
  cs.centers.biUnion (ballFinset G (ℓ - 1))

theorem CoreSetup.core_def {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cs : CoreSetup ℓ G) :
    cs.core = cs.centers.biUnion (ballFinset G (ℓ - 1)) := by rfl

@[simp, grind =]
theorem CoreSetup.mem_core {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cs : CoreSetup ℓ G) {v : V} :
    v ∈ cs.core ↔ ∃ x ∈ cs.centers, v ∈ ballFinset G (ℓ - 1) x := by
  rw [CoreSetup.core_def]; exact mem_biUnion

/-- Every low-degree ball center has `(ℓ - 1)`-ball of size at most `(degCutoff ℓ) ^ (ℓ - 1)`. -/
theorem ballFinset_card_le_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} (hx : IsLowDegBallCenter ℓ G x) :
    (ballFinset G (ℓ - 1) x).card ≤ (degCutoff ℓ) ^ (ℓ - 1) := by
  classical
  have hc_pos : 1 ≤ degCutoff ℓ := by rw [degCutoff_apply]; omega
  suffices h : ∀ j : ℕ, j ≤ ℓ - 1 → (ballFinset G j x).card ≤ (degCutoff ℓ) ^ j from
    h (ℓ - 1) le_rfl
  intro j; induction j with
  | zero =>
    intro _
    have hsub : ballFinset G 0 x ⊆ {x} := fun y hy ↦ by
      obtain ⟨p, _, hp⟩ := (mem_ballFinset.mp hy).1.exists_path_of_dist
      have h0 : p.length = 0 := by have := (mem_ballFinset.mp hy).2; omega
      exact mem_singleton.mpr (Walk.length_eq_zero_iff.mp h0).eq.symm
    exact (card_le_card hsub).trans (by simp)
  | succ j ih =>
    intro hj
    have hsub : ballFinset G (j + 1) x ⊆
        ballFinset G j x ∪ (ballFinset G j x).biUnion (fun z ↦ G.neighborFinset z) := by
      intro y hy
      obtain ⟨p, hp⟩ := mem_ballFinset_iff_exists_walk.mp hy
      by_cases hnil : p.Nil
      · exact mem_union_left _ (hnil.eq ▸ self_mem_ballFinset G j x)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p.penultimate,
          mem_ballFinset_iff_exists_walk.mpr ⟨p.dropLast, by rw [Walk.length_dropLast]; omega⟩,
          (mem_neighborFinset G _ _).mpr (p.adj_penultimate hnil)⟩)
    have hdeg_le : ∀ z ∈ ballFinset G j x, (G.neighborFinset z).card ≤ degCutoff ℓ - 1 := by
      intro z hz; rw [card_neighborFinset_eq_degree]
      have := hx z (ballFinset_mono (by omega : j ≤ ℓ - 2) x hz); omega
    calc
      (ballFinset G (j + 1) x).card
          ≤ (ballFinset G j x).card + ∑ z ∈ ballFinset G j x, (G.neighborFinset z).card :=
            (card_le_card hsub).trans ((card_union_le _ _).trans
              (Nat.add_le_add_left card_biUnion_le _))
      _ ≤ (ballFinset G j x).card + ∑ _z ∈ ballFinset G j x, (degCutoff ℓ - 1) :=
            Nat.add_le_add_left (sum_le_sum hdeg_le) _
      _ = (ballFinset G j x).card * degCutoff ℓ := by
            rw [sum_const, smul_eq_mul]
            have : 1 + (degCutoff ℓ - 1) = degCutoff ℓ := by omega
            nlinarith
      _ ≤ (degCutoff ℓ) ^ j * degCutoff ℓ := Nat.mul_le_mul_right _ (ih (by omega))
      _ = (degCutoff ℓ) ^ (j + 1) := (pow_succ _ _).symm

private lemma sq_le_four_mul_choose_two {s : ℕ} (hs : 2 ≤ s) : s ^ 2 ≤ 4 * s.choose 2 := by
  induction s with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 1
    · subst n; decide
    · have := ih (by omega); rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

/-- For `14 ≤ ℓ`, there is a constant `C(ℓ)` depending only on `ℓ` such that every `CoreSetup`
on any finite `C_{2ℓ}`-saturated graph `G` satisfies `cs.core.card ≤ C(ℓ)`. -/
theorem exists_card_core_le {ℓ : ℕ} (hℓ : 14 ≤ ℓ) :
    ∃ C : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsSaturated (cycleGraph (2 * ℓ)) G → ∀ cs : CoreSetup ℓ G, cs.core.card ≤ C := by
  let c := degCutoff ℓ; let K := c ^ (ℓ - 1); let C_S := (72 * ℓ) ^ ℓ * K ^ (ℓ + 1) + 1
  refine ⟨C_S * K, fun {V} _ _ G _ hG cs ↦ ?_⟩
  classical
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ 2 * ℓ)).mp hG
  have hcore_le : cs.core.card ≤ cs.centers.card * K := by
    rw [CoreSetup.core_def]
    exact card_biUnion_le.trans ((sum_le_sum fun x hx ↦
      ballFinset_card_le_pow (by omega) (cs.centers_lowDeg x hx)).trans_eq
        (by rw [sum_const, smul_eq_mul]))
  suffices hS_le : cs.centers.card ≤ C_S from hcore_le.trans (Nat.mul_le_mul_right K hS_le)
  by_cases hs2 : cs.centers.card < 2
  · omega
  push Not at hs2
  have hex_edge : ∀ x ∈ cs.centers, ∀ y ∈ cs.centers, x ≠ y →
      ∃ u ∈ ballFinset G (ℓ - 1) x, ∃ v ∈ ballFinset G (ℓ - 1) y, G.Adj u v := by
    intro x hx y hy hxy
    have hnadj : ¬G.Adj x y := fun hadj ↦
      Finset.disjoint_left.mp (cs.balls_disjoint hx hy hxy)
        (ballFinset_mono (by omega : 1 ≤ ℓ - 1) x
          (mem_ballFinset_succ_of_adj (self_mem_ballFinset G 0 x) hadj))
        (self_mem_ballFinset G (ℓ - 1) y)
    obtain ⟨P, _, hPlen⟩ := hsat.2 hxy hnadj
    refine ⟨P.getVert (ℓ - 1), mem_ballFinset_iff_exists_walk.mpr
        ⟨P.take (ℓ - 1), by rw [Walk.take_length, hPlen]; omega⟩,
      P.getVert ℓ, mem_ballFinset_iff_exists_walk.mpr
        ⟨(P.drop ℓ).reverse, by rw [Walk.length_reverse, Walk.drop_length, hPlen]; omega⟩, ?_⟩
    have hsucc : ℓ - 1 + 1 = ℓ := by omega
    simpa [hsucc] using P.adj_getVert_succ (by omega : ℓ - 1 < P.length)
  let H := G.induce (cs.core : Set V)
  have hchoose_le : cs.centers.card.choose 2 ≤ H.edgeFinset.card := by
    rw [← card_powersetCard 2 cs.centers]
    let r : Finset V → Sym2 (cs.core : Set V) → Prop := fun A e ↦
      ∀ z ∈ cs.centers, z ∈ A ↔ ∃ w : (cs.core : Set V), w ∈ e ∧ w.1 ∈ ballFinset G (ℓ - 1) z
    refine card_le_card_of_forall_subsingleton (r := r) (fun A hA ↦ ?_) (fun e _ ↦ ?_)
    · obtain ⟨hAsub, hAcard⟩ := mem_powersetCard.mp hA
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hAcard
      have hx : x ∈ cs.centers := hAsub (mem_insert_self x {y})
      have hy : y ∈ cs.centers := hAsub (mem_insert_of_mem (mem_singleton_self y))
      obtain ⟨u, hu, v, hv, huv⟩ := hex_edge x hx y hy hxy
      have huM : u ∈ (cs.core : Set V) := cs.mem_core.mpr ⟨x, hx, hu⟩
      have hvM : v ∈ (cs.core : Set V) := cs.mem_core.mpr ⟨y, hy, hv⟩
      refine ⟨s(⟨u, huM⟩, ⟨v, hvM⟩), mem_edgeFinset.mpr huv, fun z hz ↦ ⟨fun hzA ↦ ?_, ?_⟩⟩
      · rcases mem_insert.mp hzA with hzx | hzy
        · subst z; exact ⟨⟨u, huM⟩, Sym2.mem_mk_left _ _, hu⟩
        · rw [mem_singleton.mp hzy]; exact ⟨⟨v, hvM⟩, Sym2.mem_mk_right _ _, hv⟩
      · rintro ⟨w, hwe, hwz⟩
        rcases Sym2.mem_iff.mp hwe with hwu | hwv
        · rw [congrArg Subtype.val hwu] at hwz; by_contra hzx
          exact Finset.disjoint_left.mp (cs.balls_disjoint hz hx fun heq ↦
            hzx (by rw [heq]; exact mem_insert_self x {y})) hwz hu
        · rw [congrArg Subtype.val hwv] at hwz; by_contra hzy
          exact Finset.disjoint_left.mp (cs.balls_disjoint hz hy fun heq ↦
            hzy (by rw [heq]; exact mem_insert_of_mem (mem_singleton_self y))) hwz hv
    · intro A₁ ⟨h₁P, h₁r⟩ A₂ ⟨h₂P, h₂r⟩
      have hsub1 := (mem_powersetCard.mp h₁P).1; have hsub2 := (mem_powersetCard.mp h₂P).1
      ext z; by_cases hz : z ∈ cs.centers
      · exact (h₁r z hz).trans (h₂r z hz).symm
      · exact ⟨fun h ↦ False.elim (hz (hsub1 h)), fun h ↦ False.elim (hz (hsub2 h))⟩
  have hH_free : (cycleGraph (2 * ℓ)).Free H := fun ⟨f⟩ ↦
    hsat.1 ⟨(Embedding.induce (cs.core : Set V)).toCopy.comp f⟩
  have hBS := SimpleGraph.card_edgeFinset_le_of_free_cycleGraph_two_mul (by omega : 2 ≤ ℓ) hH_free
  let s := cs.centers.card
  have hsq_real : (s : ℝ) ^ 2 ≤ 4 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast (sq_le_four_mul_choose_two hs2).trans (Nat.mul_le_mul_left 4 hchoose_le)
  have hcard_H : Fintype.card (cs.core : Set V) ≤ s * K := Fintype.card_coe cs.core ▸ hcore_le
  have hrpow_le : (Fintype.card (cs.core : Set V) : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
      ((s : ℝ) * (K : ℝ)) ^ (1 + 1 / (ℓ : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard_H) (by positivity)
  have hineq_pow : ((s : ℝ) ^ 2) ^ ℓ ≤
      (72 * (ℓ : ℝ) * ((s : ℝ) * (K : ℝ)) ^ (1 + 1 / (ℓ : ℝ))) ^ ℓ :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) ℓ
  have hexp : (1 + 1 / (ℓ : ℝ)) * (ℓ : ℝ) = ((ℓ + 1 : ℕ) : ℝ) := by
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hℓ0]
  have hrhs_eq : (72 * (ℓ : ℝ) * ((s : ℝ) * (K : ℝ)) ^ (1 + 1 / (ℓ : ℝ))) ^ ℓ =
      ((72 * (ℓ : ℝ)) ^ ℓ * (K : ℝ) ^ (ℓ + 1)) * (s : ℝ) ^ (ℓ + 1) := by
    rw [mul_pow, ← Real.rpow_natCast (((s : ℝ) * (K : ℝ)) ^ _), ← Real.rpow_mul (by positivity),
      hexp, Real.rpow_natCast, mul_pow]; ring
  have hlhs_eq : ((s : ℝ) ^ 2) ^ ℓ = (s : ℝ) ^ (ℓ - 1) * (s : ℝ) ^ (ℓ + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hlhs_eq, hrhs_eq] at hineq_pow
  have hs_pos : (0 : ℝ) < (s : ℝ) ^ (ℓ + 1) := by
    have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  have hpow_le : (s : ℝ) ^ (ℓ - 1) ≤ (72 * (ℓ : ℝ)) ^ ℓ * (K : ℝ) ^ (ℓ + 1) :=
    le_of_mul_le_mul_right hineq_pow hs_pos
  have hs_pow_nat : s ≤ s ^ (ℓ - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < s) (by omega : 1 ≤ ℓ - 1)
  have hs_le_nat : s ≤ (72 * ℓ) ^ ℓ * K ^ (ℓ + 1) := by
    have hcast : (s : ℝ) ≤ (((72 * ℓ) ^ ℓ * K ^ (ℓ + 1) : ℕ) : ℝ) :=
      (by exact_mod_cast hs_pow_nat : (s : ℝ) ≤ (s : ℝ) ^ (ℓ - 1)).trans
        (hpow_le.trans_eq (by push_cast; rfl))
    exact_mod_cast hcast
  omega

/-! ### 3. Distance-Layer Partition, Black Forest, and Weight Accounting -/

/-- If `G` is `C_{2ℓ}`-saturated (`14 ≤ ℓ`) and has a vertex outside `cs.core`, then `G` has at
least `3` vertices. -/
theorem card_ge_three_of_not_mem_core {ℓ : ℕ} (hℓ : 14 ≤ ℓ) {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G)
    (cs : CoreSetup ℓ G) (hex : ∃ v : V, v ∉ cs.core) :
    3 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀, hv₀⟩ := hex; have : Nonempty V := ⟨v₀⟩
  by_contra hlt
  have hconn : G.Connected := hG.connected_of_cycleGraph (by omega)
  have hball_univ : ∀ u : V, ballFinset G (ℓ - 1) u = Finset.univ := fun u ↦ by
    ext w; simp only [mem_univ, iff_true, mem_ballFinset]
    obtain ⟨p, hp, hpd⟩ := (hconn u w).exists_path_of_dist
    have hcard_le : p.support.toFinset.card ≤ Fintype.card V := card_le_univ _
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard_le
    exact ⟨hconn u w, by omega⟩
  have hlow : IsLowDegBallCenter ℓ G v₀ := fun x _ ↦ by
    have := G.degree_lt_card_verts x; rw [degCutoff_apply]; omega
  by_cases hv₀S : v₀ ∈ cs.centers
  · exact hv₀ (cs.mem_core.mpr ⟨v₀, hv₀S, self_mem_ballFinset G (ℓ - 1) v₀⟩)
  · have hndisj := cs.maximal_centers v₀ hlow hv₀S
    rw [← CoreSetup.core_def, hball_univ v₀, Finset.disjoint_iff_inter_eq_empty,
      univ_inter] at hndisj
    obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr hndisj
    obtain ⟨c, hcS, _⟩ := cs.mem_core.mp hm
    exact hv₀ (cs.mem_core.mpr ⟨c, hcS, (hball_univ c).symm ▸ mem_univ v₀⟩)

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Degree-one vertices outside `M` adjacent to a vertex in `M`. -/
noncomputable def setA (cs : CoreSetup ℓ G) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ cs.core ∧ G.degree v = 1 ∧ ∃ m ∈ cs.core, G.Adj v m

theorem setA_def (cs : CoreSetup ℓ G) :
    cs.setA =
      Finset.univ.filter fun v ↦ v ∉ cs.core ∧ G.degree v = 1 ∧ ∃ m ∈ cs.core, G.Adj v m := by rfl

@[simp, grind =] theorem mem_setA (cs : CoreSetup ℓ G) {v : V} :
    v ∈ cs.setA ↔ v ∉ cs.core ∧ G.degree v = 1 ∧ ∃ m ∈ cs.core, G.Adj v m := by
  rw [setA_def]; simp

/-- In a `C_{2ℓ}`-saturated graph (`14 ≤ ℓ`), `|A| ≤ |M|`. -/
theorem card_setA_le_card_core (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) : cs.setA.card ≤ cs.core.card := by
  by_cases hA : cs.setA.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hA
    have hV3 := card_ge_three_of_not_mem_core hℓ hG cs ⟨a₀, (cs.mem_setA.mp ha₀).1⟩
    refine card_le_card_of_forall_subsingleton (r := G.Adj)
      (fun a ha ↦ let ⟨_, _, m, hm, ham⟩ := cs.mem_setA.mp ha; ⟨m, hm, ham⟩)
      (fun m _ a₁ ⟨ha₁A, hadj₁⟩ a₂ ⟨ha₂A, hadj₂⟩ ↦ ?_)
    by_contra hne
    have hd₁ := (cs.mem_setA.mp ha₁A).2.1; have hd₂ := (cs.mem_setA.mp ha₂A).2.1
    have hnb₁ : G.neighborFinset a₁ = {m} := by ext z; simp [adj_iff_of_degree_eq_one hd₁ hadj₁ z]
    have hnb₂ : G.neighborFinset a₂ = {m} := by ext z; simp [adj_iff_of_degree_eq_one hd₂ hadj₂ z]
    exact (degree_ge_of_degree_eq_one_pair (by omega : 5 ≤ 2 * ℓ) hV3 hG hne
      hd₁ hd₂ hnb₁ hnb₂).1.2 rfl
  · simp [not_nonempty_iff_eq_empty.mp hA]

/-- Vertices outside `M` of degree at least `degCutoff ℓ`. -/
noncomputable def setB (cs : CoreSetup ℓ G) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ cs.core ∧ degCutoff ℓ ≤ G.degree v

theorem setB_def (cs : CoreSetup ℓ G) :
    cs.setB = Finset.univ.filter fun v ↦ v ∉ cs.core ∧ degCutoff ℓ ≤ G.degree v := by rfl

@[simp, grind =] theorem mem_setB (cs : CoreSetup ℓ G) {v : V} :
    v ∈ cs.setB ↔ v ∉ cs.core ∧ degCutoff ℓ ≤ G.degree v := by rw [setB_def]; simp

/-- On any nonempty vertex set, `M ∪ B` is nonempty (`setB` or `core` contains a vertex). -/
theorem exists_mem_core_or_setB (cs : CoreSetup ℓ G) [Nonempty V] :
    ∃ x : V, x ∈ cs.core ∨ x ∈ cs.setB := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases hM : cs.core.Nonempty
  · exact let ⟨m, hm⟩ := hM; ⟨m, Or.inl hm⟩
  · rw [not_nonempty_iff_eq_empty] at hM
    have hv₀S : v₀ ∉ cs.centers := fun hv ↦ by
      have : v₀ ∈ cs.core := cs.mem_core.mpr ⟨v₀, hv, self_mem_ballFinset G (ℓ - 1) v₀⟩
      simp [hM] at this
    have hnlow : ¬IsLowDegBallCenter ℓ G v₀ := fun hlow ↦
      cs.maximal_centers v₀ hlow hv₀S
        (by rw [← cs.core_def, hM]; exact Finset.disjoint_empty_right _)
    rw [isLowDegBallCenter_iff] at hnlow; push Not at hnlow
    obtain ⟨x, _, hdeg⟩ := hnlow
    exact ⟨x, Or.inr (cs.mem_setB.mpr ⟨by simp [hM], hdeg⟩)⟩

/-- Vertices outside `M ∪ A ∪ B` having a neighbor in `M`. -/
noncomputable def setD0 (cs : CoreSetup ℓ G) : Finset V :=
  Finset.univ.filter fun v ↦
    v ∉ cs.core ∧ v ∉ cs.setA ∧ v ∉ cs.setB ∧ ∃ m ∈ cs.core, G.Adj v m

theorem setD0_def (cs : CoreSetup ℓ G) :
    cs.setD0 = Finset.univ.filter fun v ↦
      v ∉ cs.core ∧ v ∉ cs.setA ∧ v ∉ cs.setB ∧ ∃ m ∈ cs.core, G.Adj v m := by rfl

@[simp, grind =] theorem mem_setD0 (cs : CoreSetup ℓ G) {v : V} :
    v ∈ cs.setD0 ↔ v ∉ cs.core ∧ v ∉ cs.setA ∧ v ∉ cs.setB ∧ ∃ m ∈ cs.core, G.Adj v m := by
  rw [setD0_def]; simp

theorem two_le_degree_of_mem_setD0 (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD0) :
    2 ≤ G.degree v := by
  obtain ⟨hvM, hvA, _, m, hm, hvm⟩ := cs.mem_setD0.mp hv
  have h1 : 1 ≤ G.degree v :=
    card_neighborFinset_eq_degree G v ▸ card_pos.mpr ⟨m, (mem_neighborFinset G v m).mpr hvm⟩
  have hne1 : G.degree v ≠ 1 := fun hd1 ↦ hvA (cs.mem_setA.mpr ⟨hvM, hd1, m, hm, hvm⟩)
  omega

/-- The root set `B ∪ D_0`. -/
noncomputable def roots (cs : CoreSetup ℓ G) : Finset V := cs.setB ∪ cs.setD0

theorem roots_def (cs : CoreSetup ℓ G) : cs.roots = cs.setB ∪ cs.setD0 := by rfl

@[simp, grind =] theorem mem_roots (cs : CoreSetup ℓ G) {v : V} :
    v ∈ cs.roots ↔ v ∈ cs.setB ∨ v ∈ cs.setD0 := by rw [roots_def]; exact mem_union

/-- Complement `V \ (M ∪ A ∪ B ∪ D_0)` of the core, core-pendants, and roots. -/
noncomputable def remD (cs : CoreSetup ℓ G) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ cs.core ∧ v ∉ cs.setA ∧ v ∉ cs.setB ∧ v ∉ cs.setD0

theorem remD_def (cs : CoreSetup ℓ G) :
    cs.remD =
      Finset.univ.filter fun v ↦ v ∉ cs.core ∧ v ∉ cs.setA ∧ v ∉ cs.setB ∧ v ∉ cs.setD0 := by rfl

@[simp, grind =] theorem mem_remD (cs : CoreSetup ℓ G) {v : V} :
    v ∈ cs.remD ↔ v ∉ cs.core ∧ v ∉ cs.setA ∧ v ∉ cs.setB ∧ v ∉ cs.setD0 := by
  rw [remD_def]; simp

/-- Minimum graph distance from `v` to a reachable vertex in `cs.roots` (`0` if none is
reachable). -/
noncomputable def distToRoots (cs : CoreSetup ℓ G) (v : V) : ℕ := by
  classical exact
    let R := cs.roots.filter fun r ↦ G.Reachable v r
    if hR : R.Nonempty then R.inf' hR (G.dist v) else 0

theorem distToRoots_le_of_reachable (cs : CoreSetup ℓ G) {v r : V} (hr : r ∈ cs.roots)
    (hreach : G.Reachable v r) : cs.distToRoots v ≤ G.dist v r := by
  classical
  simp only [distToRoots]
  have hmem : r ∈ cs.roots.filter fun x ↦ G.Reachable v x := mem_filter.mpr ⟨hr, hreach⟩
  have hne : (cs.roots.filter fun x ↦ G.Reachable v x).Nonempty := ⟨r, hmem⟩
  simp only [hne, ↓reduceDIte]; exact inf'_le _ hmem

theorem exists_mem_roots_dist_eq_distToRoots (cs : CoreSetup ℓ G) {v : V}
    (hex : ∃ r ∈ cs.roots, G.Reachable v r) :
    ∃ r ∈ cs.roots, G.Reachable v r ∧ G.dist v r = cs.distToRoots v := by
  classical
  obtain ⟨r₀, hr₀, hreach₀⟩ := hex
  have hne : (cs.roots.filter fun x ↦ G.Reachable v x).Nonempty :=
    ⟨r₀, mem_filter.mpr ⟨hr₀, hreach₀⟩⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_eq_inf' hne (G.dist v)
  rw [mem_filter] at hr_mem
  exact ⟨r, hr_mem.1, hr_mem.2, by simp only [distToRoots, hne, ↓reduceDIte, hr_eq]⟩

@[simp]
theorem distToRoots_eq_zero_of_mem_roots (cs : CoreSetup ℓ G) {r : V} (hr : r ∈ cs.roots) :
    cs.distToRoots r = 0 :=
  Nat.eq_zero_of_le_zero ((cs.distToRoots_le_of_reachable hr Reachable.rfl).trans_eq G.dist_self)

theorem pos_distToRoots_of_notMem_roots (cs : CoreSetup ℓ G) {v : V} (hv : v ∉ cs.roots)
    (hex : ∃ r ∈ cs.roots, G.Reachable v r) : 1 ≤ cs.distToRoots v := by
  obtain ⟨r, hr, hreach, hd⟩ := cs.exists_mem_roots_dist_eq_distToRoots hex
  have := hreach.pos_dist_of_ne fun heq ↦ hv (heq ▸ hr); omega

/-- Distance layer `D_i` (`i ≥ 1`) consisting of vertices in `remD` at minimum distance `i` from a
reachable root (`∅` for `i = 0`). -/
noncomputable def layerD (cs : CoreSetup ℓ G) (i : ℕ) : Finset V := by
  classical exact
    if i = 0 then ∅
    else cs.remD.filter fun v ↦ (∃ r ∈ cs.roots, G.Reachable v r) ∧ cs.distToRoots v = i

@[simp, grind =]
theorem layerD_zero (cs : CoreSetup ℓ G) : cs.layerD 0 = ∅ := by
  classical simp [layerD]

@[simp, grind =] theorem mem_layerD (cs : CoreSetup ℓ G) {i : ℕ} {v : V} :
    v ∈ cs.layerD i ↔
      i ≠ 0 ∧ v ∈ cs.remD ∧ (∃ r ∈ cs.roots, G.Reachable v r) ∧ cs.distToRoots v = i := by
  classical
  simp only [layerD]; split_ifs with hi
  · subst i; simp
  · simp [hi]

/-- Union `D = D_1 ∪ ⋯ ∪ D_{ℓ - 2}` of the active distance layers. -/
noncomputable def setD (cs : CoreSetup ℓ G) : Finset V :=
  (Finset.Icc 1 (ℓ - 2)).biUnion cs.layerD

theorem setD_def (cs : CoreSetup ℓ G) :
    cs.setD = (Finset.Icc 1 (ℓ - 2)).biUnion cs.layerD := by rfl

@[simp, grind =] theorem mem_setD (cs : CoreSetup ℓ G) {v : V} :
    v ∈ cs.setD ↔ ∃ i, (1 ≤ i ∧ i ≤ ℓ - 2) ∧ v ∈ cs.layerD i := by
  rw [setD_def, mem_biUnion]; simp only [mem_Icc]

theorem setD_subset_remD (cs : CoreSetup ℓ G) : cs.setD ⊆ cs.remD := fun _ hv ↦
  let ⟨_, _, hvL⟩ := cs.mem_setD.mp hv; (cs.mem_layerD.mp hvL).2.1

theorem mem_layerD_distToRoots_of_mem_setD (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    (1 ≤ cs.distToRoots v ∧ cs.distToRoots v ≤ ℓ - 2) ∧ v ∈ cs.layerD (cs.distToRoots v) := by
  obtain ⟨i, hi, hvL⟩ := cs.mem_setD.mp hv
  exact (cs.mem_layerD.mp hvL).2.2.2 ▸ ⟨hi, hvL⟩

private lemma exists_mem_roots_dist_lt_of_walk_to_core (cs : CoreSetup ℓ G) {v m : V}
    (hv : v ∈ cs.remD) (hm : m ∈ cs.core) (p : G.Walk v m) (hp : p.IsPath) :
    ∃ r ∈ cs.roots, G.Reachable v r ∧ G.dist v r + 1 ≤ p.length := by
  obtain ⟨b, B, _, hB_eq, hbM, hb_first, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support cs.core p ⟨m, p.end_mem_support, hm⟩
  have hBP : B.IsPath := (hB_eq ▸ hp).of_append_left
  have hBnil : ¬B.Nil := fun h ↦ (cs.mem_remD.mp hv).1 (h.eq ▸ hbM)
  let u := B.penultimate
  have hub_adj : G.Adj u b := B.adj_penultimate hBnil
  have huM : u ∉ cs.core := hb_first u (B.getVert_mem_support (B.length - 1)) hub_adj.ne
  have huA : u ∉ cs.setA := fun hu_in_A ↦ by
    have hd1 := (cs.mem_setA.mp hu_in_A).2.1
    let Q := B.dropLast
    have hQnil : ¬Q.Nil := fun h ↦ (cs.mem_remD.mp hv).2.1 (h.eq ▸ hu_in_A)
    have hpen_eq_b : Q.penultimate = b :=
      (adj_iff_of_degree_eq_one hd1 hub_adj _).mp (Q.adj_penultimate hQnil).symm
    have hpen_mem : Q.penultimate ∈ Q.support := Q.getVert_mem_support (Q.length - 1)
    rw [hpen_eq_b] at hpen_mem
    have hB_concat : B.dropLast.concat hub_adj = B := B.concat_dropLast hub_adj
    exact ((Walk.isPath_concat hub_adj).mp (hB_concat.symm ▸ hBP)).2 hpen_mem
  have hu_roots : u ∈ cs.roots := by
    by_cases hdeg : degCutoff ℓ ≤ G.degree u
    · exact cs.mem_roots.mpr (Or.inl (cs.mem_setB.mpr ⟨huM, hdeg⟩))
    · exact cs.mem_roots.mpr (Or.inr (cs.mem_setD0.mpr
        ⟨huM, huA, fun hB ↦ hdeg (cs.mem_setB.mp hB).2, b, hbM, hub_adj⟩))
  have hQlen := B.length_dropLast_add_one hBnil
  have hB_le_p : B.length ≤ p.length := by
    have := congrArg Walk.length hB_eq; rw [Walk.length_append] at this; omega
  exact ⟨u, hu_roots, B.dropLast.reachable,
    (Nat.add_le_add_right (G.dist_le B.dropLast) 1).trans (by omega)⟩

/-- In a `C_{2ℓ}`-saturated graph (`14 ≤ ℓ`), every vertex in `remD` reaches `roots` at distance
between `1` and `ℓ - 2`. -/
theorem distToRoots_bounds_of_mem_remD (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.remD) :
    (∃ r ∈ cs.roots, G.Reachable v r) ∧ 1 ≤ cs.distToRoots v ∧ cs.distToRoots v ≤ ℓ - 2 := by
  have : Nonempty V := ⟨v⟩
  have hconn : G.Connected := hG.connected_of_cycleGraph (by omega)
  have hex_reach : ∃ r ∈ cs.roots, G.Reachable v r := by
    obtain ⟨x, hxM | hxB⟩ := cs.exists_mem_core_or_setB
    · obtain ⟨p, hp, _⟩ := (hconn v x).exists_path_of_dist
      obtain ⟨r, hr, hreach, _⟩ := cs.exists_mem_roots_dist_lt_of_walk_to_core hv hxM p hp
      exact ⟨r, hr, hreach⟩
    · exact ⟨x, cs.mem_roots.mpr (Or.inl hxB), hconn v x⟩
  have hv_not_roots : v ∉ cs.roots := fun h ↦ by
    rcases cs.mem_roots.mp h with hB | hD0
    · exact (cs.mem_remD.mp hv).2.2.1 hB
    · exact (cs.mem_remD.mp hv).2.2.2 hD0
  refine ⟨hex_reach, cs.pos_distToRoots_of_notMem_roots hv_not_roots hex_reach, ?_⟩
  by_contra hgt
  have hdisj_core : Disjoint (ballFinset G (ℓ - 1) v) cs.core := by
    rw [Finset.disjoint_left]; intro m hm_ball hm_core
    obtain ⟨p, hp, hpd⟩ := (mem_ballFinset.mp hm_ball).1.exists_path_of_dist
    obtain ⟨r, hr, hreach, hlen⟩ := cs.exists_mem_roots_dist_lt_of_walk_to_core hv hm_core p hp
    have := cs.distToRoots_le_of_reachable hr hreach
    have := (mem_ballFinset.mp hm_ball).2; omega
  have hlow : IsLowDegBallCenter ℓ G v := fun x hx ↦ by
    by_contra hdeg; push Not at hdeg
    have hx_not_M : x ∉ cs.core :=
      Finset.disjoint_left.mp hdisj_core (ballFinset_mono (by omega : ℓ - 2 ≤ ℓ - 1) v hx)
    have hxB : x ∈ cs.roots := cs.mem_roots.mpr (Or.inl (cs.mem_setB.mpr ⟨hx_not_M, hdeg⟩))
    have := cs.distToRoots_le_of_reachable hxB (mem_ballFinset.mp hx).1
    have := (mem_ballFinset.mp hx).2; omega
  have hv_not_S : v ∉ cs.centers := fun hvS ↦
    (cs.mem_remD.mp hv).1 (cs.mem_core.mpr ⟨v, hvS, self_mem_ballFinset G (ℓ - 1) v⟩)
  rw [cs.core_def] at hdisj_core
  exact cs.maximal_centers v hlow hv_not_S hdisj_core

theorem layerD_eq_empty_of_ge (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {i : ℕ} (hi : ℓ - 1 ≤ i) :
    cs.layerD i = ∅ := by
  ext v; simp only [notMem_empty, iff_false]; intro hvL
  obtain ⟨_, hvR, _, hd⟩ := cs.mem_layerD.mp hvL
  have := (cs.distToRoots_bounds_of_mem_remD hℓ hG hvR).2.2; omega

theorem setD_eq_remD (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) : cs.setD = cs.remD := by
  ext v; refine ⟨fun h ↦ cs.setD_subset_remD h, fun hv ↦ ?_⟩
  obtain ⟨hex, h1, h2⟩ := cs.distToRoots_bounds_of_mem_remD hℓ hG hv
  exact cs.mem_setD.mpr ⟨cs.distToRoots v, ⟨h1, h2⟩,
    cs.mem_layerD.mpr ⟨by omega, hv, hex, rfl⟩⟩

theorem univ_eq_partition (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    cs.core ∪ cs.setA ∪ cs.setB ∪ cs.setD0 ∪ cs.setD = Finset.univ := by
  ext v; simp only [mem_union, mem_univ, iff_true]
  by_cases hM : v ∈ cs.core; · exact Or.inl (Or.inl (Or.inl (Or.inl hM)))
  by_cases hA : v ∈ cs.setA; · exact Or.inl (Or.inl (Or.inl (Or.inr hA)))
  by_cases hB : v ∈ cs.setB; · exact Or.inl (Or.inl (Or.inr hB))
  by_cases hD0 : v ∈ cs.setD0; · exact Or.inl (Or.inr hD0)
  rw [cs.setD_eq_remD hℓ hG]; exact Or.inr (cs.mem_remD.mpr ⟨hM, hA, hB, hD0⟩)

theorem pairwiseDisjoint_layerD (cs : CoreSetup ℓ G) :
    (Set.univ : Set ℕ).PairwiseDisjoint cs.layerD := fun _ _ _ _ hij ↦
  Finset.disjoint_left.mpr fun _ hvi hvj ↦
    hij ((cs.mem_layerD.mp hvi).2.2.2.symm.trans (cs.mem_layerD.mp hvj).2.2.2)

/-! #### Canonical Black Parent Forest and Gray Half-Edges -/

theorem exists_mem_roots_adj_of_mem_layerD_one (cs : CoreSetup ℓ G) {v : V}
    (hv : v ∈ cs.layerD 1) : ∃ r ∈ cs.roots, G.Adj v r := by
  obtain ⟨_, _, hex, hd1⟩ := cs.mem_layerD.mp hv
  obtain ⟨r, hr, hreach, hdr⟩ := cs.exists_mem_roots_dist_eq_distToRoots hex
  obtain ⟨p, _, hpl⟩ := hreach.exists_path_of_dist
  exact ⟨r, hr, p.adj_of_length_eq_one (by omega)⟩

theorem exists_mem_layerD_sub_one_adj_of_mem_layerD (cs : CoreSetup ℓ G) {i : ℕ}
    (hi : 2 ≤ i) {v : V} (hv : v ∈ cs.layerD i) :
    ∃ w ∈ cs.layerD (i - 1), G.Adj v w := by
  obtain ⟨_, hvR, hex, hdi⟩ := cs.mem_layerD.mp hv
  obtain ⟨hvM, hvA, hvB, hvD0⟩ := cs.mem_remD.mp hvR
  obtain ⟨r, hr, hreach, hdr⟩ := cs.exists_mem_roots_dist_eq_distToRoots hex
  obtain ⟨p, _, hpl⟩ := hreach.exists_path_of_dist
  have hpnil : ¬p.Nil := fun h ↦ by have := h.length_eq_zero; omega
  let w := p.snd
  have hvw : G.Adj v w := p.adj_snd hpnil
  have hw_reach_r : G.Reachable w r := p.tail.reachable
  have hdw_le : cs.distToRoots w ≤ i - 1 :=
    (cs.distToRoots_le_of_reachable hr hw_reach_r).trans
      ((G.dist_le p.tail).trans (by rw [Walk.length_tail]; omega))
  have hdw_ge : i - 1 ≤ cs.distToRoots w := by
    obtain ⟨r', hr', hwr', hd'⟩ := cs.exists_mem_roots_dist_eq_distToRoots ⟨r, hr, hw_reach_r⟩
    obtain ⟨q, _, hql⟩ := hwr'.exists_path_of_dist
    have hv_le := (cs.distToRoots_le_of_reachable hr' (Walk.cons hvw q).reachable).trans
      (G.dist_le (Walk.cons hvw q))
    rw [Walk.length_cons, hql, hd', hdi] at hv_le; omega
  have hdw_eq : cs.distToRoots w = i - 1 := by omega
  have hw_not_roots : w ∉ cs.roots := fun hwr ↦ by
    have := cs.distToRoots_eq_zero_of_mem_roots hwr; omega
  have hw_not_M : w ∉ cs.core := fun hwM ↦
    hvD0 (cs.mem_setD0.mpr ⟨hvM, hvA, hvB, w, hwM, hvw⟩)
  have hw_not_A : w ∉ cs.setA := fun hwA ↦ by
    obtain ⟨_, hd1, m, hm, hwm⟩ := cs.mem_setA.mp hwA
    exact hvM (((adj_iff_of_degree_eq_one hd1 hwm v).mp hvw.symm) ▸ hm)
  exact ⟨w, cs.mem_layerD.mpr ⟨by omega, cs.mem_remD.mpr
    ⟨hw_not_M, hw_not_A, fun h ↦ hw_not_roots (cs.mem_roots.mpr (Or.inl h)),
      fun h ↦ hw_not_roots (cs.mem_roots.mpr (Or.inr h))⟩,
    ⟨r, hr, hw_reach_r⟩, hdw_eq⟩, hvw⟩

/-- Canonical designated black parent of `v`: in `M` for `v ∈ D_0`, in `B ∪ D_0` for `v ∈ D_1`,
in `D_{i - 1}` for `v ∈ D_i` (`2 ≤ i ≤ ℓ - 2`), and `none` otherwise. -/
noncomputable def blackParent (cs : CoreSetup ℓ G) (v : V) : Option V :=
  let target : Finset V :=
    if v ∈ cs.setD0 then cs.core
    else if v ∈ cs.setD then
      if cs.distToRoots v = 1 then cs.roots else cs.layerD (cs.distToRoots v - 1)
    else ∅
  if h : ∃ u ∈ target, G.Adj v u then some h.choose else none

theorem blackParent_def (cs : CoreSetup ℓ G) (v : V) :
    cs.blackParent v = (let target : Finset V :=
        if v ∈ cs.setD0 then cs.core
        else if v ∈ cs.setD then
          if cs.distToRoots v = 1 then cs.roots else cs.layerD (cs.distToRoots v - 1)
        else ∅
      if h : ∃ u ∈ target, G.Adj v u then some h.choose else none) := by rfl

theorem exists_blackParent_of_mem_setD0 (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD0) :
    ∃ m ∈ cs.core, cs.blackParent v = some m ∧ G.Adj v m := by
  have hex : ∃ u ∈ cs.core, G.Adj v u := (cs.mem_setD0.mp hv).2.2.2
  rw [blackParent_def]; simp only [hv, ↓reduceIte, hex, ↓reduceDIte]
  exact ⟨hex.choose, hex.choose_spec.1, rfl, hex.choose_spec.2⟩

theorem exists_blackParent_of_mem_layerD_one (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) {v : V}
    (hv : v ∈ cs.layerD 1) : ∃ r ∈ cs.roots, cs.blackParent v = some r ∧ G.Adj v r := by
  have hvD : v ∈ cs.setD := cs.mem_setD.mpr ⟨1, ⟨le_rfl, by omega⟩, hv⟩
  have hv0 : v ∉ cs.setD0 := (cs.mem_remD.mp (cs.setD_subset_remD hvD)).2.2.2
  have hd1 : cs.distToRoots v = 1 := (cs.mem_layerD.mp hv).2.2.2
  have hex : ∃ u ∈ cs.roots, G.Adj v u := cs.exists_mem_roots_adj_of_mem_layerD_one hv
  rw [blackParent_def]; simp only [hv0, hvD, hd1, ↓reduceIte, hex, ↓reduceDIte]
  exact ⟨hex.choose, hex.choose_spec.1, rfl, hex.choose_spec.2⟩

theorem exists_blackParent_of_mem_layerD_ge_two (cs : CoreSetup ℓ G) {i : ℕ} (hi1 : 2 ≤ i)
    (hi2 : i ≤ ℓ - 2) {v : V} (hv : v ∈ cs.layerD i) :
    ∃ w ∈ cs.layerD (i - 1), cs.blackParent v = some w ∧ G.Adj v w := by
  have hvD : v ∈ cs.setD := cs.mem_setD.mpr ⟨i, ⟨by omega, hi2⟩, hv⟩
  have hv0 : v ∉ cs.setD0 := (cs.mem_remD.mp (cs.setD_subset_remD hvD)).2.2.2
  have hdi : cs.distToRoots v = i := (cs.mem_layerD.mp hv).2.2.2
  have hi_ne1 : i ≠ 1 := by omega
  have hex : ∃ u ∈ cs.layerD (i - 1), G.Adj v u :=
    cs.exists_mem_layerD_sub_one_adj_of_mem_layerD hi1 hv
  rw [blackParent_def]; simp only [hv0, hvD, hdi, hi_ne1, ↓reduceIte, hex, ↓reduceDIte]
  exact ⟨hex.choose, hex.choose_spec.1, rfl, hex.choose_spec.2⟩

theorem blackParent_eq_none_iff (cs : CoreSetup ℓ G) {v : V} :
    cs.blackParent v = none ↔ v ∉ cs.setD0 ∧ v ∉ cs.setD := by
  refine ⟨fun hn ↦ ⟨fun hv0 ↦ ?_, fun hvD ↦ ?_⟩, fun ⟨hv0, hvD⟩ ↦ ?_⟩
  · obtain ⟨m, _, hm, _⟩ := cs.exists_blackParent_of_mem_setD0 hv0
    rw [hm] at hn; simp at hn
  · obtain ⟨⟨h1, h2⟩, hvL⟩ := cs.mem_layerD_distToRoots_of_mem_setD hvD
    by_cases hd1 : cs.distToRoots v = 1
    · obtain ⟨r, _, hr, _⟩ := cs.exists_blackParent_of_mem_layerD_one (by omega) (hd1 ▸ hvL)
      rw [hr] at hn; simp at hn
    · obtain ⟨w, _, hw, _⟩ := cs.exists_blackParent_of_mem_layerD_ge_two (by omega) h2 hvL
      rw [hw] at hn; simp at hn
  · rw [blackParent_def]; simp [hv0, hvD]

theorem adj_of_blackParent_eq_some (cs : CoreSetup ℓ G) {v u : V}
    (hp : cs.blackParent v = some u) : G.Adj v u := by
  rw [blackParent_def] at hp; dsimp only at hp
  generalize (if v ∈ cs.setD0 then cs.core else if v ∈ cs.setD then
    if cs.distToRoots v = 1 then cs.roots else cs.layerD (cs.distToRoots v - 1) else ∅) = S at hp
  split_ifs at hp with hex
  exact Option.some.inj hp ▸ hex.choose_spec.2

private noncomputable def blackRank (cs : CoreSetup ℓ G) (v : V) : ℕ :=
  if v ∈ cs.setD0 then 1 else if v ∈ cs.setD then 1 + cs.distToRoots v else 0

private lemma blackRank_lt_of_blackParent_eq_some (cs : CoreSetup ℓ G) {v u : V}
    (hp : cs.blackParent v = some u) : cs.blackRank u < cs.blackRank v := by
  by_cases hv0 : v ∈ cs.setD0
  · obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hv0
    cases Option.some.inj (hm_eq.symm.trans hp)
    have hu0 : u ∉ cs.setD0 := fun h ↦ (cs.mem_setD0.mp h).1 hmM
    have huD : u ∉ cs.setD := fun h ↦ (cs.mem_remD.mp (cs.setD_subset_remD h)).1 hmM
    simp [blackRank, hv0, hu0, huD]
  · have hvD : v ∈ cs.setD := by
      by_contra hvD; rw [cs.blackParent_eq_none_iff.mpr ⟨hv0, hvD⟩] at hp; simp at hp
    obtain ⟨⟨h1, h2⟩, hvL⟩ := cs.mem_layerD_distToRoots_of_mem_setD hvD
    by_cases hd1 : cs.distToRoots v = 1
    · obtain ⟨r, hr, hr_eq, _⟩ := cs.exists_blackParent_of_mem_layerD_one (by omega) (hd1 ▸ hvL)
      cases Option.some.inj (hr_eq.symm.trans hp)
      have huD : u ∉ cs.setD := fun h ↦ by
        rcases cs.mem_roots.mp hr with hB | hD0
        · exact (cs.mem_remD.mp (cs.setD_subset_remD h)).2.2.1 hB
        · exact (cs.mem_remD.mp (cs.setD_subset_remD h)).2.2.2 hD0
      simp only [blackRank, hv0, hvD, hd1, huD, ↓reduceIte]; split_ifs <;> omega
    · obtain ⟨w, hwL, hw_eq, _⟩ := cs.exists_blackParent_of_mem_layerD_ge_two (by omega) h2 hvL
      cases Option.some.inj (hw_eq.symm.trans hp)
      have huD : u ∈ cs.setD := cs.mem_setD.mpr ⟨cs.distToRoots v - 1, ⟨by omega, by omega⟩, hwL⟩
      have hu0 : u ∉ cs.setD0 := (cs.mem_remD.mp (cs.setD_subset_remD huD)).2.2.2
      have hdu : cs.distToRoots u = cs.distToRoots v - 1 := (cs.mem_layerD.mp hwL).2.2.2
      simp only [blackRank, hv0, hvD, hu0, huD, ↓reduceIte, hdu]; omega

/-- The set of designated black edges of `G`. -/
noncomputable def blackEdges (cs : CoreSetup ℓ G) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ v u : V, cs.blackParent v = some u ∧ e = s(v, u)

theorem blackEdges_def (cs : CoreSetup ℓ G) :
    cs.blackEdges =
      G.edgeFinset.filter fun e ↦ ∃ v u : V, cs.blackParent v = some u ∧ e = s(v, u) := by rfl

@[simp, grind =] theorem mem_blackEdges (cs : CoreSetup ℓ G) {e : Sym2 V} :
    e ∈ cs.blackEdges ↔ ∃ v u : V, cs.blackParent v = some u ∧ e = s(v, u) := by
  rw [blackEdges_def, mem_filter, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun ⟨v, u, hp, he⟩ ↦ ⟨he ▸ cs.adj_of_blackParent_eq_some hp, v, u, hp, he⟩⟩

theorem blackEdges_subset_edgeFinset (cs : CoreSetup ℓ G) : cs.blackEdges ⊆ G.edgeFinset := by
  rw [blackEdges_def]; exact filter_subset _ _

/-- The set of gray edges `E(G) \ blackEdges`. -/
noncomputable def grayEdges (cs : CoreSetup ℓ G) : Finset (Sym2 V) :=
  G.edgeFinset \ cs.blackEdges

theorem grayEdges_def (cs : CoreSetup ℓ G) : cs.grayEdges = G.edgeFinset \ cs.blackEdges := by rfl

@[simp, grind =] theorem mem_grayEdges (cs : CoreSetup ℓ G) {e : Sym2 V} :
    e ∈ cs.grayEdges ↔ e ∈ G.edgeFinset ∧ e ∉ cs.blackEdges := by
  rw [grayEdges_def]; exact mem_sdiff

theorem grayEdges_subset_edgeFinset (cs : CoreSetup ℓ G) : cs.grayEdges ⊆ G.edgeFinset := by
  rw [grayEdges_def]; exact sdiff_subset

/-- Number `g(v)` of gray edges (equivalently gray half-edges) incident with `v`. -/
noncomputable def grayDeg (cs : CoreSetup ℓ G) (v : V) : ℕ :=
  (cs.grayEdges.filter fun e ↦ v ∈ e).card

theorem grayDeg_def (cs : CoreSetup ℓ G) (v : V) :
    cs.grayDeg v = (cs.grayEdges.filter fun e ↦ v ∈ e).card := by rfl

@[simp, grind =] theorem grayDeg_apply (cs : CoreSetup ℓ G) (v : V) :
    cs.grayDeg v = (cs.grayEdges.filter fun e ↦ v ∈ e).card := by rfl

end CoreSetup

/-- Pendant-indicator function `ε(v)` on vertices of `G`: `0` if `deg_G(v) = 1`, `1` if
`deg_G(v) ≥ 2` and `v` has no degree-one neighbor, and `2` otherwise. -/
noncomputable def epsVal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  if G.degree v = 1 then 0
  else if 2 ≤ G.degree v ∧ ∀ w : V, G.Adj v w → G.degree w ≠ 1 then 1 else 2

theorem epsVal_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    epsVal G v = (if G.degree v = 1 then 0
      else if 2 ≤ G.degree v ∧ ∀ w : V, G.Adj v w → G.degree w ≠ 1 then 1 else 2) := by rfl

@[simp, grind =]
theorem epsVal_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    epsVal G v = (if G.degree v = 1 then 0
      else if 2 ≤ G.degree v ∧ ∀ w : V, G.Adj v w → G.degree w ≠ 1 then 1 else 2) := by rfl

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_blackEdges (cs : CoreSetup ℓ G) :
    cs.blackEdges.card = (cs.setD0 ∪ cs.setD).card := by
  have hbij : ∀ v ∈ cs.setD0 ∪ cs.setD, ∃ u : V, cs.blackParent v = some u := fun v hv ↦ by
    by_contra hnone; push Not at hnone
    obtain ⟨hv0, hvD⟩ :=
      cs.blackParent_eq_none_iff.mp (Option.eq_none_iff_forall_not_mem.mpr hnone)
    exact (mem_union.mp hv).elim hv0 hvD
  let f : (v : V) → v ∈ cs.setD0 ∪ cs.setD → Sym2 V := fun v hv ↦ s(v, (hbij v hv).choose)
  refine (Finset.card_bij f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
  · exact cs.mem_blackEdges.mpr ⟨v, (hbij v hv).choose, (hbij v hv).choose_spec, rfl⟩
  · dsimp only [f] at heq
    have hr₁ := cs.blackRank_lt_of_blackParent_eq_some (hbij v₁ hv₁).choose_spec
    have hr₂ := cs.blackRank_lt_of_blackParent_eq_some (hbij v₂ hv₂).choose_spec
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · rw [← h1] at hr₂; rw [h2] at hr₁; omega
  · obtain ⟨v, u, hp, rfl⟩ := cs.mem_blackEdges.mp he
    have hv : v ∈ cs.setD0 ∪ cs.setD := by
      by_contra hnot; rw [mem_union, not_or] at hnot
      rw [cs.blackParent_eq_none_iff.mpr hnot] at hp; simp at hp
    exact ⟨v, hv, by dsimp only [f]; rw [Option.some.inj ((hbij v hv).choose_spec.symm.trans hp)]⟩

theorem card_edgeFinset_eq_card_blackEdges_add_card_grayEdges (cs : CoreSetup ℓ G) :
    G.edgeFinset.card = cs.blackEdges.card + cs.grayEdges.card := by
  rw [grayEdges_def, card_sdiff_of_subset cs.blackEdges_subset_edgeFinset]
  have := card_le_card cs.blackEdges_subset_edgeFinset; omega

theorem sum_grayDeg_eq_two_mul_card_grayEdges (cs : CoreSetup ℓ G) :
    (∑ v : V, cs.grayDeg v) = 2 * cs.grayEdges.card := by
  simp only [grayDeg_def, card_filter]; rw [sum_comm]
  have heach : ∀ e ∈ cs.grayEdges, (∑ v : V, if v ∈ e then 1 else 0) = 2 := fun e he ↦ by
    have hnd :=
      G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset he))
    have hflt : (Finset.univ.filter fun v : V ↦ v ∈ e) = e.toFinset := by ext v; simp
    rw [← card_filter, hflt, Sym2.card_toFinset_of_not_isDiag e hnd]
  rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_comm]

/-! #### Rooted Black Subtrees, Vertex Weights, and Overweight Accounting -/

/-- `k`-fold iteration of `cs.blackParent` starting at `x`. -/
noncomputable def parentIter (cs : CoreSetup ℓ G) : ℕ → V → Option V
  | 0, x => some x
  | k + 1, x => (cs.parentIter k x).bind cs.blackParent

@[simp, grind =]
theorem parentIter_zero (cs : CoreSetup ℓ G) (x : V) : cs.parentIter 0 x = some x := by rfl

@[simp, grind =]
theorem parentIter_succ (cs : CoreSetup ℓ G) (k : ℕ) (x : V) :
    cs.parentIter (k + 1) x = (cs.parentIter k x).bind cs.blackParent := by rfl

private lemma parentIter_mem_layerD_of_lt (cs : CoreSetup ℓ G) {x : V} (hx : x ∈ cs.setD) :
    ∀ k : ℕ, k < cs.distToRoots x →
      ∃ y ∈ cs.layerD (cs.distToRoots x - k), cs.parentIter k x = some y := by
  obtain ⟨⟨h1, h2⟩, hxL⟩ := cs.mem_layerD_distToRoots_of_mem_setD hx
  intro k; induction k with
  | zero => exact fun _ ↦ ⟨x, by simpa using hxL, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨y, hyL, hy_eq⟩ := ih (by omega)
    obtain ⟨w, hwL, hw_eq, _⟩ :=
      cs.exists_blackParent_of_mem_layerD_ge_two (by omega) (by omega) hyL
    have hsub : cs.distToRoots x - k - 1 = cs.distToRoots x - (k + 1) := by omega
    exact ⟨w, hsub ▸ hwL, by simp [hy_eq, hw_eq]⟩

theorem exists_mem_roots_parentIter_distToRoots (cs : CoreSetup ℓ G) {x : V} (hx : x ∈ cs.setD) :
    ∃ r ∈ cs.roots, cs.parentIter (cs.distToRoots x) x = some r := by
  obtain ⟨⟨h1, h2⟩, _⟩ := cs.mem_layerD_distToRoots_of_mem_setD hx
  obtain ⟨y, hyL, hy_eq⟩ := cs.parentIter_mem_layerD_of_lt hx (cs.distToRoots x - 1) (by omega)
  have hsub1 : cs.distToRoots x - (cs.distToRoots x - 1) = 1 := by omega
  obtain ⟨r, hr, hr_eq, _⟩ := cs.exists_blackParent_of_mem_layerD_one (by omega) (hsub1 ▸ hyL)
  have hstep : cs.distToRoots x - 1 + 1 = cs.distToRoots x := by omega
  exact ⟨r, hr, by rw [← hstep, parentIter_succ, hy_eq]; simp [hr_eq]⟩

private lemma parentIter_notMem_setD_of_ge (cs : CoreSetup ℓ G) {x : V} (hx : x ∈ cs.setD) :
    ∀ k : ℕ, cs.distToRoots x ≤ k → ∀ v ∈ cs.setD, cs.parentIter k x ≠ some v := by
  obtain ⟨r, hr, hr_eq⟩ := cs.exists_mem_roots_parentIter_distToRoots hx
  suffices h : ∀ d : ℕ, ∀ v ∈ cs.setD, cs.parentIter (cs.distToRoots x + d) x ≠ some v by
    intro k hk v hv
    have hk_eq : k = cs.distToRoots x + (k - cs.distToRoots x) := by omega
    exact hk_eq ▸ h _ v hv
  intro d; induction d with
  | zero =>
    intro v hv heq; rw [Nat.add_zero, hr_eq] at heq; cases Option.some.inj heq
    rcases cs.mem_roots.mp hr with hB | hD0
    · exact (cs.mem_remD.mp (cs.setD_subset_remD hv)).2.2.1 hB
    · exact (cs.mem_remD.mp (cs.setD_subset_remD hv)).2.2.2 hD0
  | succ d ih =>
    intro v hv heq; rw [Nat.add_succ, parentIter_succ] at heq
    cases hprev : cs.parentIter (cs.distToRoots x + d) x with
    | none => rw [hprev] at heq; simp at heq
    | some z =>
      rw [hprev] at heq; simp only [Option.bind] at heq
      have hlt := cs.blackRank_lt_of_blackParent_eq_some heq
      have hrv : 2 ≤ cs.blackRank v := by
        have hv0 : v ∉ cs.setD0 := (cs.mem_remD.mp (cs.setD_subset_remD hv)).2.2.2
        have hd1 := (cs.mem_layerD_distToRoots_of_mem_setD hv).1.1
        simp only [blackRank, hv0, hv, ↓reduceIte]; omega
      have hzD : z ∉ cs.setD := fun hz ↦ ih z hz hprev
      have hrz : cs.blackRank z ≤ 1 := by
        by_cases hz0 : z ∈ cs.setD0 <;> simp [blackRank, hz0, hzD]
      omega

/-- Vertex set `P_x` of the unique black-edge path from `x ∈ D` up to `D_1` (`∅` for `x ∉ D`). -/
noncomputable def blackPathSet (cs : CoreSetup ℓ G) (x : V) : Finset V := by
  classical exact
    if x ∈ cs.setD then cs.setD.filter fun v ↦ ∃ k : ℕ, cs.parentIter k x = some v else ∅

@[simp, grind =] theorem mem_blackPathSet (cs : CoreSetup ℓ G) {x v : V} :
    v ∈ cs.blackPathSet x ↔
      x ∈ cs.setD ∧ v ∈ cs.setD ∧ ∃ k : ℕ, cs.parentIter k x = some v := by
  classical simp only [blackPathSet]; split_ifs with hx <;> simp [hx]

theorem card_blackPathSet_of_mem_setD (cs : CoreSetup ℓ G) {x : V} (hx : x ∈ cs.setD) :
    (cs.blackPathSet x).card = cs.distToRoots x := by
  let f : (k : ℕ) → k ∈ Finset.range (cs.distToRoots x) → V :=
    fun k hk ↦ (cs.parentIter_mem_layerD_of_lt hx k (mem_range.mp hk)).choose
  refine (Finset.card_bij f (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun v hv ↦ ?_)).symm.trans (card_range _)
  · have hspec := (cs.parentIter_mem_layerD_of_lt hx k (mem_range.mp hk)).choose_spec
    have hk_lt := mem_range.mp hk; have hx_le := (cs.mem_layerD_distToRoots_of_mem_setD hx).1.2
    exact cs.mem_blackPathSet.mpr ⟨hx,
      cs.mem_setD.mpr ⟨cs.distToRoots x - k, ⟨by omega, by omega⟩, hspec.1⟩, k, hspec.2⟩
  · have h₁ := (cs.parentIter_mem_layerD_of_lt hx k₁ (mem_range.mp hk₁)).choose_spec.1
    have h₂ := (cs.parentIter_mem_layerD_of_lt hx k₂ (mem_range.mp hk₂)).choose_spec.1
    have hd₁ := (cs.mem_layerD.mp h₁).2.2.2; have hd₂ := (cs.mem_layerD.mp h₂).2.2.2
    dsimp only [f] at heq; rw [heq] at hd₁
    have := mem_range.mp hk₁; have := mem_range.mp hk₂; omega
  · obtain ⟨_, hvD, k, hk_eq⟩ := cs.mem_blackPathSet.mp hv
    have hk_lt : k < cs.distToRoots x := by
      by_contra hk_ge; push Not at hk_ge
      exact cs.parentIter_notMem_setD_of_ge hx k hk_ge v hvD hk_eq
    have hsp := (cs.parentIter_mem_layerD_of_lt hx k hk_lt).choose_spec.2
    exact ⟨k, mem_range.mpr hk_lt, Option.some.inj (hsp.symm.trans hk_eq)⟩

/-- Vertex set `V(T_v) = {x ∈ D | v ∈ P_x}` of the rooted black subtree at `v ∈ D`. -/
noncomputable def subtreeVerts (cs : CoreSetup ℓ G) (v : V) : Finset V :=
  if v ∈ cs.setD then cs.setD.filter fun x ↦ v ∈ cs.blackPathSet x else ∅

theorem subtreeVerts_def (cs : CoreSetup ℓ G) (v : V) :
    cs.subtreeVerts v =
      if v ∈ cs.setD then cs.setD.filter fun x ↦ v ∈ cs.blackPathSet x else ∅ := by rfl

@[simp, grind =] theorem mem_subtreeVerts (cs : CoreSetup ℓ G) {v x : V} :
    x ∈ cs.subtreeVerts v ↔
      v ∈ cs.setD ∧ x ∈ cs.setD ∧ ∃ k : ℕ, cs.parentIter k x = some v := by
  rw [subtreeVerts_def]; split_ifs with hv <;> simp [hv]

theorem self_mem_subtreeVerts (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    v ∈ cs.subtreeVerts v := cs.mem_subtreeVerts.mpr ⟨hv, hv, 0, rfl⟩

/-- Children `N_{T_v}(v) = {x ∈ D | blackParent x = some v}` of `v` in `T_v`. -/
noncomputable def treeChildren (cs : CoreSetup ℓ G) (v : V) : Finset V :=
  if v ∈ cs.setD then cs.setD.filter fun x ↦ cs.blackParent x = some v else ∅

theorem treeChildren_def (cs : CoreSetup ℓ G) (v : V) :
    cs.treeChildren v =
      if v ∈ cs.setD then cs.setD.filter fun x ↦ cs.blackParent x = some v else ∅ := by rfl

@[simp, grind =] theorem mem_treeChildren (cs : CoreSetup ℓ G) {v x : V} :
    x ∈ cs.treeChildren v ↔ v ∈ cs.setD ∧ x ∈ cs.setD ∧ cs.blackParent x = some v := by
  rw [treeChildren_def]; split_ifs with hv <;> simp [hv]

/-- Total gray half-edge count `g(T_v) = ∑_{x ∈ V(T_v)} g(x)` on `T_v`. -/
noncomputable def subtreeGray (cs : CoreSetup ℓ G) (v : V) : ℕ :=
  ∑ x ∈ cs.subtreeVerts v, cs.grayDeg x

theorem subtreeGray_def (cs : CoreSetup ℓ G) (v : V) :
    cs.subtreeGray v = ∑ x ∈ cs.subtreeVerts v, cs.grayDeg x := by rfl

@[simp, grind =] theorem subtreeGray_apply (cs : CoreSetup ℓ G) (v : V) :
    cs.subtreeGray v = ∑ x ∈ cs.subtreeVerts v, cs.grayDeg x := by rfl

/-- Distributed gray edge-weight `wt(v) = (g(T_v) + (ℓ - 2 - i) g(v)) α` for `v ∈ D_i`. -/
noncomputable def vertexWeight (cs : CoreSetup ℓ G) (v : V) : ℝ :=
  ((cs.subtreeGray v : ℝ) + ((ℓ - 2 - cs.distToRoots v : ℕ) : ℝ) * (cs.grayDeg v : ℝ)) *
    alphaVal ℓ

theorem vertexWeight_def (cs : CoreSetup ℓ G) (v : V) :
    cs.vertexWeight v =
      ((cs.subtreeGray v : ℝ) + ((ℓ - 2 - cs.distToRoots v : ℕ) : ℝ) * (cs.grayDeg v : ℝ)) *
        alphaVal ℓ := by rfl

@[simp, grind =] theorem vertexWeight_apply (cs : CoreSetup ℓ G) (v : V) :
    cs.vertexWeight v =
      ((cs.subtreeGray v : ℝ) + ((ℓ - 2 - cs.distToRoots v : ℕ) : ℝ) * (cs.grayDeg v : ℝ)) *
        alphaVal ℓ := by rfl

/-- Overweight `β(T_v) = ∑_{x ∈ V(T_v)} (wt(x) - α)` of `T_v`. -/
noncomputable def treeBeta (cs : CoreSetup ℓ G) (v : V) : ℝ :=
  ∑ x ∈ cs.subtreeVerts v, (cs.vertexWeight x - alphaVal ℓ)

theorem treeBeta_def (cs : CoreSetup ℓ G) (v : V) :
    cs.treeBeta v = ∑ x ∈ cs.subtreeVerts v, (cs.vertexWeight x - alphaVal ℓ) := by rfl

@[simp, grind =] theorem treeBeta_apply (cs : CoreSetup ℓ G) (v : V) :
    cs.treeBeta v = ∑ x ∈ cs.subtreeVerts v, (cs.vertexWeight x - alphaVal ℓ) := by rfl

theorem subtreeVerts_eq_insert_biUnion (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    cs.subtreeVerts v = insert v ((cs.treeChildren v).biUnion cs.subtreeVerts) ∧
      v ∉ (cs.treeChildren v).biUnion cs.subtreeVerts ∧
      (cs.treeChildren v : Set V).PairwiseDisjoint cs.subtreeVerts := by
  have hdist_iter : ∀ {x z : V} {k : ℕ}, x ∈ cs.setD → z ∈ cs.setD →
      cs.parentIter k x = some z → cs.distToRoots z + k = cs.distToRoots x := by
    intro x z k hxD hzD heq
    have hk_lt : k < cs.distToRoots x := by
      by_contra hk_ge; push Not at hk_ge
      exact cs.parentIter_notMem_setD_of_ge hxD k hk_ge z hzD heq
    obtain ⟨y, hyL, hy_eq⟩ := cs.parentIter_mem_layerD_of_lt hxD k hk_lt
    cases Option.some.inj (hy_eq.symm.trans heq)
    have := (cs.mem_layerD.mp hyL).2.2.2; omega
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [mem_insert, mem_biUnion]; constructor
    · intro hx
      obtain ⟨_, hxD, k, hk_eq⟩ := cs.mem_subtreeVerts.mp hx
      cases k with
      | zero => exact Or.inl (Option.some.inj hk_eq)
      | succ m =>
        rw [parentIter_succ] at hk_eq
        cases hm_eq : cs.parentIter m x with
        | none => rw [hm_eq] at hk_eq; simp at hk_eq
        | some y =>
          rw [hm_eq] at hk_eq; simp only [Option.bind] at hk_eq
          have hm_lt : m < cs.distToRoots x := by
            have hk_lt : m + 1 < cs.distToRoots x := by
              by_contra hge; push Not at hge
              exact cs.parentIter_notMem_setD_of_ge hxD (m + 1) hge v hv
                (by rw [parentIter_succ, hm_eq]; simp [hk_eq])
            omega
          obtain ⟨y', hy'L, hy'_eq⟩ := cs.parentIter_mem_layerD_of_lt hxD m hm_lt
          cases Option.some.inj (hy'_eq.symm.trans hm_eq)
          have hx_le := (cs.mem_layerD_distToRoots_of_mem_setD hxD).1.2
          have hyD : y ∈ cs.setD :=
            cs.mem_setD.mpr ⟨cs.distToRoots x - m, ⟨by omega, by omega⟩, hy'L⟩
          exact Or.inr ⟨y, cs.mem_treeChildren.mpr ⟨hv, hyD, hk_eq⟩,
            cs.mem_subtreeVerts.mpr ⟨hyD, hxD, m, hm_eq⟩⟩
    · rintro (rfl | ⟨y, hyC, hxT⟩)
      · exact cs.self_mem_subtreeVerts hv
      · obtain ⟨_, hyD, hyp⟩ := cs.mem_treeChildren.mp hyC
        obtain ⟨_, hxD, m, hxm⟩ := cs.mem_subtreeVerts.mp hxT
        exact cs.mem_subtreeVerts.mpr ⟨hv, hxD, m + 1, by rw [parentIter_succ, hxm]; simp [hyp]⟩
  · intro hv_mem
    obtain ⟨y, hyC, hvT⟩ := mem_biUnion.mp hv_mem
    obtain ⟨_, hyD, hyp⟩ := cs.mem_treeChildren.mp hyC
    obtain ⟨_, _, m, hvm⟩ := cs.mem_subtreeVerts.mp hvT
    have := hdist_iter hv hyD hvm
    have := hdist_iter hyD hv (by rw [parentIter_succ, parentIter_zero]; simp [hyp])
    omega
  · intro y₁ hy₁ y₂ hy₂ hne
    change Disjoint (cs.subtreeVerts y₁) (cs.subtreeVerts y₂)
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨_, hy₁D, hyp₁⟩ := cs.mem_treeChildren.mp hy₁
    obtain ⟨_, hy₂D, hyp₂⟩ := cs.mem_treeChildren.mp hy₂
    obtain ⟨_, hxD, m₁, hxm₁⟩ := cs.mem_subtreeVerts.mp hx₁
    obtain ⟨_, _, m₂, hxm₂⟩ := cs.mem_subtreeVerts.mp hx₂
    have := hdist_iter hxD hy₁D hxm₁; have := hdist_iter hxD hy₂D hxm₂
    have := hdist_iter hy₁D hv (by rw [parentIter_succ, parentIter_zero]; simp [hyp₁])
    have := hdist_iter hy₂D hv (by rw [parentIter_succ, parentIter_zero]; simp [hyp₂])
    have hm_eq : m₁ = m₂ := by omega
    subst m₁; exact hne (Option.some.inj (hxm₁.symm.trans hxm₂))

/-- Subtree gray-degree recursion `g(T_v) = g(v) + ∑_{x ∈ N_{T_v}(v)} g(T_x)`. -/
theorem subtreeGray_eq (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    cs.subtreeGray v = cs.grayDeg v + ∑ x ∈ cs.treeChildren v, cs.subtreeGray x := by
  obtain ⟨heq, hv_not, hdisj⟩ := cs.subtreeVerts_eq_insert_biUnion hv
  rw [subtreeGray_def, heq, sum_insert hv_not, sum_biUnion hdisj]; rfl

/-- Subtree overweight recursion `β(T_v) = (wt(v) - α) + ∑_{x ∈ N_{T_v}(v)} β(T_x)`. -/
theorem treeBeta_eq (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    cs.treeBeta v =
      (cs.vertexWeight v - alphaVal ℓ) + ∑ x ∈ cs.treeChildren v, cs.treeBeta x := by
  obtain ⟨heq, hv_not, hdisj⟩ := cs.subtreeVerts_eq_insert_biUnion hv
  rw [treeBeta_def, heq, sum_insert hv_not, sum_biUnion hdisj]; rfl

/-- For every `v ∈ D`, `deg_G(v) = 1 + |N_{T_v}(v)| + g(v)`. -/
theorem degree_eq_of_mem_setD (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    G.degree v = 1 + (cs.treeChildren v).card + cs.grayDeg v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  have hinc_eq : G.incidenceFinset v =
      (cs.blackEdges.filter fun e ↦ v ∈ e) ∪ (cs.grayEdges.filter fun e ↦ v ∈ e) := by
    ext e; simp only [mem_incidenceFinset, mem_union, mem_filter, mem_grayEdges, mem_edgeFinset]
    have hinc : e ∈ G.incidenceSet v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
      induction e with | _ b c => rw [G.mk'_mem_incidenceSet_iff, mem_edgeSet, Sym2.mem_iff]
    rw [hinc]; refine ⟨fun ⟨he, hve⟩ ↦ ?_, ?_⟩
    · by_cases hb : e ∈ cs.blackEdges
      · exact Or.inl ⟨hb, hve⟩
      · exact Or.inr ⟨⟨he, hb⟩, hve⟩
    · rintro (⟨hb, hve⟩ | ⟨⟨he, _⟩, hve⟩)
      · exact ⟨mem_edgeFinset.mp (cs.blackEdges_subset_edgeFinset hb), hve⟩
      · exact ⟨he, hve⟩
  have hdisj_bg : Disjoint (cs.blackEdges.filter fun e ↦ v ∈ e)
      (cs.grayEdges.filter fun e ↦ v ∈ e) :=
    Finset.disjoint_left.mpr fun _ hb hg ↦
      (cs.mem_grayEdges.mp (mem_filter.mp hg).1).2 (mem_filter.mp hb).1
  rw [hinc_eq, card_union_of_disjoint hdisj_bg, ← grayDeg_def]; congr 1
  have hv_parent : ∃ p : V, cs.blackParent v = some p := by
    by_contra hnone; push Not at hnone
    exact (cs.blackParent_eq_none_iff.mp (Option.eq_none_iff_forall_not_mem.mpr hnone)).2 hv
  obtain ⟨p, hp⟩ := hv_parent
  have hblack_eq : (cs.blackEdges.filter fun e ↦ v ∈ e) =
      insert s(v, p) ((cs.treeChildren v).image fun x ↦ s(x, v)) := by
    ext e
    simp only [mem_filter, cs.mem_blackEdges, mem_insert, mem_image, cs.mem_treeChildren]
    constructor
    · rintro ⟨⟨x, u, hxu, rfl⟩, hve⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact Or.inl (by rw [Option.some.inj (hxu.symm.trans hp)])
      · refine Or.inr ⟨x, ⟨hv, ?_, hxu⟩, rfl⟩
        by_contra hxD
        by_cases hx0 : x ∈ cs.setD0
        · obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hx0
          exact (cs.mem_remD.mp (cs.setD_subset_remD hv)).1
            (Option.some.inj (hm_eq.symm.trans hxu) ▸ hmM)
        · rw [cs.blackParent_eq_none_iff.mpr ⟨hx0, hxD⟩] at hxu; simp at hxu
    · rintro (rfl | ⟨x, ⟨_, _, hxv⟩, rfl⟩)
      · exact ⟨⟨v, p, hp, rfl⟩, Sym2.mem_mk_left v p⟩
      · exact ⟨⟨x, v, hxv, rfl⟩, Sym2.mem_mk_right x v⟩
  have hnot_mem_img : s(v, p) ∉ (cs.treeChildren v).image fun x ↦ s(x, v) := by
    rw [mem_image]; rintro ⟨x, hxC, heq⟩
    have hr1 := cs.blackRank_lt_of_blackParent_eq_some hp
    have hr2 := cs.blackRank_lt_of_blackParent_eq_some (cs.mem_treeChildren.mp hxC).2.2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ <;> [omega; (subst x; omega)]
  have hinj_img : Set.InjOn (fun x : V ↦ s(x, v)) (cs.treeChildren v) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h₁ := cs.blackRank_lt_of_blackParent_eq_some (cs.mem_treeChildren.mp hx₁).2.2
    have h₂ := cs.blackRank_lt_of_blackParent_eq_some (cs.mem_treeChildren.mp hx₂).2.2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨rfl, rfl⟩
    · exact h
    · omega
  rw [hblack_eq, card_insert_of_notMem hnot_mem_img, card_image_of_injOn hinj_img, add_comm 1]

/-- Exact edge-weight double-counting identity on `D`:
`∑_{v ∈ D} wt(v) = (1 / 2) ∑_{v ∈ D} g(v)`. -/
theorem sum_vertexWeight_setD (cs : CoreSetup ℓ G) (hℓ : 3 ≤ ℓ) :
    (∑ v ∈ cs.setD, cs.vertexWeight v) =
      (1 / 2 : ℝ) * ∑ v ∈ cs.setD, (cs.grayDeg v : ℝ) := by
  have hsum_sub : (∑ v ∈ cs.setD, (cs.subtreeGray v : ℝ)) =
      ∑ x ∈ cs.setD, (cs.distToRoots x : ℝ) * (cs.grayDeg x : ℝ) := by
    have hexpand : ∀ v ∈ cs.setD, (cs.subtreeGray v : ℝ) =
        ∑ x ∈ cs.setD, if v ∈ cs.blackPathSet x then (cs.grayDeg x : ℝ) else 0 := fun v hv ↦ by
      rw [subtreeGray_def, Nat.cast_sum, subtreeVerts_def]; simp only [hv, ↓reduceIte, sum_filter]
    rw [sum_congr rfl hexpand, sum_comm]; refine sum_congr rfl fun x hx ↦ ?_
    have hsubP : cs.blackPathSet x ⊆ cs.setD := fun _ hv ↦ (cs.mem_blackPathSet.mp hv).2.1
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsubP, sum_const, nsmul_eq_mul,
      cs.card_blackPathSet_of_mem_setD hx]
  have hsplit : (∑ v ∈ cs.setD, cs.vertexWeight v) =
      ((∑ v ∈ cs.setD, (cs.subtreeGray v : ℝ)) +
        ∑ v ∈ cs.setD, ((ℓ - 2 - cs.distToRoots v : ℕ) : ℝ) * (cs.grayDeg v : ℝ)) *
        alphaVal ℓ := by simp only [vertexWeight_def, ← sum_mul, sum_add_distrib]
  rw [hsplit, hsum_sub, ← sum_add_distrib]
  have hcombine : (∑ x ∈ cs.setD,
      ((cs.distToRoots x : ℝ) * (cs.grayDeg x : ℝ) +
        ((ℓ - 2 - cs.distToRoots x : ℕ) : ℝ) * (cs.grayDeg x : ℝ))) =
      ((ℓ - 2 : ℕ) : ℝ) * ∑ x ∈ cs.setD, (cs.grayDeg x : ℝ) := by
    rw [mul_sum]; refine sum_congr rfl fun x hx ↦ ?_
    rw [← add_mul, Nat.cast_sub (cs.mem_layerD_distToRoots_of_mem_setD hx).1.2]; ring
  rw [hcombine, mul_right_comm, sub_two_mul_alphaVal hℓ]

end CoreSetup

end Papers.arxiv_2506_09767
