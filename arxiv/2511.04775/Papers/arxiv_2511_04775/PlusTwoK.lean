module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.GraphTools
public import Papers.arxiv_2511_04775.PlusTwoCommon
public import Papers.arxiv_2511_04775.PlusTwoWarmup
public import Papers.arxiv_2511_04775.RectMatMul
public import Papers.arxiv_2511_04775.SparseAPSP
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faster $+2k$-Approximate APSP (Lemma 4.2, Claim 4.3, and Theorem 1.2)

Formalizes Section 4 of Jin–Kirkpatrick–Stawarz–Williams (`arXiv:2511.04775`):

* **Claim 4.3** (`claim_generalizetok`, `main.tex:745-764`): inductive approximation invariant of
  the $(k-1)$-stage hitting-set Dijkstra extension loop, maintaining
  $d(u, v) \le \tilde{d}(u, v) \le d_D(u, v) + 2(k - i)$ after searching out of $S_i$.
* **Lemma 4.2** (`lem_generalizetok_atLeastDeg`, `lem_generalizetok`, `main.tex:724-766`):
  deterministic extension of $+2$-estimates out of a degree-$\delta$ hitting set $U$ to
  $+2k$-estimates for all pairs in $\widetilde{O}_k(n^2 \delta^{1/(k-1)})$ time (both
  unconditionally for `distAtLeastDeg` on arbitrary graphs and for `distDegRange` under the
  standing maximum-degree $\le 2D$ convention of `main.tex:733`).
* **Theorem 1.2** (`thm_mainplus2k`, `main.tex:216-219, 792-813`): deterministic $+2k$-approximate
  APSP ($k \ge 2$) in $O(n^{2 + x / (k + 1) + \varepsilon})$ time for every $\varepsilon > 0$,
  where $x \in (0, 1)$ is the unique solution to
  $1 + x = \omega(1 - \frac{k-1}{k+1} x, 1 - x, \frac{k}{k+1} x)$.

## Main definitions

* `Papers.arxiv_2511_04775.genThresh`: degree thresholds $d_i \approx \delta^{i / (k - 1)}$ for
  $0 \le i \le k - 1$.
* `Papers.arxiv_2511_04775.genToKLoop`: $(k-1)$-stage Dijkstra extension loop (Lemma 4.2).
* `Papers.arxiv_2511_04775.generalizeToKOnAdjProg`, `generalizeToKProg`: deterministic
  extension programs for Lemma 4.2.
* `Papers.arxiv_2511_04775.plusTwoKProg`: deterministic $+2k$-APSP program for Theorem 1.2.

## Main results

* `Papers.arxiv_2511_04775.claim_generalizetok`: Claim 4.3 (`main.tex:745-764`).
* `Papers.arxiv_2511_04775.lem_generalizetok_atLeastDeg`, `lem_generalizetok`: Lemma 4.2
  (`lem:generalizetok`, `main.tex:724-766`).
* `Papers.arxiv_2511_04775.thm_mainplus2k`: Theorem 1.2 (`thm:mainplus2k`, `main.tex:216-219`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Algorithms.Dijkstra Finset

/-! ### Stage thresholds, Claim 4.3, and Lemma 4.2 (`lem:generalizetok`) -/

section GeneralizeToK

/-- Degree thresholds $1 = d_0 \le d_1 \le \dots \le d_{k-1} = \delta$ with
$d_i \approx \delta^{i / (k - 1)}$ for $k \ge 2$. -/
noncomputable def genThresh (δ k i : ℕ) : ℕ :=
  if i = 0 then 1
  else if k - 1 ≤ i then δ
  else min δ (max 1 ⌊(δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ))⌋₊)

private theorem genThresh_bounds {δ k i : ℕ} (hδ : 1 ≤ δ) (hk : 2 ≤ k) (hi : i ≤ k - 1) :
    1 ≤ genThresh δ k i ∧ genThresh δ k i ≤ δ ∧
    ((δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ))) / 2 ≤ (genThresh δ k i : ℝ) ∧
    (genThresh δ k i : ℝ) ≤ (δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  have hδ1R : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hδ0 : (0 : ℝ) < δ := by linarith
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  by_cases hi0 : i = 0
  · subst hi0
    simp only [genThresh, ↓reduceIte, Nat.cast_zero, zero_div, Real.rpow_zero, Nat.cast_one]
    exact ⟨le_rfl, hδ, by norm_num, le_rfl⟩
  · by_cases hik : k - 1 ≤ i
    · have hieq : i = k - 1 := by omega
      subst hieq
      have hge : k - 1 ≤ k - 1 := le_rfl
      simp only [genThresh, hi0, hge, ↓reduceIte, div_self hk1.ne', Real.rpow_one]
      exact ⟨hδ, le_rfl, by linarith, le_rfl⟩
    · have hfrac_nn : 0 ≤ (i : ℝ) / ((k - 1 : ℕ) : ℝ) := by positivity
      have hfrac_le1 : (i : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hk1]
        exact_mod_cast (show i ≤ k - 1 by omega)
      have hpow_ge1 : (1 : ℝ) ≤ (δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
        Real.one_le_rpow hδ1R hfrac_nn
      have hpow_leδ : (δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (δ : ℝ) := by
        calc (δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ))
            ≤ (δ : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hδ1R hfrac_le1
          _ = (δ : ℝ) := Real.rpow_one _
      have hfl1 : 1 ≤ ⌊(δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ))⌋₊ :=
        Nat.le_floor (by simpa using hpow_ge1)
      have hflδ : ⌊(δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ))⌋₊ ≤ δ :=
        Nat.floor_le_of_le hpow_leδ
      have heq : genThresh δ k i = ⌊(δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ))⌋₊ := by
        simp only [genThresh, hi0, hik, ↓reduceIte, max_eq_right hfl1, min_eq_right hflδ]
      rw [heq]
      refine ⟨hfl1, hflδ, ?_, Nat.floor_le (by positivity)⟩
      have hlt := Nat.lt_floor_add_one ((δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ)))
      have hfl1R : (1 : ℝ) ≤ (⌊(δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ))⌋₊ : ℝ) := by
        exact_mod_cast hfl1
      linarith

private theorem genThresh_ratio_le {δ k i : ℕ} (hδ : 1 ≤ δ) (hk : 2 ≤ k) (hi : i + 1 ≤ k - 1) :
    (genThresh δ k (i + 1) : ℝ) / (genThresh δ k i : ℝ) ≤
      2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) := by
  have h1 := genThresh_bounds hδ hk (show i ≤ k - 1 by omega)
  have h2 := genThresh_bounds hδ hk hi
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hti0 : (0 : ℝ) < (genThresh δ k i : ℝ) := by exact_mod_cast h1.1
  have hpow_i_pos : (0 : ℝ) < (δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hδ0 _
  have hadd : (((i + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) =
      (i : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 / ((k - 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hpow_mul : (δ : ℝ) ^ (((i + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) =
      (δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ)) * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) := by
    rw [hadd, Real.rpow_add hδ0]
  rw [div_le_iff₀ hti0]
  calc (genThresh δ k (i + 1) : ℝ)
      ≤ (δ : ℝ) ^ (((i + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := h2.2.2.2
    _ = 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          ((δ : ℝ) ^ ((i : ℝ) / ((k - 1 : ℕ) : ℝ)) / 2) := by rw [hpow_mul]; ring
    _ ≤ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * (genThresh δ k i : ℝ) :=
        mul_le_mul_of_nonneg_left h1.2.2.1 (by positivity)

/-- Low-degree directed edges for stage threshold `th`: all edges `(u, v, 1)` and `(v, u, 1)`
incident to vertices `v` with `(adj v).length < th`. -/
private def genLowEdges (n : ℕ) (adj : Fin n → List (Fin n)) (th : ℕ) :
    List (Fin n × Fin n × ℕ) :=
  ((List.finRange n).filter fun v => decide ((adj v).length < th)).flatMap fun v =>
    (adj v).flatMap fun u => [(v, u, 1), (u, v, 1)]

private theorem genLowEdges_length_le {n : ℕ} (adj : Fin n → List (Fin n)) (th : ℕ) :
    (genLowEdges n adj th).length ≤ 2 * n * th := by
  unfold genLowEdges
  rw [List.length_flatMap]
  have hle_list : ∀ (l : List (Fin n)), (∀ v ∈ l, (adj v).length < th) →
      (l.map fun v => ((adj v).flatMap fun u => [(v, u, 1), (u, v, 1)]).length).sum ≤
        l.length * (2 * th) := by
    intro l hl
    induction l with
    | nil => simp
    | cons v vs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have hv := hl v List.mem_cons_self
      have hlen_v : ((adj v).flatMap fun u => [(v, u, 1), (u, v, 1)]).length ≤ 2 * th := by
        rw [List.length_flatMap]
        have hrep : ((adj v).map fun u => ([(v, u, 1), (u, v, 1)]).length) =
            List.replicate (adj v).length 2 := by
          apply List.ext_getElem (by simp); intro _ _ _; simp
        rw [hrep, List.sum_replicate, smul_eq_mul]
        omega
      have hvs := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hmul : (vs.length + 1) * (2 * th) = vs.length * (2 * th) + 2 * th := by ring
      omega
  have hb := hle_list ((List.finRange n).filter fun v => decide ((adj v).length < th))
    fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have hf : ((List.finRange n).filter fun v => decide ((adj v).length < th)).length ≤ n :=
    (List.length_filter_le _ _).trans_eq List.length_finRange
  calc _ ≤ _ * (2 * th) := hb
    _ ≤ n * (2 * th) := Nat.mul_le_mul_right _ hf
    _ = 2 * n * th := by ring

private theorem mem_genLowEdges {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (th : ℕ) {a b : Fin n}
    (hab : H.Adj a b) (hb : H.degree b < th) :
    (a, b, 1) ∈ genLowEdges n adj th := by
  unfold genLowEdges
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true ?_⟩, ?_⟩
  · rw [adj_length_eq_degree H adj hnodup hadj b]; exact hb
  · rw [List.mem_flatMap]
    exact ⟨a, (hadj b a).mpr hab.symm, by simp⟩

private theorem edist_le_of_mem_genLowEdges {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (th : ℕ)
    {e : Fin n × Fin n × ℕ} (he : e ∈ genLowEdges n adj th) :
    H.edist e.1 e.2.1 ≤ e.2.2 := by
  unfold genLowEdges at he
  rw [List.mem_flatMap] at he
  obtain ⟨v, _, he⟩ := he
  rw [List.mem_flatMap] at he
  obtain ⟨u, hu, he_eq⟩ := he
  have hvu : H.Adj v u := (hadj v u).mp hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he_eq
  rcases he_eq with rfl | rfl
  · exact edist_le_one_of_adj hvu
  · exact edist_le_one_of_adj hvu.symm

/-- Staged Dijkstra extension loop for **Lemma 4.2** (`lem:generalizetok`, `main.tex:734-764`):
`step = 0` corresponds to `i = k - 1` (`S_{k-1} = U`, using the provided estimates `est`);
`step + 1` corresponds to `i = k - 1 - (step + 1)`, computing `S_i` and running sparse Dijkstra
out of each `u ∈ S_i` over low-degree edges `< d_{i+1}`, hitting edges from `S_{i+1}`, and
shortcut edges `(u, s, d̃(s, u))` for `s ∈ S_{i+1}`. -/
noncomputable def genToKLoop (n δ k : ℕ) (adj : Fin n → List (Fin n))
    (U : Finset (Fin n)) (est : Fin n → Fin n → ℕ∞) :
    ℕ → GraphProg n (Finset (Fin n) × (Fin n → Fin n → ℕ∞))
  | 0 => pure (U, est)
  | step + 1 => do
    let prev ← genToKLoop n δ k adj U est step
    let Sprev := prev.1
    let dprev := prev.2
    let thPrev := genThresh δ k (k - 1 - step)
    let Scur ← (if step + 1 < k - 1 then
        GraphProg.charge (n * n + 1) >>= fun _ =>
          pure (detHittingSetOnAdj n (genThresh δ k (k - 2 - step)) adj)
      else
        pure Finset.univ)
    let lowE := genLowEdges n adj thPrev
    let hitE : List (Fin n × Fin n × ℕ) := (List.finRange n).filterMap fun w =>
      if thPrev ≤ (adj w).length then
        ((adj w).find? fun s => decide (s ∈ Sprev)).map fun s => (s, w, 1)
      else none
    let dcur ← runOnFinset Scur fun u =>
      let shortE : List (Fin n × Fin n × ℕ) := (List.finRange n).filterMap fun s =>
        if s ∈ Sprev ∧ dprev s u ≠ ⊤ then some (u, s, (dprev s u).toNat) else none
      FreeM.lift (.dijkstra n u (shortE ++ hitE ++ lowE))
    pure (Scur, dcur)

private theorem real_log_le_natLog2_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hltR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hlog : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
    Real.log_le_log (by exact_mod_cast hn) hltR.le
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmono : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have hmonoR : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hmono 1
  have hnn : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  calc Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := hlog
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 hnn
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_one _
    _ ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := hmonoR

/-- **Claim 4.3** (`main.tex:745-764`): inductive invariant and cost bound for `genToKLoop`.
After `step ≤ k - 1` iterations (corresponding to stage `i = k - 1 - step`, so `k - i = step + 1`),
the current vertex subset `S_i` is a hitting set for degree `≥ d_i` (with `S_0 = Finset.univ` at
`step = k - 1`), every `u ∈ S_i` and `v : Fin n` satisfy
`H.edist u v ≤ d̃ u v ≤ distAtLeastDeg H D u v + 2 * (step + 1)`, and the cumulative cost is at
most `26 * step * n^2 * δ^(1 / (k - 1)) * (Nat.log 2 (n + 2) + 1)^2`. -/
theorem claim_generalizetok {n δ D k : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (hk : 2 ≤ k) (hδ : 1 ≤ δ) (hδD : δ ≤ D) (hDn : D ≤ n)
    (U : Finset (Fin n)) (hU : IsHittingSet H δ U)
    (est : Fin n → Fin n → ℕ∞)
    (hest : ∀ u ∈ U, ∀ v : Fin n, H.edist u v ≤ est u v ∧ est u v ≤ distAtLeastDeg H D u v + 2) :
    ∀ step ≤ k - 1,
      let res := (genToKLoop n δ k adj U est step).eval (graphOracle G)
      (res.1 = if step = 0 then U
        else if step < k - 1 then detHittingSetOnAdj n (genThresh δ k (k - 1 - step)) adj
        else Finset.univ) ∧
      IsHittingSet H (genThresh δ k (k - 1 - step)) res.1 ∧
      (∀ u ∈ res.1, ∀ v : Fin n,
        H.edist u v ≤ res.2 u v ∧ res.2 u v ≤ distAtLeastDeg H D u v + 2 * (step + 1)) ∧
      ((((genToKLoop n δ k adj U est step).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        26 * (step : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2) := by
  classical
  have hn : 1 ≤ n := by omega
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ1R : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  set L : ℝ := (Nat.log 2 (n + 2) + 1 : ℝ)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hδpow1 : (1 : ℝ) ≤ (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow hδ1R (by positivity)
  intro step
  induction step with
  | zero =>
    intro _
    have hth_eq : genThresh δ k (k - 1 - 0) = δ := by
      have hne0 : k - 1 ≠ 0 := by omega
      simp [genThresh, hne0]
    simp only [genToKLoop, FreeM.eval_pure, FreeM.cost_pure, ↓reduceIte, hth_eq, Nat.cast_zero,
      mul_zero, zero_mul, le_refl, and_true]
    refine ⟨trivial, hU, fun u hu v => ?_⟩
    simpa using hest u hu v
  | succ step ih =>
    intro hstep_le
    have hprev := ih (by omega)
    set prev := (genToKLoop n δ k adj U est step).eval (graphOracle G)
    set Sprev := prev.1
    set dprev := prev.2
    set thPrev := genThresh δ k (k - 1 - step)
    have hthPrev_b := genThresh_bounds hδ hk (show k - 1 - step ≤ k - 1 by omega)
    have hSprev_hit : IsHittingSet H thPrev Sprev := hprev.2.1
    have hdprev_spec : ∀ u ∈ Sprev, ∀ v : Fin n,
        H.edist u v ≤ dprev u v ∧ dprev u v ≤ distAtLeastDeg H D u v + 2 * (step + 1) :=
      hprev.2.2.1
    set thCur := genThresh δ k (k - 1 - (step + 1))
    have hidx_eq : k - 2 - step = k - 1 - (step + 1) := by omega
    have hthCur_b := genThresh_bounds hδ hk (show k - 1 - (step + 1) ≤ k - 1 by omega)
    set Scur : Finset (Fin n) :=
      if step + 1 < k - 1 then detHittingSetOnAdj n thCur adj else Finset.univ
    have hScur_eval : (if step + 1 < k - 1 then
        GraphProg.charge (n * n + 1) >>= fun _ =>
          pure (detHittingSetOnAdj n (genThresh δ k (k - 2 - step)) adj)
      else pure Finset.univ).eval (graphOracle G) = Scur := by
      dsimp only [Scur]
      rw [hidx_eq]
      split_ifs
      · change (FreeM.bind (GraphProg.charge (n * n + 1)) fun _ =>
          pure (detHittingSetOnAdj n thCur adj)).eval (graphOracle G) = _
        simp
      · rfl
    have hScur_hit : IsHittingSet H thCur Scur := by
      dsimp only [Scur]
      split_ifs with hlt
      · exact (detHittingSetOnAdj_spec H adj hnodup hadj hthCur_b.1 (by omega)).1
      · intro x hx
        have hdeg_pos : 0 < H.degree x := lt_of_lt_of_le hthCur_b.1 hx
        have hne : (H.neighborFinset x).Nonempty := by
          rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_pos
        obtain ⟨y, hy⟩ := hne
        exact ⟨y, Finset.mem_univ y, (SimpleGraph.mem_neighborFinset H x y).mp hy⟩
    set lowE := genLowEdges n adj thPrev
    set hitE : List (Fin n × Fin n × ℕ) := (List.finRange n).filterMap fun w =>
      if thPrev ≤ (adj w).length then
        ((adj w).find? fun s => decide (s ∈ Sprev)).map fun s => (s, w, 1)
      else none
    set shortE : Fin n → List (Fin n × Fin n × ℕ) := fun u =>
      (List.finRange n).filterMap fun s =>
        if s ∈ Sprev ∧ dprev s u ≠ ⊤ then some (u, s, (dprev s u).toNat) else none
    have hres_eval : (genToKLoop n δ k adj U est (step + 1)).eval (graphOracle G) =
        (Scur, (runOnFinset Scur fun u =>
          FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).eval (graphOracle G)) := by
      simp only [genToKLoop, FreeM.eval_bind, FreeM.eval_pure]
      change (if step + 1 < k - 1 then
          GraphProg.charge (n * n + 1) >>= fun _ =>
            pure (detHittingSetOnAdj n (genThresh δ k (k - 2 - step)) adj)
        else pure Finset.univ).eval (graphOracle G) |> fun S' =>
        (S', (runOnFinset S' fun u =>
          FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).eval (graphOracle G)) = _
      rw [hScur_eval]
    have hhitE_mem : ∀ w : Fin n, thPrev ≤ H.degree w →
        ∃ s ∈ Sprev, H.Adj w s ∧ (s, w, 1) ∈ hitE := by
      intro w hw
      have hlen_w : (adj w).length = H.degree w := adj_length_eq_degree H adj hnodup hadj w
      have hcond : thPrev ≤ (adj w).length := by omega
      obtain ⟨s0, hs0_S, hs0_adj⟩ := hSprev_hit w hw
      have hex : ∃ s ∈ adj w, decide (s ∈ Sprev) = true :=
        ⟨s0, (hadj w s0).mpr hs0_adj, decide_eq_true hs0_S⟩
      obtain ⟨s, hs_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hs_adj : H.Adj w s := (hadj w s).mp (List.mem_of_find?_eq_some hs_find)
      have hs_S : s ∈ Sprev := of_decide_eq_true
        (List.find?_some (p := fun s => decide (s ∈ Sprev)) hs_find)
      refine ⟨s, hs_S, hs_adj, ?_⟩
      dsimp only [hitE]
      rw [List.mem_filterMap]
      refine ⟨w, List.mem_finRange w, ?_⟩
      simp [hcond, hs_find]
    have hhitE_edist : ∀ e ∈ hitE, H.edist e.1 e.2.1 ≤ e.2.2 := by
      intro e he
      dsimp only [hitE] at he
      rw [List.mem_filterMap] at he
      obtain ⟨w, _, hw⟩ := he
      split_ifs at hw with hdeg
      cases hf : (adj w).find? (fun s => decide (s ∈ Sprev)) with
      | none => rw [hf] at hw; simp at hw
      | some s =>
        rw [hf] at hw; simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        exact edist_le_one_of_adj ((hadj w s).mp (List.mem_of_find?_eq_some hf)).symm
    have hshortE_edist : ∀ u e, e ∈ shortE u → H.edist e.1 e.2.1 ≤ e.2.2 := by
      intro u e he
      dsimp only [shortE] at he
      rw [List.mem_filterMap] at he
      obtain ⟨s, _, hs⟩ := he
      split_ifs at hs with hcond
      simp only [Option.some.injEq] at hs
      subst hs
      have hlb := (hdprev_spec s hcond.1 u).1
      rw [SimpleGraph.edist_comm, ← ENat.natCast_toNat hcond.2] at hlb
      exact hlb
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hres_eval]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Scur]
    · rw [hres_eval]; exact hScur_hit
    · intro u hu v
      rw [hres_eval] at hu ⊢
      dsimp only at hu ⊢
      rw [eval_runOnFinset_of_mem G Scur _ hu]
      simp only [FreeM.eval_lift, graphOracle_dijkstra]
      set edges := shortE u ++ hitE ++ lowE
      set I := dijkstraInstanceOfEdges n u edges
      constructor
      · refine edist_le_dijkstra_dist H I rfl ?_ u v
        intro a b wt hwt
        have hmem := dijkstraInstanceOfEdges_mem_of_weight u edges hwt
        rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hshortE_edist u (a, b, wt) h1
          · exact hhitE_edist (a, b, wt) h2
        · exact edist_le_of_mem_genLowEdges H adj hadj thPrev h3
      · by_cases htop : distAtLeastDeg H D u v = ⊤
        · rw [htop]; exact le_top
        · obtain ⟨p, hpD, hplen⟩ := exists_walk_of_distAtLeastDeg_ne_top htop
          rcases walk_split_last H (fun x => thPrev ≤ H.degree x) p with
            hnone | ⟨w, p₁, p₂, hdeg_w, htail, happ⟩
          · obtain ⟨x, hx, hdx⟩ := (le_walkMaxDeg_iff p).mp hpD
            have := hnone x hx
            omega
          · have hp1_D : D ≤ walkMaxDeg H p₁ := by
              rw [le_walkMaxDeg_iff] at hpD ⊢
              obtain ⟨x, hx, hdx⟩ := hpD
              have hx_app : x ∈ p₁.support ∨ x ∈ p₂.support := by
                rw [← happ, SimpleGraph.Walk.mem_support_append_iff] at hx; exact hx
              rcases hx_app with hx1 | hx2
              · exact ⟨x, hx1, hdx⟩
              · cases hp2 : p₂ with
                | nil =>
                  rw [hp2, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx2
                  subst hx2
                  exact ⟨x, SimpleGraph.Walk.end_mem_support p₁, hdx⟩
                | cons hadj2 q2 =>
                  rw [hp2, SimpleGraph.Walk.support_cons, List.mem_cons] at hx2
                  rcases hx2 with rfl | hx_tail
                  · exact ⟨x, SimpleGraph.Walk.end_mem_support p₁, hdx⟩
                  · have := htail x (by
                      rw [hp2, SimpleGraph.Walk.support_cons, List.tail_cons]; exact hx_tail)
                    omega
            obtain ⟨s, hs_S, hws_adj, hsw_hit⟩ := hhitE_mem w hdeg_w
            let p_us : H.Walk u s := p₁.append (SimpleGraph.Walk.cons hws_adj .nil)
            have hp_us_D : D ≤ walkMaxDeg H p_us := by
              rw [walkMaxDeg_append]
              exact le_trans hp1_D (le_max_left _ _)
            have hd_su : distAtLeastDeg H D s u ≤ p₁.length + 1 := by
              rw [distAtLeastDeg_comm]
              have hlen_us : p_us.length = p₁.length + 1 := by
                simp [p_us, SimpleGraph.Walk.length_append]
              exact (distAtLeastDeg_le_of_walk p_us hp_us_D).trans_eq
                (by rw [hlen_us]; push_cast; rfl)
            have hdprev_su : dprev s u ≤ (p₁.length : ℕ∞) + 1 + 2 * (step + 1) :=
              (hdprev_spec s hs_S u).2.trans (add_le_add hd_su le_rfl)
            have hdprev_ne : dprev s u ≠ ⊤ := by
              have hfin : (p₁.length : ℕ∞) + 1 + 2 * (step + 1) ≠ ⊤ := by
                have heq : (p₁.length : ℕ∞) + 1 + 2 * (step + 1) =
                    ((p₁.length + 1 + 2 * (step + 1) : ℕ) : ℕ∞) := by push_cast; ring
                rw [heq]; exact ENat.natCast_ne_top _
              exact ne_top_of_le_ne_top hfin hdprev_su
            have hus_mem : (u, s, (dprev s u).toNat) ∈ edges := by
              refine List.mem_append_left _ (List.mem_append_left _ ?_)
              dsimp only [shortE]
              rw [List.mem_filterMap]
              exact ⟨s, List.mem_finRange s, by simp [hs_S, hdprev_ne]⟩
            have hus_dist : I.dist u s ≤ dprev s u := by
              have h := dijkstraInstanceOfEdges_dist_le_of_mem u edges hus_mem
              rwa [ENat.natCast_toNat hdprev_ne] at h
            have hsw_dist : I.dist s w ≤ 1 :=
              dijkstraInstanceOfEdges_dist_le_of_mem u edges
                (List.mem_append_left _ (List.mem_append_right _ hsw_hit))
            have hwv_dist : I.dist w v ≤ p₂.length :=
              dijkstraInstanceOfEdges_dist_le_of_walk_tail u edges H
                (fun x => H.degree x < thPrev)
                (fun a b hab hb => List.mem_append_right _
                  (mem_genLowEdges H adj hnodup hadj thPrev hab hb))
                p₂ (fun x hx => Nat.lt_of_not_le (htail x hx))
            have hlen_sum : p₁.length + p₂.length = p.length := by
              rw [← SimpleGraph.Walk.length_append, happ]
            calc I.dist u v
                ≤ I.dist u s + I.dist s v := dijkstra_dist_trans I u s v
              _ ≤ I.dist u s + (I.dist s w + I.dist w v) :=
                  add_le_add le_rfl (dijkstra_dist_trans I s w v)
              _ ≤ ((p₁.length : ℕ∞) + 1 + 2 * (step + 1)) + (1 + (p₂.length : ℕ∞)) :=
                  add_le_add (hus_dist.trans hdprev_su) (add_le_add hsw_dist hwv_dist)
              _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) + 2 * ((step + 1 : ℕ) + 1) := by
                  push_cast; ring
              _ = (p.length : ℕ∞) + 2 * ((step + 1 : ℕ) + 1) := by rw [hlen_sum]
              _ = distAtLeastDeg H D u v + 2 * ((step + 1 : ℕ) + 1) := by rw [hplen]
    · -- Cost bound for iteration `step + 1`
      have hcost_step :
          (genToKLoop n δ k adj U est (step + 1)).cost (graphOracle G) (graphWeight G) =
          (genToKLoop n δ k adj U est step).cost (graphOracle G) (graphWeight G) +
          ((if step + 1 < k - 1 then n * n + 1 else 0) +
            (runOnFinset Scur fun u =>
              FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
                (graphOracle G) (graphWeight G)) := by
        simp only [genToKLoop, FreeM.cost_bind, FreeM.cost_pure, add_zero]
        have hcost_S : (if step + 1 < k - 1 then
            GraphProg.charge (n * n + 1) >>= fun _ =>
              pure (detHittingSetOnAdj n (genThresh δ k (k - 2 - step)) adj)
          else pure Finset.univ).cost (graphOracle G) (graphWeight G) =
            if step + 1 < k - 1 then n * n + 1 else 0 := by
          split_ifs <;> simp [cost_graphCharge]
        change (genToKLoop n δ k adj U est step).cost (graphOracle G) (graphWeight G) +
          ((if step + 1 < k - 1 then
              GraphProg.charge (n * n + 1) >>= fun _ =>
                pure (detHittingSetOnAdj n (genThresh δ k (k - 2 - step)) adj)
            else pure Finset.univ).cost (graphOracle G) (graphWeight G) +
          (runOnFinset ((if step + 1 < k - 1 then
              GraphProg.charge (n * n + 1) >>= fun _ =>
                pure (detHittingSetOnAdj n (genThresh δ k (k - 2 - step)) adj)
            else pure Finset.univ).eval (graphOracle G)) fun u =>
            FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
              (graphOracle G) (graphWeight G)) = _
        rw [hcost_S, hScur_eval]
      have hlen_edges : ∀ u : Fin n,
          (shortE u ++ hitE ++ lowE).length ≤ 2 * n * thPrev + 2 * n := by
        intro u
        rw [List.length_append, List.length_append]
        have h1 : (shortE u).length ≤ n :=
          (List.length_filterMap_le _ _).trans_eq List.length_finRange
        have h2 : hitE.length ≤ n :=
          (List.length_filterMap_le _ _).trans_eq List.length_finRange
        have h3 : lowE.length ≤ 2 * n * thPrev := genLowEdges_length_le adj thPrev
        omega
      have hdijk_cost : (runOnFinset Scur fun u =>
          FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
            (graphOracle G) (graphWeight G) ≤
          Scur.card * (6 * n * thPrev * (Nat.log 2 (n + 2) + 1)) := by
        rw [cost_runOnFinset]
        have hper : ∀ u ∈ Scur, (FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
            (graphOracle G) (graphWeight G) ≤ 6 * n * thPrev * (Nat.log 2 (n + 2) + 1) := by
          intro u _
          simp only [FreeM.cost_lift, graphWeight_dijkstra]
          have hle := hlen_edges u
          have h1 : 1 ≤ n * thPrev := Nat.mul_pos hn hthPrev_b.1
          have h2 : n ≤ n * thPrev := Nat.le_mul_of_pos_right n hthPrev_b.1
          have h6 : 6 * n * thPrev = 2 * (n * thPrev) + 3 * (n * thPrev) + n * thPrev := by ring
          have h2n : 2 * n * thPrev = 2 * (n * thPrev) := by ring
          exact Nat.mul_le_mul_right _ (by omega)
        calc ∑ u ∈ Scur, (FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
              (graphOracle G) (graphWeight G)
            ≤ ∑ _u ∈ Scur, (6 * n * thPrev * (Nat.log 2 (n + 2) + 1)) := Finset.sum_le_sum hper
          _ = Scur.card * (6 * n * thPrev * (Nat.log 2 (n + 2) + 1)) := by
              simp [Finset.sum_const]
      have hScur_cardR : (Scur.card : ℝ) ≤ 2 * ((n : ℝ) / (thCur : ℝ)) * L := by
        have hthCur_pos : (0 : ℝ) < (thCur : ℝ) := by exact_mod_cast hthCur_b.1
        have hthCur_le_n : (thCur : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : thCur ≤ n)
        have h1_le_div : (1 : ℝ) ≤ (n : ℝ) / (thCur : ℝ) := (one_le_div hthCur_pos).mpr hthCur_le_n
        dsimp only [Scur]
        split_ifs with hlt
        · have hspec := (detHittingSetOnAdj_spec H adj hnodup hadj hthCur_b.1 (by omega)).2
          have hcast : ((detHittingSetOnAdj n thCur adj).card : ℝ) ≤
              ((n : ℝ) / (thCur : ℝ)) * Real.log (n : ℝ) + 1 := by
            have h1 : ((detHittingSetOnAdj n thCur adj).card : ℝ) ≤
                (⌊((n : ℝ) / (thCur : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hspec
            have h2 : (⌊((n : ℝ) / (thCur : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) ≤
                ((n : ℝ) / (thCur : ℝ)) * Real.log (n : ℝ) :=
              Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg hn1R))
            linarith
          have hlogL : Real.log (n : ℝ) ≤ L := real_log_le_natLog2_succ hn
          have h1L : (1 : ℝ) ≤ ((n : ℝ) / (thCur : ℝ)) * L := by nlinarith
          have hmulL := mul_le_mul_of_nonneg_left hlogL
            (show (0 : ℝ) ≤ (n : ℝ) / (thCur : ℝ) by positivity)
          nlinarith [hmulL]
        · have hthCur1 : thCur = 1 := by
            have h0 : k - 1 - (step + 1) = 0 := by omega
            dsimp only [thCur]; rw [h0]; simp [genThresh]
          rw [Finset.card_univ, Fintype.card_fin, hthCur1, Nat.cast_one, div_one]
          nlinarith
      have hratio : (thPrev : ℝ) / (thCur : ℝ) ≤ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) := by
        have hsucc : k - 1 - (step + 1) + 1 = k - 1 - step := by omega
        dsimp only [thPrev, thCur]
        rw [← hsucc]
        exact genThresh_ratio_le hδ hk (by omega)
      have hdijk_R : (((runOnFinset Scur fun u =>
          FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
            (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          24 * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * L ^ 2 := by
        have hthCur_pos : (0 : ℝ) < (thCur : ℝ) := by exact_mod_cast hthCur_b.1
        calc (((runOnFinset Scur fun u =>
                FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
                  (graphOracle G) (graphWeight G) : ℕ) : ℝ)
            ≤ ((Scur.card * (6 * n * thPrev * (Nat.log 2 (n + 2) + 1)) : ℕ) : ℝ) := by
              exact_mod_cast hdijk_cost
          _ = (Scur.card : ℝ) * (6 * (n : ℝ) * (thPrev : ℝ) * L) := by push_cast [L]; ring
          _ ≤ (2 * ((n : ℝ) / (thCur : ℝ)) * L) * (6 * (n : ℝ) * (thPrev : ℝ) * L) :=
              mul_le_mul_of_nonneg_right hScur_cardR (by positivity)
          _ = 12 * (n : ℝ) ^ 2 * ((thPrev : ℝ) / (thCur : ℝ)) * L ^ 2 := by field_simp; ring
          _ ≤ 12 * (n : ℝ) ^ 2 * (2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ))) * L ^ 2 := by
              have hnn : 0 ≤ 12 * (n : ℝ) ^ 2 := by positivity
              have hL2 : 0 ≤ L ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hnn) hL2
          _ = 24 * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * L ^ 2 := by ring
      have hhit_R : ((if step + 1 < k - 1 then n * n + 1 else 0 : ℕ) : ℝ) ≤
          2 * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * L ^ 2 := by
        have h1 : (if step + 1 < k - 1 then n * n + 1 else 0) ≤ 2 * (n * n) := by
          split_ifs
          · have : 1 ≤ n * n := Nat.mul_pos hn hn; omega
          · exact Nat.zero_le _
        have h2 : ((if step + 1 < k - 1 then n * n + 1 else 0 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
          calc _ ≤ ((2 * (n * n) : ℕ) : ℝ) := by exact_mod_cast h1
            _ = 2 * (n : ℝ) ^ 2 := by push_cast; ring
        have hfac : (1 : ℝ) ≤ (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * L ^ 2 :=
          one_le_mul_of_one_le_of_one_le hδpow1 (one_le_pow₀ hL1)
        calc ((if step + 1 < k - 1 then n * n + 1 else 0 : ℕ) : ℝ)
            ≤ 2 * (n : ℝ) ^ 2 := h2
          _ = 2 * (n : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ 2 * (n : ℝ) ^ 2 * ((δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * L ^ 2) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = 2 * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * L ^ 2 := by ring
      rw [hcost_step]
      have hih_c := hprev.2.2.2
      change (((genToKLoop n δ k adj U est step).cost (graphOracle G) (graphWeight G) +
        ((if step + 1 < k - 1 then n * n + 1 else 0) +
          (runOnFinset Scur fun u =>
            FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
              (graphOracle G) (graphWeight G)) : ℕ) : ℝ) ≤
        26 * ((step + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * L ^ 2
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      nlinarith only [hih_c, hhit_R, hdijk_R]

/-- Adjacency-list program for **Lemma 4.2** (`lem:generalizetok`, `main.tex:724-766`):
runs `genToKLoop` for `k - 1` stages and returns the final all-pairs distance table. -/
noncomputable def generalizeToKOnAdjProg (n δ k : ℕ) (adj : Fin n → List (Fin n))
    (U : Finset (Fin n)) (est : Fin n → Fin n → ℕ∞) :
    GraphProg n (Fin n → Fin n → ℕ∞) := do
  let res ← genToKLoop n δ k adj U est (k - 1)
  pure res.2

/-- Standalone program for **Lemma 4.2** (`lem:generalizetok`, `main.tex:724-766`) directly on `G`:
reads adjacency lists of `G` and invokes `generalizeToKOnAdjProg`. -/
noncomputable def generalizeToKProg (n δ k : ℕ) (U : Finset (Fin n))
    (est : Fin n → Fin n → ℕ∞) :
    GraphProg n (Fin n → Fin n → ℕ∞) := do
  let adj ← runAllFin fun u => FreeM.lift (.adjList u)
  generalizeToKOnAdjProg n δ k adj U est

/-- Adjacency-list specification for **Lemma 4.2** (`lem:generalizetok`, `main.tex:724-766`):
for any graph `H` given by `(adj, hnodup, hadj)`, `k ≥ 2`, `1 ≤ δ ≤ D ≤ n`, degree-`δ` hitting
set `U` of `H`, and initial $+2$-estimates `est` on `U × V` for `distAtLeastDeg H D`,
`generalizeToKOnAdjProg` computes all-pairs estimates `d̃` with
`H.edist u v ≤ d̃ u v ≤ distAtLeastDeg H D u v + 2 * k` in time
`≤ 26 * (k - 1) * n^2 * δ^(1 / (k - 1)) * (Nat.log 2 (n + 2) + 1)^2`. -/
theorem lem_generalizetok_on_adj {n δ D k : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (hk : 2 ≤ k) (hδ : 1 ≤ δ) (hδD : δ ≤ D) (hDn : D ≤ n)
    (U : Finset (Fin n)) (hU : IsHittingSet H δ U)
    (est : Fin n → Fin n → ℕ∞)
    (hest : ∀ u ∈ U, ∀ v : Fin n, H.edist u v ≤ est u v ∧ est u v ≤ distAtLeastDeg H D u v + 2) :
    let dtilde := (generalizeToKOnAdjProg n δ k adj U est).eval (graphOracle G)
    (∀ u v : Fin n, H.edist u v ≤ dtilde u v ∧ dtilde u v ≤ distAtLeastDeg H D u v + 2 * k) ∧
    (((generalizeToKOnAdjProg n δ k adj U est).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      26 * ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
        (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by
  have hcl := claim_generalizetok G H adj hnodup hadj hk hδ hδD hDn U hU est hest (k - 1) le_rfl
  have hk0 : k - 1 ≠ 0 := by omega
  have hS_univ : ((genToKLoop n δ k adj U est (k - 1)).eval (graphOracle G)).1 = Finset.univ := by
    rw [hcl.1]
    simp [hk0]
  have hk_add : (k - 1 : ℕ) + 1 = k := by omega
  constructor
  · intro u v
    simp only [generalizeToKOnAdjProg, FreeM.eval_bind, FreeM.eval_pure]
    have h := hcl.2.2.1 u (by rw [hS_univ]; exact Finset.mem_univ u) v
    have hmul : (2 * ((k - 1 : ℕ) + 1) : ℕ∞) = 2 * (k : ℕ∞) := by
      have : ((k - 1 : ℕ) + 1 : ℕ∞) = (k : ℕ∞) := by exact_mod_cast hk_add
      rw [this]
    simpa only [hmul] using h
  · simp only [generalizeToKOnAdjProg, FreeM.cost_bind, FreeM.cost_pure, add_zero]
    exact hcl.2.2.2

/-- **Lemma 4.2 (unconditional `distAtLeastDeg` form)** (`lem:generalizetok`, `main.tex:724-766`):
holds for EVERY unweighted undirected graph `G` with zero maximum-degree restriction. -/
theorem lem_generalizetok_atLeastDeg {n δ D k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 2 ≤ k) (hδ : 1 ≤ δ) (hδD : δ ≤ D) (hDn : D ≤ n)
    (U : Finset (Fin n)) (hU : IsHittingSet G δ U)
    (est : Fin n → Fin n → ℕ∞)
    (hest : ∀ u ∈ U, ∀ v : Fin n, G.edist u v ≤ est u v ∧ est u v ≤ distAtLeastDeg G D u v + 2) :
    let dtilde := (generalizeToKProg n δ k U est).eval (graphOracle G)
    (∀ u v : Fin n, G.edist u v ≤ dtilde u v ∧ dtilde u v ≤ distAtLeastDeg G D u v + 2 * k) ∧
    (((generalizeToKProg n δ k U est).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      28 * (k : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
        (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by
  have hn : 1 ≤ n := by omega
  set adj : Fin n → List (Fin n) := fun u => (G.neighborFinset u).toList
  have hnodup : ∀ u, (adj u).Nodup := fun u => Finset.nodup_toList _
  have hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v := fun u v => by
    simp [adj, SimpleGraph.mem_neighborFinset]
  have hadj_eval :
      (runAllFin fun u => FreeM.lift (GraphOp.adjList u)).eval (graphOracle G) = adj := by
    rw [eval_runAllFin]; funext u; rfl
  have hadj_cost : (runAllFin fun u => FreeM.lift (GraphOp.adjList u)).cost
      (graphOracle G) (graphWeight G) ≤ n * n := by
    rw [cost_runAllFin]
    calc ∑ u : Fin n, (FreeM.lift (GraphOp.adjList u)).cost (graphOracle G) (graphWeight G)
        ≤ ∑ _u : Fin n, n := Finset.sum_le_sum fun u _ => by
          simp only [FreeM.cost_lift, graphWeight_adjList]
          have hlt : G.degree u < n := by simpa using G.degree_lt_card_verts u
          omega
      _ = n * n := by simp [Finset.sum_const, Fintype.card_fin]
  have hspec := lem_generalizetok_on_adj G G adj hnodup hadj hk hδ hδD hDn U hU est hest
  constructor
  · intro u v
    simp only [generalizeToKProg, FreeM.eval_bind, hadj_eval]
    exact hspec.1 u v
  · simp only [generalizeToKProg, FreeM.cost_bind, hadj_eval]
    push_cast
    have hL1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
    have hδpow1 : (1 : ℝ) ≤ (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hδ) (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hreadR : (((runAllFin fun u => FreeM.lift (GraphOp.adjList u)).cost
        (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        (k : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by
      have hnn : (((runAllFin fun u => FreeM.lift (GraphOp.adjList u)).cost
          (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        calc _ ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hadj_cost
          _ = (n : ℝ) ^ 2 := by push_cast; ring
      have hfac : (1 : ℝ) ≤ (k : ℝ) * ((δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2) :=
        one_le_mul_of_one_le_of_one_le hk1 (one_le_mul_of_one_le_of_one_le hδpow1 (one_le_pow₀ hL1))
      calc _ ≤ (n : ℝ) ^ 2 * 1 := by linarith
        _ ≤ (n : ℝ) ^ 2 * ((k : ℝ) * ((δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
              (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (k : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
              (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by ring
    have htail : (((generalizeToKOnAdjProg n δ k adj U est).cost
        (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        26 * (k : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by
      have hnn : 0 ≤ (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
          (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by positivity
      calc _ ≤ (26 * ((k - 1 : ℕ) : ℝ)) *
              ((n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
                (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2) := by linarith [hspec.2]
        _ ≤ (26 * (k : ℝ)) *
              ((n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
                (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = _ := by ring
    linarith

/-- **Lemma 4.2** (`lem:generalizetok`, `main.tex:724-766`):
under the standing maximum-degree $\le 2D$ convention of `main.tex:733`, extends $+2$-estimates
out of a degree-$\delta$ hitting set `U` to `IsBoundedDegApprox G D (2 * k)` for all pairs in
$\widetilde{O}_k(n^2 \delta^{1 / (k - 1)})$ time. -/
theorem lem_generalizetok {n δ D k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 2 ≤ k) (hδ : 1 ≤ δ) (hδD : δ ≤ D) (hDn : D ≤ n)
    (hmaxDeg : ∀ x : Fin n, G.degree x ≤ 2 * D)
    (U : Finset (Fin n)) (hU : IsHittingSet G δ U)
    (est : Fin n → Fin n → ℕ∞)
    (hest : ∀ u ∈ U, ∀ v : Fin n, G.edist u v ≤ est u v ∧ est u v ≤ distDegRange G D u v + 2) :
    IsBoundedDegApprox G D (2 * k) ((generalizeToKProg n δ k U est).eval (graphOracle G)) ∧
    (((generalizeToKProg n δ k U est).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      28 * (k : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) *
        (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by
  have heq : ∀ u v : Fin n, distAtLeastDeg G D u v = distDegRange G D u v := fun u v =>
    distAtLeastDeg_eq_distDegRange_of_maxDeg_le hmaxDeg u v
  have hest' : ∀ u ∈ U, ∀ v : Fin n, G.edist u v ≤ est u v ∧ est u v ≤ distAtLeastDeg G D u v + 2 :=
    fun u hu v => by rw [heq u v]; exact hest u hu v
  have h := lem_generalizetok_atLeastDeg G hk hδ hδD hDn U hU est hest'
  refine ⟨fun u v => ?_, h.2⟩
  have huv := h.1 u v
  rw [heq u v] at huv
  exact ⟨huv.1, by simpa [Nat.cast_mul] using huv.2⟩

end GeneralizeToK

/-! ### Theorem 1.2 (`thm:mainplus2k`): Deterministic $+2k$-APSP for $k \ge 2$ -/

section MainPlusTwoK

/-- Single dyadic-scale subroutine for **Theorem 1.2**: runs `corSparseProg` below the degree
threshold `⌈n^x⌉₊`, and otherwise combines `detHittingSetOnAdj`, `plusTwoSubsetProg` (Lemma 4.1),
and `generalizeToKOnAdjProg` (Lemma 4.2). -/
noncomputable def plusTwoKScaleProg (k : ℕ) (x : ℝ) (n D : ℕ) :
    GraphProg n (Fin n → Fin n → ℕ∞) :=
  if D ≤ ⌈(n : ℝ) ^ x⌉₊ then
    corSparseProg n k (2 * D)
  else do
    let δ := min (max 1 ⌊(n : ℝ) ^ (((k : ℝ) - 1) / ((k : ℝ) + 1) * x)⌋₊) D
    let d := min (max 1 ⌊(n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1) * x)⌋₊) (D - 1)
    let adjH ← lowDegAdjProg n (2 * D)
    GraphProg.charge (n * n + 1)
    let U := detHittingSetOnAdj n δ adjH
    let est ← plusTwoSubsetProg n D d U
    generalizeToKOnAdjProg n δ k adjH U est

/-- Deterministic $+2k$-APSP algorithm (**Theorem 1.2**, `thm:mainplus2k`,
`main.tex:216-219, 792-813`) parameterized by `k ≥ 2` and balancing exponent `x ∈ (0, 1)`. -/
noncomputable def plusTwoKProg (k : ℕ) (x : ℝ) (n : ℕ) :
    GraphProg n (Fin n → Fin n → ℕ∞) :=
  dyadicCombineProg n k (plusTwoKScaleProg k x n)

private theorem plusTwoK_dense_scale_spec {k n D : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hk : 2 ≤ k) (hn : 1 ≤ n) (hDn : D ≤ n)
    {x ε cMM : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hε : 0 < ε) (hcMM : 0 < cMM)
    (hDgt : ⌈(n : ℝ) ^ x⌉₊ < D)
    (hMM_bound : (rectMatMulSize ℂ
      ⌈(n : ℝ) ^ (1 - ((k : ℝ) - 1) / ((k : ℝ) + 1) * x)⌉₊
      ⌈(n : ℝ) ^ (1 - x)⌉₊
      ⌈(n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1) * x)⌉₊ : ℝ) ≤
      cMM * (n : ℝ) ^ ((1 + x) + ε / 2)) :
    let α : ℝ := 2 + x / ((k : ℝ) + 1)
    let lg : ℝ := (Nat.log 2 (n + 2) + 1 : ℝ)
    IsBoundedDegApprox G D (2 * k) ((plusTwoKScaleProg k x n D).eval (graphOracle G)) ∧
    (((plusTwoKScaleProg k x n D).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      (200 * ((k + 1 : ℕ) : ℝ) + 100 + 6000000 * cMM) * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
  classical
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  set δexp : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 1) * x
  set γ₁ : ℝ := 1 - δexp
  set γ₂ : ℝ := 1 - x
  set γ₃ : ℝ := (k : ℝ) / ((k : ℝ) + 1) * x
  set α : ℝ := 2 + x / ((k : ℝ) + 1)
  set lg : ℝ := (Nat.log 2 (n + 2) + 1 : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlg1 : 1 ≤ lg := by
    dsimp only [lg]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hδexp_pos : 0 < δexp := mul_pos (div_pos (by linarith) hkp1_pos) hx0
  have hγ₃_pos : 0 < γ₃ := by dsimp only [γ₃]; positivity
  have hδexp_lt_γ₃ : δexp < γ₃ := by
    dsimp only [δexp, γ₃]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hkp1_pos) hx0
  have hγ₃_lt_x : γ₃ < x := by
    dsimp only [γ₃]
    have hfrac : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one hkp1_pos).mpr (by linarith)
    nlinarith
  have hγ₁_nn : 0 ≤ γ₁ := by dsimp only [γ₁]; linarith
  have hγ₂_nn : 0 ≤ γ₂ := by dsimp only [γ₂]; linarith
  have hγ₃_nn : 0 ≤ γ₃ := hγ₃_pos.le
  have hα_ge2 : 2 ≤ α := by
    have : 0 ≤ x / ((k : ℝ) + 1) := div_nonneg hx0.le hkp1_pos.le
    dsimp only [α]; linarith
  have hn_α_le : (n : ℝ) ^ α ≤ (n : ℝ) ^ (α + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (α + ε / 2) := by
    have : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (α + ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    simpa only [Real.rpow_two] using this
  have hDnot : ¬ D ≤ ⌈(n : ℝ) ^ x⌉₊ := Nat.not_le.mpr hDgt
  have hnδ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δexp := Real.one_le_rpow hn1 hδexp_pos.le
  have hnγ₃_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ γ₃ := Real.one_le_rpow hn1 hγ₃_pos.le
  have hflδ_ge1 : 1 ≤ ⌊(n : ℝ) ^ δexp⌋₊ := Nat.le_floor (by simpa using hnδ_ge1)
  have hflγ₃_ge1 : 1 ≤ ⌊(n : ℝ) ^ γ₃⌋₊ := Nat.le_floor (by simpa using hnγ₃_ge1)
  have hflγ₃_lt_D : ⌊(n : ℝ) ^ γ₃⌋₊ ≤ D - 1 := by
    have h1 : (⌊(n : ℝ) ^ γ₃⌋₊ : ℝ) ≤ (n : ℝ) ^ γ₃ := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ γ₃ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le hn1 hγ₃_lt_x.le
    have h3 : (n : ℝ) ^ x ≤ (⌈(n : ℝ) ^ x⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : ⌊(n : ℝ) ^ γ₃⌋₊ ≤ ⌈(n : ℝ) ^ x⌉₊ := by exact_mod_cast h1.trans (h2.trans h3)
    omega
  have hflδ_le_D : ⌊(n : ℝ) ^ δexp⌋₊ ≤ D := by
    have h1 : (⌊(n : ℝ) ^ δexp⌋₊ : ℝ) ≤ (n : ℝ) ^ δexp := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ δexp ≤ (n : ℝ) ^ γ₃ := Real.rpow_le_rpow_of_exponent_le hn1 hδexp_lt_γ₃.le
    have h3 : (n : ℝ) ^ γ₃ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le hn1 hγ₃_lt_x.le
    have h4 : (n : ℝ) ^ x ≤ (⌈(n : ℝ) ^ x⌉₊ : ℝ) := Nat.le_ceil _
    have h5 : ⌊(n : ℝ) ^ δexp⌋₊ ≤ ⌈(n : ℝ) ^ x⌉₊ := by
      exact_mod_cast h1.trans (h2.trans (h3.trans h4))
    omega
  set δ := min (max 1 ⌊(n : ℝ) ^ δexp⌋₊) D
  set d := min (max 1 ⌊(n : ℝ) ^ γ₃⌋₊) (D - 1)
  have hδ_eq : δ = ⌊(n : ℝ) ^ δexp⌋₊ := by
    dsimp only [δ]; rw [max_eq_right hflδ_ge1, min_eq_left hflδ_le_D]
  have hd_eq : d = ⌊(n : ℝ) ^ γ₃⌋₊ := by
    dsimp only [d]; rw [max_eq_right hflγ₃_ge1, min_eq_left hflγ₃_lt_D]
  have hδ1 : 1 ≤ δ := by rw [hδ_eq]; exact hflδ_ge1
  have hδD : δ ≤ D := by rw [hδ_eq]; exact hflδ_le_D
  have hd1 : 1 ≤ d := by rw [hd_eq]; exact hflγ₃_ge1
  have hdD : d < D := by omega
  set H := lowDegGraph G (2 * D)
  have hlowSpec := lowDegAdjProg_spec G (2 * D)
  set adjH := (lowDegAdjProg n (2 * D)).eval (graphOracle G)
  set U := detHittingSetOnAdj n δ adjH
  have hU_spec := detHittingSetOnAdj_spec H adjH hlowSpec.1 hlowSpec.2.1 hδ1 (by omega)
  have hnew := lem_newgeneral_lowDeg G U hn hd1 hdD hDn
  set est := (plusTwoSubsetProg n D d U).eval (graphOracle G)
  have hgen := lem_generalizetok_on_adj G H adjH hlowSpec.1 hlowSpec.2.1 hk hδ1 hδD hDn
    U hU_spec.1 est hnew.1
  constructor
  · intro u v
    simp only [plusTwoKScaleProg, ite_eq_right hDnot, FreeM.eval_bind]
    have h := hgen.1 u v
    have h2 : (generalizeToKOnAdjProg n δ k adjH U est).eval (graphOracle G) u v ≤
        distAtLeastDeg H D u v + ((2 * k : ℕ) : ℕ∞) := by simpa [Nat.cast_mul] using h.2
    exact ⟨(edist_le_lowDegGraph_edist G (2 * D) u v).trans h.1,
      h2.trans (add_le_add (lowDegGraph_distAtLeastDeg_le_distDegRange G D u v) le_rfl)⟩
  · simp only [plusTwoKScaleProg, ite_eq_right hDnot, FreeM.cost_bind, cost_graphCharge]
    have hD_geR : (n : ℝ) ^ x ≤ (D : ℝ) :=
      (Nat.le_ceil ((n : ℝ) ^ x)).trans (by exact_mod_cast hDgt.le)
    have hδ_leR : (δ : ℝ) ≤ (n : ℝ) ^ δexp := by rw [hδ_eq]; exact Nat.floor_le (by positivity)
    have hδ_geR : (n : ℝ) ^ δexp / 2 ≤ (δ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ δexp)
      have h1R : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
      rw [← hδ_eq] at hlt; linarith
    have hd_leR : (d : ℝ) ≤ (n : ℝ) ^ γ₃ := by rw [hd_eq]; exact Nat.floor_le (by positivity)
    have hd_geR : (n : ℝ) ^ γ₃ / 2 ≤ (d : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ γ₃)
      have h1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      rw [← hd_eq] at hlt; linarith
    have hU_cardR : (U.card : ℝ) ≤ 4 * lg * (n : ℝ) ^ γ₁ := by
      have h1 : (U.card : ℝ) ≤ ((n : ℝ) / (δ : ℝ)) * Real.log (n : ℝ) + 1 := by
        have ha : (U.card : ℝ) ≤ (⌊((n : ℝ) / (δ : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) + 1 := by
          exact_mod_cast hU_spec.2
        have hb : (⌊((n : ℝ) / (δ : ℝ)) * Real.log (n : ℝ)⌋₊ : ℝ) ≤
            ((n : ℝ) / (δ : ℝ)) * Real.log (n : ℝ) :=
          Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg hn1))
        linarith
      have hdiv : (n : ℝ) / (δ : ℝ) ≤ 2 * (n : ℝ) ^ γ₁ := by
        have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
        rw [div_le_iff₀ hδpos]
        have hmul : (n : ℝ) ^ γ₁ * (n : ℝ) ^ δexp = (n : ℝ) := by
          rw [← Real.rpow_add hn0]
          have : γ₁ + δexp = 1 := by dsimp only [γ₁]; ring
          rw [this, Real.rpow_one]
        calc (n : ℝ) = (n : ℝ) ^ γ₁ * (n : ℝ) ^ δexp := hmul.symm
          _ = 2 * (n : ℝ) ^ γ₁ * ((n : ℝ) ^ δexp / 2) := by ring
          _ ≤ 2 * (n : ℝ) ^ γ₁ * (δ : ℝ) := mul_le_mul_of_nonneg_left hδ_geR (by positivity)
      have hlogL : Real.log (n : ℝ) ≤ lg := real_log_le_natLog2_succ hn
      have h1n : (1 : ℝ) ≤ (n : ℝ) ^ γ₁ := Real.one_le_rpow hn1 hγ₁_nn
      calc (U.card : ℝ) ≤ ((n : ℝ) / (δ : ℝ)) * Real.log (n : ℝ) + 1 := h1
        _ ≤ (2 * (n : ℝ) ^ γ₁) * lg + (n : ℝ) ^ γ₁ * lg := by
            have hA := mul_le_mul hdiv hlogL (Real.log_nonneg hn1) (by positivity)
            have hB : (1 : ℝ) ≤ (n : ℝ) ^ γ₁ * lg := one_le_mul_of_one_le_of_one_le h1n hlg1
            linarith
        _ ≤ 4 * lg * (n : ℝ) ^ γ₁ := by nlinarith only [h1n, hlg1]
    have hcost_low : (((lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
        (n * n + 1) : ℕ) : ℝ) ≤ 14 * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
      have hnat : (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
          (n * n + 1) ≤ 14 * (n * n) := by
        have hlow := hlowSpec.2.2
        have hmin : min (2 * D) n ≤ n := min_le_right _ _
        have h1 : n * (min (2 * D) n + 1) ≤ 2 * (n * n) := by nlinarith only [hmin, hn]
        have h2 : n ≤ n * n := Nat.le_mul_self n
        have h3 : 1 ≤ n * n := Nat.mul_pos hn hn
        have h5 : 5 * n * (min (2 * D) n + 1) = 5 * (n * (min (2 * D) n + 1)) := by ring
        omega
      have h1 : (((lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
          (n * n + 1) : ℕ) : ℝ) ≤ 14 * (n : ℝ) ^ 2 := by
        calc _ ≤ ((14 * (n * n) : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = 14 * (n : ℝ) ^ 2 := by push_cast; ring
      have hlg2 : (1 : ℝ) ≤ lg ^ 2 := one_le_pow₀ hlg1
      calc _ ≤ 14 * (n : ℝ) ^ 2 := h1
        _ ≤ 14 * (lg ^ 2 * (n : ℝ) ^ (α + ε / 2)) := by
            have := mul_le_mul hlg2 hn2_le (by positivity) (by positivity)
            linarith
        _ = 14 * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by ring
    have hcost_new : (((plusTwoSubsetProg n D d U).cost
        (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        (140 + 6000000 * cMM) * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
      have hnewR : (((plusTwoSubsetProg n D d U).cost
          (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          60 * (n : ℝ) ^ 2 * lg ^ 2 +
          10 * (U.card : ℝ) * (n : ℝ) * (d : ℝ) * lg +
          26000 * ((n / d : ℕ) : ℝ) * lg *
            (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ) := by
        have hc := (Nat.cast_le (α := ℝ)).mpr hnew.2
        push_cast at hc
        have hring : 60 * (n : ℝ) * (n : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ^ 2 +
            10 * (U.card : ℝ) * (n : ℝ) * (d : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) +
            26000 * ((n / d : ℕ) : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) *
              (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ) =
            60 * (n : ℝ) ^ 2 * lg ^ 2 +
            10 * (U.card : ℝ) * (n : ℝ) * (d : ℝ) * lg +
            26000 * ((n / d : ℕ) : ℝ) * lg *
              (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ) := by dsimp only [lg]; ring
        linarith
      have hT1 : 60 * (n : ℝ) ^ 2 * lg ^ 2 ≤ 60 * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
        have := mul_le_mul_of_nonneg_left hn2_le (show (0 : ℝ) ≤ 60 * lg ^ 2 by positivity)
        linarith
      have hT2 : 10 * (U.card : ℝ) * (n : ℝ) * (d : ℝ) * lg ≤
          40 * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
        have hexp : (n : ℝ) ^ γ₁ * (n : ℝ) * (n : ℝ) ^ γ₃ = (n : ℝ) ^ α := by
          calc (n : ℝ) ^ γ₁ * (n : ℝ) * (n : ℝ) ^ γ₃
              = (n : ℝ) ^ γ₁ * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ γ₃ := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (γ₁ + 1 + γ₃) := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
            _ = (n : ℝ) ^ α := by
                congr 1; dsimp only [γ₁, δexp, γ₃, α]; field_simp; ring
        calc 10 * (U.card : ℝ) * (n : ℝ) * (d : ℝ) * lg
            ≤ 10 * (4 * lg * (n : ℝ) ^ γ₁) * (n : ℝ) * ((n : ℝ) ^ γ₃) * lg := by
              have hA := mul_le_mul_of_nonneg_left hU_cardR (by norm_num : (0 : ℝ) ≤ 10)
              have hB := mul_le_mul hA hd_leR (by positivity) (by positivity)
              have hC := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (n : ℝ) * lg)
              linarith
          _ = 40 * lg ^ 2 * ((n : ℝ) ^ γ₁ * (n : ℝ) * (n : ℝ) ^ γ₃) := by ring
          _ = 40 * lg ^ 2 * (n : ℝ) ^ α := by rw [hexp]
          _ ≤ 40 * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) :=
              mul_le_mul_of_nonneg_left hn_α_le (by positivity)
      have hT3 : 26000 * ((n / d : ℕ) : ℝ) * lg *
          (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ) ≤
          6000000 * cMM * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
        set m₁ := ⌈(n : ℝ) ^ γ₁⌉₊
        set m₂ := ⌈(n : ℝ) ^ γ₂⌉₊
        set m₃ := ⌈(n : ℝ) ^ γ₃⌉₊
        have hm₁ : 1 ≤ m₁ := Nat.le_ceil _ |> fun h => by
          have : (1 : ℝ) ≤ (n : ℝ) ^ γ₁ := Real.one_le_rpow hn1 hγ₁_nn
          exact_mod_cast this.trans h
        have hm₂ : 1 ≤ m₂ := Nat.le_ceil _ |> fun h => by
          have : (1 : ℝ) ≤ (n : ℝ) ^ γ₂ := Real.one_le_rpow hn1 hγ₂_nn
          exact_mod_cast this.trans h
        have hm₃ : 1 ≤ m₃ := Nat.le_ceil _ |> fun h => by
          have : (1 : ℝ) ≤ (n : ℝ) ^ γ₃ := Real.one_le_rpow hn1 hγ₃_nn
          exact_mod_cast this.trans h
        have hU_nat : U.card ≤ (4 * (Nat.log 2 (n + 2) + 1)) * m₁ := by
          have h1 : (U.card : ℝ) ≤ (4 * lg) * (m₁ : ℝ) := by
            have hm : (n : ℝ) ^ γ₁ ≤ (m₁ : ℝ) := Nat.le_ceil _
            exact hU_cardR.trans (by
              have := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 4 * lg by positivity)
              linarith)
          have hcast : ((4 * (Nat.log 2 (n + 2) + 1) * m₁ : ℕ) : ℝ) = (4 * lg) * (m₁ : ℝ) := by
            push_cast [lg]; ring
          rw [← hcast] at h1
          exact_mod_cast h1
        have hs0_nat : (n + D - 1) / D ≤ 2 * m₂ := by
          have h1 : ((n + D - 1) / D : ℕ) * D ≤ n + D - 1 := Nat.div_mul_le_self _ _
          have h1R : (((n + D - 1) / D : ℕ) : ℝ) * (D : ℝ) ≤ 2 * (n : ℝ) := by
            have : ((n + D - 1) / D : ℕ) * D ≤ 2 * n := by omega
            exact_mod_cast this
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
          have hmul : (n : ℝ) ^ γ₂ * (n : ℝ) ^ x = (n : ℝ) := by
            rw [← Real.rpow_add hn0]; dsimp only [γ₂]; ring_nf; exact Real.rpow_one _
          have h2R : (((n + D - 1) / D : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ γ₂ := by
            rw [← mul_le_mul_iff_left₀ hDpos]
            calc (((n + D - 1) / D : ℕ) : ℝ) * (D : ℝ) ≤ 2 * (n : ℝ) := h1R
              _ = 2 * ((n : ℝ) ^ γ₂ * (n : ℝ) ^ x) := by rw [hmul]
              _ = 2 * (n : ℝ) ^ γ₂ * (n : ℝ) ^ x := by ring
              _ ≤ 2 * (n : ℝ) ^ γ₂ * (D : ℝ) :=
                  mul_le_mul_of_nonneg_left hD_geR (by positivity)
          have hm : (n : ℝ) ^ γ₂ ≤ (m₂ : ℝ) := Nat.le_ceil _
          have hcast : (((n + D - 1) / D : ℕ) : ℝ) ≤ ((2 * m₂ : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast hcast
        have hd_nat : d ≤ 1 * m₃ := by
          rw [one_mul]
          exact_mod_cast hd_leR.trans (Nat.le_ceil _)
        have hmono := rectMatMulSize_mono (K := ℂ) hU_nat hs0_nat hd_nat
        have htile := rectMatMulSize_tiling_mul
          (p₁ := 4 * (Nat.log 2 (n + 2) + 1)) (p₂ := 2) (p₃ := 1)
          (by omega) (by norm_num) le_rfl hm₁ hm₂ hm₃
        have hR1 : 1 ≤ rectMatMulSize ℂ m₁ m₂ m₃ := by
          have hio := io_le_five_mul_rectMatMulSize (K := ℂ) hm₁ hm₂ hm₃
          have : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁ hm₂
          omega
        have h1le : 1 ≤ (Nat.log 2 (n + 2) + 1) * rectMatMulSize ℂ m₁ m₂ m₃ :=
          Nat.mul_pos (Nat.succ_pos _) hR1
        have h56 : 7 * (4 * (Nat.log 2 (n + 2) + 1)) * 2 * 1 * rectMatMulSize ℂ m₁ m₂ m₃ =
            56 * ((Nat.log 2 (n + 2) + 1) * rectMatMulSize ℂ m₁ m₂ m₃) := by ring
        have h57 : 57 * (Nat.log 2 (n + 2) + 1) * rectMatMulSize ℂ m₁ m₂ m₃ =
            57 * ((Nat.log 2 (n + 2) + 1) * rectMatMulSize ℂ m₁ m₂ m₃) := by ring
        have hMM_nat : rectMatMulSize ℂ U.card ((n + D - 1) / D) d ≤
            57 * (Nat.log 2 (n + 2) + 1) * rectMatMulSize ℂ m₁ m₂ m₃ := by
          have hc := hmono.trans (Nat.add_le_add_right htile 1)
          omega
        have hMM_R : (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ) ≤
            57 * cMM * lg * (n : ℝ) ^ ((1 + x) + ε / 2) := by
          have h1 : (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ) ≤
              57 * lg * (rectMatMulSize ℂ m₁ m₂ m₃ : ℝ) := by
            have := (Nat.cast_le (α := ℝ)).mpr hMM_nat
            push_cast at this
            simpa only [lg] using this
          calc (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ)
              ≤ 57 * lg * (rectMatMulSize ℂ m₁ m₂ m₃ : ℝ) := h1
            _ ≤ 57 * lg * (cMM * (n : ℝ) ^ ((1 + x) + ε / 2)) :=
                mul_le_mul_of_nonneg_left hMM_bound (by positivity)
            _ = 57 * cMM * lg * (n : ℝ) ^ ((1 + x) + ε / 2) := by ring
        have hnd_R : ((n / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - γ₃) := by
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          have h1 : ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self n d
          have hmul : (n : ℝ) ^ (1 - γ₃) * (n : ℝ) ^ γ₃ = (n : ℝ) := by
            rw [← Real.rpow_add hn0]; ring_nf; exact Real.rpow_one _
          rw [← mul_le_mul_iff_left₀ hdpos]
          calc ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := h1
            _ = (n : ℝ) ^ (1 - γ₃) * (n : ℝ) ^ γ₃ := hmul.symm
            _ = 2 * (n : ℝ) ^ (1 - γ₃) * ((n : ℝ) ^ γ₃ / 2) := by ring
            _ ≤ 2 * (n : ℝ) ^ (1 - γ₃) * (d : ℝ) :=
                mul_le_mul_of_nonneg_left hd_geR (by positivity)
        have hexp_mm : (n : ℝ) ^ (1 - γ₃) * (n : ℝ) ^ ((1 + x) + ε / 2) =
            (n : ℝ) ^ (α + ε / 2) := by
          rw [← Real.rpow_add hn0]
          congr 1; dsimp only [γ₃, α]; field_simp; ring
        calc 26000 * ((n / d : ℕ) : ℝ) * lg *
              (rectMatMulSize ℂ U.card ((n + D - 1) / D) d : ℝ)
            ≤ 26000 * (2 * (n : ℝ) ^ (1 - γ₃)) * lg *
                (57 * cMM * lg * (n : ℝ) ^ ((1 + x) + ε / 2)) := by
              have hA := mul_le_mul_of_nonneg_left hnd_R (by norm_num : (0 : ℝ) ≤ 26000)
              have hB := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ lg)
              exact mul_le_mul hB hMM_R (by positivity) (by positivity)
          _ = 2964000 * cMM * lg ^ 2 *
                ((n : ℝ) ^ (1 - γ₃) * (n : ℝ) ^ ((1 + x) + ε / 2)) := by ring
          _ = 2964000 * cMM * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by rw [hexp_mm]
          _ ≤ 6000000 * cMM * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
              have hnn : 0 ≤ cMM * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by positivity
              nlinarith only [hnn]
      linarith
    have hcost_gen : (((generalizeToKOnAdjProg n δ k adjH U est).cost
        (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        26 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
      have hδpow_le : (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (x / ((k : ℝ) + 1)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hδ_leR
          (show (0 : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) by positivity)
        rw [← Real.rpow_mul hn0.le] at h1
        have hexp : δexp * (1 / ((k - 1 : ℕ) : ℝ)) = x / ((k : ℝ) + 1) := by
          rw [hkm1_cast]
          dsimp only [δexp]
          have hne : (k : ℝ) - 1 ≠ 0 := by linarith
          field_simp
        rwa [hexp] at h1
      have hprod : (n : ℝ) ^ 2 * (n : ℝ) ^ (x / ((k : ℝ) + 1)) ≤ (n : ℝ) ^ (α + ε / 2) := by
        have heq : (n : ℝ) ^ 2 * (n : ℝ) ^ (x / ((k : ℝ) + 1)) = (n : ℝ) ^ α := by
          rw [← Real.rpow_two, ← Real.rpow_add hn0]
        rw [heq]; exact hn_α_le
      have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k - 1 ≤ k + 1 by omega)
      have h1 := hgen.2
      have hrew : (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 = lg ^ 2 := rfl
      rw [hrew] at h1
      calc (((generalizeToKOnAdjProg n δ k adjH U est).cost
            (graphOracle G) (graphWeight G) : ℕ) : ℝ)
          ≤ 26 * ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (δ : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) * lg ^ 2 := h1
        _ ≤ 26 * ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (x / ((k : ℝ) + 1)) * lg ^ 2 := by
            have hA := mul_le_mul_of_nonneg_left hkm1_le (by norm_num : (0 : ℝ) ≤ 26)
            have hB := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (n : ℝ) ^ 2)
            have hC := mul_le_mul hB hδpow_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hC (by positivity)
        _ = 26 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 *
              ((n : ℝ) ^ 2 * (n : ℝ) ^ (x / ((k : ℝ) + 1))) := by ring
        _ ≤ 26 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    have hsum_cast : ((((lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
        (n * n + 1 + ((plusTwoSubsetProg n D d U).cost (graphOracle G) (graphWeight G) +
          (generalizeToKOnAdjProg n δ k adjH U est).cost (graphOracle G) (graphWeight G))) :
          ℕ) : ℝ)) =
        (((lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) + (n * n + 1) : ℕ) : ℝ) +
        (((plusTwoSubsetProg n D d U).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) +
        (((generalizeToKOnAdjProg n δ k adjH U est).cost (graphOracle G) (graphWeight G) :
          ℕ) : ℝ) := by push_cast; ring
    rw [hsum_cast]
    have hcoeff : 14 + (140 + 6000000 * cMM) + 26 * ((k + 1 : ℕ) : ℝ) ≤
        200 * ((k + 1 : ℕ) : ℝ) + 100 + 6000000 * cMM := by
      have : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 1 by omega)
      linarith
    have hnn : 0 ≤ lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by positivity
    nlinarith only [hcost_low, hcost_new, hcost_gen, hcoeff, hnn]

/-- **Theorem 1.2** (`thm:mainplus2k`, `main.tex:216-219, 792-813`):
for every $k \ge 2$, let $x \in (0, 1)$ be the unique solution to
$1 + x = \omega(1 - \frac{k-1}{k+1} x, 1 - x, \frac{k}{k+1} x)$
(existence and uniqueness proved in `exists_unique_plus2k_exponent`). Then for every
$\varepsilon > 0$, `plusTwoKProg k x` deterministically computes a $+2k$-approximation to APSP on
every $n$-vertex unweighted undirected graph ($n \ge 1$) in
$O(n^{2 + x / (k + 1) + \varepsilon})$ time. -/
theorem thm_mainplus2k {k : ℕ} (hk : 2 ≤ k) {x ε : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hx_eq : 1 + x = rectOmega ℂ (1 - ((k : ℝ) - 1) / ((k : ℝ) + 1) * x) (1 - x)
      ((k : ℝ) / ((k : ℝ) + 1) * x))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
      IsAdditiveApprox G (2 * k) ((plusTwoKProg k x n).eval (graphOracle G)) ∧
      (((plusTwoKProg k x n).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ (2 + x / ((k : ℝ) + 1) + ε) := by
  classical
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set δexp : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 1) * x
  set γ₁ : ℝ := 1 - δexp
  set γ₂ : ℝ := 1 - x
  set γ₃ : ℝ := (k : ℝ) / ((k : ℝ) + 1) * x
  set α : ℝ := 2 + x / ((k : ℝ) + 1)
  have hγ₁_nn : 0 ≤ γ₁ := by
    have hfrac : ((k : ℝ) - 1) / ((k : ℝ) + 1) ≤ 1 := (div_le_one hkp1_pos).mpr (by linarith)
    dsimp only [γ₁, δexp]; nlinarith
  have hγ₂_nn : 0 ≤ γ₂ := by dsimp only [γ₂]; linarith
  have hγ₃_nn : 0 ≤ γ₃ := by dsimp only [γ₃]; positivity
  have hα_ge2 : 2 ≤ α := by
    have : 0 ≤ x / ((k : ℝ) + 1) := div_nonneg hx0.le hkp1_pos.le
    dsimp only [α]; linarith
  have hrect_lt : rectOmega ℂ γ₁ γ₂ γ₃ < (1 + x) + ε / 2 := by
    dsimp only [γ₁, γ₂, γ₃, δexp]; linarith [hx_eq]
  obtain ⟨cMM, hcMM, hMM_bound⟩ := exists_rectMatMulSize_le_of_rectOmega_lt
    (K := ℂ) hγ₁_nn hγ₂_nn hγ₃_nn hrect_lt
  obtain ⟨cLog, hcLog, hLog_bound⟩ := exists_polylog_le_rpow 3 (by linarith : 0 < ε / 2)
  set Cscale : ℝ := 200 * ((k + 1 : ℕ) : ℝ) + 100 + 6000000 * cMM
  have hCscale_pos : 0 < Cscale := by positivity
  set Ctot : ℝ := (100 * ((k + 1 : ℕ) : ℝ) + 4 + Cscale) * cLog
  refine ⟨Ctot, by positivity, fun n G _ hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set lg : ℝ := (Nat.log 2 (n + 2) + 1 : ℝ)
  have hlg1 : 1 ≤ lg := by
    dsimp only [lg]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hn_α_le : (n : ℝ) ^ α ≤ (n : ℝ) ^ (α + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (α + ε / 2) := by
    have : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (α + ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    simpa only [Real.rpow_two] using this
  have hscale_spec : ∀ j < Nat.log 2 n,
      let D := 2 ^ (j + 1)
      IsBoundedDegApprox G D (2 * k) ((plusTwoKScaleProg k x n D).eval (graphOracle G)) ∧
      (((plusTwoKScaleProg k x n D).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        Cscale * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
    intro j hj
    set D := 2 ^ (j + 1)
    have hD2 : 2 ≤ D := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos j)
      simpa using this
    have hDn : D ≤ n := by
      have hj1 : j + 1 ≤ Nat.log 2 n := hj
      calc D = 2 ^ (j + 1) := rfl
        _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hj1
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
    by_cases hDle : D ≤ ⌈(n : ℝ) ^ x⌉₊
    · have hcs := cor_sparse (k := k) G hn (show 1 ≤ 2 * D by omega)
      simp only [plusTwoKScaleProg, ite_eq_left hDle]
      constructor
      · intro u v
        have h := hcs.1 u v
        have hsub : distMaxDegLe G (2 * D) u v ≤ distDegRange G D u v :=
          le_iInf fun p => le_iInf fun hp => distMaxDegLe_le_of_walk p hp.2
        exact ⟨h.1, h.2.trans (add_le_add hsub le_rfl)⟩
      · have hD_leR : (D : ℝ) ≤ 2 * (n : ℝ) ^ x := by
          have h1 : (D : ℝ) ≤ (⌈(n : ℝ) ^ x⌉₊ : ℝ) := by exact_mod_cast hDle
          have h2 : (⌈(n : ℝ) ^ x⌉₊ : ℝ) < (n : ℝ) ^ x + 1 := Nat.ceil_lt_add_one (by positivity)
          have h3 : (1 : ℝ) ≤ (n : ℝ) ^ x := Real.one_le_rpow hn1 hx0.le
          linarith
        have h2D_le : ((2 * D : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ x := by push_cast; linarith
        have hpow_le : ((2 * D : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
            4 * (n : ℝ) ^ (x / ((k : ℝ) + 1)) := by
          have h1 := Real.rpow_le_rpow (by positivity) h2D_le
            (show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity)
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
            ← Real.rpow_mul hn0.le] at h1
          have h4_le : (4 : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ 4 := by
            calc (4 : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
                ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity))
              _ = 4 := Real.rpow_one 4
          have hexp : x * (1 / ((k + 1 : ℕ) : ℝ)) = x / ((k : ℝ) + 1) := by push_cast; ring
          rw [hexp] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h4_le (by positivity))
        have hprod : (n : ℝ) ^ 2 * (n : ℝ) ^ (x / ((k : ℝ) + 1)) ≤ (n : ℝ) ^ (α + ε / 2) := by
          have heq : (n : ℝ) ^ 2 * (n : ℝ) ^ (x / ((k : ℝ) + 1)) = (n : ℝ) ^ α := by
            rw [← Real.rpow_two, ← Real.rpow_add hn0]
          rw [heq]; exact hn_α_le
        have hcost := hcs.2
        have h160 : 40 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ 2 *
            ((2 * D : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
            160 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) := by
          calc 40 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ 2 *
                ((2 * D : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
              ≤ 40 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ 2 *
                  (4 * (n : ℝ) ^ (x / ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = 160 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 *
                  ((n : ℝ) ^ 2 * (n : ℝ) ^ (x / ((k : ℝ) + 1))) := by ring
            _ ≤ 160 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ (α + ε / 2) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
        have hcoeff : 160 * ((k + 1 : ℕ) : ℝ) ≤ Cscale := by dsimp only [Cscale]; linarith
        have hrew : 40 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 * (n : ℝ) ^ 2 *
            ((2 * D : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) =
            40 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ 2 *
            ((2 * D : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := rfl
        rw [hrew] at hcost
        exact hcost.trans (h160.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)))
    · exact plusTwoK_dense_scale_spec G hk hn hDn hx0 hx1 hε hcMM (Nat.lt_of_not_le hDle)
        (hMM_bound n hn)
  have hcomb := dyadicCombineProg_spec (k := k) G hn (plusTwoKScaleProg k x n)
    fun j hj => (hscale_spec j hj).1
  refine ⟨hcomb.1, ?_⟩
  change (((dyadicCombineProg n k (plusTwoKScaleProg k x n)).cost
    (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤ _
  rw [hcomb.2]
  have hbase_cost : (((corSparseProg n k 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      100 * ((k + 1 : ℕ) : ℝ) * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by
    have hcs := (cor_sparse (k := k) G hn (by norm_num : 1 ≤ 2)).2
    have h2pow : (2 : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity))
        _ = 2 := Real.rpow_one 2
    have hlg23 : lg ^ 2 ≤ lg ^ 3 := pow_le_pow_right₀ hlg1 (by norm_num)
    have hrew : (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 = lg ^ 2 := rfl
    rw [hrew] at hcs
    calc (((corSparseProg n k 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ)
        ≤ 40 * ((k + 1 : ℕ) : ℝ) * lg ^ 2 * (n : ℝ) ^ 2 *
            ((2 : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := hcs
      _ ≤ 40 * ((k + 1 : ℕ) : ℝ) * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) * 2 := by
          have hA := mul_le_mul_of_nonneg_left hlg23
            (show (0 : ℝ) ≤ 40 * ((k + 1 : ℕ) : ℝ) by positivity)
          have hB := mul_le_mul hA hn2_le (by positivity) (by positivity)
          exact mul_le_mul hB (by simpa using h2pow) (by positivity) (by positivity)
      _ = 80 * ((k + 1 : ℕ) : ℝ) * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by ring
      _ ≤ 100 * ((k + 1 : ℕ) : ℝ) * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by
          have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by positivity
          nlinarith only [hnn]
  have hsum_scales : ((((List.range (Nat.log 2 n)).map fun j =>
      (plusTwoKScaleProg k x n (2 ^ (j + 1))).cost (graphOracle G) (graphWeight G)).sum : ℕ) :
      ℝ) ≤ Cscale * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by
    have hlist : ∀ (l : List ℕ), (∀ j ∈ l, j < Nat.log 2 n) →
        (((l.map fun j => (plusTwoKScaleProg k x n (2 ^ (j + 1))).cost
          (graphOracle G) (graphWeight G)).sum : ℕ) : ℝ) ≤
          (l.length : ℝ) * (Cscale * lg ^ 2 * (n : ℝ) ^ (α + ε / 2)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hj := (hscale_spec j (hl j List.mem_cons_self)).2
        have hjs := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        linarith
    have hb := hlist (List.range (Nat.log 2 n)) fun j hj => List.mem_range.mp hj
    rw [List.length_range] at hb
    have hlog_le : (Nat.log 2 n : ℝ) ≤ lg := by
      have : Nat.log 2 n ≤ Nat.log 2 (n + 2) + 1 :=
        (Nat.log_mono_right (by omega)).trans (Nat.le_succ _)
      dsimp only [lg]; exact_mod_cast this
    calc _ ≤ (Nat.log 2 n : ℝ) * (Cscale * lg ^ 2 * (n : ℝ) ^ (α + ε / 2)) := hb
      _ ≤ lg * (Cscale * lg ^ 2 * (n : ℝ) ^ (α + ε / 2)) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = Cscale * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by ring
  have hmerge : ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) ≤
      4 * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by
    have h1 : n * n * (Nat.log 2 n + 1) + 1 ≤ 2 * (n * n) * (Nat.log 2 (n + 2) + 1) := by
      have hlog_le : Nat.log 2 n + 1 ≤ Nat.log 2 (n + 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      have hnn : 1 ≤ n * n * (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_pos (Nat.mul_pos hn hn) (Nat.succ_pos _)
      have hle := Nat.mul_le_mul_left (n * n) hlog_le
      have h2 : 2 * (n * n) * (Nat.log 2 (n + 2) + 1) =
          n * n * (Nat.log 2 (n + 2) + 1) + n * n * (Nat.log 2 (n + 2) + 1) := by ring
      omega
    have h1R : ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 * lg := by
      calc _ ≤ ((2 * (n * n) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = 2 * (n : ℝ) ^ 2 * lg := by push_cast [lg]; ring
    have hlg13 : lg ≤ lg ^ 3 := by
      have := pow_le_pow_right₀ hlg1 (show 1 ≤ 3 by norm_num)
      simpa only [pow_one] using this
    calc ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ)
        ≤ 2 * (n : ℝ) ^ 2 * lg := h1R
      _ ≤ 2 * (n : ℝ) ^ (α + ε / 2) * lg ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn2_le (by norm_num)) hlg13
            (by positivity) (by positivity)
      _ ≤ 4 * lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by
          have hnn : 0 ≤ lg ^ 3 * (n : ℝ) ^ (α + ε / 2) := by positivity
          linarith
  have hlog3 : lg ^ 3 ≤ cLog * (n : ℝ) ^ (ε / 2) := by
    simpa only [lg, Nat.cast_add, Nat.cast_one] using hLog_bound n hn
  have hpow_comb : (n : ℝ) ^ (α + ε / 2) * (n : ℝ) ^ (ε / 2) =
      (n : ℝ) ^ (2 + x / ((k : ℝ) + 1) + ε) := by
    rw [← Real.rpow_add hn0]
    congr 1; dsimp only [α]; ring
  rw [Nat.cast_add, Nat.cast_add]
  calc (((corSparseProg n k 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) +
        (((((List.range (Nat.log 2 n)).map fun j =>
          (plusTwoKScaleProg k x n (2 ^ (j + 1))).cost (graphOracle G) (graphWeight G)).sum :
          ℕ) : ℝ) + ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ))
      ≤ (100 * ((k + 1 : ℕ) : ℝ) + 4 + Cscale) * (lg ^ 3 * (n : ℝ) ^ (α + ε / 2)) := by
        linarith
    _ ≤ (100 * ((k + 1 : ℕ) : ℝ) + 4 + Cscale) *
          ((cLog * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (α + ε / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog3 (by positivity)) (by positivity)
    _ = Ctot * ((n : ℝ) ^ (α + ε / 2) * (n : ℝ) ^ (ε / 2)) := by dsimp only [Ctot]; ring
    _ = Ctot * (n : ℝ) ^ (2 + x / ((k : ℝ) + 1) + ε) := by rw [hpow_comb]

end MainPlusTwoK

end Papers.arxiv_2511_04775
