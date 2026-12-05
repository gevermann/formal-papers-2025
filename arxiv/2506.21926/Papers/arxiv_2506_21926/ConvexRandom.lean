module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Tkachenko, Haitao Wang,
   "Computing Maximum Cliques in Unit Disk Graphs", arXiv:2506.21926,
   https://arxiv.org/abs/2506.21926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2506_21926.ConvexSweep
public import Papers.arxiv_2506_21926.Grid

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Randomized Convex-Position Algorithm Without a Given Point

Formalization of Section 5 and the final theorem (`main.tex:583-585`,
also summarized as $O(n^{15/7 + o(1)}) = O(n^{2.143})$ in `main.tex:92, 130`) of Anastasiia
Tkachenko and Haitao Wang, *"Computing Maximum Cliques in Unit Disk Graphs"* (`arXiv:2506.21926`),
together with concrete non-degenerate joint-hypothesis non-vacuity witnesses.

## Main definitions

* `kThresh`: threshold $k(n) = \lceil n^{6/7} \rceil$ separating small and large maximum cliques.
* `sampleCount`: random sample count $m(c, n) = \lceil c n^{1/7} \ln n \rceil$.
* `convexRandomMaxClique`: randomized algorithm combining `gridDecision` (Lemma 2), `gridMaxClique`
  (Theorem 1), and i.i.d. uniform sampling (`Cslib.Probability.PMF.iid`,
  `Cslib.Probability.PMF.uniformOfFintype`) driving `convexGivenPointMaxClique` (Theorem 2).

## Main results

* `theorem_convex_no_point`: Section 5 Theorem (`main.tex:583-585`), worst-case
  $O(n^{15/7 + o(1)})$ running time and high-probability optimality $\ge 1 - n^{-c}$ for any
  constant $c > 0$.
* `theorem_convex_no_point_2143`: explicit $O(n^{2.143})$ worst-case bound (`main.tex:92, 130`).
* Concrete 5-point non-complete convex-pentagon witness (`witnessPentagon`, `witnessSetup`) with
  points in $P_u$, $P_l \cap R_1$, and $P_l \cap R_2$, $\omega(G(P)) = 4 < 5$, and end-to-end
  non-vacuity theorems across all algorithms and complexity hypotheses.
-/

public section

namespace Papers.arxiv_2506_21926

open Cslib.Algorithms.Lean Cslib.Probability.PMF Filter

/-! ### Randomized algorithm parameters and definition -/

/-- Clique-size threshold $k(n) = \lceil n^{6/7} \rceil$ for Section 5 (`main.tex:567`). -/
noncomputable def kThresh (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ ((6 : ℝ) / 7)⌉₊

/-- Number of i.i.d. uniform samples $m(c, n) = \lceil c n^{1/7} \ln n \rceil$
(`main.tex:573`). -/
noncomputable def sampleCount (c : ℝ) (n : ℕ) : ℕ :=
  ⌈c * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ)⌉₊

/-- Runs `convexGivenPointMaxClique` sequentially over a list of sampled points in `P`, returning
the largest clique found. -/
private noncomputable def runSampledSweeps (ds : DynamicCobipartiteDS)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P) :
    List P → TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2)))
  | [] => pure ∅
  | p :: ps => do
    let c1 ← convexGivenPointMaxClique ds hconv p.2
    let c2 ← runSampledSweeps ds hconv ps
    pure (if c1.card < c2.card then c2 else c1)

/-- The randomized algorithm of Section 5 (`\label{sec:convexnopoint}`, `main.tex:563-585`):
for $n = |P| \ge 2$, runs `gridDecision` at $k = \lceil n^{6/7} \rceil$; if $K < k$, runs
`gridMaxClique`; otherwise draws $\lceil c n^{1/7} \ln n \rceil$ i.i.d. uniform points from $P$
and runs `convexGivenPointMaxClique` on each, returning the largest clique found. -/
noncomputable def convexRandomMaxClique (solver : UnitDiskMaxCliqueSolver)
    (ds : DynamicCobipartiteDS) (c : ℝ)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P) :
    PMF (TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2)))) :=
  if hP2 : 2 ≤ P.card then
    let gridRes := buildGrid P
    let decRes := gridDecision solver P (kThresh P.card)
    match decRes.ret with
    | none =>
      PMF.pure (do
        let _ ← gridRes
        let _ ← decRes
        gridMaxClique solver P)
    | some _ =>
      have : Nonempty P := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
      let m := sampleCount c P.card
      (iid (uniformOfFintype P) m).map fun v ↦ do
        let _ ← gridRes
        let _ ← decRes
        runSampledSweeps ds hconv ((List.finRange m).map v)
  else
    PMF.pure ⟨P, 1⟩

private lemma convexRandomMaxClique_eq_of_none (solver : UnitDiskMaxCliqueSolver)
    (ds : DynamicCobipartiteDS) (c : ℝ)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    (hP2 : 2 ≤ P.card) (hnone : (gridDecision solver P (kThresh P.card)).ret = none) :
    convexRandomMaxClique solver ds c hconv =
      PMF.pure (do
        let _ ← buildGrid P
        let _ ← gridDecision solver P (kThresh P.card)
        gridMaxClique solver P) := by
  unfold convexRandomMaxClique
  simp only [hP2, ↓reduceDIte, hnone]

private lemma convexRandomMaxClique_eq_of_some (solver : UnitDiskMaxCliqueSolver)
    (ds : DynamicCobipartiteDS) (c : ℝ)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    (hP2 : 2 ≤ P.card) {M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsome : (gridDecision solver P (kThresh P.card)).ret = some M)
    [Nonempty P] :
    convexRandomMaxClique solver ds c hconv =
      (iid (uniformOfFintype P) (sampleCount c P.card)).map (fun v ↦ do
        let _ ← buildGrid P
        let _ ← gridDecision solver P (kThresh P.card)
        runSampledSweeps ds hconv ((List.finRange (sampleCount c P.card)).map v)) := by
  unfold convexRandomMaxClique
  simp only [hP2, ↓reduceDIte, hsome]

/-! ### Correctness and deterministic time bounds for sampled sweeps -/

private lemma runSampledSweeps_spec (ds : DynamicCobipartiteDS)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P) :
    ∀ L : List P,
      (runSampledSweeps ds hconv L).ret ⊆ P ∧
      IsUDGClique (runSampledSweeps ds hconv L).ret ∧
      (∀ p ∈ L, ∀ M ⊆ P, IsUDGClique M → p.1 ∈ M →
        M.card ≤ (runSampledSweeps ds hconv L).ret.card) := by
  intro L
  induction L with
  | nil =>
    simp [runSampledSweeps, isUDGClique_empty]
  | cons p ps ih =>
    simp only [runSampledSweeps, TimeM.ret_bind, TimeM.ret_pure]
    have hp := convexGivenPointMaxClique_correct ds hconv p.2
    set c1 := (convexGivenPointMaxClique ds hconv p.2).ret
    set c2 := (runSampledSweeps ds hconv ps).ret
    refine ⟨?_, ?_, ?_⟩
    · split_ifs
      · exact ih.1
      · exact hp.1
    · split_ifs
      · exact ih.2.1
      · exact hp.2.1
    · intro q hq M hMP hM hqM
      rcases List.mem_cons.mp hq with rfl | hqps
      · have hle := hp.2.2 M hMP hM hqM
        split_ifs with h <;> omega
      · have hle := ih.2.2 q hqps M hMP hM hqM
        split_ifs with h <;> omega

private lemma runSampledSweeps_time_le (ds : DynamicCobipartiteDS)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P) {T : ℕ}
    (hT : ∀ p : P, (convexGivenPointMaxClique ds hconv p.2).time ≤ T) :
    ∀ L : List P, (runSampledSweeps ds hconv L).time ≤ L.length * T := by
  intro L
  induction L with
  | nil =>
    simp [runSampledSweeps]
  | cons p ps ih =>
    simp only [runSampledSweeps, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
    have h1 := hT p
    calc (convexGivenPointMaxClique ds hconv p.2).time + (runSampledSweeps ds hconv ps).time
        ≤ T + ps.length * T := Nat.add_le_add h1 ih
      _ = (ps.length + 1) * T := by ring

/-! ### High-probability success bound for i.i.d. uniform sampling -/

private lemma miss_event_card {P M : Finset (EuclideanSpace ℝ (Fin 2))} (hMP : M ⊆ P) (m : ℕ) :
    (by classical exact (Finset.univ.filter fun v : Fin m → P ↦ ∀ r : Fin m, (v r).1 ∉ M).card) =
      (P.card - M.card) ^ m := by
  classical
  let S : Finset P := Finset.univ.filter fun x : P ↦ x.1 ∉ M
  have heq : (Finset.univ.filter fun v : Fin m → P ↦ ∀ r : Fin m, (v r).1 ∉ M) =
      Fintype.piFinset (fun _ : Fin m ↦ S) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have himg : S.image Subtype.val = P \ M := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S]
    constructor
    · rintro ⟨⟨y, hyP⟩, hyM, rfl⟩; exact ⟨hyP, hyM⟩
    · rintro ⟨hxP, hxM⟩; exact ⟨⟨x, hxP⟩, hxM, rfl⟩
  have hScard : S.card = (P \ M).card := by
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hdiff := Finset.card_sdiff_add_card_eq_card hMP
  omega

private lemma high_prob_hit_max_clique {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP2 : 2 ≤ P.card) (hMP : M ⊆ P) (hMk : kThresh P.card ≤ M.card) (c : ℝ) :
    have : Nonempty P := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
    1 - (P.card : ℝ) ^ (-c) ≤
      ((iid (uniformOfFintype P) (sampleCount c P.card)).toOuterMeasure
        {v | ∃ r : Fin (sampleCount c P.card), (v r).1 ∈ M}).toReal := by
  classical
  have : Nonempty P := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
  set n := P.card
  set m := sampleCount c n
  set μ := iid (uniformOfFintype P) m
  have hμ_eq : μ = uniformOfFintype (Fin m → P) := iid_uniformOfFintype m
  set Ehit : Set (Fin m → P) := {v | ∃ r : Fin m, (v r).1 ∈ M}
  set Emiss : Set (Fin m → P) := {v | ∀ r : Fin m, (v r).1 ∉ M}
  have hcompl : Ehitᶜ = Emiss := by
    ext v; simp [Ehit, Emiss]
  have hadd := toOuterMeasure_toReal_add_compl μ Ehit
  rw [hcompl] at hadd
  -- Compute exact probability of missing M in all m trials
  have hmiss_eq : (μ.toOuterMeasure Emiss).toReal =
      (1 - (M.card : ℝ) / (n : ℝ)) ^ m := by
    rw [hμ_eq, toOuterMeasure_uniformOfFintype_toReal]
    have hnum : ((Finset.univ.filter fun v : Fin m → P ↦ v ∈ Emiss).card : ℝ) =
        ((n - M.card : ℕ) : ℝ) ^ m := by
      have hcard := miss_event_card hMP m
      exact_mod_cast hcard
    have hden : (Fintype.card (Fin m → P) : ℝ) = (n : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      norm_cast
    rw [hnum, hden, ← div_pow]
    congr 1
    have hMle : M.card ≤ n := Finset.card_le_card hMP
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub hMle]
    field_simp [hnpos.ne']
  -- Bound (1 - |M|/n)^m ≤ n^(-c)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hM_ge : (n : ℝ) ^ ((6 : ℝ) / 7) ≤ (M.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hMk)
  have hratio : (n : ℝ) ^ (-(1 : ℝ) / 7) ≤ (M.card : ℝ) / (n : ℝ) := by
    have heq : (n : ℝ) ^ (-(1 : ℝ) / 7) = (n : ℝ) ^ ((6 : ℝ) / 7) / (n : ℝ) := by
      have hsub : -(1 : ℝ) / 7 = (6 : ℝ) / 7 - 1 := by ring
      rw [hsub, Real.rpow_sub hnpos, Real.rpow_one]
    rw [heq]
    exact div_le_div_of_nonneg_right hM_ge hnpos.le
  have hbase_nonneg : 0 ≤ 1 - (M.card : ℝ) / (n : ℝ) := by
    have hMle : (M.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_card hMP
    have hle1 : (M.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr hMle
    linarith
  have hbase_le_exp : 1 - (M.card : ℝ) / (n : ℝ) ≤ Real.exp (-(n : ℝ) ^ (-(1 : ℝ) / 7)) := by
    have h1 : 1 - (M.card : ℝ) / (n : ℝ) ≤ -(n : ℝ) ^ (-(1 : ℝ) / 7) + 1 := by linarith
    exact h1.trans (Real.add_one_le_exp _)
  have hpow_le : (1 - (M.card : ℝ) / (n : ℝ)) ^ m ≤ (n : ℝ) ^ (-c) := by
    have h1 : (1 - (M.card : ℝ) / (n : ℝ)) ^ m ≤
        (Real.exp (-(n : ℝ) ^ (-(1 : ℝ) / 7))) ^ m :=
      pow_le_pow_left₀ hbase_nonneg hbase_le_exp m
    rw [← Real.exp_nat_mul] at h1
    have hm_ge : c * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hinv_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / 7) := Real.rpow_pos_of_pos hnpos _
    have hcancel : (n : ℝ) ^ ((1 : ℝ) / 7) * (n : ℝ) ^ (-(1 : ℝ) / 7) = 1 := by
      rw [← Real.rpow_add hnpos]
      norm_num
    have hexp_le : (m : ℝ) * -(n : ℝ) ^ (-(1 : ℝ) / 7) ≤ Real.log (n : ℝ) * (-c) := by
      have hmul := mul_le_mul_of_nonneg_right hm_ge hinv_pos.le
      have hlhs : c * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 7) =
          c * Real.log (n : ℝ) := by
        calc c * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 7)
            = c * ((n : ℝ) ^ ((1 : ℝ) / 7) * (n : ℝ) ^ (-(1 : ℝ) / 7)) * Real.log (n : ℝ) := by
                ring
          _ = c * Real.log (n : ℝ) := by rw [hcancel, mul_one]
      linarith
    have h2 : Real.exp ((m : ℝ) * -(n : ℝ) ^ (-(1 : ℝ) / 7)) ≤
        Real.exp (Real.log (n : ℝ) * (-c)) := Real.exp_le_exp.mpr hexp_le
    rw [← Real.rpow_def_of_pos hnpos] at h2
    exact h1.trans h2
  linarith

/-! ### Asymptotic helpers for $O(n^{15/7 + o(1)})$ and $O(n^{2.143})$ -/

private lemma exists_bddAbove_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, f n ≤ M := by
  have hev : ∀ᶠ n in atTop, f n ≤ 1 := hf (Iic_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let M : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩ fun n ↦ max (f n) 0)
  refine ⟨M, le_trans (by norm_num) (le_max_left 1 _), fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans (le_max_left 1 _)
  · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    have hsup := Finset.le_sup' (f := fun j ↦ max (f j) 0) hmem
    exact (le_max_left _ _).trans (hsup.trans (le_max_right 1 _))

private lemma tendsto_kThresh_atTop : Tendsto kThresh atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((6 : ℝ) / 7)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (6 : ℝ) / 7)).comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop_atTop] at hrpow
  obtain ⟨N, hN⟩ := hrpow (b : ℝ)
  refine ⟨N, fun n hn ↦ ?_⟩
  exact Nat.cast_le.mp ((hN n hn).trans (Nat.le_ceil _))

private lemma kThresh_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ kThresh n ∧ (kThresh n : ℝ) ≤ 2 * (n : ℝ) ^ ((6 : ℝ) / 7) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 7) := Real.one_le_rpow hn1 (by norm_num)
  refine ⟨Nat.ceil_pos.mpr (by linarith), ?_⟩
  have hceil : (kThresh n : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 7) + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  linarith

private lemma kThresh_rpow_time_le {n : ℕ} (hn : 2 ≤ n) {e0 e1 M e : ℝ}
    (he01 : e0 ≤ e1) (he10 : 0 ≤ e1) (he1M : e1 ≤ M) (he : (6 : ℝ) / 7 * e1 ≤ e) :
    (n : ℝ) * (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + e0) ≤
      (2 : ℝ) ^ ((4 : ℝ) / 3 + M) * (n : ℝ) ^ ((15 : ℝ) / 7 + e) := by
  have hkB := kThresh_bounds hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk1R : (1 : ℝ) ≤ (kThresh n : ℝ) := Nat.one_le_cast.mpr hkB.1
  have h1 : (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + e0) ≤ (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + e1) :=
    Real.rpow_le_rpow_of_exponent_le hk1R (by linarith)
  have h2 : (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + e1) ≤
      (2 * (n : ℝ) ^ ((6 : ℝ) / 7)) ^ ((4 : ℝ) / 3 + e1) :=
    Real.rpow_le_rpow (by positivity) hkB.2 (by linarith)
  have h3 : (2 * (n : ℝ) ^ ((6 : ℝ) / 7)) ^ ((4 : ℝ) / 3 + e1) =
      (2 : ℝ) ^ ((4 : ℝ) / 3 + e1) * (n : ℝ) ^ ((8 : ℝ) / 7 + (6 : ℝ) / 7 * e1) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hnpos.le]
    congr 2; ring
  have h4 : (2 : ℝ) ^ ((4 : ℝ) / 3 + e1) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3 + M) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h5 : (n : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 7 + (6 : ℝ) / 7 * e1) ≤
      (n : ℝ) ^ ((15 : ℝ) / 7 + e) := by
    have hmul : (n : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 7 + (6 : ℝ) / 7 * e1) =
        (n : ℝ) ^ ((15 : ℝ) / 7 + (6 : ℝ) / 7 * e1) := by
      have h15 : (15 : ℝ) / 7 + (6 : ℝ) / 7 * e1 = 1 + ((8 : ℝ) / 7 + (6 : ℝ) / 7 * e1) := by ring
      conv_rhs => rw [h15, Real.rpow_add hnpos, Real.rpow_one]
    rw [hmul]
    exact Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
  calc (n : ℝ) * (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + e0)
      ≤ (n : ℝ) * ((2 : ℝ) ^ ((4 : ℝ) / 3 + e1) * (n : ℝ) ^ ((8 : ℝ) / 7 + (6 : ℝ) / 7 * e1)) := by
        gcongr; exact h1.trans (h2.trans_eq h3)
    _ = (2 : ℝ) ^ ((4 : ℝ) / 3 + e1) * ((n : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 7 + (6 : ℝ) / 7 * e1)) := by
        ring
    _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 3 + M) * (n : ℝ) ^ ((15 : ℝ) / 7 + e) := by gcongr

private lemma sampleCount_mul_sweep_bound {n : ℕ} (hn : 2 ≤ n) {c Csw e : ℝ}
    (hc : 0 < c) (hCsw : 0 < Csw) (hlog_sq_le : (Real.log (n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ e) :
    (sampleCount c n : ℝ) * (Csw * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
      (c + 2) * Csw * (n : ℝ) ^ ((15 : ℝ) / 7 + e) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hn2R)
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 7) := Real.one_le_rpow hn1R (by norm_num)
  have hm_le : (sampleCount c n : ℝ) ≤ (c + 2) * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ) := by
    have hceil : (sampleCount c n : ℝ) ≤
        c * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one
        (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hnpos.le _)) hlogn_nonneg)).le
    have h1_le : (1 : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ) := by
      nlinarith only [hpow_ge1, hlogn_ge]
    linarith
  have hlog_sq : Real.log (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ e := by
    have hle : Real.log (n : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by
      nlinarith only [hlogn_nonneg]
    exact hle.trans hlog_sq_le
  have hpow15 : (n : ℝ) ^ ((1 : ℝ) / 7) * (n : ℝ) ^ 2 * (n : ℝ) ^ e =
      (n : ℝ) ^ ((15 : ℝ) / 7 + e) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
    congr 1; norm_num
  have hTnonneg : 0 ≤ Csw * (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
    mul_nonneg (mul_nonneg hCsw.le (sq_nonneg _)) hlogn_nonneg
  calc (sampleCount c n : ℝ) * (Csw * (n : ℝ) ^ 2 * Real.log (n : ℝ))
      ≤ ((c + 2) * (n : ℝ) ^ ((1 : ℝ) / 7) * Real.log (n : ℝ)) *
          (Csw * (n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hm_le hTnonneg
    _ = (c + 2) * Csw * ((n : ℝ) ^ ((1 : ℝ) / 7) * (n : ℝ) ^ 2 *
          (Real.log (n : ℝ) * Real.log (n : ℝ))) := by ring
    _ ≤ (c + 2) * Csw * ((n : ℝ) ^ ((1 : ℝ) / 7) * (n : ℝ) ^ 2 * (n : ℝ) ^ e) := by gcongr
    _ = (c + 2) * Csw * (n : ℝ) ^ ((15 : ℝ) / 7 + e) := by rw [hpow15]

/-! ### Section 5 Theorem (`main.tex:583-585`) and $O(n^{2.143})$ corollary -/

/-- Section 5 Theorem (`\label{sec:convexnopoint}`, `main.tex:583-585`): Given a set $P$ of $n$
points in convex position in the plane, any $O(m^{7/3 + o(1)})$ unit-disk maximum-clique solver,
any $O(m \log m)$-per-update dynamic cobipartite data structure, and any confidence parameter
$c > 0$, `convexRandomMaxClique` runs in worst-case $O(n^{15/7 + o(1)})$ time, always outputs a
valid clique in $G(P)$, and outputs a maximum clique with probability at least $1 - n^{-c}$. -/
theorem theorem_convex_no_point (solver : UnitDiskMaxCliqueSolver)
    (hsolver : HasExpLittleOBound ((7 : ℝ) / 3) (fun m ↦ (solver.timeBound m : ℝ)))
    (ds : DynamicCobipartiteDS)
    (hds : HasNLogNBound (fun m ↦ (ds.updateTime m : ℝ)))
    {c : ℝ} (hc : 0 < c) :
    ∃ (ε : ℕ → ℝ) (C : ℝ),
      Tendsto ε atTop (nhds 0) ∧ 0 < C ∧
        ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (hconv : IsInConvexPosition P),
          2 ≤ P.card →
          (∀ out ∈ (convexRandomMaxClique solver ds c hconv).support,
            out.ret ⊆ P ∧ IsUDGClique out.ret ∧
            (out.time : ℝ) ≤ C * (P.card : ℝ) ^ ((15 : ℝ) / 7 + ε P.card)) ∧
          1 - (P.card : ℝ) ^ (-c) ≤
            ((convexRandomMaxClique solver ds c hconv).toOuterMeasure
              {out | IsMaxUDGClique P out.ret}).toReal := by
  classical
  -- Unpack upstream complexity theorems
  obtain ⟨Cgrid, hCgrid_pos, hgrid⟩ := lemma_grid.1
  obtain ⟨εdec, Cdec, hεdec, hCdec, hdec⟩ := lemma_decision solver hsolver
  obtain ⟨εthm1, Cthm1, hεthm1, hCthm1, hthm1⟩ := theorem_k_clique solver hsolver
  obtain ⟨Csw, hCsw, hsw⟩ := theorem_convexgivenpointgeneral ds hds
  -- Scale εthm1 monotonically up to kThresh n via exists_scaled_littleO_bound
  have hf1 : HasExpLittleOBound ((4 : ℝ) / 3) (fun q ↦ (q : ℝ) ^ ((4 : ℝ) / 3 + εthm1 q)) :=
    hasExpLittleOBound_iff.mpr ⟨εthm1, 1, hεthm1, by norm_num, fun q _ ↦ by rw [one_mul]⟩
  obtain ⟨εs, Cs, hεs, hCs, hscale⟩ :=
    exists_scaled_littleO_bound (by norm_num : (1 : ℝ) ≤ (4 : ℝ) / 3) hf1 (by norm_num : 1 ≤ 1)
  obtain ⟨δ2, hδ2_tendsto, hδ2_nonneg, hδ2_bound⟩ := exists_log_absorb_exp 2
  -- Compose little-o sequences with kThresh and take nonnegative max
  let ε1 : ℕ → ℝ := fun n ↦ max (εdec (kThresh n)) 0
  let ε2 : ℕ → ℝ := fun n ↦ max (εs (kThresh n)) 0
  have hε1_t : Tendsto ε1 atTop (nhds 0) := by
    have h := (hεdec.comp tendsto_kThresh_atTop).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [ε1] using h
  have hε2_t : Tendsto ε2 atTop (nhds 0) := by
    have h := (hεs.comp tendsto_kThresh_atTop).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [ε2] using h
  obtain ⟨M1, hM1_0, hM1_le⟩ := exists_bddAbove_of_tendsto_zero hε1_t
  obtain ⟨M2, hM2_0, hM2_le⟩ := exists_bddAbove_of_tendsto_zero hε2_t
  let ε : ℕ → ℝ := fun n ↦ max ((6 : ℝ) / 7 * ε1 n) (max ((6 : ℝ) / 7 * ε2 n) (δ2 n))
  have hε_t : Tendsto ε atTop (nhds 0) := by
    have ha : Tendsto (fun n ↦ (6 : ℝ) / 7 * ε1 n) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hε1_t
    have hb : Tendsto (fun n ↦ (6 : ℝ) / 7 * ε2 n) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hε2_t
    simpa [ε] using ha.max (hb.max hδ2_tendsto)
  let B1 : ℝ := (2 : ℝ) ^ ((4 : ℝ) / 3 + M1)
  let B2 : ℝ := (2 : ℝ) ^ ((4 : ℝ) / 3 + M2)
  let C : ℝ := 2 * Cgrid + Cdec * B1 + Cthm1 * (1 + Cs * B2) + (c + 2) * Csw
  have hCpos : 0 < C := by positivity
  refine ⟨ε, C, hε_t, hCpos, fun P hconv hP2 ↦ ?_⟩
  set n := P.card
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hn2R)
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  have hε_nonneg : 0 ≤ ε n :=
    le_trans (hδ2_nonneg n) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hε_ge_1 : (6 : ℝ) / 7 * ε1 n ≤ ε n := le_max_left _ _
  have hε_ge_2 : (6 : ℝ) / 7 * ε2 n ≤ ε n :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hε_ge_δ2 : δ2 n ≤ ε n :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog_sq_le : (Real.log (n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ (ε n) :=
    (hδ2_bound n hn1).trans (Real.rpow_le_rpow_of_exponent_le hn1R hε_ge_δ2)
  have hnlog_le : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by
    have hlog_le_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
    calc (n : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) * (n : ℝ) ^ (ε n) := mul_le_mul_of_nonneg_left (hlog_le_sq.trans hlog_sq_le)
            hnpos.le
      _ = (n : ℝ) ^ ((1 : ℝ) + ε n) := by rw [Real.rpow_add hnpos, Real.rpow_one]
      _ ≤ (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) :=
            Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
  -- Bound buildGrid time
  have hgrid_t : ((buildGrid P).time : ℝ) ≤ 2 * Cgrid * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by
    have hg := hgrid P
    have hmax' : max (n : ℝ) 2 = (n : ℝ) := max_eq_left hn2R
    rw [hmax'] at hg
    have h1le : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have hle1 : ((buildGrid P).time : ℝ) ≤ 2 * Cgrid * ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
    exact hle1.trans (mul_le_mul_of_nonneg_left hnlog_le (by positivity))
  -- Bound gridDecision time
  have hkB := kThresh_bounds hP2
  have hdec_t : ((gridDecision solver P (kThresh n)).time : ℝ) ≤
      Cdec * B1 * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by
    have hd := hdec P (kThresh n) hn1 hkB.1
    have hkt := kThresh_rpow_time_le hP2 (le_max_left (εdec (kThresh n)) 0)
      (le_max_right (εdec (kThresh n)) 0) (hM1_le n) hε_ge_1
    calc ((gridDecision solver P (kThresh n)).time : ℝ)
        ≤ Cdec * ((n : ℝ) * (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + εdec (kThresh n))) := by
          linarith [hd]
      _ ≤ Cdec * (B1 * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n)) := mul_le_mul_of_nonneg_left hkt hCdec.le
      _ = Cdec * B1 * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by ring
  -- Now split on the outcome of gridDecision
  have hdec_corr := gridDecision_correct solver P (kThresh n)
  cases hdec_ret : (gridDecision solver P (kThresh n)).ret with
  | none =>
    -- Small clique branch: K < kThresh n, deterministic exact via gridMaxClique
    set out0 : TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2))) := do
      let _ ← buildGrid P
      let _ ← gridDecision solver P (kThresh n)
      gridMaxClique solver P
    have hμ_eq : convexRandomMaxClique solver ds c hconv = PMF.pure out0 :=
      convexRandomMaxClique_eq_of_none solver ds c hconv hP2 hdec_ret
    rw [hμ_eq]
    have hK_lt : maxCliqueNum P < kThresh n := by
      by_contra hge
      push Not at hge
      have his := hdec_corr.2.mpr hge
      rw [hdec_ret] at his
      simp at his
    have hK1 : 1 ≤ maxCliqueNum P :=
      one_le_maxCliqueNum_of_nonempty (Finset.card_pos.mp (by omega))
    have ht1 := hthm1 P hP2
    have hgridMax_t : ((gridMaxClique solver P).time : ℝ) ≤
        Cthm1 * (1 + Cs * B2) * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by
      have hs := hscale (kThresh n) (maxCliqueNum P) hkB.1 hK1 (by omega)
      have hkt := kThresh_rpow_time_le hP2 (le_max_left (εs (kThresh n)) 0)
        (le_max_right (εs (kThresh n)) 0) (hM2_le n) hε_ge_2
      have hterm2 : (n : ℝ) * (maxCliqueNum P : ℝ) ^ ((4 : ℝ) / 3 + εthm1 (maxCliqueNum P)) ≤
          Cs * B2 * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by
        calc (n : ℝ) * (maxCliqueNum P : ℝ) ^ ((4 : ℝ) / 3 + εthm1 (maxCliqueNum P))
            ≤ (n : ℝ) * (Cs * (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + εs (kThresh n))) :=
              mul_le_mul_of_nonneg_left hs hnpos.le
          _ = Cs * ((n : ℝ) * (kThresh n : ℝ) ^ ((4 : ℝ) / 3 + εs (kThresh n))) := by ring
          _ ≤ Cs * (B2 * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n)) :=
              mul_le_mul_of_nonneg_left hkt hCs.le
          _ = Cs * B2 * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by ring
      calc ((gridMaxClique solver P).time : ℝ)
          ≤ Cthm1 * ((n : ℝ) * Real.log (n : ℝ) +
              (n : ℝ) * (maxCliqueNum P : ℝ) ^ ((4 : ℝ) / 3 + εthm1 (maxCliqueNum P))) := ht1.2
        _ ≤ Cthm1 * ((n : ℝ) ^ ((15 : ℝ) / 7 + ε n) +
              Cs * B2 * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n)) :=
            mul_le_mul_of_nonneg_left (add_le_add hnlog_le hterm2) hCthm1.le
        _ = Cthm1 * (1 + Cs * B2) * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by ring
    constructor
    · intro out hout
      rw [PMF.mem_support_pure_iff] at hout
      subst hout
      have hret0 : out0.ret = (gridMaxClique solver P).ret := by simp [out0]
      have htime0 : out0.time = (buildGrid P).time +
          (gridDecision solver P (kThresh n)).time + (gridMaxClique solver P).time := by
        simp [out0, add_assoc]
      rw [hret0, htime0]
      refine ⟨ht1.1.subset, ht1.1.isUDGClique, ?_⟩
      push_cast
      have hterm_pos : 0 ≤ (c + 2) * Csw * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) :=
        mul_nonneg (mul_nonneg (by linarith) hCsw.le) (Real.rpow_nonneg hnpos.le _)
      dsimp only [C]
      linarith
    · rw [PMF.toOuterMeasure_pure_apply]
      have hmem : out0 ∈ {out | IsMaxUDGClique P out.ret} := by
        change IsMaxUDGClique P out0.ret
        have hret0 : out0.ret = (gridMaxClique solver P).ret := by simp [out0]
        rw [hret0]
        exact ht1.1
      simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
      have hpow_nonneg : 0 ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg hnpos.le _
      linarith
  | some _ =>
    -- Large clique branch: kThresh n ≤ K, i.i.d. uniform sampling
    have : Nonempty P := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
    let eval : (Fin (sampleCount c n) → P) → TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2))) :=
      fun v ↦ do
        let _ ← buildGrid P
        let _ ← gridDecision solver P (kThresh n)
        runSampledSweeps ds hconv ((List.finRange (sampleCount c n)).map v)
    have hμ_eq : convexRandomMaxClique solver ds c hconv =
        (iid (uniformOfFintype P) (sampleCount c n)).map eval :=
      convexRandomMaxClique_eq_of_some solver ds c hconv hP2 hdec_ret
    rw [hμ_eq]
    have hK_ge : kThresh n ≤ maxCliqueNum P :=
      hdec_corr.2.mp (by rw [hdec_ret]; simp)
    -- Bound single sampled sweep time uniformly over all p ∈ P
    let T : ℕ := ⌊Csw * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊
    have hT_le : ∀ p : P, (convexGivenPointMaxClique ds hconv p.2).time ≤ T := by
      intro p
      have h1 := (hsw P hconv p.1 p.2 hP2).2.2.2
      exact Nat.le_floor h1
    have hTR : (T : ℝ) ≤ Csw * (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
      Nat.floor_le (mul_nonneg (mul_nonneg hCsw.le (sq_nonneg _)) hlogn_nonneg)
    have hsample_t : ∀ v : Fin (sampleCount c n) → P,
        ((runSampledSweeps ds hconv ((List.finRange (sampleCount c n)).map v)).time : ℝ) ≤
          (c + 2) * Csw * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) := by
      intro v
      have ht_nat := runSampledSweeps_time_le ds hconv hT_le
        ((List.finRange (sampleCount c n)).map v)
      rw [List.length_map, List.length_finRange] at ht_nat
      have htR : ((runSampledSweeps ds hconv ((List.finRange (sampleCount c n)).map v)).time : ℝ) ≤
          (sampleCount c n : ℝ) * (T : ℝ) := by exact_mod_cast ht_nat
      exact htR.trans ((mul_le_mul_of_nonneg_left hTR (Nat.cast_nonneg _)).trans
        (sampleCount_mul_sweep_bound hP2 hc hCsw hlog_sq_le))
    constructor
    · intro out hout
      rw [PMF.mem_support_map_iff] at hout
      rcases hout with ⟨v, _, rfl⟩
      have hspec := runSampledSweeps_spec ds hconv ((List.finRange (sampleCount c n)).map v)
      refine ⟨by simpa [eval] using hspec.1, by simpa [eval] using hspec.2.1, ?_⟩
      simp only [eval, TimeM.time_bind, Nat.cast_add]
      have hst := hsample_t v
      have hterm_pos : 0 ≤ Cthm1 * (1 + Cs * B2) * (n : ℝ) ^ ((15 : ℝ) / 7 + ε n) :=
        mul_nonneg (mul_nonneg hCthm1.le (by positivity)) (Real.rpow_nonneg hnpos.le _)
      dsimp only [C]
      linarith
    · -- High-probability optimality via existence of a maximum clique M* of size K ≥ kThresh n
      obtain ⟨Mstar, hMstar⟩ := exists_isMaxUDGClique P
      have hMstar_k : kThresh n ≤ Mstar.card := by
        rw [hMstar.card_eq_maxCliqueNum]; exact hK_ge
      have hprob := high_prob_hit_max_clique hP2 hMstar.subset hMstar_k c
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : {v : Fin (sampleCount c n) → P |
            ∃ r : Fin (sampleCount c n), (v r).1 ∈ Mstar} ⊆
          eval ⁻¹' {out | IsMaxUDGClique P out.ret} := by
        rintro v ⟨r, hrM⟩
        have hspec := runSampledSweeps_spec ds hconv ((List.finRange (sampleCount c n)).map v)
        have hmemL : v r ∈ (List.finRange (sampleCount c n)).map v :=
          List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
        have hge := hspec.2.2 (v r) hmemL Mstar hMstar.subset hMstar.isUDGClique hrM
        change IsMaxUDGClique P (eval v).ret
        have hret : (eval v).ret =
            (runSampledSweeps ds hconv ((List.finRange (sampleCount c n)).map v)).ret := by
          simp [eval]
        rw [hret]
        exact isMaxUDGClique_of hspec.1 hspec.2.1 fun K hKP hK ↦
          (hMstar.card_ge hKP hK).trans hge
      have hmono := (iid (uniformOfFintype P) (sampleCount c n)).toOuterMeasure.mono hsub
      have hle_real :
          ((iid (uniformOfFintype P) (sampleCount c n)).toOuterMeasure
            {v | ∃ r : Fin (sampleCount c n), (v r).1 ∈ Mstar}).toReal ≤
          ((iid (uniformOfFintype P) (sampleCount c n)).toOuterMeasure
            (eval ⁻¹' {out | IsMaxUDGClique P out.ret})).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmono
      exact hprob.trans hle_real

/-- Explicit $O(n^{2.143})$ worst-case bound (`main.tex:92, 130`), following from
$15 / 7 < 2.143$. -/
theorem theorem_convex_no_point_2143 (solver : UnitDiskMaxCliqueSolver)
    (hsolver : HasExpLittleOBound ((7 : ℝ) / 3) (fun m ↦ (solver.timeBound m : ℝ)))
    (ds : DynamicCobipartiteDS)
    (hds : HasNLogNBound (fun m ↦ (ds.updateTime m : ℝ)))
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (hconv : IsInConvexPosition P),
        2 ≤ P.card →
        (∀ out ∈ (convexRandomMaxClique solver ds c hconv).support,
          out.ret ⊆ P ∧ IsUDGClique out.ret ∧
          (out.time : ℝ) ≤ C * (P.card : ℝ) ^ ((2143 : ℝ) / 1000)) ∧
        1 - (P.card : ℝ) ^ (-c) ≤
          ((convexRandomMaxClique solver ds c hconv).toOuterMeasure
            {out | IsMaxUDGClique P out.ret}).toReal := by
  obtain ⟨ε, C₀, hε, hC₀, hmain⟩ := theorem_convex_no_point solver hsolver ds hds hc
  have hgap : (0 : ℝ) < (2143 : ℝ) / 1000 - (15 : ℝ) / 7 := by norm_num
  have hev : ∀ᶠ n in atTop, ε n ≤ (2143 : ℝ) / 1000 - (15 : ℝ) / 7 :=
    hε (Iic_mem_nhds hgap)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let Mfin : ℝ := max 1 ((Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩ fun n ↦
    (n : ℝ) ^ ((15 : ℝ) / 7 + ε n))
  have hMfin_pos : 0 < Mfin := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  refine ⟨C₀ * Mfin, by positivity, fun P hconv hP2 ↦ ?_⟩
  have hm := hmain P hconv hP2
  refine ⟨fun out hout ↦ ?_, hm.2⟩
  have ho := hm.1 out hout
  refine ⟨ho.1, ho.2.1, ?_⟩
  have hP1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.card)
  by_cases hN : N₀ ≤ P.card
  · have hexp : (15 : ℝ) / 7 + ε P.card ≤ (2143 : ℝ) / 1000 := by linarith [hN₀ P.card hN]
    have hpow : (P.card : ℝ) ^ ((15 : ℝ) / 7 + ε P.card) ≤
        (P.card : ℝ) ^ ((2143 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hP1 hexp
    have hM1 : 1 ≤ Mfin := le_max_left 1 _
    calc (out.time : ℝ)
        ≤ C₀ * (P.card : ℝ) ^ ((15 : ℝ) / 7 + ε P.card) := ho.2.2
      _ ≤ C₀ * (P.card : ℝ) ^ ((2143 : ℝ) / 1000) := by gcongr
      _ = C₀ * 1 * (P.card : ℝ) ^ ((2143 : ℝ) / 1000) := by ring
      _ ≤ C₀ * Mfin * (P.card : ℝ) ^ ((2143 : ℝ) / 1000) := by gcongr
  · have hmem : P.card ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    have hsup := Finset.le_sup' (f := fun k : ℕ ↦ (k : ℝ) ^ ((15 : ℝ) / 7 + ε k)) hmem
    have hleM : (P.card : ℝ) ^ ((15 : ℝ) / 7 + ε P.card) ≤ Mfin :=
      hsup.trans (le_max_right 1 _)
    have hpow1 : (1 : ℝ) ≤ (P.card : ℝ) ^ ((2143 : ℝ) / 1000) :=
      Real.one_le_rpow hP1 (by norm_num)
    calc (out.time : ℝ)
        ≤ C₀ * (P.card : ℝ) ^ ((15 : ℝ) / 7 + ε P.card) := ho.2.2
      _ ≤ C₀ * Mfin * 1 := by nlinarith
      _ ≤ C₀ * Mfin * (P.card : ℝ) ^ ((2143 : ℝ) / 1000) := by gcongr

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

private lemma notMem_convexHull_of_linear_lt {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (a b r : ℝ)
    (hS : ∀ p ∈ S, a * xCoord p + b * yCoord p ≤ r)
    (hx : r < a * xCoord x + b * yCoord x) :
    x ∉ convexHull ℝ S := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ a * xCoord p + b * yCoord p
  have hlin : IsLinearMap ℝ f :=
    { map_add := fun u v ↦ by
        change a * (u 0 + v 0) + b * (u 1 + v 1) = (a * u 0 + b * u 1) + (a * v 0 + b * v 1)
        ring
      map_smul := fun c u ↦ by
        change a * (c * u 0) + b * (c * u 1) = c * (a * u 0 + b * u 1)
        ring }
  have hconv : Convex ℝ {p | f p ≤ r} := convex_halfSpace_le hlin r
  have hsub : convexHull ℝ S ⊆ {p | f p ≤ r} := convexHull_min hS hconv
  intro hxHull
  exact not_le_of_gt hx (hsub hxHull)

/-- Concrete 5-point convex pentagon in $D_{(0,0)}$:
$p^* = (0, 0)$, $p_1 = (1/4, 7/10) \in P_u$, $p_2 = (9/10, 1/5) \in P_u$,
$q_1 = (1/2, -1/2) \in P_l \cap R_1$, and $q_2 = (4/5, -1/5) \in P_l \cap R_2$. -/
noncomputable def witnessPentagon : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {mkPoint 0 0, mkPoint (1 / 4) (7 / 10), mkPoint (9 / 10) (1 / 5),
    mkPoint (1 / 2) (-1 / 2), mkPoint (4 / 5) (-1 / 5)}

/-- Non-vacuity witness: `witnessPentagon` has $5$ points, is in convex position, forms a valid
`ConvexSweepSetup` containing points in $P_u$, $P_l \cap R_1$, and $P_l \cap R_2$, has non-trivial
maximum clique number $\omega(G(P)) = 4 < 5$, and is jointly executable on the concrete zero-axiom
solvers `ccjMaxCliqueSolver` and `hopcroftKarpDynamicDS`. -/
theorem witnessPentagon_nonvacuous :
    witnessPentagon.card = 5 ∧
    IsInConvexPosition witnessPentagon ∧
    maxCliqueNum witnessPentagon = 4 ∧
    (∃ cfg : ConvexSweepSetup,
      cfg.pts = witnessPentagon ∧
      (∃ u ∈ cfg.upperHull, u ≠ cfg.pStar ∧ u ≠ cfg.rightmost) ∧
      (∃ r1 ∈ cfg.lowerHull, r1 ∈ cfg.regionR1) ∧
      (∃ r2 ∈ cfg.lowerHull, r2 ∈ cfg.regionR2)) ∧
    IsMaxUDGClique witnessPentagon (gridMaxClique ccjMaxCliqueSolver witnessPentagon).ret ∧
    (∀ hconv : IsInConvexPosition witnessPentagon,
      ∀ hp0 : mkPoint 0 0 ∈ witnessPentagon,
        IsMaxUDGClique witnessPentagon
          (convexGivenPointMaxClique hopcroftKarpDynamicDS hconv hp0).ret) := by
  classical
  set p0 := mkPoint 0 0
  set p1 := mkPoint (1 / 4) (7 / 10)
  set p2 := mkPoint (9 / 10) (1 / 5)
  set p3 := mkPoint (1 / 2) (-1 / 2)
  set p4 := mkPoint (4 / 5) (-1 / 5)
  have hP_eq : witnessPentagon = {p0, p1, p2, p3, p4} := rfl
  have hne01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg xCoord h; simp only [p0, p1, xCoord_mkPoint] at this; norm_num at this
  have hne02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg xCoord h; simp only [p0, p2, xCoord_mkPoint] at this; norm_num at this
  have hne03 : p0 ≠ p3 := fun h ↦ by
    have := congrArg xCoord h; simp only [p0, p3, xCoord_mkPoint] at this; norm_num at this
  have hne04 : p0 ≠ p4 := fun h ↦ by
    have := congrArg xCoord h; simp only [p0, p4, xCoord_mkPoint] at this; norm_num at this
  have hne12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg xCoord h; simp only [p1, p2, xCoord_mkPoint] at this; norm_num at this
  have hne13 : p1 ≠ p3 := fun h ↦ by
    have := congrArg xCoord h; simp only [p1, p3, xCoord_mkPoint] at this; norm_num at this
  have hne14 : p1 ≠ p4 := fun h ↦ by
    have := congrArg xCoord h; simp only [p1, p4, xCoord_mkPoint] at this; norm_num at this
  have hne23 : p2 ≠ p3 := fun h ↦ by
    have := congrArg xCoord h; simp only [p2, p3, xCoord_mkPoint] at this; norm_num at this
  have hne24 : p2 ≠ p4 := fun h ↦ by
    have := congrArg xCoord h; simp only [p2, p4, xCoord_mkPoint] at this; norm_num at this
  have hne34 : p3 ≠ p4 := fun h ↦ by
    have := congrArg xCoord h; simp only [p3, p4, xCoord_mkPoint] at this; norm_num at this
  have hcard : witnessPentagon.card = 5 := by
    rw [hP_eq]
    simp [hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34]
  have hconv : IsInConvexPosition witnessPentagon := by
    rw [isInConvexPosition_iff_notMem_convexHull_sdiff, hP_eq]
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine notMem_convexHull_of_linear_lt (-1) 0 (-1 / 4) (fun q hq ↦ ?_)
        (by simp only [p0, xCoord_mkPoint, yCoord_mkPoint]; norm_num)
      rcases hq with ⟨hq, hne⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [p1, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p2, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num
    · refine notMem_convexHull_of_linear_lt 0 1 (1 / 5) (fun q hq ↦ ?_)
        (by simp only [p1, xCoord_mkPoint, yCoord_mkPoint]; norm_num)
      rcases hq with ⟨hq, hne⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · simp only [p0, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · exact absurd rfl hne
      · simp only [p2, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num
    · refine notMem_convexHull_of_linear_lt 1 0 (4 / 5) (fun q hq ↦ ?_)
        (by simp only [p2, xCoord_mkPoint, yCoord_mkPoint]; norm_num)
      rcases hq with ⟨hq, hne⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · simp only [p0, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p1, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · exact absurd rfl hne
      · simp only [p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num
    · refine notMem_convexHull_of_linear_lt 0 (-1) (1 / 5) (fun q hq ↦ ?_)
        (by simp only [p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num)
      rcases hq with ⟨hq, hne⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · simp only [p0, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p1, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p2, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · exact absurd rfl hne
      · simp only [p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num
    · refine notMem_convexHull_of_linear_lt 2 (-1) (8 / 5) (fun q hq ↦ ?_)
        (by simp only [p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num)
      rcases hq with ⟨hq, hne⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · simp only [p0, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p1, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p2, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · simp only [p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num
      · exact absurd rfl hne
  -- Clique {p0, p2, p3, p4} has size 4, while dist p1 p3 > 1 so maxCliqueNum = 4
  let Q4 : Finset (EuclideanSpace ℝ (Fin 2)) := {p0, p2, p3, p4}
  have hQ4_sub : Q4 ⊆ witnessPentagon := by
    intro q hq
    simp only [Q4, hP_eq, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    tauto
  have hQ4_cl : IsUDGClique Q4 := by
    refine isUDGClique_of_forall_dist_le fun a ha b hb ↦ ?_
    rw [dist_le_one_iff_coords]
    simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [p0, p2, p3, p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num)
  have hQ4_card : Q4.card = 4 := by
    simp [Q4, hne02, hne03, hne04, hne23, hne24, hne34]
  have hd13 : 1 < dist p1 p3 := by
    rw [one_lt_dist_iff_coords]; simp only [p1, p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num
  have hnot5 : ¬ (5 ≤ maxCliqueNum witnessPentagon) := by
    intro h5
    obtain ⟨M, hMP, hMcl, hMcard⟩ := exists_clique_card_eq_iff.mpr h5
    have hMeq : M = witnessPentagon := Finset.eq_of_subset_of_card_le hMP (by omega)
    subst hMeq
    have hp1 : p1 ∈ witnessPentagon := by simp [hP_eq]
    have hp3 : p3 ∈ witnessPentagon := by simp [hP_eq]
    linarith [hMcl.dist_le hp1 hp3]
  have hmaxNum : maxCliqueNum witnessPentagon = 4 := by
    have h4 : 4 ≤ maxCliqueNum witnessPentagon := by
      rw [← hQ4_card]; exact hQ4_cl.card_le_maxCliqueNum hQ4_sub
    omega
  have hQ4_max : IsMaxUDGClique witnessPentagon Q4 :=
    (isMaxUDGClique_iff_card_eq_maxCliqueNum hQ4_sub hQ4_cl).mpr (hQ4_card.trans hmaxNum.symm)
  -- Construct ConvexSweepSetup on witnessPentagon
  let cfg : ConvexSweepSetup :=
    { pts := witnessPentagon
      pStar := p0
      pStar_mem := by simp [hP_eq]
      inDisk := fun p hp ↦ by
        rw [dist_le_one_iff_coords]
        simp only [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [p0, p1, p2, p3, p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num)
      convexPos := hconv
      leftmost := fun p hp hne ↦ by
        simp only [hP_eq, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · simp only [p0, p1, xCoord_mkPoint]; norm_num
        · simp only [p0, p2, xCoord_mkPoint]; norm_num
        · simp only [p0, p3, xCoord_mkPoint]; norm_num
        · simp only [p0, p4, xCoord_mkPoint]; norm_num
      distinctX := fun a ha b hb hab ↦ by
        simp only [hP_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hab |
            (simp only [p0, p1, p2, p3, p4, xCoord_mkPoint]; norm_num)
      distinctY := fun a ha b hb hab ↦ by
        simp only [hP_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hab |
            (simp only [p0, p1, p2, p3, p4, yCoord_mkPoint]; norm_num) }
  have hrm : cfg.rightmost = p2 := by
    have hmem : cfg.rightmost ∈ ({p0, p1, p2, p3, p4} : Finset _) := cfg.rightmost_mem
    have hle := cfg.xCoord_le_rightmost (p := p2) (by simp [cfg, hP_eq])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · rw [h] at hle; simp only [p0, p2, xCoord_mkPoint] at hle; norm_num at hle
    · rw [h] at hle; simp only [p1, p2, xCoord_mkPoint] at hle; norm_num at hle
    · exact h
    · rw [h] at hle; simp only [p3, p2, xCoord_mkPoint] at hle; norm_num at hle
    · rw [h] at hle; simp only [p4, p2, xCoord_mkPoint] at hle; norm_num at hle
  have hp1_U : p1 ∈ cfg.upperHull := by
    rw [cfg.mem_upperHull_iff, hrm]
    refine ⟨by simp [cfg, hP_eq], Or.inr (Or.inr ?_)⟩
    simp only [cfg, orient2D_eq, p0, p1, p2, xCoord_mkPoint, yCoord_mkPoint]; norm_num
  have hp3_L : p3 ∈ cfg.lowerHull := by
    rw [cfg.mem_lowerHull_iff, cfg.mem_upperHull_iff, hrm]
    refine ⟨by simp [cfg, hP_eq], fun ⟨_, h⟩ ↦ ?_⟩
    rcases h with h | h | h
    · exact hne03 h.symm
    · exact hne23 h.symm
    · simp only [cfg, orient2D_eq, p0, p2, p3, xCoord_mkPoint, yCoord_mkPoint] at h; norm_num at h
  have hp4_L : p4 ∈ cfg.lowerHull := by
    rw [cfg.mem_lowerHull_iff, cfg.mem_upperHull_iff, hrm]
    refine ⟨by simp [cfg, hP_eq], fun ⟨_, h⟩ ↦ ?_⟩
    rcases h with h | h | h
    · exact hne04 h.symm
    · exact hne24 h.symm
    · simp only [cfg, orient2D_eq, p0, p2, p4, xCoord_mkPoint, yCoord_mkPoint] at h; norm_num at h
  have hp3_R1 : p3 ∈ cfg.regionR1 := by
    rw [cfg.mem_regionR1_iff]
    refine ⟨mem_unitDisk_iff.mpr ?_, mem_unitDisk_iff.mpr ?_, ?_⟩
    · rw [dist_le_one_iff_coords]
      simp only [cfg, p0, p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num
    · rw [dist_le_one_iff_coords, cfg.xCoord_qStar, cfg.yCoord_qStar]
      simp only [cfg, p0, p3, xCoord_mkPoint, yCoord_mkPoint]; norm_num
    · simp only [cfg, p0, p3, xCoord_mkPoint]; norm_num
  have hp4_R2 : p4 ∈ cfg.regionR2 := by
    rw [cfg.mem_regionR2_iff]
    refine ⟨mem_unitDisk_iff.mpr ?_, fun hq ↦ ?_, ?_⟩
    · rw [dist_le_one_iff_coords]
      simp only [cfg, p0, p4, xCoord_mkPoint, yCoord_mkPoint]; norm_num
    · have hd := (dist_le_one_iff_coords p4 cfg.qStar).mp (mem_unitDisk_iff.mp hq)
      rw [cfg.xCoord_qStar, cfg.yCoord_qStar] at hd
      simp only [cfg, p0, p4, xCoord_mkPoint, yCoord_mkPoint] at hd; norm_num at hd
    · simp only [cfg, p0, p4, xCoord_mkPoint]; norm_num
  refine ⟨hcard, hconv, hmaxNum,
    ⟨cfg, rfl, ⟨p1, hp1_U, hne01.symm, hrm ▸ hne12⟩, ⟨p3, hp3_L, hp3_R1⟩, ⟨p4, hp4_L, hp4_R2⟩⟩,
    isMaxUDGClique_gridMaxClique ccjMaxCliqueSolver witnessPentagon,
    fun hconv' hp0' ↦ ?_⟩
  have hc := convexGivenPointMaxClique_correct hopcroftKarpDynamicDS hconv' hp0'
  exact isMaxUDGClique_of hc.1 hc.2.1 fun K hKP hK ↦
    (hQ4_max.card_ge hKP hK).trans (hc.2.2 Q4 hQ4_sub hQ4_cl (by simp [Q4]))

/-- Non-vacuity witness for the asymptotic complexity hypotheses `HasExpLittleOBound (7/3)` and
`HasNLogNBound`. -/
theorem complexity_hypotheses_nonvacuous :
    HasExpLittleOBound ((7 : ℝ) / 3) (fun m ↦ (m : ℝ) ^ ((7 : ℝ) / 3)) ∧
    HasNLogNBound (fun m ↦ (m : ℝ) * Real.log (max (m : ℝ) 2)) := by
  constructor
  · rw [hasExpLittleOBound_iff]
    exact ⟨fun _ ↦ 0, 1, tendsto_const_nhds, by norm_num, fun m _ ↦ by simp⟩
  · rw [hasNLogNBound_iff]
    refine ⟨1, by norm_num, fun m ↦ ?_⟩
    have : 0 ≤ (m : ℝ) * Real.log (max (m : ℝ) 2) := by
      have hlog : 0 ≤ Real.log (max (m : ℝ) 2) :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      positivity
    linarith

end Papers.arxiv_2506_21926
