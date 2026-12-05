module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_14882.DetAlgorithms
import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Query Algorithms (`ESTIMATED-CENTERS`, `RECONSTRUCT`, `LBL-R`, `NT-R`)

Adaptive randomized query algorithms from Michael T. Goodrich, Songyu Liu, and Ioannis Panageas,
*"Exact Learning of Weighted Graphs Using Composite Queries"* (`arXiv:2511.14882`).

## Main definitions

* `sampleSubset`, `sampleMultiSubset`, `estimatedCenters`: Algorithm 4 (`ESTIMATED-CENTERS`,
  `alg:centers`, `main.tex:603-625`).
* `reconstructSub`, `reconstructAttempt`, `reconstruct`: Algorithms 5–6 (`RECONSTRUCT-SUB`,
  `RECONSTRUCT`, `alg:reconstruct-sub`, `alg:reconstruct`, `main.tex:628-665`).
* `lblrInnerLoop`, `lblrIteration`, `lblrLoop`, `lblr`: Algorithm 1 (`LBL-R`, `alg:layers`,
  `main.tex:512-539`).
* `ntrsCells`, `ntrs`, `ntrAttempt`, `ntr`: no-threshold algorithms `NT-RS` and `NT-R` (§A.1,
  `main.tex:969-976`).

## Main results

* `estimatedCenters_support_spec`: every terminating output `some out` of `ESTIMATED-CENTERS`
  satisfies `out.centers ⊆ c`, exact cached distance tables, and `out.centers.Nonempty` whenever
  `5 ≤ s` and `c` is connected in `G[w ≥ thr]`.
-/

public section

open scoped ENNReal unitInterval
open Finset SimpleGraph

namespace Papers.arxiv_2511_14882

/-! ### Algorithm 4: `ESTIMATED-CENTERS` (`alg:centers`, `main.tex:603-625`) -/

/-- `SAMPLE(W, s)`: returns `W` if `|W| ≤ s`, otherwise includes each element of `W` independently
with probability `s / |W|` (`main.tex:667`). -/
public noncomputable def sampleSubset {V : Type} (W : Finset V) (s : ℝ) :
    PMF (Finset V) :=
  if h : (W.card : ℝ) ≤ s then
    PMF.pure W
  else
    let pVal : ℝ := max 0 (min 1 (s / (W.card : ℝ)))
    have hp : pVal ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let p : I := ⟨pVal, hp⟩
    (Cslib.Probability.PMF.pi (fun _ : W => Cslib.Probability.PMF.coin p)).map
      (fun ω => (W.attach.filter (fun x => ω x)).map ⟨Subtype.val, Subtype.val_injective⟩)

/-- Every subset in the support of `sampleSubset W s` is a subset of `W`. -/
public theorem sampleSubset_subset {V : Type} {W : Finset V} {s : ℝ}
    {A' : Finset V} (hmem : A' ∈ (sampleSubset W s).support) : A' ⊆ W := by
  unfold sampleSubset at hmem
  split_ifs at hmem with h
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact Finset.Subset.rfl
  · simp only [PMF.support_map, Set.mem_image] at hmem
    obtain ⟨ω, _, rfl⟩ := hmem
    intro x hx
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk] at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
    exact hy

/-- When `|W| ≤ s`, `SAMPLE(W, s)` deterministically returns `W`. -/
public theorem sampleSubset_of_le {V : Type} {W : Finset V} {s : ℝ}
    (h : (W.card : ℝ) ≤ s) : sampleSubset W s = PMF.pure W := by
  unfold sampleSubset
  rw [dite_eq_left h]

/-- When `0 ≤ s < |W|`, `SAMPLE(W, s)` includes each element of `W` independently with probability
`s / |W|`. -/
public theorem sampleSubset_of_lt {V : Type} {W : Finset V} {s : ℝ}
    (hs0 : 0 ≤ s) (h : s < (W.card : ℝ)) :
    sampleSubset W s =
      (Cslib.Probability.PMF.pi (fun _ : W =>
        Cslib.Probability.PMF.coin ⟨s / (W.card : ℝ),
          ⟨div_nonneg hs0 (Nat.cast_nonneg _), (div_le_one (by linarith)).mpr h.le⟩⟩)).map
        (fun ω => (W.attach.filter (fun x => ω x)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
  unfold sampleSubset
  rw [dite_eq_right (not_le.mpr h)]
  have hle1 : s / (W.card : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h.le
  have hge0 : 0 ≤ s / (W.card : ℝ) := div_nonneg hs0 (Nat.cast_nonneg _)
  have hp : (⟨max 0 (min 1 (s / (W.card : ℝ))),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : I) =
      ⟨s / (W.card : ℝ), ⟨hge0, hle1⟩⟩ := by
    ext
    simp [min_eq_right hle1, max_eq_right hge0]
  simp only [hp]

/-- Random multi-subset of `c` with `T` i.i.d. uniform elements (`main.tex:615`). -/
public noncomputable def sampleMultiSubset {V : Type} [Fintype V] (c : Finset V) (hc : c.Nonempty)
    (T : ℕ) : PMF (Fin T → V) :=
  Cslib.Probability.PMF.pi (fun _ : Fin T => Cslib.Probability.PMF.uniformOfFinset c hc)

/-- Product-distribution characterization of `sampleMultiSubset`. -/
public theorem sampleMultiSubset_eq {V : Type} [Fintype V] (c : Finset V) (hc : c.Nonempty)
    (T : ℕ) :
    sampleMultiSubset c hc T =
      Cslib.Probability.PMF.pi (fun _ : Fin T => Cslib.Probability.PMF.uniformOfFinset c hc) := by
  rfl

/-- Product-distribution evaluation of `sampleMultiSubset`. -/
public theorem sampleMultiSubset_apply {V : Type} [Fintype V] (c : Finset V) (hc : c.Nonempty)
    (T : ℕ) (X : Fin T → V) :
    sampleMultiSubset c hc T X = ∏ i : Fin T, Cslib.Probability.PMF.uniformOfFinset c hc (X i) := by
  simp [sampleMultiSubset, Cslib.Probability.PMF.pi_apply]

/-- Sample size `T = max 1 ⌈K * s * log n * log (log n)⌉₊` for `ESTIMATED-CENTERS`
(`main.tex:609`), guarded by `max 1` to avoid division by `0` on small `n`. -/
public noncomputable def ecSampleSize (K s : ℝ) (n : ℕ) : ℕ :=
  max 1 ⌈K * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))⌉₊

/-- `ecSampleSize` is always positive. -/
public theorem ecSampleSize_pos (K s : ℝ) (n : ℕ) : 0 < ecSampleSize K s n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Lower bound `K * s * log n * log (log n) ≤ ecSampleSize K s n`. -/
public theorem le_ecSampleSize (K s : ℝ) (n : ℕ) :
    K * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (ecSampleSize K s n : ℝ) := by
  unfold ecSampleSize
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- Upper bound `ecSampleSize K s n ≤ K * s * log n * log (log n) + 1` whenever the real argument
is nonnegative. -/
public theorem ecSampleSize_le (K s : ℝ) (n : ℕ)
    (hnn : 0 ≤ K * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :
    (ecSampleSize K s n : ℝ) ≤ K * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) + 1 := by
  unfold ecSampleSize
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (Nat.ceil_lt_add_one hnn).le

/-- When the real argument is nonpositive, `ecSampleSize K s n = 1`. -/
public theorem ecSampleSize_eq_one_of_nonpos (K s : ℝ) (n : ℕ)
    (hnp : K * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ 0) :
    ecSampleSize K s n = 1 := by
  unfold ecSampleSize
  rw [Nat.ceil_eq_zero.mpr hnp]
  rfl

/-- Round budget `R = ⌈2 * log n⌉₊ + 1` for `ESTIMATED-CENTERS` (`main.tex:610`). -/
public noncomputable def ecRoundBudget (n : ℕ) : ℕ :=
  ⌈2 * Real.log (n : ℝ)⌉₊ + 1

/-- Explicit formula for `ecRoundBudget`. -/
public theorem ecRoundBudget_eq (n : ℕ) :
    ecRoundBudget n = ⌈2 * Real.log (n : ℝ)⌉₊ + 1 := by rfl

/-- Lower bound `2 * log n + 1 ≤ ecRoundBudget n`. -/
public theorem le_ecRoundBudget (n : ℕ) :
    2 * Real.log (n : ℝ) + 1 ≤ (ecRoundBudget n : ℝ) := by
  unfold ecRoundBudget
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil (2 * Real.log (n : ℝ))]

/-- Upper bound `ecRoundBudget n ≤ 2 * log n + 2` for `n ≥ 1`. -/
public theorem ecRoundBudget_le {n : ℕ} (hn : 1 ≤ n) :
    (ecRoundBudget n : ℝ) ≤ 2 * Real.log (n : ℝ) + 2 := by
  unfold ecRoundBudget
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * Real.log (n : ℝ))]

/-- Filter the active set `W` in one round of `ESTIMATED-CENTERS` (`main.tex:614-619`) by sampling
an independent `T`-element multi-subset `X` for each `w ∈ W` and retaining `w` iff
`cTilde(w) ≥ 5n / s`. -/
public noncomputable def filterActiveSet {V : Type} {Q : Type → Type} [Fintype V] [DecidableEq V]
    (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty)
    (s : ℝ) (T : ℕ) (dA : V → WithTop ℝ) : List V → RandFreeM Q (Finset V)
  | [] => .pure ∅
  | w :: ws =>
    .sample (sampleMultiSubset c hc T) fun X =>
      (RandFreeM.ofFreeM (countCloserSamples askD dA w X)).bind fun cnt =>
        (filterActiveSet askD c hc s T dA ws).bind fun rest =>
          let keep : Prop := 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
          by
            classical
            exact .pure (if keep then insert w rest else rest)

/-- Output bundle returned by a successful run of `ESTIMATED-CENTERS`: selected centers `A`,
cached `d(A, v)`, and cached pairwise distances `d(a, v)` for `a ∈ A, v ∈ c`. -/
public structure EstimatedCentersOutput (V : Type) where
  /-- Selected center subset `A ⊆ c`. -/
  centers : Finset V
  /-- Cached minimum distances `v ↦ d(A, v)`. -/
  distSet : V → WithTop ℝ
  /-- Cached pairwise distances `(a, v) ↦ d(a, v)` for `a ∈ A, v ∈ c`. -/
  distTable : V → V → WithTop ℝ

/-- **Algorithm 4 (`ESTIMATED-CENTERS`, `alg:centers`, `main.tex:603-625`)** loop parameterized
by distance-query constructor `askD` (used both for `CompositeQuery` and `NoThresholdQuery`) and
round budget `rounds`. -/
public noncomputable def estimatedCentersLoop {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty) (s : ℝ) (T : ℕ) :
    ℕ → Finset V → Finset V → (V → WithTop ℝ) → (V → V → WithTop ℝ) →
      RandFreeM Q (Option (EstimatedCentersOutput V))
  | 0, A, W, dA, distTable =>
    if W = ∅ then .pure (some ⟨A, dA, distTable⟩) else .pure none
  | r + 1, A, W, dA, distTable =>
    if W = ∅ then
      .pure (some ⟨A, dA, distTable⟩)
    else
      .sample (sampleSubset W s) fun A' =>
        (RandFreeM.ofFreeM (queryDistProduct askD A' c dA distTable)).bind fun st =>
          (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).bind fun Wnext =>
            estimatedCentersLoop askD c hc s T r (A ∪ A') Wnext st.1 st.2

/-- Top-level `ESTIMATED-CENTERS` starting from `A = ∅`, `W = c`, `T = ecSampleSize K s |c|`,
and round cap `R = ecRoundBudget |c|`. -/
public noncomputable def estimatedCenters {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty) (s K : ℝ) :
    RandFreeM Q (Option (EstimatedCentersOutput V)) :=
  estimatedCentersLoop askD c hc s (ecSampleSize K s c.card) (ecRoundBudget c.card)
    ∅ c (fun _ => ⊤) (fun _ _ => ⊤)

/-- Invariant of `filterActiveSet`: returned subset is contained in `ws`, exact query count is
`ws.length * T`, and when `dA = ⊤` on `c` with `5 ≤ s`, `0 < T`, and `c` connected in
`G.layer thr`, every `w ∈ ws` with `w ∈ c` is retained. -/
public theorem filterActiveSet_support_props {V : Type} {Q : Type → Type}
    [Fintype V] [DecidableEq V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) (s : ℝ) (T : ℕ) (dA : V → WithTop ℝ) (ws : List V)
    {W' : Finset V} {q : ℕ}
    (hmem : (W', q) ∈ ((filterActiveSet askD c hc s T dA ws).eval oracle).support) :
    W' ⊆ ws.toFinset ∧ q = ws.length * T ∧
      (5 ≤ s → 0 < T → (∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Reachable u v) →
        (∀ v ∈ c, dA v = ⊤) → (∀ w ∈ ws, w ∈ c) → W' = ws.toFinset) := by
  classical
  induction ws generalizing W' q with
  | nil =>
    simp only [filterActiveSet, RandFreeM.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨by simp, by simp, fun _ _ _ _ _ => by simp⟩
  | cons w rest ih =>
    simp only [filterActiveSet, RandFreeM.eval_sample, PMF.mem_support_bind_iff] at hmem
    obtain ⟨X, hX, hmem1⟩ := hmem
    rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind, PMF.mem_support_map_iff]
      at hmem1
    obtain ⟨⟨W1, q1⟩, hmem2, heq1⟩ := hmem1
    rw [RandFreeM.eval_bind, PMF.mem_support_bind_iff] at hmem2
    obtain ⟨⟨W2, q2⟩, hmem_rest, hmem_pure⟩ := hmem2
    simp only [RandFreeM.eval_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff,
      Prod.exists] at hmem_pure
    obtain ⟨W3, q3, heq3, heq4⟩ := hmem_pure
    cases heq3
    cases heq4
    cases heq1
    obtain ⟨hsub_rest, hq_rest, hall_rest⟩ := ih hmem_rest
    have hq_cnt := countQueries_countCloserSamples askD oracle dA w X
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      split_ifs at hx with hkeep
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · exact List.mem_toFinset.mpr
            (List.mem_cons_of_mem w (List.mem_toFinset.mp (hsub_rest hx')))
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem w (List.mem_toFinset.mp (hsub_rest hx)))
    · simp only [List.length_cons, hq_cnt, hq_rest, add_zero]
      ring
    · intro hs hT hconn hdA hsub
      have hXmem : ∀ i : Fin T, X i ∈ c := by
        unfold sampleMultiSubset at hX
        rw [Cslib.Probability.PMF.mem_support_pi_iff] at hX
        intro i
        exact (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hc _).mp (hX i)
      have hcnt : (countCloserSamples askD dA w X).eval oracle = T := by
        rw [eval_countCloserSamples]
        have hall : Finset.univ.filter (fun i : Fin T => oracle (askD (X i) w) < dA (X i)) =
            Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [horacle, hdA (X i) (hXmem i)]
          exact lt_top_iff_ne_top.mpr (G.layerDist_ne_top_iff.mpr
            (hconn (X i) (hXmem i) w (hsub w (List.mem_cons_self ..))))
        rw [hall, Finset.card_univ, Fintype.card_fin]
      have hkeep : 5 * (c.card : ℝ) / s ≤
          (((countCloserSamples askD dA w X).eval oracle : ℕ) : ℝ) * (c.card : ℝ) / (T : ℝ) := by
        rw [hcnt]
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        have hspos : (0 : ℝ) < s := by linarith
        have hmul : (T : ℝ) * (c.card : ℝ) / (T : ℝ) = (c.card : ℝ) := by
          rw [mul_div_cancel_left₀ _ hTpos.ne']
        rw [hmul, div_le_iff₀ hspos]
        have hc0 : (0 : ℝ) ≤ (c.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      dsimp only
      rw [ite_eq_left hkeep,
        hall_rest hs hT hconn hdA (fun u hu => hsub u (List.mem_cons_of_mem w hu))]
      simp

/-- Unconditional support invariant of `estimatedCenters`: any `some out` in the support satisfies
`out.centers ⊆ c` and exact cached `distSet` and `distTable` (with no assumption on `s`). -/
public theorem estimatedCenters_support_tables {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) (s K : ℝ)
    {out : EstimatedCentersOutput V} {q : ℕ}
    (hmem : (some out, q) ∈ ((estimatedCenters askD c hc s K).eval oracle).support) :
    out.centers ⊆ c ∧
    (∀ v ∈ c, out.distSet v = G.layerDistSet thr out.centers v) ∧
    (∀ a ∈ out.centers, ∀ v ∈ c, out.distTable a v = G.layerDist thr a v) := by
  classical
  have hloop : ∀ (rounds : ℕ) (A W : Finset V) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ)
      {out : EstimatedCentersOutput V} {q : ℕ},
      A ⊆ c → W ⊆ c →
      (∀ v ∈ c, dA v = G.layerDistSet thr A v) →
      (∀ a ∈ A, ∀ v ∈ c, dt a v = G.layerDist thr a v) →
      (some out, q) ∈
        ((estimatedCentersLoop askD c hc s (ecSampleSize K s c.card) rounds A W dA dt).eval
          oracle).support →
      out.centers ⊆ c ∧
      (∀ v ∈ c, out.distSet v = G.layerDistSet thr out.centers v) ∧
      (∀ a ∈ out.centers, ∀ v ∈ c, out.distTable a v = G.layerDist thr a v) := by
    intro rounds
    induction rounds with
    | zero =>
      intro A W dA dt out q hAc _ hdA hdt hm
      unfold estimatedCentersLoop at hm
      split_ifs at hm with hW
      · simp only [RandFreeM.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
          Option.some.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        exact ⟨hAc, hdA, hdt⟩
      · simp [RandFreeM.eval_pure] at hm
    | succ r ih =>
      intro A W dA dt out q hAc hWc hdA hdt hm
      unfold estimatedCentersLoop at hm
      split_ifs at hm with hW
      · simp only [RandFreeM.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
          Option.some.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        exact ⟨hAc, hdA, hdt⟩
      · simp only [RandFreeM.eval_sample, PMF.mem_support_bind_iff] at hm
        obtain ⟨A', hA', hm1⟩ := hm
        rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind, PMF.mem_support_map_iff]
          at hm1
        obtain ⟨⟨o1, q1⟩, hm2, heq1⟩ := hm1
        cases heq1
        rw [RandFreeM.eval_bind, PMF.mem_support_bind_iff] at hm2
        obtain ⟨⟨Wnext, qW⟩, hmW, hm_rec⟩ := hm2
        rw [PMF.mem_support_map_iff] at hm_rec
        obtain ⟨⟨o2, q2⟩, hm_next, heq2⟩ := hm_rec
        cases heq2
        have hAA'c : A ∪ A' ⊆ c := Finset.union_subset hAc ((sampleSubset_subset hA').trans hWc)
        obtain ⟨hdA_next, hdt_next⟩ :=
          eval_queryDistProduct askD oracle G thr horacle A A' c dA dt hdA hdt
        obtain ⟨hWsub_sort, -, -⟩ :=
          filterActiveSet_support_props askD oracle G thr horacle c hc s
            (ecSampleSize K s c.card) _ (W.sort (· ≤ ·)) hmW
        have hWsort_eq : (W.sort (· ≤ ·)).toFinset = W := by ext x; simp
        have hWnext_c : Wnext ⊆ c := (hWsort_eq ▸ hWsub_sort).trans hWc
        exact ih (A ∪ A') Wnext _ _ hAA'c hWnext_c hdA_next hdt_next hm_next
  exact hloop (ecRoundBudget c.card) ∅ c (fun _ => ⊤) (fun _ _ => ⊤)
    (Finset.empty_subset c) Finset.Subset.rfl
    (fun v _ => (G.layerDistSet_empty thr v).symm)
    (fun _ ha => absurd ha (Finset.notMem_empty _)) hmem

/-- **Invariant of `estimatedCenters`**: any `some out` in the support of `estimatedCenters`
satisfies `out.centers ⊆ c`, exact cached `distSet` and `distTable`, and `out.centers.Nonempty`
whenever `5 ≤ s ∨ (c.card : ℝ) ≤ s` and `c` is connected in `G.layer thr`. -/
public theorem estimatedCenters_support_spec {V : Type} {Q : Type → Type}
    [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) (s K : ℝ)
    (hs : 5 ≤ s ∨ (c.card : ℝ) ≤ s) (hconn : ∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Reachable u v)
    {out : EstimatedCentersOutput V} {q : ℕ}
    (hmem : (some out, q) ∈ ((estimatedCenters askD c hc s K).eval oracle).support) :
    out.centers ⊆ c ∧ out.centers.Nonempty ∧
    (∀ v ∈ c, out.distSet v = G.layerDistSet thr out.centers v) ∧
    (∀ a ∈ out.centers, ∀ v ∈ c, out.distTable a v = G.layerDist thr a v) := by
  classical
  have hTpos : 0 < ecSampleSize K s c.card := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hloop : ∀ (rounds : ℕ) (A W : Finset V) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ)
      {out : EstimatedCentersOutput V} {q : ℕ},
      A ⊆ c → W ⊆ c → (A = ∅ → W.Nonempty) →
      (∀ v ∈ c, dA v = G.layerDistSet thr A v) →
      (∀ a ∈ A, ∀ v ∈ c, dt a v = G.layerDist thr a v) →
      (some out, q) ∈
        ((estimatedCentersLoop askD c hc s (ecSampleSize K s c.card) rounds A W dA dt).eval
          oracle).support →
      out.centers ⊆ c ∧ out.centers.Nonempty ∧
      (∀ v ∈ c, out.distSet v = G.layerDistSet thr out.centers v) ∧
      (∀ a ∈ out.centers, ∀ v ∈ c, out.distTable a v = G.layerDist thr a v) := by
    intro rounds
    induction rounds with
    | zero =>
      intro A W dA dt out q hAc hWc hAne hdA hdt hm
      unfold estimatedCentersLoop at hm
      split_ifs at hm with hW
      · simp only [RandFreeM.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
          Option.some.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        have hne : A.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          have hWne := hAne h
          rw [hW] at hWne
          exact Finset.not_nonempty_empty hWne
        exact ⟨hAc, hne, hdA, hdt⟩
      · simp [RandFreeM.eval_pure] at hm
    | succ r ih =>
      intro A W dA dt out q hAc hWc hAne hdA hdt hm
      unfold estimatedCentersLoop at hm
      split_ifs at hm with hW
      · simp only [RandFreeM.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
          Option.some.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        have hne : A.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          have hWne := hAne h
          rw [hW] at hWne
          exact Finset.not_nonempty_empty hWne
        exact ⟨hAc, hne, hdA, hdt⟩
      · simp only [RandFreeM.eval_sample, PMF.mem_support_bind_iff] at hm
        obtain ⟨A', hA', hm1⟩ := hm
        rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind, PMF.mem_support_map_iff]
          at hm1
        obtain ⟨⟨o1, q1⟩, hm2, heq1⟩ := hm1
        cases heq1
        rw [RandFreeM.eval_bind, PMF.mem_support_bind_iff] at hm2
        obtain ⟨⟨Wnext, qW⟩, hmW, hm_rec⟩ := hm2
        rw [PMF.mem_support_map_iff] at hm_rec
        obtain ⟨⟨o2, q2⟩, hm_next, heq2⟩ := hm_rec
        cases heq2
        have hA'sub : A' ⊆ W := sampleSubset_subset hA'
        have hA'c : A' ⊆ c := hA'sub.trans hWc
        have hAA'c : A ∪ A' ⊆ c := Finset.union_subset hAc hA'c
        obtain ⟨hdA_next, hdt_next⟩ :=
          eval_queryDistProduct askD oracle G thr horacle A A' c dA dt hdA hdt
        obtain ⟨hWsub_sort, -, hWall⟩ :=
          filterActiveSet_support_props askD oracle G thr horacle c hc s
            (ecSampleSize K s c.card) _ (W.sort (· ≤ ·)) hmW
        have hWsort_eq : (W.sort (· ≤ ·)).toFinset = W := by ext x; simp
        have hWnext_c : Wnext ⊆ c := (hWsort_eq ▸ hWsub_sort).trans hWc
        have hAA'ne : A ∪ A' = ∅ → Wnext.Nonempty := by
          intro hemp
          rcases hs with hs5 | hsc
          · have hdA_top : ∀ v ∈ c,
                ((queryDistProduct askD A' c dA dt).eval oracle).1 v = ⊤ := by
              intro v hv
              rw [hdA_next v hv, hemp, G.layerDistSet_empty]
            have hWnext_eq : Wnext = W := by
              rw [hWall hs5 hTpos hconn hdA_top (fun w hw => hWc ((Finset.mem_sort (· ≤ ·)).mp hw)),
                hWsort_eq]
            rw [hWnext_eq]
            exact Finset.nonempty_iff_ne_empty.mpr hW
          · have hWle : (W.card : ℝ) ≤ s :=
              le_trans (Nat.cast_le.mpr (Finset.card_le_card hWc)) hsc
            unfold sampleSubset at hA'
            rw [dite_eq_left hWle, PMF.support_pure, Set.mem_singleton_iff] at hA'
            rw [hA'] at hemp
            have hWemp : W = ∅ := (Finset.union_eq_empty.mp hemp).2
            exact absurd hWemp hW
        exact ih (A ∪ A') Wnext _ _ hAA'c hWnext_c hAA'ne hdA_next hdt_next hm_next
  exact hloop (ecRoundBudget c.card) ∅ c (fun _ => ⊤) (fun _ _ => ⊤)
    (Finset.empty_subset c) Finset.Subset.rfl (fun _ => hc)
    (fun v _ => (G.layerDistSet_empty thr v).symm)
    (fun _ ha => absurd ha (Finset.notMem_empty _)) hmem

/-! ### Algorithms 5–6 (`RECONSTRUCT-SUB`, `RECONSTRUCT`) and Algorithm 1 (`LBL-R`) -/

/-- Deterministic post-processing loop of `RECONSTRUCT-SUB` (`alg:reconstruct-sub`,
`main.tex:634-645`) given `ESTIMATED-CENTERS` output `out`. -/
public noncomputable def reconstructSubCells {V : Type} [LinearOrder V] (c : Finset V) (thr : ℝ)
    (out : EstimatedCentersOutput V) : Cslib.FreeM (CompositeQuery V) (Sym2 V → ℝ) :=
  (out.centers.sort (· ≤ ·)).foldlM (fun acc a => do
    let N2 ← findNeighbors c a thr
    let tbl ← queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c
    let Da : Finset V :=
      N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
    let Ea ← exhaustiveQuery Da thr
    pure (mergeEdgeMap acc Ea)) emptyEdgeMap

/-- **Algorithm 5 (`RECONSTRUCT-SUB`, `alg:reconstruct-sub`, `main.tex:628-648`)**: selects centers
with `s = D √|c|`, computes extended Voronoi cells `D_a`, and runs `EXHAUSTIVE-QUERY(D_a, thr)`. -/
public noncomputable def reconstructSub {V : Type} [Fintype V] [LinearOrder V]
    (c : Finset V) (hc : c.Nonempty) (D : ℕ) (thr K : ℝ) :
    RandFreeM (CompositeQuery V) (Option (Sym2 V → ℝ)) :=
  let s : ℝ := (D : ℝ) * Real.sqrt (c.card : ℝ)
  (estimatedCenters (fun u v => CompositeQuery.dist u v thr) c hc s K).bind fun res =>
    match res with
    | none => .pure none
    | some out => (RandFreeM.ofFreeM (reconstructSubCells c thr out)).map some

/-- One truncated attempt of Algorithm 6 (`RECONSTRUCT`, `main.tex:655-660`) stopping
`RECONSTRUCT-SUB` if it exceeds query budget `Q`. -/
public noncomputable def reconstructAttempt {V : Type} [Fintype V] [LinearOrder V]
    (c : Finset V) (hc : c.Nonempty) (D : ℕ) (thr K : ℝ) (Q : ℕ) :
    RandFreeM (CompositeQuery V) (Option (Sym2 V → ℝ)) :=
  ((reconstructSub c hc D thr K).truncate Q).map Option.join

/-- **Algorithm 6 (`RECONSTRUCT`, `alg:reconstruct`, `main.tex:650-665`)**: repeats truncated
`RECONSTRUCT-SUB` attempts until a run succeeds within budget `Q`. -/
public noncomputable def reconstruct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (c : Finset V) (hc : c.Nonempty)
    (D : ℕ) (thr K : ℝ) (Q : ℕ)
    (hsucc : ∃ E q, (some E, q) ∈
      ((reconstructAttempt c hc D thr K Q).eval G.compositeOracle).support) :
    PMF ((Sym2 V → ℝ) × ℕ) :=
  retryDist ((reconstructAttempt c hc D thr K Q).eval G.compositeOracle) hsucc

/-- Threshold deciding whether a component `c` is small (`|c| ≤ n^{1/4}`, `main.tex:522`). -/
public noncomputable def isSmallComponent (n compCard : ℕ) : Prop :=
  (compCard : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)

/-- Inner `for` loop of Algorithm 1 (`LBL-R`, `main.tex:521-529`): processes a list of connected
components `cs` at threshold `thr`, calling `EXHAUSTIVE-QUERY` on small components and
`RECONSTRUCT` on large components. -/
public noncomputable def lblrInnerLoop {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (thr K : ℝ) (budgetFn : ℕ → ℕ)
    (cs : List (Finset V))
    (hne : ∀ c ∈ cs, c.Nonempty)
    (hsucc : ∀ c (hc : c ∈ cs), ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c (hne c hc) D thr K (budgetFn c.card)).eval
          G.compositeOracle).support) :
    PMF ((Sym2 V → ℝ) × ℕ) := by
  classical
  match cs with
  | [] => exact PMF.pure (emptyEdgeMap, 0)
  | c :: rest =>
    have hc : c.Nonempty := hne c (List.mem_cons_self ..)
    let first : PMF ((Sym2 V → ℝ) × ℕ) :=
      if hsmall : isSmallComponent (Fintype.card V) c.card then
        (RandFreeM.ofFreeM (exhaustiveQuery c thr)).eval G.compositeOracle
      else
        reconstruct G c hc D thr K (budgetFn c.card)
          (hsucc c (List.mem_cons_self ..) hsmall)
    let tail : PMF ((Sym2 V → ℝ) × ℕ) :=
      lblrInnerLoop G D thr K budgetFn rest
        (fun c' hc' => hne c' (List.mem_cons_of_mem c hc'))
        (fun c' hc' hlg => hsucc c' (List.mem_cons_of_mem c hc') hlg)
    exact first.bind fun x => tail.map fun y => (mergeEdgeMap x.1 y.1, x.2 + y.2)

/-- One outer iteration `j` of Algorithm 1 (`LBL-R`, `main.tex:518-533`) at threshold
`W_thr = 2 ^ j`: finds connected components, runs `lblrInnerLoop`, and flags whether all
components are small (triggering the early-termination `break`). -/
public noncomputable def lblrIteration {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (j : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ)
    (hsucc : ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval
        G.compositeOracle),
      ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
          D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support) :
    PMF ((Sym2 V → ℝ) × Bool × ℕ) := by
  classical
  let thr : ℝ := (2 : ℝ) ^ j
  let cs := (findConnectedComponents (V := V) thr).eval G.compositeOracle
  let qComp := (findConnectedComponents (V := V) thr).countQueries G.compositeOracle
  let allSmall : Bool := decide (∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card)
  let inner := lblrInnerLoop G D thr K budgetFn cs
    (findConnectedComponents_correct G thr).1 hsucc
  exact inner.map fun x => (x.1, allSmall, qComp + x.2)

/-- **Algorithm 1 (`LBL-R`, `alg:layers`, `main.tex:512-539`)**: executes iterations
`j = jStart, ..., jStart + remaining - 1` with `W_thr = 2 ^ j`, breaking immediately after the
first iteration where all connected components are small (`≤ n^{1/4}`). -/
public noncomputable def lblrLoop {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ)
    (jStart remaining : ℕ)
    (hsucc : ∀ j, jStart ≤ j → j < jStart + remaining →
      ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
        ¬ isSmallComponent (Fintype.card V) c.card →
        ∃ E q, (some E, q) ∈
          ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
            D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support) :
    PMF ((Sym2 V → ℝ) × ℕ) :=
  match remaining with
  | 0 => PMF.pure (emptyEdgeMap, 0)
  | r + 1 =>
    let iter := lblrIteration G D jStart K budgetFn
      (hsucc jStart le_rfl (by omega))
    iter.bind fun x =>
      if x.2.1 then
        PMF.pure (x.1, x.2.2)
      else
        (lblrLoop G D K budgetFn (jStart + 1) r (fun j hj1 hj2 =>
          hsucc j (by omega) (by omega))).map fun y =>
            (mergeEdgeMap x.1 y.1, x.2.2 + y.2)

/-- Top-level `LBL-R` running for `j = 0, 1, ..., ⌊log₂ W_max⌋` (`main.tex:517`). -/
public noncomputable def lblr {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ)
    (hsucc : ∀ j ≤ ⌊Real.logb 2 G.maxWeight⌋₊,
      ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
        ¬ isSmallComponent (Fintype.card V) c.card →
        ∃ E q, (some E, q) ∈
          ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
            D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support) :
    PMF ((Sym2 V → ℝ) × ℕ) :=
  lblrLoop G D K budgetFn 0 (⌊Real.logb 2 G.maxWeight⌋₊ + 1) (fun j _ hj =>
    hsucc j (Nat.lt_succ_iff.mp (by simpa using hj)))

/-! ### Appendix A: No-threshold algorithms `NT-RS` and `NT-R` (`main.tex:969-976`) -/

/-- Upper bound `b = ∑_{i=0}^{⌊2 W_max⌋} D^i` on `|B̄(a, 2 W_max)|` (`main.tex:1038`). -/
public noncomputable def ntBallBound (D : ℕ) (Wmax : ℝ) : ℕ :=
  ∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), D ^ i

/-- Deterministic post-processing loop of `NT-RS` (`main.tex:973-976`) over `NoThresholdQuery V`:
computes `B̄(a, 2 W_max)` directly from the cached `A × V` distances in `out.distTable` (zero
extra queries), queries `q_d(B̄(a, 2 W_max), V, 1)`, forms `D_a`, and runs
`EXHAUSTIVE-QUERY(D_a, 1)`. -/
public noncomputable def ntrsCells {V : Type} [Fintype V] [LinearOrder V] (Wmax : ℝ)
    (out : EstimatedCentersOutput V) : Cslib.FreeM (NoThresholdQuery V) (Sym2 V → ℝ) :=
  (out.centers.sort (· ≤ ·)).foldlM (fun acc a => do
    let Ba : Finset V := Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
    let tbl ← queryDistFromSet NoThresholdQuery.dist Ba Finset.univ
    let Da : Finset V :=
      Ba ∪ Ba.biUnion (fun b => Finset.univ.filter (fun v => tbl b v < out.distSet v))
    let Ea ← exhaustiveQueryNT Da
    pure (mergeEdgeMap acc Ea)) emptyEdgeMap

/-- **Subroutine `NT-RS` (§A.1, `main.tex:969-976`)** over `NoThresholdQuery V`: runs
`ESTIMATED-CENTERS` with `s = √(b n)` and executes `ntrsCells`. -/
public noncomputable def ntrs {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (D : ℕ) (Wmax K : ℝ) : RandFreeM (NoThresholdQuery V) (Option (Sym2 V → ℝ)) :=
  let n := Fintype.card V
  let b := ntBallBound D Wmax
  let s : ℝ := Real.sqrt ((b : ℝ) * (n : ℝ))
  (estimatedCenters NoThresholdQuery.dist Finset.univ Finset.univ_nonempty s K).bind fun res =>
    match res with
    | none => .pure none
    | some out => (RandFreeM.ofFreeM (ntrsCells Wmax out)).map some

/-- One truncated attempt of `NT-R` stopping `NT-RS` at query budget `Q`. -/
public noncomputable def ntrAttempt {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (D : ℕ) (Wmax K : ℝ) (Q : ℕ) : RandFreeM (NoThresholdQuery V) (Option (Sym2 V → ℝ)) :=
  ((ntrs (V := V) D Wmax K).truncate Q).map Option.join

/-- **Algorithm `NT-R` (§A.1, `main.tex:969-976`)**: repeats truncated `NT-RS` attempts using only
distance and edge-weight queries (`W_thr = 1`) until a run succeeds within budget `Q`. -/
public noncomputable def ntr {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : WeightedSimpleGraph V) (D : ℕ) (Wmax K : ℝ) (Q : ℕ)
    (hsucc : ∃ E q, (some E, q) ∈
      ((ntrAttempt (V := V) D Wmax K Q).eval G.noThresholdOracle).support) :
    PMF ((Sym2 V → ℝ) × ℕ) :=
  retryDist ((ntrAttempt (V := V) D Wmax K Q).eval G.noThresholdOracle) hsucc

/-! ### Structural and Semantic API Lemmas -/

/-- Base case of `filterActiveSet` on an empty list. -/
public theorem filterActiveSet_nil {V : Type} {Q : Type → Type} [Fintype V] [DecidableEq V]
    (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty) (s : ℝ) (T : ℕ)
    (dA : V → WithTop ℝ) :
    filterActiveSet askD c hc s T dA [] = .pure ∅ := by rfl

/-- Step equation of `filterActiveSet` on `w :: ws`. -/
public theorem filterActiveSet_cons {V : Type} {Q : Type → Type} [Fintype V] [DecidableEq V]
    (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty) (s : ℝ) (T : ℕ)
    (dA : V → WithTop ℝ) (w : V) (ws : List V) :
    filterActiveSet askD c hc s T dA (w :: ws) =
      .sample (sampleMultiSubset c hc T) fun X =>
        (RandFreeM.ofFreeM (countCloserSamples askD dA w X)).bind fun cnt =>
          (filterActiveSet askD c hc s T dA ws).bind fun rest =>
            let keep : Prop := 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
            by
              classical
              exact .pure (if keep then insert w rest else rest) := by rfl

/-- Zero-round base case of `estimatedCentersLoop`. -/
public theorem estimatedCentersLoop_zero {V : Type} {Q : Type → Type} [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty) (s : ℝ) (T : ℕ)
    (A W : Finset V) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ) :
    estimatedCentersLoop askD c hc s T 0 A W dA dt =
      if W = ∅ then .pure (some ⟨A, dA, dt⟩) else .pure none := by rfl

/-- Termination step of `estimatedCentersLoop` when `W = ∅`. -/
public theorem estimatedCentersLoop_succ_empty {V : Type} {Q : Type → Type} [Fintype V]
    [LinearOrder V] (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty) (s : ℝ)
    (T r : ℕ) (A : Finset V) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ) :
    estimatedCentersLoop askD c hc s T (r + 1) A ∅ dA dt = .pure (some ⟨A, dA, dt⟩) := by
  simp [estimatedCentersLoop]

/-- Active step of `estimatedCentersLoop` when `W ≠ ∅`. -/
public theorem estimatedCentersLoop_succ_nonempty {V : Type} {Q : Type → Type} [Fintype V]
    [LinearOrder V] (askD : V → V → Q (WithTop ℝ)) (c : Finset V) (hc : c.Nonempty) (s : ℝ)
    (T r : ℕ) (A W : Finset V) (hW : W ≠ ∅) (dA : V → WithTop ℝ) (dt : V → V → WithTop ℝ) :
    estimatedCentersLoop askD c hc s T (r + 1) A W dA dt =
      .sample (sampleSubset W s) fun A' =>
        (RandFreeM.ofFreeM (queryDistProduct askD A' c dA dt)).bind fun st =>
          (filterActiveSet askD c hc s T st.1 (W.sort (· ≤ ·))).bind fun Wnext =>
            estimatedCentersLoop askD c hc s T r (A ∪ A') Wnext st.1 st.2 := by
  simp [estimatedCentersLoop, hW]

/-- Evaluation of `estimatedCenters` as `estimatedCentersLoop`. -/
public theorem eval_estimatedCenters {V : Type} {Q : Type → Type} [Fintype V] [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι) (c : Finset V)
    (hc : c.Nonempty) (s K : ℝ) :
    (estimatedCenters askD c hc s K).eval oracle =
      (estimatedCentersLoop askD c hc s (ecSampleSize K s c.card) (ecRoundBudget c.card)
        ∅ c (fun _ => ⊤) (fun _ _ => ⊤)).eval oracle := by rfl

/-- Evaluation and soundness of `reconstructSubCells`: returns a sound sub-edge map covering every
edge of `G[w ≥ thr]` whose endpoints lie in the computed cell of some center `a ∈ out.centers`. -/
public theorem eval_reconstructSubCells_spec {V : Type} [LinearOrder V]
    (G : WeightedSimpleGraph V) (c : Finset V) (thr : ℝ) (out : EstimatedCentersOutput V) :
    let E := (reconstructSubCells c thr out).eval G.compositeOracle
    let cellOf : V → Finset V := fun a =>
      let N2 := (findNeighbors c a thr).eval G.compositeOracle
      let tbl := (queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c).eval
        G.compositeOracle
      N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
    IsSubEdgeMap G E ∧
      ∀ a ∈ out.centers, ∀ u ∈ cellOf a, ∀ v ∈ cellOf a, (G.layer thr).Adj u v →
        E s(u, v) = G.weight s(u, v) := by
  classical
  unfold reconstructSubCells
  let cellOf : V → Finset V := fun a =>
    let N2 := (findNeighbors c a thr).eval G.compositeOracle
    let tbl := (queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c).eval
      G.compositeOracle
    N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
  let stepFn : (Sym2 V → ℝ) → V → Sym2 V → ℝ :=
    fun acc a => mergeEdgeMap acc ((exhaustiveQuery (cellOf a) thr).eval G.compositeOracle)
  have hstep : ∀ (acc : Sym2 V → ℝ) (a : V),
      (do
        let N2 ← findNeighbors c a thr
        let tbl ← queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c
        let Da : Finset V :=
          N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
        let Ea ← exhaustiveQuery Da thr
        pure (mergeEdgeMap acc Ea)).eval G.compositeOracle = stepFn acc a := by
    intro acc a
    simp only [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
    rfl
  rw [Cslib.FreeM.eval_foldlM G.compositeOracle _ stepFn hstep]
  have hfold : ∀ (l : List V) (acc : Sym2 V → ℝ),
      IsSubEdgeMap G acc →
        IsSubEdgeMap G (l.foldl stepFn acc) ∧
        (∀ u v, acc s(u, v) = G.weight s(u, v) →
          l.foldl stepFn acc s(u, v) = G.weight s(u, v)) ∧
        (∀ a ∈ l, ∀ u ∈ cellOf a, ∀ v ∈ cellOf a, (G.layer thr).Adj u v →
          l.foldl stepFn acc s(u, v) = G.weight s(u, v)) := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      exact ⟨hacc, fun _ _ h => h, fun _ ha => absurd ha List.not_mem_nil⟩
    | cons hd tl ih =>
      intro acc hacc
      obtain ⟨hEa_sub, hEa_cov⟩ := eval_exhaustiveQuery G (cellOf hd) thr
      have hacc' : IsSubEdgeMap G (stepFn acc hd) := isSubEdgeMap_merge hacc hEa_sub
      obtain ⟨hsub, hpres, htl⟩ := ih (stepFn acc hd) hacc'
      refine ⟨hsub, fun u v huv => hpres u v (mergeEdgeMap_eq_weight_of_left hEa_sub huv), ?_⟩
      intro a ha u hu v hv hadj
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hpres u v (mergeEdgeMap_eq_weight_of_right hacc (hEa_cov u hu v hv hadj))
      · exact htl a hmem u hu v hv hadj
  obtain ⟨hsub, -, hcov⟩ := hfold (out.centers.sort (· ≤ ·)) emptyEdgeMap (isSubEdgeMap_empty G)
  exact ⟨hsub, fun a ha => hcov a ((Finset.mem_sort (· ≤ ·)).mpr ha)⟩

/-- Query-count bound for `reconstructSubCells`: sums the per-center `FIND-NEIGHBORS`, distance
table, and `EXHAUSTIVE-QUERY` costs over `a ∈ out.centers`. -/
public theorem countQueries_reconstructSubCells_le {V : Type} [LinearOrder V]
    (G : WeightedSimpleGraph V) (c : Finset V) (thr : ℝ) (out : EstimatedCentersOutput V)
    {M : ℕ}
    (hM : ∀ a ∈ out.centers,
      let N2 := (findNeighbors c a thr).eval G.compositeOracle
      let tbl := (queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c).eval
        G.compositeOracle
      let Da := N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
      (findNeighbors c a thr).countQueries G.compositeOracle + N2.card * c.card +
        Da.card * Da.card ≤ M) :
    (reconstructSubCells c thr out).countQueries G.compositeOracle ≤ out.centers.card * M := by
  classical
  unfold reconstructSubCells
  have hfold : ∀ (l : List V) (acc : Sym2 V → ℝ),
      (∀ a ∈ l, a ∈ out.centers) →
      (l.foldlM (fun acc a => do
        let N2 ← findNeighbors c a thr
        let tbl ← queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c
        let Da : Finset V :=
          N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
        let Ea ← exhaustiveQuery Da thr
        pure (mergeEdgeMap acc Ea)) acc).countQueries G.compositeOracle ≤ l.length * M := by
    intro l
    induction l with
    | nil =>
      intro acc _
      simp [Cslib.FreeM.countQueries_pure]
    | cons a tl ih =>
      intro acc hl
      simp only [List.foldlM_cons, List.length_cons]
      rw [Cslib.FreeM.countQueries_bind]
      have hstep_cost :
          (do
            let N2 ← findNeighbors c a thr
            let tbl ← queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c
            let Da : Finset V :=
              N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
            let Ea ← exhaustiveQuery Da thr
            pure (mergeEdgeMap acc Ea)).countQueries G.compositeOracle ≤ M := by
        simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
          countQueries_queryDistFromSet, countQueries_exhaustiveQuery, add_zero]
        have ha : a ∈ out.centers := hl a (List.mem_cons_self ..)
        have hMa := hM a ha
        omega
      calc _ ≤ M + tl.length * M :=
          Nat.add_le_add hstep_cost (ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx)))
        _ = (tl.length + 1) * M := by ring
  simpa [Finset.length_sort] using
    hfold (out.centers.sort (· ≤ ·)) emptyEdgeMap (fun a ha => (Finset.mem_sort (· ≤ ·)).mp ha)

/-- Evaluation decomposition of `reconstructSub`. -/
public theorem eval_reconstructSub {V : Type} [Fintype V] [LinearOrder V]
    (oracle : {ι : Type} → CompositeQuery V ι → ι) (c : Finset V) (hc : c.Nonempty)
    (D : ℕ) (thr K : ℝ) :
    (reconstructSub c hc D thr K).eval oracle =
      ((estimatedCenters (fun u v => CompositeQuery.dist u v thr) c hc
          ((D : ℝ) * Real.sqrt (c.card : ℝ)) K).eval oracle).bind fun x =>
        match x.1 with
        | none => PMF.pure (none, x.2)
        | some out =>
            PMF.pure (some ((reconstructSubCells c thr out).eval oracle),
              x.2 + (reconstructSubCells c thr out).countQueries oracle) := by
  unfold reconstructSub
  rw [RandFreeM.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  cases x.1 with
  | none =>
    simp [RandFreeM.eval_pure]
  | some out =>
    simp [RandFreeM.eval_map, RandFreeM.eval_ofFreeM]

/-- Evaluation decomposition of `reconstructAttempt`. -/
public theorem eval_reconstructAttempt {V : Type} [Fintype V] [LinearOrder V]
    (oracle : {ι : Type} → CompositeQuery V ι → ι) (c : Finset V) (hc : c.Nonempty)
    (D : ℕ) (thr K : ℝ) (Q : ℕ) :
    (reconstructAttempt c hc D thr K Q).eval oracle =
      PMF.map (fun x => (Option.join x.1, x.2))
        (((reconstructSub c hc D thr K).truncate Q).eval oracle) := by
  unfold reconstructAttempt
  exact RandFreeM.eval_map oracle Option.join _

/-- Support output of `reconstruct` comes from a `some E` outcome of `reconstructAttempt`. -/
public theorem reconstruct_support_mem_attempt {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (c : Finset V) (hc : c.Nonempty) (D : ℕ) (thr K : ℝ) (Q : ℕ)
    (hsucc : ∃ E q, (some E, q) ∈
      ((reconstructAttempt c hc D thr K Q).eval G.compositeOracle).support)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (E, q) ∈ (reconstruct G c hc D thr K Q hsucc).support) :
    ∃ q', (some E, q') ∈ ((reconstructAttempt c hc D thr K Q).eval G.compositeOracle).support :=
  retryDist_support_output _ hsucc hmem

/-- Expected query upper bound for `reconstruct` via Wald's identity (`retryDist`). -/
public theorem pmfExpectedQueries_reconstruct_le {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (c : Finset V) (hc : c.Nonempty) (D : ℕ) (thr K : ℝ) (Q : ℕ)
    (hsucc : ∃ E q, (some E, q) ∈
      ((reconstructAttempt c hc D thr K Q).eval G.compositeOracle).support) :
    pmfExpectedQueries (reconstruct G c hc D thr K Q hsucc) ≤
      (Q : ℝ≥0∞) /
        ((reconstructAttempt c hc D thr K Q).eval G.compositeOracle).toOuterMeasure
          {x | x.1.isSome} := by
  unfold reconstruct
  refine pmfExpectedQueries_retryDist_le _ hsucc fun x hx => ?_
  rw [eval_reconstructAttempt, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨o, q⟩, ho, heq⟩ := hx
  have hle : q ≤ Q := RandFreeM.truncate_queries_le G.compositeOracle Q _ ho
  cases heq
  exact_mod_cast hle

/-- Characterization of `isSmallComponent`. -/
public theorem isSmallComponent_iff (n compCard : ℕ) :
    isSmallComponent n compCard ↔ (compCard : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by rfl

/-- Base case of `lblrInnerLoop` on an empty component list. -/
public theorem lblrInnerLoop_nil {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (thr K : ℝ) (budgetFn : ℕ → ℕ)
    (hne : ∀ c ∈ ([] : List (Finset V)), c.Nonempty)
    (hsucc : ∀ c (hc : c ∈ ([] : List (Finset V))), ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c (hne c hc) D thr K (budgetFn c.card)).eval
          G.compositeOracle).support) :
    lblrInnerLoop G D thr K budgetFn [] hne hsucc = PMF.pure (emptyEdgeMap, 0) := by
  simp [lblrInnerLoop]

/-- Step equation of `lblrInnerLoop` on `c :: rest` when `c` is small. -/
public theorem lblrInnerLoop_cons_small {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (thr K : ℝ) (budgetFn : ℕ → ℕ)
    (c : Finset V) (rest : List (Finset V))
    (hne : ∀ c' ∈ c :: rest, c'.Nonempty)
    (hsucc : ∀ c' (hc' : c' ∈ c :: rest), ¬ isSmallComponent (Fintype.card V) c'.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c' (hne c' hc') D thr K (budgetFn c'.card)).eval
          G.compositeOracle).support)
    (hsm : isSmallComponent (Fintype.card V) c.card) :
    lblrInnerLoop G D thr K budgetFn (c :: rest) hne hsucc =
      ((RandFreeM.ofFreeM (exhaustiveQuery c thr)).eval G.compositeOracle).bind fun x =>
        (lblrInnerLoop G D thr K budgetFn rest
          (fun c' hc' => hne c' (List.mem_cons_of_mem c hc'))
          (fun c' hc' hlg => hsucc c' (List.mem_cons_of_mem c hc') hlg)).map fun y =>
            (mergeEdgeMap x.1 y.1, x.2 + y.2) := by
  classical
  conv_lhs => unfold lblrInnerLoop
  simp [hsm]

/-- Step equation of `lblrInnerLoop` on `c :: rest` when `c` is large. -/
public theorem lblrInnerLoop_cons_large {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (thr K : ℝ) (budgetFn : ℕ → ℕ)
    (c : Finset V) (rest : List (Finset V))
    (hne : ∀ c' ∈ c :: rest, c'.Nonempty)
    (hsucc : ∀ c' (hc' : c' ∈ c :: rest), ¬ isSmallComponent (Fintype.card V) c'.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c' (hne c' hc') D thr K (budgetFn c'.card)).eval
          G.compositeOracle).support)
    (hlg : ¬ isSmallComponent (Fintype.card V) c.card) :
    lblrInnerLoop G D thr K budgetFn (c :: rest) hne hsucc =
      (reconstruct G c (hne c (List.mem_cons_self ..)) D thr K (budgetFn c.card)
        (hsucc c (List.mem_cons_self ..) hlg)).bind fun x =>
        (lblrInnerLoop G D thr K budgetFn rest
          (fun c' hc' => hne c' (List.mem_cons_of_mem c hc'))
          (fun c' hc' hlg' => hsucc c' (List.mem_cons_of_mem c hc') hlg')).map fun y =>
            (mergeEdgeMap x.1 y.1, x.2 + y.2) := by
  classical
  conv_lhs => unfold lblrInnerLoop
  simp [hlg]

/-- Decomposition of one outer iteration `lblrIteration`. -/
public theorem lblrIteration_eq {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D j : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ)
    (hsucc : ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval
        G.compositeOracle),
      ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
          D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support) :
    lblrIteration G D j K budgetFn hsucc =
      (lblrInnerLoop G D ((2 : ℝ) ^ j) K budgetFn
        ((findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle)
        (findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 hsucc).map fun x =>
          (x.1,
            by
              classical
              exact decide (∀ c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval
                G.compositeOracle, isSmallComponent (Fintype.card V) c.card),
            (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).countQueries G.compositeOracle +
              x.2) := by
  classical
  unfold lblrIteration
  rfl

/-- Base case of `lblrLoop` when `remaining = 0`. -/
public theorem lblrLoop_zero {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ) (jStart : ℕ)
    (hsucc : ∀ j, jStart ≤ j → j < jStart + 0 →
      ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
        ¬ isSmallComponent (Fintype.card V) c.card →
        ∃ E q, (some E, q) ∈
          ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
            D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support) :
    lblrLoop G D K budgetFn jStart 0 hsucc = PMF.pure (emptyEdgeMap, 0) := by rfl

/-- Step equation of `lblrLoop` when `remaining = r + 1`. -/
public theorem lblrLoop_succ {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ) (jStart r : ℕ)
    (hsucc : ∀ j, jStart ≤ j → j < jStart + (r + 1) →
      ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
        ¬ isSmallComponent (Fintype.card V) c.card →
        ∃ E q, (some E, q) ∈
          ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
            D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support) :
    lblrLoop G D K budgetFn jStart (r + 1) hsucc =
      (lblrIteration G D jStart K budgetFn (hsucc jStart le_rfl (by omega))).bind fun x =>
        if x.2.1 then
          PMF.pure (x.1, x.2.2)
        else
          (lblrLoop G D K budgetFn (jStart + 1) r (fun j hj1 hj2 =>
            hsucc j (by omega) (by omega))).map fun y =>
              (mergeEdgeMap x.1 y.1, x.2.2 + y.2) := by rfl

/-- Expansion of `lblr` as `lblrLoop` starting from `j = 0`. -/
public theorem lblr_eq_loop {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ)
    (hsucc : ∀ j ≤ ⌊Real.logb 2 G.maxWeight⌋₊,
      ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
        ¬ isSmallComponent (Fintype.card V) c.card →
        ∃ E q, (some E, q) ∈
          ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
            D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support) :
    lblr G D K budgetFn hsucc =
      lblrLoop G D K budgetFn 0 (⌊Real.logb 2 G.maxWeight⌋₊ + 1) (fun j _ hj =>
        hsucc j (Nat.lt_succ_iff.mp (by simpa using hj))) := by rfl

/-- Explicit geometric-sum formula for `ntBallBound`. -/
public theorem ntBallBound_eq_sum (D : ℕ) (Wmax : ℝ) :
    ntBallBound D Wmax = ∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), D ^ i := by rfl

/-- Evaluation and soundness of `ntrsCells`: returns a sound sub-edge map covering every edge of
`G` whose endpoints lie in the computed no-threshold cell of some center `a ∈ out.centers`. -/
public theorem eval_ntrsCells_spec {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (Wmax : ℝ) (out : EstimatedCentersOutput V) :
    let E := (ntrsCells Wmax out).eval G.noThresholdOracle
    let cellOf : V → Finset V := fun a =>
      let Ba := Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
      let tbl := (queryDistFromSet NoThresholdQuery.dist Ba Finset.univ).eval G.noThresholdOracle
      Ba ∪ Ba.biUnion (fun b => Finset.univ.filter (fun v => tbl b v < out.distSet v))
    IsSubEdgeMap G E ∧
      ∀ a ∈ out.centers, ∀ u ∈ cellOf a, ∀ v ∈ cellOf a, G.graph.Adj u v →
        E s(u, v) = G.weight s(u, v) := by
  classical
  unfold ntrsCells
  let cellOf : V → Finset V := fun a =>
    let Ba := Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
    let tbl := (queryDistFromSet NoThresholdQuery.dist Ba Finset.univ).eval G.noThresholdOracle
    Ba ∪ Ba.biUnion (fun b => Finset.univ.filter (fun v => tbl b v < out.distSet v))
  let stepFn : (Sym2 V → ℝ) → V → Sym2 V → ℝ :=
    fun acc a => mergeEdgeMap acc ((exhaustiveQueryNT (cellOf a)).eval G.noThresholdOracle)
  have hstep : ∀ (acc : Sym2 V → ℝ) (a : V),
      (do
        let Ba : Finset V :=
          Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
        let tbl ← queryDistFromSet NoThresholdQuery.dist Ba Finset.univ
        let Da : Finset V :=
          Ba ∪ Ba.biUnion (fun b => Finset.univ.filter (fun v => tbl b v < out.distSet v))
        let Ea ← exhaustiveQueryNT Da
        pure (mergeEdgeMap acc Ea)).eval G.noThresholdOracle = stepFn acc a := by
    intro acc a
    simp only [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
    rfl
  rw [Cslib.FreeM.eval_foldlM G.noThresholdOracle _ stepFn hstep]
  have hfold : ∀ (l : List V) (acc : Sym2 V → ℝ),
      IsSubEdgeMap G acc →
        IsSubEdgeMap G (l.foldl stepFn acc) ∧
        (∀ u v, acc s(u, v) = G.weight s(u, v) →
          l.foldl stepFn acc s(u, v) = G.weight s(u, v)) ∧
        (∀ a ∈ l, ∀ u ∈ cellOf a, ∀ v ∈ cellOf a, G.graph.Adj u v →
          l.foldl stepFn acc s(u, v) = G.weight s(u, v)) := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      exact ⟨hacc, fun _ _ h => h, fun _ ha => absurd ha List.not_mem_nil⟩
    | cons hd tl ih =>
      intro acc hacc
      obtain ⟨hEa_sub, hEa_cov⟩ := eval_exhaustiveQueryNT G (cellOf hd)
      have hacc' : IsSubEdgeMap G (stepFn acc hd) := isSubEdgeMap_merge hacc hEa_sub
      obtain ⟨hsub, hpres, htl⟩ := ih (stepFn acc hd) hacc'
      refine ⟨hsub, fun u v huv => hpres u v (mergeEdgeMap_eq_weight_of_left hEa_sub huv), ?_⟩
      intro a ha u hu v hv hadj
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hpres u v (mergeEdgeMap_eq_weight_of_right hacc (hEa_cov u hu v hv hadj))
      · exact htl a hmem u hu v hv hadj
  obtain ⟨hsub, -, hcov⟩ := hfold (out.centers.sort (· ≤ ·)) emptyEdgeMap (isSubEdgeMap_empty G)
  exact ⟨hsub, fun a ha => hcov a ((Finset.mem_sort (· ≤ ·)).mpr ha)⟩

/-- Query-count bound for `ntrsCells`. -/
public theorem countQueries_ntrsCells_le {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (Wmax : ℝ) (out : EstimatedCentersOutput V) {M : ℕ}
    (hM : ∀ a ∈ out.centers,
      let Ba := Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
      let tbl := (queryDistFromSet NoThresholdQuery.dist Ba Finset.univ).eval G.noThresholdOracle
      let Da := Ba ∪ Ba.biUnion (fun b => Finset.univ.filter (fun v => tbl b v < out.distSet v))
      Ba.card * Fintype.card V + Da.card * Da.card ≤ M) :
    (ntrsCells Wmax out).countQueries G.noThresholdOracle ≤ out.centers.card * M := by
  classical
  unfold ntrsCells
  have hfold : ∀ (l : List V) (acc : Sym2 V → ℝ),
      (∀ a ∈ l, a ∈ out.centers) →
      (l.foldlM (fun acc a => do
        let Ba : Finset V :=
          Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
        let tbl ← queryDistFromSet NoThresholdQuery.dist Ba Finset.univ
        let Da : Finset V :=
          Ba ∪ Ba.biUnion (fun b => Finset.univ.filter (fun v => tbl b v < out.distSet v))
        let Ea ← exhaustiveQueryNT Da
        pure (mergeEdgeMap acc Ea)) acc).countQueries G.noThresholdOracle ≤ l.length * M := by
    intro l
    induction l with
    | nil =>
      intro acc _
      simp [Cslib.FreeM.countQueries_pure]
    | cons a tl ih =>
      intro acc hl
      simp only [List.foldlM_cons, List.length_cons]
      rw [Cslib.FreeM.countQueries_bind]
      have hstep_cost :
          (do
            let Ba : Finset V :=
              Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
            let tbl ← queryDistFromSet NoThresholdQuery.dist Ba Finset.univ
            let Da : Finset V :=
              Ba ∪ Ba.biUnion (fun b => Finset.univ.filter (fun v => tbl b v < out.distSet v))
            let Ea ← exhaustiveQueryNT Da
            pure (mergeEdgeMap acc Ea)).countQueries G.noThresholdOracle ≤ M := by
        simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
          countQueries_queryDistFromSet, countQueries_exhaustiveQueryNT, Finset.card_univ, add_zero]
        exact hM a (hl a (List.mem_cons_self ..))
      calc _ ≤ M + tl.length * M :=
          Nat.add_le_add hstep_cost (ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx)))
        _ = (tl.length + 1) * M := by ring
  simpa [Finset.length_sort] using
    hfold (out.centers.sort (· ≤ ·)) emptyEdgeMap (fun a ha => (Finset.mem_sort (· ≤ ·)).mp ha)

/-- Evaluation decomposition of `ntrs`. -/
public theorem eval_ntrs {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (oracle : {ι : Type} → NoThresholdQuery V ι → ι) (D : ℕ) (Wmax K : ℝ) :
    (ntrs (V := V) D Wmax K).eval oracle =
      ((estimatedCenters NoThresholdQuery.dist Finset.univ Finset.univ_nonempty
          (Real.sqrt ((ntBallBound D Wmax : ℝ) * (Fintype.card V : ℝ))) K).eval oracle).bind
        fun x =>
          match x.1 with
          | none => PMF.pure (none, x.2)
          | some out =>
              PMF.pure (some ((ntrsCells Wmax out).eval oracle),
                x.2 + (ntrsCells Wmax out).countQueries oracle) := by
  unfold ntrs
  rw [RandFreeM.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  cases x.1 with
  | none =>
    simp [RandFreeM.eval_pure]
  | some out =>
    simp [RandFreeM.eval_map, RandFreeM.eval_ofFreeM]

/-- Evaluation decomposition of `ntrAttempt`. -/
public theorem eval_ntrAttempt {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (oracle : {ι : Type} → NoThresholdQuery V ι → ι) (D : ℕ) (Wmax K : ℝ) (Q : ℕ) :
    (ntrAttempt (V := V) D Wmax K Q).eval oracle =
      PMF.map (fun x => (Option.join x.1, x.2))
        (((ntrs (V := V) D Wmax K).truncate Q).eval oracle) := by
  unfold ntrAttempt
  exact RandFreeM.eval_map oracle Option.join _

/-- Support output of `ntr` comes from a `some E` outcome of `ntrAttempt`. -/
public theorem ntr_support_mem_attempt {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : WeightedSimpleGraph V) (D : ℕ) (Wmax K : ℝ) (Q : ℕ)
    (hsucc : ∃ E q, (some E, q) ∈
      ((ntrAttempt (V := V) D Wmax K Q).eval G.noThresholdOracle).support)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (E, q) ∈ (ntr G D Wmax K Q hsucc).support) :
    ∃ q', (some E, q') ∈ ((ntrAttempt (V := V) D Wmax K Q).eval G.noThresholdOracle).support :=
  retryDist_support_output _ hsucc hmem

/-- Expected query upper bound for `ntr` via Wald's identity (`retryDist`). -/
public theorem pmfExpectedQueries_ntr_le {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : WeightedSimpleGraph V) (D : ℕ) (Wmax K : ℝ) (Q : ℕ)
    (hsucc : ∃ E q, (some E, q) ∈
      ((ntrAttempt (V := V) D Wmax K Q).eval G.noThresholdOracle).support) :
    pmfExpectedQueries (ntr G D Wmax K Q hsucc) ≤
      (Q : ℝ≥0∞) /
        ((ntrAttempt (V := V) D Wmax K Q).eval G.noThresholdOracle).toOuterMeasure
          {x | x.1.isSome} := by
  unfold ntr
  refine pmfExpectedQueries_retryDist_le _ hsucc fun x hx => ?_
  rw [eval_ntrAttempt, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨o, q⟩, ho, heq⟩ := hx
  have hle : q ≤ Q := RandFreeM.truncate_queries_le G.noThresholdOracle Q _ ho
  cases heq
  exact_mod_cast hle

end Papers.arxiv_2511_14882
