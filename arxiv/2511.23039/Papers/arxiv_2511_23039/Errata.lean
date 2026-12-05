module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Tenenbaum, "On measure estimates
   arising from Hausdorff distance convergence", arXiv:2511.23039 (v1),
   https://arxiv.org/abs/2511.23039. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23039.Fattening

/-!
# Source Counterexamples for Set-Fattening Inclusion Claims

Formal counterexamples on `ℝ` and on an explicit complete ultrametric space `UltrametricCounterPt`
documenting boundary assumptions in Sections 1 and 2 of Lior Tenenbaum, *"On measure estimates
arising from Hausdorff distance convergence"* (`HausMeasSub1.tex`, `arXiv:2511.23039v1`), under
standard Lean axioms.

## Main declarations

- Real-line non-closed counterexample: `line114_real_nonclosed_counterexample`.
- Complete ultrametric space: `UltrametricCounterPt`, `ultrametricWeight`,
  `instMetricSpaceUltrametricCounterPt`, `instCompleteSpaceUltrametricCounterPt`,
  `counterClosedSet`, `isClosed_counterClosedSet`, `counterClosedSet_nonempty`,
  `isBounded_univ_ultrametricCounterPt`, `hausdorffDist_counterClosedSet_univ`,
  `limitPt_notMem_fattening_counterClosedSet`.
- Complete closed-set counterexamples: `line114_complete_closed_counterexample`,
  `lemma2_2b_complete_closed_counterexample`.

## Source correspondence

`HausMeasSub1.tex` (`arXiv:2511.23039v1`): Section 1, line 114 (exact-radius inclusions
`A ⊆ B^{(δ)}` and `B ⊆ A^{(δ)}` at `δ = d_H(A, B)`); Section 2, Lemma 2.2(b) (line 218,
pointwise indicator convergence of `A_n^{(η_n)}`). See `README.md` (`## Formalization Notes`) for
detailed mathematical discussion and the amended positive theorems in `Fattening.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2511_23039

open Filter Metric Set
open scoped Topology

/-! ### Real-Line Counterexample When One Set Is Not Closed -/

section RealLineCounterexample

private lemma infDist_two_Ioo_zero_one :
    Metric.infDist (2 : ℝ) (Set.Ioo 0 1) = 1 := by
  have hBne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  refine le_antisymm ?_ ((Metric.le_infDist hBne).mpr fun b hb ↦ ?_)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hb_mem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)], by linarith⟩
    have hdist : dist (2 : ℝ) (1 - δ) = 1 + δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    calc Metric.infDist (2 : ℝ) (Set.Ioo 0 1)
        ≤ dist (2 : ℝ) (1 - δ) := Metric.infDist_le_dist_of_mem hb_mem
      _ = 1 + δ := hdist
      _ ≤ 1 + ε / 2 := add_le_add_right (min_le_right _ _) _
      _ < 1 + ε := by linarith
  · rw [Real.dist_eq, abs_of_pos (by linarith [hb.2])]
    linarith [hb.2]

private lemma hausdorffDist_pair_Ioo_zero_one :
    Metric.hausdorffDist ({0, 2} : Set ℝ) (Set.Ioo 0 1) = 1 := by
  have hAne : ({0, 2} : Set ℝ).Nonempty := ⟨0, Or.inl rfl⟩
  have hBne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  have hAbd : Bornology.IsBounded ({0, 2} : Set ℝ) :=
    ((Set.finite_singleton (2 : ℝ)).insert 0).isBounded
  have hBbd : Bornology.IsBounded (Set.Ioo (0 : ℝ) 1) := Metric.isBounded_Ioo 0 1
  have hfin : Metric.hausdorffEDist ({0, 2} : Set ℝ) (Set.Ioo 0 1) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbd hBbd
  refine le_antisymm (Metric.hausdorffDist_le_of_infDist zero_le_one ?_ ?_) ?_
  · rintro a (rfl | rfl)
    · calc Metric.infDist (0 : ℝ) (Set.Ioo 0 1)
          ≤ dist (0 : ℝ) (1 / 2) := Metric.infDist_le_dist_of_mem (by norm_num)
        _ ≤ 1 := by rw [Real.dist_eq]; norm_num
    · exact infDist_two_Ioo_zero_one.le
  · intro b hb
    calc Metric.infDist b ({0, 2} : Set ℝ)
        ≤ dist b 0 := Metric.infDist_le_dist_of_mem (Or.inl rfl)
      _ ≤ 1 := by rw [Real.dist_eq, sub_zero, abs_of_pos hb.1]; exact hb.2.le
  · calc (1 : ℝ)
        = Metric.infDist (2 : ℝ) (Set.Ioo 0 1) := infDist_two_Ioo_zero_one.symm
      _ ≤ Metric.hausdorffDist ({0, 2} : Set ℝ) (Set.Ioo 0 1) :=
        Metric.infDist_le_hausdorffDist_of_mem (Or.inr rfl) hfin

/-- On `ℝ`, the closed bounded nonempty set `A = {0, 2}` and the bounded nonempty (non-closed)
set `B = (0, 1)` satisfy `d_H(A, B) = 1 > 0`, yet `A ⊈ B^{(1)}` because `2 ∉ B^{(1)}`. -/
theorem line114_real_nonclosed_counterexample :
    let A : Set ℝ := {0, 2}
    let B : Set ℝ := Set.Ioo 0 1
    IsClosed A ∧ A.Nonempty ∧ Bornology.IsBounded A ∧
      B.Nonempty ∧ Bornology.IsBounded B ∧
      Metric.hausdorffDist A B = 1 ∧ 0 < Metric.hausdorffDist A B ∧
      ¬ A ⊆ fattening (Metric.hausdorffDist A B) B := by
  refine ⟨((Set.finite_singleton (2 : ℝ)).insert 0).isClosed, ⟨0, Or.inl rfl⟩,
    ((Set.finite_singleton (2 : ℝ)).insert 0).isBounded, ⟨1 / 2, by norm_num⟩,
    Metric.isBounded_Ioo 0 1, hausdorffDist_pair_Ioo_zero_one, ?_, ?_⟩
  · rw [hausdorffDist_pair_Ioo_zero_one]; norm_num
  · intro hsub
    have hmem : (2 : ℝ) ∈ fattening (Metric.hausdorffDist ({0, 2} : Set ℝ) (Set.Ioo 0 1))
        (Set.Ioo 0 1) := hsub (Or.inr rfl)
    rw [hausdorffDist_pair_Ioo_zero_one, mem_fattening_iff] at hmem
    obtain ⟨b, hb, hdb⟩ := hmem
    rw [Real.dist_eq, abs_of_pos (by linarith [hb.2])] at hdb
    linarith [hb.2]

end RealLineCounterexample

/-! ### Complete Ultrametric Counterexample Space -/

section UltrametricCounterSpace

/-- Points of the complete ultrametric counterexample space: a limit point `limitPt` together
with points `point n k` indexed by `n, k : ℕ`. -/
inductive UltrametricCounterPt : Type
  | limitPt : UltrametricCounterPt
  | point (n k : ℕ) : UltrametricCounterPt
  deriving DecidableEq

/-- Nonnegative weight assigned to each point of `UltrametricCounterPt`. -/
noncomputable def ultrametricWeight : UltrametricCounterPt → ℝ
  | .limitPt => 0
  | .point n k => ((1 : ℝ) / (n + 1 : ℝ)) * (1 + (1 / 2 : ℝ) ^ k)

/-- Weight of `UltrametricCounterPt.limitPt` is `0`. -/
@[simp]
theorem ultrametricWeight_limitPt : ultrametricWeight .limitPt = 0 := rfl

/-- Weight formula for `UltrametricCounterPt.point n k`. -/
@[simp]
theorem ultrametricWeight_point (n k : ℕ) :
    ultrametricWeight (.point n k) = ((1 : ℝ) / (n + 1 : ℝ)) * (1 + (1 / 2 : ℝ) ^ k) := rfl

/-- Every point of `UltrametricCounterPt` has nonnegative weight. -/
theorem ultrametricWeight_nonneg (u : UltrametricCounterPt) : 0 ≤ ultrametricWeight u := by
  cases u with
  | limitPt => simp
  | point n k => rw [ultrametricWeight_point]; positivity

/-- Every point of `UltrametricCounterPt` distinct from `limitPt` has strictly positive weight. -/
theorem ultrametricWeight_pos_of_ne_limitPt {u : UltrametricCounterPt} (hu : u ≠ .limitPt) :
    0 < ultrametricWeight u := by
  cases u with
  | limitPt => exact absurd rfl hu
  | point n k => rw [ultrametricWeight_point]; positivity

/-- Every point of `UltrametricCounterPt` has weight at most `2`. -/
theorem ultrametricWeight_le_two (u : UltrametricCounterPt) : ultrametricWeight u ≤ 2 := by
  cases u with
  | limitPt => norm_num
  | point n k =>
    have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
    have h2 : (1 : ℝ) + (1 / 2 : ℝ) ^ k ≤ 2 := by
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]
    rw [ultrametricWeight_point]
    nlinarith [show (0 : ℝ) ≤ 1 / (n + 1 : ℝ) by positivity]

private lemma ultrametric_ite_nonneg (u v : UltrametricCounterPt) :
    0 ≤ if u = v then 0 else max (ultrametricWeight u) (ultrametricWeight v) := by
  split_ifs
  · exact le_rfl
  · exact le_max_of_le_left (ultrametricWeight_nonneg u)

/-- Ultrametric space structure on `UltrametricCounterPt`. -/
noncomputable instance instMetricSpaceUltrametricCounterPt : MetricSpace UltrametricCounterPt where
  dist u v := if u = v then 0 else max (ultrametricWeight u) (ultrametricWeight v)
  dist_self u := by simp
  dist_comm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h, max_comm]
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw; simp only [↓reduceIte]
      exact add_nonneg (ultrametric_ite_nonneg u v) (ultrametric_ite_nonneg v u)
    · by_cases huv : u = v
      · subst huv; simp [huw]
      · by_cases hvw : v = w
        · subst hvw; simp [huw]
        · simp only [huw, huv, hvw, ↓reduceIte]
          have hu : ultrametricWeight u ≤
              max (ultrametricWeight u) (ultrametricWeight v) := le_max_left _ _
          have hw : ultrametricWeight w ≤
              max (ultrametricWeight v) (ultrametricWeight w) := le_max_right _ _
          have hv1 : 0 ≤ max (ultrametricWeight u) (ultrametricWeight v) :=
            le_max_of_le_left (ultrametricWeight_nonneg u)
          have hv2 : 0 ≤ max (ultrametricWeight v) (ultrametricWeight w) :=
            le_max_of_le_left (ultrametricWeight_nonneg v)
          exact max_le (hu.trans (le_add_of_nonneg_right hv2))
            (hw.trans (le_add_of_nonneg_left hv1))
  eq_of_dist_eq_zero {u v} h := by
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)] at h
    cases u with
    | limitPt =>
      have hv : v ≠ .limitPt := Ne.symm hne
      linarith [ultrametricWeight_pos_of_ne_limitPt hv,
        le_max_right (ultrametricWeight .limitPt) (ultrametricWeight v)]
    | point n k =>
      have hpt : UltrametricCounterPt.point n k ≠ .limitPt := by simp
      linarith [ultrametricWeight_pos_of_ne_limitPt hpt,
        le_max_left (ultrametricWeight (.point n k)) (ultrametricWeight v)]

/-- Definitional formula for `dist` on `UltrametricCounterPt`. -/
theorem dist_ultrametricCounterPt_def (u v : UltrametricCounterPt) :
    dist u v = if u = v then 0 else max (ultrametricWeight u) (ultrametricWeight v) := rfl

/-- Distance from any point `u` to `limitPt` equals `ultrametricWeight u`. -/
@[simp]
theorem dist_ultrametricCounterPt_limitPt_right (u : UltrametricCounterPt) :
    dist u .limitPt = ultrametricWeight u := by
  rw [dist_ultrametricCounterPt_def]
  split_ifs with h
  · subst h; simp
  · rw [ultrametricWeight_limitPt, max_eq_left (ultrametricWeight_nonneg u)]

/-- Distance from `limitPt` to any point `u` equals `ultrametricWeight u`. -/
@[simp]
theorem dist_ultrametricCounterPt_limitPt_left (u : UltrametricCounterPt) :
    dist .limitPt u = ultrametricWeight u := by
  rw [dist_comm, dist_ultrametricCounterPt_limitPt_right]

/-- Every pair of points in `UltrametricCounterPt` has distance at most `2`. -/
theorem dist_ultrametricCounterPt_le_two (u v : UltrametricCounterPt) : dist u v ≤ 2 := by
  rw [dist_ultrametricCounterPt_def]
  split_ifs
  · norm_num
  · exact max_le (ultrametricWeight_le_two u) (ultrametricWeight_le_two v)

/-- `UltrametricCounterPt` is a complete metric space. -/
noncomputable instance instCompleteSpaceUltrametricCounterPt :
    CompleteSpace UltrametricCounterPt := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  by_cases hzero : ∀ ε > 0, ∀ᶠ n in atTop, ultrametricWeight (f n) < ε
  · refine ⟨.limitPt, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero ε hε)
    exact ⟨N, fun n hn ↦ by simpa using hN n hn⟩
  · push Not at hzero
    obtain ⟨c, hc_pos, hfreq⟩ := hzero
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf c hc_pos
    obtain ⟨m, hmN, hcm⟩ := Filter.frequently_atTop.mp hfreq N
    refine ⟨f m, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)⟩
    by_contra hne
    have hdist : dist (f m) (f n) < c := hN m hmN n hn
    have hle : c ≤ dist (f m) (f n) := by
      rw [dist_ultrametricCounterPt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact hcm.trans (le_max_left _ _)
    linarith

end UltrametricCounterSpace

/-! ### Closed-Set Counterexamples in `UltrametricCounterPt` -/

section CompleteClosedCounterexamples

/-- Closed bounded nonempty subset `{x | 1 / (n + 1) < ultrametricWeight x}` of
`UltrametricCounterPt`. -/
def counterClosedSet (n : ℕ) : Set UltrametricCounterPt :=
  {x | (1 : ℝ) / (n + 1 : ℝ) < ultrametricWeight x}

/-- Definitional unfolding of `counterClosedSet`. -/
theorem counterClosedSet_def (n : ℕ) :
    counterClosedSet n = {x | (1 : ℝ) / (n + 1 : ℝ) < ultrametricWeight x} := rfl

/-- Membership characterization for `counterClosedSet`. -/
@[simp, grind =]
theorem mem_counterClosedSet_iff {n : ℕ} {x : UltrametricCounterPt} :
    x ∈ counterClosedSet n ↔ (1 : ℝ) / (n + 1 : ℝ) < ultrametricWeight x := Iff.rfl

/-- `counterClosedSet n` is closed in `UltrametricCounterPt` for every `n`. -/
theorem isClosed_counterClosedSet (n : ℕ) : IsClosed (counterClosedSet n) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  simp only [Set.mem_compl_iff, mem_counterClosedSet_iff, not_lt] at hy
  by_cases hlim : y = .limitPt
  · subst hlim
    refine ⟨1 / (n + 1 : ℝ), by positivity, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, dist_ultrametricCounterPt_limitPt_right] at hz
    simp only [Set.mem_compl_iff, mem_counterClosedSet_iff, not_lt]
    exact hz.le
  · refine ⟨ultrametricWeight y, ultrametricWeight_pos_of_ne_limitPt hlim, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball] at hz
    have hyz : z = y := by
      by_contra hne
      rw [dist_comm, dist_ultrametricCounterPt_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)] at hz
      linarith [le_max_left (ultrametricWeight y) (ultrametricWeight z)]
    subst hyz
    simpa [Set.mem_compl_iff, mem_counterClosedSet_iff, not_lt] using hy

/-- `counterClosedSet n` is nonempty for every `n`. -/
theorem counterClosedSet_nonempty (n : ℕ) : (counterClosedSet n).Nonempty := by
  refine ⟨.point n 0, ?_⟩
  rw [mem_counterClosedSet_iff, ultrametricWeight_point]
  have h1 : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  linarith

/-- The entire space `UltrametricCounterPt` is bounded. -/
theorem isBounded_univ_ultrametricCounterPt :
    Bornology.IsBounded (Set.univ : Set UltrametricCounterPt) :=
  Metric.isBounded_iff.mpr ⟨2, fun x _ y _ ↦ dist_ultrametricCounterPt_le_two x y⟩

/-- Exact Hausdorff distance between `counterClosedSet n` and `Set.univ` in
`UltrametricCounterPt`. -/
theorem hausdorffDist_counterClosedSet_univ (n : ℕ) :
    Metric.hausdorffDist (counterClosedSet n) Set.univ = (1 : ℝ) / (n + 1 : ℝ) := by
  have hAne := counterClosedSet_nonempty n
  have hUne : (Set.univ : Set UltrametricCounterPt).Nonempty := ⟨.limitPt, Set.mem_univ _⟩
  have hAbd : Bornology.IsBounded (counterClosedSet n) :=
    isBounded_univ_ultrametricCounterPt.subset (Set.subset_univ _)
  have hfin : Metric.hausdorffEDist Set.univ (counterClosedSet n) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hUne hAne
      isBounded_univ_ultrametricCounterPt hAbd
  refine le_antisymm (Metric.hausdorffDist_le_of_infDist (by positivity) ?_ ?_) ?_
  · intro a _
    rw [Metric.infDist_zero_of_mem (Set.mem_univ a)]
    positivity
  · intro y _
    by_cases hy : y ∈ counterClosedSet n
    · rw [Metric.infDist_zero_of_mem hy]
      positivity
    · rw [mem_counterClosedSet_iff, not_lt] at hy
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      let x : UltrametricCounterPt := .point n k
      have hx_mem : x ∈ counterClosedSet n := by
        rw [mem_counterClosedSet_iff, ultrametricWeight_point]
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        nlinarith
      have hne : y ≠ x := fun h ↦ by
        rw [← h] at hx_mem
        linarith [mem_counterClosedSet_iff.mp hx_mem]
      have hdist :
          dist y x = (1 : ℝ) / (n + 1 : ℝ) + ((1 : ℝ) / (n + 1 : ℝ)) * (1 / 2 : ℝ) ^ k := by
        rw [dist_ultrametricCounterPt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ultrametricWeight_point]
        have hlt : ultrametricWeight y < ((1 : ℝ) / (n + 1 : ℝ)) * (1 + (1 / 2 : ℝ) ^ k) := by
          have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
          have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
          nlinarith
        rw [max_eq_right hlt.le]
        ring
      have hinv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
      have hterm : ((1 : ℝ) / (n + 1 : ℝ)) * (1 / 2 : ℝ) ^ k < ε := by
        calc ((1 : ℝ) / (n + 1 : ℝ)) * (1 / 2 : ℝ) ^ k
            ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hinv (by positivity)
          _ = (1 / 2 : ℝ) ^ k := one_mul _
          _ < ε := hk
      calc Metric.infDist y (counterClosedSet n)
          ≤ dist y x := Metric.infDist_le_dist_of_mem hx_mem
        _ < (1 : ℝ) / (n + 1 : ℝ) + ε := by linarith
  · have hinf : (1 : ℝ) / (n + 1 : ℝ) ≤ Metric.infDist .limitPt (counterClosedSet n) := by
      refine (Metric.le_infDist hAne).mpr fun x hx ↦ ?_
      rw [dist_ultrametricCounterPt_limitPt_left]
      exact (mem_counterClosedSet_iff.mp hx).le
    rw [Metric.hausdorffDist_comm]
    exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_univ _) hfin)

/-- For every `n`, `UltrametricCounterPt.limitPt` does not lie in the `d_H(counterClosedSet n,
Set.univ)`-fattening of `counterClosedSet n`. -/
theorem limitPt_notMem_fattening_counterClosedSet (n : ℕ) :
    UltrametricCounterPt.limitPt ∉
      fattening (Metric.hausdorffDist (counterClosedSet n) Set.univ) (counterClosedSet n) := by
  rw [hausdorffDist_counterClosedSet_univ, mem_fattening_iff]
  rintro ⟨a, ha, hdist⟩
  rw [dist_ultrametricCounterPt_limitPt_left] at hdist
  exact (mem_counterClosedSet_iff.mp ha).not_ge hdist

/-- In the complete metric space `UltrametricCounterPt`, `A = counterClosedSet 0` and
`B = Set.univ` are both closed, bounded, and nonempty with `d_H(A, B) = 1 > 0`, yet
`B ⊈ A^{(1)}`. -/
theorem line114_complete_closed_counterexample :
    let A : Set UltrametricCounterPt := counterClosedSet 0
    let B : Set UltrametricCounterPt := Set.univ
    IsClosed A ∧ A.Nonempty ∧ Bornology.IsBounded A ∧
      IsClosed B ∧ B.Nonempty ∧ Bornology.IsBounded B ∧
      Metric.hausdorffDist A B = 1 ∧ 0 < Metric.hausdorffDist A B ∧
      ¬ B ⊆ fattening (Metric.hausdorffDist A B) A := by
  refine ⟨isClosed_counterClosedSet 0, counterClosedSet_nonempty 0,
    isBounded_univ_ultrametricCounterPt.subset (Set.subset_univ _), isClosed_univ,
    ⟨.limitPt, Set.mem_univ _⟩, isBounded_univ_ultrametricCounterPt, ?_, ?_, ?_⟩
  · simpa using hausdorffDist_counterClosedSet_univ 0
  · simp [hausdorffDist_counterClosedSet_univ]
  · intro hsub
    exact limitPt_notMem_fattening_counterClosedSet 0 (hsub (Set.mem_univ _))

/-- In the complete metric space `UltrametricCounterPt`, the closed bounded nonempty sets
`A n = counterClosedSet n` converge in Hausdorff distance to the closed bounded nonempty set
`A_inf = Set.univ` with `δ n = d_H(A n, A_inf) = 1 / (n + 1) → 0`, yet at `η n = δ n` the
indicators of `fattening (δ n) (A n)` fail to converge at `UltrametricCounterPt.limitPt`. -/
theorem lemma2_2b_complete_closed_counterexample :
    let A : ℕ → Set UltrametricCounterPt := counterClosedSet
    let A_inf : Set UltrametricCounterPt := Set.univ
    let δ : ℕ → ℝ := fun n ↦ Metric.hausdorffDist (A n) A_inf
    let x₀ : UltrametricCounterPt := .limitPt
    (∀ n, IsClosed (A n) ∧ (A n).Nonempty ∧ Bornology.IsBounded (A n) ∧
        Metric.hausdorffEDist (A n) A_inf ≠ ⊤) ∧
      IsClosed A_inf ∧ A_inf.Nonempty ∧ Bornology.IsBounded A_inf ∧
      (∀ n, δ n = 1 / (n + 1 : ℝ)) ∧
      Tendsto δ atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ (fattening (δ n) (A n)).indicator (1 : UltrametricCounterPt → ℝ) x₀)
        atTop (𝓝 (A_inf.indicator (1 : UltrametricCounterPt → ℝ) x₀)) := by
  refine ⟨fun n ↦ ⟨isClosed_counterClosedSet n, counterClosedSet_nonempty n,
    isBounded_univ_ultrametricCounterPt.subset (Set.subset_univ _),
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (counterClosedSet_nonempty n)
      ⟨.limitPt, Set.mem_univ _⟩ (isBounded_univ_ultrametricCounterPt.subset (Set.subset_univ _))
      isBounded_univ_ultrametricCounterPt⟩,
    isClosed_univ, ⟨.limitPt, Set.mem_univ _⟩, isBounded_univ_ultrametricCounterPt,
    hausdorffDist_counterClosedSet_univ, ?_, ?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦
      (hausdorffDist_counterClosedSet_univ n).symm
  · intro h_tendsto
    have hzero : (fun n ↦ (fattening (Metric.hausdorffDist (counterClosedSet n) Set.univ)
        (counterClosedSet n)).indicator (1 : UltrametricCounterPt → ℝ) .limitPt) =
        fun _ ↦ (0 : ℝ) := funext fun n ↦
      Set.indicator_of_notMem (limitPt_notMem_fattening_counterClosedSet n) 1
    rw [hzero, Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply] at h_tendsto
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h_tendsto
    norm_num at h01

end CompleteClosedCounterexamples

end Papers.arxiv_2511_23039
