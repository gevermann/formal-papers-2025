module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthon, Joost-Pieter Katoen, Zihan
   Zhou, "A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games",
   arXiv:2506.06223, https://arxiv.org/abs/2506.06223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06223.MarkovChain
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# General Sink Reachability Lower Bound, Worst-Case Tightness, and Frontier Reduction (DFV)

This module formalizes Appendix A.1 ("A General Lemma") and the frontier-reduction machinery of
Appendix A.2 of Berthon, Katoen, and Zhou (`arXiv:2506.06223`).

## Main definitions

* `Papers.arxiv_2506_06223.mkPMFReal` and `mkMarkovChainReal`: construct a `PMF` or
  `Cslib.Probability.MarkovChain` from real-valued transition weights summing to `1`.
* `Papers.arxiv_2506_06223.sinkLowerBound`: the rational lower bound
  `((1 - s) * s ^ m * l) / (1 - (s + t) + k * s ^ (m + 1) + t * s ^ m - k * s ^ m)`
  with `t = 1 - α - s`.
* `Papers.arxiv_2506_06223.worstCaseMC`: the worst-case template Markov chain of Remark
  `fig:worst-case-mc`.
* `Papers.arxiv_2506_06223.redirectEdgeMC` and `redirectWinToStayLoseMC`: probability-mass
  redirection transformations used in Algorithm `DFV` and inside BSCCs.

## Main results

* `Papers.arxiv_2506_06223.lower_bound_sink_reachability`: Lemma `lm:lower_bound_general`
  ("Lower Bound of Sink Reachability").
* `Papers.arxiv_2506_06223.worst_case_mc_equality`: Remark `fig:worst-case-mc` ("Actual Worst
  Case") — exact equality in `lm:lower_bound_general` for arbitrary `m ≥ 1` (and `m = 5`).
* `Papers.arxiv_2506_06223.non_increasing_reachability`: Lemma `lm:decreasing_reachability`
  ("Non-Increasing Reachability") for each iteration of Algorithm `DFV`.
* `Papers.arxiv_2506_06223.dfv_reduce_frontier`: correctness and termination of repaired
  Algorithm `DFV` (allowing pivot `v_p ∈ V_T \ {v_f}` so that `V_T = V_F` is handled).
* `Papers.arxiv_2506_06223.remark_dfv_empty_nonfrontier_counterexample`: concrete `|V_T| = 2`
  counterexample to the literal remark (`rm:all_can_reach`) requiring `v_p ∈ V_T \ V_F`.

## References

* R. Berthon, J.-P. Katoen, and Z. Zhou, "A Direct Reduction from Stochastic Parity Games to
  Simple Stochastic Games", `arXiv:2506.06223`, Appendix A.1–A.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2506_06223

section RealPMFBuilder

/-- Construct a `PMF` on a finite type from nonnegative real weights summing to `1`. -/
noncomputable def mkPMFReal {W : Type*} [Fintype W] (f : W → ℝ)
    (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∑ w : W, f w = 1) : PMF W :=
  PMF.ofFintype (fun w => ENNReal.ofReal (f w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hf0 w), hf1, ENNReal.ofReal_one])

theorem mkPMFReal_toReal {W : Type*} [Fintype W] (f : W → ℝ)
    (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∑ w : W, f w = 1) (w : W) :
    (mkPMFReal f hf0 hf1 w).toReal = f w := by
  simp [mkPMFReal, ENNReal.toReal_ofReal (hf0 w)]

/-- Construct a `Cslib.Probability.MarkovChain` on a finite type from a row-stochastic real
transition table. -/
noncomputable def mkMarkovChainReal {W : Type*} [Fintype W] (f : W → W → ℝ)
    (hf0 : ∀ u v, 0 ≤ f u v) (hf1 : ∀ u, ∑ v : W, f u v = 1) :
    Cslib.Probability.MarkovChain W :=
  ⟨fun u => mkPMFReal (f u) (hf0 u) (hf1 u)⟩

theorem transProb_mkMarkovChainReal {W : Type*} [Fintype W] (f : W → W → ℝ)
    (hf0 : ∀ u v, 0 ≤ f u v) (hf1 : ∀ u, ∑ v : W, f u v = 1) (u v : W) :
    transProb (mkMarkovChainReal f hf0 hf1) u v = f u v := by
  rw [transProb_eq]
  exact mkPMFReal_toReal (f u) (hf0 u) (hf1 u) v

end RealPMFBuilder

section SinkLowerBoundFormula

/-- The closed-form sink reachability lower bound of Lemma `lm:lower_bound_general`:
`((1 - s) * s ^ m * l) / (1 - (s + t) + k * s ^ (m + 1) + t * s ^ m - k * s ^ m)`
where `t = 1 - α - s`. -/
noncomputable def sinkLowerBound (m : ℕ) (α s k l : ℝ) : ℝ :=
  let t := 1 - α - s
  ((1 - s) * s ^ m * l) / (1 - (s + t) + k * s ^ (m + 1) + t * s ^ m - k * s ^ m)

theorem sinkLowerBound_eq (m : ℕ) (α s k l : ℝ) :
    sinkLowerBound m α s k l =
      let t := 1 - α - s
      ((1 - s) * s ^ m * l) / (1 - (s + t) + k * s ^ (m + 1) + t * s ^ m - k * s ^ m) := by
  rfl

theorem sinkLowerBound_denom_eq (m : ℕ) (α s k : ℝ) :
    let t := 1 - α - s
    1 - (s + t) + k * s ^ (m + 1) + t * s ^ m - k * s ^ m =
      α * (1 - s ^ m) + (1 - s) * (1 - k) * s ^ m := by
  dsimp only
  ring

theorem sinkLowerBound_denom_pos (m : ℕ) {α s k : ℝ}
    (hα : 0 ≤ α) (hs0 : 0 < s) (hs1 : s < 1) (hk1 : k < 1) :
    let t := 1 - α - s
    0 < 1 - (s + t) + k * s ^ (m + 1) + t * s ^ m - k * s ^ m := by
  dsimp only
  rw [sinkLowerBound_denom_eq]
  have h1 : 0 ≤ α * (1 - s ^ m) :=
    mul_nonneg hα (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hs0) (le_of_lt hs1)))
  have h2 : 0 < (1 - s) * (1 - k) * s ^ m :=
    mul_pos (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hk1)) (pow_pos hs0 m)
  linarith

theorem sinkLowerBound_pos (m : ℕ) {α s k l : ℝ}
    (hα : 0 ≤ α) (hs0 : 0 < s) (hs1 : s < 1) (hk1 : k < 1) (hl0 : 0 < l) :
    0 < sinkLowerBound m α s k l := by
  unfold sinkLowerBound
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hs1) (pow_pos hs0 m)) hl0)
    (sinkLowerBound_denom_pos m hα hs0 hs1 hk1)

theorem sinkLowerBound_zero {α s k l : ℝ} (hs1 : s < 1) (hk1 : k < 1) :
    sinkLowerBound 0 α s k l = l / (1 - k) := by
  unfold sinkLowerBound
  dsimp only
  rw [sinkLowerBound_denom_eq]
  have hsne : (1 - s : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
  have hkne : (1 - k : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hk1)
  field_simp [hsne, hkne]
  ring

theorem sinkLowerBound_antitone_m {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {α s k l : ℝ}
    (hα : 0 ≤ α) (hs0 : 0 < s) (hs1 : s < 1) (hk1 : k < 1) (hl0 : 0 ≤ l) :
    sinkLowerBound m₂ α s k l ≤ sinkLowerBound m₁ α s k l := by
  unfold sinkLowerBound
  dsimp only
  have hd1 := sinkLowerBound_denom_pos m₁ hα hs0 hs1 hk1
  have hd2 := sinkLowerBound_denom_pos m₂ hα hs0 hs1 hk1
  rw [div_le_div_iff₀ hd2 hd1]
  rw [sinkLowerBound_denom_eq m₁, sinkLowerBound_denom_eq m₂]
  have hpow : s ^ m₂ ≤ s ^ m₁ := pow_le_pow_of_le_one (le_of_lt hs0) (le_of_lt hs1) hm
  have hdiff : (1 - s) * s ^ m₁ * l * (α * (1 - s ^ m₂) + (1 - s) * (1 - k) * s ^ m₂) -
      (1 - s) * s ^ m₂ * l * (α * (1 - s ^ m₁) + (1 - s) * (1 - k) * s ^ m₁) =
      (1 - s) * l * α * (s ^ m₁ - s ^ m₂) := by
    ring
  have hnn : 0 ≤ (1 - s) * l * α * (s ^ m₁ - s ^ m₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (sub_pos.mpr hs1)) hl0) hα)
      (sub_nonneg.mpr hpow)
  linarith

end SinkLowerBoundFormula

section GeneralLowerBoundLemma

/-- **Lemma `lm:lower_bound_general` ("Lower Bound of Sink Reachability", main.tex:1189–1207)**:
In a finite Markov chain partitioned as `V_set ⊎ {v_f, v_s, v_b}` where `{v_s}` and `{v_b}` are
absorbing sinks, every `v ∈ V_set` transitions to `v_s` with probability `α`, to `V_set ∪ {v_f}`
with total probability `1 - α` and minimum positive step probability `≥ s`, and has positive
probability of reaching `v_b`, while `v_f` transitions to `V_set ∪ {v_f}` with total probability
`k` and to `v_b` with probability `l > 0`, every `v ∈ V_set ∪ {v_f}` satisfies
`Pr^v(Reach(v_b)) ≥ sinkLowerBound V_set.card α s k l`. -/
theorem lower_bound_sink_reachability {W : Type*} [Finite W] [MeasurableSpace W]
    [DiscreteMeasurableSpace W] (P : Cslib.Probability.MarkovChain W)
    (V_set : Finset W) (v_f v_s v_b : W)
    (hvfV : v_f ∉ V_set) (hvsV : v_s ∉ V_set) (hvbV : v_b ∉ V_set)
    (hfs : v_f ≠ v_s) (hfb : v_f ≠ v_b) (hsb : v_s ≠ v_b)
    (hpart : ∀ w : W, w ∈ V_set ∨ w = v_f ∨ w = v_s ∨ w = v_b)
    {α s k l : ℝ} (hα : 0 ≤ α) (hs0 : 0 < s) (hs1 : s < 1) (hl0 : 0 < l)
    (hvs_abs : transProb P v_s v_s = 1)
    (hV_vs : ∀ v ∈ V_set, transProb P v v_s = α)
    (hV_vb : ∀ v ∈ V_set, transProb P v v_b = 0)
    (hV_reach : ∀ v ∈ V_set, 0 < reachProb P {v_b} v)
    (hV_min : ∀ v ∈ V_set, ∀ v' : W, v' ∈ (V_set : Set W) ∪ {v_f} →
      0 < transProb P v v' → s ≤ transProb P v v')
    (hvf_stay : transProbSet P v_f ((V_set : Set W) ∪ {v_f}) = k)
    (hvf_vb : transProb P v_f v_b = l) :
    ∀ v : W, v ∈ (V_set : Set W) ∪ {v_f} →
      sinkLowerBound V_set.card α s k l ≤ reachProb P {v_b} v := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have hvs_not_reach : v_s ∉ preStar P {v_b} := by
    have hcl : (mcKernel P).IsClosedSet ({v_s} : Set W) := by
      rw [isClosedSet_iff_transProb]
      intro u hu w huw
      rw [Set.mem_singleton_iff] at hu
      rw [hu] at huw
      by_contra hws
      have hws' : w ≠ v_s := fun h => hws (Set.mem_singleton_iff.mpr h)
      have hle : transProb P v_s v_s + transProb P v_s w ≤ ∑ z : W, transProb P v_s z := by
        have hsub : ({v_s, w} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun z _ _ => transProb_nonneg P v_s z)
        rw [Finset.sum_pair hws'.symm] at h2
        exact h2
      rw [sum_transProb_eq_one, hvs_abs] at hle
      linarith
    intro hpre
    obtain ⟨t, ht, hreach⟩ := (mem_preStar_iff P {v_b} v_s).mp hpre
    rw [Set.mem_singleton_iff] at ht
    rw [ht] at hreach
    have hmem := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hcl) v_s rfl v_b hreach
    exact hsb (Set.mem_singleton_iff.mp hmem).symm
  have hp_vs : reachProb P {v_b} v_s = 0 :=
    reachProb_eq_zero_of_notMem_preStar P hvs_not_reach
  have hp_vb : reachProb P {v_b} v_b = 1 :=
    reachProb_eq_one_of_mem P (Set.mem_singleton v_b)
  have hkl : k + l ≤ 1 := by
    have hdisj : Disjoint ((V_set : Set W) ∪ {v_f}) ({v_b} : Set W) := by
      rw [Set.disjoint_singleton_right]
      rintro (h | h)
      · exact hvbV h
      · exact hfb.symm (Set.mem_singleton_iff.mp h)
    have h := transProbSet_union_of_disjoint P v_f hdisj
    rw [hvf_stay, transProbSet_singleton, hvf_vb] at h
    rw [← h]
    exact transProbSet_le_one P v_f _
  have hk1 : k < 1 := by linarith
  have hbottle : ∀ u : W, u ∉ ({v_b} : Set W) → u ≠ v_f → ∀ w ∈ ({v_b} : Set W),
      transProb P u w = 0 := by
    intro u hub huf w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw]
    rcases hpart u with huV | hu | hu | hu
    · exact hV_vb u huV
    · exact (huf hu).elim
    · rw [hu]
      by_contra hne
      have hpos : 0 < transProb P v_s v_b :=
        lt_of_le_of_ne (transProb_nonneg P v_s v_b) (Ne.symm hne)
      exact hvs_not_reach ((mem_preStar_iff P {v_b} v_s).mpr ⟨v_b, rfl,
        Kernel.reaches_of_pos ((transProb_pos_iff_kernel P v_s v_b).mp hpos)⟩)
    · exact (hub (Set.mem_singleton_iff.mpr hu)).elim
  have hle_vf : ∀ v ∈ V_set, reachProb P {v_b} v ≤ reachProb P {v_b} v_f := by
    intro v hv
    have hvb_ne : v ∉ ({v_b} : Set W) := fun h => hvbV (Set.mem_singleton_iff.mp h ▸ hv)
    rw [reachProb_eq_mul_of_bottleneck P {v_b} hbottle v hvb_ne]
    exact mul_le_of_le_one_left (reachProb_nonneg P {v_b} v_f) (reachProb_le_one P {v_f} v)
  have hsum_split : ∀ g : W → ℝ,
      ∑ w : W, g w = (∑ w ∈ V_set, g w) + g v_f + g v_s + g v_b := by
    intro g
    have h1 : Finset.univ = insert v_b (insert v_s (insert v_f V_set)) := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
      rcases hpart w with h | h | h | h <;> tauto
    rw [h1, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
    · ring
    · exact hvfV
    · simp [hfs.symm, hvsV]
    · simp [hsb.symm, hfb.symm, hvbV]
  set m := V_set.card
  by_cases hm : m = 0
  · have hVempty : V_set = ∅ := Finset.card_eq_zero.mp hm
    intro v hv
    rcases hv with hvV | hvvf
    · rw [Finset.mem_coe, hVempty] at hvV
      exact (Finset.notMem_empty _ hvV).elim
    · rw [Set.mem_singleton_iff] at hvvf
      rw [hvvf, hm, sinkLowerBound_zero hs1 hk1]
      have hrec := reachProb_eq_sum_of_notMem P (T := {v_b}) (v := v_f)
        (by simpa using hfb)
      rw [hsum_split] at hrec
      simp only [hVempty, Finset.sum_empty, zero_add, hp_vs, mul_zero, add_zero, hp_vb,
        mul_one] at hrec
      rw [hvf_vb] at hrec
      have hk_eq : transProb P v_f v_f = k := by
        have := hvf_stay
        rw [hVempty] at this
        simpa [transProbSet_singleton] using this
      rw [hk_eq] at hrec
      have h1k : 0 < 1 - k := sub_pos.mpr hk1
      rw [div_le_iff₀ h1k]
      linarith
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let e0 : Fin m ≃ ↥V_set := (Fintype.equivFinOfCardEq (Fintype.card_coe V_set)).symm
    let p0 : Fin m → ℝ := fun i => reachProb P {v_b} (e0 i).1
    let σ := Tuple.sort p0
    let idx : Fin m ≃ ↥V_set := σ.trans e0
    let vert : Fin (m + 1) → W :=
      Fin.snoc (fun i : Fin m => (idx i).1) v_f
    let q : Fin (m + 1) → ℝ := fun i => reachProb P {v_b} (vert i)
    have hq_mono : Monotone q := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij
        have hj : j = Fin.last m := le_antisymm (Fin.le_last j) hij
        rw [hj]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [q, vert, Fin.snoc_castSucc, Fin.snoc_last]
          exact hle_vf (idx i').1 (idx i').2
        · intro hij
          simp only [q, vert, Fin.snoc_castSucc]
          have hij' : i' ≤ j' := Fin.castSucc_le_castSucc_iff.mp hij
          exact Tuple.monotone_sort p0 hij'
    have hq0_pos : 0 < q 0 := by
      have h0 : (0 : Fin (m + 1)) = Fin.castSucc ⟨0, hm_pos⟩ := rfl
      rw [h0]
      simp only [q, vert, Fin.snoc_castSucc]
      exact hV_reach _ (idx ⟨0, hm_pos⟩).2
    have hsum_fin : ∀ g : W → ℝ, (∑ w ∈ V_set, g w) + g v_f = ∑ j : Fin (m + 1), g (vert j) := by
      intro g
      rw [Fin.sum_univ_castSucc]
      simp only [vert, Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      rw [← Finset.sum_coe_sort V_set g]
      exact (Equiv.sum_comp idx (fun x : ↥V_set => g x.1)).symm
    have hsum_trans_V : ∀ i : Fin m,
        ∑ j : Fin (m + 1), transProb P (idx i).1 (vert j) = 1 - α := by
      intro i
      have h1 := sum_transProb_eq_one P (idx i).1
      rw [hsum_split, hsum_fin, hV_vs _ (idx i).2, hV_vb _ (idx i).2] at h1
      linarith
    set t := 1 - α - s
    have hstep : ∀ i : Fin m, t * q 0 + s * q i.succ ≤ q i.castSucc := by
      intro i
      have hi_ne_vb : (idx i).1 ∉ ({v_b} : Set W) :=
        fun h => hvbV (Set.mem_singleton_iff.mp h ▸ (idx i).2)
      have hrec0 := reachProb_eq_sum_of_notMem P hi_ne_vb
      rw [hsum_split, hp_vs, mul_zero, add_zero, hp_vb, mul_one, hV_vb _ (idx i).2,
        add_zero, hsum_fin] at hrec0
      have hrec : q i.castSucc = ∑ j : Fin (m + 1), transProb P (idx i).1 (vert j) * q j := by
        simpa [q, vert] using hrec0
      by_cases hex : ∃ j : Fin (m + 1), i.castSucc < j ∧ 0 < transProb P (idx i).1 (vert j)
      · obtain ⟨j₀, hj₀gt, hj₀pos⟩ := hex
        let hiSet := Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j)
        let loSet := Finset.univ.filter (fun j : Fin (m + 1) => ¬ i.castSucc < j)
        have hpart_fin : ∑ j : Fin (m + 1), transProb P (idx i).1 (vert j) * q j =
            (∑ j ∈ loSet, transProb P (idx i).1 (vert j) * q j) +
            (∑ j ∈ hiSet, transProb P (idx i).1 (vert j) * q j) := by
          have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (m + 1) => i.castSucc < j)
            (fun j => transProb P (idx i).1 (vert j) * q j)).symm
          linarith
        have hpart_w : (∑ j ∈ loSet, transProb P (idx i).1 (vert j)) +
            (∑ j ∈ hiSet, transProb P (idx i).1 (vert j)) = 1 - α := by
          have h := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (m + 1) => i.castSucc < j)
            (fun j => transProb P (idx i).1 (vert j))
          linarith [hsum_trans_V i]
        have hlo_ge : (∑ j ∈ loSet, transProb P (idx i).1 (vert j)) * q 0 ≤
            ∑ j ∈ loSet, transProb P (idx i).1 (vert j) * q j := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hq_mono (Fin.zero_le j)) (transProb_nonneg P _ _)
        have hhi_ge : (∑ j ∈ hiSet, transProb P (idx i).1 (vert j)) * q i.succ ≤
            ∑ j ∈ hiSet, transProb P (idx i).1 (vert j) * q j := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hgt : i.castSucc < j := (Finset.mem_filter.mp hj).2
          have hle : i.succ ≤ j := Nat.succ_le_of_lt hgt
          exact mul_le_mul_of_nonneg_left (hq_mono hle) (transProb_nonneg P _ _)
        have hhi_ge_s : s ≤ ∑ j ∈ hiSet, transProb P (idx i).1 (vert j) := by
          have hvj₀ : vert j₀ ∈ (V_set : Set W) ∪ {v_f} := by
            refine Fin.lastCases ?_ (fun r => ?_) j₀
            · simp [vert]
            · simp only [vert, Fin.snoc_castSucc]
              exact Or.inl (idx r).2
          have hs_le : s ≤ transProb P (idx i).1 (vert j₀) :=
            hV_min (idx i).1 (idx i).2 (vert j₀) hvj₀ hj₀pos
          exact hs_le.trans (Finset.single_le_sum (fun j _ => transProb_nonneg P _ _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀gt⟩))
        have hqdiff : 0 ≤ q i.succ - q 0 := sub_nonneg.mpr (hq_mono (Fin.zero_le _))
        have hcomb : (1 - α - s) * q 0 + s * q i.succ ≤
            (∑ j ∈ loSet, transProb P (idx i).1 (vert j)) * q 0 +
            (∑ j ∈ hiSet, transProb P (idx i).1 (vert j)) * q i.succ := by
          have hlo_eq : ∑ j ∈ loSet, transProb P (idx i).1 (vert j) =
              (1 - α) - ∑ j ∈ hiSet, transProb P (idx i).1 (vert j) := by linarith
          rw [hlo_eq]
          nlinarith
        linarith
      · push Not at hex
        have hhi_zero : ∀ j : Fin (m + 1), i.castSucc < j → transProb P (idx i).1 (vert j) = 0 :=
          fun j hj => le_antisymm (hex j hj) (transProb_nonneg P _ _)
        have hqi_le : q i.castSucc ≤ (1 - α) * q i.castSucc := by
          calc q i.castSucc = ∑ j : Fin (m + 1), transProb P (idx i).1 (vert j) * q j := hrec
            _ ≤ ∑ j : Fin (m + 1), transProb P (idx i).1 (vert j) * q i.castSucc := by
                refine Finset.sum_le_sum fun j _ => ?_
                by_cases hgt : i.castSucc < j
                · rw [hhi_zero j hgt, zero_mul, zero_mul]
                · exact mul_le_mul_of_nonneg_left (hq_mono (not_lt.mp hgt))
                    (transProb_nonneg P _ _)
            _ = (∑ j : Fin (m + 1), transProb P (idx i).1 (vert j)) * q i.castSucc :=
                (Finset.sum_mul _ _ _).symm
            _ = (1 - α) * q i.castSucc := by rw [hsum_trans_V i]
        have hqi_pos : 0 < q i.castSucc := lt_of_lt_of_le hq0_pos (hq_mono (Fin.zero_le _))
        have hα0 : α = 0 := by nlinarith
        have hconst : q (Fin.last m) = q 0 := by
          have hmin_prop : ∀ k : ℕ, ∀ u : W, u ∈ V_set → reachProb P {v_b} u = q 0 →
              ∀ w : W, 0 < (mcKernel P ^ k) u {w} →
                reachProb P {v_b} v_f = q 0 ∨ (w ∈ V_set ∧ reachProb P {v_b} w = q 0) := by
            intro k
            induction k with
            | zero =>
              intro u huV huq w hpos
              rw [pow_zero, Kernel.one_def, Kernel.id_apply,
                Measure.dirac_apply' _ (MeasurableSet.of_discrete)] at hpos
              have huw : u = w := by
                by_contra hne
                simp [Set.indicator_of_notMem (show u ∉ ({w} : Set W) by simpa using hne)] at hpos
              rw [← huw]
              exact Or.inr ⟨huV, huq⟩
            | succ k ih =>
              intro u huV huq w hpos
              have hstep_sum : (mcKernel P ^ (k + 1)) u {w} =
                  ∑ z : W, P u z * (mcKernel P ^ k) z {w} := by
                rw [show k + 1 = 1 + k by omega, Kernel.pow_add_apply_singleton, tsum_fintype]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [pow_one]
                change Kernel.ofPMF P.step u {z} * _ = _
                rw [Kernel.ofPMF_apply_singleton]
              rw [hstep_sum] at hpos
              have hexz : ∃ z : W, 0 < P u z * (mcKernel P ^ k) z {w} := by
                by_contra hall
                push Not at hall
                have h0 : ∑ z : W, P u z * (mcKernel P ^ k) z {w} = 0 :=
                  Finset.sum_eq_zero fun z _ => le_antisymm (hall z) zero_le
                exact ne_of_gt hpos h0
              obtain ⟨z, hz⟩ := hexz
              have hp1 : 0 < transProb P u z :=
                (transProb_pos_iff P u z).mpr (fun h0 => by simp [h0] at hz)
              have hp2 : 0 < (mcKernel P ^ k) z {w} := by
                by_contra h0
                have heq0 : (mcKernel P ^ k) z {w} = 0 := le_antisymm (not_lt.mp h0) zero_le
                simp [heq0] at hz
              have hz_not_vs : z ≠ v_s := by
                intro h
                rw [h] at hp1
                linarith [hV_vs u huV]
              have hz_not_vb : z ≠ v_b := by
                intro h
                rw [h] at hp1
                linarith [hV_vb u huV]
              have hu_rec := reachProb_eq_sum_of_notMem P (T := {v_b}) (v := u)
                (fun h => hvbV (Set.mem_singleton_iff.mp h ▸ huV))
              rw [hsum_split, hp_vs, mul_zero, add_zero, hp_vb, mul_one, hV_vb u huV, add_zero,
                hsum_fin] at hu_rec
              have hsum_u : ∑ j : Fin (m + 1), transProb P u (vert j) = 1 := by
                have h1 := sum_transProb_eq_one P u
                rw [hsum_split, hsum_fin, hV_vs u huV, hV_vb u huV, hα0] at h1
                linarith
              have hq_ge : ∀ j : Fin (m + 1), q 0 ≤ q j := fun j => hq_mono (Fin.zero_le j)
              have hz_eq_q0 : reachProb P {v_b} z = q 0 := by
                rcases hpart z with hzV | hz | hz | hz
                · let jz : Fin (m + 1) := (idx.symm ⟨z, hzV⟩).castSucc
                  have hvjz : vert jz = z := by simp [jz, vert]
                  have hge := hq_ge jz
                  by_contra hne
                  have hlt : q 0 < q jz :=
                    lt_of_le_of_ne hge (fun h => hne (by simpa [q, hvjz] using h.symm))
                  have hstrict : ∑ j : Fin (m + 1), transProb P u (vert j) * q 0 <
                      ∑ j : Fin (m + 1), transProb P u (vert j) * q j := by
                    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hq_ge j)
                      (transProb_nonneg P _ _)) ⟨jz, Finset.mem_univ _, ?_⟩
                    exact mul_lt_mul_of_pos_left hlt (by simpa [hvjz] using hp1)
                  rw [← Finset.sum_mul, hsum_u, one_mul] at hstrict
                  linarith
                · let jz : Fin (m + 1) := Fin.last m
                  have hvjz : vert jz = v_f := by simp [jz, vert]
                  have hge := hq_ge jz
                  by_contra hne
                  have hlt : q 0 < q jz :=
                    lt_of_le_of_ne hge (fun h => hne (by simpa [q, hvjz, hz] using h.symm))
                  have hstrict : ∑ j : Fin (m + 1), transProb P u (vert j) * q 0 <
                      ∑ j : Fin (m + 1), transProb P u (vert j) * q j := by
                    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hq_ge j)
                      (transProb_nonneg P _ _)) ⟨jz, Finset.mem_univ _, ?_⟩
                    exact mul_lt_mul_of_pos_left hlt (by simpa [hvjz, hz] using hp1)
                  rw [← Finset.sum_mul, hsum_u, one_mul] at hstrict
                  linarith
                · exact (hz_not_vs hz).elim
                · exact (hz_not_vb hz).elim
              rcases hpart z with hzV | hz | hz | hz
              · exact ih z hzV hz_eq_q0 w hp2
              · exact Or.inl (hz ▸ hz_eq_q0)
              · exact (hz_not_vs hz).elim
              · exact (hz_not_vb hz).elim
          have h0_eq : vert 0 = (idx ⟨0, hm_pos⟩).1 := by
            dsimp only [vert]
            rw [show (0 : Fin (m + 1)) = (⟨0, hm_pos⟩ : Fin m).castSucc from rfl, Fin.snoc_castSucc]
          have h0V : vert 0 ∈ V_set := h0_eq ▸ (idx ⟨0, hm_pos⟩).2
          have h0_ne_vb : vert 0 ∉ ({v_b} : Set W) :=
            fun h => hvbV (Set.mem_singleton_iff.mp h ▸ h0V)
          have hreach_vf : 0 < reachProb P {v_f} (vert 0) := by
            have hmul := reachProb_eq_mul_of_bottleneck P {v_b} hbottle (vert 0) h0_ne_vb
            have hp0 : 0 < reachProb P {v_b} (vert 0) := hq0_pos
            by_contra hle
            have h0 : reachProb P {v_f} (vert 0) = 0 :=
              le_antisymm (not_lt.mp hle) (reachProb_nonneg P _ _)
            rw [h0, zero_mul] at hmul
            linarith
          have hpre_vf : vert 0 ∈ preStar P {v_f} :=
            (reachProb_pos_iff_mem_preStar P {v_f} (vert 0)).mp hreach_vf
          obtain ⟨u, hu, hreach⟩ := (mem_preStar_iff P {v_f} (vert 0)).mp hpre_vf
          rw [Set.mem_singleton_iff] at hu
          rw [hu] at hreach
          obtain ⟨k, hkpos⟩ := (Kernel.reaches_def (vert 0) v_f).mp hreach
          rcases hmin_prop k (vert 0) h0V rfl v_f hkpos with hEq | ⟨hvf_in, _⟩
          · simpa [q, vert] using hEq
          · exact (hvfV hvf_in).elim
        have hq_i_eq : q i.castSucc = q 0 :=
          le_antisymm (hconst ▸ hq_mono (Fin.le_last _)) (hq_mono (Fin.zero_le _))
        have hq_s_eq : q i.succ = q 0 :=
          le_antisymm (hconst ▸ hq_mono (Fin.le_last _)) (hq_mono (Fin.zero_le _))
        rw [hq_i_eq, hq_s_eq]
        dsimp only [t]
        rw [hα0]
        ring_nf
        exact le_rfl
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    let c := t / (1 - s)
    have hchain_step : ∀ i : Fin m, s * (q i.succ - c * q 0) ≤ q i.castSucc - c * q 0 := by
      intro i
      have h := hstep i
      have hct : c * (1 - s) = t := div_mul_cancel₀ t (ne_of_gt h1s)
      nlinarith
    have hchain : ∀ r : ℕ, (hr : r ≤ m) →
        s ^ r * (q ⟨r, Nat.lt_succ_of_le hr⟩ - c * q 0) ≤ q 0 - c * q 0 := by
      intro r
      induction r with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        have hr' : r < m := Nat.lt_of_succ_le hr
        have h1 := ih (le_of_lt hr')
        have h2 := hchain_step ⟨r, hr'⟩
        have hmul := mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hs0) r)
        have hpow_eq : s ^ (r + 1) * (q ⟨r + 1, Nat.lt_succ_of_le hr⟩ - c * q 0) =
            s ^ r * (s * (q (⟨r, hr'⟩ : Fin m).succ - c * q 0)) := by
          rw [pow_succ, mul_assoc]
          rfl
        have hcast : q (⟨r, hr'⟩ : Fin m).castSucc = q ⟨r, Nat.lt_succ_of_le (le_of_lt hr')⟩ := rfl
        rw [hpow_eq]
        rw [hcast] at hmul
        linarith
    have hvf_bound : k * q 0 + l ≤ q (Fin.last m) := by
      have hrec0 := reachProb_eq_sum_of_notMem P (T := {v_b}) (v := v_f)
        (by simpa using hfb)
      rw [hsum_split, hp_vs, mul_zero, add_zero, hp_vb, mul_one, hvf_vb, hsum_fin] at hrec0
      have hrec : q (Fin.last m) = (∑ j : Fin (m + 1), transProb P v_f (vert j) * q j) + l := by
        simpa [q, vert] using hrec0
      have hstay_sum : ∑ j : Fin (m + 1), transProb P v_f (vert j) = k := by
        rw [← hvf_stay, transProbSet_eq_sum, hsum_split, ← hsum_fin]
        have hvs_not : v_s ∉ (V_set : Set W) ∪ {v_f} := fun h =>
          h.elim (fun h' => hvsV h') (fun h' => hfs.symm (Set.mem_singleton_iff.mp h'))
        have hvb_not : v_b ∉ (V_set : Set W) ∪ {v_f} := fun h =>
          h.elim (fun h' => hvbV h') (fun h' => hfb.symm (Set.mem_singleton_iff.mp h'))
        have hvf_in : v_f ∈ (V_set : Set W) ∪ {v_f} := Or.inr rfl
        simp only [hvf_in, hvs_not, hvb_not, ↓reduceIte, add_zero]
        refine congrArg (· + transProb P v_f v_f) (Finset.sum_congr rfl fun w hw => ?_)
        simp [hw]
      have hsum_ge : k * q 0 ≤ ∑ j : Fin (m + 1), transProb P v_f (vert j) * q j := by
        rw [← hstay_sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hq_mono (Fin.zero_le j)) (transProb_nonneg P _ _)
      linarith
    have hcomb := hchain m le_rfl
    have hsm : 0 ≤ s ^ m := pow_nonneg (le_of_lt hs0) m
    have hfinal : s ^ m * (k * q 0 + l - c * q 0) ≤ q 0 - c * q 0 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hvf_bound _) hsm).trans hcomb
    have hmul1s := mul_le_mul_of_nonneg_left hfinal (le_of_lt h1s)
    have hct : (1 - s) * c = t := mul_div_cancel₀ t (ne_of_gt h1s)
    have hlin : (1 - s) * s ^ m * l ≤
        q 0 * (1 - (s + t) + k * s ^ (m + 1) + t * s ^ m - k * s ^ m) := by
      have hL : (1 - s) * (s ^ m * (k * q 0 + l - c * q 0)) =
          (1 - s) * s ^ m * l + (k * s ^ m - k * s ^ (m + 1) - t * s ^ m) * q 0 := by
        have : (1 - s) * (s ^ m * (k * q 0 + l - c * q 0)) =
            (1 - s) * s ^ m * l + (k * s ^ m - k * (s ^ m * s) - ((1 - s) * c) * s ^ m) * q 0 := by
          ring
        rw [this, hct, ← pow_succ]
      have hR : (1 - s) * (q 0 - c * q 0) = (1 - (s + t)) * q 0 := by
        have : (1 - s) * (q 0 - c * q 0) = (1 - s - (1 - s) * c) * q 0 := by ring
        rw [this, hct]; ring
      linarith
    have hq0_lb : sinkLowerBound m α s k l ≤ q 0 := by
      unfold sinkLowerBound
      dsimp only
      rw [div_le_iff₀ (sinkLowerBound_denom_pos m hα hs0 hs1 hk1)]
      exact hlin
    intro v hv
    rcases hv with hvV | hvvf
    · let i : Fin m := idx.symm ⟨v, hvV⟩
      have hvi : vert i.castSucc = v := by simp [i, vert]
      have hle : q 0 ≤ q i.castSucc := hq_mono (Fin.zero_le _)
      simpa [q, hvi] using hq0_lb.trans hle
    · rw [Set.mem_singleton_iff] at hvvf
      rw [hvvf]
      have hle : q 0 ≤ q (Fin.last m) := hq_mono (Fin.zero_le _)
      simpa [q, vert] using hq0_lb.trans hle

end GeneralLowerBoundLemma

section WorstCaseTightness

/-- The worst-case Markov chain of Remark `fig:worst-case-mc` on `Fin (m + 3)`:
states `0, ..., m - 1` correspond to `v_1, ..., v_m`, state `m` is `v_f`, state `m + 1` is `v_s`,
and state `m + 2` is `v_b`. -/
noncomputable def worstCaseMC (m : ℕ) (hm : 0 < m) (α s k l : ℝ)
    (hα : 0 ≤ α) (hs0 : 0 ≤ s) (ht0 : 0 ≤ 1 - α - s)
    (hk0 : 0 ≤ k) (hl0 : 0 ≤ l) (hkl : k + l ≤ 1) :
    Cslib.Probability.MarkovChain (Fin (m + 3)) :=
  let t := 1 - α - s
  let v0 : Fin (m + 3) := ⟨0, by omega⟩
  let vs : Fin (m + 3) := ⟨m + 1, by omega⟩
  let vb : Fin (m + 3) := ⟨m + 2, by omega⟩
  let f : Fin (m + 3) → Fin (m + 3) → ℝ := fun u w =>
    if hu : u.1 < m then
      (if w.1 = u.1 + 1 then s else 0) +
      (if w = v0 then t else 0) +
      (if w = vs then α else 0)
    else if u.1 = m then
      (if w = v0 then k else 0) +
      (if w = vb then l else 0) +
      (if w = vs then 1 - k - l else 0)
    else if u.1 = m + 1 then
      if w = vs then 1 else 0
    else
      if w = vb then 1 else 0
  mkMarkovChainReal f
    (fun u w => by
      dsimp only [f]
      split_ifs <;> linarith)
    (fun u => by
      dsimp only [f]
      split_ifs with h1 h2 h3
      · simp only [Finset.sum_add_distrib]
        have hs1 : ∑ w : Fin (m + 3), (if w.1 = u.1 + 1 then s else 0) = s := by
          have : (∑ w : Fin (m + 3), if w = ⟨u.1 + 1, by omega⟩ then s else 0) = s := by simp
          rw [← this]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : w.1 = u.1 + 1
          · have hweq : w = ⟨u.1 + 1, by omega⟩ := Fin.ext hw
            simp [hweq]
          · have hweq : w ≠ ⟨u.1 + 1, by omega⟩ := fun h => hw (congrArg Fin.val h)
            simp [hw, hweq]
        rw [hs1]
        simp [t]
      · simp only [Finset.sum_add_distrib]
        simp
      · simp
      · simp)

/-- **Remark `fig:worst-case-mc` ("Actual Worst Case", main.tex:1268–1312)**:
For every `m ≥ 1` (including the `m = 5` example of Figure 6), the lower bound of Lemma
`lm:lower_bound_general` is attained with exact equality at `v_1` (state `0`) of `worstCaseMC`. -/
theorem worst_case_mc_equality (m : ℕ) (hm : 0 < m) {α s k l : ℝ}
    (hα : 0 ≤ α) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 ≤ 1 - α - s)
    (hk0 : 0 ≤ k) (hl0 : 0 < l) (hkl : k + l ≤ 1) :
    reachProb (worstCaseMC m hm α s k l hα (le_of_lt hs0) ht0 hk0 (le_of_lt hl0) hkl)
      {⟨m + 2, by omega⟩} ⟨0, by omega⟩ =
      sinkLowerBound m α s k l := by
  let P := worstCaseMC m hm α s k l hα (le_of_lt hs0) ht0 hk0 (le_of_lt hl0) hkl
  let t := 1 - α - s
  let v0 : Fin (m + 3) := ⟨0, by omega⟩
  let vf : Fin (m + 3) := ⟨m, by omega⟩
  let vs : Fin (m + 3) := ⟨m + 1, by omega⟩
  let vb : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hk1 : k < 1 := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  let p1 := sinkLowerBound m α s k l
  let c := t / (1 - s)
  let sol : Fin (m + 3) → ℝ := fun u =>
    if u.1 ≤ m then
      c * p1 + (1 - c) * p1 / s ^ u.1
    else if u.1 = m + 1 then 0 else 1
  have hsol_v0 : sol v0 = p1 := by
    simp only [sol, v0, Nat.zero_le, ↓reduceIte, pow_zero, div_one]
    ring
  have hsol_vf : sol vf = k * p1 + l := by
    simp only [sol, vf, le_refl, ↓reduceIte]
    have hd := sinkLowerBound_denom_pos m hα hs0 hs1 hk1
    dsimp only at hd
    rw [sinkLowerBound_denom_eq] at hd
    let D : ℝ := α * (1 - s ^ m) + (1 - s) * (1 - k) * s ^ m
    have hDne : D ≠ 0 := ne_of_gt hd
    have hsmne : s ^ m ≠ 0 := ne_of_gt (pow_pos hs0 m)
    have h1sne : (1 - s : ℝ) ≠ 0 := ne_of_gt h1s
    have hp1D : p1 * D = (1 - s) * s ^ m * l := by
      dsimp only [p1, sinkLowerBound, D]
      rw [sinkLowerBound_denom_eq]
      exact div_mul_cancel₀ _ hDne
    have hct : c * (1 - s) = t := div_mul_cancel₀ t h1sne
    have hmul : (c * p1 + (1 - c) * p1 / s ^ m) * ((1 - s) * s ^ m) =
        (k * p1 + l) * ((1 - s) * s ^ m) := by
      have hdiv : ((1 - c) * p1 / s ^ m) * ((1 - s) * s ^ m) =
          (1 - c) * p1 * (1 - s) := by
        field_simp [hsmne]
      calc (c * p1 + (1 - c) * p1 / s ^ m) * ((1 - s) * s ^ m)
          = c * (1 - s) * s ^ m * p1 + ((1 - c) * p1 / s ^ m) * ((1 - s) * s ^ m) := by ring
        _ = t * s ^ m * p1 + (1 - c) * (1 - s) * p1 := by rw [hct, hdiv]; ring
        _ = (t * s ^ m + (1 - s - t)) * p1 := by
            have h1c : (1 - c) * (1 - s) = 1 - s - t := by linarith
            rw [h1c]; ring
        _ = (k * (1 - s) * s ^ m + D) * p1 := by dsimp only [D, t]; ring
        _ = k * (1 - s) * s ^ m * p1 + p1 * D := by ring
        _ = k * (1 - s) * s ^ m * p1 + (1 - s) * s ^ m * l := by rw [hp1D]
        _ = (k * p1 + l) * ((1 - s) * s ^ m) := by ring
    exact mul_right_cancel₀ (mul_ne_zero h1sne hsmne) hmul
  have hsol_step : ∀ u : Fin (m + 3), (hu : u.1 < m) →
      sol u = s * sol ⟨u.1 + 1, by omega⟩ + t * sol v0 := by
    intro u hu
    have hu1 : u.1 ≤ m := le_of_lt hu
    have hu2 : (⟨u.1 + 1, by omega⟩ : Fin (m + 3)).1 ≤ m := hu
    simp only [sol, hu1, hu2, ↓reduceIte, hsol_v0]
    have h1sne : (1 - s : ℝ) ≠ 0 := ne_of_gt h1s
    have hspow : s ^ u.1 ≠ 0 := ne_of_gt (pow_pos hs0 u.1)
    have hsne : s ≠ 0 := ne_of_gt hs0
    dsimp only [c]
    rw [pow_succ]
    field_simp [h1sne, hspow, hsne]
    ring
  have hreach_le : ∀ r : ℕ, (hr : r ≤ m) → (mcKernel P).Reaches ⟨m - r, by omega⟩ vb := by
    intro r
    induction r with
    | zero =>
      intro _
      have hpos : 0 < transProb P vf vb := by
        simp [P, worstCaseMC, transProb_mkMarkovChainReal, vf, vb, hl0]
      exact Kernel.reaches_of_pos ((transProb_pos_iff_kernel P vf vb).mp hpos)
    | succ r ih =>
      intro hr
      have hstep : 0 < transProb P ⟨m - (r + 1), by omega⟩ ⟨m - r, by omega⟩ := by
        have hlt : m - (r + 1) < m := by omega
        have heq : m - r = m - (r + 1) + 1 := by omega
        have hne_v0 : (⟨m - r, by omega⟩ : Fin (m + 3)) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne_vs : (⟨m - r, by omega⟩ : Fin (m + 3)) ≠ ⟨m + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [P, worstCaseMC, transProb_mkMarkovChainReal, hlt, ↓reduceDIte, heq,
          ↓reduceIte]
        have hne_vs' : (⟨m - (r + 1) + 1, by omega⟩ : Fin (m + 3)) ≠ ⟨m + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne_vs', hs0]
      exact (Kernel.reaches_of_pos ((transProb_pos_iff_kernel P _ _).mp hstep)).trans
        (ih (by omega))
  have hvs_not : vs ∉ preStar P {vb} := by
    have hcl : (mcKernel P).IsClosedSet ({vs} : Set (Fin (m + 3))) := by
      rw [isClosedSet_iff_transProb]
      intro u hu w huw
      rw [Set.mem_singleton_iff] at hu
      rw [hu] at huw
      by_contra hws
      have hne : w ≠ ⟨m + 1, by omega⟩ := fun h => hws (Set.mem_singleton_iff.mpr h)
      have h0 : transProb P vs w = 0 := by
        simp [P, worstCaseMC, transProb_mkMarkovChainReal, vs, hne]
      linarith
    intro hpre
    obtain ⟨u, hu, hreach⟩ := (mem_preStar_iff P {vb} vs).mp hpre
    rw [Set.mem_singleton_iff] at hu
    rw [hu] at hreach
    have hmem := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hcl) vs rfl vb hreach
    have := congrArg Fin.val (Set.mem_singleton_iff.mp hmem)
    simp [vs, vb] at this
  have hpre_iff : ∀ u : Fin (m + 3), u ∈ reachState P {vb} ↔ u.1 ≤ m := by
    intro u
    rw [mem_reachState_iff]
    constructor
    · rintro ⟨hpre, hne⟩
      have hub : u.1 ≠ m + 2 := fun h => hne (Set.mem_singleton_iff.mpr (Fin.ext h))
      have hus : u.1 ≠ m + 1 := fun h => hvs_not (Fin.ext (show u.1 = vs.1 from h) ▸ hpre)
      omega
    · intro hle
      refine ⟨(mem_preStar_iff P {vb} u).mpr ⟨vb, rfl, ?_⟩, ?_⟩
      · have h := hreach_le (m - u.1) (by omega)
        have heq : (⟨m - (m - u.1), by omega⟩ : Fin (m + 3)) = u := Fin.ext (by dsimp; omega)
        exact heq ▸ h
      · intro h
        have := congrArg Fin.val (Set.mem_singleton_iff.mp h)
        simp [vb] at this
        omega
  let y : ↥(reachState P {vb}) → ℝ := fun u => sol u.1
  have hy_sol : y = reachMatrix P {vb} *ᵥ y + reachTargetVec P {vb} := by
    funext u
    have hu : u.1.1 ≤ m := (hpre_iff u.1).mp u.2
    rw [Pi.add_apply, Matrix.mulVec, dotProduct]
    simp only [y, reachMatrix_apply, reachTargetVec_apply]
    rw [transProbSet_singleton]
    have hsum_eq : ∑ w : ↥(reachState P {vb}), transProb P u.1 w.1 * sol w.1 =
        ∑ w : Fin (m + 3), if w.1 ≤ m then transProb P u.1 w * sol w else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun w _ => w.1)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpre_iff w.1).mp w.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (hpre_iff w).mpr (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_eq]
    by_cases hlt : u.1.1 < m
    · have hvb_zero : transProb P u.1 vb = 0 := by
        have h1 : vb.1 ≠ u.1.1 + 1 := by simp [vb]; omega
        have h2 : vb ≠ 0 := by intro h; have := congrArg Fin.val h; simp [vb] at this
        have h3 : vb ≠ ⟨m + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [vb] at this
        simp [P, worstCaseMC, transProb_mkMarkovChainReal, hlt, h1, h2, h3]
      rw [hvb_zero, add_zero, hsol_step u.1 hlt]
      have hterm : ∑ w : Fin (m + 3), (if w.1 ≤ m then transProb P u.1 w * sol w else 0) =
          (∑ w : Fin (m + 3), if w = ⟨u.1.1 + 1, by omega⟩ then s * sol w else 0) +
          (∑ w : Fin (m + 3), if w = v0 then t * sol w else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w.1 ≤ m
        · have hw_vs : w ≠ ⟨m + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hw, ↓reduceIte, P, worstCaseMC, transProb_mkMarkovChainReal, hlt, ↓reduceDIte,
            hw_vs, add_zero]
          have hv0_val : v0.1 = 0 := rfl
          split_ifs <;> first
            | (exfalso; have := congrArg Fin.val ‹_ = _›; dsimp at this; omega)
            | (exfalso; apply ‹¬ _ = _›; exact Fin.ext (by dsimp; omega))
            | (dsimp only [t]; ring)
            | ring
        · have h1 : w ≠ ⟨u.1.1 + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : w ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega
          simp [hw, h1, h2]
      rw [hterm]
      simp
    · have hu_eq : u.1 = vf := Fin.ext (by simp [vf]; omega)
      rw [hu_eq, hsol_vf]
      have hvb_val : transProb P vf vb = l := by
        have h2 : vb ≠ 0 := by intro h; have := congrArg Fin.val h; simp [vb] at this
        have h3 : vb ≠ ⟨m + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [vb] at this
        simp [P, worstCaseMC, transProb_mkMarkovChainReal, h2, h3, vf, vb]
      rw [hvb_val]
      congr 1
      have hterm : ∑ w : Fin (m + 3), (if w.1 ≤ m then transProb P vf w * sol w else 0) =
          ∑ w : Fin (m + 3), if w = v0 then k * sol w else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w.1 ≤ m
        · have hw_vb : w ≠ ⟨m + 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hw_vs : w ≠ ⟨m + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h1 : ¬ vf.1 < m := by simp [vf]
          simp only [hw, ↓reduceIte, P, worstCaseMC, transProb_mkMarkovChainReal, h1, ↓reduceDIte,
            vf, hw_vb, hw_vs, add_zero]
          split_ifs <;> ring
        · have h2 : w ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega
          simp [hw, h2]
      rw [hterm]
      simp [hsol_v0]
  have huniq := reachability_eq_of_solution P {vb} hy_sol
    ⟨v0, (hpre_iff v0).mpr (by simp [v0])⟩
  exact (hsol_v0.symm.trans huniq).symm

end WorstCaseTightness

section RedirectionAndDFV

/-- Redirect probability mass `c` from transition `(v_f, v_b)` to transition `(v_f, v_p)`,
preserving all other transitions. Used in Algorithm `DFV` and its final action on `v_f`. -/
noncomputable def redirectEdgeMC {W : Type*} [Fintype W] [DecidableEq W]
    (P : Cslib.Probability.MarkovChain W) (v_f v_b v_p : W) (c : ℝ)
    (hc0 : 0 ≤ c) (hcle : c ≤ transProb P v_f v_b) (hbp : v_b ≠ v_p) :
    Cslib.Probability.MarkovChain W :=
  let f : W → W → ℝ := fun u w =>
    if u = v_f then
      if w = v_b then transProb P v_f v_b - c
      else if w = v_p then transProb P v_f v_p + c
      else transProb P v_f w
    else transProb P u w
  mkMarkovChainReal f
    (fun u w => by
      dsimp only [f]
      split_ifs
      · linarith
      · linarith [transProb_nonneg P v_f v_p]
      · exact transProb_nonneg P v_f w
      · exact transProb_nonneg P u w)
    (fun u => by
      dsimp only [f]
      split_ifs with hu
      · have hsplit : ∑ w : W,
            (if w = v_b then transProb P v_f v_b - c
             else if w = v_p then transProb P v_f v_p + c
             else transProb P v_f w) =
            (∑ w : W, transProb P v_f w) +
            (∑ w : W, if w = v_b then -c else 0) +
            (∑ w : W, if w = v_p then c else 0) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hb : w = v_b
          · subst hb; simp [hbp]; ring
          · by_cases hp : w = v_p
            · subst hp; simp [hb]
            · simp [hb, hp]
        rw [hsplit, sum_transProb_eq_one]
        simp
      · exact sum_transProb_eq_one P u)

theorem transProb_redirectEdgeMC {W : Type*} [Fintype W] [DecidableEq W]
    (P : Cslib.Probability.MarkovChain W) (v_f v_b v_p : W) (c : ℝ)
    (hc0 : 0 ≤ c) (hcle : c ≤ transProb P v_f v_b) (hbp : v_b ≠ v_p) (u w : W) :
    transProb (redirectEdgeMC P v_f v_b v_p c hc0 hcle hbp) u w =
      if u = v_f then
        if w = v_b then transProb P v_f v_b - c
        else if w = v_p then transProb P v_f v_p + c
        else transProb P v_f w
      else transProb P u w :=
  transProb_mkMarkovChainReal _ _ _ u w

/-- **Lemma `lm:decreasing_reachability` ("Non-Increasing Reachability", main.tex:1631–1675)**:
Redirecting mass `c` from `(v_f, v_b)` to `(v_f, v_p)` cannot increase the probability of
reaching `v_b` from any starting state `v_0`. -/
theorem non_increasing_reachability {W : Type*} [Fintype W] [DecidableEq W]
    [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Cslib.Probability.MarkovChain W) (v_f v_b v_p : W) (c : ℝ)
    (hc0 : 0 ≤ c) (hcle : c ≤ transProb P v_f v_b) (hbp : v_b ≠ v_p) :
    ∀ v₀ : W,
      reachProb (redirectEdgeMC P v_f v_b v_p c hc0 hcle hbp) {v_b} v₀ ≤
        reachProb P {v_b} v₀ := by
  let P' := redirectEdgeMC P v_f v_b v_p c hc0 hcle hbp
  refine reachProb_le_of_superharmonic P' {v_b} (fun u => reachProb P {v_b} u)
    (fun u => reachProb_nonneg P {v_b} u)
    (fun u hu => by rw [reachProb_eq_one_of_mem P hu])
    (fun u hu => ?_)
  by_cases huf : u = v_f
  · subst huf
    rw [reachProb_eq_sum_of_notMem P hu]
    have hdiff : ∑ w : W, transProb P' u w * reachProb P {v_b} w =
        (∑ w : W, transProb P u w * reachProb P {v_b} w) +
        (∑ w : W, if w = v_b then (-c) * reachProb P {v_b} w else 0) +
        (∑ w : W, if w = v_p then c * reachProb P {v_b} w else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [transProb_redirectEdgeMC]
      simp only [↓reduceIte]
      by_cases hb : w = v_b
      · subst hb; simp [hbp]; ring
      · by_cases hp : w = v_p
        · subst hp; simp [hb]; ring
        · simp [hb, hp]
    rw [hdiff]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      reachProb_eq_one_of_mem P (Set.mem_singleton v_b)]
    nlinarith [reachProb_le_one P {v_b} v_p]
  · rw [reachProb_eq_sum_of_notMem P hu]
    refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
    rw [transProb_redirectEdgeMC]
    simp [huf]

/-- Auxiliary redirection inside a BSCC (Appendix A.3, Step 4, Figures 13–14):
moves probability `c * α_k` out of `(u, v_win)`, transferring `c * (α_k - α_{k+1})` to `(u, w)`
and `c * α_{k+1}` to `(u, v_lose)`. -/
noncomputable def redirectWinToStayLoseMC {W : Type*} [Fintype W] [DecidableEq W]
    (P : Cslib.Probability.MarkovChain W) (u w v_win v_lose : W) (c a_k a_kp : ℝ)
    (hw_win : w ≠ v_win) (hw_lose : w ≠ v_lose) (hwin_lose : v_win ≠ v_lose)
    (hc0 : 0 ≤ c) (hakp0 : 0 ≤ a_kp) (hale : a_kp ≤ a_k)
    (hle : c * a_k ≤ transProb P u v_win) :
    Cslib.Probability.MarkovChain W :=
  let f : W → W → ℝ := fun x y =>
    if x = u then
      if y = v_win then transProb P u v_win - c * a_k
      else if y = w then transProb P u w + c * (a_k - a_kp)
      else if y = v_lose then transProb P u v_lose + c * a_kp
      else transProb P u y
    else transProb P x y
  mkMarkovChainReal f
    (fun x y => by
      dsimp only [f]
      split_ifs
      · linarith
      · nlinarith [transProb_nonneg P u w]
      · nlinarith [transProb_nonneg P u v_lose]
      · exact transProb_nonneg P u y
      · exact transProb_nonneg P x y)
    (fun x => by
      dsimp only [f]
      split_ifs with hx
      · have hsplit : ∑ y : W,
            (if y = v_win then transProb P u v_win - c * a_k
             else if y = w then transProb P u w + c * (a_k - a_kp)
             else if y = v_lose then transProb P u v_lose + c * a_kp
             else transProb P u y) =
            (∑ y : W, transProb P u y) +
            (∑ y : W, if y = v_win then -c * a_k else 0) +
            (∑ y : W, if y = w then c * (a_k - a_kp) else 0) +
            (∑ y : W, if y = v_lose then c * a_kp else 0) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h1 : y = v_win
          · subst h1; simp [hw_win.symm, hwin_lose]; ring
          · by_cases h2 : y = w
            · subst h2; simp [h1, hw_lose]
            · by_cases h3 : y = v_lose
              · subst h3; simp [h1, h2]
              · simp [h1, h2, h3]
        rw [hsplit, sum_transProb_eq_one]
        simp
        ring
      · exact sum_transProb_eq_one P x)

theorem transProb_redirectWinToStayLoseMC {W : Type*} [Fintype W] [DecidableEq W]
    (P : Cslib.Probability.MarkovChain W) (u w v_win v_lose : W) (c a_k a_kp : ℝ)
    (hw_win : w ≠ v_win) (hw_lose : w ≠ v_lose) (hwin_lose : v_win ≠ v_lose)
    (hc0 : 0 ≤ c) (hakp0 : 0 ≤ a_kp) (hale : a_kp ≤ a_k)
    (hle : c * a_k ≤ transProb P u v_win) (x y : W) :
    transProb (redirectWinToStayLoseMC P u w v_win v_lose c a_k a_kp
      hw_win hw_lose hwin_lose hc0 hakp0 hale hle) x y =
      if x = u then
        if y = v_win then transProb P u v_win - c * a_k
        else if y = w then transProb P u w + c * (a_k - a_kp)
        else if y = v_lose then transProb P u v_lose + c * a_kp
        else transProb P u y
      else transProb P x y :=
  transProb_mkMarkovChainReal _ _ _ x y

/-- Step 4 monotonicity inside a BSCC (Appendix A.3, lines 1814–1820 & 1854):
`redirectWinToStayLoseMC` never increases `Pr^v(Reach(v_win))`. -/
theorem reachProb_redirectWinToStayLoseMC_le {W : Type*} [Fintype W] [DecidableEq W]
    [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Cslib.Probability.MarkovChain W) (u w v_win v_lose : W) (c a_k a_kp : ℝ)
    (hw_win : w ≠ v_win) (hw_lose : w ≠ v_lose) (hwin_lose : v_win ≠ v_lose)
    (hc0 : 0 ≤ c) (hakp0 : 0 ≤ a_kp) (hale : a_kp ≤ a_k)
    (hle : c * a_k ≤ transProb P u v_win)
    (hlose_zero : reachProb P {v_win} v_lose = 0) :
    ∀ v₀ : W,
      reachProb (redirectWinToStayLoseMC P u w v_win v_lose c a_k a_kp
        hw_win hw_lose hwin_lose hc0 hakp0 hale hle) {v_win} v₀ ≤
        reachProb P {v_win} v₀ := by
  let P' := redirectWinToStayLoseMC P u w v_win v_lose c a_k a_kp
    hw_win hw_lose hwin_lose hc0 hakp0 hale hle
  refine reachProb_le_of_superharmonic P' {v_win} (fun x => reachProb P {v_win} x)
    (fun x => reachProb_nonneg P {v_win} x)
    (fun x hx => by rw [reachProb_eq_one_of_mem P hx])
    (fun x hx => ?_)
  by_cases hxu : x = u
  · subst hxu
    rw [reachProb_eq_sum_of_notMem P hx]
    have hdiff : ∑ y : W, transProb P' x y * reachProb P {v_win} y =
        (∑ y : W, transProb P x y * reachProb P {v_win} y) -
        c * a_k * reachProb P {v_win} v_win +
        c * (a_k - a_kp) * reachProb P {v_win} w +
        c * a_kp * reachProb P {v_win} v_lose := by
      have h1 : (∑ y : W, transProb P' x y * reachProb P {v_win} y) =
          (∑ y : W, transProb P x y * reachProb P {v_win} y) +
          (∑ y : W, if y = v_win then (-c * a_k) * reachProb P {v_win} y else 0) +
          (∑ y : W, if y = w then (c * (a_k - a_kp)) * reachProb P {v_win} y else 0) +
          (∑ y : W, if y = v_lose then (c * a_kp) * reachProb P {v_win} y else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [transProb_redirectWinToStayLoseMC]
        simp only [↓reduceIte]
        by_cases hy1 : y = v_win
        · subst hy1; simp [hw_win.symm, hwin_lose]; ring
        · by_cases hy2 : y = w
          · subst hy2; simp [hy1, hw_lose]; ring
          · by_cases hy3 : y = v_lose
            · subst hy3; simp [hy1, hy2]; ring
            · simp [hy1, hy2, hy3]
      rw [h1]
      simp
      ring
    rw [hdiff, reachProb_eq_one_of_mem P (Set.mem_singleton v_win), hlose_zero]
    have hsub : 0 ≤ a_k - a_kp := sub_nonneg.mpr hale
    have h1 := mul_le_mul_of_nonneg_left (reachProb_le_one P {v_win} w) (mul_nonneg hc0 hsub)
    have h2 : 0 ≤ c * a_kp := mul_nonneg hc0 hakp0
    linarith
  · rw [reachProb_eq_sum_of_notMem P hx]
    refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [transProb_redirectWinToStayLoseMC]
    simp [hxu]

/-- **Algorithm `DFV` (repaired for `V_T = V_F`)**: Given a Markov chain on `V_T ⊎ {v_b, v_s}`
where every state in `V_T` reaches `v_b`, has transition `α` to `v_s`, and every positive
transition out of `V_T` inside `V_T ∪ {v_b}` is `≥ s`, iterating `redirectEdgeMC` reduces the
frontier set `V_F = {v ∈ V_T | δ(v, v_b) > 0}` to a single vertex `v_f ∈ V_T` while keeping all
`v ∈ V_T` able to reach `v_b`, preserving `δ(v, v_s) = α` and the lower bound `s` on positive
transitions, and never increasing `Pr^v(Reach(v_b))`. -/
theorem dfv_reduce_frontier {W : Type*} [Finite W] [MeasurableSpace W]
    [DiscreteMeasurableSpace W]
    (V_T : Finset W) (v_b v_s : W)
    (hvbT : v_b ∉ V_T) (hvsT : v_s ∉ V_T) (hbs : v_b ≠ v_s)
    (hpart : ∀ w : W, w ∈ V_T ∨ w = v_b ∨ w = v_s)
    {α s : ℝ} (hVT_ne : V_T.Nonempty)
    (P : Cslib.Probability.MarkovChain W)
    (hvb_abs : transProb P v_b v_b = 1)
    (hvs_abs : transProb P v_s v_s = 1)
    (hT_vs : ∀ v ∈ V_T, transProb P v v_s = α)
    (hT_reach : ∀ v ∈ V_T, 0 < reachProb P {v_b} v)
    (hT_min : ∀ v ∈ V_T, ∀ w : W, w ∈ V_T ∨ w = v_b → 0 < transProb P v w → s ≤ transProb P v w) :
    ∃ (P' : Cslib.Probability.MarkovChain W) (v_f : W),
      v_f ∈ V_T ∧
      transProb P' v_b v_b = 1 ∧
      transProb P' v_s v_s = 1 ∧
      (∀ v ∈ V_T, transProb P' v v_s = α) ∧
      (∀ v ∈ V_T, 0 < reachProb P' {v_b} v) ∧
      (∀ v ∈ V_T, ∀ w ∈ V_T, 0 < transProb P' v w → s ≤ transProb P' v w) ∧
      (∀ v ∈ V_T, v ≠ v_f → transProb P' v v_b = 0) ∧
      s ≤ transProb P' v_f v_b ∧
      (∀ v ∈ V_T, reachProb P' {v_b} v ≤ reachProb P {v_b} v) := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  suffices h : ∀ (N : ℕ) (Q : Cslib.Probability.MarkovChain W),
      (V_T.filter fun v => 0 < transProb Q v v_b).card ≤ N →
      transProb Q v_b v_b = 1 →
      transProb Q v_s v_s = 1 →
      (∀ v ∈ V_T, transProb Q v v_s = α) →
      (∀ v ∈ V_T, 0 < reachProb Q {v_b} v) →
      (∀ v ∈ V_T, ∀ w : W, w ∈ V_T ∨ w = v_b → 0 < transProb Q v w → s ≤ transProb Q v w) →
      ∃ (P' : Cslib.Probability.MarkovChain W) (v_f : W),
        v_f ∈ V_T ∧
        transProb P' v_b v_b = 1 ∧
        transProb P' v_s v_s = 1 ∧
        (∀ v ∈ V_T, transProb P' v v_s = α) ∧
        (∀ v ∈ V_T, 0 < reachProb P' {v_b} v) ∧
        (∀ v ∈ V_T, ∀ w ∈ V_T, 0 < transProb P' v w → s ≤ transProb P' v w) ∧
        (∀ v ∈ V_T, v ≠ v_f → transProb P' v v_b = 0) ∧
        s ≤ transProb P' v_f v_b ∧
        (∀ v ∈ V_T, reachProb P' {v_b} v ≤ reachProb Q {v_b} v) by
    exact h (V_T.filter fun v => 0 < transProb P v v_b).card P le_rfl
      hvb_abs hvs_abs hT_vs hT_reach hT_min
  intro N
  induction N with
  | zero =>
    intro Q hcard _ hQ_vs _ hQ_reach _
    have hVF_empty : V_T.filter (fun v => 0 < transProb Q v v_b) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨v₀, hv₀⟩ := hVT_ne
    have hpre : v₀ ∈ preStar Q {v_b} :=
      (reachProb_pos_iff_mem_preStar Q {v_b} v₀).mp (hQ_reach v₀ hv₀)
    obtain ⟨t, ht, hreach⟩ := (mem_preStar_iff Q {v_b} v₀).mp hpre
    rw [Set.mem_singleton_iff] at ht
    rw [ht] at hreach
    have hcl : (mcKernel Q).IsClosedSet ((V_T : Set W) ∪ {v_s}) := by
      rw [isClosedSet_iff_transProb]
      intro u hu w huw
      rcases hu with huT | hus
      · rcases hpart w with hwT | hw | hw
        · exact Or.inl hwT
        · rw [hw] at huw
          have hmem : u ∈ V_T.filter (fun v => 0 < transProb Q v v_b) :=
            Finset.mem_filter.mpr ⟨huT, huw⟩
          rw [hVF_empty] at hmem
          exact (Finset.notMem_empty _ hmem).elim
        · exact Or.inr (Set.mem_singleton_iff.mpr hw)
      · rw [Set.mem_singleton_iff] at hus
        rw [hus] at huw
        rcases hpart w with hwT | hw | hw
        · exact Or.inl hwT
        · exfalso
          rw [hw] at huw
          have hle : transProb Q v_s v_s + transProb Q v_s v_b ≤ ∑ z : W, transProb Q v_s z := by
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({v_s, v_b}))
              (fun z _ _ => transProb_nonneg Q v_s z)
            rw [Finset.sum_pair hbs.symm] at h2
            exact h2
          rw [sum_transProb_eq_one, hQ_vs] at hle
          linarith
        · exact Or.inr (Set.mem_singleton_iff.mpr hw)
    have hvb_in := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hcl) v₀ (Or.inl hv₀) v_b hreach
    rcases hvb_in with h | h
    · exact (hvbT h).elim
    · exact (hbs (Set.mem_singleton_iff.mp h)).elim
  | succ N ih =>
    intro Q hcard hQ_vb hQ_vs hQ_Tvs hQ_reach hQ_min
    let VF := V_T.filter (fun v => 0 < transProb Q v v_b)
    by_cases hle1 : VF.card ≤ 1
    · have hVF_ne : VF.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        obtain ⟨v₀, hv₀⟩ := hVT_ne
        have hpre := (reachProb_pos_iff_mem_preStar Q {v_b} v₀).mp (hQ_reach v₀ hv₀)
        obtain ⟨t, ht, hreach⟩ := (mem_preStar_iff Q {v_b} v₀).mp hpre
        rw [Set.mem_singleton_iff] at ht
        rw [ht] at hreach
        have hcl : (mcKernel Q).IsClosedSet ((V_T : Set W) ∪ {v_s}) := by
          rw [isClosedSet_iff_transProb]
          intro u hu w huw
          rcases hu with huT | hus
          · rcases hpart w with hwT | hw | hw
            · exact Or.inl hwT
            · rw [hw] at huw
              have hmem : u ∈ VF := Finset.mem_filter.mpr ⟨huT, huw⟩
              rw [hempty] at hmem
              exact (Finset.notMem_empty _ hmem).elim
            · exact Or.inr (Set.mem_singleton_iff.mpr hw)
          · rw [Set.mem_singleton_iff] at hus
            rw [hus] at huw
            rcases hpart w with hwT | hw | hw
            · exact Or.inl hwT
            · exfalso
              rw [hw] at huw
              have hle : transProb Q v_s v_s + transProb Q v_s v_b ≤
                  ∑ z : W, transProb Q v_s z := by
                have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({v_s, v_b}))
                  (fun z _ _ => transProb_nonneg Q v_s z)
                rw [Finset.sum_pair hbs.symm] at h2
                exact h2
              rw [sum_transProb_eq_one, hQ_vs] at hle
              linarith
            · exact Or.inr (Set.mem_singleton_iff.mpr hw)
        have hvb_in := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hcl) v₀ (Or.inl hv₀) v_b hreach
        rcases hvb_in with h | h
        · exact (hvbT h).elim
        · exact (hbs (Set.mem_singleton_iff.mp h)).elim
      obtain ⟨v_f, hvf⟩ := hVF_ne
      have hvf_T : v_f ∈ V_T := (Finset.mem_filter.mp hvf).1
      have hvf_pos : 0 < transProb Q v_f v_b := (Finset.mem_filter.mp hvf).2
      refine ⟨Q, v_f, hvf_T, hQ_vb, hQ_vs, hQ_Tvs, hQ_reach,
        fun v hv w hw hp => hQ_min v hv w (Or.inl hw) hp, ?_,
        hQ_min v_f hvf_T v_b (Or.inr rfl) hvf_pos, fun _ _ => le_rfl⟩
      intro v hv hne
      by_contra hnz
      have hpos : 0 < transProb Q v v_b :=
        lt_of_le_of_ne (transProb_nonneg Q v v_b) (Ne.symm hnz)
      have hv_VF : v ∈ VF := Finset.mem_filter.mpr ⟨hv, hpos⟩
      have h2 : 2 ≤ VF.card := by
        have hsub : ({v_f, v} : Finset W) ⊆ VF := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne)] at hc
        exact hc
      omega
    · have hge2 : 1 < VF.card := not_le.mp hle1
      obtain ⟨v_f, hvf, v_p, hvp, hfp⟩ := Finset.one_lt_card.mp hge2
      have hvf_T : v_f ∈ V_T := (Finset.mem_filter.mp hvf).1
      have hvf_pos : 0 < transProb Q v_f v_b := (Finset.mem_filter.mp hvf).2
      have hvp_T : v_p ∈ V_T := (Finset.mem_filter.mp hvp).1
      have hvp_pos : 0 < transProb Q v_p v_b := (Finset.mem_filter.mp hvp).2
      have hbp : v_b ≠ v_p := fun h => hvbT (h ▸ hvp_T)
      let Q' := redirectEdgeMC Q v_f v_b v_p (transProb Q v_f v_b)
        (le_of_lt hvf_pos) le_rfl hbp
      have hQ'_card : (V_T.filter fun v => 0 < transProb Q' v v_b).card ≤ N := by
        have hsub : V_T.filter (fun v => 0 < transProb Q' v v_b) ⊆ VF.erase v_f := by
          intro v hv
          obtain ⟨hvT, hvpos⟩ := Finset.mem_filter.mp hv
          rw [transProb_redirectEdgeMC] at hvpos
          by_cases hvvf : v = v_f
          · simp [hvvf] at hvpos
          · simp only [hvvf, ↓reduceIte] at hvpos
            exact Finset.mem_erase.mpr ⟨hvvf, Finset.mem_filter.mpr ⟨hvT, hvpos⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hvf] at hc
        have hVF_card : VF.card ≤ N + 1 := hcard
        omega
      have hQ'_vb : transProb Q' v_b v_b = 1 := by
        have hbf : v_b ≠ v_f := fun h => hvbT (h ▸ hvf_T)
        rw [transProb_redirectEdgeMC]
        simp [hbf, hQ_vb]
      have hQ'_vs : transProb Q' v_s v_s = 1 := by
        have hsf : v_s ≠ v_f := fun h => hvsT (h ▸ hvf_T)
        rw [transProb_redirectEdgeMC]
        simp [hsf, hQ_vs]
      have hQ'_Tvs : ∀ v ∈ V_T, transProb Q' v v_s = α := by
        intro v hv
        rw [transProb_redirectEdgeMC]
        split_ifs with h1 h2 h3
        · exact (hbs h2.symm).elim
        · exact (hvsT (h3 ▸ hvp_T)).elim
        · exact hQ_Tvs v_f hvf_T
        · exact hQ_Tvs v hv
      have hQ'_min : ∀ v ∈ V_T, ∀ w : W, w ∈ V_T ∨ w = v_b →
          0 < transProb Q' v w → s ≤ transProb Q' v w := by
        intro v hv w hw hp
        rw [transProb_redirectEdgeMC] at hp ⊢
        split_ifs at hp ⊢ with h1 h2 h3
        · linarith
        · have hs_vb := hQ_min v_f hvf_T v_b (Or.inr rfl) hvf_pos
          linarith [transProb_nonneg Q v_f v_p]
        · exact hQ_min v_f hvf_T w hw hp
        · exact hQ_min v hv w hw hp
      have hQ'_edge : ∀ u w : W, 0 < transProb Q u w → (mcKernel Q').Reaches u w := by
        intro u w huw
        by_cases h1 : u = v_f ∧ w = v_b
        · rcases h1 with ⟨hu_eq, hw_eq⟩
          rw [hu_eq, hw_eq]
          have hfp_pos : 0 < transProb Q' v_f v_p := by
            rw [transProb_redirectEdgeMC]
            simp only [↓reduceIte, hbp.symm]
            linarith [transProb_nonneg Q v_f v_p]
          have hpb_pos : 0 < transProb Q' v_p v_b := by
            rw [transProb_redirectEdgeMC]
            simp only [hfp.symm, ↓reduceIte]
            exact hvp_pos
          exact (Kernel.reaches_of_pos ((transProb_pos_iff_kernel Q' v_f v_p).mp hfp_pos)).trans
            (Kernel.reaches_of_pos ((transProb_pos_iff_kernel Q' v_p v_b).mp hpb_pos))
        · have hpos' : 0 < transProb Q' u w := by
            rw [transProb_redirectEdgeMC]
            split_ifs with hu hw1 hw2
            · exact (h1 ⟨hu, hw1⟩).elim
            · rw [hu, hw2] at huw
              linarith [hvf_pos, huw]
            · rw [← hu]; exact huw
            · exact huw
          exact Kernel.reaches_of_pos ((transProb_pos_iff_kernel Q' u w).mp hpos')
      have hQ'_reaches : ∀ u w : W, (mcKernel Q).Reaches u w → (mcKernel Q').Reaches u w := by
        intro u w hreach
        obtain ⟨k, hk⟩ := (Kernel.reaches_def u w).mp hreach
        clear hreach
        induction k generalizing u with
        | zero =>
          rw [pow_zero, Kernel.one_def, Kernel.id_apply,
            Measure.dirac_apply' _ (MeasurableSet.of_discrete)] at hk
          have huw : u = w := by
            by_contra hne
            simp [Set.indicator_of_notMem (show u ∉ ({w} : Set W) by simpa using hne)] at hk
          exact huw ▸ Kernel.Reaches.refl u
        | succ k ihk =>
          have hstep_sum : (mcKernel Q ^ (k + 1)) u {w} =
              ∑ z : W, Q u z * (mcKernel Q ^ k) z {w} := by
            rw [show k + 1 = 1 + k by omega, Kernel.pow_add_apply_singleton, tsum_fintype]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [pow_one]
            change Kernel.ofPMF Q.step u {z} * _ = _
            rw [Kernel.ofPMF_apply_singleton]
          rw [hstep_sum] at hk
          have hexz : ∃ z : W, 0 < Q u z * (mcKernel Q ^ k) z {w} := by
            by_contra hall
            push Not at hall
            have h0 : ∑ z : W, Q u z * (mcKernel Q ^ k) z {w} = 0 :=
              Finset.sum_eq_zero fun z _ => le_antisymm (hall z) zero_le
            exact ne_of_gt hk h0
          obtain ⟨z, hz⟩ := hexz
          have hp1 : 0 < transProb Q u z :=
            (transProb_pos_iff Q u z).mpr (fun h0 => by simp [h0] at hz)
          have hp2 : 0 < (mcKernel Q ^ k) z {w} := by
            by_contra h0
            have heq0 : (mcKernel Q ^ k) z {w} = 0 := le_antisymm (not_lt.mp h0) zero_le
            simp [heq0] at hz
          exact (hQ'_edge u z hp1).trans (ihk z hp2)
      have hQ'_reach : ∀ v ∈ V_T, 0 < reachProb Q' {v_b} v := by
        intro v hv
        have hpre := (reachProb_pos_iff_mem_preStar Q {v_b} v).mp (hQ_reach v hv)
        obtain ⟨t, ht, hreach⟩ := (mem_preStar_iff Q {v_b} v).mp hpre
        exact reachProb_pos_of_mem_preStar Q'
          ((mem_preStar_iff Q' {v_b} v).mpr ⟨t, ht, hQ'_reaches v t hreach⟩)
      obtain ⟨P', v_f', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih Q' hQ'_card hQ'_vb hQ'_vs hQ'_Tvs hQ'_reach hQ'_min
      refine ⟨P', v_f', h1, h2, h3, h4, h5, h6, h7, h8, fun v hv =>
        (h9 v hv).trans (non_increasing_reachability Q v_f v_b v_p (transProb Q v_f v_b)
          (le_of_lt hvf_pos) le_rfl hbp v)⟩

/-- **Formalization Note Counterexample (`rm:all_can_reach`, main.tex:1579)**:
On a 4-state Markov chain `V_T ⊎ {v_b, v_s}` with `V_T = {0, 1}` where both transient states have
positive transition probability directly to `v_b`, every state in `V_T` reaches `v_b`, `|V_F| = 2`,
and yet `V_T \ V_F = ∅` — refuting the literal claim of Remark `rm:all_can_reach` that line 4 of
Algorithm `DFV` can always pick a pivot `v_p ∈ V_T \ V_F`. Allowing `v_p ∈ V_T \ {v_f}` (as in
`dfv_reduce_frontier`) repairs the procedure completely. -/
theorem remark_dfv_empty_nonfrontier_counterexample :
    ∃ (P : Cslib.Probability.MarkovChain (Fin 4)),
      let V_T : Finset (Fin 4) := {0, 1}
      let v_b : Fin 4 := 2
      let v_s : Fin 4 := 3
      let V_F : Finset (Fin 4) := V_T.filter (fun v => 0 < transProb P v v_b)
      transProb P v_b v_b = 1 ∧
      transProb P v_s v_s = 1 ∧
      (∀ v ∈ V_T, transProb P v v_s = 1 / 4) ∧
      (∀ v ∈ V_T, 0 < reachProb P {v_b} v) ∧
      2 ≤ V_F.card ∧
      V_T \ V_F = ∅ := by
  let f : Fin 4 → Fin 4 → ℝ := fun u w =>
    if u = 0 then
      if w = 1 then 1 / 4 else if w = 2 then 1 / 2 else if w = 3 then 1 / 4 else 0
    else if u = 1 then
      if w = 0 then 1 / 4 else if w = 2 then 1 / 2 else if w = 3 then 1 / 4 else 0
    else if u = 2 then
      if w = 2 then 1 else 0
    else
      if w = 3 then 1 else 0
  let P := mkMarkovChainReal f
    (fun u w => by
      dsimp only [f]
      fin_cases u <;> fin_cases w <;> norm_num)
    (fun u => by
      dsimp only [f]
      fin_cases u <;> simp [Fin.sum_univ_four] <;> norm_num)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, f, transProb_mkMarkovChainReal]
  · simp [P, f, transProb_mkMarkovChainReal]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [P, f, transProb_mkMarkovChainReal]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine reachProb_pos_of_mem_preStar P ((mem_preStar_iff P {2} 0).mpr ⟨2, rfl,
        Kernel.reaches_of_pos ((transProb_pos_iff_kernel P 0 2).mp ?_)⟩)
      simp [P, f, transProb_mkMarkovChainReal]
    · refine reachProb_pos_of_mem_preStar P ((mem_preStar_iff P {2} 1).mpr ⟨2, rfl,
        Kernel.reaches_of_pos ((transProb_pos_iff_kernel P 1 2).mp ?_)⟩)
      simp [P, f, transProb_mkMarkovChainReal]
  · have hVF : ({0, 1} : Finset (Fin 4)).filter (fun v => 0 < transProb P v 2) = {0, 1} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> simp [P, f, transProb_mkMarkovChainReal]
    rw [hVF]
    decide
  · have hVF : ({0, 1} : Finset (Fin 4)).filter (fun v => 0 < transProb P v 2) = {0, 1} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> simp [P, f, transProb_mkMarkovChainReal]
    rw [hVF]
    simp

end RedirectionAndDFV

end Papers.arxiv_2506_06223
