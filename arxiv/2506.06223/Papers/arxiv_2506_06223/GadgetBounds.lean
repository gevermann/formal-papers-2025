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

public import Papers.arxiv_2506_06223.Gadget

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.Kernel.Reachability

/-!
# BSCC Winning Bounds and Interval Theorem for the Gadget SSG

This module continues `Papers.arxiv_2506_06223.Gadget` and formalizes Section 3.2–3.3 and
Appendix A.3–A.4 of Berthon, Katoen, and Zhou (`arXiv:2506.06223`):

1. **Lemma `lm:formal-wineven`** (`formal_wineven_even_of_le`, `formal_wineven_odd_of_le`,
   `formal_wineven_even`, `formal_wineven_odd`): lower bound on `winEven` inside an even pBSCC and
   upper bound on `winOdd` inside an odd pBSCC.
2. **Lemma `lm:interval`** (`interval_bounds`): interval enclosing `ℙ̃^{v̄}_{σ,γ}(Reach(v_win))`
   around `ℙ^v_{σ,γ}(PA(p))`.

## Main definitions

* `winEvenBound`: explicit lower-bound expression of Lemma `lm:formal-wineven`.

## Main results

* `formal_wineven_even_of_le`, `formal_wineven_odd_of_le`, `formal_wineven_even`,
  `formal_wineven_odd`: Lemma `lm:formal-wineven`.
* `interval_bounds`: Lemma `lm:interval`.
-/

namespace Papers.arxiv_2506_06223

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

public section

/-- Explicit lower-bound expression of Lemma `lm:formal-wineven` (main.tex:975):
`(1 - α_{k+1}) * ((1 - x_2) * x_2^(n - 1) * x_4) / D` where
`D = 1 - (x_2 + x_3) + x_5 x_2^n + x_3 x_2^(n - 1) - x_5 x_2^(n - 1)`,
`x_2 = s(1 - α_{k+1})`, `x_3 = (1 - s)(1 - α_{k+1})`, `x_4 = s α_k`,
`x_5 = s(1 - α_k) + (1 - s)(1 - α_{k+1})`. -/
noncomputable def winEvenBound (n : ℕ) (s αk αkp : ℝ) : ℝ :=
  let x₂ := s * (1 - αkp)
  let x₃ := (1 - s) * (1 - αkp)
  let x₄ := s * αk
  let x₅ := s * (1 - αk) + (1 - s) * (1 - αkp)
  (1 - αkp) * (((1 - x₂) * x₂ ^ (n - 1) * x₄) /
    (1 - (x₂ + x₃) + x₅ * x₂ ^ n + x₃ * x₂ ^ (n - 1) - x₅ * x₂ ^ (n - 1)))

theorem winEvenBound_eq_sinkLowerBound {n : ℕ} (hn : 1 ≤ n) (s αk αkp : ℝ) :
    winEvenBound n s αk αkp =
      (1 - αkp) * sinkLowerBound (n - 1) αkp (s * (1 - αkp))
        (s * (1 - αk) + (1 - s) * (1 - αkp)) (s * αk) := by
  rw [winEvenBound, sinkLowerBound_eq]
  dsimp only
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn1]
  congr 2
  ring


section FormalWinEven

/-- Core BSCC lower bound parameterized by the target sink (`win` for even BSCCs, `lose` for odd
BSCCs): every vertex `x ∈ pBSCC C` reaches the BSCC's preferred sink with probability at least
`winEvenBound |V| s (α k) (α (k + 1))`. -/
private theorem formal_bscc_sink_bound {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hs_le : s ≤ deltaMin G)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ}
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u)
    (sink : GadgetVertex V)
    (hsink_eq : (Even k ∧ sink = .win) ∨ (Odd k ∧ sink = .lose)) :
    ∀ x ∈ pBSCC C,
      winEvenBound (Fintype.card V) s (α k) (α (k + 1)) ≤
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {sink} x := by
  classical
  let P := inducedMC G σ γ
  let Pt := gadgetMC G p α hα0 hα1 σ γ
  obtain ⟨u₀, hu₀C, hu₀p⟩ := hk_mem
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u₀⟩
  rw [winEvenBound_eq_sinkLowerBound hn1]
  -- Find an edge `(v_f, v_k)` inside `C` with `p v_k = k` and `0 < transProb P v_f v_k`.
  have hex_edge : ∃ v_f ∈ C, ∃ v_k ∈ C, p v_k = k ∧ 0 < transProb P v_f v_k := by
    by_cases hcard1 : ∀ w ∈ C, w = u₀
    · have hsum := sum_transProb_eq_one P u₀
      have h1 : transProb P u₀ u₀ = 1 := by
        have hzero : ∑ w : V, transProb P u₀ w = transProb P u₀ u₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
          have hz : ∑ w ∈ Finset.univ.erase u₀, transProb P u₀ w = 0 :=
            Finset.sum_eq_zero fun w hw => by
              by_contra hne
              have hpos : 0 < transProb P u₀ w :=
                lt_of_le_of_ne (transProb_nonneg P u₀ w) (Ne.symm hne)
              have hwC := isBSCC_closed hC u₀ hu₀C w hpos
              exact (Finset.mem_erase.mp hw).1 (hcard1 w hwC)
          linarith
        linarith
      exact ⟨u₀, hu₀C, u₀, hu₀C, hu₀p, by linarith⟩
    · push Not at hcard1
      obtain ⟨w₀, hw₀C, hne⟩ := hcard1
      have hreach := isBSCC_reaches hC w₀ hw₀C u₀ hu₀C
      obtain ⟨r, hr⟩ := (Kernel.reaches_def w₀ u₀).mp hreach
      have hne0 : r ≠ 0 := by
        intro h0; subst h0
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ MeasurableSet.of_discrete] at hr
        simp [Set.indicator_of_notMem (show w₀ ∉ ({u₀} : Set V) by simpa using hne)] at hr
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      have hsplit : (mcKernel P ^ (r' + 1)) w₀ {u₀} =
          ∑ z : V, (mcKernel P ^ r') w₀ {z} * P z u₀ := by
        rw [Kernel.pow_add_apply_singleton, tsum_fintype]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [pow_one, mcKernel_apply, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      rw [hsplit] at hr
      have hexz : ∃ z : V, 0 < (mcKernel P ^ r') w₀ {z} * P z u₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ z : V, (mcKernel P ^ r') w₀ {z} * P z u₀ = 0 :=
          Finset.sum_eq_zero fun z _ => le_antisymm (hall z) zero_le
        exact ne_of_gt hr h0
      obtain ⟨z, hz⟩ := hexz
      have hp1 : 0 < (mcKernel P ^ r') w₀ {z} := by
        by_contra h0
        have heq0 : (mcKernel P ^ r') w₀ {z} = 0 := le_antisymm (not_lt.mp h0) zero_le
        simp [heq0] at hz
      have hp2 : 0 < transProb P z u₀ :=
        (transProb_pos_iff P z u₀).mpr (fun h0 => by simp [h0] at hz)
      have hzC : z ∈ C := by
        have hcl : (mcKernel P).IsClosedSet C :=
          (isClosedSet_iff_transProb P C).mpr (isBSCC_closed hC)
        exact (Kernel.isClosedSet_iff_forall_reaches_mem.mp hcl) w₀ hw₀C z
          ((Kernel.reaches_def w₀ z).mpr ⟨r', hp1⟩)
      exact ⟨z, hzC, u₀, hu₀C, hu₀p, hp2⟩
  obtain ⟨v_f, hvfC, v_k, hvkC, hvkp, hfk_pos⟩ := hex_edge
  have hsfk : s ≤ transProb P v_f v_k := hs_le.trans (deltaMin_le_transProb G σ γ hfk_pos)
  -- Build `Mc4` directly on `W := ↥C ⊕ Bool` (`inr true = target sink`, `inr false = other sink`).
  let W := ↥C ⊕ Bool
  have : DiscreteMeasurableSpace W :=
    ⟨fun s => ⟨show MeasurableSet (Sum.inl ⁻¹' s) from MeasurableSet.of_discrete, trivial⟩⟩
  let vb : W := Sum.inr true
  let vs : W := Sum.inr false
  let vfW : W := Sum.inl ⟨v_f, hvfC⟩
  let vkW : W := Sum.inl ⟨v_k, hvkC⟩
  let ak := α k
  let akp := α (k + 1)
  have hakp_le_ak : akp ≤ ak := hα_anti (Nat.le_succ k)
  let f4 : W → W → ℝ := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl w =>
        if u.1 = v_f then
          if w.1 = v_k then s * (1 - ak) + (transProb P v_f v_k - s) * (1 - akp)
          else transProb P v_f w.1 * (1 - akp)
        else transProb P u.1 w.1 * (1 - akp)
    | Sum.inl u, Sum.inr true => if u.1 = v_f then s * ak else 0
    | Sum.inl u, Sum.inr false => if u.1 = v_f then (1 - s) * akp else akp
    | Sum.inr true, Sum.inr true => 1
    | Sum.inr false, Sum.inr false => 1
    | _, _ => 0
  have hf4_nn : ∀ a b, 0 ≤ f4 a b := by
    intro a b
    cases a with
    | inl u =>
      cases b with
      | inl w =>
        dsimp only [f4]
        split_ifs
        · have h1 : 0 ≤ s * (1 - ak) :=
          mul_nonneg (le_of_lt hs0) (sub_nonneg.mpr (le_of_lt (hα1 k)))
          have h2 : 0 ≤ (transProb P v_f v_k - s) * (1 - akp) :=
            mul_nonneg (sub_nonneg.mpr hsfk) (sub_nonneg.mpr (le_of_lt (hα1 (k + 1))))
          linarith
        · exact mul_nonneg (transProb_nonneg P _ _) (sub_nonneg.mpr (le_of_lt (hα1 (k + 1))))
        · exact mul_nonneg (transProb_nonneg P _ _) (sub_nonneg.mpr (le_of_lt (hα1 (k + 1))))
      | inr c =>
        cases c <;> dsimp only [f4] <;> split_ifs
        · exact mul_nonneg (sub_nonneg.mpr (le_of_lt hs1)) (le_of_lt (hα0 (k + 1)))
        · exact le_of_lt (hα0 (k + 1))
        · exact mul_nonneg (le_of_lt hs0) (le_of_lt (hα0 k))
        · exact le_rfl
    | inr c =>
      cases c <;> cases b with
      | inl _ => exact le_rfl
      | inr d => cases d <;> norm_num
  have hsumC : ∀ u : ↥C, ∑ w : ↥C, transProb P u.1 w.1 = 1 := by
    intro u
    have h1 := sum_transProb_eq_one P u.1
    have hsub : ∑ w : ↥C, transProb P u.1 w.1 =
      ∑ w : V, if w ∈ C then transProb P u.1 w else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun w _ => w.1)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub, ← h1]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ C
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      by_contra hne
      have hpos : 0 < transProb P u.1 w :=
        lt_of_le_of_ne (transProb_nonneg P u.1 w) hne
      exact hw (isBSCC_closed hC u.1 u.2 w hpos)
  have hf4_sum : ∀ a : W, ∑ b : W, f4 a b = 1 := by
    intro a
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    cases a with
    | inr c => cases c <;> simp [f4]
    | inl u =>
      dsimp only [f4]
      by_cases huf : u.1 = v_f
      · simp only [huf, ↓reduceIte]
        have hsplit : (∑ w : ↥C, if w.1 = v_k then
              s * (1 - ak) + (transProb P v_f v_k - s) * (1 - akp)
            else transProb P v_f w.1 * (1 - akp)) =
            (∑ w : ↥C, transProb P v_f w.1 * (1 - akp)) +
            s * (1 - ak) - s * (1 - akp) := by
          have hpt : s * (1 - ak) - s * (1 - akp) =
              ∑ w : ↥C, if w = ⟨v_k, hvkC⟩ then s * (1 - ak) - s * (1 - akp) else 0 := by simp
          rw [add_sub_assoc, hpt, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : w = ⟨v_k, hvkC⟩
          · subst hw; simp; ring
          · have hne : w.1 ≠ v_k := fun h => hw (Subtype.ext h)
            simp [hw, hne]
        rw [hsplit, ← Finset.sum_mul, hsumC ⟨v_f, hvfC⟩]
        ring
      · simp only [huf, ↓reduceIte, ← Finset.sum_mul, hsumC u]
        ring
  let Mc4 : Cslib.Probability.MarkovChain W := mkMarkovChainReal f4 hf4_nn hf4_sum
  -- Key 1-step lower bound on `reachProb Pt {sink} (.hat w)` for all `w ∈ C`.
  have hother_zero : ∀ y : GadgetVertex V, (y = .win ∨ y = .lose) → y ≠ sink →
      reachProb Pt {sink} y = 0 := by
    intro y hy hne
    have hcl : (mcKernel Pt).IsClosedSet ({y} : Set (GadgetVertex V)) := by
      rw [isClosedSet_iff_transProb]
      intro a ha b hab
      rw [Set.mem_singleton_iff] at ha; rw [ha] at hab
      rcases hy with rfl | rfl
      · rw [transProb_gadgetMC_win] at hab
        split_ifs at hab with hb
        · exact hb
        · linarith
      · rw [transProb_gadgetMC_lose] at hab
        split_ifs at hab with hb
        · exact hb
        · linarith
    refine reachProb_eq_zero_of_notMem_preStar Pt fun hpre => ?_
    obtain ⟨t, ht, hreach⟩ := (mem_preStar_iff Pt {sink} y).mp hpre
    rw [Set.mem_singleton_iff] at ht
    have hmem := (Kernel.isClosedSet_iff_forall_reaches_mem.mp hcl) y rfl t hreach
    rw [Set.mem_singleton_iff] at hmem
    exact hne (hmem.symm.trans ht)
  have hhat_formula : ∀ w : V,
      reachProb Pt {sink} (.hat w) =
        (1 - α (p w)) * reachProb Pt {sink} (.bar w) +
          if (Even k ∧ Even (p w)) ∨ (Odd k ∧ Odd (p w)) then α (p w) else 0 := by
    intro w
    have hne : GadgetVertex.hat w ∉ ({sink} : Set (GadgetVertex V)) := by
      rw [Set.mem_singleton_iff]
      rcases hsink_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
    have hrec := reachProb_eq_sum_of_notMem Pt hne
    rw [sum_gadgetVertex] at hrec
    have h1 : (∑ z : V, transProb Pt (.hat w) (.hat z) * reachProb Pt {sink} (.hat z)) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [transProb_gadgetMC_hat_hat, zero_mul]
    have h2 : ∑ z : V, transProb Pt (.hat w) (.bar z) * reachProb Pt {sink} (.bar z) =
        (1 - α (p w)) * reachProb Pt {sink} (.bar w) := by
      dsimp only [Pt]
      simp_rw [transProb_gadgetMC_hat_bar]; simp
    rw [h1, h2, add_zero] at hrec
    rw [hrec]
    rcases hsink_eq with ⟨hke, rfl⟩ | ⟨hko, rfl⟩
    · rw [reachProb_eq_one_of_mem Pt (Set.mem_singleton .win), mul_one,
        hother_zero .lose (Or.inr rfl) (by intro h; cases h), mul_zero, add_zero,
        transProb_gadgetMC_hat_win]
      have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
      by_cases he : Even (p w) <;> simp [hke, hno, he]
    · rw [reachProb_eq_one_of_mem Pt (Set.mem_singleton .lose), mul_one,
        hother_zero .win (Or.inl rfl) (by intro h; cases h), mul_zero, add_zero,
        transProb_gadgetMC_hat_lose]
      have hne' : ¬ Even k := Nat.not_even_iff_odd.mpr hko
      by_cases ho : Odd (p w) <;> simp [hko, hne', ho]
  have hhat_ge_akp : ∀ w ∈ C,
      (1 - akp) * reachProb Pt {sink} (.bar w) ≤ reachProb Pt {sink} (.hat w) := by
    intro w hwC
    rw [hhat_formula w]
    have hle1 := reachProb_le_one Pt {sink} (.bar w)
    have hnn := reachProb_nonneg Pt {sink} (.bar w)
    by_cases hpw : p w = k
    · have hmatch : (Even k ∧ Even (p w)) ∨ (Odd k ∧ Odd (p w)) := by
        rw [hpw]
        rcases hsink_eq with ⟨hke, _⟩ | ⟨hko, _⟩
        · exact Or.inl ⟨hke, hke⟩
        · exact Or.inr ⟨hko, hko⟩
      simp only [hmatch, ↓reduceIte]
      rw [hpw]
      have h0 : 0 ≤ ak * (1 - reachProb Pt {sink} (.bar w)) :=
        mul_nonneg (le_of_lt (hα0 k)) (by linarith)
      have h1 : 0 ≤ akp * reachProb Pt {sink} (.bar w) := mul_nonneg (le_of_lt (hα0 (k + 1))) hnn
      dsimp only [ak, akp] at h0 h1 ⊢
      linarith
    · have hge : k + 1 ≤ p w := Nat.succ_le_of_lt (lt_of_le_of_ne (hk_min w hwC) (Ne.symm hpw))
      have hαle : α (p w) ≤ akp := hα_anti hge
      have hterm0 : 0 ≤ if (Even k ∧ Even (p w)) ∨ (Odd k ∧ Odd (p w)) then α (p w) else 0 := by
        split_ifs
        · exact le_of_lt (hα0 (p w))
        · exact le_rfl
      have hmul : (1 - akp) * reachProb Pt {sink} (.bar w) ≤
          (1 - α (p w)) * reachProb Pt {sink} (.bar w) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      linarith
  have hhat_vk : reachProb Pt {sink} (.hat v_k) =
    (1 - ak) * reachProb Pt {sink} (.bar v_k) + ak := by
    rw [hhat_formula v_k, hvkp]
    have hmatch : (Even k ∧ Even k) ∨ (Odd k ∧ Odd k) := by
      rcases hsink_eq with ⟨hke, _⟩ | ⟨hko, _⟩
      · exact Or.inl ⟨hke, hke⟩
      · exact Or.inr ⟨hko, hko⟩
    simp only [hmatch, ↓reduceIte, ak]
  -- Superharmonicity: `reachProb Mc4 {vb} (Sum.inl u) ≤ reachProb Pt {sink} (.bar u)`.
  have hMc4_le : ∀ a : W, reachProb Mc4 {vb} a ≤
      match a with
      | Sum.inl u => reachProb Pt {sink} (.bar u.1)
      | Sum.inr true => 1
      | Sum.inr false => 0 := by
    let x : W → ℝ := fun
      | Sum.inl u => reachProb Pt {sink} (.bar u.1)
      | Sum.inr true => 1
      | Sum.inr false => 0
    refine reachProb_le_of_superharmonic Mc4 {vb} x ?_ ?_ ?_
    · intro a; cases a with
      | inl u => exact reachProb_nonneg Pt {sink} (.bar u.1)
      | inr c => cases c <;> norm_num
    · intro a ha; rw [Set.mem_singleton_iff] at ha; rw [ha]
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      cases a with
      | inr c =>
        cases c
        · rw [Fintype.sum_sum_type, Fintype.sum_bool]
          simp [Mc4, transProb_mkMarkovChainReal, f4, x]
        · exact (ha rfl).elim
      | inl u =>
        dsimp only [x]
        have hbar_not : GadgetVertex.bar u.1 ∉ ({sink} : Set (GadgetVertex V)) := by
          rw [Set.mem_singleton_iff]
          rcases hsink_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
        have hbar_rec := reachProb_eq_sum_of_notMem Pt hbar_not
        rw [sum_gadgetVertex] at hbar_rec
        have hz1 : (∑ w : V, transProb Pt (.bar u.1) (.bar w) * reachProb Pt {sink} (.bar w)) = 0 :=
          Finset.sum_eq_zero fun w _ => by
            rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u.1 (fun _ h => by cases h),
              zero_mul]
        have hz2 : transProb Pt (.bar u.1) .win * reachProb Pt {sink} .win = 0 := by
          rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u.1 (fun _ h => by cases h), zero_mul]
        have hz3 : transProb Pt (.bar u.1) .lose * reachProb Pt {sink} .lose = 0 := by
          rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u.1 (fun _ h => by cases h), zero_mul]
        rw [hz1, hz2, hz3, zero_add, add_zero, add_zero] at hbar_rec
        have hbar_C : reachProb Pt {sink} (.bar u.1) =
            ∑ w : ↥C, transProb P u.1 w.1 * reachProb Pt {sink} (.hat w.1) := by
          rw [hbar_rec]
          have hsub : ∑ w : ↥C, transProb P u.1 w.1 * reachProb Pt {sink} (.hat w.1) =
              ∑ w : V, if w ∈ C then transProb P u.1 w * reachProb Pt {sink} (.hat w) else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun w _ => w.1)
              (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hsub]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [Pt]
          rw [transProb_gadgetMC_bar_hat]
          by_cases hw : w ∈ C
          · simp only [hw, ↓reduceIte]; rfl
          · simp only [hw, ↓reduceIte]
            have h0 : transProb P u.1 w = 0 := by
              by_contra hne
              exact hw (isBSCC_closed hC u.1 u.2 w
                (lt_of_le_of_ne (transProb_nonneg P u.1 w) (Ne.symm hne)))
            rw [h0, zero_mul]
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        simp only [Mc4, transProb_mkMarkovChainReal, f4, mul_one, mul_zero, add_zero]
        rw [hbar_C]
        by_cases huf : u.1 = v_f
        · simp only [huf, ↓reduceIte]
          have hpt : s * ak = ∑ w : ↥C, if w = ⟨v_k, hvkC⟩ then s * ak else 0 := by simp
          rw [hpt, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hw : w = ⟨v_k, hvkC⟩
          · subst hw
            simp only [↓reduceIte]
            have hge := hhat_ge_akp v_k hvkC
            have h1 := mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hsfk)
            rw [hhat_vk] at h1 ⊢
            nlinarith
          · have hne : w.1 ≠ v_k := fun h => hw (Subtype.ext h)
            simp only [hw, hne, ↓reduceIte, add_zero]
            calc transProb P v_f w.1 * (1 - akp) * reachProb Pt {sink} (.bar w.1)
                = transProb P v_f w.1 * ((1 - akp) * reachProb Pt {sink} (.bar w.1)) := by ring
              _ ≤ transProb P v_f w.1 * reachProb Pt {sink} (.hat w.1) :=
                  mul_le_mul_of_nonneg_left (hhat_ge_akp w.1 w.2) (transProb_nonneg P v_f w.1)
        · simp only [huf, ↓reduceIte, add_zero]
          refine Finset.sum_le_sum fun w _ => ?_
          calc transProb P u.1 w.1 * (1 - akp) * reachProb Pt {sink} (.bar w.1)
              = transProb P u.1 w.1 * ((1 - akp) * reachProb Pt {sink} (.bar w.1)) := by ring
            _ ≤ transProb P u.1 w.1 * reachProb Pt {sink} (.hat w.1) :=
                mul_le_mul_of_nonneg_left (hhat_ge_akp w.1 w.2) (transProb_nonneg P u.1 w.1)
  -- Apply `lower_bound_sink_reachability` directly to `Mc4` on `(C \ {v_f}) ⊎ {v_f, vs, vb}`.
  let V_set : Finset W := (Finset.univ.image Sum.inl).erase vfW
  let x₂ : ℝ := s * (1 - akp)
  let x₄ : ℝ := s * ak
  let x₅ : ℝ := s * (1 - ak) + (1 - s) * (1 - akp)
  have hx₂0 : 0 < x₂ := mul_pos hs0 (sub_pos.mpr (hα1 (k + 1)))
  have hx₂1 : x₂ < 1 := by
    have h1 : 1 - akp < 1 := by linarith [hα0 (k + 1)]
    nlinarith
  have hx₄0 : 0 < x₄ := mul_pos hs0 (hα0 k)
  have hMc4_vs : transProb Mc4 vs vs = 1 := by simp [Mc4, vs, transProb_mkMarkovChainReal, f4]
  have hMc4_Vvs : ∀ a ∈ V_set, transProb Mc4 a vs = akp := by
    intro a ha
    have hne : a ≠ vfW := (Finset.mem_erase.mp ha).1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
    have huf : u.1 ≠ v_f := fun h => hne (congrArg Sum.inl (Subtype.ext h))
    simp [Mc4, vs, transProb_mkMarkovChainReal, f4, huf]
  have hMc4_Vvb : ∀ a ∈ V_set, transProb Mc4 a vb = 0 := by
    intro a ha
    have hne : a ≠ vfW := (Finset.mem_erase.mp ha).1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
    have huf : u.1 ≠ v_f := fun h => hne (congrArg Sum.inl (Subtype.ext h))
    simp [Mc4, vb, transProb_mkMarkovChainReal, f4, huf]
  have hMc4_Vreach : ∀ a ∈ V_set, 0 < reachProb Mc4 {vb} a := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
    -- Every `u ∈ C` reaches `v_f` inside `C` in `P`, and `Mc4` preserves every positive edge in
    -- `C`.
    have hedge_Mc4 : ∀ (x y : ↥C), 0 < transProb P x.1 y.1 →
        0 < transProb Mc4 (Sum.inl x) (Sum.inl y) := by
      intro x y hxy
      simp only [Mc4, transProb_mkMarkovChainReal, f4]
      split_ifs with h1 h2
      · have h1p : 0 < s * (1 - ak) := mul_pos hs0 (sub_pos.mpr (hα1 k))
        have h2nn : 0 ≤ (transProb P v_f v_k - s) * (1 - akp) :=
          mul_nonneg (sub_nonneg.mpr hsfk) (sub_nonneg.mpr (le_of_lt (hα1 (k + 1))))
        linarith
      · rw [h1] at hxy; exact mul_pos hxy (sub_pos.mpr (hα1 (k + 1)))
      · exact mul_pos hxy (sub_pos.mpr (hα1 (k + 1)))
    have hreach_C : ∀ (x y : ↥C), (mcKernel P).Reaches x.1 y.1 →
        (mcKernel Mc4).Reaches (Sum.inl x) (Sum.inl y) := by
      intro x y hr
      obtain ⟨r, hpos⟩ := (Kernel.reaches_def x.1 y.1).mp hr
      clear hr
      induction r generalizing x with
      | zero =>
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ MeasurableSet.of_discrete] at hpos
        have hxy : x = y := Subtype.ext (by
          by_contra hne
          simp [Set.indicator_of_notMem (show x.1 ∉ ({y.1} : Set V) by simpa using hne)] at hpos)
        exact hxy ▸ Kernel.Reaches.refl _
      | succ r ihr =>
        have hstep_sum : (mcKernel P ^ (r + 1)) x.1 {y.1} =
            ∑ z : V, P x.1 z * (mcKernel P ^ r) z {y.1} := by
          rw [show r + 1 = 1 + r by omega, Kernel.pow_add_apply_singleton, tsum_fintype]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [pow_one, mcKernel_apply, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
        rw [hstep_sum] at hpos
        have hexz : ∃ z : V, 0 < P x.1 z * (mcKernel P ^ r) z {y.1} := by
          by_contra hall
          push Not at hall
          have h0 : ∑ z : V, P x.1 z * (mcKernel P ^ r) z {y.1} = 0 :=
            Finset.sum_eq_zero fun z _ => le_antisymm (hall z) zero_le
          exact ne_of_gt hpos h0
        obtain ⟨z, hz⟩ := hexz
        have hp1 : 0 < transProb P x.1 z :=
          (transProb_pos_iff P x.1 z).mpr (fun h0 => by simp [h0] at hz)
        have hp2 : 0 < (mcKernel P ^ r) z {y.1} := by
          by_contra h0
          have heq0 : (mcKernel P ^ r) z {y.1} = 0 := le_antisymm (not_lt.mp h0) zero_le
          simp [heq0] at hz
        have hzC : z ∈ C := isBSCC_closed hC x.1 x.2 z hp1
        exact (Kernel.reaches_of_pos ((transProb_pos_iff_kernel Mc4 _ _).mp
          (hedge_Mc4 x ⟨z, hzC⟩ hp1))).trans (ihr ⟨z, hzC⟩ hp2)
    have hvf_vb : 0 < transProb Mc4 vfW vb := by
      simp only [Mc4, vfW, vb, transProb_mkMarkovChainReal, f4, ↓reduceIte]
      exact hx₄0
    have hr1 := hreach_C u ⟨v_f, hvfC⟩ (isBSCC_reaches hC u.1 u.2 v_f hvfC)
    have hr2 := Kernel.reaches_of_pos ((transProb_pos_iff_kernel Mc4 vfW vb).mp hvf_vb)
    exact reachProb_pos_of_mem_preStar Mc4 ((mem_preStar_iff Mc4 {vb} (Sum.inl u)).mpr
      ⟨vb, rfl, hr1.trans hr2⟩)
  have hMc4_Vmin : ∀ a ∈ V_set, ∀ b : W, b ∈ (V_set : Set W) ∪ {vfW} →
      0 < transProb Mc4 a b → x₂ ≤ transProb Mc4 a b := by
    intro a ha b hb hpos
    have hne : a ≠ vfW := (Finset.mem_erase.mp ha).1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
    have huf : u.1 ≠ v_f := fun h => hne (congrArg Sum.inl (Subtype.ext h))
    have hb_inl : ∃ w : ↥C, b = Sum.inl w := by
      rcases hb with hbV | rfl
      · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hbV).2
        exact ⟨w, hw.symm⟩
      · exact ⟨⟨v_f, hvfC⟩, rfl⟩
    obtain ⟨w, rfl⟩ := hb_inl
    simp only [Mc4, transProb_mkMarkovChainReal, f4, huf, ↓reduceIte] at hpos ⊢
    have hpuw : 0 < transProb P u.1 w.1 :=
      pos_of_mul_pos_left hpos (sub_nonneg.mpr (le_of_lt (hα1 (k + 1))))
    have hsle := hs_le.trans (deltaMin_le_transProb G σ γ hpuw)
    exact mul_le_mul_of_nonneg_right hsle (sub_nonneg.mpr (le_of_lt (hα1 (k + 1))))
  have hMc4_vf_vb : transProb Mc4 vfW vb = x₄ := by
    simp [Mc4, vfW, vb, transProb_mkMarkovChainReal, f4, x₄]
  have hMc4_vf_stay : transProbSet Mc4 vfW ((V_set : Set W) ∪ {vfW}) = x₅ := by
    have hsum1 := sum_transProb_eq_one Mc4 vfW
    have hEq : transProbSet Mc4 vfW ((V_set : Set W) ∪ {vfW}) +
        transProb Mc4 vfW vb + transProb Mc4 vfW vs = ∑ w : W, transProb Mc4 vfW w := by
      rw [transProbSet_eq_sum]
      have hvb : transProb Mc4 vfW vb = ∑ w : W, if w = vb then transProb Mc4 vfW w else 0 := by
        simp
      have hvs : transProb Mc4 vfW vs = ∑ w : W, if w = vs then transProb Mc4 vfW w else 0 := by
        simp
      rw [hvb, hvs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      cases w with
      | inl z =>
        have h1 : Sum.inl z ∈ (V_set : Set W) ∪ {vfW} := by
          by_cases h : Sum.inl z = vfW
          · exact Or.inr h
          · exact Or.inl (Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨z, Finset.mem_univ _,
            rfl⟩⟩)
        have h2 : (Sum.inl z : W) ≠ vb := Sum.inl_ne_inr
        have h3 : (Sum.inl z : W) ≠ vs := Sum.inl_ne_inr
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
      | inr c =>
        have hnot : (Sum.inr c : W) ∉ (V_set : Set W) ∪ {vfW} := by
          rintro (h | h)
          · obtain ⟨_, _, hc⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
            exact Sum.inl_ne_inr hc
          · exact Sum.inr_ne_inl h
        cases c
        · have hne : (Sum.inr false : W) ≠ vb := fun h => by have := Sum.inr.inj h; cases this
          simp only [hnot, hne, vs, ↓reduceIte, zero_add]
        · have hne : (Sum.inr true : W) ≠ vs := fun h => by have := Sum.inr.inj h; cases this
          simp only [hnot, hne, vb, ↓reduceIte, zero_add, add_zero]
    have hvf_vs : transProb Mc4 vfW vs = (1 - s) * akp := by
      simp [Mc4, vfW, vs, transProb_mkMarkovChainReal, f4]
    rw [hsum1, hMc4_vf_vb, hvf_vs] at hEq
    have hid : x₅ + x₄ + (1 - s) * akp = 1 := by dsimp only [x₄, x₅]; ring
    linarith
  have hlb_Mc4 := lower_bound_sink_reachability Mc4 V_set vfW vs vb
    (Finset.notMem_erase vfW _)
    (fun h => by
      obtain ⟨_, _, hc⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
      exact Sum.inl_ne_inr hc)
    (fun h => by
      obtain ⟨_, _, hc⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
      exact Sum.inl_ne_inr hc)
    (fun h => Sum.inl_ne_inr h) (fun h => Sum.inl_ne_inr h)
    (fun h => by have := Sum.inr.inj h; cases this)
    (fun w => by
      cases w with
      | inl z =>
        by_cases h : Sum.inl z = vfW
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩)
      | inr c =>
        cases c
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl)))
    (le_of_lt (hα0 (k + 1))) hx₂0 hx₂1 hx₄0 hMc4_vs hMc4_Vvs hMc4_Vvb hMc4_Vreach hMc4_Vmin
    hMc4_vf_stay hMc4_vf_vb
  have hcard_le : V_set.card ≤ Fintype.card V - 1 := by
    have h1 : V_set.card = (Finset.univ.image (Sum.inl : ↥C → W)).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨⟨v_f, hvfC⟩, Finset.mem_univ _, rfl⟩)
    have h2 : (Finset.univ.image (Sum.inl : ↥C → W)).card = Fintype.card ↥C := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
    have h3 : Fintype.card ↥C ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  have hanti := sinkLowerBound_antitone_m hcard_le (le_of_lt (hα0 (k + 1))) hx₂0 hx₂1
    (k := x₅) (by
      dsimp only [x₅]
      have h1 : s * (1 - ak) < s := by nlinarith [hs0, hα0 k]
      have h2 : (1 - s) * (1 - akp) < 1 - s := by nlinarith [hs1, hα0 (k + 1)]
      linarith)
    (le_of_lt hx₄0)
  -- Conclude for all `x ∈ pBSCC C` (`bar u` and `hat u`).
  have hbar_lb : ∀ u ∈ C,
      sinkLowerBound (Fintype.card V - 1) akp x₂ x₅ x₄ ≤ reachProb Pt {sink} (.bar u) := by
    intro u huC
    have hmem : Sum.inl ⟨u, huC⟩ ∈ (V_set : Set W) ∪ {vfW} := by
      by_cases h : Sum.inl ⟨u, huC⟩ = vfW
      · exact Or.inr h
      · exact Or.inl (Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨⟨u, huC⟩, Finset.mem_univ _,
        rfl⟩⟩)
    have h1 := hanti.trans (hlb_Mc4 (Sum.inl ⟨u, huC⟩) hmem)
    have h2 := hMc4_le (Sum.inl ⟨u, huC⟩)
    dsimp only at h2
    exact h1.trans h2
  intro x hx
  obtain ⟨u, huC, rfl | rfl⟩ := mem_pBSCC_iff.mp hx
  · have hbar := hbar_lb u huC
    have hnn := reachProb_nonneg Pt {sink} (.bar u)
    have hle1 : 1 - akp ≤ 1 := by linarith [hα0 (k + 1)]
    have hpos1 : 0 ≤ 1 - akp := sub_nonneg.mpr (le_of_lt (hα1 (k + 1)))
    calc (1 - akp) * sinkLowerBound (Fintype.card V - 1) akp x₂ x₅ x₄
        ≤ (1 - akp) * reachProb Pt {sink} (.bar u) := mul_le_mul_of_nonneg_left hbar hpos1
      _ ≤ 1 * reachProb Pt {sink} (.bar u) := mul_le_mul_of_nonneg_right hle1 hnn
      _ = reachProb Pt {sink} (.bar u) := one_mul _
  · have hbar := hbar_lb u huC
    have hpos1 : 0 ≤ 1 - akp := sub_nonneg.mpr (le_of_lt (hα1 (k + 1)))
    exact (mul_le_mul_of_nonneg_left hbar hpos1).trans (hhat_ge_akp u huC)

/-- **Generalized Lemma `lm:formal-wineven` (even case)**: inside any even pBSCC `C̃` with minimum
priority `k` (even), `Pr̃^x(Reach(v_win)) ≥ winEvenBound |V| s (α k) (α (k + 1))`. -/
theorem formal_wineven_even_of_le {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hs_le : s ≤ deltaMin G)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hke : Even k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      winEvenBound (Fintype.card V) s (α k) (α (k + 1)) ≤
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x :=
  formal_bscc_sink_bound G p α hα0 hα1 hα_anti hs0 hs1 hs_le σ γ hC hk_mem hk_min
    .win (Or.inl ⟨hke, rfl⟩)

/-- **Generalized Lemma `lm:formal-wineven` (odd case)**: inside any odd pBSCC `C̃` with minimum
priority `k` (odd), `Pr̃^x(Reach(v_win)) ≤ 1 - winEvenBound |V| s (α k) (α (k + 1))`. -/
theorem formal_wineven_odd_of_le {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hs_le : s ≤ deltaMin G)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hko : Odd k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x ≤
        1 - winEvenBound (Fintype.card V) s (α k) (α (k + 1)) := by
  intro x hx
  have hlose := formal_bscc_sink_bound G p α hα0 hα1 hα_anti hs0 hs1 hs_le σ γ hC hk_mem hk_min
    .lose (Or.inr ⟨hko, rfl⟩) x hx
  linarith [reachProb_gadgetMC_win_add_lose_le_one G p α hα0 hα1 σ γ x]

/-- **Lemma `lm:formal-wineven` (even case, main.tex:972–976)** specialized to `s = δ_min`. -/
theorem formal_wineven_even {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    (hδ1 : deltaMin G < 1) (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hke : Even k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      winEvenBound (Fintype.card V) (deltaMin G) (α k) (α (k + 1)) ≤
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x :=
  formal_wineven_even_of_le G p α hα0 hα1 hα_anti (deltaMin_pos G) hδ1 le_rfl σ γ hC hke
    hk_mem hk_min

/-- **Lemma `lm:formal-wineven` (odd case, main.tex:977–981)** specialized to `s = δ_min`. -/
theorem formal_wineven_odd {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    (hδ1 : deltaMin G < 1) (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hko : Odd k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x ≤
        1 - winEvenBound (Fintype.card V) (deltaMin G) (α k) (α (k + 1)) :=
  formal_wineven_odd_of_le G p α hα0 hα1 hα_anti (deltaMin_pos G) hδ1 le_rfl σ γ hC hko
    hk_mem hk_min

end FormalWinEven

section IntervalBounds

/-- **Lemma `lm:interval` ("Range of Winning Probabilities in the SSG", main.tex:994–1001)**:
If `x, y ∈ (0, 1)` satisfy `Pr̃^{v̄}_{σ,γ}(crossPath) ≥ x`, `Pr̃^w_{σ,γ}(Reach(v_win)) ≥ y` for all
`w` in even pBSCCs, and `Pr̃^w_{σ,γ}(Reach(v_win)) ≤ 1 - y` for all `w` in odd pBSCCs, then:
`y * ℙ^v_{σ,γ}(PA(p)) - y + x * y ≤ ℙ̃^{v̄}_{σ,γ}(Reach(v_win)) ≤ ℙ^v_{σ,γ}(PA(p)) + 1 - x * y`. -/
theorem interval_bounds {V : Type*} [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) (α : ℕ → ℝ)
    (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V)
    {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hcross : x ≤ reachProb (gadgetMC G p α hα0 hα1 σ γ)
      (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v))
    (heven : ∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p),
      y ≤ reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w)
    (hodd : ∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p),
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w ≤ 1 - y) :
    y * winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v - y + x * y ≤
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} (.bar v) ∧
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} (.bar v) ≤
        winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v + 1 - x * y := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let P := inducedMC G σ γ
  let Pt := gadgetMC G p α hα0 hα1 σ γ
  let BE := evenBSCCUnion P p
  let BO := oddBSCCUnion P p
  let pE := pBSCC BE
  let pO := pBSCC BO
  -- Fact 1: `reachProb P BE v + reachProb P BO v = 1`.
  let SE : Set (Set V) :=
    {B : Set V | IsBSCC P B ∧ ∃ k : ℕ, Even k ∧ (∃ u ∈ B, p u = k) ∧ ∀ u ∈ B, k ≤ p u}
  have hSE_sub : SE ⊆ bsccSet P := fun _ h => (mem_bsccSet_iff P _).mpr h.1
  have hSO_eq : bsccSet P \ SE =
      {B : Set V | IsBSCC P B ∧ ∃ k : ℕ, Odd k ∧ (∃ u ∈ B, p u = k) ∧ ∀ u ∈ B, k ≤ p u} := by
    ext B
    simp only [Set.mem_sdiff, mem_bsccSet_iff, Set.mem_ofPred_eq, SE]
    constructor
    · rintro ⟨hB, hnot⟩
      have hBfin : (Finset.univ.filter fun u => u ∈ B).Nonempty := by
        obtain ⟨u, hu⟩ := isBSCC_nonempty hB
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      obtain ⟨u₀, hu₀f, hu₀min⟩ := Finset.exists_min_image _ p hBfin
      have hu₀B : u₀ ∈ B := (Finset.mem_filter.mp hu₀f).2
      have hmin : ∀ u ∈ B, p u₀ ≤ p u := fun u hu =>
        hu₀min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      have hodd : Odd (p u₀) := by
        rw [← Nat.not_even_iff_odd]
        intro he
        exact hnot ⟨hB, p u₀, he, ⟨u₀, hu₀B, rfl⟩, hmin⟩
      exact ⟨hB, p u₀, hodd, ⟨u₀, hu₀B, rfl⟩, hmin⟩
    · rintro ⟨hB, k, hko, ⟨u₁, hu₁, hp₁⟩, hmin⟩
      refine ⟨hB, ?_⟩
      rintro ⟨_, k', hke, ⟨u₂, hu₂, hp₂⟩, hmin'⟩
      have heq : k = k' := le_antisymm (hp₂ ▸ hmin u₂ hu₂) (hp₁ ▸ hmin' u₁ hu₁)
      rw [heq] at hko
      exact Nat.not_odd_iff_even.mpr hke hko
  have hpart1 : reachProb P BE v + reachProb P BO v = 1 := by
    have h := reachProb_bscc_partition P SE hSE_sub v
    have hE : (⋃ L ∈ SE, L) = BE := by ext u; simp [BE, mem_evenBSCCUnion_iff, SE]
    have hO : (⋃ L ∈ bsccSet P \ SE, L) = BO := by
      rw [hSO_eq]; ext u; simp [BO, mem_oddBSCCUnion_iff]
    rw [hE, hO] at h
    exact h
  -- Fact 2: `reachProb Pt pE (.bar v) + reachProb Pt pO (.bar v) = reachProb Pt (pBSCC (bsccUnion
  -- P)) (.bar v)`.
  have hBE_cl : ∀ u ∈ BE, ∀ w : V, 0 < transProb P u w → w ∈ BE := by
    intro u hu w huw
    obtain ⟨B, ⟨hB, hEv⟩, huB⟩ := (mem_evenBSCCUnion_iff P p u).mp hu
    exact (mem_evenBSCCUnion_iff P p w).mpr ⟨B, ⟨hB, hEv⟩, isBSCC_closed hB u huB w huw⟩
  have hBO_cl : ∀ u ∈ BO, ∀ w : V, 0 < transProb P u w → w ∈ BO := by
    intro u hu w huw
    obtain ⟨B, ⟨hB, hOd⟩, huB⟩ := (mem_oddBSCCUnion_iff P p u).mp hu
    exact (mem_oddBSCCUnion_iff P p w).mpr ⟨B, ⟨hB, hOd⟩, isBSCC_closed hB u huB w huw⟩
  have hBE_BO_disj : Disjoint BE BO := by
    rw [Set.disjoint_left]
    intro u huE huO
    obtain ⟨B₁, ⟨hB₁, k₁, hk₁, ⟨x₁, hx₁, hp₁⟩, hm₁⟩, hu₁⟩ := (mem_evenBSCCUnion_iff P p u).mp huE
    obtain ⟨B₂, ⟨hB₂, k₂, hk₂, ⟨x₂, hx₂, hp₂⟩, hm₂⟩, hu₂⟩ := (mem_oddBSCCUnion_iff P p u).mp huO
    have hEq : B₁ = B₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (isBSCC_disjoint hB₁ hB₂ hne) hu₁ hu₂
    subst hEq
    have hk : k₁ = k₂ := le_antisymm (hp₂ ▸ hm₁ x₂ hx₂) (hp₁ ▸ hm₂ x₁ hx₁)
    rw [hk] at hk₁
    exact Nat.not_odd_iff_even.mpr hk₁ hk₂
  have hclosed_union : ∀ (U : Set V), (∀ u ∈ U, ∀ w : V, 0 < transProb P u w → w ∈ U) →
      (mcKernel Pt).IsClosedSet (pBSCC U ∪ {.win, .lose}) := by
    intro U hU
    rw [isClosedSet_iff_transProb]
    intro a ha b hab
    rcases ha with ha | (rfl | rfl)
    · obtain ⟨u, huU, rfl | rfl⟩ := mem_pBSCC_iff.mp ha
      · cases b with
        | hat w =>
          rw [transProb_gadgetMC_bar_hat] at hab
          exact Or.inl (mem_pBSCC_iff.mpr ⟨w, hU u huU w hab, Or.inr rfl⟩)
        | bar w =>
          rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u (fun _ h => by cases h)] at hab
          linarith
        | win =>
          rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u (fun _ h => by cases h)] at hab
          linarith
        | lose =>
          rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u (fun _ h => by cases h)] at hab
          linarith
      · cases b with
        | bar w =>
          rw [transProb_gadgetMC_hat_bar] at hab
          split_ifs at hab with hw
          · exact Or.inl (mem_pBSCC_iff.mpr ⟨w, hw ▸ huU, Or.inl rfl⟩)
          · linarith
        | hat w => rw [transProb_gadgetMC_hat_hat] at hab; linarith
        | win => exact Or.inr (Or.inl rfl)
        | lose => exact Or.inr (Or.inr rfl)
    · rw [transProb_gadgetMC_win] at hab
      split_ifs at hab with hb
      · exact Or.inr (Or.inl hb)
      · linarith
    · rw [transProb_gadgetMC_lose] at hab
      split_ifs at hab with hb
      · exact Or.inr (Or.inr hb)
      · linarith
  have hpart2 : reachProb Pt pE (.bar v) + reachProb Pt pO (.bar v) =
      reachProb Pt (pBSCC (bsccUnion P)) (.bar v) := by
    have hunion : pE ∪ pO = pBSCC (bsccUnion P) := by
      ext z
      simp only [pE, pO, Set.mem_union, mem_pBSCC_iff]
      constructor
      · rintro (⟨u, hu, hz⟩ | ⟨u, hu, hz⟩)
        · obtain ⟨B, ⟨hB, _⟩, huB⟩ := (mem_evenBSCCUnion_iff P p u).mp hu
          exact ⟨u, (mem_bsccUnion_iff P u).mpr ⟨B, (mem_bsccSet_iff P B).mpr hB, huB⟩, hz⟩
        · obtain ⟨B, ⟨hB, _⟩, huB⟩ := (mem_oddBSCCUnion_iff P p u).mp hu
          exact ⟨u, (mem_bsccUnion_iff P u).mpr ⟨B, (mem_bsccSet_iff P B).mpr hB, huB⟩, hz⟩
      · rintro ⟨u, hu, hz⟩
        obtain ⟨B, hBmem, huB⟩ := (mem_bsccUnion_iff P u).mp hu
        by_cases hBE : B ∈ SE
        · exact Or.inl ⟨u, (mem_evenBSCCUnion_iff P p u).mpr ⟨B, hBE, huB⟩, hz⟩
        · have hBO : B ∈ bsccSet P \ SE := ⟨hBmem, hBE⟩
          rw [hSO_eq] at hBO
          exact Or.inr ⟨u, (mem_oddBSCCUnion_iff P p u).mpr ⟨B, hBO, huB⟩, hz⟩
    have hreach_union : reachEvent pE ∪ reachEvent pO = reachEvent (pBSCC (bsccUnion P)) := by
      ext π
      simp only [Set.mem_union, mem_reachEvent_iff, ← hunion]
      exact ⟨fun h => h.elim (fun ⟨n, hn⟩ => ⟨n, Or.inl hn⟩) (fun ⟨n, hn⟩ => ⟨n, Or.inr hn⟩),
        fun ⟨n, hn⟩ => hn.elim (fun h => Or.inl ⟨n, h⟩) (fun h => Or.inr ⟨n, h⟩)⟩
    have hdisj : pathMeasure Pt (.bar v) (reachEvent pE ∩ reachEvent pO) = 0 := by
      have hae : ∀ᵐ π ∂pathMeasure Pt (.bar v), π ∉ reachEvent pE ∩ reachEvent pO := by
        filter_upwards [ae_forall_reaches_pathMeasure Pt (.bar v)] with π hr ⟨hE, hO⟩
        obtain ⟨i, hi⟩ := (mem_reachEvent_iff pE π).mp hE
        obtain ⟨j, hj⟩ := (mem_reachEvent_iff pO π).mp hO
        rcases le_total i j with hij | hji
        · have h := (Kernel.isClosedSet_iff_forall_reaches_mem.mp (hclosed_union BE hBE_cl))
            (π i) (Or.inl hi) (π j) (hr i j hij)
          obtain ⟨u₂, hu₂, h2⟩ := mem_pBSCC_iff.mp hj
          rcases h with h | (h1 | h1)
          · obtain ⟨u₁, hu₁, h1⟩ := mem_pBSCC_iff.mp h
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · have : u₁ = u₂ := by have := h1.symm.trans h2; cases this; rfl
              exact Set.disjoint_left.mp hBE_BO_disj hu₁ (this ▸ hu₂)
            · have := h1.symm.trans h2; cases this
            · have := h1.symm.trans h2; cases this
            · have : u₁ = u₂ := by have := h1.symm.trans h2; cases this; rfl
              exact Set.disjoint_left.mp hBE_BO_disj hu₁ (this ▸ hu₂)
          · rcases h2 with h2 | h2 <;> (have := h1.symm.trans h2; cases this)
          · rcases h2 with h2 | h2 <;> (have := h1.symm.trans h2; cases this)
        · have h := (Kernel.isClosedSet_iff_forall_reaches_mem.mp (hclosed_union BO hBO_cl))
            (π j) (Or.inl hj) (π i) (hr j i hji)
          obtain ⟨u₁, hu₁, h1⟩ := mem_pBSCC_iff.mp hi
          rcases h with h | (h2 | h2)
          · obtain ⟨u₂, hu₂, h2⟩ := mem_pBSCC_iff.mp h
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · have : u₁ = u₂ := by have := h1.symm.trans h2; cases this; rfl
              exact Set.disjoint_left.mp hBE_BO_disj hu₁ (this ▸ hu₂)
            · have := h1.symm.trans h2; cases this
            · have := h1.symm.trans h2; cases this
            · have : u₁ = u₂ := by have := h1.symm.trans h2; cases this; rfl
              exact Set.disjoint_left.mp hBE_BO_disj hu₁ (this ▸ hu₂)
          · rcases h1 with h1 | h1 <;> (have := h2.symm.trans h1; cases this)
          · rcases h1 with h1 | h1 <;> (have := h2.symm.trans h1; cases this)
      have h0 := ae_iff.mp hae
      simpa using h0
    have hadd := measureReal_union_add_inter (μ := pathMeasure Pt (.bar v))
      (s := reachEvent pE) (t := reachEvent pO) (measurableSet_reachEvent pO)
    have h0r : (pathMeasure Pt (.bar v)).real (reachEvent pE ∩ reachEvent pO) = 0 := by
      simp [Measure.real, hdisj]
    rw [reachProb_eq, reachProb_eq, reachProb_eq, ← hreach_union]
    linarith
  -- Fact 3: `reachProb Pt (pBSCC U) (.bar v) ≤ reachProb P U v` for any `U ⊆ V`.
  have hle_orig : ∀ U : Set V, reachProb Pt (pBSCC U) (.bar v) ≤ reachProb P U v := by
    intro U
    let f : GadgetVertex V → ℝ := fun
      | .bar u => reachProb P U u
      | .hat u => reachProb P U u
      | .win => 0
      | .lose => 0
    have hf := reachProb_le_of_superharmonic Pt (pBSCC U) f
      (fun z => by cases z <;> simp [f, reachProb_nonneg])
      (fun z hz => by
        obtain ⟨u, huU, rfl | rfl⟩ := mem_pBSCC_iff.mp hz <;>
          simp [f, reachProb_eq_one_of_mem P huU])
      (fun z hz => by
        cases z with
        | bar u =>
          have huU : u ∉ U := fun h => hz (mem_pBSCC_iff.mpr ⟨u, h, Or.inl rfl⟩)
          rw [sum_gadgetVertex]
          have h1 : (∑ w : V, transProb Pt (.bar u) (.bar w) * f (.bar w)) = 0 :=
            Finset.sum_eq_zero fun w _ => by
              rw [transProb_gadgetMC_bar_nonhat G p α hα0 hα1 σ γ u (fun _ h => by cases h),
                zero_mul]
          rw [h1]
          dsimp only [Pt]
          simp only [f, zero_add, mul_zero, add_zero, transProb_gadgetMC_bar_hat]
          rw [← reachProb_eq_sum_of_notMem P huU]
        | hat u =>
          rw [sum_gadgetVertex]
          have h1 : (∑ w : V, transProb Pt (.hat u) (.hat w) * f (.hat w)) = 0 :=
            Finset.sum_eq_zero fun w _ => by rw [transProb_gadgetMC_hat_hat, zero_mul]
          rw [h1]
          dsimp only [Pt]
          simp only [f, add_zero, mul_zero, transProb_gadgetMC_hat_bar]
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hle1 : 1 - α (p u) ≤ 1 := by linarith [hα0 (p u)]
          nlinarith [reachProb_nonneg P U u]
        | win =>
          dsimp only [Pt]
          simp [f, transProb_gadgetMC_win]
        | lose =>
          dsimp only [Pt]
          simp [f, transProb_gadgetMC_lose])
      (.bar v)
    exact hf
  have hleE : reachProb Pt pE (.bar v) ≤ reachProb P BE v := hle_orig BE
  have hleO : reachProb Pt pO (.bar v) ≤ reachProb P BO v := hle_orig BO
  -- Fact 4: `y * reachProb Pt pE (.bar v) ≤ reachProb Pt {.win} (.bar v)` and
  -- `y * reachProb Pt pO (.bar v) ≤ 1 - reachProb Pt {.win} (.bar v)`.
  have hcondE : y * reachProb Pt pE (.bar v) ≤ reachProb Pt {.win} (.bar v) := by
    have hk : ∀ (k : ℕ) (z : GadgetVertex V),
        y * reachProbLe Pt pE k z ≤ reachProb Pt {.win} z := by
      intro k
      induction k with
      | zero =>
        intro z
        by_cases hz : z ∈ pE
        · rw [reachProbLe_zero_of_mem Pt hz, mul_one]; exact heven z hz
        · rw [reachProbLe_zero_of_notMem Pt hz, mul_zero]; exact reachProb_nonneg Pt _ z
      | succ k ih =>
        intro z
        by_cases hz : z ∈ pE
        · rw [reachProbLe_succ_of_mem Pt hz, mul_one]; exact heven z hz
        · rw [reachProbLe_succ_of_notMem Pt hz k, Finset.mul_sum]
          by_cases hzw : z = .win
          · subst hzw
            rw [reachProb_eq_one_of_mem Pt (Set.mem_singleton .win)]
            have hle : ∑ u : GadgetVertex V, y * (transProb Pt .win u * reachProbLe Pt pE k u) ≤
                ∑ u : GadgetVertex V, transProb Pt .win u * 1 := by
              refine Finset.sum_le_sum fun u _ => ?_
              have hr1 : reachProbLe Pt pE k u ≤ 1 := by
                have _ : IsProbabilityMeasure (pathMeasure Pt u) :=
                  pathMeasure_isProbabilityMeasure Pt u
                rw [reachProbLe_eq, Measure.real]
                exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
              have hr0 : 0 ≤ reachProbLe Pt pE k u := reachProbLe_nonneg Pt pE k u
              have hmul : y * reachProbLe Pt pE k u ≤ 1 := by nlinarith
              calc y * (transProb Pt .win u * reachProbLe Pt pE k u)
                  = transProb Pt .win u * (y * reachProbLe Pt pE k u) := by ring
                _ ≤ transProb Pt .win u * 1 :=
                    mul_le_mul_of_nonneg_left hmul (transProb_nonneg Pt .win u)
            calc ∑ u : GadgetVertex V, y * (transProb Pt .win u * reachProbLe Pt pE k u)
                ≤ ∑ u : GadgetVertex V, transProb Pt .win u * 1 := hle
              _ = 1 := by simp [sum_transProb_eq_one]
          · rw [reachProb_eq_sum_of_notMem Pt (by simpa using hzw)]
            refine Finset.sum_le_sum fun u _ => ?_
            calc y * (transProb Pt z u * reachProbLe Pt pE k u)
                = transProb Pt z u * (y * reachProbLe Pt pE k u) := by ring
              _ ≤ transProb Pt z u * reachProb Pt {.win} u :=
                  mul_le_mul_of_nonneg_left (ih u) (transProb_nonneg Pt z u)
    exact le_of_tendsto ((tendsto_reachProbLe Pt pE (.bar v)).const_mul y)
      (Filter.Eventually.of_forall fun k => hk k (.bar v))
  have hcondO : y * reachProb Pt pO (.bar v) ≤ 1 - reachProb Pt {.win} (.bar v) := by
    have hwin_pO : ∀ k : ℕ, reachProbLe Pt pO k .win = 0 := by
      intro k
      induction k with
      | zero =>
        exact reachProbLe_zero_of_notMem Pt fun h => by
          obtain ⟨_, _, h1 | h1⟩ := mem_pBSCC_iff.mp h <;> cases h1
      | succ k ih =>
        have hnot : GadgetVertex.win ∉ pO := fun h => by
          obtain ⟨_, _, h1 | h1⟩ := mem_pBSCC_iff.mp h <;> cases h1
        rw [reachProbLe_succ_of_notMem Pt hnot k]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [transProb_gadgetMC_win]
        split_ifs with hu
        · subst hu; rw [ih, mul_zero]
        · rw [zero_mul]
    have hk : ∀ (k : ℕ) (z : GadgetVertex V),
        y * reachProbLe Pt pO k z ≤ 1 - reachProb Pt {.win} z := by
      intro k
      induction k with
      | zero =>
        intro z
        by_cases hz : z ∈ pO
        · rw [reachProbLe_zero_of_mem Pt hz, mul_one]; linarith [hodd z hz]
        · rw [reachProbLe_zero_of_notMem Pt hz, mul_zero]; linarith [reachProb_le_one Pt {.win} z]
      | succ k ih =>
        intro z
        by_cases hz : z ∈ pO
        · rw [reachProbLe_succ_of_mem Pt hz, mul_one]; linarith [hodd z hz]
        · by_cases hzw : z = .win
          · subst hzw
            rw [hwin_pO (k + 1), mul_zero, reachProb_eq_one_of_mem Pt (Set.mem_singleton .win),
              sub_self]
          · rw [reachProbLe_succ_of_notMem Pt hz k, Finset.mul_sum,
              reachProb_eq_sum_of_notMem Pt (by simpa using hzw)]
            have h1 : 1 - ∑ u : GadgetVertex V, transProb Pt z u * reachProb Pt {.win} u =
                ∑ u : GadgetVertex V, transProb Pt z u * (1 - reachProb Pt {.win} u) := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_transProb_eq_one]
            rw [h1]
            refine Finset.sum_le_sum fun u _ => ?_
            calc y * (transProb Pt z u * reachProbLe Pt pO k u)
                = transProb Pt z u * (y * reachProbLe Pt pO k u) := by ring
              _ ≤ transProb Pt z u * (1 - reachProb Pt {.win} u) :=
                  mul_le_mul_of_nonneg_left (ih u) (transProb_nonneg Pt z u)
    exact le_of_tendsto ((tendsto_reachProbLe Pt pO (.bar v)).const_mul y)
      (Filter.Eventually.of_forall fun k => hk k (.bar v))
  rw [winProb_parityObjective_pureMemoryless G σ γ p v]
  have hBE_nn : 0 ≤ reachProb P BE v := reachProb_nonneg P BE v
  constructor <;> nlinarith

end IntervalBounds

end

end Papers.arxiv_2506_06223
