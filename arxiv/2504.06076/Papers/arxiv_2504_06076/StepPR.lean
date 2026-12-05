module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.StepPPairPlus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 7.2 Extension Sets $T_{i+1}$ and $R_{i+1}$ for $\mathcal{P}_{i+1}$

This module formalizes, in Lean with standard axioms, the Section 7.2 step decomposition for
$T_{i+1}(x, uv)$, shared coordinate-flip helpers, and the one-step concentration bound for
$R_{i+1}(x, uv)$ in Dhruv Mubayi and Nicholas Spanier, *"$K_4^-$-free triple systems without large
stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Section 7.2 (`setT` step decomposition and bridge)**:
  `setT_sdiff_subset`, `setT_sdiff_eq`, `card_setT_le_of_eventPPair`.
- **Section 7.2 (`setR` one-step tail bound)**:
  `stepCoin_setR_gt_le`.

## Source correspondence

- Section 7.2, `T_{i+1}(x, uv)` (`main.tex` lines 729–751, Eq. `\ref{eqn: Tchange}`):
  `setT_sdiff_subset`, `setT_sdiff_eq`, `card_setT_le_of_eventPPair`.
- Section 7.2, `R_{i+1}(x, uv)` (`main.tex` lines 753–796): `stepCoin_setR_gt_le`.

## Formalization Notes

None affecting `setT` or `setR` truth. In `main.tex` line 774, the expansion of
$(q_{i+1}/q_i - 5\sigma^{3/2} q_i)^2$ wrote coefficient $-5$ rather than $-10$ on the middle cross
term, and line 794 wrote $16/200 = 4/25$ rather than $2/25$; the stated expectation bound
$q_{i+1}^2 N - 4\sigma^{3/2} q_i^3 N$ and superpolynomial tail hold cleanly.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076
/-! ### 1. Shared Monotonicity, Coordinate-Flip, and Analytic Helpers -/

section StepPHelpers

/-- State validity is preserved by `coinToNextState`. -/
lemma isValidState_coinToNextState {N : ℕ} {st : NibbleState N} (hst : IsValidState N st)
    (z : StepCoin st) : IsValidState N (coinToNextState st z) := by
  rw [coinToNextState_def]
  exact isValidState_nextState hst (gammaFromCoin st z) (yFromCoin st z)

/-- Monotonicity of `gammaFromCoin`, `yFromCoin`, and `closedOne` under Boolean coin order. -/
lemma gamma_y_closedOne_mono {N : ℕ} (st : NibbleState N)
    {z₁ z₂ : StepCoin st} (hzz : z₁ ≤ z₂) :
    gammaFromCoin st z₁ ⊆ gammaFromCoin st z₂ ∧
    yFromCoin st z₁ ⊆ yFromCoin st z₂ ∧
    closedOne st.picked st.openEdges (gammaFromCoin st z₁) ⊆
      closedOne st.picked st.openEdges (gammaFromCoin st z₂) := by
  have hsub_g : gammaFromCoin st z₁ ⊆ gammaFromCoin st z₂ := fun e he ↦ by
    rcases mem_gammaFromCoin_iff.mp he with ⟨heO, hz1⟩
    have hle := hzz (Sum.inl ⟨e, heO⟩); rw [hz1] at hle
    refine mem_gammaFromCoin_iff.mpr ⟨heO, ?_⟩
    cases h : z₂ (Sum.inl ⟨e, heO⟩)
    · rw [h] at hle; exact absurd (hle rfl) Bool.false_ne_true
    · rfl
  have hsub_y : yFromCoin st z₁ ⊆ yFromCoin st z₂ := fun e he ↦ by
    rcases mem_yFromCoin_iff.mp he with ⟨heO, hz1⟩
    have hle := hzz (Sum.inr ⟨e, heO⟩); rw [hz1] at hle
    refine mem_yFromCoin_iff.mpr ⟨heO, ?_⟩
    cases h : z₂ (Sum.inr ⟨e, heO⟩)
    · rw [h] at hle; exact absurd (hle rfl) Bool.false_ne_true
    · rfl
  refine ⟨hsub_g, hsub_y, fun e he ↦ ?_⟩
  rcases mem_closedOne_iff.mp he with ⟨heO, g, hg⟩
  rcases mem_inter.mp hg with ⟨hgS, hgG⟩
  exact mem_closedOne_iff.mpr ⟨heO, g, mem_inter.mpr ⟨hgS, hsub_g hgG⟩⟩

/-- Flipping a single `Γ` coordinate `e` can change closure status only for `f₀ ∈ sHat e`. -/
lemma mem_sHat_of_closedOne_flip {N : ℕ} {st : NibbleState N}
    {e : ↥st.openEdges} {w w' : StepCoin st} (hww' : ∀ β, β ≠ Sum.inl e → w β = w' β)
    {f₀ : Finset (Fin N)} (hfO : f₀ ∈ st.openEdges)
    (hf_not : f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪ yFromCoin st w)
    (hf_in : f₀ ∈ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪ yFromCoin st w') :
    f₀ ∈ sHat st.picked st.openEdges e.1 := by
  have hwy : yFromCoin st w = yFromCoin st w' := by
    ext g; simp only [mem_yFromCoin_iff]
    exact exists_congr fun hg ↦ by rw [hww' (Sum.inr ⟨g, hg⟩) (by simp)]
  rw [← hwy] at hf_in
  rcases mem_union.mp hf_in with hf_c1 | hf_y
  · rcases (mem_closedOne_iff.mp hf_c1).2 with ⟨g, hg⟩
    rcases mem_inter.mp hg with ⟨hgS, hgG⟩
    have hg_eq : g = e.1 := by
      by_contra hne
      rcases mem_gammaFromCoin_iff.mp hgG with ⟨hgO, hwg⟩
      have hwg' : w (Sum.inl ⟨g, hgO⟩) = true := by
        rw [hww' (Sum.inl ⟨g, hgO⟩) (fun heq ↦ hne (congrArg Subtype.val (Sum.inl.inj heq))), hwg]
      exact hf_not (mem_union_left _ (mem_closedOne_iff.mpr ⟨hfO, g,
        mem_inter.mpr ⟨hgS, mem_gammaFromCoin_iff.mpr ⟨hgO, hwg'⟩⟩⟩))
    rw [hg_eq] at hgS; exact (mem_sHat_comm hfO e.2).mp hgS
  · exact absurd (mem_union_right _ hf_y) hf_not

/-- Flipping a single `Y` coordinate `e` can change closure status only for `e` itself. -/
lemma eq_of_y_flip {N : ℕ} {st : NibbleState N}
    {e : ↥st.openEdges} {w w' : StepCoin st} (hww' : ∀ β, β ≠ Sum.inr e → w β = w' β)
    {f₀ : Finset (Fin N)}
    (hf_not : f₀ ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪ yFromCoin st w)
    (hf_in : f₀ ∈ closedOne st.picked st.openEdges (gammaFromCoin st w') ∪ yFromCoin st w') :
    f₀ = e.1 := by
  have hwg : gammaFromCoin st w = gammaFromCoin st w' := by
    ext g; simp only [mem_gammaFromCoin_iff]
    exact exists_congr fun hg ↦ by rw [hww' (Sum.inl ⟨g, hg⟩) (by simp)]
  rw [← hwg] at hf_in
  rcases mem_union.mp hf_in with hf_c1 | hf_y
  · exact absurd (mem_union_left _ hf_c1) hf_not
  · rcases mem_yFromCoin_iff.mp hf_y with ⟨hfO, hwf⟩
    by_contra hne
    have hwf' : w (Sum.inr ⟨f₀, hfO⟩) = true := by
      rw [hww' (Sum.inr ⟨f₀, hfO⟩) (fun heq ↦ hne (congrArg Subtype.val (Sum.inr.inj heq))), hwf]
    exact hf_not (mem_union_right _ (mem_yFromCoin_iff.mpr ⟨hfO, hwf'⟩))

/-- Bounds `|#A - #B|` by `C` when both symmetric-difference pieces have size at most `C`. -/
lemma abs_card_sub_le_of_sdiff_le {α : Type*} [DecidableEq α] (A B : Finset α) {C : ℝ}
    (hAB : (#(A \ B) : ℝ) ≤ C) (hBA : (#(B \ A) : ℝ) ≤ C) :
    |(#A : ℝ) - (#B : ℝ)| ≤ C := by
  have h1 : (#A : ℝ) ≤ (#B : ℝ) + (#(A \ B) : ℝ) := by
    have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦
      if h : x ∈ B then mem_union_left _ h else mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le B (A \ B))
  have h2 : (#B : ℝ) ≤ (#A : ℝ) + (#(B \ A) : ℝ) := by
    have hsub : B ⊆ A ∪ (B \ A) := fun x hx ↦
      if h : x ∈ A then mem_union_left _ h else mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le A (B \ A))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sum of squared `Y`-indicators weighted by `stepCoinParam` over `J ⊆ st.openEdges`. -/
lemma sum_inr_indicator_stepCoinParam_le {N i : ℕ} (hN : 3 ≤ N) {st : NibbleState N}
    {J : Finset (Finset (Fin N))} (hJ_sub : J ⊆ st.openEdges)
    (hpHat : ∀ s : ℕ, pHatParam N i s ≤ qTraj N i) :
    (∑ e : ↥st.openEdges,
        (if e.1 ∈ J then (1 : ℝ) else 0) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ)) ≤
      (#J : ℝ) * qTraj N i := by
  have hterm : ∀ e : ↥st.openEdges,
      (if e.1 ∈ J then (1 : ℝ) else 0) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ) ≤
        (if e.1 ∈ J then (1 : ℝ) else 0) * qTraj N i := fun e ↦ by
    rw [coe_stepCoinParam_inr hN, show (if e.1 ∈ J then (1 : ℝ) else 0) ^ 2 =
      if e.1 ∈ J then 1 else 0 by split_ifs <;> norm_num]
    exact mul_le_mul_of_nonneg_left (hpHat _) (by split_ifs <;> norm_num)
  refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_coe_sort st.openEdges (fun e ↦ if e ∈ J then (1 : ℝ) else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hJ_sub]
  simp

/-- Expectation of a `{0, 1}`-indicator equals `(μ.real {z | P z})`. -/
lemma integral_ite_one_zero_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) (P : Ω → Prop) [DecidablePred P] :
    (∫ z, (if P z then (1 : ℝ) else 0) ∂μ) = μ.real {z | P z} := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet {z | P z})]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : P z
  · rw [ite_eq_left hz, Set.indicator_of_mem hz, Pi.one_apply]
  · rw [ite_eq_right hz, Set.indicator_of_notMem hz]

/-- Erasing `d` from `{a, b, d}` leaves `{a, b}` when `a ≠ d` and `b ≠ d`. -/
lemma erase_third_of_triple {V : Type*} [DecidableEq V] {a b d : V}
    (had : a ≠ d) (hbd : b ≠ d) :
    ({a, b, d} : Finset V).erase d = {a, b} := by
  ext y; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd rfl hne]
  · rintro (rfl | rfl)
    exacts [⟨had, Or.inl rfl⟩, ⟨hbd, Or.inr (Or.inl rfl)⟩]

/-- Lower bound `sigmaParam N ≤ piTraj N i` for all steps `i`. -/
lemma sigmaParam_le_piTraj (N i : ℕ) : sigmaParam N ≤ piTraj N i := by
  rw [← piTraj_zero N]; exact monotone_piTraj N (Nat.zero_le i)

/-- `⌈exp C⌉ ≤ N` implies `C ≤ log N`. -/
lemma log_ge_of_ceil_exp_le {C : ℝ} {N : ℕ} (h : Nat.ceil (Real.exp C) ≤ N) :
    C ≤ Real.log (N : ℝ) := by
  simpa using Real.log_le_log (Real.exp_pos C) ((Nat.le_ceil _).trans (by exact_mod_cast h))

/-- Identity `σ ^ (3 / 2) = σ * √σ` for `2 ≤ N`. -/
lemma rpow_three_halves_sigmaParam {N : ℕ} (hN : 2 ≤ N) :
    (sigmaParam N) ^ (3 / 2 : ℝ) = sigmaParam N * Real.sqrt (sigmaParam N) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (sigmaParam_pos hN),
    Real.rpow_one, Real.sqrt_eq_rpow]

private lemma inv_one_sub_pow_le {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hm0 : 0 ≤ m) (hpm : p * m ≤ 1 / 2) (hp_half : p ≤ 1 / 2) :
    (1 - p) ^ (-m) ≤ 1 + 4 * p * m := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_le : -Real.log (1 - p) ≤ 2 * p := by
    have h1_le : (1 - p)⁻¹ ≤ 1 + 2 * p :=
      (inv_le_iff_one_le_mul₀' h1p_pos).mpr (by nlinarith)
    have h2_le : 1 + 2 * p ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
    have hlog_inv := Real.log_le_log (inv_pos.mpr h1p_pos) (h1_le.trans h2_le)
    rwa [Real.log_inv, Real.log_exp] at hlog_inv
  have hexp_le : (1 - p) ^ (-m) ≤ Real.exp (2 * p * m) := by
    rw [Real.rpow_def_of_pos h1p_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * p * m) (by positivity : 0 ≤ 2 * p * m)
    (by ring : (1 - 2 * p * m) + 2 * p * m = 1)
  simp only [smul_eq_mul, Real.exp_zero, mul_one, mul_zero, zero_add] at hconv
  have h3 : 1 - 2 * p * m + 2 * p * m * Real.exp 1 ≤ 1 + 4 * p * m := by
    nlinarith [Real.exp_one_lt_d9, mul_nonneg hp0 hm0]
  exact hexp_le.trans (hconv.trans h3)

end StepPHelpers

/-! ### 2. Section 7.2: Step Decomposition and `eventPPair` Bridge for `setT` -/

section BoundSetT

/-- One-step increment inclusion for `setT`: every vertex
`w ∈ setT (coinToNextState st z) x u v \ setT st x u v` comes either from `setR st x u v` with
both `xuw, xvw ∈ Γ_{i+1}` or from `setS st x u v` with `xuw ∈ Γ_{i+1} ∨ xvw ∈ Γ_{i+1}`. -/
theorem setT_sdiff_subset {N : ℕ} {st : NibbleState N} (z : StepCoin st) (x u v : Fin N) :
    setT (coinToNextState st z) x u v \ setT st x u v ⊆
      ((setR st x u v).filter fun w ↦
          tripleEdge x u w ∈ gammaFromCoin st z ∧ tripleEdge x v w ∈ gammaFromCoin st z) ∪
      ((setS st x u v).filter fun w ↦
          tripleEdge x u w ∈ gammaFromCoin st z ∨ tripleEdge x v w ∈ gammaFromCoin st z) := by
  intro w hw
  rcases mem_sdiff.mp hw with ⟨hw_next, hw_old⟩
  rcases mem_setT_iff.mp hw_next with ⟨hw_not, hu_next, hv_next⟩
  rw [coinToNextState_picked, mem_union] at hu_next hv_next
  rcases hu_next with huP | huG <;> rcases hv_next with hvP | hvG
  · exact absurd (mem_setT_iff.mpr ⟨hw_not, huP, hvP⟩) hw_old
  · exact mem_union_right _ (mem_filter.mpr
      ⟨mem_setS_iff.mpr ⟨hw_not, Or.inr ⟨huP, gammaFromCoin_subset st z hvG⟩⟩, Or.inr hvG⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨mem_setS_iff.mpr ⟨hw_not, Or.inl ⟨gammaFromCoin_subset st z huG, hvP⟩⟩, Or.inl huG⟩)
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mem_setR_iff.mpr ⟨hw_not, gammaFromCoin_subset st z huG, gammaFromCoin_subset st z hvG⟩,
        huG, hvG⟩)

/-- Exact one-step increment decomposition for `setT` on any valid state `st`. -/
theorem setT_sdiff_eq {N : ℕ} {st : NibbleState N} (hst : IsValidState N st)
    (z : StepCoin st) (x u v : Fin N) :
    setT (coinToNextState st z) x u v \ setT st x u v =
      ((setR st x u v).filter fun w ↦
          tripleEdge x u w ∈ gammaFromCoin st z ∧ tripleEdge x v w ∈ gammaFromCoin st z) ∪
      ((setS st x u v).filter fun w ↦
          tripleEdge x u w ∈ gammaFromCoin st z ∨ tripleEdge x v w ∈ gammaFromCoin st z) := by
  refine Subset.antisymm (setT_sdiff_subset z x u v) fun w hw ↦ ?_
  rcases mem_union.mp hw with hwR | hwS
  · rcases mem_filter.mp hwR with ⟨hwR_mem, huG, hvG⟩
    rcases mem_setR_iff.mp hwR_mem with ⟨hw_not, huO, _⟩
    refine mem_sdiff.mpr ⟨mem_setT_iff.mpr ⟨hw_not, ?_, ?_⟩, fun hold ↦
      disjoint_left.mp hst.disjoint_picked_openEdges (mem_setT_iff.mp hold).2.1 huO⟩
    · rw [coinToNextState_picked]; exact mem_union_right _ huG
    · rw [coinToNextState_picked]; exact mem_union_right _ hvG
  · rcases mem_filter.mp hwS with ⟨hwS_mem, hG_or⟩
    rcases mem_setS_iff.mp hwS_mem with ⟨hw_not, ⟨huO, hvP⟩ | ⟨huP, hvO⟩⟩
    · have huG : tripleEdge x u w ∈ gammaFromCoin st z := hG_or.resolve_right fun hvG ↦
        disjoint_left.mp hst.disjoint_picked_openEdges hvP (gammaFromCoin_subset st z hvG)
      refine mem_sdiff.mpr ⟨mem_setT_iff.mpr ⟨hw_not, ?_, ?_⟩, fun hold ↦
        disjoint_left.mp hst.disjoint_picked_openEdges (mem_setT_iff.mp hold).2.1 huO⟩
      · rw [coinToNextState_picked]; exact mem_union_right _ huG
      · rw [coinToNextState_picked]; exact mem_union_left _ hvP
    · have hvG : tripleEdge x v w ∈ gammaFromCoin st z := hG_or.resolve_left fun huG ↦
        disjoint_left.mp hst.disjoint_picked_openEdges huP (gammaFromCoin_subset st z huG)
      refine mem_sdiff.mpr ⟨mem_setT_iff.mpr ⟨hw_not, ?_, ?_⟩, fun hold ↦
        disjoint_left.mp hst.disjoint_picked_openEdges (mem_setT_iff.mp hold).2.2 hvO⟩
      · rw [coinToNextState_picked]; exact mem_union_left _ huP
      · rw [coinToNextState_picked]; exact mem_union_right _ hvG

/-- Deterministic implication `\widetilde{\mathcal{P}}_j \Rightarrow |T_j(x, uv)| \le j (\log N)^9`
for every triple `#(tripleEdge x u v) = 3` on a valid state `st`. -/
theorem card_setT_le_of_eventPPair {N j : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hPPair : eventPPair N j st)
    {x u v : Fin N} (hc : #(tripleEdge x u v) = 3) :
    (#(setT st x u v) : ℝ) ≤ (j : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
  rcases card_tripleEdge_eq_three_iff.mp hc with ⟨hxu, hxv, huv⟩
  rw [setT_eq_inter_pairNeighbors hst.picked_subset x u v]
  refine hPPair x u x v hxu hxv fun heq ↦ ?_
  have hu_mem : u ∈ ({x, v} : Finset (Fin N)) := heq ▸ mem_insert_of_mem (mem_singleton_self u)
  rcases mem_insert.mp hu_mem with hux | huv'
  · exact hxu hux.symm
  · exact huv (mem_singleton.mp huv')

end BoundSetT

/-! ### 3. Section 7.2: Expectation and Concentration for `setR` -/

section BoundSetR

private lemma card_sHat_inter_sHat_le {N i : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hPPair : eventPPair N i st)
    {x u v w : Fin N} (hc : #(tripleEdge x u v) = 3) (hw : w ∈ setR st x u v) :
    (#(sHat st.picked st.openEdges (tripleEdge x u w) ∩
        sHat st.picked st.openEdges (tripleEdge x v w)) : ℝ) ≤
      4 + 4 * (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
  classical
  rcases card_tripleEdge_eq_three_iff.mp hc with ⟨hxu, hxv, huv⟩
  have hw_not := (mem_setR_iff.mp hw).1
  simp only [mem_insert, mem_singleton, not_or] at hw_not
  rcases hw_not with ⟨hwu, hwv, hwx⟩
  set Q : Finset (Fin N) := {x, u, v, w}
  set I_set := sHat st.picked st.openEdges (tripleEdge x u w) ∩
    sHat st.picked st.openEdges (tripleEdge x v w)
  set P_xx := pairNeighbors st.picked x u ∩ pairNeighbors st.picked x v
  set P_xw := pairNeighbors st.picked x u ∩ pairNeighbors st.picked w v
  set P_wx := pairNeighbors st.picked w u ∩ pairNeighbors st.picked x v
  set P_ww := pairNeighbors st.picked w u ∩ pairNeighbors st.picked w v
  have hside : ∀ {y₀ : Fin N} {g : Finset (Fin N)} {z' : Fin N},
      x ≠ y₀ → w ≠ y₀ → y₀ ∈ Q → z' ∈ g → z' ∉ Q →
      g ∈ sHat st.picked st.openEdges (tripleEdge x y₀ w) →
      ∃ a b : Fin N, a ≠ b ∧ g = {a, b, z'} ∧ g.erase z' = {a, b} ∧
        ({a, b} : Finset (Fin N)) ⊆ tripleEdge x y₀ w ∧
        (g.erase z' = {x, w} → (a = x ∨ a = w) ∧ z' ∈ pairNeighbors st.picked a y₀) := by
    intro y₀ g z' hxy₀ hwy₀ hy₀Q hz'g hz'Q hgS
    have hz'Q' : z' ≠ x ∧ z' ≠ u ∧ z' ≠ v ∧ z' ≠ w := by
      simpa only [Q, mem_insert, mem_singleton, not_or] using hz'Q
    have hf_sub : tripleEdge x y₀ w ⊆ Q := fun t ht ↦ by
      rcases mem_tripleEdge_iff.mp ht with rfl | rfl | rfl <;> [simp [Q]; exact hy₀Q; simp [Q]]
    rcases mem_sHat_iff.mp hgS with ⟨_, h, hh_P, htr⟩
    obtain ⟨a, b, c, d, hab, _, had, _, hbd, _, hf_eq, hg_eq, hh_eq⟩ :=
      isK4MinusTriple_iff_exists_vertices.mp htr
    have hd_eq : d = z' := by
      have hz_mem : z' ∈ ({a, b, d} : Finset (Fin N)) := hg_eq ▸ hz'g
      rcases mem_insert.mp hz_mem with rfl | hrest
      · exact absurd (hf_sub (hf_eq ▸ by simp)) hz'Q
      · rcases mem_insert.mp hrest with rfl | hd
        · exact absurd (hf_sub (hf_eq ▸ by simp)) hz'Q
        · exact (mem_singleton.mp hd).symm
    have her : g.erase z' = {a, b} := by
      rw [hg_eq, ← hd_eq]; exact erase_third_of_triple had hbd
    have hab_sub_f : ({a, b} : Finset (Fin N)) ⊆ tripleEdge x y₀ w := fun t ht ↦ by
      rw [hf_eq]; rcases mem_insert.mp ht with rfl | hb <;> [simp; simp [mem_singleton.mp hb]]
    refine ⟨a, b, hab, hd_eq ▸ hg_eq, her, hab_sub_f, fun her_xw ↦ ?_⟩
    have hab_xw : ({a, b} : Finset (Fin N)) = {x, w} := her.symm.trans her_xw
    have hc_eq : c = y₀ := by
      have hy_mem : y₀ ∈ ({a, b, c} : Finset (Fin N)) := hf_eq ▸ by simp [tripleEdge_def]
      have hy_or : y₀ ∈ ({a, b} : Finset (Fin N)) ∨ y₀ = c := by simpa [or_assoc] using hy_mem
      rw [hab_xw] at hy_or
      rcases hy_or with hxw | hyc
      · rcases mem_insert.mp hxw with hyx | hyw'
        · exact absurd hyx.symm hxy₀
        · exact absurd (mem_singleton.mp hyw').symm hwy₀
      · exact hyc.symm
    have ha_xw : a = x ∨ a = w := by
      simpa using (hab_xw ▸ mem_insert_self a {b} : a ∈ ({x, w} : Finset (Fin N)))
    exact ⟨ha_xw, mem_pairNeighbors_iff.mpr
      ⟨by rcases ha_xw with rfl | rfl <;> [exact hxy₀; exact hwy₀],
       by rcases ha_xw with rfl | rfl <;> [exact hz'Q'.1; exact hz'Q'.2.2.2],
       fun hzy ↦ hz'Q (hzy ▸ hy₀Q),
       by rw [← hc_eq, ← hd_eq, ← hh_eq]; exact hh_P⟩⟩
  have hsub_union : I_set ⊆ Q.powersetCard 3 ∪
      (P_xx ∪ P_xw ∪ P_wx ∪ P_ww).image (tripleEdge x w) := by
    intro g hg
    by_cases hgQ : g ∈ Q.powersetCard 3
    · exact mem_union_left _ hgQ
    · refine mem_union_right _ ?_
      rcases mem_inter.mp hg with ⟨hg1, hg2⟩
      have hg_card : #g = 3 :=
        mem_allTriples_iff.mp (hst.openEdges_subset (sHat_subset st.picked st.openEdges _ hg1))
      obtain ⟨z', hz'g, hz'Q⟩ :=
        Finset.not_subset.mp fun hsub ↦ hgQ (mem_powersetCard.mpr ⟨hsub, hg_card⟩)
      obtain ⟨a₁, b₁, ha₁b₁, hg_eq₁, her₁, hab_sub₁, hp₁⟩ :=
        hside hxu hwu (by simp [Q]) hz'g hz'Q hg1
      obtain ⟨a₂, b₂, _, _, her₂, hab_sub₂, hp₂⟩ :=
        hside hxv hwv (by simp [Q]) hz'g hz'Q hg2
      have hab_xw : ({a₁, b₁} : Finset (Fin N)) = {x, w} := by
        refine eq_of_subset_of_card_le (fun y hy ↦ ?_)
          ((card_insert_le x {w}).trans_eq (by rw [card_singleton, card_pair ha₁b₁]))
        have hy1 := hab_sub₁ hy
        have hy2 := hab_sub₂ (her₂ ▸ her₁.symm ▸ hy)
        rcases mem_tripleEdge_iff.mp hy1 with rfl | rfl | rfl
        · simp
        · rcases mem_tripleEdge_iff.mp hy2 with hux | huv' | huw'
          · exact absurd hux.symm hxu
          · exact absurd huv' huv
          · exact absurd huw'.symm hwu
        · simp
      have her_xw : g.erase z' = {x, w} := her₁.trans hab_xw
      obtain ⟨ha₁_xw, hz_pn1⟩ := hp₁ her_xw
      obtain ⟨ha₂_xw, hz_pn2⟩ := hp₂ her_xw
      have hg_xw : g = tripleEdge x w z' := by
        rw [hg_eq₁]; ext y
        have h1 : y ∈ ({a₁, b₁, z'} : Finset (Fin N)) ↔
            y ∈ ({a₁, b₁} : Finset (Fin N)) ∨ y = z' := by
          simp only [mem_insert, mem_singleton, or_assoc]
        have h2 : y ∈ tripleEdge x w z' ↔ y ∈ ({x, w} : Finset (Fin N)) ∨ y = z' := by
          simp only [tripleEdge_def, mem_insert, mem_singleton, or_assoc]
        rw [h1, hab_xw, h2]
      refine mem_image.mpr ⟨z', ?_, hg_xw.symm⟩
      rcases ha₁_xw with rfl | rfl <;> rcases ha₂_xw with rfl | rfl
      · exact mem_union_left _
          (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz_pn1, hz_pn2⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_inter.mpr ⟨hz_pn1, hz_pn2⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz_pn1, hz_pn2⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hz_pn1, hz_pn2⟩)
  have hcard_Q : #(Q.powersetCard 3) ≤ 4 := by
    have hQ4 : #Q ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    rw [card_powersetCard]; exact (Nat.choose_le_choose 3 hQ4).trans_eq (by decide)
  have hb_pair : ∀ a₁ a₂ : Fin N, a₁ ∈ ({x, w} : Finset (Fin N)) →
      a₂ ∈ ({x, w} : Finset (Fin N)) →
      (#(pairNeighbors st.picked a₁ u ∩ pairNeighbors st.picked a₂ v) : ℝ) ≤
        (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := by
    intro a₁ a₂ ha₁ ha₂
    have ha₁u : a₁ ≠ u := by
      rcases mem_insert.mp ha₁ with rfl | h <;> [exact hxu; exact mem_singleton.mp h ▸ hwu]
    have ha₂v : a₂ ≠ v := by
      rcases mem_insert.mp ha₂ with rfl | h <;> [exact hxv; exact mem_singleton.mp h ▸ hwv]
    refine hPPair a₁ u a₂ v ha₁u ha₂v fun heq ↦ ?_
    have hu_mem : u ∈ ({a₂, v} : Finset (Fin N)) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self u)
    rcases mem_insert.mp hu_mem with hua₂ | huv'
    · rcases mem_insert.mp ha₂ with rfl | hw'
      · exact hxu hua₂.symm
      · exact hwu ((mem_singleton.mp hw').symm.trans hua₂.symm)
    · exact huv (mem_singleton.mp huv')
  have hnat : #I_set ≤ 4 + (#P_xx + #P_xw + #P_wx + #P_ww) := by
    have h1 := (card_le_card hsub_union).trans (card_union_le _ _)
    have h2 : #((P_xx ∪ P_xw ∪ P_wx ∪ P_ww).image (tripleEdge x w)) ≤
        #P_xx + #P_xw + #P_wx + #P_ww :=
      card_image_le.trans ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)) _))
    exact h1.trans (Nat.add_le_add hcard_Q h2)
  have hreal : (#I_set : ℝ) ≤ 4 + ((#P_xx : ℝ) + (#P_xw : ℝ) + (#P_wx : ℝ) + (#P_ww : ℝ)) := by
    exact_mod_cast hnat
  linarith [hb_pair x x (by simp) (by simp), hb_pair x w (by simp) (by simp),
    hb_pair w x (by simp) (by simp), hb_pair w w (by simp) (by simp)]

private lemma prob_both_notMem_closedOne_union_y_eq {N i : ℕ} (hN : 3 ≤ N)
    {st : NibbleState N} {f₁ f₂ : Finset (Fin N)}
    (hf₁ : f₁ ∈ st.openEdges) (hf₂ : f₂ ∈ st.openEdges) (hne : f₁ ≠ f₂) :
    (stepCoinMeasure N i st).real
        {z | f₁ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z ∧
          f₂ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} =
      (stepCoinMeasure N i st).real
          {z | f₁ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} *
        (stepCoinMeasure N i st).real
          {z | f₂ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} *
        (1 - probParam N) ^
          (-(#(sHat st.picked st.openEdges f₁ ∩ sHat st.picked st.openEdges f₂) : ℝ)) := by
  classical
  let inlSet : Finset (Finset (Fin N)) → Finset (↥st.openEdges ⊕ ↥st.openEdges) := fun S ↦
    (st.openEdges.attach.filter fun e ↦ e.1 ∈ S).map ⟨Sum.inl, Sum.inl_injective⟩
  have hinl_card : ∀ S : Finset (Finset (Fin N)), S ⊆ st.openEdges → #(inlSet S) = #S :=
    fun S hS ↦ by
      dsimp [inlSet]; rw [card_map]
      exact card_bij (fun e _ ↦ e.1) (fun e he ↦ (mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun f hf ↦ ⟨⟨f, hS hf⟩, mem_filter.mpr ⟨mem_attach _ _, hf⟩, rfl⟩)
  have hinr_notMem : ∀ (e : ↥st.openEdges) (S : Finset (Finset (Fin N))),
      Sum.inr e ∉ inlSet S := fun _ _ hmem ↦ by rcases mem_map.mp hmem with ⟨_, _, heq⟩; cases heq
  have hinl_prod : ∀ (S : Finset (Finset (Fin N))), S ⊆ st.openEdges →
      (∏ j ∈ inlSet S, (1 - (stepCoinParam N i st j : ℝ))) = (1 - probParam N) ^ #S := by
    intro S hS; rw [← hinl_card S hS]
    refine Finset.prod_eq_pow_card fun j hj ↦ ?_
    rcases mem_map.mp hj with ⟨a, _, rfl⟩
    change 1 - (stepCoinParam N i st (Sum.inl a) : ℝ) = 1 - probParam N
    rw [coe_stepCoinParam_inl hN]
  have hsingle_iff : ∀ (f : Finset (Fin N)) (hf : f ∈ st.openEdges) (z : StepCoin st),
      f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z ↔
        ∀ j ∈ insert (Sum.inr ⟨f, hf⟩) (inlSet (sHat st.picked st.openEdges f)), z j = false := by
    intro f hf z; constructor
    · intro hz j hj; rw [mem_union, not_or] at hz
      rcases mem_insert.mp hj with rfl | hjS
      · exact Bool.eq_false_iff.mpr fun ht ↦ hz.2 (mem_yFromCoin_iff.mpr ⟨hf, ht⟩)
      · rcases mem_map.mp hjS with ⟨g, hg_f, rfl⟩
        exact Bool.eq_false_iff.mpr fun ht ↦ hz.1 (mem_closedOne_iff.mpr ⟨hf, g.1,
          mem_inter.mpr ⟨(mem_filter.mp hg_f).2, mem_gammaFromCoin_iff.mpr ⟨g.2, ht⟩⟩⟩)
    · intro hz; rw [mem_union, not_or]; refine ⟨fun hC1 ↦ ?_, fun hY ↦ ?_⟩
      · rcases (mem_closedOne_iff.mp hC1).2 with ⟨g, hg⟩
        rcases mem_inter.mp hg with ⟨hgS, hgG⟩
        rcases mem_gammaFromCoin_iff.mp hgG with ⟨hgO, hzg⟩
        have hff := hz (Sum.inl ⟨g, hgO⟩) (mem_insert_of_mem
          (mem_map.mpr ⟨⟨g, hgO⟩, mem_filter.mpr ⟨mem_attach _ _, hgS⟩, rfl⟩))
        rw [hff] at hzg; exact Bool.false_ne_true hzg
      · rcases mem_yFromCoin_iff.mp hY with ⟨_, hzf⟩
        have hff := hz (Sum.inr ⟨f, hf⟩) (mem_insert_self _ _)
        rw [hff] at hzf; exact Bool.false_ne_true hzf
  set S₁ := sHat st.picked st.openEdges f₁
  set S₂ := sHat st.picked st.openEdges f₂
  have hS₁_sub : S₁ ⊆ st.openEdges := sHat_subset st.picked st.openEdges f₁
  have hS₂_sub : S₂ ⊆ st.openEdges := sHat_subset st.picked st.openEdges f₂
  have hp_single : ∀ (f : Finset (Fin N)) (hf : f ∈ st.openEdges),
      (stepCoinMeasure N i st).real
        {z | f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} =
      (1 - (stepCoinParam N i st (Sum.inr ⟨f, hf⟩) : ℝ)) *
        (1 - probParam N) ^ #(sHat st.picked st.openEdges f) := fun f hf ↦ by
    have hset : ({z : StepCoin st |
          f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} : Set _) =
        {z | ∀ j ∈ insert (Sum.inr ⟨f, hf⟩) (inlSet (sHat st.picked st.openEdges f)),
          z j = false} := by ext z; exact hsingle_iff f hf z
    rw [hset, stepCoinMeasure_def, bernoulliPiMeasure_real_forall_false,
      Finset.prod_insert (hinr_notMem ⟨f, hf⟩ _),
      hinl_prod _ (sHat_subset st.picked st.openEdges f)]
  let K₁₂ : Finset (↥st.openEdges ⊕ ↥st.openEdges) :=
    insert (Sum.inr ⟨f₁, hf₁⟩) (insert (Sum.inr ⟨f₂, hf₂⟩) (inlSet (S₁ ∪ S₂)))
  have hinl_union : inlSet (S₁ ∪ S₂) = inlSet S₁ ∪ inlSet S₂ := by
    ext j; simp only [inlSet, mem_union, mem_map, mem_filter, mem_attach, true_and]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ha.imp (fun h1 ↦ ⟨a, h1, h⟩) (fun h2 ↦ ⟨a, h2, h⟩),
      fun hor ↦ hor.elim (fun ⟨a, h1, h⟩ ↦ ⟨a, Or.inl h1, h⟩)
        (fun ⟨a, h2, h⟩ ↦ ⟨a, Or.inr h2, h⟩)⟩
  have hboth_set : ({z : StepCoin st |
        f₁ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z ∧
        f₂ ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} : Set _) =
      {z | ∀ j ∈ K₁₂, z j = false} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsingle_iff f₁ hf₁ z, hsingle_iff f₂ hf₂ z]
    simp only [K₁₂, S₁, S₂, hinl_union, mem_insert, mem_union]
    constructor
    · rintro ⟨h1, h2⟩ j (rfl | rfl | hj1 | hj2)
      exacts [h1 _ (Or.inl rfl), h2 _ (Or.inl rfl), h1 _ (Or.inr hj1), h2 _ (Or.inr hj2)]
    · intro h
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rcases hj with rfl | hj1
        exacts [h _ (Or.inl rfl), h _ (Or.inr (Or.inr (Or.inl hj1)))]
      · rcases hj with rfl | hj2
        exacts [h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr (Or.inr hj2)))]
  have hnot_12 : (Sum.inr ⟨f₁, hf₁⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ∉
      insert (Sum.inr ⟨f₂, hf₂⟩) (inlSet (S₁ ∪ S₂)) := by
    rw [mem_insert, not_or]
    exact ⟨fun heq ↦ hne (congrArg Subtype.val (Sum.inr.inj heq)), hinr_notMem _ _⟩
  rw [hp_single f₁ hf₁, hp_single f₂ hf₂, hboth_set, stepCoinMeasure_def,
    bernoulliPiMeasure_real_forall_false, Finset.prod_insert hnot_12,
    Finset.prod_insert (hinr_notMem ⟨f₂, hf₂⟩ (S₁ ∪ S₂)),
    hinl_prod (S₁ ∪ S₂) (union_subset hS₁_sub hS₂_sub)]
  have h1p_pos : 0 < 1 - probParam N := sub_pos.mpr (probParam_lt_one hN)
  have hpow_split : (1 - probParam N) ^ #S₁ * (1 - probParam N) ^ #S₂ *
      (1 - probParam N) ^ (-(#(S₁ ∩ S₂) : ℝ)) = (1 - probParam N) ^ #(S₁ ∪ S₂) := by
    rw [← pow_add, ← Finset.card_union_add_card_inter S₁ S₂, pow_add, mul_assoc,
      Real.rpow_neg h1p_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ h1p_pos.ne'),
      mul_one]
  change (1 - (stepCoinParam N i st (Sum.inr ⟨f₁, hf₁⟩) : ℝ)) *
      ((1 - (stepCoinParam N i st (Sum.inr ⟨f₂, hf₂⟩) : ℝ)) * (1 - probParam N) ^ #(S₁ ∪ S₂)) =
    (1 - (stepCoinParam N i st (Sum.inr ⟨f₁, hf₁⟩) : ℝ)) * (1 - probParam N) ^ #S₁ *
      ((1 - (stepCoinParam N i st (Sum.inr ⟨f₂, hf₂⟩) : ℝ)) * (1 - probParam N) ^ #S₂) *
      (1 - probParam N) ^ (-(#(S₁ ∩ S₂) : ℝ))
  rw [← hpow_split]; ring

private noncomputable def survSetR {N : ℕ} (st : NibbleState N) (x u v : Fin N)
    (z : StepCoin st) : ℝ :=
  (#((setR st x u v).filter fun w ↦
    tripleEdge x u w ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z ∧
    tripleEdge x v w ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) : ℝ)

private lemma setR_coinToNextState_subset {N : ℕ} {st : NibbleState N}
    (z : StepCoin st) (x u v : Fin N) :
    setR (coinToNextState st z) x u v ⊆
      (setR st x u v).filter fun w ↦
        tripleEdge x u w ∉
          closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z ∧
        tripleEdge x v w ∉
          closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z := by
  intro w hw
  rcases mem_setR_iff.mp hw with ⟨hw_not, hu_next, hv_next⟩
  rw [coinToNextState_openEdges, mem_sdiff] at hu_next hv_next
  refine mem_filter.mpr ⟨mem_setR_iff.mpr ⟨hw_not, hu_next.1, hv_next.1⟩, ?_, ?_⟩ <;>
    (intro hmem; rcases mem_union.mp hmem with h1 | h2
     · first | exact hu_next.2 (mem_union_left _ (mem_union_left _ (mem_union_right _ h1)))
             | exact hv_next.2 (mem_union_left _ (mem_union_left _ (mem_union_right _ h1)))
     · first | exact hu_next.2 (mem_union_right _ h2)
             | exact hv_next.2 (mem_union_right _ h2))

private lemma integral_survSetR_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      ∀ {x u v : Fin N}, #(tripleEdge x u v) = 3 →
        ∫ z, survSetR st x u v z ∂(stepCoinMeasure N i st) ≤
          (qTraj N (i + 1)) ^ 2 * (N : ℝ) -
            4 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 * (N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := prob_notMem_closedOne_union_y_sub_div_mem_Icc hβ0
    (hβ1.trans_lt (by rw [betaZero_def]; norm_num))
  obtain ⟨N₂, hN₂⟩ := qTraj_pow_mul_sqrt_ge
  obtain ⟨N₃, hN₃⟩ := eventually_log_rpow_le_rpow
    (a := (10 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 20) 96
  refine ⟨max (max N₁ N₂) (max N₃ (Nat.ceil (Real.exp 8) + 33)),
    fun N hN i hi st hst hP_i hPPair_i x u v hc ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ceil : Nat.ceil (Real.exp 8) + 33 ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN33 : 33 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  rcases card_tripleEdge_eq_three_iff.mp hc with ⟨hxu, _, huv⟩
  set M_i : ℝ := 4 + 4 * (i : ℝ) * (Real.log (N : ℝ)) ^ 9
  have hlog8 : 8 ≤ Real.log (N : ℝ) := log_ge_of_ceil_exp_le (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hi_le : (i : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : (i : ℝ) ≤ (stepCount β N : ℝ) := by exact_mod_cast hi.le
    have h2 := stepCount_le_two_mul_rpow hβ0 (by omega : 1 ≤ N)
    have h3 : (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [betaZero_def ▸ hβ1])
    linarith
  have h96_log10 : 96 * (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    simpa [Real.rpow_natCast] using hN₃ hN3
  have hMi_nn : 0 ≤ M_i := by dsimp [M_i]; positivity
  have h8Mi_log : 8 * M_i * Real.log (N : ℝ) ≤ (N : ℝ) ^ (3 / 50 : ℝ) := by
    have hN01 : 1 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
    have hlog1_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 10 :=
      le_self_pow₀ (by linarith) (by omega)
    have hterm1 : 32 * Real.log (N : ℝ) ≤
        32 * (Real.log (N : ℝ)) ^ 10 * (N : ℝ) ^ (1 / 100 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hN01 (by positivity : 0 ≤ 32 * (Real.log (N : ℝ)) ^ 10)
      linarith
    have hterm2 : 32 * (i : ℝ) * (Real.log (N : ℝ)) ^ 10 ≤
        64 * (Real.log (N : ℝ)) ^ 10 * (N : ℝ) ^ (1 / 100 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hi_le (by positivity : 0 ≤ (Real.log (N : ℝ)) ^ 10)
      linarith
    have hbound1 : 8 * M_i * Real.log (N : ℝ) ≤
        96 * (Real.log (N : ℝ)) ^ 10 * (N : ℝ) ^ (1 / 100 : ℝ) := by
      dsimp [M_i]; linarith [show 8 * (4 + 4 * (i : ℝ) * (Real.log (N : ℝ)) ^ 9) * Real.log (N : ℝ)
        = 32 * Real.log (N : ℝ) + 32 * (i : ℝ) * (Real.log (N : ℝ)) ^ 10 by ring]
    exact hbound1.trans ((mul_le_mul_of_nonneg_right h96_log10
      (Real.rpow_nonneg hNpos.le _)).trans_eq
      (by rw [← Real.rpow_add hNpos]; congr 1; norm_num))
  have hq1_sqrt : (N : ℝ) ^ (3 / 20 : ℝ) ≤ qTraj N i * Real.sqrt (N : ℝ) :=
    (hN₂ hN2 ⟨hβ0, hβ1⟩ hi.le (j := 1) (by decide)).1.trans
      ((hN₂ hN2 ⟨hβ0, hβ1⟩ hi.le (j := 1) (by decide)).2.trans_eq (by rw [pow_one]))
  have h8Mi_le_q : 8 * M_i * Real.log (N : ℝ) ≤ qTraj N i * Real.sqrt (N : ℝ) :=
    h8Mi_log.trans ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)).trans hq1_sqrt)
  have hpMi_le_q : 4 * probParam N * M_i ≤
      (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
    rw [rpow_three_halves_sigmaParam (by omega), sqrt_sigmaParam (by omega), probParam_def]
    have hden_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8Mi_le_q (sigmaParam_nonneg N))
      (mul_nonneg zero_le_two (mul_nonneg hlog_pos.le hden_pos.le))
    refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
    · field_simp [hlog_pos.ne', hden_pos.ne']; ring
    · field_simp [hlog_pos.ne', hden_pos.ne']
  have hpMi_half : probParam N * M_i ≤ 1 / 2 := by
    have hσ32_le1 : (sigmaParam N) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (sigmaParam_nonneg N) (sigmaParam_lt_one (by omega)).le (by norm_num)
    have hprod_le1 : (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i ≤ 1 :=
      (mul_le_of_le_one_left (qTraj_nonneg N i) hσ32_le1).trans (qTraj_le_one N i)
    linarith [hpMi_le_q]
  have hp_half : probParam N ≤ 1 / 2 := by
    rw [probParam_def]
    have hσ_le : sigmaParam N ≤ 1 / 64 := by
      rw [sigmaParam_def]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt zero_le_one hNpos.le]; norm_num; omega
    exact (div_le_self (sigmaParam_nonneg N) hsqrt_ge1).trans (by linarith)
  set B_q : ℝ := qTraj N (i + 1) / qTraj N i - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i
  have hBq_nn : 0 ≤ B_q := by
    have hdiv_ge : (1 / 2 : ℝ) ≤ qTraj N (i + 1) / qTraj N i :=
      (le_div_iff₀ (qTraj_pos N i)).mpr (by linarith [qTraj_le_two_mul_succ hN33 i])
    have hσ_64 : sigmaParam N ≤ 1 / 64 := by
      rw [sigmaParam_def]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hσ32 : (sigmaParam N) ^ (3 / 2 : ℝ) ≤ 1 / 64 := by
      rw [rpow_three_halves_sigmaParam (by omega)]
      nlinarith [Real.sqrt_le_one.mpr (by linarith : sigmaParam N ≤ 1),
        sigmaParam_nonneg N, Real.sqrt_nonneg (sigmaParam N)]
    dsimp [B_q]; nlinarith [qTraj_le_one N i, qTraj_nonneg N i, sigmaParam_nonneg N]
  have hf_sum : ∀ z : StepCoin st, survSetR st x u v z =
      ∑ w ∈ setR st x u v,
        if tripleEdge x u w ∉
            closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z ∧
          tripleEdge x v w ∉
            closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
        then (1 : ℝ) else 0 := fun z ↦ by
    dsimp [survSetR]; rw [card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hf_sum]
  rw [integral_finsetSum (setR st x u v) fun _ _ ↦ Integrable.of_finite]
  have hterm_w : ∀ w ∈ setR st x u v,
      (∫ z, (if tripleEdge x u w ∉
            closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z ∧
          tripleEdge x v w ∉
            closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
          then (1 : ℝ) else 0) ∂(stepCoinMeasure N i st)) ≤
        B_q ^ 2 * (1 + 4 * probParam N * M_i) := by
    intro w hw
    rcases mem_setR_iff.mp hw with ⟨hw_not, huO, hvO⟩
    have hne_f : tripleEdge x u w ≠ tripleEdge x v w := fun heq ↦ by
      have hu_mem : u ∈ tripleEdge x v w := heq ▸ by simp [tripleEdge_def]
      simp only [mem_insert, mem_singleton, not_or] at hw_not
      rcases mem_tripleEdge_iff.mp hu_mem with hux | huv' | huw'
      · exact hxu hux.symm
      · exact huv huv'
      · exact hw_not.1 huw'.symm
    rw [integral_ite_one_zero_eq_measureReal,
      prob_both_notMem_closedOne_union_y_eq (by omega) huO hvO hne_f]
    have hp1_le : (stepCoinMeasure N i st).real
        {z | tripleEdge x u w ∉
          closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} ≤ B_q := by
      dsimp [B_q]; linarith [(hN₁ hN1 hi.le hst hP_i huO).2]
    have hp2_le : (stepCoinMeasure N i st).real
        {z | tripleEdge x v w ∉
          closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} ≤ B_q := by
      dsimp [B_q]; linarith [(hN₁ hN1 hi.le hst hP_i hvO).2]
    have hp12_le := (mul_le_mul hp1_le hp2_le measureReal_nonneg hBq_nn).trans_eq (sq B_q).symm
    have hrpow_le : (1 - probParam N) ^
        (-(#(sHat st.picked st.openEdges (tripleEdge x u w) ∩
            sHat st.picked st.openEdges (tripleEdge x v w)) : ℝ)) ≤
        1 + 4 * probParam N * M_i :=
      (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr (probParam_lt_one (by omega)))
        (sub_le_self 1 (probParam_nonneg N))
        (neg_le_neg (card_sHat_inter_sHat_le hst hPPair_i hc hw))).trans
      (inv_one_sub_pow_le (probParam_nonneg N) (probParam_lt_one (by omega))
        hMi_nn hpMi_half hp_half)
    exact mul_le_mul hp12_le hrpow_le (Real.rpow_nonneg
      (sub_nonneg.mpr (probParam_le_one (by omega))) _) (sq_nonneg B_q)
  have hsum_le := (Finset.sum_le_sum hterm_w).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hfactor_nn : 0 ≤ B_q ^ 2 * (1 + 4 * probParam N * M_i) :=
    mul_nonneg (sq_nonneg B_q) (by positivity [probParam_nonneg N])
  refine hsum_le.trans ((mul_le_mul_of_nonneg_right (hP_i x u v hc).1 hfactor_nn).trans ?_)
  have hqi_pos : 0 < qTraj N i := qTraj_pos N i
  have hqB : qTraj N i * B_q =
      qTraj N (i + 1) - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 := by
    dsimp [B_q]; field_simp [hqi_pos.ne']
  rw [show (qTraj N i) ^ 2 * (N : ℝ) * (B_q ^ 2 * (1 + 4 * probParam N * M_i)) =
      (N : ℝ) * ((qTraj N i * B_q) ^ 2 + (qTraj N i * B_q) ^ 2 * (4 * probParam N * M_i)) by ring]
  have hqB_le_q : (qTraj N i * B_q) ^ 2 ≤ (qTraj N i) ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg hqi_pos.le hBq_nn) ?_ 2
    rw [hqB]
    have hnn : 0 ≤ 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 := by
      have := sigmaParam_nonneg N; positivity
    linarith [antitone_qTraj N (Nat.le_succ i)]
  have hsq_bound : (qTraj N i * B_q) ^ 2 ≤
      (qTraj N (i + 1)) ^ 2 - 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 +
        25 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 := by
    have hσ3_eq : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
      rw [← Real.rpow_natCast ((sigmaParam N) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (sigmaParam_nonneg N)]
      norm_num
    have hexp : (qTraj N i * B_q) ^ 2 =
        (qTraj N (i + 1)) ^ 2 -
          10 * qTraj N (i + 1) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 +
          25 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 := by
      rw [hqB, ← hσ3_eq]; ring
    have hnn : 0 ≤ 5 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 := by
      have := sigmaParam_nonneg N; positivity
    linarith [mul_le_mul_of_nonneg_right (qTraj_le_two_mul_succ hN33 i) hnn]
  have herr1 : 25 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 ≤
      (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 := by
    have hσ32_50 : (sigmaParam N) ^ (3 / 2 : ℝ) ≤ 1 / 50 := by
      rw [rpow_three_halves_sigmaParam (by omega), sqrt_sigmaParam (by omega), sigmaParam_def,
        show 1 / (Real.log (N : ℝ)) ^ 2 * (1 / Real.log (N : ℝ)) =
          1 / ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)) by ring]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hσ3_eq : (sigmaParam N) ^ 3 =
        (sigmaParam N) ^ (3 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add (sigmaParam_pos (by omega)),
        show (3 / 2 + 3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hq4_le : (qTraj N i) ^ 4 ≤ (qTraj N i) ^ 3 := by
      simpa [pow_succ] using mul_le_of_le_one_right (pow_nonneg hqi_pos.le 3) (qTraj_le_one N i)
    rw [hσ3_eq]
    have hnn : 0 ≤ (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 := by
      have := sigmaParam_nonneg N; positivity
    have hstep1 : 25 * ((sigmaParam N) ^ (3 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ)) *
          (qTraj N i) ^ 4 ≤
        25 * ((sigmaParam N) ^ (3 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ)) * (qTraj N i) ^ 3 :=
      mul_le_mul_of_nonneg_left hq4_le (by have := sigmaParam_nonneg N; positivity)
    have hstep2 : 25 * ((sigmaParam N) ^ (3 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ)) *
          (qTraj N i) ^ 3 ≤
        (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 := by
      have h25 : 25 * (sigmaParam N) ^ (3 / 2 : ℝ) ≤ 1 / 2 := by linarith [hσ32_50]
      exact (show 25 * ((sigmaParam N) ^ (3 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ)) *
          (qTraj N i) ^ 3 = (25 * (sigmaParam N) ^ (3 / 2 : ℝ)) *
          ((sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3) by ring).trans_le
        ((mul_le_mul_of_nonneg_right h25 hnn).trans_eq (by ring))
    exact hstep1.trans hstep2
  have herr2 : (qTraj N i * B_q) ^ 2 * (4 * probParam N * M_i) ≤
      (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 :=
    ((mul_le_mul_of_nonneg_right hqB_le_q (by positivity [probParam_nonneg N])).trans
      (mul_le_mul_of_nonneg_left hpMi_le_q (sq_nonneg _))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (by linarith :
    (qTraj N i * B_q) ^ 2 + (qTraj N i * B_q) ^ 2 * (4 * probParam N * M_i) ≤
      (qTraj N (i + 1)) ^ 2 - 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3)
    hNpos.le).trans_eq (by ring)

/-- One-step exponential tail bound on `setR` exceeding `q_{i+1}^2 N`. -/
theorem stepCoin_setR_gt_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      ∀ {x u v : Fin N}, #(tripleEdge x u v) = 3 →
        (stepCoinMeasure N i st).real
            {z | (qTraj N (i + 1)) ^ 2 * (N : ℝ) <
              (#(setR (coinToNextState st z) x u v) : ℝ)} ≤
          Real.exp (-(2 / 25 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 3 * Real.sqrt (N : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := integral_survSetR_le hβ0 hβ1
  obtain ⟨N₂, hN₂⟩ := pHatParam_le_qTraj hβ0
    (hβ1.trans_lt (by rw [betaZero_def]; norm_num))
  obtain ⟨N₃, hN₃⟩ := eventually_one_le_sigmaParam_mul_sqrt
  refine ⟨max (max N₁ N₂) (max N₃ 6), fun N hN i hi st hst hP_i hPPair_i x u v hc ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3_σ : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN6 : 6 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN3 : 3 ≤ N := by omega
  let J_R : Finset (Finset (Fin N)) :=
    (setR st x u v).biUnion fun w ↦ {tripleEdge x u w, tripleEdge x v w}
  have hJR_sub : J_R ⊆ st.openEdges := fun g hg ↦ by
    rcases mem_biUnion.mp hg with ⟨w, hw, hgw⟩
    rcases mem_setR_iff.mp hw with ⟨_, huO, hvO⟩
    rcases mem_insert.mp hgw with rfl | hgv <;> [exact huO; exact mem_singleton.mp hgv ▸ hvO]
  have hJR_card : (#J_R : ℝ) ≤ 2 * (qTraj N i) ^ 2 * (N : ℝ) := by
    have hnat : #J_R ≤ 2 * #(setR st x u v) := card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2) fun _ _ ↦
        (card_insert_le _ _).trans_eq (by simp)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
    have hreal : (#J_R : ℝ) ≤ 2 * (#(setR st x u v) : ℝ) := by exact_mod_cast hnat
    linarith [(hP_i x u v hc).1]
  have hpair_inj : ∀ {w₁ w₂ : Fin N} {g : Finset (Fin N)},
      w₁ ∈ setR st x u v → w₂ ∈ setR st x u v →
      (g = tripleEdge x u w₁ ∨ g = tripleEdge x v w₁) →
      (g = tripleEdge x u w₂ ∨ g = tripleEdge x v w₂) → w₁ = w₂ := by
    intro w₁ w₂ g hw₁ _ hg1 hg2
    have hw₁_mem : w₁ ∈ g := by rcases hg1 with rfl | rfl <;> simp [tripleEdge_def]
    have hw₁_sub : w₁ ∈ ({x, u, v, w₂} : Finset (Fin N)) := by
      rcases hg2 with rfl | rfl <;>
        (rcases mem_tripleEdge_iff.mp hw₁_mem with rfl | rfl | rfl <;> simp)
    have hnot := (mem_setR_iff.mp hw₁).1
    simp only [mem_insert, mem_singleton, not_or] at hnot hw₁_sub
    rcases hw₁_sub with rfl | rfl | rfl | hw_eq
    exacts [absurd rfl hnot.2.2, absurd rfl hnot.1, absurd rfl hnot.2.1, hw_eq]
  let f : StepCoin st → ℝ := survSetR st x u v
  have hf_anti : Antitone f := fun z₁ z₂ hzz ↦ by
    dsimp only [f, survSetR]
    obtain ⟨_, hsub_y, hsub_c1⟩ := gamma_y_closedOne_mono st hzz
    exact_mod_cast card_le_card fun w hw ↦ by
      rcases mem_filter.mp hw with ⟨hwR, hnu, hnv⟩
      exact mem_filter.mpr ⟨hwR,
        fun hm ↦ hnu (Finset.union_subset_union hsub_c1 hsub_y hm),
        fun hm ↦ hnv (Finset.union_subset_union hsub_c1 hsub_y hm)⟩
  let c : (↥st.openEdges ⊕ ↥st.openEdges) → ℝ := fun α ↦ match α with
    | Sum.inl e => (#(sHat st.picked st.openEdges e.1 ∩ J_R) : ℝ)
    | Sum.inr e => if e.1 ∈ J_R then 1 else 0
  have hcoord_diff : ∀ (α : ↥st.openEdges ⊕ ↥st.openEdges) (z z' : StepCoin st),
      (∀ β, β ≠ α → z β = z' β) → |f z - f z'| ≤ c α := by
    intro α z z' hzz
    let F : StepCoin st → Finset (Fin N) := fun w ↦
      (setR st x u v).filter fun y ↦
        tripleEdge x u y ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪
          yFromCoin st w ∧
        tripleEdge x v y ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪
          yFromCoin st w
    cases α with
    | inl e =>
      have hsdiff : ∀ w w' : StepCoin st, (∀ β, β ≠ Sum.inl e → w β = w' β) →
          (#(F w \ F w') : ℝ) ≤ (#(sHat st.picked st.openEdges e.1 ∩ J_R) : ℝ) := by
        intro w w' hww'
        let φ : Fin N → Finset (Fin N) := fun y ↦
          if tripleEdge x u y ∈ sHat st.picked st.openEdges e.1 then tripleEdge x u y
          else tripleEdge x v y
        have hmaps : ∀ y ∈ F w \ F w', φ y ∈ sHat st.picked st.openEdges e.1 ∩ J_R := by
          intro y hy
          rcases mem_sdiff.mp hy with ⟨hy1, hy2⟩
          rcases mem_filter.mp hy1 with ⟨hyR, hnu1, hnv1⟩
          rcases mem_setR_iff.mp hyR with ⟨_, huO, hvO⟩
          have hor : tripleEdge x u y ∈
              closedOne st.picked st.openEdges (gammaFromCoin st w') ∪ yFromCoin st w' ∨
            tripleEdge x v y ∈
              closedOne st.picked st.openEdges (gammaFromCoin st w') ∪ yFromCoin st w' := by
            by_contra hn; push Not at hn; exact hy2 (mem_filter.mpr ⟨hyR, hn⟩)
          have hs_or : tripleEdge x u y ∈ sHat st.picked st.openEdges e.1 ∨
              tripleEdge x v y ∈ sHat st.picked st.openEdges e.1 :=
            hor.imp (mem_sHat_of_closedOne_flip hww' huO hnu1)
              (mem_sHat_of_closedOne_flip hww' hvO hnv1)
          dsimp [φ]; split_ifs with h_if
          · exact mem_inter.mpr ⟨h_if, mem_biUnion.mpr ⟨y, hyR, by simp⟩⟩
          · exact mem_inter.mpr ⟨hs_or.resolve_left h_if, mem_biUnion.mpr ⟨y, hyR, by simp⟩⟩
        have hinj : Set.InjOn φ ↑(F w \ F w') := by
          intro y₁ hy₁ y₂ hy₂ hEq
          have hy₁R : y₁ ∈ setR st x u v :=
            (mem_filter.mp (mem_sdiff.mp (mem_coe.mp hy₁)).1).1
          have hy₂R : y₂ ∈ setR st x u v :=
            (mem_filter.mp (mem_sdiff.mp (mem_coe.mp hy₂)).1).1
          exact hpair_inj (g := φ y₁) hy₁R hy₂R (by dsimp [φ]; split_ifs <;> tauto)
            (by rw [hEq]; dsimp [φ]; split_ifs <;> tauto)
        exact_mod_cast card_le_card_of_injOn φ hmaps hinj
      exact abs_card_sub_le_of_sdiff_le (F z) (F z') (hsdiff z z' hzz)
        (hsdiff z' z fun β hβ ↦ (hzz β hβ).symm)
    | inr e =>
      have hsdiff : ∀ w w' : StepCoin st, (∀ β, β ≠ Sum.inr e → w β = w' β) →
          (#(F w \ F w') : ℝ) ≤ if e.1 ∈ J_R then 1 else 0 := by
        intro w w' hww'
        by_cases hne_sd : (F w \ F w').Nonempty
        · obtain ⟨y₀, hy₀⟩ := hne_sd
          have hy_prop : ∀ y ∈ F w \ F w',
              (tripleEdge x u y = e.1 ∨ tripleEdge x v y = e.1) ∧ y ∈ setR st x u v := by
            intro y hy
            rcases mem_sdiff.mp hy with ⟨hy1, hy2⟩
            rcases mem_filter.mp hy1 with ⟨hyR, hnu1, hnv1⟩
            have hor : tripleEdge x u y ∈
                closedOne st.picked st.openEdges (gammaFromCoin st w') ∪ yFromCoin st w' ∨
              tripleEdge x v y ∈
                closedOne st.picked st.openEdges (gammaFromCoin st w') ∪ yFromCoin st w' := by
              by_contra hn; push Not at hn; exact hy2 (mem_filter.mpr ⟨hyR, hn⟩)
            exact ⟨hor.imp (eq_of_y_flip hww' hnu1) (eq_of_y_flip hww' hnv1), hyR⟩
          obtain ⟨he_eq₀, hy₀R⟩ := hy_prop y₀ hy₀
          have he_JR : e.1 ∈ J_R := mem_biUnion.mpr ⟨y₀, hy₀R, by
            rcases he_eq₀ with h | h <;> simp [← h]⟩
          have hsub_sing : F w \ F w' ⊆ {y₀} := fun y hy ↦ by
            obtain ⟨he_eq, hyR⟩ := hy_prop y hy
            exact mem_singleton.mpr
              (hpair_inj hyR hy₀R (he_eq.imp Eq.symm Eq.symm) (he_eq₀.imp Eq.symm Eq.symm))
          rw [ite_eq_left he_JR]
          exact_mod_cast (card_le_card hsub_sing).trans_eq (card_singleton y₀)
        · rw [not_nonempty_iff_eq_empty.mp hne_sd, card_empty, CharP.cast_eq_zero]
          split_ifs <;> norm_num
      exact abs_card_sub_le_of_sdiff_le (F z) (F z') (hsdiff z z' hzz)
        (hsdiff z' z fun β hβ ↦ (hzz β hβ).symm)
  let lam : ℝ := 100 * sigmaParam N * (qTraj N i) ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ)
  have hlam_bound : ∑ α : ↥st.openEdges ⊕ ↥st.openEdges,
      c α ^ 2 * (stepCoinParam N i st α : ℝ) ≤ lam := by
    rw [Fintype.sum_sum_type]
    have hsum_inl : ∑ e : ↥st.openEdges,
          c (Sum.inl e) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
        72 * sigmaParam N * (qTraj N i) ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have hterm : ∀ e : ↥st.openEdges,
          c (Sum.inl e) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
            (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)) *
              (#(sHat st.picked st.openEdges e.1 ∩ J_R) : ℝ) * probParam N := fun e ↦ by
        rw [coe_stepCoinParam_inl hN3]
        have hc_le : (#(sHat st.picked st.openEdges e.1 ∩ J_R) : ℝ) ≤
            6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) :=
          (by exact_mod_cast card_le_card inter_subset_left :
            (#(sHat st.picked st.openEdges e.1 ∩ J_R) : ℝ) ≤
              (#(sHat st.picked st.openEdges e.1) : ℝ)).trans (card_sHat_le hst hP_i e.2)
        dsimp [c]; rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)) (probParam_nonneg N)
      refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_coe_sort st.openEdges (fun e ↦ (#(sHat st.picked st.openEdges e ∩ J_R) : ℝ))]
      have hc0 : 0 ≤ 6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (qTraj_nonneg N i))
          (piTraj_nonneg N i)) (Real.sqrt_nonneg _)
      have hlem11 := (sum_card_sHat_inter_le hst hP_i J_R).trans
        (mul_le_mul_of_nonneg_left hJR_card hc0)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlem11 hc0)
        (probParam_nonneg N)).trans ?_
      have hNpos : 0 < (N : ℝ) := by positivity
      have hp_eq : probParam N * (N : ℝ) ^ 2 = sigmaParam N * (N : ℝ) ^ (3 / 2 : ℝ) := by
        rw [probParam_def, Real.sqrt_eq_rpow, div_mul_eq_mul_div, ← Real.rpow_natCast (N : ℝ) 2,
          div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]
        norm_num
      have hrew : 6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
            (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) * (2 * (qTraj N i) ^ 2 * (N : ℝ))) *
            probParam N =
          72 * sigmaParam N * (qTraj N i) ^ 3 * (qTraj N i * (piTraj N i) ^ 2) *
            (N : ℝ) ^ (3 / 2 : ℝ) := by
        calc
          6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
              (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) * (2 * (qTraj N i) ^ 2 * (N : ℝ))) *
              probParam N
            = 72 * (qTraj N i) ^ 4 * (piTraj N i) ^ 2 *
                (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (probParam N * (N : ℝ)) := by ring
          _ = 72 * (qTraj N i) ^ 4 * (piTraj N i) ^ 2 * (probParam N * (N : ℝ) ^ 2) := by
              rw [Real.mul_self_sqrt hNpos.le]; ring
          _ = 72 * sigmaParam N * (qTraj N i) ^ 3 * (qTraj N i * (piTraj N i) ^ 2) *
                (N : ℝ) ^ (3 / 2 : ℝ) := by rw [hp_eq]; ring
      rw [hrew]
      have h0 : 0 ≤ 72 * sigmaParam N * (qTraj N i) ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := by
        have := sigmaParam_nonneg N; have := qTraj_nonneg N i; positivity
      linarith [mul_le_mul_of_nonneg_left (qTraj_mul_piTraj_sq_le_one hN6 i) h0]
    have hsum_inr : ∑ e : ↥st.openEdges,
          c (Sum.inr e) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ) ≤
        2 * sigmaParam N * (qTraj N i) ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      refine (sum_inr_indicator_stepCoinParam_le hN3 hJR_sub (hN₂ hN2 hi.le)).trans ?_
      have h1 : (#J_R : ℝ) * qTraj N i ≤ 2 * (qTraj N i) ^ 3 * (N : ℝ) :=
        (mul_le_mul_of_nonneg_right hJR_card (qTraj_nonneg N i)).trans_eq (by ring)
      have hNpos : 0 < (N : ℝ) := by positivity
      have hN32 : (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc
          (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      have hm := mul_le_mul_of_nonneg_left (hN₃ hN3_σ)
        (by have := qTraj_nonneg N i; positivity : 0 ≤ 2 * (qTraj N i) ^ 3 * (N : ℝ))
      rw [mul_one] at hm
      exact h1.trans (hm.trans_eq (by rw [← hN32]; ring))
    refine (add_le_add hsum_inl hsum_inr).trans ?_
    have hnn : 0 ≤ sigmaParam N * (qTraj N i) ^ 3 * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have := sigmaParam_nonneg N; have := qTraj_nonneg N i; positivity
    dsimp [lam]; linarith
  let t : ℝ := 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 * (N : ℝ)
  have ht_nn : 0 ≤ t := by
    have := sigmaParam_nonneg N; have := qTraj_nonneg N i; positivity
  have hmc := measureReal_ge_add_le_of_antitone_bernoulliPiMeasure (stepCoinParam N i st)
    hf_anti hcoord_diff hlam_bound ht_nn
  rw [← stepCoinMeasure_def] at hmc
  have hexp_f := hN₁ hN1 hi hst hP_i hPPair_i hc
  have hsub_ev : ({z : StepCoin st | (qTraj N (i + 1)) ^ 2 * (N : ℝ) <
        (#(setR (coinToNextState st z) x u v) : ℝ)} : Set _) ⊆
      {z | (∫ u_z, f u_z ∂(stepCoinMeasure N i st)) + t ≤ f z} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hcard_le : (#(setR (coinToNextState st z) x u v) : ℝ) ≤ f z := by
      dsimp only [f, survSetR]
      exact_mod_cast card_le_card (setR_coinToNextState_subset z x u v)
    linarith
  refine (measureReal_mono hsub_ev).trans (hmc.trans (Real.exp_le_exp.mpr ?_))
  have hNpos : 0 < (N : ℝ) := by positivity
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hσ3 : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
    rw [← Real.rpow_natCast ((sigmaParam N) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hσ_pos.le]; norm_num
  have hN23 : (N : ℝ) ^ 2 / (N : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hNpos]; norm_num
  have ht2 : (4 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 3 * (N : ℝ)) ^ 2 =
      16 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 6 * (N : ℝ) ^ 2 := by rw [← hσ3]; ring
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  have heq : -t ^ 2 / (2 * lam) =
      -(2 / 25 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 3 * Real.sqrt (N : ℝ) := by
    dsimp [t, lam]
    rw [neg_div, ht2, ← hN23]
    field_simp [hσ_pos.ne', hq_pos.ne', hN32]
    ring
  exact heq.le

end BoundSetR

end Papers.arxiv_2504_06076
