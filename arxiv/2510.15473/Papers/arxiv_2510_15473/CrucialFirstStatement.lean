module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.CollisionEvents
public import Papers.arxiv_2510_15473.Concentration
public import Papers.arxiv_2510_15473.GoodEvents
public import Papers.arxiv_2510_15473.HeightProcess
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 5.1 (Part 3): Probability Bounds for Good Mixing Events

Formalizes Claim 1 (`Camera-Ready-arXiv-long.tex:1723-1730`) and Lemma 12
(`Camera-Ready-arXiv-long.tex:1658-1662`) from Section 5.1 of `arXiv:2510.15473v1`:
1. `cl_good_fixed`: fixed-matching concentration bound for `\cL^{(e(k))}(u)` under
   `\Gamma_g^{(e(k-1))}` and `\Gamma_\ell^{(e(k))}(u)`.
2. `goodEventL_bad_prob_le`: random-matching bound
   `P(\Gamma_g^{(e(k-1))} \cap \overline{\cL^{(e(k))}(u)}) ≤ n⁻⁵`.
3. `prob_goodEventE_compl_le` and `prob_goodEventE_ge`: milestone good-event probability bound
   `P(\overline{\cE^{(e(k))}}) ≤ 2 / n³`.

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section CrucialFirstStatement

private lemma finite_subgraph_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma natDiscr_le_of_avgLoad_le {V T : Type*} [Fintype V] [Nonempty V] [Fintype T]
    {cfg₀ : TokenConfig V T} {L : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7) :
    natDiscr cfg₀.load ≤ (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) ^ 7 := by
  have hsum : (∑ u : V, (cfg₀.load u : ℝ)) = (Fintype.card T : ℝ) := by
    exact_mod_cast cfg₀.sum_load
  have havg_eq : avgLoad cfg₀.load = (Fintype.card T : ℝ) / (Fintype.card V : ℝ) := by
    rw [avgLoad_def, hsum]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardT : (Fintype.card T : ℝ) ≤ (Fintype.card V : ℝ) * (L : ℝ) := by
    rw [havg_eq, div_le_iff₀ hn_pos] at havg
    have : (L : ℝ) - ε ≤ (L : ℝ) := by linarith
    nlinarith
  have hdisc_le_T : natDiscr cfg₀.load ≤ (Fintype.card T : ℝ) := by
    rw [natDiscr_def, discr_eq_sup'_sub_inf']
    obtain ⟨u, _, hu⟩ := exists_mem_eq_sup' univ_nonempty (fun w : V ↦ (cfg₀.load w : ℝ))
    obtain ⟨v, _, hv⟩ := exists_mem_eq_inf' univ_nonempty (fun w : V ↦ (cfg₀.load w : ℝ))
    rw [hu, hv]
    have hload_le : (cfg₀.load u : ℝ) ≤ (Fintype.card T : ℝ) := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ u)
    linarith [Nat.cast_nonneg (α := ℝ) (cfg₀.load v)]
  exact hdisc_le_T.trans (hcardT.trans (mul_le_mul_of_nonneg_left hL_le hn_pos.le))

/-- Claim 1 (`Camera-Ready-arXiv-long.tex:1723-1730`) for any fixed matching sequence `M`
satisfying both `\Gamma_g^{(e(k-1))}` and `\Gamma_\ell^{(e(k))}(u)`. -/
theorem cl_good_fixed {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hc_meas : ∀ s e h, Measurable (coins s e h))
    (hc_fair : ∀ s e h, P.real {ω | coins s e h ω = true} = 1 / 2)
    (hc_ind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (τg τl L : ℕ) {k : ℕ} (hk : 1 ≤ k) (hτg : 1 ≤ τg) (u : V) {ε : ℝ} (hε : 0 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    (hg : ∀ w : V, rowDistSqUniform
      (matrixProd (fun s ↦ balancingMatrix (M s)) 1 (milestone τg τl (k - 1))) w ≤
      ((Fintype.card V : ℝ) ^ 7)⁻¹)
    (hl : rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s))
      (milestone τg τl (k - 1) + 1) (milestone τg τl k)) u ≤
      (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹) :
    P.real {ω | ∃ i : T,
      let cfg₁ := hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (milestone τg τl (k - 1))
      cfg₁.loc i = u ∧
      (L : ℝ) - ε + (2 * Real.log (Fintype.card V : ℝ) ^ 4)⁻¹ <
        ∫ ω', (collisionCount (hsRun (fun s ↦ M (milestone τg τl (k - 1) + s))
          (fun s ↦ hM (milestone τg τl (k - 1) + s))
          (fun s e h ↦ coins (milestone τg τl (k - 1) + s) e h ω') cfg₁ τl) i : ℝ) ∂P} ≤
      ((Fintype.card V : ℝ) ^ 5)⁻¹ := by
  have h3 := three_le_card_of_le_log hn
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let t₁ := milestone τg τl (k - 1)
  have ht₁ : 1 ≤ t₁ := by dsimp [t₁]; rw [milestone_def]; exact hτg.trans (Nat.le_add_right τg _)
  let n : ℝ := (Fintype.card V : ℝ)
  let x : ℝ := Real.log n
  have hx_pos : 0 < x := by have := real_twenty_eight_lt_log hn; dsimp [x, n]; linarith
  let _ : MeasurableSpace (Subgraph G) := ⊤
  have hsc := isFairCoinProcess_iff (fun _ _ ↦ (⊥ : Subgraph G)) coins P |>.mpr
    ⟨hc_meas, hc_fair, hc_ind, indepFun_const_left _ _⟩ |>.shift t₁
  have hscr := (isFairCoinProcess_iff _ _ P).mp hsc
  let A := matrixProd (fun s ↦ balancingMatrix (M (t₁ + s))) 1 τl
  have hA_eq : A = matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) (milestone τg τl k) := by
    dsimp only [A]
    rw [matrixProd_shift (fun s ↦ balancingMatrix (M s)) t₁ 1 τl, milestone_pred_add τg τl hk]
  have hAds : A ∈ doublyStochastic ℝ V :=
    matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM _)) 1 τl
  let a : V → ℝ := fun w ↦ ∑ v : V, A u v * A w v
  have ha_nn : ∀ w, 0 ≤ a w := fun w ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (nonneg_of_mem_doublyStochastic hAds) (nonneg_of_mem_doublyStochastic hAds)
  have ha_sum : ∑ w : V, a w = 1 := by
    simp only [a]; rw [Finset.sum_comm]
    calc ∑ v : V, ∑ w : V, A u v * A w v
        = ∑ v : V, A u v * ∑ w : V, A w v :=
          Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ v : V, A u v :=
          Finset.sum_congr rfl fun v _ ↦ by rw [sum_col_of_mem_doublyStochastic hAds v, mul_one]
      _ = 1 := sum_row_of_mem_doublyStochastic hAds u
  have ha_l2 : ∑ w : V, a w ^ 2 ≤ (x ^ 10)⁻¹ := by
    have hstep := sum_vecMul_sq_le_of_mem_doublyStochastic
      (transpose_mem_doublyStochastic_iff.mpr hAds) (fun v ↦ A u v)
    have hleft : ∑ w : V, a w ^ 2 = ∑ w : V, ((fun v ↦ A u v) ᵥ* Aᵀ) w ^ 2 :=
      Finset.sum_congr rfl fun w _ ↦ by simp [a, Matrix.vecMul, dotProduct]
    have hAl : rowNormSq A u ≤ (x ^ 10)⁻¹ := by
      rw [hA_eq]
      exact hl
    rw [hleft]
    exact hstep.trans (by simpa [rowNormSq_apply] using hAl)
  have hsub : {ω | ∃ i : T,
      let cfg₁ := hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁
      cfg₁.loc i = u ∧
      (L : ℝ) - ε + (2 * x ^ 4)⁻¹ <
        ∫ ω', (collisionCount (hsRun (fun s ↦ M (t₁ + s)) (fun s ↦ hM (t₁ + s))
          (fun s e h ↦ coins (t₁ + s) e h ω') cfg₁ τl) i : ℝ) ∂P} ⊆
      {ω | (2 * x ^ 4)⁻¹ ≤ |∑ w : V, a w * ((hsRun M hM (fun s e h ↦ coins s e h ω)
        cfg₀ t₁).load w : ℝ) - avgLoad cfg₀.load|} := by
    rintro ω ⟨i, hi_loc, hgt⟩
    let cfg₁ := hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁
    have hvalid₁ := hsRun_preserves_isValidConfig M hM (fun s e h ↦ coins s e h ω) hvalid t₁
    have hcoll := collision_expectation_fixed_zero_le (fun s ↦ M (t₁ + s)) (fun s ↦ hM (t₁ + s))
      (fun s ↦ coins (t₁ + s)) cfg₁ hvalid₁ hscr.1 hscr.2.1 hscr.2.2.1 τl i
    rw [hi_loc] at hcoll
    have hsum_gt : (L : ℝ) - ε + (2 * x ^ 4)⁻¹ < ∑ w : V, a w * (cfg₁.load w : ℝ) :=
      hgt.trans_le hcoll
    rw [Set.mem_ofPred_eq]
    exact (le_abs_self _).trans' (by linarith)
  have hsmooth := isSmoothingSeq_of_gammaGlobal_bound hM ht₁ hn hg
  have hdisc := natDiscr_le_of_avgLoad_le hε havg hL_le
  have hpoly := card_ge_poly14_of_le_log hn
  have hκδ : n⁻¹ ≤ (2 * x ^ 4)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    have hx1 : 1 ≤ x := by linarith
    have hx4 : x ^ 4 ≤ x ^ 14 := pow_le_pow_right₀ hx1 (by decide)
    change (10 ^ 6 : ℝ) * x ^ 14 ≤ n at hpoly
    nlinarith
  have hcb := chernoffBound_hs M hM coins hc_meas hc_fair hc_ind hvalid t₁ (n * x ^ 7) n⁻¹
    ht₁ (by positivity) hdisc hsmooth a ha_nn ha_sum hκδ
  have hexp_le : 2 * Real.exp (-(((2 * x ^ 4)⁻¹ - n⁻¹) ^ 2 / (4 * ∑ w : V, a w ^ 2))) ≤
      2 * Real.exp (-((1 / (2 * x ^ 4) - n⁻¹) ^ 2 / (4 * (x ^ 10)⁻¹))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hpos : 0 < ∑ w : V, a w ^ 2 := by
      have hnn : 0 ≤ ∑ u : V, ∑ v : V, (a u - a v) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ u : V, ∑ v : V, (a u - a v) ^ 2 =
          2 * n * ∑ u : V, a u ^ 2 - 2 * (∑ u : V, a u) ^ 2 := by
        simp_rw [show ∀ u v, (a u - a v) ^ 2 = a u ^ 2 - 2 * (a u * a v) + a v ^ 2 from fun _ _ ↦
          by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hexp, ha_sum] at hnn
      have hn_pos : 0 < n := by positivity
      nlinarith [inv_pos.mpr hn_pos]
    rw [one_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  exact ((measureReal_mono hsub).trans hcb).trans (hexp_le.trans (collision_exp_le hn))

/-- Conditional probability bound on `\Gamma_g^{(e(k-1))} \cap \overline{\cL^{(e(k))}(u)}`. -/
theorem goodEventL_bad_prob_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) {k : ℕ} (u : V) {ε : ℝ} (hε : 0 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7) :
    P.real (gammaGlobal M (milestone τg τl (k - 1)) ∩
        (goodEventL M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
          coins cfg₀ P τg τl L ε k u)ᶜ) ≤
      ((Fintype.card V : ℝ) ^ 5)⁻¹ := by
  classical
  have h3 := three_le_card_of_le_log hn
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  have hτg := tauGlobal_pos_of_isMarginallyGood hMr.1 (by omega)
  let t₁ := milestone τg τl (k - 1)
  have ht₁ : 1 ≤ t₁ := by dsimp [t₁]; rw [milestone_def]; exact hτg.trans (Nat.le_add_right τg _)
  have hPl : P (gammaLocal M τl (t₁ + τl) u) ≠ 0 := by
    have hτl := tauLocal_pos_of_isMarginallyGood hMr.1 h3
    have hprob := prob_gammaLocal_ge hMr.1 (t := t₁ + τl) (Nat.le_add_left τl t₁) u
    have hlog := real_twenty_eight_lt_log hn
    have hlt : (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by decide))
    intro h0
    rw [Measure.real_def, h0] at hprob
    simp at hprob
    linarith
  obtain ⟨ha_nn, ha_sum, ha_l2⟩ :=
    avgCollisionWeight_props hMr.2.2.1 hMr.2.2.2 τl t₁ u hPl
  let a := avgCollisionWeight M P τl t₁ u
  let I := Finset.Icc 1 t₁
  have := finite_subgraph_of_finite G
  have := Fintype.ofFinite (I → Subgraph G)
  let extM (f : I → Subgraph G) (s : ℕ) : Subgraph G :=
    if hs : s ∈ I then f ⟨s, hs⟩ else ⊥
  let hextM (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) (s : ℕ) :
      (extM f.1 s).IsMatching := by
    dsimp only [extM]; split_ifs with hs
    · exact f.2 ⟨s, hs⟩
    · exact fun v hv ↦ by simp at hv
  let goodG := (Finset.univ : Finset {f : I → Subgraph G // ∀ j, (f j).IsMatching}).filter
    fun f ↦ ∀ w : V, rowDistSqUniform
      (matrixProd (fun s ↦ balancingMatrix (extM f.1 s)) 1 t₁) w ≤
      ((Fintype.card V : ℝ) ^ 7)⁻¹
  let cell (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) : Set Ω :=
    ⋂ j : I, {ω | M j.1 ω = f.1 j}
  have hcell_M (f) :
      MeasurableSet[MeasurableSpace.comap (fun ω t ↦ M t ω) inferInstance] (cell f) := by
    refine MeasurableSet.iInter fun j ↦ ?_
    exact ⟨{g : ℕ → Subgraph G | g j.1 = f.1 j},
      (measurable_pi_apply j.1) (measurableSet_singleton _), by ext; simp⟩
  have hcell_meas (f) : MeasurableSet (cell f) :=
    (measurable_pi_iff.2 hMr.2.2.2).comap_le _ (hcell_M f)
  have hcell_disj : (goodG : Set _).PairwiseDisjoint cell := fun f₁ _ f₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    refine Subtype.ext (funext fun j' ↦ ?_)
    have a1 := Set.mem_iInter.mp h1 j'
    have a2 := Set.mem_iInter.mp h2 j'
    simp only [Set.mem_ofPred_eq] at a1 a2
    exact a1.symm.trans a2
  have hG_eq : gammaGlobal M t₁ = ⋃ f ∈ goodG, cell f := by
    ext ω
    have hprod_eq : matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t₁ =
        matrixProd (fun s ↦ balancingMatrix (extM (fun j : I ↦ M j.1 ω) s)) 1 t₁ :=
      matrixProd_congr_Icc _ _ fun s hs1 hs2 ↦ by
        have hmem : s ∈ I := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
        simp only [extM, hmem, ↓reduceDIte]
    simp only [gammaGlobal_def, Set.mem_ofPred_eq, Set.mem_iUnion, cell, Set.mem_iInter,
      goodG, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, exists_prop]
    constructor
    · intro hω
      refine ⟨fun j ↦ M j.1 ω, fun j ↦ hMr.2.2.1 _ ω, ?_, fun _ ↦ rfl⟩
      rwa [← hprod_eq]
    · rintro ⟨f, _, hnorm, hmatch⟩
      have heq : extM f = extM (fun j : I ↦ M j.1 ω) := funext fun s ↦ by
        dsimp only [extM]; split_ifs with hs
        · exact (hmatch ⟨s, hs⟩).symm
        · rfl
      rw [hprod_eq, ← heq]; exact hnorm
  let n : ℝ := (Fintype.card V : ℝ)
  let x : ℝ := Real.log n
  have hbad_sub (f : {f : I → Subgraph G // ∀ j, (f j).IsMatching}) :
      cell f ∩ (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ ⊆
      cell f ∩ {ω | (2 * x ^ 4)⁻¹ ≤ |∑ w : V, a w * ((hsRun (extM f.1) (hextM f)
        (fun s e h ↦ coins s e h ω) cfg₀ t₁).load w : ℝ) - avgLoad cfg₀.load|} := by
    rintro ω ⟨hωc, hωb⟩
    refine ⟨hωc, ?_⟩
    simp only [Set.mem_compl_iff, goodEventL_def, Set.mem_ofPred_eq, not_forall, not_le] at hωb
    obtain ⟨i, hi_loc, hgt⟩ := hωb
    let cfg₁ := hsRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e h ↦ coins s e h ω) cfg₀ t₁
    have hcfg_eq : cfg₁ = hsRun (extM f.1) (hextM f)
        (fun s e h ↦ coins s e h ω) cfg₀ t₁ :=
      hsRun_congr_pos cfg₀ (fun s hs1 hs2 ↦ by
        have hmem := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
        have hm := Set.mem_iInter.mp hωc ⟨s, hmem⟩
        simp only [Set.mem_ofPred_eq] at hm
        dsimp only [extM]; split_ifs with h' <;> [exact hm; exact absurd hmem h']) (fun _ _ _ ↦ rfl)
    have hvalid₁ := hsRun_preserves_isValidConfig (fun s ↦ M s ω)
      (fun s ↦ hMr.2.2.1 s ω) (fun s e h ↦ coins s e h ω) hvalid t₁
    have hcoll := condFutCollisionExp_le hM hc t₁ u hvalid₁ hi_loc
    have hsum_gt : (L : ℝ) - ε + (x ^ 4)⁻¹ < ∑ w : V, a w * (cfg₁.load w : ℝ) :=
      hgt.trans_le hcoll
    have hx4_pos : 0 < x ^ 4 := by
      have := real_twenty_eight_lt_log hn; dsimp [x, n]; positivity
    have h2_le : (2 * x ^ 4)⁻¹ ≤ (x ^ 4)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hx4_pos]; linarith
    rw [Set.mem_ofPred_eq, ← hcfg_eq]
    exact (le_abs_self _).trans' (by linarith)
  have hcell_prob (f) (hf : f ∈ goodG) :
      P.real (cell f ∩ {ω | (2 * x ^ 4)⁻¹ ≤ |∑ w : V, a w * ((hsRun (extM f.1) (hextM f)
        (fun s e h ↦ coins s e h ω) cfg₀ t₁).load w : ℝ) - avgLoad cfg₀.load|}) ≤
      P.real (cell f) * (n ^ 5)⁻¹ := by
    let B := {ω | (2 * x ^ 4)⁻¹ ≤ |∑ w : V, a w * ((hsRun (extM f.1) (hextM f)
      (fun s e h ↦ coins s e h ω) cfg₀ t₁).load w : ℝ) - avgLoad cfg₀.load|}
    have hm_c : Measurable (fun ω s e h ↦ coins s e h ω) :=
      measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦ measurable_pi_iff.2 fun h ↦
        hcr.1 s e h
    have hB_c : MeasurableSet[MeasurableSpace.comap (fun ω s e h ↦ coins s e h ω) inferInstance]
        B := by
      let B₀ : Set (ℕ → Sym2 V → ℕ → Bool) := {c | (2 * x ^ 4)⁻¹ ≤ |∑ w : V, a w *
        ((hsRun (extM f.1) (hextM f) c cfg₀ t₁).load w : ℝ) - avgLoad cfg₀.load|}
      have hB₀ : MeasurableSet B₀ := by
        have hm1 : ∀ (r : ℕ) (e : Sym2 V) (h : ℕ),
            Measurable (fun c : ℕ → Sym2 V → ℕ → Bool ↦ c r e h) := fun r e h ↦
          (measurable_pi_apply h).comp ((measurable_pi_apply e).comp (measurable_pi_apply r))
        let _ : MeasurableSpace (TokenConfig V T) := ⊤
        have hm_hs : Measurable (fun c : ℕ → Sym2 V → ℕ → Bool ↦
            hsRun (extM f.1) (hextM f) c cfg₀ t₁) := by
          have : Countable (TokenConfig V T) := by
            refine Function.Injective.countable
              (f := fun c : TokenConfig V T ↦ (c.loc, c.height)) fun _ _ h ↦ ?_
            ext j <;> [exact congrFun (Prod.ext_iff.mp h).1 j;
              exact congrFun (Prod.ext_iff.mp h).2 j]
          intro s _
          have hset : (fun c : ℕ → Sym2 V → ℕ → Bool ↦
              hsRun (extM f.1) (hextM f) c cfg₀ t₁) ⁻¹' s =
              ⋃ cfg ∈ s, {c | hsRun (extM f.1) (hextM f) c cfg₀ t₁ = cfg} := by ext c; simp
          rw [hset]
          exact MeasurableSet.iUnion fun cfg ↦ MeasurableSet.iUnion fun _ ↦
            (coinFiltration_le hm1 t₁) _
              (measurableSet_coinFiltration_hsRun (Ω := ℕ → Sym2 V → ℕ → Bool)
                (extM f.1) (hextM f) (fun r e h (c : ℕ → Sym2 V → ℕ → Bool) ↦ c r e h)
                cfg₀ t₁ cfg)
        have hm_load (w : V) : Measurable (fun c : ℕ → Sym2 V → ℕ → Bool ↦
            ((hsRun (extM f.1) (hextM f) c cfg₀ t₁).load w : ℝ)) :=
          (measurable_from_top (f := fun c : TokenConfig V T ↦ (c.load w : ℝ))).comp hm_hs
        exact measurableSet_le measurable_const
          (continuous_abs.measurable.comp
            ((Finset.measurable_fun_sum _ fun w _ ↦
              measurable_const.mul (hm_load w)).sub measurable_const))
      exact ⟨B₀, hB₀, rfl⟩
    rw [show P.real (cell f ∩ B) = P.real (cell f) * P.real B from by
      obtain ⟨S₁, hS₁m, hS₁⟩ := hcell_M f
      obtain ⟨B₀, hB₀, hB₀eq⟩ := hB_c
      rw [← hS₁, ← hB₀eq]
      simpa [measureReal_def, Measure.real_def] using
        congrArg ENNReal.toReal (hcr.2.2.2.measure_inter_preimage_eq_mul S₁ B₀ hS₁m hB₀)]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have hsmooth := isSmoothingSeq_of_gammaGlobal_bound (hextM f) ht₁ hn
      (Finset.mem_filter.mp hf).2
    have hdisc := natDiscr_le_of_avgLoad_le hε havg hL_le
    have hpoly := card_ge_poly14_of_le_log hn
    have hκδ : n⁻¹ ≤ (2 * x ^ 4)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      have hx1 : 1 ≤ x := by linarith
      have hx4 : x ^ 4 ≤ x ^ 14 := pow_le_pow_right₀ hx1 (by decide)
      change (10 ^ 6 : ℝ) * x ^ 14 ≤ n at hpoly
      nlinarith
    have hcb := chernoffBound_hs (extM f.1) (hextM f) coins hcr.1 hcr.2.1 hcr.2.2.1 hvalid t₁
      (n * x ^ 7) n⁻¹ ht₁ (by positivity) hdisc hsmooth a ha_nn ha_sum hκδ
    have hexp_le : 2 * Real.exp (-(((2 * x ^ 4)⁻¹ - n⁻¹) ^ 2 / (4 * ∑ w : V, a w ^ 2))) ≤
        2 * Real.exp (-((1 / (2 * x ^ 4) - n⁻¹) ^ 2 / (4 * (x ^ 10)⁻¹))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hpos : 0 < ∑ w : V, a w ^ 2 := by
        have hnn : 0 ≤ ∑ u' : V, ∑ v' : V, (a u' - a v') ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : ∑ u' : V, ∑ v' : V, (a u' - a v') ^ 2 =
            2 * n * ∑ u' : V, a u' ^ 2 - 2 * (∑ u' : V, a u') ^ 2 := by
          simp_rw [show ∀ u' v', (a u' - a v') ^ 2 = a u' ^ 2 - 2 * (a u' * a v') + a v' ^ 2
            from fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        rw [hexp, ha_sum] at hnn
        have hn_pos : 0 < n := by positivity
        nlinarith [inv_pos.mpr hn_pos]
      rw [one_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact (hcb.trans hexp_le).trans (collision_exp_le hn)
  have hpart_disj : (goodG : Set _).PairwiseDisjoint
      (fun f ↦ cell f ∩ (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ) :=
    fun f₁ hf₁ f₂ hf₂ hne ↦ ((hcell_disj hf₁ hf₂ hne).mono Set.inter_subset_left
      Set.inter_subset_left)
  have hev_eq : gammaGlobal M t₁ ∩
      (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ =
      ⋃ f ∈ goodG, cell f ∩
        (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ := by
    rw [hG_eq]; ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨f, hfg, hfc⟩, hbad⟩ ↦ ⟨f, hfg, hfc, hbad⟩,
      fun ⟨f, hfg, hfc, hbad⟩ ↦ ⟨⟨f, hfg, hfc⟩, hbad⟩⟩
  have hcompl_meas : MeasurableSet
      (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ :=
    ((processFiltration_le hMr.2.2.2 hcr.1 t₁) _
      (measurableSet_processFiltration_goodEventL M _ coins cfg₀ hvalid P τg τl L ε k u)).compl
  rw [show gammaGlobal M (milestone τg τl (k - 1)) ∩
      (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ =
      gammaGlobal M t₁ ∩
        (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ from rfl,
    hev_eq, measureReal_biUnion_finset hpart_disj fun f _ ↦ (hcell_meas f).inter hcompl_meas]
  calc ∑ f ∈ goodG, P.real (cell f ∩
        (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ)
      ≤ ∑ f ∈ goodG, P.real (cell f) * (n ^ 5)⁻¹ :=
        Finset.sum_le_sum fun f hf ↦ (measureReal_mono (hbad_sub f)).trans (hcell_prob f hf)
    _ = (∑ f ∈ goodG, P.real (cell f)) * (n ^ 5)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = P.real (gammaGlobal M t₁) * (n ^ 5)⁻¹ := by
        rw [hG_eq, measureReal_biUnion_finset hcell_disj fun f _ ↦ hcell_meas f]
    _ ≤ 1 * (n ^ 5)⁻¹ :=
        mul_le_mul_of_nonneg_right (measureReal_le_one) (by positivity)
    _ = (n ^ 5)⁻¹ := one_mul _

/-- Lemma 12 (`Camera-Ready-arXiv-long.tex:1658-1662`): for every milestone `k : ℕ`,
`P((goodEventE ... k)ᶜ) ≤ 2 / n^3`. -/
theorem prob_goodEventE_compl_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7) :
    P.real (goodEventE M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε k)ᶜ ≤
      2 / (Fintype.card V : ℝ) ^ 3 := by
  have h3 := three_le_card_of_le_log hn
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hτg := tauGlobal_pos_of_isMarginallyGood hMr.1 (by omega)
  by_cases hk : k = 0
  · subst hk
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have heq : goodEventE M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε 0 =
        gammaGlobal M (milestone τg τl 0) := by
      ext ω
      simp only [goodEventE_def, Set.mem_iInter, goodEventEAt_def, ↓reduceIte]
      exact ⟨fun h ↦ h (Classical.arbitrary V), fun h _ ↦ h⟩
    rw [heq]
    have hprob := prob_gammaGlobal_ge hMr.2.2.1 hMr.1 (t := milestone τg τl 0) (by simp)
    have hmeas : MeasurableSet (gammaGlobal M (milestone τg τl 0)) :=
      (processFiltration_le hMr.2.2.2 ((isFairCoinProcess_iff M coins P).mp hc).1
        (milestone τg τl 0)) _ (measurableSet_processFiltration_gammaGlobal M coins _)
    have hcompl := measureReal_compl hmeas (μ := P)
    rw [probReal_univ] at hcompl
    have h1 : P.real (gammaGlobal M (milestone τg τl 0))ᶜ ≤ ((Fintype.card V : ℝ) ^ 3)⁻¹ := by
      linarith
    have h2 : ((Fintype.card V : ℝ) ^ 3)⁻¹ ≤ 2 / (Fintype.card V : ℝ) ^ 3 := by
      rw [← one_div, div_le_div_iff_of_pos_right (by positivity)]; norm_num
    exact h1.trans h2
  · let t₁ := milestone τg τl (k - 1)
    have hsub : (goodEventE M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k)ᶜ ⊆
        (gammaGlobal M t₁)ᶜ ∪ ⋃ u : V, (gammaGlobal M t₁ ∩
          (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ) := by
      intro ω hω
      simp only [goodEventE_def, Set.compl_iInter, Set.mem_iUnion, goodEventEAt_def, hk,
        ↓reduceIte, Set.compl_inter, Set.compl_union, compl_compl, Set.mem_union,
        Set.mem_inter_iff] at hω ⊢
      obtain ⟨u, hgu | ⟨_, hlu⟩⟩ := hω
      · exact Or.inl hgu
      · by_cases hg : ω ∈ gammaGlobal M t₁
        · exact Or.inr ⟨u, hg, hlu⟩
        · exact Or.inl hg
    have hprob_g : P.real (gammaGlobal M t₁)ᶜ ≤ ((Fintype.card V : ℝ) ^ 3)⁻¹ := by
      have ht₁_le : τg ≤ t₁ := by dsimp [t₁]; rw [milestone_def]; exact Nat.le_add_right τg _
      have hprob := prob_gammaGlobal_ge hMr.2.2.1 hMr.1 ht₁_le
      have hmeas : MeasurableSet (gammaGlobal M t₁) :=
        (processFiltration_le hMr.2.2.2 ((isFairCoinProcess_iff M coins P).mp hc).1 t₁) _
          (measurableSet_processFiltration_gammaGlobal M coins t₁)
      have hcompl := measureReal_compl hmeas (μ := P)
      rw [probReal_univ] at hcompl
      linarith
    have hprob_u : ∀ u : V, P.real (gammaGlobal M t₁ ∩
        (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ) ≤
        ((Fintype.card V : ℝ) ^ 5)⁻¹ := fun u ↦
      goodEventL_bad_prob_le hM hc hvalid L u hε havg hn hL_le
    calc P.real (goodEventE M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k)ᶜ
        ≤ P.real ((gammaGlobal M t₁)ᶜ ∪ ⋃ u : V, (gammaGlobal M t₁ ∩
            (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ)) :=
          measureReal_mono hsub
      _ ≤ P.real (gammaGlobal M t₁)ᶜ + P.real (⋃ u : V, (gammaGlobal M t₁ ∩
            (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ)) :=
          measureReal_union_le _ _
      _ ≤ ((Fintype.card V : ℝ) ^ 3)⁻¹ + ∑ u : V, P.real (gammaGlobal M t₁ ∩
            (goodEventL M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k u)ᶜ) :=
          add_le_add hprob_g (measureReal_iUnion_fintype_le _)
      _ ≤ ((Fintype.card V : ℝ) ^ 3)⁻¹ +
            ∑ _ : V, ((Fintype.card V : ℝ) ^ 5)⁻¹ :=
          add_le_add le_rfl (Finset.sum_le_sum fun u _ ↦ hprob_u u)
      _ = ((Fintype.card V : ℝ) ^ 3)⁻¹ +
            (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 5)⁻¹ := by
          simp [nsmul_eq_mul]
      _ ≤ 2 / (Fintype.card V : ℝ) ^ 3 := by
          have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ Fintype.card V)
          have hpow : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 5)⁻¹ ≤
              ((Fintype.card V : ℝ) ^ 3)⁻¹ := by
            have hne : (Fintype.card V : ℝ) ≠ 0 := by linarith
            rw [show (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 5)⁻¹ =
              ((Fintype.card V : ℝ) ^ 4)⁻¹ by field_simp [hne]]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by decide))
          linarith [show 2 * ((Fintype.card V : ℝ) ^ 3)⁻¹ = 2 / (Fintype.card V : ℝ) ^ 3 by ring]

/-- Lower bound form of Lemma 12 (`Camera-Ready-arXiv-long.tex:1658-1662`):
`1 - 2 / n^3 ≤ P(goodEventE ... k)`. -/
theorem prob_goodEventE_ge {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7) :
    1 - 2 / (Fintype.card V : ℝ) ^ 3 ≤
      P.real (goodEventE M (fun s ω ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        coins cfg₀ P τg τl L ε k) := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hmeas : MeasurableSet
      (goodEventE M (fun s ω ↦ hMr.2.2.1 s ω) coins cfg₀ P τg τl L ε k) :=
    (processFiltration_le hMr.2.2.2 ((isFairCoinProcess_iff M coins P).mp hc).1
      (milestone τg τl k)) _ (measurableSet_processFiltration_goodEventE M _ coins cfg₀ hvalid P
        τg τl L ε k)
  have hcompl := measureReal_compl hmeas (μ := P)
  rw [probReal_univ] at hcompl
  have hle := prob_goodEventE_compl_le hM hc hvalid L k hε havg hn hL_le
  linarith

end CrucialFirstStatement

end Papers.arxiv_2510_15473
