module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.IntervalPolyTheorem
public import Papers.arxiv_2511_10851.RandomizedDDFTheorem

/-!
# Theorem 4.8 & Unconditional Smooth-Degree DDF Corollary

This module packages `randomizedDDFProg` with `degreeSmoothPrimeFactorsProg` into
`randomizedDDFFromIntProg` (taking `(w, P) : F[X] × ℕ` directly) to establish Theorem 4.8
(`\label{thm:randomized-DD}`, `distinct_degree_factor.tex` lines 356–360) and its unconditional
`(n ^ α)`-smooth distinct-degree factorization corollary (`distinct_degree_factor.tex`
lines 377–379) of Chris Umans and Siki Wang, `arXiv:2511.10851`, under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

section RandomizedDDFFromInt

private lemma bitLen_add_le_rddf (x y : ℕ) :
    Computability.bitLen (x + y) ≤ Computability.bitLen x + Computability.bitLen y := by
  refine bitLen_le_of_lt_two_pow (Nat.add_pos_left (Computability.bitLen_pos x) _) ?_
  have hx := bitLen_lt_two_pow x
  have hy := bitLen_lt_two_pow y
  have : 1 ≤ 2 ^ Computability.bitLen x := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ Computability.bitLen y := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

/-- Randomized distinct-degree factorization program taking `(w, P) : F[X] × ℕ` directly
(extracting prime factors `p ≤ deg(w)` of `P` via `degreeSmoothPrimeFactorsProg` and invoking
`randomizedDDFProg`). -/
def randomizedDDFFromIntProg :
    Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly) where
  numCoins :=
    { expr := fun inp ↦
        .letBind (.fst inp) fun w ↦
        .letBind (.snd inp) fun P ↦
        .letBind (.polyDeg w) fun dw ↦
        .letBind (.pair dw P) fun dP ↦
        .letBind (degreeSmoothPrimeFactorsProg.expr dP) fun R ↦
        .letBind (.pair w R) fun wR ↦
        randomizedDDFProg.numCoins.expr wR }
  body :=
    { expr := fun inpC ↦
        .letBind (.fst inpC) fun inp ↦
        .letBind (.snd inpC) fun coins ↦
        .letBind (.fst inp) fun w ↦
        .letBind (.snd inp) fun P ↦
        .letBind (.polyDeg w) fun dw ↦
        .letBind (.pair dw P) fun dP ↦
        .letBind (degreeSmoothPrimeFactorsProg.expr dP) fun R ↦
        .letBind (.pair w R) fun wR ↦
        .letBind (.pair wR coins) fun wRC ↦
        randomizedDDFProg.body.expr wRC }

lemma randomizedDDFFromIntProg_eval_eq {F : Type u} [Field F]
    (w : F[X]) (P : ℕ) :
    let R := degreeSmoothPrimeFactorsProg.eval F (w.natDegree, P)
    randomizedDDFFromIntProg.numCoins.eval F (w, P) =
      randomizedDDFProg.numCoins.eval F (w, R) ∧
    ∀ coins : List Bool,
      randomizedDDFFromIntProg.body.eval F ((w, P), coins) =
        randomizedDDFProg.body.eval F ((w, R), coins) := by
  intro R
  have hdspf_ev : Computability.evalExpr F
      (degreeSmoothPrimeFactorsProg.expr (ULift.up w.natDegree, ULift.up P)) =
      R.map ULift.up :=
    evalExpr_prog degreeSmoothPrimeFactorsProg (R := F) (β := List ℕ) (w.natDegree, P)
  refine ⟨?_, fun coins ↦ ?_⟩
  · have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (w, P) =
        (w, ULift.up P) := rfl
    have hnc_ev := evalExpr_prog randomizedDDFProg.numCoins (R := F) (β := ℕ) (w, R)
    change Computability.evalExpr F (randomizedDDFProg.numCoins.expr (w, R.map ULift.up)) =
      ULift.up (randomizedDDFProg.numCoins.eval F (w, R)) at hnc_ev
    rw [algProg_eval_eq, hto]; dsimp only [randomizedDDFFromIntProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_pair]
    rw [hdspf_ev, hnc_ev]; rfl
  · have hto : Computability.AlgType.toSem (R := F)
        (t := .prod (.prod .poly .nat) (.list .bool)) ((w, P), coins) =
        ((w, ULift.up P), coins.map ULift.up) := rfl
    have hbd_ev := evalExpr_prog randomizedDDFProg.body (R := F) (β := List F[X]) ((w, R), coins)
    rw [(toSem_list_poly _).1] at hbd_ev
    change Computability.evalExpr F
      (randomizedDDFProg.body.expr ((w, R.map ULift.up), coins.map ULift.up)) =
      randomizedDDFProg.body.eval F ((w, R), coins) at hbd_ev
    rw [algProg_eval_eq, hto, (toSem_list_poly _).2]; dsimp only [randomizedDDFFromIntProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_pair]
    exact hdspf_ev ▸ hbd_ev

/-- Congruence/monotonicity of `RandAlgProg.succeedsWithProb` across coin-count equality and
pointwise body implication. -/
lemma randAlgProg_succeedsWithProb_congr {F : Type u} [Field F]
    {s₁ s₂ t : Computability.ValTy}
    (P₁ : Computability.RandAlgProg.{u} s₁ t)
    (P₂ : Computability.RandAlgProg.{u} s₂ t)
    {α₁ α₂ β : Type*} [Computability.AlgType F s₁ α₁]
    [Computability.AlgType F s₂ α₂] [Computability.AlgType F t β]
    {x₁ : α₁} {x₂ : α₂} {good₁ good₂ : β → Prop} {p : ℝ}
    (hnc : P₁.numCoins.eval F x₁ = P₂.numCoins.eval F x₂)
    (hbd : ∀ cs : List Bool,
      good₂ (P₂.body.eval F (x₂, cs)) → good₁ (P₁.body.eval F (x₁, cs)))
    (hbase : P₂.succeedsWithProb F x₂ good₂ p) :
    P₁.succeedsWithProb F x₁ good₁ p := by
  classical
  have hpow : p * (2 : ℝ) ^ (P₁.numCoins.eval F x₁) =
      p * (2 : ℝ) ^ (P₂.numCoins.eval F x₂) := by rw [hnc]
  rw [randAlgProg_succeedsWithProb_eq, hpow]
  rw [randAlgProg_succeedsWithProb_eq] at hbase
  refine hbase.trans (Nat.cast_le.mpr ?_)
  rw [randAlgProg_successCount_eq, randAlgProg_successCount_eq]
  let f : (Fin (P₂.numCoins.eval F x₂) → Bool) ↪ (Fin (P₁.numCoins.eval F x₁) → Bool) :=
    ⟨fun c ↦ c ∘ finCongr hnc, fun c₁ c₂ h ↦ funext fun i ↦ by
      simpa using congrFun h ((finCongr hnc).symm i)⟩
  rw [← Finset.card_map f]
  refine Finset.card_le_card fun c' hc' ↦ ?_
  rcases Finset.mem_map.mp hc' with ⟨c, hc, rfl⟩
  have hc_good : good₂ (P₂.evalWithCoins F x₂ c) :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hc).2
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
  change good₁ (P₁.body.eval F (x₁, List.ofFn (c ∘ finCongr hnc)))
  have hof : List.ofFn (c ∘ finCongr hnc) = List.ofFn c :=
    List.ext_getElem (by simp [hnc]) fun j _ _ ↦ by simp
  rw [hof]
  exact hbd (List.ofFn c) hc_good

/-- Probabilistic correctness of `randomizedDDFFromIntProg` on `(w, P)`: whenever `1 ≤ P`, `w` is
monic and squarefree, and every irreducible factor of `w` has degree dividing `P`,
`randomizedDDFFromIntProg` outputs `distinctDegreeFactors w` with probability `≥ 3 / 4`. -/
theorem randomizedDDFFromIntProg_succeedsWithProb {F : Type u} [Field F] [Finite F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    {P : ℕ} (hP1 : 1 ≤ P)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P) :
    randomizedDDFFromIntProg.succeedsWithProb F (w, P)
      (fun out ↦ IsDistinctDegreeFactorization w out ∧ out = distinctDegreeFactors w) (3 / 4) := by
  set R := degreeSmoothPrimeFactorsProg.eval F (w.natDegree, P)
  obtain ⟨hR_props, _⟩ :=
    degreeSmoothPrimeFactorsProg_spec (F := F) Computability.quasiLinearMcCost w.natDegree P
  obtain ⟨hR_pr_le, _, _, hR_cov⟩ := hR_props hP1
  have hR_pr : ∀ r ∈ R, r.Prime := fun r hr ↦ (hR_pr_le r hr).1
  have hw_dvd_R : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod := by
    intro u hu_irr hu_w
    have hu_le : u.natDegree ≤ w.natDegree :=
      Polynomial.natDegree_le_of_dvd hu_w hw_mon.ne_zero
    exact hR_cov u.natDegree hu_irr.natDegree_pos (hw_dvd u hu_irr hu_w) fun q _ hqu ↦
      (Nat.le_of_dvd hu_irr.natDegree_pos hqu).trans hu_le
  have hbase := randomizedDDFProg_succeedsWithProb hw_mon hw_sq hR_pr hw_dvd_R
  obtain ⟨hnc_eq, hbd_eq⟩ := randomizedDDFFromIntProg_eval_eq (F := F) w P
  exact randAlgProg_succeedsWithProb_congr _ _ hnc_eq (fun cs h ↦ by rwa [hbd_eq]) hbase

/-- Sharp component-level bounds (`linear` in `bP := bitLen (dw + P + 16)` and polylogarithmic in
`bLog := bitLen (2 * dw + bP + 16)`) for `randomizedDDFFromIntProg`. -/
theorem randomizedDDFFromIntProg_component_bounds {F : Type u} [Field F] [Fintype F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w) (hdw1 : 1 ≤ w.natDegree)
    {P : ℕ} (hP1 : 1 ≤ P)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P) :
    let dw := w.natDegree
    let bP := Computability.bitLen (dw + P + 16)
    let bLog := Computability.bitLen (2 * dw + bP + 16)
    let qB := Computability.bitLen (Fintype.card F)
    randomizedDDFFromIntProg.numCoins.eval F (w, P) ≤
      6000 * dw * bP * bLog ^ 4 ∧
    (∀ mc : ℕ → ℕ → ℕ,
      randomizedDDFFromIntProg.numCoins.bitCost F mc (w, P) ≤
        6000 * dw * bP * bLog ^ 4 * qB) ∧
    (∀ allCoins : List Bool,
      ∀ p ∈ randomizedDDFFromIntProg.body.eval F ((w, P), allCoins),
        p.natDegree ≤ dw) ∧
    (∀ allCoins : List Bool,
      randomizedDDFFromIntProg.body.bitCost F Computability.quasiLinearMcCost
          ((w, P), allCoins) ≤
        8000000000000 * dw * bP * bLog ^ 14 * qB ^ 3) ∧
    (∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ allCoins : List Bool,
      (randomizedDDFFromIntProg.body.bitCost F (Computability.kuMcCost ε)
          ((w, P), allCoins) : ℝ) ≤
        75000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) *
          (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3) := by
  intro dw bP bLog qB
  set R := degreeSmoothPrimeFactorsProg.eval F (dw, P)
  obtain ⟨hR_props, _⟩ :=
    degreeSmoothPrimeFactorsProg_spec (F := F) Computability.quasiLinearMcCost dw P
  obtain ⟨hR_pr_le, hR_dvd, hR_len, hR_cov⟩ := hR_props hP1
  have hR_pr : ∀ r ∈ R, r.Prime := fun r hr ↦ (hR_pr_le r hr).1
  have hR_prod_le : R.prod ≤ P := Nat.le_of_dvd hP1 hR_dvd
  have hrLen_le : R.length ≤ bP := hR_len.trans (Computability.bitLen_mono (by omega))
  have hw_dvd_R : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod := by
    intro u hu_irr hu_w
    have hu_le : u.natDegree ≤ dw := Polynomial.natDegree_le_of_dvd hu_w hw_mon.ne_zero
    exact hR_cov u.natDegree hu_irr.natDegree_pos (hw_dvd u hu_irr hu_w) fun q _ hqu ↦
      (Nat.le_of_dvd hu_irr.natDegree_pos hqu).trans hu_le
  have hbP5 : 5 ≤ bP :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
  have hbLog5 : 5 ≤ bLog :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  have hbW_le : Computability.bitLen (2 * dw + R.length + 16) ≤ bLog :=
    Computability.bitLen_mono (by omega)
  have hbP2_le : Computability.bitLen (P + 2) ≤ bP :=
    Computability.bitLen_mono (by omega)
  have hbbP2_le : Computability.bitLen (Computability.bitLen (P + 2)) ≤ bLog :=
    (Computability.bitLen_mono hbP2_le).trans (Computability.bitLen_mono (by omega))
  have hdP_le : Computability.bitLen (dw + P + 4) ≤ bP :=
    Computability.bitLen_mono (by omega)
  have hbbdP_le : Computability.bitLen (Computability.bitLen (dw + P + 4)) ≤ bLog :=
    (Computability.bitLen_mono hdP_le).trans (Computability.bitLen_mono (by omega))
  have hdspf_ev : Computability.evalExpr F
      (degreeSmoothPrimeFactorsProg.expr (ULift.up dw, ULift.up P)) = R.map ULift.up :=
    evalExpr_prog degreeSmoothPrimeFactorsProg (R := F) (β := List ℕ) (dw, P)
  have hbody_decomp : ∀ (mc : ℕ → ℕ → ℕ) (allCoins : List Bool),
      randomizedDDFFromIntProg.body.bitCost F mc ((w, P), allCoins) ≤
        (dw + 1) * qB + 20 +
          degreeSmoothPrimeFactorsProg.bitCost F mc (dw, P) +
          randomizedDDFProg.body.bitCost F mc ((w, R), allCoins) := fun mc allCoins ↦ by
    have hto : Computability.AlgType.toSem (R := F)
        (t := .prod (.prod .poly .nat) (.list .bool)) ((w, P), allCoins) =
        ((w, ULift.up P), allCoins.map ULift.up) := rfl
    have hdspf_c := bitCostExpr_prog mc degreeSmoothPrimeFactorsProg (R := F) (dw, P)
    change Computability.bitCostExpr F mc
      (degreeSmoothPrimeFactorsProg.expr (ULift.up w.natDegree, ULift.up P)) = _ at hdspf_c
    have hdspf_ev' : Computability.evalExpr F
        (degreeSmoothPrimeFactorsProg.expr (ULift.up w.natDegree, ULift.up P)) = R.map ULift.up :=
      hdspf_ev
    have hbd_c := bitCostExpr_prog mc randomizedDDFProg.body (R := F) ((w, R), allCoins)
    change Computability.bitCostExpr F mc
      (randomizedDDFProg.body.expr ((w, R.map ULift.up), allCoins.map ULift.up)) = _ at hbd_c
    rw [algProg_bitCost_eq, hto]; dsimp only [randomizedDDFFromIntProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, hdspf_c, hdspf_ev',
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, hbd_c]
    simp only [Nat.card_eq_fintype_card, Computability.degSize_def, ← add_assoc]
    dsimp only [dw, qB]
    linarith
  have hdspf_over_ub : ∀ mc : ℕ → ℕ → ℕ,
      (dw + 1) * qB + 20 + degreeSmoothPrimeFactorsProg.bitCost F mc (dw, P) ≤
        2000 * dw * bP * bLog ^ 14 * qB ^ 3 := fun mc ↦ by
    have hdspf_mc := (degreeSmoothPrimeFactorsProg_spec (F := F) mc dw P).2
    set M_u := dw * bP * bLog ^ 14 * qB ^ 3
    have hM1 : 1 ≤ M_u :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by omega))
    have h1 : degreeSmoothPrimeFactorsProg.bitCost F mc (dw, P) ≤ 1024 * M_u := by
      calc _ ≤ 512 * (2 * dw) * bP * bLog ^ 4 :=
            hdspf_mc.trans (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 512 (by omega)) hdP_le)
              (Nat.pow_le_pow_left hbbdP_le 4))
        _ = 1024 * (dw * bP * bLog ^ 4 * 1) := by ring
        _ ≤ 1024 * M_u :=
            Nat.mul_le_mul_left 1024 (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 14)))
              (Nat.one_le_pow 3 qB (by omega)))
    have h2 : (dw + 1) * qB ≤ 2 * M_u := by
      calc (dw + 1) * qB ≤ (2 * dw) * qB := Nat.mul_le_mul_right qB (by omega)
        _ = 2 * (dw * 1 * 1 * qB ^ 1) := by ring
        _ ≤ 2 * M_u :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left dw (by omega))
                (Nat.one_le_pow 14 bLog (by omega)))
              (Nat.pow_le_pow_right hqB1 (by decide : 1 ≤ 3)))
    dsimp only [M_u] at h1 h2 hM1; linarith only [h1, h2, hM1]
  obtain ⟨hnc_eq, hbd_eq⟩ := randomizedDDFFromIntProg_eval_eq (F := F) w P
  refine ⟨?_, fun mc ↦ ?_, fun allCoins p hp ↦ ?_, fun allCoins ↦ ?_,
    fun ε hε0 hε1 allCoins ↦ ?_⟩
  · rw [hnc_eq, show degreeSmoothPrimeFactorsProg.eval F (w.natDegree, P) = R from rfl,
      show randomizedDDFProg.numCoins = rddfNumCoinsProg from rfl,
      (rddfNumCoinsProg_spec Computability.quasiLinearMcCost w R).1]
    rw [rddfTotalCoins_eq]
    simp only [show ¬ (w.natDegree = 0) by omega, ↓reduceIte]
    change rddfDMax dw R.length * rddfRoundCoins dw R.length ≤ _
    have hL0 : rddfL0 dw ≤ bLog := by
      dsimp only [bLog]; rw [rddfL0_eq, rddfN0_eq]
      exact Computability.bitLen_mono (by split_ifs <;> omega)
    have hbR : Computability.bitLen (R.length + 2) ≤ bLog :=
      Computability.bitLen_mono (by omega)
    have hbr0 : Computability.bitLen R.length ≤ bLog :=
      Computability.bitLen_mono (by omega)
    have hDm : rddfDMax dw R.length ≤ 10 * bLog ^ 2 := by
      rw [rddfDMax_eq]
      have h1 : 8 * rddfL0 dw * Computability.bitLen (R.length + 2) ≤ 8 * bLog ^ 2 := by
        calc _ ≤ 8 * bLog * bLog := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hL0) hbR
          _ = 8 * bLog ^ 2 := by ring
      have h2 : 8 * rddfL0 dw ≤ 2 * bLog ^ 2 := by nlinarith only [hL0, hbLog5]
      omega
    have htc : rddfTrialCoins R.length ≤ 3 * bP * bLog := by
      rw [rddfTrialCoins_eq, rddfKBlock_eq]
      have hk : 2 * Computability.bitLen R.length + 4 ≤ 3 * bLog := by omega
      calc R.length * _ ≤ bP * (3 * bLog) := Nat.mul_le_mul hrLen_le hk
        _ = 3 * bP * bLog := by ring
    have hTt : rddfTTrials dw R.length ≤ 36 * bLog := by
      rw [rddfTTrials_eq]; omega
    have hrc : rddfRoundCoins dw R.length ≤ 108 * dw * bP * bLog ^ 2 := by
      rw [rddfRoundCoins_eq, rddfNodeCoins_eq]
      calc dw * (rddfTTrials dw R.length * rddfTrialCoins R.length)
          ≤ dw * ((36 * bLog) * (3 * bP * bLog)) :=
            Nat.mul_le_mul_left dw (Nat.mul_le_mul hTt htc)
        _ = 108 * dw * bP * bLog ^ 2 := by ring
    calc rddfDMax dw R.length * rddfRoundCoins dw R.length
        ≤ (10 * bLog ^ 2) * (108 * dw * bP * bLog ^ 2) := Nat.mul_le_mul hDm hrc
      _ = 1080 * dw * bP * bLog ^ 4 := by ring
      _ ≤ 6000 * dw * bP * bLog ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  · have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (w, P) =
        (w, ULift.up P) := rfl
    have hdspf_c := bitCostExpr_prog mc degreeSmoothPrimeFactorsProg (R := F) (dw, P)
    change Computability.bitCostExpr F mc
      (degreeSmoothPrimeFactorsProg.expr (ULift.up w.natDegree, ULift.up P)) = _ at hdspf_c
    have hdspf_ev' : Computability.evalExpr F
        (degreeSmoothPrimeFactorsProg.expr (ULift.up w.natDegree, ULift.up P)) = R.map ULift.up :=
      hdspf_ev
    have hnc_c2 := bitCostExpr_prog mc randomizedDDFProg.numCoins (R := F) (w, R)
    change Computability.bitCostExpr F mc
      (randomizedDDFProg.numCoins.expr (w, R.map ULift.up)) = _ at hnc_c2
    rw [algProg_bitCost_eq, hto]; dsimp only [randomizedDDFFromIntProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, hdspf_c, hdspf_ev',
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, hnc_c2]
    simp only [Nat.card_eq_fintype_card, Computability.degSize_def, ← add_assoc]
    have hc1 := (degreeSmoothPrimeFactorsProg_spec (F := F) mc dw P).2
    have hc1_ub : degreeSmoothPrimeFactorsProg.bitCost F mc (dw, P) ≤
        1024 * dw * bP * bLog ^ 4 * qB := by
      calc _ ≤ 512 * (2 * dw) * bP * bLog ^ 4 :=
            hc1.trans (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left 512 (by omega)) hdP_le)
              (Nat.pow_le_pow_left hbbdP_le 4))
        _ = 1024 * dw * bP * bLog ^ 4 * 1 := by ring
        _ ≤ 1024 * dw * bP * bLog ^ 4 * qB := Nat.mul_le_mul_left _ hqB1
    have hc2 := (rddfNumCoinsProg_spec mc w R).2
    change randomizedDDFProg.numCoins.bitCost F mc (w, R) ≤ _ at hc2
    have hc2_ub : randomizedDDFProg.numCoins.bitCost F mc (w, R) ≤
        4000 * dw * bP * bLog ^ 4 * qB := by
      have hdw4 : dw + 4 ≤ 5 * dw := by omega
      calc randomizedDDFProg.numCoins.bitCost F mc (w, R)
          ≤ 800 * (5 * dw) * bLog ^ 4 * qB :=
            hc2.trans (Nat.mul_le_mul_right qB
              (Nat.mul_le_mul (Nat.mul_le_mul_left 800 hdw4)
                (Nat.pow_le_pow_left hbW_le 4)))
        _ = 4000 * dw * 1 * bLog ^ 4 * qB := by ring
        _ ≤ 4000 * dw * bP * bLog ^ 4 * qB :=
            Nat.mul_le_mul_right qB
              (Nat.mul_le_mul_right (bLog ^ 4) (Nat.mul_le_mul_left (4000 * dw) (by omega)))
    have hover : (dw + 1) * qB + 10 ≤ 20 * dw * bP * bLog ^ 4 * qB := by
      have h1 : 1 ≤ bP * bLog ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hdq : (dw + 1) * qB ≤ 2 * dw * (bP * bLog ^ 4) * qB := by
        calc (dw + 1) * qB ≤ (2 * dw) * 1 * qB := by
              rw [mul_one]; exact Nat.mul_le_mul_right qB (by omega)
          _ ≤ 2 * dw * (bP * bLog ^ 4) * qB :=
              Nat.mul_le_mul_right qB (Nat.mul_le_mul_left (2 * dw) h1)
      have h10 : 1 ≤ dw * (bP * bLog ^ 4) * qB :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hrw1 : 2 * dw * (bP * bLog ^ 4) * qB = 2 * (dw * bP * bLog ^ 4 * qB) := by ring
      have hrw2 : dw * (bP * bLog ^ 4) * qB = dw * bP * bLog ^ 4 * qB := by ring
      have hrw3 : 20 * dw * bP * bLog ^ 4 * qB = 20 * (dw * bP * bLog ^ 4 * qB) := by ring
      linarith only [hdq, h10, hrw1, hrw2, hrw3]
    dsimp only [dw, qB] at hover ⊢
    linarith
  · rw [hbd_eq allCoins, show degreeSmoothPrimeFactorsProg.eval F (w.natDegree, P) = R from rfl]
      at hp
    exact randomizedDDFProg_body_deg_le hw_mon hw_sq hR_pr hw_dvd_R allCoins p hp
  · have hdec := hbody_decomp Computability.quasiLinearMcCost allCoins
    have hov := hdspf_over_ub Computability.quasiLinearMcCost
    have hc_body := randomizedDDFProg_body_bitCost_quasiLinear_le hw_mon hw_sq hdw1
      hR_pr hw_dvd_R hR_prod_le allCoins
    have hr_bp : R.length + Computability.bitLen (P + 2) + 1 ≤ 3 * bP := by omega
    have hc_body_ub : randomizedDDFProg.body.bitCost F Computability.quasiLinearMcCost
        ((w, R), allCoins) ≤
        7800000000000 * dw * bP * bLog ^ 14 * qB ^ 3 := by
      calc _ ≤ 2600000000000 * dw * (3 * bP) * bLog ^ 11 * bLog ^ 3 * qB ^ 3 :=
            hc_body.trans (Nat.mul_le_mul_right _
              (Nat.mul_le_mul
                (Nat.mul_le_mul
                  (Nat.mul_le_mul_left _ hr_bp)
                  (Nat.pow_le_pow_left hbW_le 11))
                (Nat.pow_le_pow_left hbbP2_le 3)))
        _ = 7800000000000 * dw * bP * bLog ^ 14 * qB ^ 3 := by ring
    linarith
  · have hdec_r : (randomizedDDFFromIntProg.body.bitCost F (Computability.kuMcCost ε)
        ((w, P), allCoins) : ℝ) ≤
        ((2000 * dw * bP * bLog ^ 14 * qB ^ 3 : ℕ) : ℝ) +
          (randomizedDDFProg.body.bitCost F (Computability.kuMcCost ε)
            ((w, R), allCoins) : ℝ) := by
      have h1 := (hbody_decomp (Computability.kuMcCost ε) allCoins).trans
        (Nat.add_le_add_right (hdspf_over_ub (Computability.kuMcCost ε)) _)
      exact_mod_cast h1
    have hc_ku := randomizedDDFProg_body_bitCost_ku_le hε0 hε1 hw_mon hw_sq hdw1
      hR_pr hw_dvd_R hR_prod_le allCoins
    have hr_bp_r : ((R.length + Computability.bitLen (P + 2) + 1 : ℕ) : ℝ) ≤ 3 * (bP : ℝ) := by
      exact_mod_cast (by omega : R.length + Computability.bitLen (P + 2) + 1 ≤ 3 * bP)
    have hbW_r : (Computability.bitLen (2 * dw + R.length + 16) : ℝ) ≤ (bLog : ℝ) := by
      exact_mod_cast hbW_le
    have hbbP_r : (Computability.bitLen (Computability.bitLen (P + 2)) : ℝ) ≤ (bLog : ℝ) := by
      exact_mod_cast hbbP2_le
    have hc_ku_ub : (randomizedDDFProg.body.bitCost F (Computability.kuMcCost ε)
        ((w, R), allCoins) : ℝ) ≤
        72000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) *
          (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
      calc _ ≤ 24000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε * (3 * (bP : ℝ)) *
              (bLog : ℝ) ^ 11 * (bLog : ℝ) ^ 3 * (qB : ℝ) ^ 3 := by
            refine hc_ku.trans ?_; gcongr
        _ = 72000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) *
              (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by ring
    have hov_ku : ((2000 * dw * bP * bLog ^ 14 * qB ^ 3 : ℕ) : ℝ) ≤
        2000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) *
          (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
      have hd_rpow : (1 : ℝ) ≤ (dw : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hdw1) hε0
      push_cast
      calc 2000 * (dw : ℝ) * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3
          = 2000 * (dw : ℝ) * 1 * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by ring
        _ ≤ 2000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
            gcongr
    linarith [show 0 ≤ (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) *
      (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 by positivity]

private lemma bP_bLog_bounds_of_le_exp {n dw P : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα : 0 ≤ α)
    (hdn : dw ≤ n) (hP_exp : P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊) :
    let bP := Computability.bitLen (dw + P + 16)
    let bLog := Computability.bitLen (2 * dw + bP + 16)
    (bP : ℝ) ≤ 12 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) ∧
      (bLog : ℝ) ≤ 4 * ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
  intro bP bLog
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hna1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
  have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hn
  have hblP : (Computability.bitLen P : ℝ) ≤ 2 * (n : ℝ) ^ α + 1 :=
    bitLen_le_of_le_exp (by positivity)
      ((show (P : ℝ) ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊ by exact_mod_cast hP_exp).trans
        (Nat.floor_le (Real.exp_nonneg _)))
  have hbldw : (Computability.bitLen dw : ℝ) ≤ 4 * Real.log ((n : ℝ) + 2) :=
    (show (Computability.bitLen dw : ℝ) ≤ Computability.bitLen n by
      exact_mod_cast Computability.bitLen_mono hdn).trans (bitLen_le_four_mul_log_add_two n)
  have hbP_add : bP ≤ Computability.bitLen dw + Computability.bitLen P + 5 := by
    have h1 := bitLen_add_le_rddf (dw + P) 16
    have h2 := bitLen_add_le_rddf dw P
    have h16 : Computability.bitLen 16 = 5 := by decide
    dsimp only [bP]; omega
  have hbP_ub : (bP : ℝ) ≤ 12 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by
    have hbP_r : (bP : ℝ) ≤
        (Computability.bitLen dw : ℝ) + (Computability.bitLen P : ℝ) + 5 := by
      exact_mod_cast hbP_add
    have h1 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by nlinarith
    have h2 : (n : ℝ) ^ α ≤ (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) :=
      one_le_mul_of_one_le_of_one_le hna1 hlog1
    linarith
  refine ⟨hbP_ub, ?_⟩
  have hlog_le_n2 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hna_ceil : (n : ℝ) ^ α ≤ ((n : ℝ) + 2) ^ ⌈α⌉₊ := by
    calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (⌈α⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil α)
      _ = (n : ℝ) ^ ⌈α⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((n : ℝ) + 2) ^ ⌈α⌉₊ := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) ⌈α⌉₊
  have hbP_pow : (bP : ℝ) ≤ 12 * ((n : ℝ) + 2) ^ (⌈α⌉₊ + 1) := by
    calc (bP : ℝ) ≤ 12 * ((n : ℝ) + 2) ^ ⌈α⌉₊ * ((n : ℝ) + 2) :=
          hbP_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left hna_ceil (by norm_num))
            hlog_le_n2 (by positivity) (by positivity))
      _ = 12 * ((n : ℝ) + 2) ^ (⌈α⌉₊ + 1) := by rw [pow_succ]; ring
  have hsum_pow : ((2 * dw + bP + 16 : ℕ) : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (⌈α⌉₊ + 5) := by
    have h3_le : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
    have h81 : (81 : ℝ) ≤ ((n : ℝ) + 2) ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ ((n : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h3_le 4
    have h1_pow : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (⌈α⌉₊ + 1) :=
      one_le_pow₀ (by linarith)
    have hdw_n2 : (dw : ℝ) ≤ ((n : ℝ) + 2) ^ (⌈α⌉₊ + 1) := by
      have : (dw : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (dw : ℝ) ≤ n by exact_mod_cast hdn]
      exact this.trans (le_self_pow₀ (by linarith) (by omega))
    have h81_mul : ((n : ℝ) + 2) ^ (⌈α⌉₊ + 5) =
        ((n : ℝ) + 2) ^ 4 * ((n : ℝ) + 2) ^ (⌈α⌉₊ + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h81_mul]
    push_cast
    nlinarith
  have hlog_b : Real.log (((2 * dw + bP + 16 : ℕ) : ℝ) + 2) ≤
      ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
    calc Real.log (((2 * dw + bP + 16 : ℕ) : ℝ) + 2)
        ≤ Real.log (((n : ℝ) + 2) ^ (⌈α⌉₊ + 5)) :=
          Real.log_le_log (by positivity) hsum_pow
      _ = ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
          rw [Real.log_pow]
  calc (bLog : ℝ)
      ≤ 4 * Real.log (((2 * dw + bP + 16 : ℕ) : ℝ) + 2) :=
        bitLen_le_four_mul_log_add_two (2 * dw + bP + 16)
    _ ≤ 4 * (((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hlog_b (by norm_num)
    _ = 4 * ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by ring

/-- Theorem 4.8 (`\label{thm:randomized-DD}`, `distinct_degree_factor.tex` lines 356–360,
quasi-linear modular composition): for `1 ≤ P ≤ ⌊exp(n ^ α)⌋₊` (`0 ≤ α`, `1 ≤ n`) and any monic
squarefree `w : F[X]` of degree `1 ≤ d ≤ n` whose irreducible factor degrees divide `P`,
`randomizedDDFFromIntProg` outputs `distinctDegreeFactors w` with probability `≥ 3 / 4` and runs
in `O(d * n ^ α * (log (n + 2)) ^ 15 * (bitLen |F|) ^ 3)` (`Õ(d * n ^ α) * polylog |F|`) dynamic
bit operations. -/
theorem randomized_ddf_quasiLinear {F : Type u} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    {P : ℕ} (hP1 : 1 ≤ P) (hP_exp : P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊)
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    (hd1 : 1 ≤ w.natDegree) (hdn : w.natDegree ≤ n)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P) :
    randomizedDDFFromIntProg.succeedsWithProb F (w, P)
        (fun out ↦ IsDistinctDegreeFactorization w out ∧ out = distinctDegreeFactors w) (3 / 4) ∧
      ∀ coins : Fin (randomizedDDFFromIntProg.numCoins.eval F (w, P)) → Bool,
        (randomizedDDFFromIntProg.bitCostWithCoins F Computability.quasiLinearMcCost
            (w, P) coins : ℝ) ≤
          ((4 ^ 40 : ℕ) : ℝ) * ((⌈α⌉₊ + 5 : ℕ) : ℝ) ^ 14 *
            (w.natDegree : ℝ) * (n : ℝ) ^ α *
            (Real.log ((n : ℝ) + 2)) ^ 15 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by
  refine ⟨randomizedDDFFromIntProg_succeedsWithProb hw_mon hw_sq hP1 hw_dvd, fun coins ↦ ?_⟩
  obtain ⟨_, hnc_c, _, hbd_c, _⟩ :=
    randomizedDDFFromIntProg_component_bounds hw_mon hw_sq hd1 hP1 hw_dvd
  obtain ⟨hbP_ub, hbLog_ub⟩ := bP_bLog_bounds_of_le_exp hn hα hdn hP_exp
  set dw := w.natDegree
  set bP := Computability.bitLen (dw + P + 16)
  set bLog := Computability.bitLen (2 * dw + bP + 16)
  set qB := Computability.bitLen (Fintype.card F)
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  have hbLog1 : 1 ≤ bLog := Computability.bitLen_pos _
  have hsum_nat : randomizedDDFFromIntProg.bitCostWithCoins F Computability.quasiLinearMcCost
      (w, P) coins ≤
      8000000006000 * dw * bP * bLog ^ 14 * qB ^ 3 := by
    rw [randAlgProg_bitCostWithCoins_eq]
    have h1 := hnc_c Computability.quasiLinearMcCost
    have h2 := hbd_c (List.ofFn coins)
    have h1' : 6000 * dw * bP * bLog ^ 4 * qB ≤ 6000 * dw * bP * bLog ^ 14 * qB ^ 3 := by
      calc 6000 * dw * bP * bLog ^ 4 * qB = 6000 * dw * bP * bLog ^ 4 * qB ^ 1 := by ring
        _ ≤ 6000 * dw * bP * bLog ^ 14 * qB ^ 3 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbLog1 (by decide : 4 ≤ 14)))
              (Nat.pow_le_pow_right hqB1 (by decide : 1 ≤ 3))
    linarith
  have hsum_r : (randomizedDDFFromIntProg.bitCostWithCoins F Computability.quasiLinearMcCost
      (w, P) coins : ℝ) ≤
      8000000006000 * (dw : ℝ) * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
    exact_mod_cast hsum_nat
  set Cα : ℝ := ((⌈α⌉₊ + 5 : ℕ) : ℝ)
  set Lr : ℝ := Real.log ((n : ℝ) + 2)
  have hLr0 : 0 ≤ Lr := le_trans zero_le_one (one_le_log_add_two hn)
  have hCα0 : 0 ≤ Cα := by positivity
  have hprod : 8000000006000 * (dw : ℝ) * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 ≤
      8000000006000 * (dw : ℝ) * (12 * (n : ℝ) ^ α * Lr) * (4 * Cα * Lr) ^ 14 * (qB : ℝ) ^ 3 := by
    gcongr
  refine hsum_r.trans (hprod.trans ?_)
  have hc_const : (8000000006000 : ℝ) * 12 * 4 ^ 14 ≤ ((4 ^ 40 : ℕ) : ℝ) := by norm_num
  have hpos_rest : 0 ≤ Cα ^ 14 * (dw : ℝ) * (n : ℝ) ^ α * Lr ^ 15 * (qB : ℝ) ^ 3 := by
    positivity
  calc 8000000006000 * (dw : ℝ) * (12 * (n : ℝ) ^ α * Lr) * (4 * Cα * Lr) ^ 14 * (qB : ℝ) ^ 3
      = (8000000006000 * 12 * 4 ^ 14) *
          (Cα ^ 14 * (dw : ℝ) * (n : ℝ) ^ α * Lr ^ 15 * (qB : ℝ) ^ 3) := by ring
    _ ≤ ((4 ^ 40 : ℕ) : ℝ) *
          (Cα ^ 14 * (dw : ℝ) * (n : ℝ) ^ α * Lr ^ 15 * (qB : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hc_const hpos_rest
    _ = ((4 ^ 40 : ℕ) : ℝ) * Cα ^ 14 * (dw : ℝ) * (n : ℝ) ^ α * Lr ^ 15 * (qB : ℝ) ^ 3 := by ring

/-- Theorem 4.8 (`\label{thm:randomized-DD}`, Kedlaya–Umans modular composition `kuMcCost ε`):
for `0 ≤ ε ≤ 1`, `1 ≤ P ≤ ⌊exp(n ^ α)⌋₊`, and monic squarefree `w : F[X]` (`1 ≤ d ≤ n`),
`randomizedDDFFromIntProg` outputs `distinctDegreeFactors w` with probability `≥ 3 / 4` in
`O(d * d ^ ε * n ^ α * (log (n + 2)) ^ 15 * (bitLen |F|) ^ 3)` bit operations. -/
theorem randomized_ddf_ku {F : Type u} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) {α ε : ℝ} (hα : 0 ≤ α) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {P : ℕ} (hP1 : 1 ≤ P) (hP_exp : P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊)
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    (hd1 : 1 ≤ w.natDegree) (hdn : w.natDegree ≤ n)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P) :
    randomizedDDFFromIntProg.succeedsWithProb F (w, P)
        (fun out ↦ IsDistinctDegreeFactorization w out ∧ out = distinctDegreeFactors w) (3 / 4) ∧
      ∀ coins : Fin (randomizedDDFFromIntProg.numCoins.eval F (w, P)) → Bool,
        (randomizedDDFFromIntProg.bitCostWithCoins F (Computability.kuMcCost ε)
            (w, P) coins : ℝ) ≤
          ((4 ^ 40 : ℕ) : ℝ) * ((⌈α⌉₊ + 5 : ℕ) : ℝ) ^ 14 *
            (w.natDegree : ℝ) * (w.natDegree : ℝ) ^ ε * (n : ℝ) ^ α *
            (Real.log ((n : ℝ) + 2)) ^ 15 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by
  refine ⟨randomizedDDFFromIntProg_succeedsWithProb hw_mon hw_sq hP1 hw_dvd, fun coins ↦ ?_⟩
  obtain ⟨_, hnc_c, _, _, hbd_ku⟩ :=
    randomizedDDFFromIntProg_component_bounds hw_mon hw_sq hd1 hP1 hw_dvd
  obtain ⟨hbP_ub, hbLog_ub⟩ := bP_bLog_bounds_of_le_exp hn hα hdn hP_exp
  set dw := w.natDegree
  set bP := Computability.bitLen (dw + P + 16)
  set bLog := Computability.bitLen (2 * dw + bP + 16)
  set qB := Computability.bitLen (Fintype.card F)
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  have hbLog1 : 1 ≤ bLog := Computability.bitLen_pos _
  have hnc_nat : randomizedDDFFromIntProg.numCoins.bitCost F (Computability.kuMcCost ε) (w, P) ≤
      6000 * dw * bP * bLog ^ 14 * qB ^ 3 := by
    calc _ ≤ 6000 * dw * bP * bLog ^ 4 * qB ^ 1 := by
          simpa using hnc_c (Computability.kuMcCost ε)
      _ ≤ 6000 * dw * bP * bLog ^ 14 * qB ^ 3 :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbLog1 (by decide : 4 ≤ 14)))
            (Nat.pow_le_pow_right hqB1 (by decide : 1 ≤ 3))
  have hnc_r : (randomizedDDFFromIntProg.numCoins.bitCost F (Computability.kuMcCost ε)
      (w, P) : ℝ) ≤
      6000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
    have hd_rpow : (1 : ℝ) ≤ (dw : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hd1) hε0
    have hc : (randomizedDDFFromIntProg.numCoins.bitCost F (Computability.kuMcCost ε)
        (w, P) : ℝ) ≤
        6000 * (dw : ℝ) * 1 * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
      exact_mod_cast (by simpa using hnc_nat)
    exact hc.trans (by gcongr)
  have htot_r : (randomizedDDFFromIntProg.bitCostWithCoins F (Computability.kuMcCost ε)
      (w, P) coins : ℝ) ≤
      75000000006000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
    rw [randAlgProg_bitCostWithCoins_eq, Nat.cast_add]
    have hbd := hbd_ku ε hε0 hε1 (List.ofFn coins)
    linarith [show 0 ≤ (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 by
      positivity]
  set Cα : ℝ := ((⌈α⌉₊ + 5 : ℕ) : ℝ)
  set Lr : ℝ := Real.log ((n : ℝ) + 2)
  have hLr0 : 0 ≤ Lr := le_trans zero_le_one (one_le_log_add_two hn)
  have hCα0 : 0 ≤ Cα := by positivity
  have hprod : 75000000006000 * (dw : ℝ) * (dw : ℝ) ^ ε * (bP : ℝ) * (bLog : ℝ) ^ 14 *
      (qB : ℝ) ^ 3 ≤
      75000000006000 * (dw : ℝ) * (dw : ℝ) ^ ε * (12 * (n : ℝ) ^ α * Lr) *
        (4 * Cα * Lr) ^ 14 * (qB : ℝ) ^ 3 := by
    gcongr
  refine htot_r.trans (hprod.trans ?_)
  have hc_const : (75000000006000 : ℝ) * 12 * 4 ^ 14 ≤ ((4 ^ 40 : ℕ) : ℝ) := by norm_num
  have hpos_rest : 0 ≤ Cα ^ 14 * (dw : ℝ) * (dw : ℝ) ^ ε * (n : ℝ) ^ α *
      Lr ^ 15 * (qB : ℝ) ^ 3 := by
    positivity
  calc 75000000006000 * (dw : ℝ) * (dw : ℝ) ^ ε * (12 * (n : ℝ) ^ α * Lr) *
        (4 * Cα * Lr) ^ 14 * (qB : ℝ) ^ 3
      = (75000000006000 * 12 * 4 ^ 14) *
          (Cα ^ 14 * (dw : ℝ) * (dw : ℝ) ^ ε * (n : ℝ) ^ α * Lr ^ 15 * (qB : ℝ) ^ 3) := by ring
    _ ≤ ((4 ^ 40 : ℕ) : ℝ) *
          (Cα ^ 14 * (dw : ℝ) * (dw : ℝ) ^ ε * (n : ℝ) ^ α * Lr ^ 15 * (qB : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hc_const hpos_rest
    _ = ((4 ^ 40 : ℕ) : ℝ) * Cα ^ 14 * (dw : ℝ) * (dw : ℝ) ^ ε * (n : ℝ) ^ α *
          Lr ^ 15 * (qB : ℝ) ^ 3 := by ring

/-! ### Unconditional `B`-Smooth / `(n ^ α)`-Smooth Distinct-Degree Factorization Corollary -/

/-- Program computing `((max 1 B)!) ^ (bitLen dw)` via balanced product tree on `(dw, B)`. -/
def smoothFactorialPowProg :
    Computability.AlgProg.{u} (.prod .nat .nat) .nat where
  expr inp :=
    .letBind (.fst inp) fun dw ↦
    .letBind (.snd inp) fun B ↦
    .letBind (.natLit 0) fun z ↦
    .letBind (.natLit 1) fun one ↦
    .letBind (.natEq B z) fun isB0 ↦
    .letBind (.ite isB0 (.var one) (.var B)) fun B1 ↦
    .letBind (.natLog2 dw) fun logdw ↦
    .letBind (.natAdd logdw one) fun K ↦
    .letBind (.nil (a := .nat)) fun emp ↦
    .letBind (.natIter (s := .list .nat) B1 emp fun i acc ↦
        .letBind (.natAdd i one) fun j ↦
        .natIter (s := .list .nat) K acc fun _ xs ↦ .cons (a := .nat) j xs) fun L ↦
    balancedNatProdProg.expr L

private def smoothRepList (B1 K : ℕ) : List ℕ :=
  Computability.natIterVal B1 [] fun i acc ↦ List.replicate K (i + 1) ++ acc

private lemma smoothRepList_props (B1 K : ℕ) :
    let L := smoothRepList B1 K
    L.length = B1 * K ∧
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ B1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ B1 → j ^ K ∣ L.prod) := by
  dsimp only [smoothRepList]
  induction B1 with
  | zero =>
    refine ⟨by simp, ?_, ?_⟩
    · intro _ h; nomatch h
    · intro j h1 h0; omega
  | succ m ih =>
    change (let L := List.replicate K (m + 1) ++
          Computability.natIterVal m [] fun i acc ↦ List.replicate K (i + 1) ++ acc
      L.length = (m + 1) * K ∧
        (∀ x ∈ L, 1 ≤ x ∧ x ≤ m + 1) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → j ^ K ∣ L.prod)
    dsimp only
    obtain ⟨hlen, hmem, hdvd⟩ := ih
    refine ⟨by rw [List.length_append, List.length_replicate, hlen]; ring,
      fun x hx ↦ ?_, fun j hj1 hjm ↦ ?_⟩
    · rcases List.mem_append.mp hx with hrep | htl
      · have := List.eq_of_mem_replicate hrep; omega
      · obtain ⟨h1, hm⟩ := hmem x htl; exact ⟨h1, by omega⟩
    · rw [List.prod_append, List.prod_replicate]
      rcases lt_or_eq_of_le hjm with hlt | rfl
      · exact (hdvd j hj1 (by omega)).trans (dvd_mul_left _ _)
      · exact dvd_mul_right _ _

private lemma list_prod_le_pow_of_le {xs : List ℕ} {M : ℕ} (h : ∀ x ∈ xs, x ≤ M) :
    xs.prod ≤ M ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

lemma smoothFactorialPowProg_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ) (dw B : ℕ) :
    let P := smoothFactorialPowProg.eval F (dw, B)
    let bX := Computability.bitLen (dw + B + 16)
    1 ≤ P ∧
      P ≤ (B + 1) ^ ((B + 1) * bX) ∧
      (∀ u : ℕ, 1 ≤ u → u ≤ dw → (∀ q : ℕ, q.Prime → q ∣ u → q ≤ B) → u ∣ P) ∧
      smoothFactorialPowProg.bitCost F mc (dw, B) ≤ 120000 * (B + 1) * bX ^ 7 := by
  dsimp only
  generalize hP_def : smoothFactorialPowProg.eval F (dw, B) = P
  set bX := Computability.bitLen (dw + B + 16)
  have hbX5 : 5 ≤ bX :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
  set B1 := if B = 0 then 1 else B
  set K := Computability.bitLen dw
  have hB1_pos : 1 ≤ B1 := by dsimp [B1]; split_ifs <;> omega
  have hB1_le : B1 ≤ B + 1 := by dsimp [B1]; split_ifs <;> omega
  have hK_le : K ≤ bX := Computability.bitLen_mono (by omega)
  have hK1 : 1 ≤ K := Computability.bitLen_pos dw
  have hinner : ∀ (j : ℕ) (acc : List ℕ),
      Computability.evalExpr F
        (.natIter (s := .list .nat) (ULift.up K) (acc.map ULift.up)
          fun _ xs ↦ .cons (a := .nat) (ULift.up j) xs) =
        (List.replicate K j ++ acc).map ULift.up ∧
      Computability.bitCostExpr F mc
        (.natIter (s := .list .nat) (ULift.up K) (acc.map ULift.up)
          fun _ xs ↦ .cons (a := .nat) (ULift.up j) xs) ≤
        1 + 2 * K := by
    intro j acc
    refine ⟨?_, ?_⟩
    · rw [evalExpr_natIter]
      induction K with
      | zero => rfl
      | succ k ih =>
        change ULift.up j :: Computability.natIterVal k (acc.map ULift.up) _ = _
        rw [ih, List.replicate_succ, List.cons_append, List.map_cons]
    · rw [bitCostExpr_natIter]
      induction K with
      | zero => simp
      | succ k ih =>
        dsimp only at ih ⊢
        rw [natIterCost_succ, bitCostExpr_cons]
        linarith only [ih]
  have houter := Computability.natIter_invariant_and_bitCost_le F mc (s := .list .nat)
    B1 (bX + 2 * K + 4)
    ([] : Computability.ValTy.Sem F (.list .nat))
    (fun i acc ↦
      .letBind (.natAdd i (ULift.up 1)) fun j ↦
      .natIter (s := .list .nat) (ULift.up K) acc fun _ xs ↦ .cons (a := .nat) j xs)
    (fun m acc ↦ acc = (smoothRepList m K).map ULift.up)
    rfl
    (fun i hi acc hacc ↦ by
      subst hacc
      obtain ⟨hin_ev, hin_c⟩ := hinner (i + 1) (smoothRepList i K)
      refine ⟨?_, ?_⟩
      · rw [evalExpr_letBind, evalExpr_natAdd]; exact hin_ev
      · rw [bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd]
        simp only [Computability.bitLen_one]
        have hbl_i : max (Computability.bitLen i) 1 ≤ bX :=
          max_le (Computability.bitLen_mono (by omega)) (by omega)
        linarith)
  have hL_props := smoothRepList_props B1 K
  dsimp only at hL_props
  generalize hL_def : smoothRepList B1 K = L at hL_props houter
  obtain ⟨hL_len, hL_mem, hL_dvd⟩ := hL_props
  have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ (hL_mem x hx).1
  have hprod_pos : 1 ≤ L.prod := List.one_le_prod_of_one_le hL_pos
  have hprod_le : L.prod ≤ (B + 1) ^ ((B + 1) * bX) := by
    calc L.prod ≤ (B + 1) ^ L.length :=
          list_prod_le_pow_of_le fun x hx ↦ (hL_mem x hx).2.trans hB1_le
      _ ≤ (B + 1) ^ ((B + 1) * bX) :=
          Nat.pow_le_pow_right (by omega)
            (hL_len ▸ Nat.mul_le_mul hB1_le hK_le)
  have hbp := balancedNatProdProg_spec (F := F) mc L hL_pos
  have hbp_ev : Computability.evalExpr F (balancedNatProdProg.expr (L.map ULift.up)) =
      ULift.up L.prod := by
    have h := evalExpr_prog balancedNatProdProg (R := F) (β := ℕ) L
    change Computability.evalExpr F (balancedNatProdProg.expr _) =
      ULift.up (balancedNatProdProg.eval F L) at h
    exact h.trans (congrArg ULift.up hbp.1)
  have hbp_c : Computability.bitCostExpr F mc (balancedNatProdProg.expr (L.map ULift.up)) =
      balancedNatProdProg.bitCost F mc L :=
    bitCostExpr_prog mc balancedNatProdProg (R := F) L
  have hto : Computability.AlgType.toSem (R := F) (t := .prod .nat .nat) (dw, B) =
      (ULift.up dw, ULift.up B) := rfl
  have hB1_sem :
      (if decide (B = 0) = true then (ULift.up 1 : ULift.{u} ℕ) else ULift.up B) =
        ULift.up B1 := by
    by_cases hB0 : B = 0 <;> simp [B1, hB0]
  have hK_sem : (ULift.up (Nat.log 2 dw + 1) : ULift.{u} ℕ) = ULift.up K := rfl
  have hP_eq : P = L.prod := by
    rw [← hP_def, algProg_eval_eq, hto]; dsimp only [smoothFactorialPowProg]
    rw [evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natEq,
      evalExpr_letBind, evalExpr_ite, evalExpr_var, evalExpr_var, hB1_sem,
      evalExpr_letBind, evalExpr_natLog2,
      evalExpr_letBind, evalExpr_natAdd, hK_sem,
      evalExpr_letBind, evalExpr_nil,
      evalExpr_letBind, houter.1, hbp_ev]
    rfl
  refine ⟨hP_eq ▸ hprod_pos, hP_eq ▸ hprod_le, fun u hu1 hu_dw hu_sm ↦ ?_, ?_⟩
  · rw [hP_eq]
    have hprod_u : ∏ q ∈ u.primeFactors, q ^ (u.factorization q) = u := by
      rw [← _root_.Nat.support_factorization u]
      exact _root_.Nat.prod_factorization_pow_eq_self (by omega)
    rw [← hprod_u]
    have hdvd_each : ∀ q ∈ u.primeFactors, q ^ (u.factorization q) ∣ L.prod := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqu := Nat.dvd_of_mem_primeFactors hq
      have hq_le_B : q ≤ B := hu_sm q hqp hqu
      have hB_pos : 1 ≤ B := le_trans (by decide : 1 ≤ 2) (hqp.two_le.trans hq_le_B)
      have hq_le_B1 : q ≤ B1 := by dsimp [B1]; split_ifs <;> omega
      have hpow_dvd : q ^ K ∣ L.prod := hL_dvd q hqp.one_le hq_le_B1
      have hv_le : u.factorization q ≤ K := by
        have hdvd_ord : q ^ (u.factorization q) ∣ u := Nat.ordProj_dvd u q
        have hle_u : 2 ^ (u.factorization q) ≤ u :=
          (Nat.pow_le_pow_left hqp.two_le _).trans (Nat.le_of_dvd hu1 hdvd_ord)
        have hlt_K : u < 2 ^ K := lt_of_le_of_lt hu_dw (bitLen_lt_two_pow dw)
        exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hle_u hlt_K)).le
      exact (Nat.pow_dvd_pow q hv_le).trans hpow_dvd
    have hcop_pair : ∀ p ∈ u.primeFactors, ∀ q ∈ u.primeFactors, p ≠ q →
        Nat.Coprime (p ^ (u.factorization p)) (q ^ (u.factorization q)) := by
      intro p hp q hq hpq
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact ((hpp.coprime_iff_not_dvd.mpr fun hd ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd))).pow _ _
    have hfin_dvd : ∀ s : Finset ℕ, s ⊆ u.primeFactors →
        (∏ q ∈ s, q ^ (u.factorization q)) ∣ L.prod := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a tl ha ih =>
        intro hsub
        rw [Finset.prod_cons]
        have ha_mem : a ∈ u.primeFactors := hsub (Finset.mem_cons_self a tl)
        have htl_sub : tl ⊆ u.primeFactors := fun x hx ↦ hsub (Finset.mem_cons_of_mem hx)
        have hcop_prod : Nat.Coprime (a ^ (u.factorization a))
            (∏ q ∈ tl, q ^ (u.factorization q)) :=
          Nat.Coprime.prod_right fun q hq ↦
            hcop_pair a ha_mem q (htl_sub hq) (fun h ↦ ha (h ▸ hq))
        exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd_each a ha_mem) (ih htl_sub)
    exact hfin_dvd u.primeFactors (fun _ h ↦ h)
  · rw [algProg_bitCost_eq, hto]; dsimp only [smoothFactorialPowProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
      bitCostExpr_letBind, bitCostExpr_ite, evalExpr_ite, evalExpr_var, evalExpr_var, hB1_sem,
      bitCostExpr_letBind, bitCostExpr_natLog2, evalExpr_natLog2,
      bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd, hK_sem,
      bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
      bitCostExpr_letBind, houter.1, hbp_c]
    simp only [bitCostExpr_var, ite_self, Computability.bitLen_zero, Computability.bitLen_one,
      Nat.add_zero, ← add_assoc]
    set X := dw + B + 16
    have hbX_self : bX ≤ X := by
      dsimp only [bX, X]; rw [Computability.bitLen_def]
      have := Nat.log_lt_self 2 (by omega : dw + B + 16 ≠ 0)
      omega
    have hbL_prod : Computability.bitLen (L.prod + 2) ≤ (B + 1) * bX ^ 2 + bX + 1 := by
      have hp_le : L.prod + 2 ≤ (B + 2) ^ ((B + 1) * bX + 1) := by
        have h1 : L.prod ≤ (B + 2) ^ ((B + 1) * bX) :=
          hprod_le.trans (Nat.pow_le_pow_left (by omega) _)
        have h2 : 2 ≤ (B + 2) ^ ((B + 1) * bX) :=
          le_trans (by simp : 2 ≤ (B + 2) ^ 1)
            (Nat.pow_le_pow_right (by omega) (by nlinarith only [hbX5]))
        have h3 : 2 ≤ B + 2 := by omega
        calc L.prod + 2 ≤ (B + 2) ^ ((B + 1) * bX) + (B + 2) ^ ((B + 1) * bX) :=
              Nat.add_le_add h1 h2
          _ = (B + 2) ^ ((B + 1) * bX) * 2 := by ring
          _ ≤ (B + 2) ^ ((B + 1) * bX) * (B + 2) := Nat.mul_le_mul_left _ h3
          _ = (B + 2) ^ ((B + 1) * bX + 1) := (pow_succ _ _).symm
      have hb2_le : Computability.bitLen (B + 2) ≤ bX := Computability.bitLen_mono (by omega)
      calc Computability.bitLen (L.prod + 2)
          ≤ ((B + 1) * bX + 1) * Computability.bitLen (B + 2) + 1 :=
            (Computability.bitLen_mono hp_le).trans (bitLen_pow_le (B + 2) ((B + 1) * bX + 1))
        _ ≤ ((B + 1) * bX + 1) * bX + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hb2_le) 1
        _ = (B + 1) * bX ^ 2 + bX + 1 := by ring
    have hL_len_le : L.length ≤ (B + 1) * bX := hL_len ▸ Nat.mul_le_mul hB1_le hK_le
    have hbL_len : Computability.bitLen (L.length + 2) ≤ 3 * bX := by
      have hl2 : L.length + 2 ≤ X ^ 2 := by
        have hB2_X : B + 2 ≤ X := by dsimp [X]; omega
        have h2_X : 2 ≤ X := by dsimp [X]; omega
        calc L.length + 2 ≤ (B + 1) * X + X :=
              Nat.add_le_add (hL_len_le.trans (Nat.mul_le_mul_left _ hbX_self)) h2_X
          _ = (B + 2) * X := by ring
          _ ≤ X * X := Nat.mul_le_mul_right X hB2_X
          _ = X ^ 2 := by ring
      calc Computability.bitLen (L.length + 2)
          ≤ 2 * Computability.bitLen X + 1 :=
            (Computability.bitLen_mono hl2).trans (bitLen_pow_le X 2)
        _ ≤ 3 * bX := by dsimp only [bX, X] at hbX5 ⊢; omega
    have hbbL_prod : Computability.bitLen (Computability.bitLen (L.prod + 2)) ≤ 5 * bX := by
      have h4_le : (B + 1) * bX ^ 2 + bX + 1 ≤ X ^ 4 := by
        have hB1_X : B + 1 ≤ X := by dsimp [X]; omega
        have h16_X : 16 ≤ X := by dsimp [X]; omega
        have hprod3 : (B + 1) * bX ^ 2 ≤ X ^ 3 := by
          calc (B + 1) * bX ^ 2 ≤ X * X ^ 2 :=
                Nat.mul_le_mul hB1_X (Nat.pow_le_pow_left hbX_self 2)
            _ = X ^ 3 := by ring
        have hx_x3 : X ≤ X ^ 3 := Nat.le_self_pow (by decide) X
        have h1_x3 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X (by omega)
        have h3_x3 : (B + 1) * bX ^ 2 + bX + 1 ≤ 3 * X ^ 3 := by
          linarith only [hprod3, hbX_self, hx_x3, h1_x3]
        calc (B + 1) * bX ^ 2 + bX + 1 ≤ 3 * X ^ 3 := h3_x3
          _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = X ^ 4 := by ring
      calc Computability.bitLen (Computability.bitLen (L.prod + 2))
          ≤ 4 * Computability.bitLen X + 1 :=
            (Computability.bitLen_mono (hbL_prod.trans h4_le)).trans (bitLen_pow_le X 4)
        _ ≤ 5 * bX := by dsimp only [bX, X] at hbX5 ⊢; omega
    have hbp_ub : balancedNatProdProg.bitCost F mc L ≤ 110000 * (B + 1) * bX ^ 7 := by
      have h1 : L.length + Computability.bitLen (L.prod + 2) + 1 ≤ 2 * (B + 1) * bX ^ 2 := by
        nlinarith only [hL_len_le, hbL_prod, hbX5]
      have h2 : (Computability.bitLen (L.length + 2)) ^ 3 ≤ 27 * bX ^ 3 := by
        calc _ ≤ (3 * bX) ^ 3 := Nat.pow_le_pow_left hbL_len 3
          _ = 27 * bX ^ 3 := by ring
      have h3 : (Computability.bitLen (Computability.bitLen (L.prod + 2))) ^ 2 ≤ 25 * bX ^ 2 := by
        calc _ ≤ (5 * bX) ^ 2 := Nat.pow_le_pow_left hbbL_prod 2
          _ = 25 * bX ^ 2 := by ring
      calc balancedNatProdProg.bitCost F mc L
          ≤ 48 * (2 * (B + 1) * bX ^ 2) * (27 * bX ^ 3) * (25 * bX ^ 2) :=
            hbp.2.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 48 h1) h2) h3)
        _ = 64800 * (B + 1) * bX ^ 7 := by ring
        _ ≤ 110000 * (B + 1) * bX ^ 7 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have hfi_dw : Computability.fastIntOpCost dw dw ≤ 4 * bX ^ 2 := by
      rw [Computability.fastIntOpCost_def, max_self]
      have h1 : Computability.bitLen dw ≤ bX := Computability.bitLen_mono (by omega)
      have h2 : (Computability.bitLen (Computability.bitLen dw)) ^ 2 ≤ 4 * bX :=
        (Nat.pow_le_pow_left (Computability.bitLen_mono h1) 2).trans
          (sq_bitLen_le_four_mul (by omega))
      calc Computability.bitLen dw * (Computability.bitLen (Computability.bitLen dw)) ^ 2
          ≤ bX * (4 * bX) := Nat.mul_le_mul h1 h2
        _ = 4 * bX ^ 2 := by ring
    have hbl_logdw : max (Computability.bitLen (Nat.log 2 dw)) 1 ≤ bX :=
      max_le (Computability.bitLen_mono ((Nat.log_le_self 2 dw).trans (by omega))) (by omega)
    have houter_ub : 1 + B1 * (1 + (bX + 2 * K + 4)) +
        max (Computability.bitLen B) 1 + Computability.fastIntOpCost dw dw +
        max (Computability.bitLen (Nat.log 2 dw)) 1 + 20 ≤
        10000 * (B + 1) * bX ^ 7 := by
      have hstep_b : 1 + (bX + 2 * K + 4) ≤ 4 * bX := by omega
      have hprod_b : B1 * (1 + (bX + 2 * K + 4)) ≤ 4 * (B + 1) * bX := by
        calc B1 * _ ≤ (B + 1) * (4 * bX) := Nat.mul_le_mul hB1_le hstep_b
          _ = 4 * (B + 1) * bX := by ring
      have hbB : max (Computability.bitLen B) 1 ≤ bX :=
        max_le (Computability.bitLen_mono (by omega)) (by omega)
      have hb1_7 : (B + 1) * bX ≤ (B + 1) * bX ^ 7 :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) bX)
      have h1_7 : 1 ≤ (B + 1) * bX ^ 7 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hbX_7 : bX ≤ (B + 1) * bX ^ 7 :=
        (Nat.le_self_pow (by decide) bX).trans (Nat.le_mul_of_pos_left _ (by omega))
      have hbX2_7 : bX ^ 2 ≤ (B + 1) * bX ^ 7 :=
        (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 7)).trans
          (Nat.le_mul_of_pos_left _ (by omega))
      generalize Computability.fastIntOpCost dw dw = fi_dw at hfi_dw ⊢
      linarith only [hprod_b, hbB, hfi_dw, hbl_logdw, hb1_7, h1_7, hbX_7, hbX2_7]
    have hoc := houter.2
    generalize Computability.bitCostExpr F mc
      (.natIter (s := .list .nat) (ULift.up B1) []
        fun i acc ↦
          .letBind (.natAdd i (ULift.up 1)) fun j ↦
          .natIter (s := .list .nat) (ULift.up K) acc
            fun _ xs ↦ .cons (a := .nat) j xs) = c_out at hoc ⊢
    generalize balancedNatProdProg.bitCost F mc L = c_bp at hbp_ub ⊢
    generalize Computability.fastIntOpCost dw dw = fi_dw at houter_ub ⊢
    linarith only [hoc, hbp_ub, houter_ub]

/-- Unconditional randomized distinct-degree factorization program on `(w, B)` when all irreducible
factors of `w` have `B`-smooth degrees (`distinct_degree_factor.tex` lines 377–379). -/
def smoothDegreeDDFProg :
    Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly) where
  numCoins :=
    { expr := fun inp ↦
        .letBind (.fst inp) fun w ↦
        .letBind (.snd inp) fun B ↦
        .letBind (.polyDeg w) fun dw ↦
        .letBind (.pair dw B) fun dB ↦
        .letBind (smoothFactorialPowProg.expr dB) fun P ↦
        .letBind (.pair w P) fun wP ↦
        randomizedDDFFromIntProg.numCoins.expr wP }
  body :=
    { expr := fun inpC ↦
        .letBind (.fst inpC) fun inp ↦
        .letBind (.snd inpC) fun coins ↦
        .letBind (.fst inp) fun w ↦
        .letBind (.snd inp) fun B ↦
        .letBind (.polyDeg w) fun dw ↦
        .letBind (.pair dw B) fun dB ↦
        .letBind (smoothFactorialPowProg.expr dB) fun P ↦
        .letBind (.pair w P) fun wP ↦
        .letBind (.pair wP coins) fun wPC ↦
        randomizedDDFFromIntProg.body.expr wPC }

private lemma bP_bLog_bounds_of_pow {dw B P : ℕ}
    (hP_pow : P ≤ (B + 1) ^ ((B + 1) * Computability.bitLen (dw + B + 16))) :
    let bX := Computability.bitLen (dw + B + 16)
    let bP := Computability.bitLen (dw + P + 16)
    let bLog := Computability.bitLen (2 * dw + bP + 16)
    bP ≤ 4 * (B + 1) * bX ^ 2 ∧ bLog ≤ 5 * bX := by
  intro bX bP bLog
  have hbX5 : 5 ≤ bX :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
  have hbP_ub : bP ≤ 4 * (B + 1) * bX ^ 2 := by
    have hblP : Computability.bitLen P ≤ 2 * (B + 1) * bX ^ 2 := by
      have hbB1 : Computability.bitLen (B + 1) ≤ bX := Computability.bitLen_mono (by omega)
      have hp1 : Computability.bitLen P ≤
          ((B + 1) * bX) * Computability.bitLen (B + 1) + 1 :=
        (Computability.bitLen_mono hP_pow).trans (bitLen_pow_le (B + 1) ((B + 1) * bX))
      have hp2 : ((B + 1) * bX) * Computability.bitLen (B + 1) + 1 ≤
          ((B + 1) * bX) * bX + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hbB1) 1
      have hp3 : ((B + 1) * bX) * bX + 1 ≤ 2 * (B + 1) * bX ^ 2 := by
        nlinarith only [hbX5]
      exact hp1.trans (hp2.trans hp3)
    have hadd1 := bitLen_add_le_rddf (dw + P) 16
    have hadd2 := bitLen_add_le_rddf dw P
    have h16 : Computability.bitLen 16 = 5 := by decide
    have hbldw : Computability.bitLen dw ≤ bX := Computability.bitLen_mono (by omega)
    have hbx_sq : bX + 5 ≤ 2 * (B + 1) * bX ^ 2 := by
      have hs1 : 25 ≤ bX ^ 2 := Nat.pow_le_pow_left hbX5 2
      have hs2 : bX ≤ bX ^ 2 := Nat.le_self_pow (by decide) bX
      nlinarith only [hs1, hs2]
    have hrw_24 : 2 * (B + 1) * bX ^ 2 + 2 * (B + 1) * bX ^ 2 = 4 * (B + 1) * bX ^ 2 := by ring
    dsimp only [bP]
    rw [h16] at hadd1
    linarith only [hadd1, hadd2, hbldw, hblP, hbx_sq, hrw_24]
  refine ⟨hbP_ub, ?_⟩
  set X := dw + B + 16
  have hbX_self : bX ≤ X := by
    dsimp only [bX, X]; rw [Computability.bitLen_def]
    have := Nat.log_lt_self 2 (by omega : dw + B + 16 ≠ 0)
    omega
  have h4 : 2 * dw + bP + 16 ≤ X ^ 4 := by
    have hbP_X3 : bP ≤ 4 * X ^ 3 := by
      calc bP ≤ 4 * (B + 1) * bX ^ 2 := hbP_ub
        _ ≤ 4 * X * X ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by dsimp [X]; omega))
              (Nat.pow_le_pow_left hbX_self 2)
        _ = 4 * X ^ 3 := by ring
    have h16_X : 16 ≤ X := by dsimp [X]; omega
    have hdw_X3 : 2 * dw + 16 ≤ 2 * X ^ 3 := by
      have : X ≤ X ^ 3 := Nat.le_self_pow (by decide) X
      have : 2 * dw + 16 ≤ 2 * X := by dsimp [X]; omega
      linarith
    calc 2 * dw + bP + 16 ≤ 6 * X ^ 3 := by linarith
      _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 4 := by ring
  calc bLog ≤ 4 * Computability.bitLen X + 1 :=
        (Computability.bitLen_mono h4).trans (bitLen_pow_le X 4)
    _ ≤ 5 * bX := by dsimp only [bX, X] at hbX5 ⊢; omega

/-- Unconditional `B`-smooth distinct-degree factorization corollary (`distinct_degree_factor.tex`
lines 377–379): for any monic squarefree `w : F[X]` (`1 ≤ d`) whose irreducible factors all have
`B`-smooth degrees (`∀ q, q.Prime → q ∣ deg(u) → q ≤ B`), `smoothDegreeDDFProg` outputs
`distinctDegreeFactors w` with probability `≥ 3 / 4` in
`Õ(d * (B + 1)) * (bitLen |F|) ^ 3` bit operations under `quasiLinearMcCost` (and
`Õ(d ^ (1 + ε) * (B + 1)) * (bitLen |F|) ^ 3` under `kuMcCost ε`). -/
theorem smooth_degree_polynomial_ddf {F : Type u} [Field F] [Fintype F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w) (hd1 : 1 ≤ w.natDegree)
    (B : ℕ)
    (hw_smooth : ∀ u : F[X], Irreducible u → u ∣ w →
      ∀ q : ℕ, q.Prime → q ∣ u.natDegree → q ≤ B) :
    let dw := w.natDegree
    let bX := Computability.bitLen (dw + B + 16)
    let qB := Computability.bitLen (Fintype.card F)
    smoothDegreeDDFProg.succeedsWithProb F (w, B)
        (fun out ↦ IsDistinctDegreeFactorization w out ∧ out = distinctDegreeFactors w) (3 / 4) ∧
      (∀ coins : Fin (smoothDegreeDDFProg.numCoins.eval F (w, B)) → Bool,
        smoothDegreeDDFProg.bitCostWithCoins F Computability.quasiLinearMcCost (w, B) coins ≤
          (4 ^ 40) * dw * (B + 1) * bX ^ 16 * qB ^ 3) ∧
      (∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
        ∀ coins : Fin (smoothDegreeDDFProg.numCoins.eval F (w, B)) → Bool,
          (smoothDegreeDDFProg.bitCostWithCoins F (Computability.kuMcCost ε) (w, B) coins : ℝ) ≤
            ((4 ^ 42 : ℕ) : ℝ) * (dw : ℝ) * (dw : ℝ) ^ ε * ((B + 1 : ℕ) : ℝ) *
              (bX : ℝ) ^ 16 * (qB : ℝ) ^ 3) := by
  intro dw bX qB
  have hsf_spec := smoothFactorialPowProg_spec (F := F) Computability.quasiLinearMcCost dw B
  dsimp only at hsf_spec
  have hsf_ev := evalExpr_prog smoothFactorialPowProg (R := F) (β := ℕ) (dw, B)
  change Computability.evalExpr F
    (smoothFactorialPowProg.expr (ULift.up w.natDegree, ULift.up B)) =
    ULift.up (smoothFactorialPowProg.eval F (dw, B)) at hsf_ev
  generalize hP_def : smoothFactorialPowProg.eval F (dw, B) = P at hsf_spec hsf_ev
  obtain ⟨hP1, hP_pow, hP_cov, hsf_ql⟩ := hsf_spec
  have hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P := fun u hu_irr hu_w ↦
    hP_cov u.natDegree hu_irr.natDegree_pos
      (Polynomial.natDegree_le_of_dvd hu_w hw_mon.ne_zero) (hw_smooth u hu_irr hu_w)
  have hnc_eq : smoothDegreeDDFProg.numCoins.eval F (w, B) =
      randomizedDDFFromIntProg.numCoins.eval F (w, P) := by
    have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (w, B) =
        (w, ULift.up B) := rfl
    have hev2 := evalExpr_prog randomizedDDFFromIntProg.numCoins (R := F) (β := ℕ) (w, P)
    change Computability.evalExpr F (randomizedDDFFromIntProg.numCoins.expr (w, ULift.up P)) =
      ULift.up (randomizedDDFFromIntProg.numCoins.eval F (w, P)) at hev2
    rw [algProg_eval_eq, hto]; dsimp only [smoothDegreeDDFProg]
    rw [evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_polyDeg,
      evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, hsf_ev,
      evalExpr_letBind, evalExpr_pair, hev2]
    rfl
  have hbd_eq : ∀ cs : List Bool,
      smoothDegreeDDFProg.body.eval F ((w, B), cs) =
        randomizedDDFFromIntProg.body.eval F ((w, P), cs) := fun cs ↦ by
    have hto : Computability.AlgType.toSem (R := F)
        (t := .prod (.prod .poly .nat) (.list .bool)) ((w, B), cs) =
        ((w, ULift.up B), cs.map ULift.up) := rfl
    have hev2 := evalExpr_prog randomizedDDFFromIntProg.body (R := F) (β := List F[X]) ((w, P), cs)
    rw [(toSem_list_poly _).1] at hev2
    change Computability.evalExpr F
      (randomizedDDFFromIntProg.body.expr ((w, ULift.up P), cs.map ULift.up)) =
      randomizedDDFFromIntProg.body.eval F ((w, P), cs) at hev2
    rw [algProg_eval_eq, hto, (toSem_list_poly _).2]; dsimp only [smoothDegreeDDFProg]
    rw [evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_polyDeg,
      evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, hsf_ev,
      evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, evalExpr_pair, hev2]
  obtain ⟨hbP_ub, hbLog_ub⟩ := bP_bLog_bounds_of_pow hP_pow
  set bP := Computability.bitLen (dw + P + 16)
  set bLog := Computability.bitLen (2 * dw + bP + 16)
  have hbX5 : 5 ≤ bX :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  have hcost_decomp : ∀ (mc : ℕ → ℕ → ℕ)
      (coins : Fin (smoothDegreeDDFProg.numCoins.eval F (w, B)) → Bool),
      smoothDegreeDDFProg.bitCostWithCoins F mc (w, B) coins ≤
        2 * (dw + 1) * qB + 30 +
          2 * smoothFactorialPowProg.bitCost F mc (dw, B) +
          randomizedDDFFromIntProg.numCoins.bitCost F mc (w, P) +
          randomizedDDFFromIntProg.body.bitCost F mc ((w, P), List.ofFn coins) := by
    intro mc coins
    rw [randAlgProg_bitCostWithCoins_eq]
    have hsf_c := bitCostExpr_prog mc smoothFactorialPowProg (R := F) (dw, B)
    change Computability.bitCostExpr F mc
      (smoothFactorialPowProg.expr (ULift.up w.natDegree, ULift.up B)) = _ at hsf_c
    have hnc_part : smoothDegreeDDFProg.numCoins.bitCost F mc (w, B) ≤
        (dw + 1) * qB + 10 + smoothFactorialPowProg.bitCost F mc (dw, B) +
          randomizedDDFFromIntProg.numCoins.bitCost F mc (w, P) := by
      have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly .nat) (w, B) =
          (w, ULift.up B) := rfl
      have hnc2_c := bitCostExpr_prog mc randomizedDDFFromIntProg.numCoins (R := F) (w, P)
      change Computability.bitCostExpr F mc
        (randomizedDDFFromIntProg.numCoins.expr (w, ULift.up P)) = _ at hnc2_c
      rw [algProg_bitCost_eq, hto]; dsimp only [smoothDegreeDDFProg]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, hsf_c, hsf_ev,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, hnc2_c]
      simp only [Nat.card_eq_fintype_card, Computability.degSize_def, ← add_assoc]
      dsimp only [dw, qB]
      linarith
    have hbd_part : ∀ cs : List Bool,
        smoothDegreeDDFProg.body.bitCost F mc ((w, B), cs) ≤
          (dw + 1) * qB + 20 + smoothFactorialPowProg.bitCost F mc (dw, B) +
            randomizedDDFFromIntProg.body.bitCost F mc ((w, P), cs) := fun cs ↦ by
      have hto : Computability.AlgType.toSem (R := F)
          (t := .prod (.prod .poly .nat) (.list .bool)) ((w, B), cs) =
          ((w, ULift.up B), cs.map ULift.up) := rfl
      have hbd2_c := bitCostExpr_prog mc randomizedDDFFromIntProg.body (R := F) ((w, P), cs)
      change Computability.bitCostExpr F mc
        (randomizedDDFFromIntProg.body.expr ((w, ULift.up P), cs.map ULift.up)) = _ at hbd2_c
      rw [algProg_bitCost_eq, hto]; dsimp only [smoothDegreeDDFProg]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, hsf_c, hsf_ev,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, hbd2_c]
      simp only [Nat.card_eq_fintype_card, Computability.degSize_def, ← add_assoc]
      dsimp only [dw, qB]
      linarith
    linarith [hbd_part (List.ofFn coins)]
  obtain ⟨_, hnc_c, _, hbd_ql, hbd_ku⟩ :=
    randomizedDDFFromIntProg_component_bounds hw_mon hw_sq hd1 hP1 hw_dvd
  refine ⟨?_, fun coins ↦ ?_, fun ε hε0 hε1 coins ↦ ?_⟩
  · have hbase := randomizedDDFFromIntProg_succeedsWithProb hw_mon hw_sq hP1 hw_dvd
    exact randAlgProg_succeedsWithProb_congr _ _ hnc_eq (fun cs h ↦ by rwa [hbd_eq]) hbase
  · have hdec := hcost_decomp Computability.quasiLinearMcCost coins
    set U := dw * (B + 1) * bX ^ 16 * qB ^ 3
    have hU1 : 1 ≤ U :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by omega))
    have hov : 2 * (dw + 1) * qB + 30 + 2 * smoothFactorialPowProg.bitCost F
        Computability.quasiLinearMcCost (dw, B) ≤ 300000 * U := by
      have h1 : smoothFactorialPowProg.bitCost F Computability.quasiLinearMcCost (dw, B) ≤
          120000 * U := by
        calc _ ≤ 120000 * (B + 1) * bX ^ 7 := hsf_ql
          _ = 120000 * (1 * (B + 1) * bX ^ 7 * 1) := by ring
          _ ≤ 120000 * U :=
              Nat.mul_le_mul_left 120000 (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_right _ hd1)
                  (Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 16)))
                (Nat.one_le_pow 3 qB (by omega)))
      have h2 : 2 * (dw + 1) * qB ≤ 4 * U := by
        calc 2 * (dw + 1) * qB ≤ (4 * dw) * qB := Nat.mul_le_mul_right qB (by omega)
          _ = 4 * (dw * 1 * 1 * qB ^ 1) := by ring
          _ ≤ 4 * U :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left dw (by omega))
                  (Nat.one_le_pow 16 bX (by omega)))
                (Nat.pow_le_pow_right hqB1 (by decide : 1 ≤ 3)))
      linarith only [h1, h2, hU1]
    have hbP_bLog : bP * bLog ^ 14 ≤ (4 * 5 ^ 14) * (B + 1) * bX ^ 16 := by
      calc bP * bLog ^ 14 ≤ (4 * (B + 1) * bX ^ 2) * (5 * bX) ^ 14 :=
            Nat.mul_le_mul hbP_ub (Nat.pow_le_pow_left hbLog_ub 14)
        _ = (4 * 5 ^ 14) * (B + 1) * bX ^ 16 := by ring
    have hnc_u : randomizedDDFFromIntProg.numCoins.bitCost F Computability.quasiLinearMcCost
        (w, P) ≤ (6000 * 4 * 5 ^ 14) * U := by
      have h1 := hnc_c Computability.quasiLinearMcCost
      have hb4_14 : bLog ^ 4 ≤ bLog ^ 14 :=
        Nat.pow_le_pow_right (Computability.bitLen_pos _) (by decide : 4 ≤ 14)
      calc _ ≤ 6000 * dw * bP * bLog ^ 4 * qB ^ 1 := by rw [pow_one]; exact h1
        _ ≤ 6000 * dw * bP * bLog ^ 14 * qB ^ 3 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_left (6000 * dw * bP) hb4_14)
              (Nat.pow_le_pow_right hqB1 (by decide : 1 ≤ 3))
        _ = 6000 * dw * (bP * bLog ^ 14) * qB ^ 3 := by ring
        _ ≤ 6000 * dw * ((4 * 5 ^ 14) * (B + 1) * bX ^ 16) * qB ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbP_bLog)
        _ = (6000 * 4 * 5 ^ 14) * U := by dsimp [U]; ring
    have hbd_u : randomizedDDFFromIntProg.body.bitCost F Computability.quasiLinearMcCost
        ((w, P), List.ofFn coins) ≤ (8000000000000 * 4 * 5 ^ 14) * U := by
      have h1 := hbd_ql (List.ofFn coins)
      calc _ ≤ 8000000000000 * dw * bP * bLog ^ 14 * qB ^ 3 := h1
        _ = 8000000000000 * dw * (bP * bLog ^ 14) * qB ^ 3 := by ring
        _ ≤ 8000000000000 * dw * ((4 * 5 ^ 14) * (B + 1) * bX ^ 16) * qB ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbP_bLog)
        _ = (8000000000000 * 4 * 5 ^ 14) * U := by dsimp [U]; ring
    have hconst : 300000 + 6000 * 4 * 5 ^ 14 + 8000000000000 * 4 * 5 ^ 14 ≤ 4 ^ 40 := by norm_num
    have htot_u : smoothDegreeDDFProg.bitCostWithCoins F Computability.quasiLinearMcCost
        (w, B) coins ≤
        (300000 + 6000 * 4 * 5 ^ 14 + 8000000000000 * 4 * 5 ^ 14) * U := by
      have : 300000 * U + (6000 * 4 * 5 ^ 14) * U + (8000000000000 * 4 * 5 ^ 14) * U =
          (300000 + 6000 * 4 * 5 ^ 14 + 8000000000000 * 4 * 5 ^ 14) * U := by ring
      linarith
    exact htot_u.trans ((Nat.mul_le_mul_right U hconst).trans_eq (by dsimp [U]; ring))
  · have hdec := hcost_decomp (Computability.kuMcCost ε) coins
    have hsf_ku := (smoothFactorialPowProg_spec (F := F) (Computability.kuMcCost ε) dw B).2.2.2
    set U := dw * (B + 1) * bX ^ 16 * qB ^ 3
    have hU1 : 1 ≤ U :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by omega))
    have hbP_bLog : bP * bLog ^ 14 ≤ (4 * 5 ^ 14) * (B + 1) * bX ^ 16 := by
      calc bP * bLog ^ 14 ≤ (4 * (B + 1) * bX ^ 2) * (5 * bX) ^ 14 :=
            Nat.mul_le_mul hbP_ub (Nat.pow_le_pow_left hbLog_ub 14)
        _ = (4 * 5 ^ 14) * (B + 1) * bX ^ 16 := by ring
    have hpre_u : 2 * (dw + 1) * qB + 30 +
        2 * smoothFactorialPowProg.bitCost F (Computability.kuMcCost ε) (dw, B) +
        randomizedDDFFromIntProg.numCoins.bitCost F (Computability.kuMcCost ε) (w, P) ≤
        (300000 + 6000 * 4 * 5 ^ 14) * U := by
      have h1 : smoothFactorialPowProg.bitCost F (Computability.kuMcCost ε) (dw, B) ≤
          120000 * U := by
        calc _ ≤ 120000 * (B + 1) * bX ^ 7 := hsf_ku
          _ = 120000 * (1 * (B + 1) * bX ^ 7 * 1) := by ring
          _ ≤ 120000 * U :=
              Nat.mul_le_mul_left 120000 (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_right _ hd1)
                  (Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 16)))
                (Nat.one_le_pow 3 qB (by omega)))
      have h2 : 2 * (dw + 1) * qB ≤ 4 * U := by
        calc 2 * (dw + 1) * qB ≤ (4 * dw) * qB := Nat.mul_le_mul_right qB (by omega)
          _ = 4 * (dw * 1 * 1 * qB ^ 1) := by ring
          _ ≤ 4 * U :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left dw (by omega))
                  (Nat.one_le_pow 16 bX (by omega)))
                (Nat.pow_le_pow_right hqB1 (by decide : 1 ≤ 3)))
      have h3 : randomizedDDFFromIntProg.numCoins.bitCost F (Computability.kuMcCost ε) (w, P) ≤
          (6000 * 4 * 5 ^ 14) * U := by
        have hnc1 := hnc_c (Computability.kuMcCost ε)
        have hb4_14 : bLog ^ 4 ≤ bLog ^ 14 :=
          Nat.pow_le_pow_right (Computability.bitLen_pos _) (by decide : 4 ≤ 14)
        calc _ ≤ 6000 * dw * bP * bLog ^ 4 * qB ^ 1 := by rw [pow_one]; exact hnc1
          _ ≤ 6000 * dw * bP * bLog ^ 14 * qB ^ 3 :=
              Nat.mul_le_mul
                (Nat.mul_le_mul_left (6000 * dw * bP) hb4_14)
                (Nat.pow_le_pow_right hqB1 (by decide : 1 ≤ 3))
          _ = 6000 * dw * (bP * bLog ^ 14) * qB ^ 3 := by ring
          _ ≤ 6000 * dw * ((4 * 5 ^ 14) * (B + 1) * bX ^ 16) * qB ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbP_bLog)
          _ = (6000 * 4 * 5 ^ 14) * U := by dsimp [U]; ring
      have hrw : 300000 * U + (6000 * 4 * 5 ^ 14) * U = (300000 + 6000 * 4 * 5 ^ 14) * U := by ring
      linarith only [h1, h2, h3, hU1, hrw]
    have hdec_r : (smoothDegreeDDFProg.bitCostWithCoins F (Computability.kuMcCost ε)
        (w, B) coins : ℝ) ≤
        ((((300000 + 6000 * 4 * 5 ^ 14) * U : ℕ) : ℝ)) +
          (randomizedDDFFromIntProg.body.bitCost F (Computability.kuMcCost ε)
            ((w, P), List.ofFn coins) : ℝ) := by
      exact_mod_cast hdec.trans (Nat.add_le_add_right hpre_u _)
    set V_r : ℝ := (dw : ℝ) * (dw : ℝ) ^ ε * ((B + 1 : ℕ) : ℝ) * (bX : ℝ) ^ 16 * (qB : ℝ) ^ 3
    have hd_rpow : (1 : ℝ) ≤ (dw : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hd1) hε0
    have hpre_Vr : ((((300000 + 6000 * 4 * 5 ^ 14) * U : ℕ) : ℝ)) ≤
        ((300000 + 6000 * 4 * 5 ^ 14 : ℕ) : ℝ) * V_r := by
      have hU_Vr : (U : ℝ) ≤ V_r := by
        dsimp only [U, V_r]; push_cast
        calc (dw : ℝ) * ((B : ℝ) + 1) * (bX : ℝ) ^ 16 * (qB : ℝ) ^ 3
            = (dw : ℝ) * 1 * ((B : ℝ) + 1) * (bX : ℝ) ^ 16 * (qB : ℝ) ^ 3 := by ring
          _ ≤ (dw : ℝ) * (dw : ℝ) ^ ε * ((B : ℝ) + 1) * (bX : ℝ) ^ 16 * (qB : ℝ) ^ 3 := by gcongr
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hU_Vr (Nat.cast_nonneg _)
    have hbd_Vr : (randomizedDDFFromIntProg.body.bitCost F (Computability.kuMcCost ε)
        ((w, P), List.ofFn coins) : ℝ) ≤
        ((75000000000000 * 4 * 5 ^ 14 : ℕ) : ℝ) * V_r := by
      have h1 := hbd_ku ε hε0 hε1 (List.ofFn coins)
      have hbP_bLog_r : (bP : ℝ) * (bLog : ℝ) ^ 14 ≤
          ((4 * 5 ^ 14 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) * (bX : ℝ) ^ 16 := by
        exact_mod_cast hbP_bLog
      calc _ ≤ 75000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε *
              ((bP : ℝ) * (bLog : ℝ) ^ 14) * (qB : ℝ) ^ 3 := by
            refine h1.trans_eq (by ring)
        _ ≤ 75000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε *
              (((4 * 5 ^ 14 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) * (bX : ℝ) ^ 16) * (qB : ℝ) ^ 3 := by
            gcongr
        _ = ((75000000000000 * 4 * 5 ^ 14 : ℕ) : ℝ) * V_r := by
            dsimp only [V_r]; push_cast; ring
    have hconst_ku : ((300000 + 6000 * 4 * 5 ^ 14 : ℕ) : ℝ) +
        ((75000000000000 * 4 * 5 ^ 14 : ℕ) : ℝ) ≤ ((4 ^ 42 : ℕ) : ℝ) := by norm_num
    have hVr_nn : 0 ≤ V_r := by dsimp [V_r]; positivity
    calc (smoothDegreeDDFProg.bitCostWithCoins F (Computability.kuMcCost ε) (w, B) coins : ℝ)
        ≤ (((300000 + 6000 * 4 * 5 ^ 14 : ℕ) : ℝ) +
            ((75000000000000 * 4 * 5 ^ 14 : ℕ) : ℝ)) * V_r := by linarith
      _ ≤ ((4 ^ 42 : ℕ) : ℝ) * V_r := mul_le_mul_of_nonneg_right hconst_ku hVr_nn
      _ = _ := by dsimp [V_r]; ring

end RandomizedDDFFromInt

end Papers.arxiv_2511_10851
