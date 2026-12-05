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

public import Papers.arxiv_2511_10851.PolynomialDDFLeaf

/-!
# Theorem 4.9: Faster Distinct-Degree Factorization

This module completes Section 4 (`distinct_degree_factor.tex` lines 380–387) of Chris Umans and
Siki Wang, `arXiv:2511.10851`, proved under standard Lean axioms:

* `Papers.arxiv_2511_10851.polynomial_ddf_strongDivisorPair_quasiLinear`,
  `Papers.arxiv_2511_10851.polynomial_ddf_strongDivisorPair_ku`: quantitative randomized
  distinct-degree factorization for any strong divisor pair `(S, T)`.
* `Papers.arxiv_2511_10851.polynomial_ddf_of_strongDivisorConjecture`,
  `polynomial_ddf_deg_eq_of_strongDivisorConjecture`: **Theorem 4.9**, establishing randomized
  distinct-degree factorization in
  `n ^ (1 + max α β + η) * (bitLen |F|) ^ 5` bit operations under `StrongDivisorConjecture α β`
  and `quasiLinearMcCost` (and `n ^ (1 + max α β + ε + η) * (bitLen |F|) ^ 5` under
  `kuMcCost ε`).
* `Papers.arxiv_2511_10851.unconditional_three_halves_polynomial_ddf`: unconditional
  `n ^ (3 / 2 + η) * (bitLen |F|) ^ 5` randomized distinct-degree factorization via
  `strongDivisorConjecture_half`.
* `Papers.arxiv_2511_10851.zmod2_main_polynomial_ddf_witness`: concrete non-degenerate degree-`4`
  witness over `ZMod 2` on `zmod2WitnessPoly = X * (X + 1) * (X ^ 2 + X + 1)`.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open PaperLib Polynomial
open scoped BigOperators

universe u

section MainPolynomialDDF

/-- Combined polynomial distinct-degree factorization program taking `f : F[X]` directly and
running `recurSplitProg (intervalPolyProg S T) (randomizedDDFLeafProg S T)` over
`1 ≤ i ≤ S.prodSize * T.prodSize`. -/
@[expose] def mainPolynomialDDFProg (S T : Nat.GeneralizedAP) :
    Computability.RandAlgProg.{u} .poly (.list .poly) where
  numCoins :=
    { expr := fun f ↦
        .letBind (.natLit (S.prodSize * T.prodSize)) fun k ↦
        .letBind (.pair f k) fun fk ↦
        (recurSplitProg (intervalPolyProg S T) (randomizedDDFLeafProg S T)).numCoins.expr fk }
  body :=
    { expr := fun fC ↦
        .letBind (.fst fC) fun f ↦
        .letBind (.snd fC) fun coins ↦
        .letBind (.natLit (S.prodSize * T.prodSize)) fun k ↦
        .letBind (.pair f k) fun fk ↦
        .letBind (.pair fk coins) fun fkC ↦
        (recurSplitProg (intervalPolyProg S T) (randomizedDDFLeafProg S T)).body.expr fkC }

private lemma mainPolynomialDDFProg_wrap_spec {F : Type u} [Field F]
    (mc : ℕ → ℕ → ℕ) (S T : Nat.GeneralizedAP) (f : F[X]) :
    let k := S.prodSize * T.prodSize
    let R := recurSplitProg (intervalPolyProg S T) (randomizedDDFLeafProg S T)
    ((mainPolynomialDDFProg S T).numCoins.eval F f = R.numCoins.eval F (f, k)) ∧
    (∀ cs : List Bool,
      (mainPolynomialDDFProg S T).body.eval F (f, cs) = R.body.eval F ((f, k), cs)) ∧
    (∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
      ∃ coins' : Fin (R.numCoins.eval F (f, k)) → Bool,
        (mainPolynomialDDFProg S T).bitCostWithCoins F mc f coins ≤
          R.bitCostWithCoins F mc (f, k) coins' + 2 * Computability.bitLen k + 10) := by
  intro k R
  have hrnc_ev := evalExpr_prog R.numCoins (R := F) (β := ℕ) (f, k)
  change Computability.evalExpr F (R.numCoins.expr (f, ULift.up k)) =
    ULift.up (R.numCoins.eval F (f, k)) at hrnc_ev
  have hrnc_c := bitCostExpr_prog mc R.numCoins (R := F) (f, k)
  change Computability.bitCostExpr F mc (R.numCoins.expr (f, ULift.up k)) =
    R.numCoins.bitCost F mc (f, k) at hrnc_c
  have hnc_eq : (mainPolynomialDDFProg S T).numCoins.eval F f = R.numCoins.eval F (f, k) := by
    rw [algProg_eval_eq]; dsimp only [mainPolynomialDDFProg, Computability.AlgType.toSem_poly,
      Equiv.refl_apply]
    rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_pair, hrnc_ev]; rfl
  have hc2 : ∀ cs : List Bool, (mainPolynomialDDFProg S T).body.bitCost F mc (f, cs) =
      Computability.bitLen k + 4 + R.body.bitCost F mc ((f, k), cs) := fun cs ↦ by
    have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly (.list .bool))
        (f, cs) = (f, cs.map ULift.up) := rfl
    have hrbd_c := bitCostExpr_prog mc R.body (R := F) ((f, k), cs)
    change Computability.bitCostExpr F mc
      (R.body.expr ((f, ULift.up k), cs.map ULift.up)) =
      R.body.bitCost F mc ((f, k), cs) at hrbd_c
    rw [algProg_bitCost_eq, hto]; dsimp only [mainPolynomialDDFProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
      bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair]
    dsimp only
    dsimp only [k, R] at hrbd_c ⊢
    rw [hrbd_c]
    simp only [← add_assoc]
    generalize (recurSplitProg (intervalPolyProg S T)
      (randomizedDDFLeafProg S T)).body.bitCost F mc
      ((f, S.prodSize * T.prodSize), cs) = c_r
    generalize Computability.bitLen (S.prodSize * T.prodSize) = bk
    omega
  refine ⟨hnc_eq, fun cs ↦ ?_, fun coins ↦ ?_⟩
  · have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly (.list .bool)) (f, cs) =
        (f, cs.map ULift.up) := rfl
    have hrbd_ev := evalExpr_prog R.body (R := F) (β := List F[X]) ((f, k), cs)
    rw [(toSem_list_poly _).1] at hrbd_ev
    change Computability.evalExpr F (R.body.expr ((f, ULift.up k), cs.map ULift.up)) =
      R.body.eval F ((f, k), cs) at hrbd_ev
    rw [algProg_eval_eq, hto, (toSem_list_poly _).2]; dsimp only [mainPolynomialDDFProg]
    rw [evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, evalExpr_pair]
    dsimp only
    exact hrbd_ev
  · refine ⟨coins ∘ finCongr hnc_eq.symm, ?_⟩
    have hof : List.ofFn (coins ∘ finCongr hnc_eq.symm) = List.ofFn coins :=
      List.ext_getElem (by simp [hnc_eq]) fun j _ _ ↦ by simp
    rw [randAlgProg_bitCostWithCoins_eq, randAlgProg_bitCostWithCoins_eq, hof]
    have hc1 : (mainPolynomialDDFProg S T).numCoins.bitCost F mc f =
        Computability.bitLen k + 1 + R.numCoins.bitCost F mc (f, k) := by
      rw [algProg_bitCost_eq]; dsimp only [mainPolynomialDDFProg, Computability.AlgType.toSem_poly,
        Equiv.refl_apply]
      rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair]
      dsimp only [k, R] at hrnc_c ⊢
      rw [hrnc_c, add_assoc]
    rw [hc1, hc2 (List.ofFn coins)]
    dsimp only [k, R]
    generalize (recurSplitProg (intervalPolyProg S T)
      (randomizedDDFLeafProg S T)).numCoins.bitCost F mc (f, S.prodSize * T.prodSize) = c_nc
    generalize (recurSplitProg (intervalPolyProg S T)
      (randomizedDDFLeafProg S T)).body.bitCost F mc
      ((f, S.prodSize * T.prodSize), List.ofFn coins) = c_bd
    generalize Computability.bitLen (S.prodSize * T.prodSize) = bk
    omega

private lemma bP_bLog_bounds_main {n dw P : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα : 0 ≤ α)
    (hdn : dw ≤ n) (hP_exp : P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊) :
    let bP := Computability.bitLen (dw + P + 16)
    let bLog := Computability.bitLen (2 * dw + bP + 16)
    (bP : ℝ) ≤ 12 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) ∧
      (bLog : ℝ) ≤ 4 * ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
  dsimp only
  generalize hbP_def : Computability.bitLen (dw + P + 16) = bP
  generalize hbLog_def : Computability.bitLen (2 * dw + bP + 16) = bLog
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
  have hadd : ∀ x y : ℕ, Computability.bitLen (x + y) ≤
      Computability.bitLen x + Computability.bitLen y := fun x y ↦ by
    refine bitLen_le_of_lt_two_pow (Nat.add_pos_left (Computability.bitLen_pos x) _) ?_
    have hx := bitLen_lt_two_pow x
    have hy := bitLen_lt_two_pow y
    have h1x : 1 ≤ 2 ^ Computability.bitLen x := Nat.one_le_two_pow
    have h1y : 1 ≤ 2 ^ Computability.bitLen y := Nat.one_le_two_pow
    rw [pow_add]
    nlinarith only [hx, hy, h1x, h1y]
  have hbP_add : bP ≤ Computability.bitLen dw + Computability.bitLen P + 5 := by
    have h1 := hadd (dw + P) 16
    have h2 := hadd dw P
    have h16 : Computability.bitLen 16 = 5 := by decide
    rw [hbP_def] at h1
    omega
  have hbP_ub : (bP : ℝ) ≤ 12 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by
    have hbP_r : (bP : ℝ) ≤
        (Computability.bitLen dw : ℝ) + (Computability.bitLen P : ℝ) + 5 := by
      exact_mod_cast hbP_add
    have h1 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by
      nlinarith only [hna1, hlog1]
    have h2 : (n : ℝ) ^ α ≤ (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by
      nlinarith only [hna1, hlog1]
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) :=
      one_le_mul_of_one_le_of_one_le hna1 hlog1
    linarith only [hbP_r, hbldw, hblP, h1, h2, h3]
  refine ⟨hbP_ub, ?_⟩
  have hlog_le_n2 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
    have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)
    linarith only [hl]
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
    set X_pow := ((n : ℝ) + 2) ^ (⌈α⌉₊ + 1)
    have h1_pow : (1 : ℝ) ≤ X_pow := one_le_pow₀ (by linarith)
    have hdw_n2 : (dw : ℝ) ≤ X_pow := by
      have hdw_le : (dw : ℝ) ≤ (n : ℝ) + 2 := by
        have hd_r : (dw : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        linarith only [hd_r]
      exact hdw_le.trans (le_self_pow₀ (by linarith) (by omega))
    have h81_mul : ((n : ℝ) + 2) ^ (⌈α⌉₊ + 5) = ((n : ℝ) + 2) ^ 4 * X_pow := by
      dsimp only [X_pow]; rw [← pow_add]; congr 1; omega
    have hlhs_X : 2 * (dw : ℝ) + (bP : ℝ) + 16 + 2 ≤ 81 * X_pow := by
      dsimp only [X_pow] at hbP_pow
      linarith only [h1_pow, hdw_n2, hbP_pow]
    have hrhs_X : 81 * X_pow ≤ ((n : ℝ) + 2) ^ 4 * X_pow :=
      mul_le_mul_of_nonneg_right h81 (by dsimp [X_pow]; positivity)
    rw [h81_mul]; push_cast
    exact hlhs_X.trans hrhs_X
  have hlog_b : Real.log (((2 * dw + bP + 16 : ℕ) : ℝ) + 2) ≤
      ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
    calc Real.log (((2 * dw + bP + 16 : ℕ) : ℝ) + 2)
        ≤ Real.log (((n : ℝ) + 2) ^ (⌈α⌉₊ + 5)) := Real.log_le_log (by positivity) hsum_pow
      _ = ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]
  rw [← hbLog_def]
  calc (Computability.bitLen (2 * dw + bP + 16) : ℝ)
      ≤ 4 * Real.log (((2 * dw + bP + 16 : ℕ) : ℝ) + 2) :=
        bitLen_le_four_mul_log_add_two (2 * dw + bP + 16)
    _ ≤ 4 * (((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hlog_b (by norm_num)
    _ = 4 * ((⌈α⌉₊ + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by ring

private lemma polynomial_ddf_strongDivisorPair_core {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) {n : ℕ} {α β δ μ : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (hST : IsStrongDivisorPair n α β δ S T)
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hdf1 : 1 ≤ f.natDegree) (hdf_n : f.natDegree ≤ n)
    (hInt_mc : ∀ h : F[X], h.Monic → 1 ≤ h.natDegree → h.natDegree ≤ n →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ S.prodSize * T.prodSize →
        ((intervalPolyProg S T).bitCost F mc (h, (a, b)) : ℝ) ≤
          (h.natDegree : ℝ) * (n : ℝ) ^ μ *
            (11000000 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
              ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
              (Real.log ((n : ℝ) + 2)) ^ 5 *
              (Computability.bitLen (Fintype.card F) : ℝ) ^ 3))
    (hSetup_mc : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ n →
      ∀ i : ℕ, 1 ≤ i → i ≤ S.prodSize * T.prodSize →
        ((leafSetupProg S T).bitCost F mc (h, i) : ℝ) ≤
          (h.natDegree : ℝ) * (n : ℝ) ^ μ *
            (8000000 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
              ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
              (Real.log ((n : ℝ) + 2)) ^ 5 *
              (Computability.bitLen (Fintype.card F) : ℝ) ^ 3))
    (hBody_mc : ∀ w : F[X], w.Monic → Squarefree w → 1 ≤ w.natDegree → w.natDegree ≤ n →
      ∀ P : ℕ, 1 ≤ P → P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊ →
      (∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ P) →
      ∀ cs : List Bool,
        (randomizedDDFFromIntProg.body.bitCost F mc ((w, P), cs) : ℝ) ≤
          75000000000000 * (w.natDegree : ℝ) * (n : ℝ) ^ μ *
            (Computability.bitLen (w.natDegree + P + 16) : ℝ) *
            (Computability.bitLen
              (2 * w.natDegree + Computability.bitLen (w.natDegree + P + 16) + 16) : ℝ) ^ 14 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3) :
    (mainPolynomialDDFProg S T).succeedsWithProb F f
        (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f) (3 / 4) ∧
      ∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
        ((mainPolynomialDDFProg S T).bitCostWithCoins F mc f coins : ℝ) ≤
          ((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
            (f.natDegree : ℝ) * (n : ℝ) ^ μ *
            ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            (Real.log ((n : ℝ) + 2)) ^ 21 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 5 := by
  classical
  set k := S.prodSize * T.prodSize
  have hk1 : 1 ≤ k := Nat.mul_pos S.prodSize_pos T.prodSize_pos
  set Ck : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ)
  set Lr : ℝ := Real.log ((n : ℝ) + 2)
  set qB := Computability.bitLen (Fintype.card F)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : 1 ≤ Lr := one_le_log_add_two hn
  have hLr0 : 0 ≤ Lr := le_trans zero_le_one hlog1
  have hnμ1 : (1 : ℝ) ≤ (n : ℝ) ^ μ := Real.one_le_rpow hn1 hμ
  have hqB1 : (1 : ℝ) ≤ (qB : ℝ) := by exact_mod_cast Computability.bitLen_pos _
  have hCk6 : 6 ≤ Ck := by dsimp [Ck]; exact_mod_cast Nat.le_add_left 6 _
  have hCk0 : 0 ≤ Ck := by linarith
  have hsum1 : (1 : ℝ) ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ (α + δ) := Real.one_le_rpow hn1 (by linarith)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) β]
  set U_deg : ℝ := ((4 ^ 40 : ℕ) : ℝ) * Ck ^ 14 * (n : ℝ) ^ μ *
    ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3
  have hU1 : 1 ≤ U_deg := by
    dsimp only [U_deg]
    have h1 : (1 : ℝ) ≤ ((4 ^ 40 : ℕ) : ℝ) := by norm_num
    have h2 : (1 : ℝ) ≤ Ck ^ 14 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ Lr ^ 15 := one_le_pow₀ hlog1
    have h4 : (1 : ℝ) ≤ (qB : ℝ) ^ 3 := one_le_pow₀ hqB1
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ ((4 ^ 40 : ℕ) : ℝ) * Ck ^ 14 * (n : ℝ) ^ μ *
            ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3 := by gcongr
  set B := ⌈U_deg⌉₊
  have hB1 : 1 ≤ B := by exact_mod_cast hU1.trans (Nat.le_ceil U_deg)
  have hU_le_B : U_deg ≤ (B : ℝ) := Nat.le_ceil U_deg
  have hB_le_2U : (B : ℝ) ≤ 2 * U_deg := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ U_deg)]
  have liftNat : ∀ (d m : ℕ), (m : ℝ) ≤ (d : ℝ) * U_deg → m ≤ d * B := fun d m hm ↦ by
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_left hU_le_B (by positivity))
  have hf_dvd : f ∣ ∏ i ∈ Finset.Icc 1 k, diffPolySeq1 F S.toList T.toList i :=
    dvd_prod_Icc_diffPolySeq1_of_isStrongDivisorPair hST hf_mon hf_sq hdf_n
  have hsmall_U : ∀ {d : ℕ}, 1 ≤ d →
      (d : ℝ) * (n : ℝ) ^ μ * (11000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
          Lr ^ 5 * (qB : ℝ) ^ 3) +
        ((3 * (d + 1) * qB + 15 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * ((d : ℝ) * U_deg) := by
    intro d hd1
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hck4 : Ck ^ 4 ≤ Ck ^ 14 := pow_le_pow_right₀ (by linarith) (by decide)
    have hlr5 : Lr ^ 5 ≤ Lr ^ 15 := pow_le_pow_right₀ hlog1 (by decide)
    set Z := Ck ^ 14 * (n : ℝ) ^ μ * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3
    have hZ1 : (1 : ℝ) ≤ Z := by
      dsimp only [Z]
      have h2 : (1 : ℝ) ≤ Ck ^ 14 := one_le_pow₀ (by linarith)
      have h3 : (1 : ℝ) ≤ Lr ^ 15 := one_le_pow₀ hlog1
      have h4 : (1 : ℝ) ≤ (qB : ℝ) ^ 3 := one_le_pow₀ hqB1
      calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
        _ ≤ Ck ^ 14 * (n : ℝ) ^ μ * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3 :=
            by gcongr
    have hq_Z : (qB : ℝ) ≤ Z := by
      dsimp only [Z]
      have h2 : (1 : ℝ) ≤ Ck ^ 14 := one_le_pow₀ (by linarith)
      have h3 : (1 : ℝ) ≤ Lr ^ 15 := one_le_pow₀ hlog1
      have hq3 : (qB : ℝ) ≤ (qB : ℝ) ^ 3 := le_self_pow₀ hqB1 (by decide)
      calc (qB : ℝ) = 1 * 1 * 1 * 1 * (qB : ℝ) := by ring
        _ ≤ Ck ^ 14 * (n : ℝ) ^ μ * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3 :=
            by gcongr
    have ht1 : (d : ℝ) * (n : ℝ) ^ μ *
        (11000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3) ≤
        11000000 * ((d : ℝ) * Z) := by
      dsimp only [Z]
      calc (d : ℝ) * (n : ℝ) ^ μ *
            (11000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3)
          = 11000000 * ((d : ℝ) * (Ck ^ 4 * (n : ℝ) ^ μ *
              ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3)) := by ring
        _ ≤ 11000000 * ((d : ℝ) * (Ck ^ 14 * (n : ℝ) ^ μ *
              ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3)) := by gcongr
    have ht2 : ((3 * (d + 1) * qB + 15 : ℕ) : ℝ) ≤ 21 * ((d : ℝ) * Z) := by
      push_cast
      have h1 : 3 * ((d : ℝ) + 1) * (qB : ℝ) ≤ 6 * ((d : ℝ) * Z) := by
        calc 3 * ((d : ℝ) + 1) * (qB : ℝ) ≤ (6 * (d : ℝ)) * (qB : ℝ) := by
              nlinarith only [hd_r, hqB1]
          _ ≤ (6 * (d : ℝ)) * Z := mul_le_mul_of_nonneg_left hq_Z (by positivity)
          _ = 6 * ((d : ℝ) * Z) := by ring
      have h2 : (1 : ℝ) ≤ (d : ℝ) * Z := one_le_mul_of_one_le_of_one_le hd_r hZ1
      linarith only [h1, h2]
    have hc_half : (11000021 : ℝ) ≤ (1 / 2 : ℝ) * ((4 ^ 40 : ℕ) : ℝ) := by norm_num
    have hZ_eq : (d : ℝ) * U_deg = ((4 ^ 40 : ℕ) : ℝ) * ((d : ℝ) * Z) := by
      dsimp only [U_deg, Z]; ring
    rw [hZ_eq]
    have hm := mul_le_mul_of_nonneg_right hc_half (by positivity : 0 ≤ (d : ℝ) * Z)
    linarith only [ht1, ht2, hm]
  have hbig_U : ∀ {d dw P : ℕ}, 1 ≤ d → dw ≤ d → d ≤ n → P ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊ →
      75000000000000 * (dw : ℝ) * (n : ℝ) ^ μ *
        (Computability.bitLen (dw + P + 16) : ℝ) *
        (Computability.bitLen (2 * dw + Computability.bitLen (dw + P + 16) + 16) : ℝ) ^ 14 *
        (qB : ℝ) ^ 3 ≤
      (1 / 2 : ℝ) * ((d : ℝ) * U_deg) := by
    intro d dw P _ hdw_d hdn hP_exp
    obtain ⟨hbP_ub, hbLog_ub⟩ := bP_bLog_bounds_main hn hα (hdw_d.trans hdn) hP_exp
    have hdw_r : (dw : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdw_d
    have hCα_le : ((⌈α⌉₊ + 5 : ℕ) : ℝ) ≤ Ck := by dsimp [Ck]; push_cast; linarith
    have hna_sum : (n : ℝ) ^ α ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
      have : (n : ℝ) ^ α ≤ (n : ℝ) ^ (α + δ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) β]
    have hbl_ck : (Computability.bitLen
        (2 * dw + Computability.bitLen (dw + P + 16) + 16) : ℝ) ≤ 4 * Ck * Lr :=
      hbLog_ub.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCα_le (by norm_num)) (by linarith))
    have hc_half : (75000000000000 : ℝ) * 12 * 4 ^ 14 ≤
        (1 / 2 : ℝ) * ((4 ^ 40 : ℕ) : ℝ) := by norm_num
    set Z := Ck ^ 14 * (n : ℝ) ^ μ * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3
    have hstep1 : 75000000000000 * (dw : ℝ) * (n : ℝ) ^ μ *
        (Computability.bitLen (dw + P + 16) : ℝ) *
        (Computability.bitLen (2 * dw + Computability.bitLen (dw + P + 16) + 16) : ℝ) ^ 14 *
        (qB : ℝ) ^ 3 ≤
        (75000000000000 * 12 * 4 ^ 14) * ((d : ℝ) * Z) := by
      dsimp only [Z]
      calc 75000000000000 * (dw : ℝ) * (n : ℝ) ^ μ *
            (Computability.bitLen (dw + P + 16) : ℝ) *
            (Computability.bitLen (2 * dw + Computability.bitLen (dw + P + 16) + 16) : ℝ) ^ 14 *
            (qB : ℝ) ^ 3
          ≤ 75000000000000 * (d : ℝ) * (n : ℝ) ^ μ *
              (12 * (n : ℝ) ^ α * Lr) * (4 * Ck * Lr) ^ 14 * (qB : ℝ) ^ 3 := by gcongr
        _ = (75000000000000 * 12 * 4 ^ 14) *
              ((d : ℝ) * (Ck ^ 14 * (n : ℝ) ^ μ * (n : ℝ) ^ α * Lr ^ 15 * (qB : ℝ) ^ 3)) := by ring
        _ ≤ (75000000000000 * 12 * 4 ^ 14) *
              ((d : ℝ) * (Ck ^ 14 * (n : ℝ) ^ μ *
                ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 15 * (qB : ℝ) ^ 3)) := by gcongr
    calc _ ≤ (75000000000000 * 12 * 4 ^ 14) * ((d : ℝ) * Z) := hstep1
      _ ≤ ((1 / 2 : ℝ) * ((4 ^ 40 : ℕ) : ℝ)) * ((d : ℝ) * Z) :=
          mul_le_mul_of_nonneg_right hc_half (by dsimp [Z]; positivity)
      _ = (1 / 2 : ℝ) * ((d : ℝ) * U_deg) := by dsimp [U_deg, Z]; ring
  have hrec := recursive_splitting_ddf_of_dvd mc
    (diffPolySeq1 F S.toList T.toList)
    (intervalPolyProg S T) (randomizedDDFLeafProg S T)
    hk1 hB1 hf_mon hf_sq hdf1 hf_dvd
    (fun h hm _ _ _ a b ha hab hbk ↦ by
      rw [intervalPolyProg_eval S T hm ha hab hbk])
    (fun h hm _ hd1 hdh_f a b ha hab hbk ↦ liftNat h.natDegree _ (by
      have hc := hInt_mc h hm hd1 (hdh_f.trans hdf_n) a b ha hab hbk
      change ((intervalPolyProg S T).bitCost F mc (h, (a, b)) : ℝ) ≤
        (h.natDegree : ℝ) * (n : ℝ) ^ μ *
          (11000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            Lr ^ 5 * (qB : ℝ) ^ 3) at hc
      have hs := hsmall_U hd1
      have hnn1 : 0 ≤ ((3 * (h.natDegree + 1) * qB + 15 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ (h.natDegree : ℝ) * U_deg := by positivity
      linarith only [hc, hs, hnn1, hnn2]))
    (fun h hm hsq hd1 hdh_f i hi hik ↦ by
      have hspec := leafSetupProg_spec (F := F) hn hα hβ hδ hST hm hsq hd1
        (hdh_f.trans hdf_n) hi hik
      dsimp only at hspec
      obtain ⟨hsetup_ev, hP1, _, hw_mon, hw_sq, _, hw_dvd, _, _⟩ := hspec
      have hdec := randomizedDDFLeafProg_decomp (F := F) mc S T h i
      dsimp only at hdec
      obtain ⟨hnc_ev, hbd_ev, _, _⟩ := hdec
      rw [hsetup_ev] at hnc_ev hbd_ev
      dsimp only at hnc_ev hbd_ev
      generalize hw_def : Computability.monicGcd h (diffPolySeq1 F S.toList T.toList i) = w at *
      generalize hP_def : (leafDiffIntProg S T).eval F i = P at *
      by_cases hdw0 : w.natDegree = 0
      · simp only [hdw0, ↓reduceIte] at hnc_ev hbd_ev
        have hddf_nil : distinctDegreeFactors w = [] :=
          List.eq_nil_of_length_eq_zero ((length_distinctDegreeFactors w).trans hdw0)
        have hpow0 :
            (3 / 4 : ℝ) * (2 : ℝ) ^ ((randomizedDDFLeafProg S T).numCoins.eval F (h, i)) =
              3 / 4 := by
          rw [hnc_ev]; norm_num
        have hpos :
            1 ≤ (randomizedDDFLeafProg S T).successCount F (h, i)
                  (· = distinctDegreeFactors w) := by
          rw [randAlgProg_successCount_eq]
          refine Finset.card_pos.mpr
            ⟨fun _ ↦ false,
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [randAlgProg_evalWithCoins_eq, hbd_ev, hddf_nil]
        rw [randAlgProg_succeedsWithProb_eq, hpow0]
        linarith [show (1 : ℝ) ≤ ((randomizedDDFLeafProg S T).successCount F (h, i)
          (· = distinctDegreeFactors w) : ℝ) by exact_mod_cast hpos]
      · simp only [hdw0, ↓reduceIte] at hnc_ev hbd_ev
        have hbase := randomizedDDFFromIntProg_succeedsWithProb hw_mon hw_sq hP1 hw_dvd
        exact randAlgProg_succeedsWithProb_congr _ _ hnc_ev
          (fun cs hp ↦ by rw [hbd_ev]; exact hp.2) hbase)
    (fun h hm hsq hd1 hdh_f i hi hik ↦ liftNat h.natDegree _ (by
      have hspec := leafSetupProg_spec (F := F) hn hα hβ hδ hST hm hsq hd1
        (hdh_f.trans hdf_n) hi hik
      dsimp only at hspec
      obtain ⟨hsetup_ev, hP1, hP_exp, hw_mon, hw_sq, hw_deg, hw_dvd, _, _⟩ := hspec
      have hdec := randomizedDDFLeafProg_decomp (F := F) mc S T h i
      dsimp only at hdec
      obtain ⟨hnc_ev, _, _, _⟩ := hdec
      rw [hsetup_ev] at hnc_ev; dsimp only at hnc_ev
      generalize hw_def : Computability.monicGcd h (diffPolySeq1 F S.toList T.toList i) = w at *
      generalize hP_def : (leafDiffIntProg S T).eval F i = P at *
      rw [hnc_ev]
      by_cases hdw0 : w.natDegree = 0
      · simp only [hdw0, ↓reduceIte, Nat.cast_zero]; positivity
      · simp only [hdw0, ↓reduceIte]
        have hdw1 : 1 ≤ w.natDegree := by omega
        obtain ⟨hnc_ub, _, _, _, _⟩ :=
          randomizedDDFFromIntProg_component_bounds hw_mon hw_sq hdw1 hP1 hw_dvd
        have hbig := hbig_U hd1 hw_deg (hdh_f.trans hdf_n) hP_exp
        set bP := Computability.bitLen (w.natDegree + P + 16)
        set bLog := Computability.bitLen (2 * w.natDegree + bP + 16)
        have hle_big : (randomizedDDFFromIntProg.numCoins.eval F (w, P) : ℝ) ≤
            75000000000000 * (w.natDegree : ℝ) * (n : ℝ) ^ μ *
              (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
          have hb4 : (bLog : ℝ) ^ 4 ≤ (bLog : ℝ) ^ 14 :=
            pow_le_pow_right₀ (by exact_mod_cast Computability.bitLen_pos _) (by decide)
          have hq3 : (1 : ℝ) ≤ (qB : ℝ) ^ 3 := one_le_pow₀ hqB1
          have h1 : (randomizedDDFFromIntProg.numCoins.eval F (w, P) : ℝ) ≤
              6000 * (w.natDegree : ℝ) * 1 * (bP : ℝ) * (bLog : ℝ) ^ 4 * 1 := by
            exact_mod_cast (by simpa using hnc_ub)
          refine h1.trans ?_
          calc 6000 * (w.natDegree : ℝ) * 1 * (bP : ℝ) * (bLog : ℝ) ^ 4 * 1
              ≤ 6000 * (w.natDegree : ℝ) * (n : ℝ) ^ μ * (bP : ℝ) *
                  (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by gcongr
            _ ≤ 75000000000000 * (w.natDegree : ℝ) * (n : ℝ) ^ μ *
                  (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
                have hp : 0 ≤ (w.natDegree : ℝ) * (n : ℝ) ^ μ *
                    (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by positivity
                linarith only [hp]
        linarith [show 0 ≤ (h.natDegree : ℝ) * U_deg by positivity]))
    (fun h hm hsq hd1 hdh_f i hi hik ↦ liftNat h.natDegree _ (by
      have hspec := leafSetupProg_spec (F := F) hn hα hβ hδ hST hm hsq hd1
        (hdh_f.trans hdf_n) hi hik
      dsimp only at hspec
      obtain ⟨hsetup_ev, hP1, hP_exp, hw_mon, hw_sq, hw_deg, hw_dvd, _, _⟩ := hspec
      have hdec := randomizedDDFLeafProg_decomp (F := F) mc S T h i
      dsimp only at hdec
      obtain ⟨_, _, hnc_c, _⟩ := hdec
      rw [hsetup_ev] at hnc_c; dsimp only at hnc_c
      generalize hw_def : Computability.monicGcd h (diffPolySeq1 F S.toList T.toList i) = w at *
      generalize hP_def : (leafDiffIntProg S T).eval F i = P at *
      have hset_mc := hSetup_mc h hm hsq hd1 (hdh_f.trans hdf_n) i hi hik
      change ((leafSetupProg S T).bitCost F mc (h, i) : ℝ) ≤
        (h.natDegree : ℝ) * (n : ℝ) ^ μ *
          (8000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            Lr ^ 5 * (qB : ℝ) ^ 3) at hset_mc
      have hsm := hsmall_U hd1
      have hpre : ((leafSetupProg S T).bitCost F mc (h, i) : ℝ) +
          ((3 * (w.natDegree + 1) * qB + 10 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * ((h.natDegree : ℝ) * U_deg) := by
        have h1 : ((3 * (w.natDegree + 1) * qB + 10 : ℕ) : ℝ) ≤
            ((3 * (h.natDegree + 1) * qB + 15 : ℕ) : ℝ) := by
          exact_mod_cast (by
            have := Nat.mul_le_mul_right qB
              (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hw_deg 1))
            omega)
        have h2 : (8000000 : ℝ) * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            Lr ^ 5 * (qB : ℝ) ^ 3 ≤
            11000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
              Lr ^ 5 * (qB : ℝ) ^ 3 := by
          have hp : 0 ≤ Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
              Lr ^ 5 * (qB : ℝ) ^ 3 := by positivity
          linarith only [hp]
        have hset2 := hset_mc.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        linarith only [hset2, h1, hsm]
      have hc_r : ((randomizedDDFLeafProg S T).numCoins.bitCost F mc (h, i) : ℝ) ≤
          ((leafSetupProg S T).bitCost F mc (h, i) : ℝ) +
            ((3 * (w.natDegree + 1) * qB + 10 : ℕ) : ℝ) +
            ((if w.natDegree = 0 then 0
              else randomizedDDFFromIntProg.numCoins.bitCost F mc (w, P) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [add_assoc] using hnc_c)
      by_cases hdw0 : w.natDegree = 0
      · simp only [hdw0, ↓reduceIte, Nat.cast_zero, add_zero] at hc_r
        rw [hdw0] at hpre
        have hu_nn : 0 ≤ (h.natDegree : ℝ) * U_deg := by positivity
        linarith only [hc_r, hpre, hu_nn]
      · simp only [hdw0, ↓reduceIte] at hc_r
        have hdw1 : 1 ≤ w.natDegree := by omega
        obtain ⟨_, hnc_ub, _, _, _⟩ :=
          randomizedDDFFromIntProg_component_bounds hw_mon hw_sq hdw1 hP1 hw_dvd
        have hbig := hbig_U hd1 hw_deg (hdh_f.trans hdf_n) hP_exp
        set bP := Computability.bitLen (w.natDegree + P + 16)
        set bLog := Computability.bitLen (2 * w.natDegree + bP + 16)
        have hle_big : (randomizedDDFFromIntProg.numCoins.bitCost F mc (w, P) : ℝ) ≤
            75000000000000 * (w.natDegree : ℝ) * (n : ℝ) ^ μ *
              (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
          have hb4 : (bLog : ℝ) ^ 4 ≤ (bLog : ℝ) ^ 14 :=
            pow_le_pow_right₀ (by exact_mod_cast Computability.bitLen_pos _) (by decide)
          have hq3 : (qB : ℝ) ≤ (qB : ℝ) ^ 3 := le_self_pow₀ hqB1 (by decide)
          have h1 : (randomizedDDFFromIntProg.numCoins.bitCost F mc (w, P) : ℝ) ≤
              6000 * (w.natDegree : ℝ) * 1 * (bP : ℝ) * (bLog : ℝ) ^ 4 * (qB : ℝ) := by
            exact_mod_cast (by simpa using hnc_ub mc)
          refine h1.trans ?_
          calc 6000 * (w.natDegree : ℝ) * 1 * (bP : ℝ) * (bLog : ℝ) ^ 4 * (qB : ℝ)
              ≤ 6000 * (w.natDegree : ℝ) * (n : ℝ) ^ μ * (bP : ℝ) *
                  (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by gcongr
            _ ≤ 75000000000000 * (w.natDegree : ℝ) * (n : ℝ) ^ μ *
                  (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by
                have hp : 0 ≤ (w.natDegree : ℝ) * (n : ℝ) ^ μ *
                    (bP : ℝ) * (bLog : ℝ) ^ 14 * (qB : ℝ) ^ 3 := by positivity
                linarith only [hp]
        dsimp only [bP, bLog] at hle_big
        linarith only [hc_r, hpre, hle_big, hbig]))
    (fun h hm hsq hd1 hdh_f i hi hik cs ↦ liftNat h.natDegree _ (by
      have hspec := leafSetupProg_spec (F := F) hn hα hβ hδ hST hm hsq hd1
        (hdh_f.trans hdf_n) hi hik
      dsimp only at hspec
      obtain ⟨hsetup_ev, hP1, hP_exp, hw_mon, hw_sq, hw_deg, hw_dvd, _, _⟩ := hspec
      have hdec := randomizedDDFLeafProg_decomp (F := F) mc S T h i
      dsimp only at hdec
      obtain ⟨_, _, _, hbd_c⟩ := hdec
      have hbdc := hbd_c cs
      rw [hsetup_ev] at hbdc; dsimp only at hbdc
      generalize hw_def : Computability.monicGcd h (diffPolySeq1 F S.toList T.toList i) = w at *
      generalize hP_def : (leafDiffIntProg S T).eval F i = P at *
      have hset_mc := hSetup_mc h hm hsq hd1 (hdh_f.trans hdf_n) i hi hik
      change ((leafSetupProg S T).bitCost F mc (h, i) : ℝ) ≤
        (h.natDegree : ℝ) * (n : ℝ) ^ μ *
          (8000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            Lr ^ 5 * (qB : ℝ) ^ 3) at hset_mc
      have hsm := hsmall_U hd1
      have hpre : ((leafSetupProg S T).bitCost F mc (h, i) : ℝ) +
          ((3 * (w.natDegree + 1) * qB + 15 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * ((h.natDegree : ℝ) * U_deg) := by
        have h1 : ((3 * (w.natDegree + 1) * qB + 15 : ℕ) : ℝ) ≤
            ((3 * (h.natDegree + 1) * qB + 15 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right
            (Nat.mul_le_mul_right qB
              (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hw_deg 1))) 15
        have h2 : (8000000 : ℝ) * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            Lr ^ 5 * (qB : ℝ) ^ 3 ≤
            11000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
              Lr ^ 5 * (qB : ℝ) ^ 3 := by
          have hp : 0 ≤ Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
              Lr ^ 5 * (qB : ℝ) ^ 3 := by positivity
          linarith only [hp]
        have hset2 := hset_mc.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        linarith only [hset2, h1, hsm]
      have hc_r : ((randomizedDDFLeafProg S T).body.bitCost F mc ((h, i), cs) : ℝ) ≤
          ((leafSetupProg S T).bitCost F mc (h, i) : ℝ) +
            ((3 * (w.natDegree + 1) * qB + 15 : ℕ) : ℝ) +
            ((if w.natDegree = 0 then 0
              else randomizedDDFFromIntProg.body.bitCost F mc ((w, P), cs) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [add_assoc] using hbdc)
      by_cases hdw0 : w.natDegree = 0
      · simp only [hdw0, ↓reduceIte, Nat.cast_zero, add_zero] at hc_r
        rw [hdw0] at hpre
        have hu_nn : 0 ≤ (h.natDegree : ℝ) * U_deg := by positivity
        linarith only [hc_r, hpre, hu_nn]
      · simp only [hdw0, ↓reduceIte] at hc_r
        have hdw1 : 1 ≤ w.natDegree := by omega
        have hbd_ub := hBody_mc w hw_mon hw_sq hdw1 (hw_deg.trans (hdh_f.trans hdf_n))
          P hP1 hP_exp hw_dvd cs
        have hbig := hbig_U hd1 hw_deg (hdh_f.trans hdf_n) hP_exp
        dsimp only [qB] at hbig
        linarith only [hc_r, hpre, hbd_ub, hbig]))
    (fun h hm hsq hd1 hdh_f i hi hik cs p hp ↦ by
      have hspec := leafSetupProg_spec (F := F) hn hα hβ hδ hST hm hsq hd1
        (hdh_f.trans hdf_n) hi hik
      dsimp only at hspec
      obtain ⟨hsetup_ev, hP1, _, hw_mon, hw_sq, hw_deg, hw_dvd, _, _⟩ := hspec
      have hdec := randomizedDDFLeafProg_decomp (F := F) mc S T h i
      dsimp only at hdec
      obtain ⟨_, hbd_ev, _, _⟩ := hdec
      have hbdev := hbd_ev cs
      rw [hsetup_ev] at hbdev; dsimp only at hbdev
      generalize hw_def : Computability.monicGcd h (diffPolySeq1 F S.toList T.toList i) = w at *
      generalize hP_def : (leafDiffIntProg S T).eval F i = P at *
      rw [hbdev] at hp
      by_cases hdw0 : w.natDegree = 0
      · simp [hdw0] at hp
      · simp only [hdw0, ↓reduceIte] at hp
        have hdw1 : 1 ≤ w.natDegree := by omega
        have hp_w := (randomizedDDFFromIntProg_component_bounds hw_mon hw_sq hdw1 hP1
          hw_dvd).2.2.1 cs p hp
        exact (hp_w.trans hw_deg).trans (Nat.le_add_right _ _))
  obtain ⟨hw_nc, hw_bd, hw_cost⟩ := mainPolynomialDDFProg_wrap_spec (F := F) mc S T f
  refine ⟨randAlgProg_succeedsWithProb_congr _ _ hw_nc (fun cs hp ↦ by rwa [hw_bd]) hrec.1,
    fun coins ↦ ?_⟩
  · obtain ⟨coins', hc_wrap⟩ := hw_cost coins
    have hc_rec := hrec.2 coins'
    have hbl_df : (Computability.bitLen f.natDegree : ℝ) ≤ 4 * Lr :=
      (Nat.cast_le.mpr (Computability.bitLen_mono hdf_n)).trans (bitLen_le_four_mul_log_add_two n)
    have hbl_k1 : ((Computability.bitLen k + 1 : ℕ) : ℝ) ≤ 5 * Ck * Lr := by
      rcases isStrongDivisorPair_iff.mp hST with ⟨_, _, _, _, _, _, _, _, hPS, hPT, _⟩
      have hk_pow : (k : ℝ) ≤ 8 * (n : ℝ) ^ ⌈2 * β⌉₊ := by
        have hp1 : (k : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
          dsimp only [k]; push_cast
          calc (S.prodSize : ℝ) * T.prodSize ≤ (n : ℝ) ^ β * (n : ℝ) ^ β :=
                mul_le_mul hPS hPT (Nat.cast_nonneg _) (by positivity)
            _ = (n : ℝ) ^ (2 * β) := by rw [← Real.rpow_add (by positivity)]; ring_nf
        have hp2 : (n : ℝ) ^ (2 * β) ≤ (n : ℝ) ^ ⌈2 * β⌉₊ := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
        linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) ⌈2 * β⌉₊]
      have hl := log_add_two_le_mul_log hn (Nat.cast_nonneg k) hk_pow
      have hck : ((⌈2 * β⌉₊ : ℝ) + 4) ≤ Ck := by dsimp [Ck]; push_cast; linarith
      have hbl_k : (Computability.bitLen k : ℝ) ≤ 4 * Ck * Lr := by
        have hbl4 := bitLen_le_four_mul_log_add_two k
        nlinarith only [hl, hck, hlog1, hbl4]
      have h1_ck : (1 : ℝ) ≤ Ck * Lr := one_le_mul_of_one_le_of_one_le (by linarith) hlog1
      push_cast; linarith
    have hc_tot_r : ((mainPolynomialDDFProg S T).bitCostWithCoins F mc f coins : ℝ) ≤
        131072 * (f.natDegree : ℝ) * (Computability.bitLen f.natDegree : ℝ) ^ 3 *
          ((Computability.bitLen k + 1 : ℕ) : ℝ) ^ 3 * (B : ℝ) * (qB : ℝ) ^ 2 +
        (2 * ((Computability.bitLen k + 1 : ℕ) : ℝ) + 10) := by
      have hnat := hc_wrap.trans
        (Nat.add_le_add_right (Nat.add_le_add_right hc_rec (2 * Computability.bitLen k)) 10)
      have hr : ((mainPolynomialDDFProg S T).bitCostWithCoins F mc f coins : ℝ) ≤
          ((131072 * f.natDegree * (Computability.bitLen f.natDegree) ^ 3 *
            (Computability.bitLen k + 1) ^ 3 * B * qB ^ 2 +
            2 * Computability.bitLen k + 10 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      refine hr.trans ?_
      push_cast; linarith
    set W := Ck ^ 17 * (f.natDegree : ℝ) * (n : ℝ) ^ μ *
      ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 21 * (qB : ℝ) ^ 5
    have hmain_W : 131072 * (f.natDegree : ℝ) * (Computability.bitLen f.natDegree : ℝ) ^ 3 *
        ((Computability.bitLen k + 1 : ℕ) : ℝ) ^ 3 * (B : ℝ) * (qB : ℝ) ^ 2 ≤
        (131072 * 64 * 125 * 2 * ((4 ^ 40 : ℕ) : ℝ)) * W := by
      dsimp only [W]
      calc 131072 * (f.natDegree : ℝ) * (Computability.bitLen f.natDegree : ℝ) ^ 3 *
            ((Computability.bitLen k + 1 : ℕ) : ℝ) ^ 3 * (B : ℝ) * (qB : ℝ) ^ 2
          ≤ 131072 * (f.natDegree : ℝ) * (4 * Lr) ^ 3 * (5 * Ck * Lr) ^ 3 *
              (2 * U_deg) * (qB : ℝ) ^ 2 := by gcongr
        _ = (131072 * 64 * 125 * 2 * ((4 ^ 40 : ℕ) : ℝ)) *
              (Ck ^ 17 * (f.natDegree : ℝ) * (n : ℝ) ^ μ *
                ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 21 * (qB : ℝ) ^ 5) := by
            dsimp only [U_deg]; ring
    have hrem_W : 2 * ((Computability.bitLen k + 1 : ℕ) : ℝ) + 10 ≤ 20 * W := by
      have hdf_r1 : (1 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hdf1
      have hck_17 : Ck ≤ Ck ^ 17 := le_self_pow₀ (by linarith) (by decide)
      have hlr_21 : Lr ≤ Lr ^ 21 := le_self_pow₀ hlog1 (by decide)
      have hq5 : (1 : ℝ) ≤ (qB : ℝ) ^ 5 := one_le_pow₀ hqB1
      have hcklr_W : Ck * Lr ≤ W := by
        dsimp only [W]
        calc Ck * Lr = Ck * 1 * 1 * 1 * Lr * 1 := by ring
          _ ≤ Ck ^ 17 * (f.natDegree : ℝ) * (n : ℝ) ^ μ *
                ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 21 * (qB : ℝ) ^ 5 := by gcongr
      have h1_cklr : (1 : ℝ) ≤ Ck * Lr := one_le_mul_of_one_le_of_one_le (by linarith) hlog1
      linarith
    have hc_60 : 131072 * 64 * 125 * 2 * ((4 ^ 40 : ℕ) : ℝ) + 20 ≤
        ((4 ^ 60 : ℕ) : ℝ) := by norm_num
    have hW_nn : 0 ≤ W := by dsimp [W]; positivity
    calc ((mainPolynomialDDFProg S T).bitCostWithCoins F mc f coins : ℝ)
        ≤ (131072 * 64 * 125 * 2 * ((4 ^ 40 : ℕ) : ℝ) + 20) * W := by linarith
      _ ≤ ((4 ^ 60 : ℕ) : ℝ) * W := mul_le_mul_of_nonneg_right hc_60 hW_nn
      _ = _ := by dsimp only [W]; ring

/-- Quantitative Theorem 4.9 under `quasiLinearMcCost` for any fixed strong divisor pair `(S, T)`:
`mainPolynomialDDFProg S T` outputs `distinctDegreeFactors f` with probability `≥ 3 / 4` in
`O(deg(f) * (n ^ (α + δ) + n ^ β) * (log (n + 2)) ^ 21 * (bitLen |F|) ^ 5)` bit operations. -/
theorem polynomial_ddf_strongDivisorPair_quasiLinear {F : Type u} [Field F] [Fintype F]
    {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hST : IsStrongDivisorPair n α β δ S T)
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hdf1 : 1 ≤ f.natDegree) (hdf_n : f.natDegree ≤ n) :
    (mainPolynomialDDFProg S T).succeedsWithProb F f
        (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f) (3 / 4) ∧
      ∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
        ((mainPolynomialDDFProg S T).bitCostWithCoins F Computability.quasiLinearMcCost
            f coins : ℝ) ≤
          ((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
            (f.natDegree : ℝ) * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            (Real.log ((n : ℝ) + 2)) ^ 21 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 5 := by
  have h0 := polynomial_ddf_strongDivisorPair_core (F := F) Computability.quasiLinearMcCost
    (μ := 0) hn hα hβ hδ le_rfl hST hf_mon hf_sq hdf1 hdf_n
    (fun h hm hd1 hdn a b ha hab hb ↦ by
      simpa [Real.rpow_zero] using
        intervalPolyProg_bitCost_quasiLinear_strongDivisorPair hn hα hβ hδ hST hm hd1 hdn ha hab hb)
    (fun h hm hsq hd1 hdn i hi hik ↦ by
      simpa [Real.rpow_zero] using
        (leafSetupProg_spec (F := F) hn hα hβ hδ hST hm hsq hd1 hdn hi hik).2.2.2.2.2.2.2.1)
    (fun w hw_m hw_s hdw1 _ P hP1 _ hw_dvd cs ↦ by
      have hb := (randomizedDDFFromIntProg_component_bounds hw_m hw_s hdw1 hP1 hw_dvd).2.2.2.1 cs
      have hr : (randomizedDDFFromIntProg.body.bitCost F Computability.quasiLinearMcCost
          ((w, P), cs) : ℝ) ≤
          8000000000000 * (w.natDegree : ℝ) *
            (Computability.bitLen (w.natDegree + P + 16) : ℝ) *
            (Computability.bitLen
              (2 * w.natDegree + Computability.bitLen (w.natDegree + P + 16) + 16) : ℝ) ^ 14 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by
        exact_mod_cast hb
      rw [Real.rpow_zero, mul_one]
      refine hr.trans ?_
      have hp : 0 ≤ (w.natDegree : ℝ) *
          (Computability.bitLen (w.natDegree + P + 16) : ℝ) *
          (Computability.bitLen
            (2 * w.natDegree + Computability.bitLen (w.natDegree + P + 16) + 16) : ℝ) ^ 14 *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by positivity
      linarith only [hp])
  simpa [Real.rpow_zero] using h0

/-- Quantitative Theorem 4.9 under Kedlaya–Umans `kuMcCost ε` (`0 ≤ ε ≤ 1`) for any fixed strong
divisor pair `(S, T)`. -/
theorem polynomial_ddf_strongDivisorPair_ku {F : Type u} [Field F] [Fintype F]
    {n : ℕ} {α β δ ε : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hST : IsStrongDivisorPair n α β δ S T)
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hdf1 : 1 ≤ f.natDegree) (hdf_n : f.natDegree ≤ n) :
    (mainPolynomialDDFProg S T).succeedsWithProb F f
        (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f) (3 / 4) ∧
      ∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
        ((mainPolynomialDDFProg S T).bitCostWithCoins F (Computability.kuMcCost ε)
            f coins : ℝ) ≤
          ((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
            (f.natDegree : ℝ) * (n : ℝ) ^ ε *
            ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            (Real.log ((n : ℝ) + 2)) ^ 21 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 5 :=
  polynomial_ddf_strongDivisorPair_core (F := F) (Computability.kuMcCost ε)
    (μ := ε) hn hα hβ hδ hε0 hST hf_mon hf_sq hdf1 hdf_n
    (fun _ hm hd1 hdn _ _ ha hab hb ↦
      intervalPolyProg_bitCost_ku_strongDivisorPair hn hα hβ hδ hε0 hε1 hST hm hd1 hdn ha hab hb)
    (fun h hm hsq hd1 hdn i hi hik ↦
      (leafSetupProg_spec (F := F) hn hα hβ hδ hST hm hsq hd1 hdn hi hik).2.2.2.2.2.2.2.2
        ε hε0 hε1)
    (fun w hw_m hw_s hdw1 hdw_n P hP1 _ hw_dvd cs ↦ by
      have hb := (randomizedDDFFromIntProg_component_bounds hw_m hw_s hdw1 hP1 hw_dvd).2.2.2.2
        ε hε0 hε1 cs
      have hdw_rpow : (w.natDegree : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdw_n) hε0
      exact hb.trans (by gcongr))

/-- **Theorem 4.9** (`\label{thm:main}`, `distinct_degree_factor.tex` lines 382–386):
assuming `StrongDivisorConjecture α β` (`0 ≤ α`, `0 ≤ β`), for every `η > 0` and every threshold
`N`, there exist `n ≥ N` and generalized arithmetic progressions `S, T` forming a strong divisor
pair such that for every finite field `F` and every monic squarefree `f : F[X]` of degree
`1 ≤ deg(f) ≤ n`, `mainPolynomialDDFProg S T` outputs `distinctDegreeFactors f` with probability
`≥ 3 / 4` in `deg(f) * n ^ (max α β + η) * (bitLen |F|) ^ 5` bit operations under
`quasiLinearMcCost` (and `deg(f) * n ^ (max α β + ε + η) * (bitLen |F|) ^ 5` under `kuMcCost ε`). -/
theorem polynomial_ddf_of_strongDivisorConjecture {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hSDC : StrongDivisorConjecture α β) {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ n ≥ N, ∃ (δ : ℝ) (S T : Nat.GeneralizedAP), 0 ≤ δ ∧ IsStrongDivisorPair n α β δ S T ∧
      ∀ (F : Type u) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → 1 ≤ f.natDegree → f.natDegree ≤ n →
          (mainPolynomialDDFProg S T).succeedsWithProb F f
            (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f)
            (3 / 4) ∧
          (∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
            ((mainPolynomialDDFProg S T).bitCostWithCoins F Computability.quasiLinearMcCost
                f coins : ℝ) ≤
              (f.natDegree : ℝ) * (n : ℝ) ^ (max α β + η) *
                (Computability.bitLen (Fintype.card F) : ℝ) ^ 5) ∧
          (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
            ∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
              ((mainPolynomialDDFProg S T).bitCostWithCoins F (Computability.kuMcCost ε)
                  f coins : ℝ) ≤
                (f.natDegree : ℝ) * (n : ℝ) ^ (max α β + ε + η) *
                  (Computability.bitLen (Fintype.card F) : ℝ) ^ 5) := by
  obtain ⟨o, ho0, hot, hInf⟩ := strongDivisorConjecture_iff.mp hSDC
  have hη2 : 0 < η / 2 := by positivity
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hot (η / 2) hη2
  obtain ⟨C_log, hC_log1, hC_log⟩ := log_add_two_pow_le_rpow 21 hη4
  set C₀ : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈η / 2⌉₊ + 6 : ℕ) : ℝ)
  set K_const : ℝ := 2 * ((4 ^ 60 : ℕ) : ℝ) * C₀ ^ 17 * C_log
  set N₂ : ℕ := ⌈K_const ^ (4 / η)⌉₊ + 2
  obtain ⟨n, hn_max, S, T, hST⟩ := hInf (max N (max N₁ N₂))
  have hnN : N ≤ n := (le_max_left _ _).trans hn_max
  have hn1_nat : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_max
  have hn2_nat : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_max
  have hn_pos : 1 ≤ n := by omega
  have hn_r1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have ho_lt : o n ≤ η / 2 := by
    have hd := hN₁ n hn1_nat
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ho0 n)] at hd; exact hd.le
  have hCk_le : ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ≤ C₀ := by
    dsimp only [C₀]
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left (Nat.ceil_mono ho_lt) _) 6
  have hsum_rpow : (n : ℝ) ^ (α + o n) + (n : ℝ) ^ β ≤ 2 * (n : ℝ) ^ (max α β + η / 2) := by
    have h1 : (n : ℝ) ^ (α + o n) ≤ (n : ℝ) ^ (max α β + η / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn_r1 (by linarith [le_max_left α β])
    have h2 : (n : ℝ) ^ β ≤ (n : ℝ) ^ (max α β + η / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn_r1 (by linarith [le_max_right α β])
    linarith
  have hK_le_n : K_const ≤ (n : ℝ) ^ (η / 4) := by
    have hK1 : 1 ≤ K_const := by
      dsimp only [K_const]
      have h1 : (1 : ℝ) ≤ 2 * ((4 ^ 60 : ℕ) : ℝ) := by norm_num
      have h2 : (1 : ℝ) ≤ C₀ ^ 17 :=
        one_le_pow₀ (by dsimp [C₀]; exact_mod_cast (by omega : 1 ≤ ⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈η / 2⌉₊ + 6))
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 2 * ((4 ^ 60 : ℕ) : ℝ) * C₀ ^ 17 * C_log := by gcongr
    have hbase : K_const ^ (4 / η) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈K_const ^ (4 / η)⌉₊ ≤ n))
    calc K_const = (K_const ^ (4 / η)) ^ (η / 4) := by
          rw [← Real.rpow_mul (by positivity), show (4 / η) * (η / 4) = 1 by field_simp,
            Real.rpow_one]
      _ ≤ (n : ℝ) ^ (η / 4) := Real.rpow_le_rpow (by positivity) hbase hη4.le
  have hfactor : ((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
      ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 21 ≤
      (n : ℝ) ^ (max α β + η) := by
    have hlog21 := hC_log n hn_pos
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc ((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
          ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 21
        ≤ ((4 ^ 60 : ℕ) : ℝ) * C₀ ^ 17 * (2 * (n : ℝ) ^ (max α β + η / 2)) *
          (C_log * (n : ℝ) ^ (η / 4)) := by gcongr
      _ = K_const * (n : ℝ) ^ (max α β + η / 2) * (n : ℝ) ^ (η / 4) := by
          dsimp only [K_const]; ring
      _ ≤ (n : ℝ) ^ (η / 4) * (n : ℝ) ^ (max α β + η / 2) * (n : ℝ) ^ (η / 4) := by gcongr
      _ = (n : ℝ) ^ (max α β + η) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; ring
  refine ⟨n, hnN, o n, S, T, ho0 n, hST, ?_⟩
  intro F _ _ f hf_mon hf_sq hdf1 hdf_n
  obtain ⟨hprob, hql⟩ := polynomial_ddf_strongDivisorPair_quasiLinear (F := F) hn_pos
    hα hβ (ho0 n) hST hf_mon hf_sq hdf1 hdf_n
  refine ⟨hprob, fun coins ↦ ?_, fun ε hε0 hε1 coins ↦ ?_⟩
  · refine (hql coins).trans ?_
    set qB := Computability.bitLen (Fintype.card F)
    calc ((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
          (f.natDegree : ℝ) * ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) *
          (Real.log ((n : ℝ) + 2)) ^ 21 * (qB : ℝ) ^ 5
        = (f.natDegree : ℝ) *
            (((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
              ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 21) *
            (qB : ℝ) ^ 5 := by ring
      _ ≤ (f.natDegree : ℝ) * (n : ℝ) ^ (max α β + η) * (qB : ℝ) ^ 5 := by gcongr
  · have hku := (polynomial_ddf_strongDivisorPair_ku (F := F) hn_pos hα hβ (ho0 n)
      hε0 hε1 hST hf_mon hf_sq hdf1 hdf_n).2 coins
    refine hku.trans ?_
    set qB := Computability.bitLen (Fintype.card F)
    calc ((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
          (f.natDegree : ℝ) * (n : ℝ) ^ ε *
          ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) *
          (Real.log ((n : ℝ) + 2)) ^ 21 * (qB : ℝ) ^ 5
        = (f.natDegree : ℝ) * (n : ℝ) ^ ε *
            (((4 ^ 60 : ℕ) : ℝ) * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 17 *
              ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 21) *
            (qB : ℝ) ^ 5 := by ring
      _ ≤ (f.natDegree : ℝ) * (n : ℝ) ^ ε * (n : ℝ) ^ (max α β + η) * (qB : ℝ) ^ 5 := by gcongr
      _ = (f.natDegree : ℝ) * ((n : ℝ) ^ ε * (n : ℝ) ^ (max α β + η)) * (qB : ℝ) ^ 5 := by ring
      _ = (f.natDegree : ℝ) * (n : ℝ) ^ (max α β + ε + η) * (qB : ℝ) ^ 5 := by
          rw [← Real.rpow_add (by positivity),
            show ε + (max α β + η) = max α β + ε + η by ring]

/-- Exact degree-`n` specialization of **Theorem 4.9**: for monic squarefree
polynomials `f` of degree `n`, `mainPolynomialDDFProg S T` runs in at most
`n ^ (1 + max α β + η) * (bitLen |F|) ^ 5` bit operations under `quasiLinearMcCost` (and
`n ^ (1 + max α β + ε + η) * (bitLen |F|) ^ 5` under `kuMcCost ε`). -/
theorem polynomial_ddf_deg_eq_of_strongDivisorConjecture {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hSDC : StrongDivisorConjecture α β) {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ n ≥ max N 1, ∃ S T : Nat.GeneralizedAP,
      ∀ (F : Type u) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → f.natDegree = n →
          (mainPolynomialDDFProg S T).succeedsWithProb F f
            (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f)
            (3 / 4) ∧
          (∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
            ((mainPolynomialDDFProg S T).bitCostWithCoins F Computability.quasiLinearMcCost
                f coins : ℝ) ≤
              (n : ℝ) ^ (1 + max α β + η) *
                (Computability.bitLen (Fintype.card F) : ℝ) ^ 5) ∧
          (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
            ∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
              ((mainPolynomialDDFProg S T).bitCostWithCoins F (Computability.kuMcCost ε)
                  f coins : ℝ) ≤
                (n : ℝ) ^ (1 + max α β + ε + η) *
                  (Computability.bitLen (Fintype.card F) : ℝ) ^ 5) := by
  obtain ⟨n, hn, _, S, T, _, _, hmain⟩ :=
    polynomial_ddf_of_strongDivisorConjecture.{u} hα hβ hSDC hη (max N 1)
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨n, hn, S, T, fun F _ _ f hmon hsq hdeg ↦ ?_⟩
  obtain ⟨hprob, hql, hku⟩ := hmain F f hmon hsq (hdeg ▸ hn1) hdeg.le
  refine ⟨hprob, fun coins ↦ ?_, fun ε hε0 hε1 coins ↦ ?_⟩
  · refine (hql coins).trans_eq ?_
    have hrpow1 : (n : ℝ) * (n : ℝ) ^ (max α β + η) = (n : ℝ) ^ (1 + max α β + η) := by
      conv_rhs =>
        rw [show 1 + max α β + η = 1 + (max α β + η) by ring, Real.rpow_add hn_pos, Real.rpow_one]
    rw [hdeg, hrpow1]
  · refine (hku ε hε0 hε1 coins).trans_eq ?_
    have hrpow2 : (n : ℝ) * (n : ℝ) ^ (max α β + ε + η) = (n : ℝ) ^ (1 + max α β + ε + η) := by
      conv_rhs =>
        rw [show 1 + max α β + ε + η = 1 + (max α β + ε + η) by ring,
          Real.rpow_add hn_pos, Real.rpow_one]
    rw [hdeg, hrpow2]

/-- Unconditional `O(n ^ (3 / 2 + η) * (bitLen |F|) ^ 5)` randomized distinct-degree factorization
instantiating Theorem 4.9 with `strongDivisorConjecture_half` at `(α, β) = (1 / 4, 1 / 2)`. -/
theorem unconditional_three_halves_polynomial_ddf {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ n ≥ max N 1, ∃ S T : Nat.GeneralizedAP,
      ∀ (F : Type u) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → f.natDegree = n →
          (mainPolynomialDDFProg S T).succeedsWithProb F f
            (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f)
            (3 / 4) ∧
          (∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
            ((mainPolynomialDDFProg S T).bitCostWithCoins F Computability.quasiLinearMcCost
                f coins : ℝ) ≤
              (n : ℝ) ^ ((3 / 2 : ℝ) + η) *
                (Computability.bitLen (Fintype.card F) : ℝ) ^ 5) ∧
          (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
            ∀ coins : Fin ((mainPolynomialDDFProg S T).numCoins.eval F f) → Bool,
              ((mainPolynomialDDFProg S T).bitCostWithCoins F (Computability.kuMcCost ε)
                  f coins : ℝ) ≤
                (n : ℝ) ^ ((3 / 2 : ℝ) + ε + η) *
                  (Computability.bitLen (Fintype.card F) : ℝ) ^ 5) := by
  have hSDC := strongDivisorConjecture_half (α := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨n, hn, S, T, hmain⟩ := polynomial_ddf_deg_eq_of_strongDivisorConjecture.{u}
    (by norm_num) (by norm_num) hSDC hη N
  have hmax : max (1 / 4 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
  refine ⟨n, hn, S, T, fun F _ _ f hmon hsq hdeg ↦ ?_⟩
  obtain ⟨hprob, hql, hku⟩ := hmain F f hmon hsq hdeg
  refine ⟨hprob, fun coins ↦ (hql coins).trans_eq ?_, fun ε hε0 hε1 coins ↦
    (hku ε hε0 hε1 coins).trans_eq ?_⟩
  · rw [hmax, show (1 : ℝ) + 1 / 2 + η = 3 / 2 + η by ring]
  · rw [hmax, show (1 : ℝ) + 1 / 2 + ε + η = 3 / 2 + ε + η by ring]

/-- Non-degenerate concrete degree-`4` witness over `ZMod 2` for `mainPolynomialDDFProg`:
with `S = ⟨[⟨5, 1, 1⟩]⟩` (`{5, 6}`) and `T = ⟨[⟨2, 1, 0⟩]⟩` (`{2}`), `(S, T)` satisfies
`IsStrongDivisorPair 4 1 1 0 S T` (`S - T = {3, 4}`), and on
`zmod2WitnessPoly = X * (X + 1) * (X ^ 2 + X + 1)` (`deg = 4`), `mainPolynomialDDFProg S T`
outputs `[X ^ 2 + X, X ^ 2 + X + 1, 1, 1]` with probability `≥ 3 / 4` and positive bounded bit
cost. -/
theorem zmod2_main_polynomial_ddf_witness :
    let S : Nat.GeneralizedAP := ⟨[⟨5, 1, 1⟩]⟩
    let T : Nat.GeneralizedAP := ⟨[⟨2, 1, 0⟩]⟩
    IsStrongDivisorPair 4 1 1 0 S T ∧
      (mainPolynomialDDFProg.{0} S T).succeedsWithProb (ZMod 2) zmod2WitnessPoly
        (fun out ↦ IsDistinctDegreeFactorization zmod2WitnessPoly out ∧
          out = [X ^ 2 + X, X ^ 2 + X + 1, 1, 1]) (3 / 4) ∧
      ∀ coins : Fin ((mainPolynomialDDFProg.{0} S T).numCoins.eval (ZMod 2) zmod2WitnessPoly) →
          Bool,
        0 < (mainPolynomialDDFProg.{0} S T).bitCostWithCoins (ZMod 2)
            Computability.quasiLinearMcCost zmod2WitnessPoly coins ∧
        ((mainPolynomialDDFProg.{0} S T).bitCostWithCoins (ZMod 2)
            Computability.quasiLinearMcCost zmod2WitnessPoly coins : ℝ) ≤
          ((4 ^ 60 : ℕ) : ℝ) * (9 : ℝ) ^ 17 * 32 * (Real.log 6) ^ 21 * (2 : ℝ) ^ 5 := by
  intro S T
  have hexp4 : (6 : ℝ) ≤ Real.exp 4 := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2_sq : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [hexp2]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith only [hexp2_sq]
    linarith only [h16]
  have hS_fin : S.toFinset = {5, 6} := by
    rw [show S = ⟨[⟨5, 1, 1⟩]⟩ from rfl, Nat.GeneralizedAP.toFinset_singleton]
    ext x; simp only [Nat.ArithProg.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
  have hT_fin : T.toFinset = {2} := by
    rw [show T = ⟨[⟨2, 1, 0⟩]⟩ from rfl, Nat.GeneralizedAP.toFinset_singleton]
    exact Nat.ArithProg.toFinset_of_bound_eq_zero rfl
  have hST : IsStrongDivisorPair 4 1 1 0 S T := by
    rw [isStrongDivisorPair_iff]
    refine ⟨by simp [S], by simp [T], by simp [S], by simp [T], ?_, ?_, ?_, ?_,
      by simp [S]; norm_num, by simp [T], ?_⟩
    · intro p hp; simp only [S, List.mem_singleton] at hp; subst hp; dsimp only
      exact ⟨by decide, by norm_num; linarith only [hexp4], by norm_num⟩
    · intro p hp; simp only [T, List.mem_singleton] at hp; subst hp; dsimp only
      exact ⟨by decide, by norm_num; linarith only [hexp4], by norm_num⟩
    · intro s hs; rw [hS_fin] at hs
      rcases Finset.mem_insert.mp hs with rfl | hs6
      · exact ⟨by decide, by norm_num; linarith only [hexp4]⟩
      · rw [Finset.mem_singleton.mp hs6]
        exact ⟨by decide, by norm_num; linarith only [hexp4]⟩
    · intro t ht; rw [hT_fin, Finset.mem_singleton] at ht; subst ht
      exact ⟨by decide, by norm_num; linarith only [hexp4]⟩
    · have hdiff : { a : ℤ | ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, a = (s : ℤ) - (t : ℤ) } =
          ({3, 4} : Set ℤ) := by
        rw [hS_fin, hT_fin]; ext z; simp
      rw [hdiff]; exact hasDivisorProperty_four_pair_three_four
  obtain ⟨hf_mon, hf_sq, hf_deg, hddf_eq, _, _, _⟩ := zmod2WitnessPoly_ddf_and_gcd
  obtain ⟨hprob, hql⟩ := polynomial_ddf_strongDivisorPair_quasiLinear (F := ZMod 2)
    (n := 4) (α := 1) (β := 1) (δ := 0) (by decide) (by norm_num) (by norm_num) le_rfl hST
    hf_mon hf_sq (by omega) (by omega)
  rw [hddf_eq] at hprob
  refine ⟨hST, hprob, fun coins ↦ ⟨?_, ?_⟩⟩
  · rw [randAlgProg_bitCostWithCoins_eq, algProg_bitCost_eq]
    dsimp only [mainPolynomialDDFProg]
    rw [bitCostExpr_letBind, bitCostExpr_natLit]
    exact Nat.add_pos_left (Nat.add_pos_left (Computability.bitLen_pos _) _) _
  · have hc := hql coins
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have hbl2 : Computability.bitLen 2 = 2 := by decide
    have hc1 : ⌈(1 : ℝ)⌉₊ = 1 := by norm_num
    have hc2 : ⌈2 * (1 : ℝ)⌉₊ = 2 := by norm_num
    have hc0 : ⌈(0 : ℝ)⌉₊ = 0 := by norm_num
    rw [hf_deg, hcard, hbl2, hc1, hc2, hc0] at hc
    refine hc.trans_eq ?_
    norm_num

end MainPolynomialDDF

end Papers.arxiv_2511_10851
