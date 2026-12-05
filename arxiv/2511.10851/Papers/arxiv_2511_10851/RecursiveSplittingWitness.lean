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

public import Papers.arxiv_2511_10851.RecursiveSplitting

/-!
# Real-Exponent Recursive Splitting and Finite-Field Witness

This module establishes the deterministic leaf specialization (`recursive_splitting_ddf_det`) and
real-exponent `γ ≥ 0` complexity formulation (`recursive_splitting_ddf_rpow`) of Theorem 2.1
from Chris Umans and Siki Wang, `arXiv:2511.10851`, together with the
concrete non-vacuity witness `zmod2_recursive_splitting_witness` over `ZMod 2`, proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

/-- Deterministic leaf-program specialization of Theorem 2.1 (`leafProg.toRand`), requiring only
deterministic correctness and cost bounds for `intervalProg` and `leafProg`. -/
theorem recursive_splitting_ddf_det {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.AlgProg.{u} (.prod .poly .nat) (.list .poly))
    {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B) {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f)
    (hn : 1 ≤ f.natDegree) (hf_dvd : f ∣ ∏ i ∈ Finset.Icc 1 k, g i)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      intervalProg.bitCost F mc (h, (a, b)) ≤ h.natDegree * B)
    (hLeafEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
      leafProg.eval F (h, i) = distinctDegreeFactors (Computability.monicGcd h (g i)))
    (hLeafCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → leafProg.bitCost F mc (h, i) ≤ h.natDegree * B) :
    (recurSplitProg intervalProg leafProg.toRand).succeedsWithProb F (f, k)
        (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f) (3 / 4) ∧
      ∀ coins : Fin ((recurSplitProg intervalProg leafProg.toRand).numCoins.eval F (f, k)) → Bool,
        (recurSplitProg intervalProg leafProg.toRand).bitCostWithCoins F mc (f, k) coins ≤
          262144 * f.natDegree * (Computability.bitLen f.natDegree) ^ 3 *
            (Computability.bitLen k + 1) ^ 3 * B * (Computability.bitLen (Fintype.card F)) ^ 2 := by
  have hres := recursive_splitting_ddf_of_dvd mc g intervalProg leafProg.toRand hk (B := 2 * B)
    (by omega) hf_mon hf_sq hn hf_dvd hIntEval
    (fun h hm hsq hd1 hdn a b ha hab hbk ↦
      (hIntCost h hm hsq hd1 hdn a b ha hab hbk).trans (by nlinarith))
    (fun h hm hsq hd1 hdn i hi hik ↦
      Computability.RandAlgProg.succeedsWithProb_mono F leafProg.toRand (h, i)
        (Computability.AlgProg.toRand_succeedsWithProb_one F leafProg (h, i)
          (hLeafEval h hm hsq hd1 hdn i hi hik))
        (by norm_num) (fun _ hy ↦ hy))
    (fun h hm hsq hd1 hdn i hi hik ↦ by simp)
    (fun h hm hsq hd1 hdn i hi hik ↦ by
      rw [algProg_bitCost_eq]
      change Computability.bitCostExpr F mc ((.natLit 0 : Computability.AlgExpr
        (Computability.ValTy.Sem F) .nat)) ≤ h.natDegree * (2 * B)
      rw [bitCostExpr_natLit, Computability.bitLen_zero]
      exact hd1.trans (Nat.le_mul_of_pos_right _ (by omega)))
    (fun h hm hsq hd1 hdn i hi hik cs ↦ by
      rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
        Prod.map_apply, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
        show (Equiv.ulift.symm i : ULift.{u} ℕ) = ULift.up i from rfl]
      have hc : Computability.bitCostExpr F mc ((leafProg.toRand.body.expr ((h, ULift.up i),
          Computability.AlgType.toSem (R := F) (t := .list .bool) cs))) =
          1 + leafProg.bitCost F mc (h, i) := by
        change Computability.bitCostExpr F mc (.letBind (.fst ((h, ULift.up i),
            Computability.AlgType.toSem (R := F) (t := .list .bool) cs))
          fun x ↦ leafProg.expr x) = _
        rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst]
        exact congrArg (1 + ·) (bitCostExpr_prog mc leafProg (R := F) (h, i))
      rw [hc]
      have hhb : 1 ≤ h.natDegree * B := Nat.mul_pos hd1 hB
      calc 1 + leafProg.bitCost F mc (h, i)
          ≤ h.natDegree * B + h.natDegree * B :=
            Nat.add_le_add hhb (hLeafCost h hm hsq hd1 hdn i hi hik)
        _ = h.natDegree * (2 * B) := by ring)
    (fun h hm hsq hd1 hdn i hi hik cs p hp ↦ by
      have he : leafProg.toRand.body.eval F ((h, i), cs) = leafProg.eval F (h, i) := by
        rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
          Prod.map_apply, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
          Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
          show (Equiv.ulift.symm i : ULift.{u} ℕ) = ULift.up i from rfl]
        change (Computability.AlgType.toSem (R := F) (t := .list .poly)).symm
          (Computability.evalExpr F (.letBind (.fst ((h, ULift.up i),
            Computability.AlgType.toSem (R := F) (t := .list .bool) cs))
            fun x ↦ leafProg.expr x)) = _
        rw [evalExpr_letBind, evalExpr_fst,
          show (h, ULift.up.{u} i) = Computability.AlgType.toSem (R := F) (t := .prod .poly .nat)
            (h, i) from rfl,
          evalExpr_prog leafProg (R := F) (β := List F[X]) (h, i), Equiv.symm_apply_apply]
      rw [he, hLeafEval h hm hsq hd1 hdn i hi hik] at hp
      have hm_gcd : (Computability.monicGcd h (g i)).Monic :=
        Computability.monic_monicGcd (Or.inl hm.ne_zero)
      have hsq_gcd : Squarefree (Computability.monicGcd h (g i)) :=
        hsq.squarefree_of_dvd (Computability.monicGcd_dvd_left h (g i))
      have hsan := isSanitizedCand_distinctDegreeFactors hm_gcd hsq_gcd
      have hdeg_p : p.natDegree ≤ (Computability.monicGcd h (g i)).natDegree :=
        (List.le_sum_of_mem (List.mem_map_of_mem hp)).trans hsan.2
      have hdeg_le : (Computability.monicGcd h (g i)).natDegree ≤ h.natDegree :=
        Polynomial.natDegree_le_of_dvd (Computability.monicGcd_dvd_left h (g i)) hm.ne_zero
      omega)
  refine ⟨hres.1, fun coins ↦ (hres.2 coins).trans_eq (by ring)⟩

/-- Real-exponent (`γ ≥ 0`) formulation of Theorem 2.1: if interval
polynomials and randomized leaf distinct-degree factorizations have per-degree cost at most
`C * n ^ γ * (log |F|) ^ c_q`, then `recurSplitProg` runs in
`O(n ^ (1 + γ) * (bitLen n) ^ 3 * (bitLen k + 1) ^ 3 * (log |F|) ^ (c_q + 2))` bit operations. -/
theorem recursive_splitting_ddf_rpow {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (g : ℕ → F[X])
    (intervalProg : Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly)
    (leafProg : Computability.RandAlgProg.{u} (.prod .poly .nat) (.list .poly))
    {k : ℕ} {γ C : ℝ} {c_q : ℕ} (hk : 1 ≤ k) (hγ : 0 ≤ γ) (hC : 1 ≤ C)
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f) (hn : 1 ≤ f.natDegree)
    (hAll : ∀ f' : F[X], f'.Monic → Squarefree f' → f'.natDegree = f.natDegree →
      f' ∣ ∏ i ∈ Finset.Icc 1 k, g i)
    (hIntEval : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      Associated (intervalProg.eval F (h, (a, b))) ((∏ i ∈ Finset.Icc a b, g i) %ₘ h))
    (hIntCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      (intervalProg.bitCost F mc (h, (a, b)) : ℝ) ≤
        h.natDegree * (C * (f.natDegree : ℝ) ^ γ *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ c_q))
    (hLeafProb : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
      leafProg.succeedsWithProb F (h, i)
        (· = distinctDegreeFactors (Computability.monicGcd h (g i))) (3 / 4))
    (hLeafCoins : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
      (leafProg.numCoins.eval F (h, i) : ℝ) ≤
        h.natDegree * (C * (f.natDegree : ℝ) ^ γ *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ c_q))
    (hLeafCoinsCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree →
      h.natDegree ≤ f.natDegree → ∀ i : ℕ, 1 ≤ i → i ≤ k →
      (leafProg.numCoins.bitCost F mc (h, i) : ℝ) ≤
        h.natDegree * (C * (f.natDegree : ℝ) ^ γ *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ c_q))
    (hLeafCost : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool,
      (leafProg.body.bitCost F mc ((h, i), cs) : ℝ) ≤
        h.natDegree * (C * (f.natDegree : ℝ) ^ γ *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ c_q))
    (hLeafDeg : ∀ h : F[X], h.Monic → Squarefree h → 1 ≤ h.natDegree → h.natDegree ≤ f.natDegree →
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ cs : List Bool, ∀ p ∈ leafProg.body.eval F ((h, i), cs),
      p.natDegree ≤ h.natDegree + leafProg.body.bitCost F mc ((h, i), cs)) :
    (recurSplitProg intervalProg leafProg).succeedsWithProb F (f, k)
        (fun out ↦ IsDistinctDegreeFactorization f out ∧ out = distinctDegreeFactors f) (3 / 4) ∧
      ∀ coins : Fin ((recurSplitProg intervalProg leafProg).numCoins.eval F (f, k)) → Bool,
        ((recurSplitProg intervalProg leafProg).bitCostWithCoins F mc (f, k) coins : ℝ) ≤
          262144 * C * (f.natDegree : ℝ) ^ (1 + γ) *
            (Computability.bitLen f.natDegree : ℝ) ^ 3 * (Computability.bitLen k + 1 : ℝ) ^ 3 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ (c_q + 2) := by
  set n := f.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set U : ℝ := C * (n : ℝ) ^ γ * (qBits : ℝ) ^ c_q
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_ge1 : (1 : ℝ) ≤ (qBits : ℝ) := by exact_mod_cast Computability.bitLen_pos (Fintype.card F)
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn_ge1 hγ
    have hpow2 : (1 : ℝ) ≤ (qBits : ℝ) ^ c_q := one_le_pow₀ hq_ge1
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ C * (n : ℝ) ^ γ * (qBits : ℝ) ^ c_q := by gcongr
  set B := ⌈U⌉₊
  have hB_ge1 : 1 ≤ B := by exact_mod_cast hU_ge1.trans (Nat.le_ceil U)
  have hU_le_B : U ≤ (B : ℝ) := Nat.le_ceil U
  have hB_le_2U : (B : ℝ) ≤ 2 * U := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ U); linarith
  have liftNat : ∀ (d m : ℕ), (m : ℝ) ≤ (d : ℝ) * U → m ≤ d * B := fun d m hm ↦ by
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_left hU_le_B (by positivity))
  have hres := recursive_splitting_ddf mc g intervalProg leafProg hk hB_ge1 hf_mon hf_sq hn hAll
    hIntEval
    (fun h hm hsq hd1 hdn a b ha hab hbk ↦
      liftNat h.natDegree _ (hIntCost h hm hsq hd1 hdn a b ha hab hbk))
    hLeafProb
    (fun h hm hsq hd1 hdn i hi hik ↦
      liftNat h.natDegree _ (hLeafCoins h hm hsq hd1 hdn i hi hik))
    (fun h hm hsq hd1 hdn i hi hik ↦
      liftNat h.natDegree _ (hLeafCoinsCost h hm hsq hd1 hdn i hi hik))
    (fun h hm hsq hd1 hdn i hi hik cs ↦
      liftNat h.natDegree _ (hLeafCost h hm hsq hd1 hdn i hi hik cs))
    hLeafDeg
  refine ⟨hres.1, fun coins ↦ ?_⟩
  have hc : ((recurSplitProg intervalProg leafProg).bitCostWithCoins F mc (f, k) coins : ℝ) ≤
      131072 * (n : ℝ) * (Computability.bitLen n : ℝ) ^ 3 *
        (Computability.bitLen k + 1 : ℝ) ^ 3 * (B : ℝ) * (qBits : ℝ) ^ 2 := by
    exact_mod_cast hres.2 coins
  have hrpow : (n : ℝ) * (n : ℝ) ^ γ = (n : ℝ) ^ (1 + γ) := by
    rw [Real.rpow_add (by linarith : (0 : ℝ) < (n : ℝ)), Real.rpow_one]
  have hstep : 131072 * (n : ℝ) * (Computability.bitLen n : ℝ) ^ 3 *
      (Computability.bitLen k + 1 : ℝ) ^ 3 * (B : ℝ) * (qBits : ℝ) ^ 2 ≤
      131072 * (n : ℝ) * (Computability.bitLen n : ℝ) ^ 3 *
        (Computability.bitLen k + 1 : ℝ) ^ 3 * (2 * U) * (qBits : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le_2U (by positivity)) (by positivity)
  calc ((recurSplitProg intervalProg leafProg).bitCostWithCoins F mc (f, k) coins : ℝ)
      ≤ 131072 * (n : ℝ) * (Computability.bitLen n : ℝ) ^ 3 *
          (Computability.bitLen k + 1 : ℝ) ^ 3 * (2 * U) * (qBits : ℝ) ^ 2 := hc.trans hstep
    _ = 262144 * C * ((n : ℝ) * (n : ℝ) ^ γ) * (Computability.bitLen n : ℝ) ^ 3 *
          (Computability.bitLen k + 1 : ℝ) ^ 3 * ((qBits : ℝ) ^ c_q * (qBits : ℝ) ^ 2) := by
        dsimp [U]; ring
    _ = 262144 * C * (n : ℝ) ^ (1 + γ) * (Computability.bitLen n : ℝ) ^ 3 *
          (Computability.bitLen k + 1 : ℝ) ^ 3 * (qBits : ℝ) ^ (c_q + 2) := by
        rw [hrpow, ← pow_add]

private def frobIntStep {V : Computability.ValTy → Type 0} (h : V .poly)
    (st : V (.prod .nat .poly)) : Computability.AlgExpr V (.prod .nat .poly) :=
  .letBind (.fst st) fun idx ↦ .letBind (.snd st) fun acc ↦
  .letBind (.pair h idx) fun hi ↦ .letBind (highQPowerProg.expr hi) fun xq ↦
  .letBind .polyX fun px ↦ .letBind (.polySub xq px) fun gi ↦
  .letBind (.polyMul acc gi) fun pr ↦ .letBind (.polyModByMonic pr h) fun acc' ↦
  .letBind (.natLit 1) fun oneN ↦ .letBind (.natAdd idx oneN) fun idx' ↦ .pair idx' acc'

private def frobIntervalProg : Computability.AlgProg.{0} (.prod .poly (.prod .nat .nat)) .poly where
  expr inp :=
    .letBind (.fst inp) fun h ↦ .letBind (.snd inp) fun ab ↦
    .letBind (.fst ab) fun a ↦ .letBind (.snd ab) fun b ↦
    .letBind (.natSub b a) fun ba ↦ .letBind (.natLit 1) fun oneN ↦
    .letBind (.natAdd ba oneN) fun len ↦
    .letBind .polyOne fun oneP ↦ .letBind (.pair a oneP) fun st0 ↦
    .letBind (.natIter len st0 fun _ st ↦ frobIntStep h st) fun fn ↦ .snd fn

private def frobLeafProg : Computability.AlgProg.{0} (.prod .poly .nat) (.list .poly) where
  expr inp :=
    .letBind (.fst inp) fun h ↦ .letBind (.snd inp) fun i ↦
    .letBind (.pair h i) fun hi ↦ .letBind (highQPowerProg.expr hi) fun xq ↦
    .letBind .polyX fun px ↦ .letBind (.polySub xq px) fun gi ↦
    .letBind (.polyMonicGcd h gi) fun w ↦
    .letBind (.polyDeg w) fun dw ↦ .letBind (.natLit 0) fun z ↦
    .letBind (.natEq dw z) fun dw0 ↦
    .ite dw0 .nil
      (.letBind (.natLit 1) fun oneN ↦ .letBind (.pair w oneN) fun wn1 ↦
       .letBind (highQPowerProg.expr wn1) fun xq1 ↦
       .letBind (.polySub xq1 px) fun g1 ↦
       .letBind (.polyMonicGcd w g1) fun d1 ↦ .letBind (.polyDivByMonic w d1) fun d2 ↦
       .letBind .polyOne fun oneP ↦ .letBind (.listReplicate dw oneP) fun ones ↦
       .letBind (.natEq i oneN) fun isI1 ↦
       .ite isI1
         (.listSet ones z d1)
         (.letBind (.listSet ones z d1) fun l1 ↦
          .letBind (.natLt oneN dw) fun lt1dw ↦
          .ite lt1dw (.listSet l1 oneN d2) (.var l1)))

private lemma modByMonic_eq_of_dvd_sub {R : Type*} [Field R] {p q h : R[X]} (hh : h.Monic)
    (hn : 1 ≤ h.natDegree) (hdvd : h ∣ p - q) : p %ₘ h = q %ₘ h := by
  have hh_ne1 : h ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hn; omega
  rcases hdvd with ⟨r, hr⟩
  have hrem_dvd : h ∣ p %ₘ h - q %ₘ h := ⟨r + q /ₘ h - p /ₘ h, by
    linear_combination Polynomial.modByMonic_add_div p h -
      Polynomial.modByMonic_add_div q h + hr⟩
  by_contra hne
  have hsub_ne : p %ₘ h - q %ₘ h ≠ 0 := sub_ne_zero.mpr hne
  have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hsub_ne
  have hlt : (p %ₘ h - q %ₘ h).natDegree < h.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans_lt
      (max_lt (Polynomial.natDegree_modByMonic_lt p hh hh_ne1)
        (Polynomial.natDegree_modByMonic_lt q hh hh_ne1))
  omega

private lemma highQPowerProg_zmod2_le {h : (ZMod 2)[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree)
    (hn4 : h.natDegree ≤ 4) {idx : ℕ} (hidx : idx ≤ 2) :
    highQPowerProg.bitCost (ZMod 2) Computability.quasiLinearMcCost (h, idx) ≤
      h.natDegree * 210000 := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hbl2 : Computability.bitLen idx ≤ 2 := by
    rcases idx with _ | _ | idx
    · decide
    · decide
    · obtain rfl : idx = 0 := by omega
      decide
  have hbc2 : Computability.bitLen (Computability.bitLen idx) ≤ 2 :=
    (Computability.bitLen_mono hbl2).trans (by decide)
  have hbn4 : Computability.bitLen h.natDegree ≤ 3 :=
    bitLen_le_of_lt_two_pow (by omega) (by omega : h.natDegree < 2 ^ 3)
  have hql := highQPowerProg_bitCost_quasiLinear_le (F := ZMod 2) hh hn idx
  rw [hcard, show Computability.bitLen 2 = 2 by decide] at hql
  have hsq : h.natDegree * (Computability.bitLen h.natDegree) ^ 2 ≤ h.natDegree * 9 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbn4 2)
  have h2 : Computability.bitLen idx * (Computability.bitLen (Computability.bitLen idx)) ^ 3 ≤
      16 := Nat.mul_le_mul hbl2 (Nat.pow_le_pow_left hbc2 3)
  nlinarith only [hql, hsq, hbl2, h2, hn]

private lemma frobIntervalProg_spec {h : (ZMod 2)[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree)
    (hn4 : h.natDegree ≤ 4) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    Associated (frobIntervalProg.eval (ZMod 2) (h, (a, b)))
      ((∏ i ∈ Finset.Icc a b, (X ^ (2 ^ i) - X : (ZMod 2)[X])) %ₘ h) ∧
    frobIntervalProg.bitCost (ZMod 2) Computability.quasiLinearMcCost (h, (a, b)) ≤
      h.natDegree * 500000 := by
  have hh_ne1 : h ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hn; omega
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hq2 : Computability.bitLen (Nat.card (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, hcard]; decide
  have hstep : ∀ (idx : ℕ) (acc : (ZMod 2)[X]), idx ≤ 2 → acc.natDegree ≤ h.natDegree →
      Computability.evalExpr (ZMod 2) (frobIntStep h (ULift.up idx, acc)) =
        (ULift.up (idx + 1), (acc * (X ^ (2 ^ idx) - X)) %ₘ h) ∧
      Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
          (frobIntStep h (ULift.up idx, acc)) ≤ h.natDegree * 220000 := by
    intro idx acc hidx hacc
    have hq_ev : highQPowerProg.eval (ZMod 2) (h, idx) = X ^ (2 ^ idx) %ₘ h := by
      simpa [hcard] using highQPowerProg_eval hh idx
    have hq_c := highQPowerProg_zmod2_le hh hn hn4 hidx
    have hev_p := evalExpr_prog highQPowerProg (R := ZMod 2) (β := (ZMod 2)[X]) (h, idx)
    have hbc_p := bitCostExpr_prog Computability.quasiLinearMcCost highQPowerProg
      (R := ZMod 2) (h, idx)
    change Computability.evalExpr (ZMod 2) (highQPowerProg.expr (h, ULift.up idx)) = _ at hev_p
    change Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
      (highQPowerProg.expr (h, ULift.up idx)) = _ at hbc_p
    have hmod_deg : (X ^ (2 ^ idx) %ₘ h).natDegree ≤ h.natDegree :=
      (natDegree_modByMonic_lt _ hh hh_ne1).le
    have hgi_eq : (acc * (X ^ (2 ^ idx) %ₘ h - X)) %ₘ h = (acc * (X ^ (2 ^ idx) - X)) %ₘ h :=
      modByMonic_eq_of_dvd_sub hh hn
        ⟨-(acc * (X ^ (2 ^ idx) /ₘ h)),
          by linear_combination acc * Polynomial.modByMonic_add_div (X ^ (2 ^ idx)) h⟩
    refine ⟨?_, ?_⟩
    · dsimp only [frobIntStep]
      rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
        evalExpr_letBind, evalExpr_pair, evalExpr_letBind, hev_p, hq_ev,
        evalExpr_letBind, evalExpr_polyX, evalExpr_letBind, evalExpr_polySub,
        evalExpr_letBind, evalExpr_polyMul, evalExpr_letBind, evalExpr_polyModByMonic,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natAdd,
        evalExpr_pair]
      change (ULift.up (idx + 1), (acc * (X ^ (2 ^ idx) %ₘ h - X)) %ₘ h) = _
      rw [hgi_eq]
    · dsimp only [frobIntStep]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind,
        hbc_p, hev_p, hq_ev,
        bitCostExpr_letBind, bitCostExpr_polyX, evalExpr_polyX,
        bitCostExpr_letBind, bitCostExpr_polySub, evalExpr_polySub,
        bitCostExpr_letBind, bitCostExpr_polyMul, evalExpr_polyMul,
        bitCostExpr_letBind, bitCostExpr_polyModByMonic, evalExpr_polyModByMonic,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
        bitCostExpr_pair, hq2, Computability.bitLen_one]
      dsimp only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      have hdeg_g : (X ^ (2 ^ idx) %ₘ h - X : (ZMod 2)[X]).natDegree ≤ h.natDegree + 1 :=
        (natDegree_sub_le _ _).trans (max_le (hmod_deg.trans (Nat.le_succ _)) (by simp))
      have hdeg_mul : (acc * (X ^ (2 ^ idx) %ₘ h - X)).natDegree ≤ 2 * h.natDegree + 1 :=
        natDegree_mul_le.trans (by omega)
      have hf1 : Computability.fastPolyOpCost (max (Computability.degSize acc)
          (Computability.degSize (X ^ (2 ^ idx) %ₘ h - X))) 2 ≤ h.natDegree * 1000 := by
        have hm : max (Computability.degSize acc)
            (Computability.degSize (X ^ (2 ^ idx) %ₘ h - X)) ≤ 6 := by
          rw [Computability.degSize_def, Computability.degSize_def]
          exact max_le (by omega) (by omega)
        exact (Computability.fastPolyOpCost_mono hm le_rfl).trans
          ((by decide : Computability.fastPolyOpCost 6 2 ≤ 1000).trans
            (Nat.le_mul_of_pos_left _ hn))
      have hf2 : Computability.fastPolyOpCost (max (Computability.degSize (acc *
          (X ^ (2 ^ idx) %ₘ h - X))) (Computability.degSize h)) 2 ≤ h.natDegree * 2000 := by
        have hm : max (Computability.degSize (acc * (X ^ (2 ^ idx) %ₘ h - X)))
            (Computability.degSize h) ≤ 10 := by
          rw [Computability.degSize_def, Computability.degSize_def]
          exact max_le (by omega) (by omega)
        exact (Computability.fastPolyOpCost_mono hm le_rfl).trans
          ((by decide : Computability.fastPolyOpCost 10 2 ≤ 2000).trans
            (Nat.le_mul_of_pos_left _ hn))
      have hds_g : max (Computability.degSize (X ^ (2 ^ idx) %ₘ h))
          (Computability.degSize (X : (ZMod 2)[X])) ≤ 6 := by
        rw [Computability.degSize_def, Computability.degSize_def]; exact max_le (by omega) (by simp)
      have hbl_idx : max (Computability.bitLen idx) 1 ≤ 2 := by
        rcases idx with _ | _ | idx
        · decide
        · decide
        · obtain rfl : idx = 0 := by omega
          decide
      omega
  have h1mod : (1 : (ZMod 2)[X]) %ₘ h = 1 :=
    (modByMonic_eq_self_iff hh).mpr (by
      rw [degree_one, degree_eq_natDegree hh.ne_zero]; exact_mod_cast hn)
  have hit := Computability.natIter_invariant_and_bitCost_le (ZMod 2)
    Computability.quasiLinearMcCost
    (s := .prod .nat .poly) (b - a + 1) (h.natDegree * 220000)
    (ULift.up a, (1 : (ZMod 2)[X])) (fun _ st ↦ frobIntStep h st)
    (fun j st ↦ st = (ULift.up (a + j), (∏ i ∈ Finset.Icc a (a + j - 1),
        (X ^ (2 ^ i) - X : (ZMod 2)[X])) %ₘ h))
    (by rw [Nat.add_zero, Finset.Icc_eq_empty_of_lt (Nat.sub_lt ha zero_lt_one),
          Finset.prod_empty, h1mod])
    (fun j hj acc hacc ↦ by
      subst hacc
      have h1 : a + j ≤ 2 := by omega
      have h2 : ((∏ i ∈ Finset.Icc a (a + j - 1), (X ^ (2 ^ i) - X : (ZMod 2)[X])) %ₘ h).natDegree
          ≤ h.natDegree :=
        (natDegree_modByMonic_lt _ hh hh_ne1).le
      obtain ⟨he, hc⟩ := hstep (a + j) _ h1 h2
      refine ⟨?_, hc⟩
      rw [he, show a + (j + 1) = a + j + 1 by omega]
      congr 1; rw [show a + j + 1 - 1 = a + j by omega]
      have hIcc : Finset.Icc a (a + j) = insert (a + j) (Finset.Icc a (a + j - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      set P_prev := ∏ i ∈ Finset.Icc a (a + j - 1), (X ^ (2 ^ i) - X : (ZMod 2)[X])
      have hmul_mod : (P_prev %ₘ h * (X ^ (2 ^ (a + j)) - X)) %ₘ h =
          (P_prev * (X ^ (2 ^ (a + j)) - X)) %ₘ h :=
        modByMonic_eq_of_dvd_sub hh hn
          ⟨-((P_prev /ₘ h) * (X ^ (2 ^ (a + j)) - X)),
            by linear_combination Polynomial.modByMonic_add_div P_prev h *
                 (X ^ (2 ^ (a + j)) - X)⟩
      rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm (X ^ (2 ^ (a + j)) - X) P_prev,
        hmul_mod])
  have hev : frobIntervalProg.eval (ZMod 2) (h, (a, b)) =
      (∏ i ∈ Finset.Icc a b, (X ^ (2 ^ i) - X : (ZMod 2)[X])) %ₘ h := by
    rw [algProg_eval_eq]
    change Computability.evalExpr (ZMod 2) (frobIntervalProg.expr (h, (ULift.up a, ULift.up b))) = _
    dsimp only [frobIntervalProg]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd, evalExpr_letBind,
      evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_natSub, evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natAdd,
      evalExpr_letBind, evalExpr_polyOne, evalExpr_letBind, evalExpr_pair,
      evalExpr_letBind, evalExpr_natIter]
    change (Computability.evalExpr (ZMod 2) (.natIter (ULift.up (b - a + 1)) (ULift.up a, 1)
      (fun _ st ↦ frobIntStep h st))).2 = _
    rw [hit.1, show a + (b - a + 1) - 1 = b by omega]
  refine ⟨hev ▸ Associated.refl _, ?_⟩
  rw [algProg_bitCost_eq]
  change Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
    (frobIntervalProg.expr (h, (ULift.up a, ULift.up b))) ≤ _
  dsimp only [frobIntervalProg]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_natSub, evalExpr_natSub,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
    bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind]
  dsimp only
  rw [hit.1, bitCostExpr_snd, hq2, Computability.bitLen_one]
  have hbl_ba : max (Computability.bitLen b) (Computability.bitLen a) ≤ 2 := by
    have hb2 : Computability.bitLen b ≤ 2 :=
      bitLen_le_of_lt_two_pow (by omega) (by omega : b < 2 ^ 2)
    have ha2 : Computability.bitLen a ≤ 2 := (Computability.bitLen_mono hab).trans hb2
    exact max_le hb2 ha2
  have hbl_ba1 : max (Computability.bitLen (b - a)) 1 ≤ 2 := by
    have h1 : Computability.bitLen (b - a) ≤ 2 := by
      rcases hba : b - a with _ | _ | k
      · decide
      · decide
      · omega
    exact max_le h1 (by decide)
  have hit2 : Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
      (.natIter (ULift.up (b - a + 1)) (ULift.up a, 1) (fun _ st ↦ frobIntStep h st)) ≤
      1 + 2 * (1 + h.natDegree * 220000) :=
    hit.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : b - a + 1 ≤ 2)) 1)
  omega

private lemma monicGcd_modByMonic_sub_X {h : (ZMod 2)[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree)
    (i : ℕ) :
    Computability.monicGcd h (X ^ (2 ^ i) %ₘ h - X) =
      Computability.monicGcd h (X ^ (2 ^ i) - X) := by
  have hdvd : ∀ a b : (ZMod 2)[X], (a - X) %ₘ h = (b - X) %ₘ h →
      ∀ d : (ZMod 2)[X], d ∣ h → (d ∣ a - X ↔ d ∣ b - X) := fun a b hab d hdh ↦ by
    have hrem : (a - X) %ₘ h = (b - X) %ₘ h := hab
    have hm1 : d ∣ (a - X) %ₘ h ↔ d ∣ a - X := by
      have hadd := Polynomial.modByMonic_add_div (a - X) h
      constructor
      · intro h1; rw [← hadd]; exact dvd_add h1 (hdh.mul_right _)
      · intro h1; rw [eq_sub_iff_add_eq.mpr hadd]; exact dvd_sub h1 (hdh.mul_right _)
    have hm2 : d ∣ (b - X) %ₘ h ↔ d ∣ b - X := by
      have hadd := Polynomial.modByMonic_add_div (b - X) h
      constructor
      · intro h1; rw [← hadd]; exact dvd_add h1 (hdh.mul_right _)
      · intro h1; rw [eq_sub_iff_add_eq.mpr hadd]; exact dvd_sub h1 (hdh.mul_right _)
    rw [← hm1, hrem, hm2]
  have hmod : ((X ^ (2 ^ i) %ₘ h - X : (ZMod 2)[X]) %ₘ h) = (X ^ (2 ^ i) - X) %ₘ h :=
    modByMonic_eq_of_dvd_sub hh hn
      ⟨-(X ^ (2 ^ i) /ₘ h), by linear_combination Polynomial.modByMonic_add_div (X ^ (2 ^ i)) h⟩
  refine Polynomial.eq_of_monic_of_associated (Computability.monic_monicGcd (Or.inl hh.ne_zero))
    (Computability.monic_monicGcd (Or.inl hh.ne_zero)) (associated_of_dvd_dvd ?_ ?_)
  · refine Computability.dvd_monicGcd (Computability.monicGcd_dvd_left _ _) ?_
    exact (hdvd _ _ hmod _ (Computability.monicGcd_dvd_left _ _)).mp
      (Computability.monicGcd_dvd_right _ _)
  · refine Computability.dvd_monicGcd (Computability.monicGcd_dvd_left _ _) ?_
    exact (hdvd _ _ hmod _ (Computability.monicGcd_dvd_left _ _)).mpr
      (Computability.monicGcd_dvd_right _ _)

private lemma frobLeafProg_spec {h : (ZMod 2)[X]} (hh : h.Monic) (hsq : Squarefree h)
    (hn : 1 ≤ h.natDegree) (hn4 : h.natDegree ≤ 4) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    frobLeafProg.eval (ZMod 2) (h, i) =
      distinctDegreeFactors (Computability.monicGcd h (X ^ (2 ^ i) - X)) ∧
    frobLeafProg.bitCost (ZMod 2) Computability.quasiLinearMcCost (h, i) ≤
      h.natDegree * 500000 := by
  have hh_ne1 : h ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hn; omega
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hq2 : Computability.bitLen (Nat.card (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, hcard]; decide
  set w := Computability.monicGcd h (X ^ (2 ^ i) - X : (ZMod 2)[X])
  have hw_mon : w.Monic := Computability.monic_monicGcd (Or.inl hh.ne_zero)
  have hw_dvd : w ∣ h := Computability.monicGcd_dvd_left _ _
  have hw_sq : Squarefree w := hsq.squarefree_of_dvd hw_dvd
  have hw_deg_le : w.natDegree ≤ h.natDegree := natDegree_le_of_dvd hw_dvd hh.ne_zero
  have hq_ev : highQPowerProg.eval (ZMod 2) (h, i) = X ^ (2 ^ i) %ₘ h := by
    simpa [hcard] using highQPowerProg_eval hh i
  have hq_c := highQPowerProg_zmod2_le hh hn hn4 hi2
  have hev_p := evalExpr_prog highQPowerProg (R := ZMod 2) (β := (ZMod 2)[X]) (h, i)
  have hbc_p := bitCostExpr_prog Computability.quasiLinearMcCost highQPowerProg
    (R := ZMod 2) (h, i)
  change Computability.evalExpr (ZMod 2) (highQPowerProg.expr (h, ULift.up i)) = _ at hev_p
  change Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
    (highQPowerProg.expr (h, ULift.up i)) = _ at hbc_p
  have hw_eq : Computability.monicGcd h (X ^ (2 ^ i) %ₘ h - X : (ZMod 2)[X]) = w :=
    monicGcd_modByMonic_sub_X hh hn i
  have hw_ddf_dvd : ∀ p : (ZMod 2)[X], Irreducible p → p ∣ w → p.natDegree ∣ i := fun p hp hpw ↦ by
    have hpg : p ∣ (X ^ (Fintype.card (ZMod 2) ^ i) - X : (ZMod 2)[X]) := by
      have h1 := hpw.trans (Computability.monicGcd_dvd_right h (X ^ (2 ^ i) - X))
      simpa [hcard] using h1
    exact (irreducible_dvd_X_pow_card_pow_sub_X_iff hp i).mp hpg
  have hm_mod : (X ^ (2 ^ i) %ₘ h - X : (ZMod 2)[X]).natDegree ≤ h.natDegree + 1 := by
    have h1 : (X ^ (2 ^ i) %ₘ h : (ZMod 2)[X]).natDegree ≤ h.natDegree :=
      (natDegree_modByMonic_lt _ hh hh_ne1).le
    exact (natDegree_sub_le _ _).trans (max_le (h1.trans (Nat.le_succ _)) (by simp))
  have hfc_gcd1 : Computability.fastPolyOpCost (max (Computability.degSize h)
      (Computability.degSize (X ^ (2 ^ i) %ₘ h - X))) 2 ≤ h.natDegree * 2000 := by
    have hm : max (Computability.degSize h) (Computability.degSize (X ^ (2 ^ i) %ₘ h - X)) ≤ 6 := by
      rw [Computability.degSize_def, Computability.degSize_def]; exact max_le (by omega) (by omega)
    exact (Computability.fastPolyOpCost_mono hm le_rfl).trans
      ((by decide : Computability.fastPolyOpCost 6 2 ≤ 2000).trans (Nat.le_mul_of_pos_left _ hn))
  have hds_g : max (Computability.degSize (X ^ (2 ^ i) %ₘ h))
      (Computability.degSize (X : (ZMod 2)[X])) ≤ 6 := by
    have h1 : (X ^ (2 ^ i) %ₘ h : (ZMod 2)[X]).natDegree ≤ h.natDegree :=
      (natDegree_modByMonic_lt _ hh hh_ne1).le
    rw [Computability.degSize_def, Computability.degSize_def]; exact max_le (by omega) (by simp)
  by_cases hdw0 : w.natDegree = 0
  · have hw1 : w = 1 := eq_one_of_monic_natDegree_zero hw_mon hdw0
    have hnil_ddf : distinctDegreeFactors w = [] := by simp [distinctDegreeFactors_def, hdw0]
    refine ⟨?_, ?_⟩
    · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
        (toSem_list_poly _).2]
      dsimp only [frobLeafProg]
      rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd, evalExpr_letBind,
        evalExpr_pair, evalExpr_letBind, show (Equiv.ulift.symm i : ULift ℕ) = ULift.up i from rfl,
        hev_p, hq_ev, evalExpr_letBind, evalExpr_polyX, evalExpr_letBind, evalExpr_polySub,
        evalExpr_letBind, evalExpr_polyMonicGcd]
      dsimp only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      rw [hw_eq, evalExpr_letBind, evalExpr_polyDeg,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
      simp [hdw0, hnil_ddf]
    · rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
        Prod.map_apply,
        Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
      dsimp only [frobLeafProg]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst, bitCostExpr_letBind, bitCostExpr_snd,
        evalExpr_snd, bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind,
        show (Equiv.ulift.symm i : ULift ℕ) = ULift.up i from rfl,
        hbc_p, hev_p, hq_ev, bitCostExpr_letBind, bitCostExpr_polyX, evalExpr_polyX,
        bitCostExpr_letBind, bitCostExpr_polySub, evalExpr_polySub,
        bitCostExpr_letBind, bitCostExpr_polyMonicGcd,
        evalExpr_polyMonicGcd]
      dsimp only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      rw [hw_eq, bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_letBind,
        bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
      simp only [hdw0, decide_true, ↓reduceIte,
        bitCostExpr_nil, hq2, Computability.bitLen_zero]
      have hw_ds : Computability.degSize w = 1 := by rw [Computability.degSize_def, hdw0]
      rw [hw_ds]
      omega
  · have hdw1 : 1 ≤ w.natDegree := by omega
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hdw1; omega
    have hq1_ev : highQPowerProg.eval (ZMod 2) (w, 1) = X ^ (2 ^ 1) %ₘ w := by
      simpa [hcard] using highQPowerProg_eval hw_mon 1
    have hq1_c := highQPowerProg_zmod2_le (idx := 1) hw_mon hdw1 (by omega) (by decide)
    have hev_w1 := evalExpr_prog highQPowerProg (R := ZMod 2) (β := (ZMod 2)[X]) (w, 1)
    have hbc_w1 := bitCostExpr_prog Computability.quasiLinearMcCost highQPowerProg
      (R := ZMod 2) (w, 1)
    change Computability.evalExpr (ZMod 2) (highQPowerProg.expr (w, ULift.up 1)) = _ at hev_w1
    change Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
      (highQPowerProg.expr (w, ULift.up 1)) = _ at hbc_w1
    set d1 := Computability.monicGcd w (X ^ (2 ^ 1) - X : (ZMod 2)[X])
    set d2 := w /ₘ d1
    have hd1_eq : Computability.monicGcd w (X ^ (2 ^ 1) %ₘ w - X : (ZMod 2)[X]) = d1 :=
      monicGcd_modByMonic_sub_X hw_mon hdw1 1
    have hd1_val : d1 = distinctDegreeFactor w 1 := by
      have hcomm : d1 = Computability.monicGcd (X ^ (2 ^ 1) - X) w :=
        eq_of_monic_of_squarefree_of_irreducible_dvd_iff
          (Computability.monic_monicGcd (Or.inl hw_mon.ne_zero))
          (Computability.monic_monicGcd (Or.inr hw_mon.ne_zero))
          (hw_sq.squarefree_of_dvd (Computability.monicGcd_dvd_left _ _))
          (hw_sq.squarefree_of_dvd (Computability.monicGcd_dvd_right _ _))
          fun p _ _ ↦ ⟨fun h ↦ Computability.dvd_monicGcd
              (h.trans (Computability.monicGcd_dvd_right _ _))
              (h.trans (Computability.monicGcd_dvd_left _ _)),
            fun h ↦ Computability.dvd_monicGcd
              (h.trans (Computability.monicGcd_dvd_right _ _))
              (h.trans (Computability.monicGcd_dvd_left _ _))⟩
      have hmg := monicGcd_X_pow_card_pow_sub_X hw_mon hw_sq 1
      rw [hcard, dvdDegFactor_eq_prod_divisors w le_rfl, Nat.divisors_one,
        Finset.prod_singleton] at hmg
      exact hcomm.trans hmg
    have hd1_mon : d1.Monic := Computability.monic_monicGcd (Or.inl hw_mon.ne_zero)
    have hd1_dvd : d1 ∣ w := Computability.monicGcd_dvd_left _ _
    have hd2_mul : d1 * d2 = w := by
      have := Polynomial.modByMonic_add_div w d1
      rw [Polynomial.modByMonic_eq_zero_iff_dvd hd1_mon |>.mpr hd1_dvd, zero_add] at this
      exact this
    have hd2_mon : d2.Monic := by
      rw [Polynomial.Monic]
      have hlc : (d1 * d2).leadingCoeff = 1 := hd2_mul.symm ▸ hw_mon.leadingCoeff
      rwa [Polynomial.leadingCoeff_mul, hd1_mon.leadingCoeff, one_mul] at hlc
    have hd2_sq : Squarefree d2 := hw_sq.squarefree_of_dvd (hd2_mul ▸ dvd_mul_left d2 d1)
    have hd2_deg : d1.natDegree + d2.natDegree = w.natDegree := by
      rw [← natDegree_mul hd1_mon.ne_zero hd2_mon.ne_zero, hd2_mul]
    have hd2_not1 : ∀ p : (ZMod 2)[X], Irreducible p → p ∣ d2 → p.natDegree ≠ 1 := fun p hp hpd ↦ by
      intro h1
      have hpw : p ∣ w := hpd.trans (hd2_mul ▸ dvd_mul_left d2 d1)
      have hpd1 : p ∣ d1 := by
        rw [hd1_val, irreducible_dvd_distinctDegreeFactor_iff hw_mon.ne_zero hp]; exact ⟨hpw, h1⟩
      have hsqp := hw_sq p (hd2_mul ▸ mul_dvd_mul hpd1 hpd)
      exact hp.not_isUnit hsqp
    have heval_list :
        (if i = 1 then (List.replicate w.natDegree (1 : (ZMod 2)[X])).set 0 d1
         else let l1 := (List.replicate w.natDegree (1 : (ZMod 2)[X])).set 0 d1
              if 1 < w.natDegree then l1.set 1 d2 else l1) = distinctDegreeFactors w := by
      refine (eq_distinctDegreeFactors_of_isDistinctDegreeFactorization hw_mon hw_sq ?_)
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · have hw_eq_d1 : d1 = w := by
          refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff hd1_mon hw_mon
            (hw_sq.squarefree_of_dvd hd1_dvd) hw_sq fun p _ hp ↦ ?_
          rw [hd1_val, irreducible_dvd_distinctDegreeFactor_iff hw_mon.ne_zero hp]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.dvd_one.mp (hw_ddf_dvd p hp h)⟩⟩
        have hd2_1 : d2 = 1 := by
          have : d1 * d2 = d1 * 1 := by rw [hd2_mul, hw_eq_d1, mul_one]
          exact mul_left_cancel₀ hd1_mon.ne_zero this
        simp only [↓reduceIte]
        rw [isDistinctDegreeFactorization_iff]
        refine ⟨by simp, fun j hj ↦ ?_, ?_⟩
        · simp only [List.length_set, List.length_replicate] at hj
          rcases j with _ | j
          · rw [List.getElem_set_self (by simp; omega), hw_eq_d1]
            exact ⟨hw_mon, fun p hp hpw ↦ Nat.dvd_one.mp (hw_ddf_dvd p hp hpw)⟩
          · rw [List.getElem_set_ne (by omega) (by simp; omega), List.getElem_replicate]
            exact ⟨monic_one, fun p hp hp1 ↦ (hp.not_isUnit (isUnit_of_dvd_one hp1)).elim⟩
        · have hset : (List.replicate w.natDegree (1 : (ZMod 2)[X])).set 0 d1 =
              d1 :: List.replicate (w.natDegree - 1) 1 := by
            rcases hdw_s : w.natDegree with _ | k
            · omega
            · simp [List.replicate_succ]
          rw [hset, List.prod_cons, List.prod_replicate, one_pow, mul_one, hw_eq_d1]
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have hd_irred_12 : ∀ p : (ZMod 2)[X], Irreducible p → p ∣ d2 → p.natDegree = 2 := by
          intro p hp hpd
          have hdiv := hw_ddf_dvd p hp (hpd.trans (hd2_mul ▸ dvd_mul_left d2 d1))
          have hne1 := hd2_not1 p hp hpd
          have hpos := hp.natDegree_pos
          rcases Nat.le_of_dvd (by decide) hdiv with hle
          omega
        by_cases hdw_lt : 1 < w.natDegree
        · simp only [hdw_lt, ↓reduceIte]
          rw [isDistinctDegreeFactorization_iff]
          refine ⟨by simp, fun j hj ↦ ?_, ?_⟩
          · simp only [List.length_set, List.length_replicate] at hj
            rcases j with _ | _ | j
            · rw [List.getElem_set_ne (by omega) (by simp; omega),
                List.getElem_set_self (by simp; omega)]
              refine ⟨hd1_mon, fun p hp hpd ↦ ?_⟩
              rw [hd1_val, irreducible_dvd_distinctDegreeFactor_iff hw_mon.ne_zero hp] at hpd
              exact hpd.2
            · rw [List.getElem_set_self (by simp; omega)]
              exact ⟨hd2_mon, hd_irred_12⟩
            · rw [List.getElem_set_ne (by omega) (by simp; omega),
                List.getElem_set_ne (by omega) (by simp; omega), List.getElem_replicate]
              exact ⟨monic_one, fun p hp hp1 ↦ (hp.not_isUnit (isUnit_of_dvd_one hp1)).elim⟩
          · obtain ⟨k, hk⟩ : ∃ k, w.natDegree = k + 2 := ⟨w.natDegree - 2, by omega⟩
            rw [hk, List.replicate_succ, List.replicate_succ, List.set_cons_zero,
              List.set_cons_succ, List.set_cons_zero, List.prod_cons, List.prod_cons,
              List.prod_replicate, one_pow, mul_one, hd2_mul]
        · have hdw_eq1 : w.natDegree = 1 := by omega
          have hd2_1 : d2 = 1 := by
            by_contra hne
            obtain ⟨p, hp_irr, hp_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_ne_zero
              (by intro hd0; exact hne (eq_one_of_monic_natDegree_zero hd2_mon hd0))
            have h2 := hd_irred_12 p hp_irr hp_dvd
            have hle := natDegree_le_of_dvd hp_dvd hd2_mon.ne_zero
            omega
          have hd1_eq_w : d1 = w := by simpa [hd2_1] using hd2_mul
          simp only [hdw_lt, ↓reduceIte]
          simp only [hdw_eq1, List.replicate_one, List.set_cons_zero]
          rw [isDistinctDegreeFactorization_iff]
          refine ⟨by simp [hdw_eq1], fun j hj ↦ ?_, by simp [hd1_eq_w]⟩
          simp only [List.length_singleton] at hj
          obtain rfl : j = 0 := by omega
          simp only [List.getElem_cons_zero]
          refine ⟨hd1_mon, fun p hp hpd ↦ ?_⟩
          rw [hd1_val, irreducible_dvd_distinctDegreeFactor_iff hw_mon.ne_zero hp] at hpd
          exact hpd.2
    refine ⟨?_, ?_⟩
    · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
        Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat,
        (toSem_list_poly _).2]
      dsimp only [frobLeafProg]
      rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd, evalExpr_letBind,
        evalExpr_pair, evalExpr_letBind, show (Equiv.ulift.symm i : ULift ℕ) = ULift.up i from rfl,
        hev_p, hq_ev, evalExpr_letBind, evalExpr_polyX, evalExpr_letBind, evalExpr_polySub,
        evalExpr_letBind, evalExpr_polyMonicGcd]
      dsimp only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      rw [hw_eq, evalExpr_letBind, evalExpr_polyDeg,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
      dsimp -zeta only
      simp only [show decide (w.natDegree = 0) = false by simp [hdw0], Bool.false_eq_true,
        ↓reduceIte]
      rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_pair,
        evalExpr_letBind, hev_w1, hq1_ev, evalExpr_letBind, evalExpr_polySub,
        evalExpr_letBind, evalExpr_polyMonicGcd]
      dsimp only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      rw [hd1_eq, evalExpr_letBind, evalExpr_polyDivByMonic,
        show w /ₘ d1 = d2 from rfl, evalExpr_letBind, evalExpr_polyOne,
        evalExpr_letBind, evalExpr_listReplicate, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
      dsimp -zeta only
      by_cases hi_eq : i = 1
      · simp only [hi_eq, decide_true, ↓reduceIte, evalExpr_listSet]
        simpa [hi_eq] using heval_list
      · simp only [hi_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
          evalExpr_letBind, evalExpr_listSet, evalExpr_natLt, evalExpr_ite]
        by_cases hdw_lt : 1 < w.natDegree
        · simp only [hdw_lt, decide_true, ↓reduceIte]
          simpa [hi_eq, hdw_lt] using heval_list
        · simp only [hdw_lt, decide_false, Bool.false_eq_true, ↓reduceIte,
            evalExpr_var]
          simpa [hi_eq, hdw_lt] using heval_list
    · rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply,
        Prod.map_apply,
        Computability.AlgType.toSem_poly, Equiv.refl_apply, Computability.AlgType.toSem_nat]
      dsimp only [frobLeafProg]
      rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst, bitCostExpr_letBind, bitCostExpr_snd,
        evalExpr_snd, bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind,
        show (Equiv.ulift.symm i : ULift ℕ) = ULift.up i from rfl,
        hbc_p, hev_p, hq_ev, bitCostExpr_letBind, bitCostExpr_polyX, evalExpr_polyX,
        bitCostExpr_letBind, bitCostExpr_polySub, evalExpr_polySub,
        bitCostExpr_letBind, bitCostExpr_polyMonicGcd,
        evalExpr_polyMonicGcd]
      dsimp only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      rw [hw_eq, bitCostExpr_letBind, bitCostExpr_polyDeg, evalExpr_polyDeg,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_letBind,
        bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
      dsimp -zeta only
      simp only [show decide (w.natDegree = 0) = false by simp [hdw0], Bool.false_eq_true,
        ↓reduceIte]
      rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_letBind,
        bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind, hbc_w1, hev_w1, hq1_ev,
        bitCostExpr_letBind, bitCostExpr_polySub, evalExpr_polySub,
        bitCostExpr_letBind, bitCostExpr_polyMonicGcd, evalExpr_polyMonicGcd]
      dsimp only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      rw [hd1_eq, bitCostExpr_letBind, bitCostExpr_polyDivByMonic, evalExpr_polyDivByMonic,
        show w /ₘ d1 = d2 from rfl, bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
        bitCostExpr_letBind, bitCostExpr_listReplicate, evalExpr_listReplicate,
        bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq,
        bitCostExpr_ite, ULift.down_up, hq2, Computability.bitLen_zero,
        Computability.bitLen_one]
      dsimp -zeta only [Computability.AlgType.toSem_poly, Equiv.refl_apply]
      have hm_w1 : (X ^ (2 ^ 1) %ₘ w - X : (ZMod 2)[X]).natDegree ≤ h.natDegree + 1 := by
        have h1 : (X ^ (2 ^ 1) %ₘ w : (ZMod 2)[X]).natDegree ≤ w.natDegree :=
          (natDegree_modByMonic_lt _ hw_mon hw_ne1).le
        exact (natDegree_sub_le _ _).trans (max_le (h1.trans (by omega)) (by simp))
      have hd1_deg : d1.natDegree ≤ h.natDegree :=
        (natDegree_le_of_dvd hd1_dvd hw_mon.ne_zero).trans hw_deg_le
      have hfc_w1 : Computability.fastPolyOpCost (max (Computability.degSize w)
          (Computability.degSize (X ^ (2 ^ 1) %ₘ w - X))) 2 ≤ h.natDegree * 2000 := by
        have hm : max (Computability.degSize w) (Computability.degSize (X ^ (2 ^ 1) %ₘ w - X)) ≤
            6 := by
          rw [Computability.degSize_def, Computability.degSize_def]
          exact max_le (by omega) (by omega)
        exact (Computability.fastPolyOpCost_mono hm le_rfl).trans
          ((by decide : Computability.fastPolyOpCost 6 2 ≤ 2000).trans
            (Nat.le_mul_of_pos_left _ hn))
      have hfc_div : Computability.fastPolyOpCost (max (Computability.degSize w)
          (Computability.degSize d1)) 2 ≤ h.natDegree * 2000 := by
        have hm : max (Computability.degSize w) (Computability.degSize d1) ≤ 6 := by
          rw [Computability.degSize_def, Computability.degSize_def]
          exact max_le (by omega) (by omega)
        exact (Computability.fastPolyOpCost_mono hm le_rfl).trans
          ((by decide : Computability.fastPolyOpCost 6 2 ≤ 2000).trans
            (Nat.le_mul_of_pos_left _ hn))
      have hds_w1 : max (Computability.degSize (X ^ (2 ^ 1) %ₘ w))
          (Computability.degSize (X : (ZMod 2)[X])) ≤ 6 := by
        have h1 : (X ^ (2 ^ 1) %ₘ w : (ZMod 2)[X]).natDegree ≤ w.natDegree :=
          (natDegree_modByMonic_lt _ hw_mon hw_ne1).le
        rw [Computability.degSize_def, Computability.degSize_def]; exact max_le (by omega) (by simp)
      have hbw4 : max (Computability.bitLen w.natDegree) 1 ≤ 3 :=
        max_le (bitLen_le_of_lt_two_pow (by omega) (by omega : w.natDegree < 2 ^ 3)) (by decide)
      have hbi2 : max (Computability.bitLen i) 1 ≤ 2 := by
        have h1 : Computability.bitLen i ≤ 2 :=
          bitLen_le_of_lt_two_pow (by omega) (by omega : i < 2 ^ 2)
        exact max_le h1 (by decide)
      have htail : (if (decide (i = 1)) = true then
            Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
              (.listSet (a := .poly) (List.replicate w.natDegree (1 : (ZMod 2)[X]))
                (ULift.up 0) d1)
          else Computability.bitCostExpr (ZMod 2) Computability.quasiLinearMcCost
            (.letBind (.listSet (a := .poly) (List.replicate w.natDegree (1 : (ZMod 2)[X]))
              (ULift.up 0) d1) fun l1 ↦
             .letBind (.natLt (ULift.up 1) (ULift.up w.natDegree)) fun lt1dw ↦
             .ite lt1dw (.listSet (a := .poly) l1 (ULift.up 1) d2) (.var l1))) ≤ 20 := by
        split_ifs
        · simp
        · rw [bitCostExpr_letBind, bitCostExpr_listSet, evalExpr_listSet,
            bitCostExpr_letBind, bitCostExpr_natLt, evalExpr_natLt, bitCostExpr_ite]
          dsimp -zeta only
          simp only [bitCostExpr_listSet, bitCostExpr_var, Computability.bitLen_one]
          have h1w : max 1 (Computability.bitLen w.natDegree) ≤ 3 :=
            max_le (by decide)
              (bitLen_le_of_lt_two_pow (by omega) (by omega : w.natDegree < 2 ^ 3))
          split_ifs <;> omega
      have hq1_h : highQPowerProg.bitCost (ZMod 2) Computability.quasiLinearMcCost (w, 1) ≤
          h.natDegree * 210000 :=
        hq1_c.trans (Nat.mul_le_mul_right _ hw_deg_le)
      have hdw_ds : Computability.degSize w = w.natDegree + 1 := rfl
      rw [hdw_ds] at hfc_w1 hfc_div ⊢
      linarith only [hn, hw_deg_le, hq_c, hq1_h, hds_g, hds_w1, hfc_gcd1, hfc_w1, hfc_div,
        hbw4, hbi2, htail]

/-- Non-vacuity witness for `recurSplitProg` on `zmod2WitnessPoly : (ZMod 2)[X]` (degree `4`) using
`g i = X ^ (2 ^ i) - X` (`1 ≤ i ≤ 2`). -/
theorem zmod2_recursive_splitting_witness :
    ∃ (intervalProg : Computability.AlgProg.{0} (.prod .poly (.prod .nat .nat)) .poly)
      (leafProg : Computability.RandAlgProg.{0} (.prod .poly .nat) (.list .poly)),
      (recurSplitProg intervalProg leafProg).succeedsWithProb (ZMod 2) (zmod2WitnessPoly, 2)
        (fun out ↦ IsDistinctDegreeFactorization zmod2WitnessPoly out ∧
          out = [X ^ 2 + X, X ^ 2 + X + 1, 1, 1]) (3 / 4) ∧
      ∀ coins : Fin ((recurSplitProg intervalProg leafProg).numCoins.eval (ZMod 2)
          (zmod2WitnessPoly, 2)) → Bool,
        (recurSplitProg intervalProg leafProg).bitCostWithCoins (ZMod 2)
          Computability.quasiLinearMcCost (zmod2WitnessPoly, 2) coins ≤ 10 ^ 16 := by
  classical
  obtain ⟨hmon, hsq, hdeg, hddf, _, _, _⟩ := zmod2WitnessPoly_ddf_and_gcd
  have h11 : (1 + 1 : (ZMod 2)[X]) = 0 := by
    rw [← C_1, ← map_add, show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
  have hdvd : zmod2WitnessPoly ∣ ∏ i ∈ Finset.Icc 1 2, (X ^ (2 ^ i) - X : (ZMod 2)[X]) := by
    have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [h12, Finset.prod_pair (by decide), zmod2WitnessPoly_def, mul_assoc]
    have h1dvd : (X * (X + 1) : (ZMod 2)[X]) ∣ X ^ (2 ^ 1) - X := by
      refine ⟨1, ?_⟩
      change (X ^ 2 - X : (ZMod 2)[X]) = (X * (X + 1)) * 1
      linear_combination -X * h11
    have h2dvd : ((X + 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]) ∣ X ^ (2 ^ 2) - X := by
      refine ⟨X, ?_⟩
      change (X ^ 4 - X : (ZMod 2)[X]) = ((X + 1) * (X ^ 2 + X + 1)) * X
      linear_combination -(X ^ 3 + X ^ 2 + X) * h11
    exact dvd_trans (by rw [mul_assoc]) (mul_dvd_mul h1dvd ((dvd_mul_left _ _).trans h2dvd))
  have hres := recursive_splitting_ddf_det Computability.quasiLinearMcCost
    (fun i ↦ (X ^ (2 ^ i) - X : (ZMod 2)[X])) frobIntervalProg frobLeafProg
    (k := 2) (B := 500000)
    (by decide) (by omega) hmon hsq (by omega) hdvd
    (fun h hm _ hd1 hdn a b ha hab hbk ↦ frobIntervalProg_spec hm hd1 (by omega) ha hab hbk |>.1)
    (fun h hm _ hd1 hdn a b ha hab hbk ↦ frobIntervalProg_spec hm hd1 (by omega) ha hab hbk |>.2)
    (fun h hm hsq' hd1 hdn i hi1 hi2 ↦ frobLeafProg_spec hm hsq' hd1 (by omega) hi1 hi2 |>.1)
    (fun h hm hsq' hd1 hdn i hi1 hi2 ↦ frobLeafProg_spec hm hsq' hd1 (by omega) hi1 hi2 |>.2)
  refine ⟨frobIntervalProg, frobLeafProg.toRand, ?_, fun coins ↦ ?_⟩
  · simpa [hddf] using hres.1
  · refine (hres.2 coins).trans ?_
    rw [hdeg, ZMod.card 2, show Computability.bitLen 4 = 3 by decide,
      show Computability.bitLen 2 = 2 by decide]
    decide

end Papers.arxiv_2511_10851
