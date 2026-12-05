module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.ComplexityAndApproximation

import Papers.arxiv_2502_15982.BipartiteAlgorithm
import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inapproximability and Sparse/Dense NP-Hardness (`arXiv:2502.15982`, Section 4.2)

Formalizes the inapproximability and restricted-regime hardness theorems of Section 4.2 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Theorem 4.4 (`th:add`): NP-hardness of additively approximating `h(G)` within `O(n^(1 - ε))`
  (`theorem44_additive_approx_upper` and `theorem44_additive_approx_abs`);
- Theorem 4.5 (dense regime, `n - h(G) = O(n^ε)`): NP-hardness of `simpleHuntingLanguage`
  restricted to `n - h(G) ≤ c * n^ε` (`theorem45_dense_isNPHard`) and polynomial-time collapse
  from an exact algorithm on that class (`theorem45_dense_exact_alg`);
- Theorem 4.5 (sparse regime, `h(G) = O(n^ε)`): NP-hardness of both `bipartiteHuntingLanguage`
  and `simpleHuntingLanguage` restricted to `h(G) ≤ c * n^ε`
  (`theorem45_sparse_bipartite_isNPHard`, `theorem45_sparse_simple_isNPHard`), and collapse from
  a bipartite exact algorithm on that class (`theorem45_sparse_exact_alg`).
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section CommonHelpers

private lemma fg2_G : ComputableInPolyTime
    (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
    SimpleGraph.encodeFinGraph (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1) :=
  (pfst (ea := encodeProdList SimpleGraph.encodeFinGraph unaryUnit) (eb := unaryUnit)).comp
    (pfst (ea := SimpleGraph.encodeFinGraph) (eb := unaryUnit))

private lemma fg2_u : ComputableInPolyTime
    (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
    unaryUnit (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd

private lemma fg2_v : ComputableInPolyTime
    (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
    unaryUnit (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) := psnd

private lemma polyTime_finGraph_of_adj {n : SimpleGraph.FinGraph → ℕ}
    (hn : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit n)
    {adj : (SimpleGraph.FinGraph × ℕ) × ℕ → Bool}
    (hadj : ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
      encodeBool adj)
    {F : SimpleGraph.FinGraph → SimpleGraph.FinGraph} (hF1 : ∀ G, (F G).1 = n G)
    (hF2 : ∀ G (u v : Fin (F G).1),
      (let _ := Classical.propDecidable ((F G).2.Adj u v)
       decide ((F G).2.Adj u v)) = adj ((G, u.1), v.1)) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph F := by
  refine polyTime_finGraph hn hadj fun G ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def, ← hF1 G]
  exact flatMap_finRange_eq_range _ _ _ fun u ↦ map_finRange_eq_range _ _ _ fun v ↦ hF2 G u v

private lemma inst_fst :
    ComputableInPolyTime encodeSimpleHunting SimpleGraph.encodeFinGraph Prod.fst :=
  polyTime_comp_encode encodeSimpleHunting_def pfst

private lemma inst_snd : ComputableInPolyTime encodeSimpleHunting unaryUnit Prod.snd :=
  polyTime_comp_encode encodeSimpleHunting_def psnd

private lemma computableInPolyTime_scaleFn (C₀ d : ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun G : SimpleGraph.FinGraph ↦ C₀ * (max G.1 1) ^ d) :=
  (pmul (pconst C₀) ((ComputableInPolyTime.ite (peq polyTime_finGraph_n (pconst 0)) (pconst 1)
    polyTime_finGraph_n).comp (polyTime_pow_const d))).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]; cases G.1 <;> simp

private lemma exists_poly_scale_params (N₀ minC : ℕ) {ε c target : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (ht : 0 < target) :
    ∃ C₀ d : ℕ, minC ≤ C₀ ∧ N₀ ≤ C₀ ∧ target < c * (C₀ : ℝ) ^ ε ∧ 1 ≤ (d : ℝ) * ε := by
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (max (max (minC : ℝ) N₀) ((target / c) ^ (1 / ε)))
  have hmin : minC ≤ C₀ := by
    exact_mod_cast (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC₀).le
  have hN₀ : N₀ ≤ C₀ := by
    exact_mod_cast (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC₀).le
  have hlt := Real.rpow_lt_rpow (by positivity) (lt_of_le_of_lt (le_max_right _ _) hC₀) hε
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one,
    div_lt_iff₀ hc, mul_comm] at hlt
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
  exact ⟨C₀, d, hmin, hN₀, hlt, ((div_lt_iff₀ hε).mp hd).le⟩

private def finAddEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun | .inl i => ⟨i.1, by omega⟩ | .inr j => ⟨a + j.1, by omega⟩
  invFun x := if h : x.1 < a then .inl ⟨x.1, h⟩ else .inr ⟨x.1 - a, by omega⟩
  left_inv x := by rcases x with i | j <;> [simp [i.2]; simp [show ¬ a + j.1 < a by omega]]
  right_inv x := by dsimp; split_ifs <;> first | rfl | exact Fin.ext (by dsimp; omega)

end CommonHelpers

section Theorem44

private def finProdEquiv (n p : ℕ) : Fin n × Fin p ≃ Fin (n * p) where
  toFun x := ⟨x.1.1 * p + x.2.1, by nlinarith [x.1.2, x.2.2]⟩
  invFun y :=
    if hp : p = 0 then False.elim (by have := y.2; simp [hp] at this)
    else (⟨y.1 / p, Nat.div_lt_of_lt_mul (mul_comm n p ▸ y.2)⟩,
      ⟨y.1 % p, Nat.mod_lt y.1 (Nat.pos_of_ne_zero hp)⟩)
  left_inv x := by
    have hp : p ≠ 0 := fun h ↦ by subst h; exact Fin.elim0 x.2
    dsimp; rw [dite_eq_right hp]; ext <;> dsimp
    · rw [add_comm, mul_comm x.1.1 p, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hp),
        Nat.div_eq_of_lt x.2.2, zero_add]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.2.2]
  right_inv y := by
    by_cases hp : p = 0
    · have := y.2; simp [hp] at this
    · dsimp; rw [dite_eq_right hp]; apply Fin.ext; dsimp; rw [mul_comm, Nat.div_add_mod]

private def simpleCliqueLiftFin (G : SimpleGraph.FinGraph) (p : ℕ) : SimpleGraph.FinGraph :=
  ⟨G.1 * p, (simpleCliqueLift G.2 p).comap (finProdEquiv G.1 p).symm⟩

private def simpleCliqueLiftFin_iso (G : SimpleGraph.FinGraph) (p : ℕ) :
    (simpleCliqueLiftFin G p).2.toDigraph.Iso (simpleCliqueLift G.2 p).toDigraph :=
  { toEquiv := (finProdEquiv G.1 p).symm, map_rel_iff' := Iff.rfl }

private lemma huntingNumber_simpleCliqueLiftFin (G : SimpleGraph.FinGraph) (p : ℕ) :
    huntingNumber (simpleCliqueLiftFin G p).2.toDigraph = p * huntingNumber G.2.toDigraph :=
  (huntingNumber_congr_iso (simpleCliqueLiftFin_iso G p)).symm.trans
    (huntingNumber_simpleCliqueLift G.2 p)

private lemma isBipartite_simpleCliqueLiftFin {G : SimpleGraph.FinGraph} (hG : G.2.IsBipartite)
    (p : ℕ) : (simpleCliqueLiftFin G p).2.IsBipartite := by
  obtain ⟨s, t, hst⟩ := (isBipartite_simpleCliqueLift hG p).exists_isBipartiteWith
  refine SimpleGraph.IsBipartiteWith.isBipartite
    (s := (finProdEquiv G.1 p).symm ⁻¹' s) (t := (finProdEquiv G.1 p).symm ⁻¹' t)
    ⟨Set.disjoint_left.mpr fun _ hxs hxt ↦ Set.disjoint_left.mp hst.disjoint hxs hxt,
     fun {_ _} h ↦ hst.mem_of_adj h⟩

private lemma simpleCliqueLiftFin_adj_bit (G : SimpleGraph.FinGraph) {p : ℕ} (hp : 1 ≤ p)
    (u v : Fin (G.1 * p)) :
    (let _ := Classical.propDecidable ((simpleCliqueLiftFin G p).2.Adj u v)
     decide ((simpleCliqueLiftFin G p).2.Adj u v)) =
      (SimpleGraph.encodeFinGraph G).getD ((u.1 / p) * G.1 + (v.1 / p)) false := by
  classical
  apply Bool.eq_iff_iff.mpr
  have hu : u.1 / p < G.1 := Nat.div_lt_of_lt_mul (mul_comm G.1 p ▸ u.2)
  have hv : v.1 / p < G.1 := Nat.div_lt_of_lt_mul (mul_comm G.1 p ▸ v.2)
  rw [encodeFinGraph_getD_entry G ⟨u.1 / p, hu⟩ ⟨v.1 / p, hv⟩]
  simp only [decide_eq_true_eq]; dsimp only [simpleCliqueLiftFin]; rw [SimpleGraph.comap_adj]
  dsimp only [finProdEquiv, Equiv.coe_fn_symm_mk]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), simpleCliqueLift_adj]

private lemma computableInPolyTime_simpleCliqueLiftFin {p : SimpleGraph.FinGraph → ℕ}
    (hp : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit p)
    (hp1 : ∀ G, 1 ≤ p G) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (fun G ↦ simpleCliqueLiftFin G (p G)) :=
  polyTime_finGraph_of_adj (pmul polyTime_finGraph_n hp)
    (pgetD (fg2_G.comp polyTime_finGraph_bits)
      (padd (pmul (pdiv fg2_u (fg2_G.comp hp)) (fg2_G.comp polyTime_finGraph_n))
        (pdiv fg2_v (fg2_G.comp hp))))
    (fun _ ↦ rfl) fun G u v ↦ simpleCliqueLiftFin_adj_bit G (hp1 G) u v

private lemma inP_collapse_of_bipartiteInP
    (hP : InP encodeSimpleHunting bipartiteHuntingLanguage) :
    {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
      {S : Set ThreeSATInstance | InNP encodeThreeSAT S} :=
  inP_threeSATLanguage_iff_eq.mp
    (InP.of_manyOneReducible polyTimeManyOneReducible_threeSAT_bipartiteHunting hP)

private lemma lift_error_lt_half_p {n C₀ d : ℕ} {ε c : ℝ} (hn : 1 ≤ n) (hC1 : 1 ≤ C₀)
    (hε : 0 < ε) (hC₀ : 2 * max c 1 < (C₀ : ℝ) ^ ε) (hd : 1 ≤ (d : ℝ) * ε) :
    let p := C₀ * n ^ d
    c * ((n * p : ℕ) : ℝ) ^ (1 - ε) < (p : ℝ) / 2 := by
  intro p
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hC_pos : (0 : ℝ) < C₀ := by exact_mod_cast hC1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.mul_pos hC1 (Nat.pow_pos hn)
  have h1 : c * ((n * p : ℕ) : ℝ) ^ (1 - ε) ≤
      max c 1 * ((n : ℝ) ^ (1 - ε) * (p : ℝ) ^ (1 - ε)) := by
    push_cast [p]; rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_max_left c 1) (by positivity)
  have h2 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ ((d : ℝ) * ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hmul : max c 1 * (n : ℝ) ^ (1 - ε) < ((C₀ : ℝ) ^ ε / 2) * (n : ℝ) ^ ((d : ℝ) * ε) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith : max c 1 < (C₀ : ℝ) ^ ε / 2) (by positivity))
  have h3 := mul_lt_mul_of_pos_right hmul (by positivity : 0 < (p : ℝ) ^ (1 - ε))
  have h4 : ((C₀ : ℝ) ^ ε / 2) * (n : ℝ) ^ ((d : ℝ) * ε) * (p : ℝ) ^ (1 - ε) = (p : ℝ) / 2 := by
    have hp_rpow : (C₀ : ℝ) ^ ε * (n : ℝ) ^ ((d : ℝ) * ε) = (p : ℝ) ^ ε := by
      dsimp only [p]; push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) d,
        ← Real.rpow_mul (by positivity)]
    calc ((C₀ : ℝ) ^ ε / 2) * (n : ℝ) ^ ((d : ℝ) * ε) * (p : ℝ) ^ (1 - ε)
        = (p : ℝ) ^ ε * (p : ℝ) ^ (1 - ε) / 2 := by rw [← hp_rpow]; ring
      _ = (p : ℝ) / 2 := by rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]
  linarith [h1, h3, h4]

private lemma theorem44_lift_bounds (N₀ : ℕ) {ε c : ℝ} (hε : 0 < ε) :
    ∃ C₀ d : ℕ, 1 ≤ C₀ ∧
      (∀ G : SimpleGraph.FinGraph, 1 ≤ G.1 →
        N₀ ≤ (simpleCliqueLiftFin G (C₀ * (max G.1 1) ^ d)).1 ∧
        c * ((simpleCliqueLiftFin G (C₀ * (max G.1 1) ^ d)).1 : ℝ) ^ (1 - ε) <
          ((C₀ * (max G.1 1) ^ d : ℕ) : ℝ) / 2) := by
  obtain ⟨C₀, d, hC1, hN₀, hCpow, hd⟩ :=
    exists_poly_scale_params N₀ 1 hε zero_lt_one (by positivity : 0 < 2 * max c 1)
  rw [one_mul] at hCpow
  refine ⟨C₀, d, hC1, fun G hG1 ↦ ⟨?_, ?_⟩⟩
  · change N₀ ≤ G.1 * (C₀ * (max G.1 1) ^ d)
    exact (hN₀.trans (Nat.le_mul_of_pos_right C₀ (Nat.pow_pos (by omega)))).trans
      (Nat.le_mul_of_pos_left _ hG1)
  · have hp_eq : C₀ * (max G.1 1) ^ d = C₀ * G.1 ^ d := by simp [max_eq_left hG1]
    have herr := lift_error_lt_half_p hG1 hC1 hε hCpow hd
    dsimp only at herr; rw [← hp_eq] at herr; simpa [simpleCliqueLiftFin] using herr

private lemma inP_bipartite_of_exact_alg {exactAlg : SimpleGraph.FinGraph → ℕ}
    (halg : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit exactAlg)
    (heq : ∀ G : SimpleGraph.FinGraph, G.2.IsBipartite →
      exactAlg G = huntingNumber G.2.toDigraph) :
    InP encodeSimpleHunting bipartiteHuntingLanguage ∧
      {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S} := by
  obtain ⟨dbip, hdbip_iff, hdbipP⟩ := inP_iff.mp inP_isBipartite
  let d : SimpleHuntingInstance → Bool := fun I ↦ dbip I.1 && decide (exactAlg I.1 ≤ I.2)
  have hdP : ComputableInPolyTime encodeSimpleHunting encodeBool d :=
    (inst_fst.comp hdbipP).and ((inst_fst.comp halg).prodMk inst_snd |>.comp
      computableInPolyTime_le_unary)
  have hP : InP encodeSimpleHunting bipartiteHuntingLanguage := by
    refine inP_iff.mpr ⟨d, fun I ↦ ?_, hdP⟩
    rw [mem_bipartiteHuntingLanguage_iff]
    simp only [d, Bool.and_eq_true, decide_eq_true_eq, ← hdbip_iff I.1, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hb, hle⟩ ↦ ⟨hb, (heq I.1 hb).symm ▸ hle⟩,
      fun ⟨hb, hle⟩ ↦ ⟨hb, (heq I.1 hb) ▸ hle⟩⟩
  exact ⟨hP, inP_collapse_of_bipartiteInP hP⟩

private lemma huntingNumber_of_n_eq_zero {G : SimpleGraph.FinGraph} (hG0 : G.1 = 0) :
    huntingNumber G.2.toDigraph = 0 := by
  have hle := huntingNumber_le_card G.2.toDigraph; rw [Nat.card_fin] at hle; omega

/-- **Theorem 4.4 (`th:add`, one-sided upper bound)**: no polynomial-time algorithm can approximate
`h(G)` on bipartite (or general) simple graphs within `O(n^(1 - ε))` additive upper error unless
`bipartiteHuntingLanguage ∈ P` and `P = NP` on 3-SAT. -/
theorem theorem44_additive_approx_upper {ε : ℝ} (hε : 0 < ε)
    {alg : SimpleGraph.FinGraph → ℕ}
    (halg : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit alg)
    (hbound : ∃ (N₀ : ℕ) (c : ℝ), ∀ G : SimpleGraph.FinGraph, G.2.IsBipartite → N₀ ≤ G.1 →
      huntingNumber G.2.toDigraph ≤ alg G ∧
        (alg G : ℝ) ≤ huntingNumber G.2.toDigraph + c * (G.1 : ℝ) ^ (1 - ε)) :
    InP encodeSimpleHunting bipartiteHuntingLanguage ∧
      {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S} := by
  obtain ⟨N₀, c, hc⟩ := hbound
  obtain ⟨C₀, d, hC1, herr⟩ := theorem44_lift_bounds N₀ hε (c := c)
  let pFn : SimpleGraph.FinGraph → ℕ := fun G ↦ C₀ * (max G.1 1) ^ d
  have hpP := computableInPolyTime_scaleFn C₀ d
  have hp1 : ∀ G, 1 ≤ pFn G := fun G ↦ Nat.mul_pos hC1 (Nat.pow_pos (by omega))
  have hliftP := computableInPolyTime_simpleCliqueLiftFin hpP hp1
  let exactAlg : SimpleGraph.FinGraph → ℕ :=
    fun G ↦ if G.1 = 0 then 0 else alg (simpleCliqueLiftFin G (pFn G)) / pFn G
  have hexactP : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit exactAlg :=
    (ComputableInPolyTime.ite (peq polyTime_finGraph_n (pconst 0)) (pconst 0)
      (pdiv (hliftP.comp halg) hpP)).of_eq fun G ↦ by
      by_cases hG : G.1 = 0 <;> simp [exactAlg, pFn, hG]
  refine inP_bipartite_of_exact_alg hexactP fun G hGbip ↦ ?_
  by_cases hG0 : G.1 = 0
  · simp [exactAlg, hG0, huntingNumber_of_n_eq_zero hG0]
  · have hG1 : 1 ≤ G.1 := Nat.pos_of_ne_zero hG0
    simp only [exactAlg, hG0, ↓reduceIte]
    obtain ⟨hN_ge, herrG⟩ := herr G hG1
    obtain ⟨hlb, hub⟩ := hc (simpleCliqueLiftFin G (pFn G))
      (isBipartite_simpleCliqueLiftFin hGbip (pFn G)) hN_ge
    rw [huntingNumber_simpleCliqueLiftFin] at hlb hub
    push_cast at hub; dsimp only [pFn] at hub
    have hlt_nat : alg (simpleCliqueLiftFin G (pFn G)) <
        pFn G * (huntingNumber G.2.toDigraph + 1) := by
      exact_mod_cast show (alg (simpleCliqueLiftFin G (pFn G)) : ℝ) <
        (pFn G : ℝ) * (huntingNumber G.2.toDigraph + 1) by dsimp only [pFn]; linarith
    exact Nat.div_eq_of_lt_le (mul_comm (pFn G) _ ▸ hlb) (mul_comm (pFn G) _ ▸ hlt_nat)

/-- **Theorem 4.4 (`th:add`, two-sided absolute error)**: no polynomial-time algorithm can
approximate `h(G)` on bipartite (or general) simple graphs within two-sided `O(n^(1 - ε))`
additive error unless `bipartiteHuntingLanguage ∈ P` and `P = NP` on 3-SAT. -/
theorem theorem44_additive_approx_abs {ε : ℝ} (hε : 0 < ε)
    {alg : SimpleGraph.FinGraph → ℕ}
    (halg : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit alg)
    (hbound : ∃ (N₀ : ℕ) (c : ℝ), ∀ G : SimpleGraph.FinGraph, G.2.IsBipartite → N₀ ≤ G.1 →
      |(alg G : ℝ) - huntingNumber G.2.toDigraph| ≤ c * (G.1 : ℝ) ^ (1 - ε)) :
    InP encodeSimpleHunting bipartiteHuntingLanguage ∧
      {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S} := by
  obtain ⟨N₀, c, hc⟩ := hbound
  obtain ⟨C₀, d, hC1, herr⟩ := theorem44_lift_bounds N₀ hε (c := c)
  let pFn : SimpleGraph.FinGraph → ℕ := fun G ↦ C₀ * (max G.1 1) ^ d
  have hpP := computableInPolyTime_scaleFn C₀ d
  have hp1 : ∀ G, 1 ≤ pFn G := fun G ↦ Nat.mul_pos hC1 (Nat.pow_pos (by omega))
  have hliftP := computableInPolyTime_simpleCliqueLiftFin hpP hp1
  let exactAlg : SimpleGraph.FinGraph → ℕ :=
    fun G ↦ if G.1 = 0 then 0 else (2 * alg (simpleCliqueLiftFin G (pFn G)) + pFn G) / (2 * pFn G)
  have hexactP : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit exactAlg :=
    (ComputableInPolyTime.ite (peq polyTime_finGraph_n (pconst 0)) (pconst 0)
      (pdiv (padd (pmul (pconst 2) (hliftP.comp halg)) hpP) (pmul (pconst 2) hpP))).of_eq
      fun G ↦ by by_cases hG : G.1 = 0 <;> simp [exactAlg, pFn, hG]
  refine inP_bipartite_of_exact_alg hexactP fun G hGbip ↦ ?_
  by_cases hG0 : G.1 = 0
  · simp [exactAlg, hG0, huntingNumber_of_n_eq_zero hG0]
  · have hG1 : 1 ≤ G.1 := Nat.pos_of_ne_zero hG0
    simp only [exactAlg, hG0, ↓reduceIte]
    obtain ⟨hN_ge, herrG⟩ := herr G hG1
    have hab := hc (simpleCliqueLiftFin G (pFn G))
      (isBipartite_simpleCliqueLiftFin hGbip (pFn G)) hN_ge
    rw [huntingNumber_simpleCliqueLiftFin] at hab; push_cast at hab
    have hdiff := abs_lt.mp (lt_of_le_of_lt hab herrG)
    have hlo_nat : 2 * pFn G * huntingNumber G.2.toDigraph ≤
        2 * alg (simpleCliqueLiftFin G (pFn G)) + pFn G := le_of_lt <| by
      exact_mod_cast show (2 * pFn G : ℝ) * huntingNumber G.2.toDigraph <
        2 * alg (simpleCliqueLiftFin G (pFn G)) + pFn G by dsimp only [pFn] at hdiff ⊢; linarith
    have hhi_nat : 2 * alg (simpleCliqueLiftFin G (pFn G)) + pFn G <
        2 * pFn G * (huntingNumber G.2.toDigraph + 1) := by
      exact_mod_cast show (2 * alg (simpleCliqueLiftFin G (pFn G)) + pFn G : ℝ) <
        (2 * pFn G) * (huntingNumber G.2.toDigraph + 1) by dsimp only [pFn] at hdiff ⊢; linarith
    exact Nat.div_eq_of_lt_le
      (mul_comm (2 * pFn G) _ ▸ hlo_nat) (mul_comm (2 * pFn G) _ ▸ hhi_nat)

end Theorem44

section Theorem45

private lemma inP_collapse_of_simpleInP
    (hP : InP encodeSimpleHunting simpleHuntingLanguage) :
    {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
      {S : Set ThreeSATInstance | InNP encodeThreeSAT S} :=
  inP_threeSATLanguage_iff_eq.mp
    (InP.of_manyOneReducible polyTimeManyOneReducible_threeSAT_simpleHunting hP)

private lemma inP_simple_of_exact_alg {exactAlg : SimpleGraph.FinGraph → ℕ}
    (halg : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit exactAlg)
    (heq : ∀ G : SimpleGraph.FinGraph, exactAlg G = huntingNumber G.2.toDigraph) :
    InP encodeSimpleHunting simpleHuntingLanguage ∧
      {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S} := by
  let d : SimpleHuntingInstance → Bool := fun I ↦ decide (exactAlg I.1 ≤ I.2)
  have hdP : ComputableInPolyTime encodeSimpleHunting encodeBool d :=
    (inst_fst.comp halg).prodMk inst_snd |>.comp computableInPolyTime_le_unary
  have hP : InP encodeSimpleHunting simpleHuntingLanguage := inP_iff.mpr ⟨d, fun I ↦ by
    rw [mem_simpleHuntingLanguage_iff]; simp only [d, decide_eq_true_eq, heq I.1], hdP⟩
  exact ⟨hP, inP_collapse_of_simpleInP hP⟩

private lemma scale_rpow_ge {n m C₀ d : ℕ} {ε : ℝ} (hε : 0 < ε) (hC1 : 1 ≤ C₀)
    (hd : 1 ≤ (d : ℝ) * ε) (hn : 1 ≤ n) (hle : C₀ * n ^ d ≤ m) :
    (C₀ : ℝ) ^ ε * (n : ℝ) ≤ (m : ℝ) ^ ε := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hC_pos : (0 : ℝ) < C₀ := by exact_mod_cast hC1
  have hexp : (n : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) * ε) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hd
  have hprod : (C₀ : ℝ) ^ ε * (n : ℝ) ≤ ((C₀ * n ^ d : ℕ) : ℝ) ^ ε := by
    push_cast; rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  exact hprod.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) hε.le)

private def cliqueJoinEquiv (n k : ℕ) : Fin (n * 2) ⊕ Fin k ≃ Fin (2 * n + k) where
  toFun | .inl i => ⟨i.1, by omega⟩ | .inr j => ⟨2 * n + j.1, by omega⟩
  invFun x := if h : x.1 < 2 * n then .inl ⟨x.1, by omega⟩ else .inr ⟨x.1 - 2 * n, by omega⟩
  left_inv x := by
    rcases x with i | j <;>
      [simp [show i.1 < 2 * n by omega]; simp [show ¬ 2 * n + j.1 < 2 * n by omega]]
  right_inv x := by dsimp; split_ifs <;> first | rfl | exact Fin.ext (by dsimp; omega)

private def cliqueJoinFin (G : SimpleGraph.FinGraph) (k : ℕ) : SimpleGraph.FinGraph :=
  ⟨2 * G.1 + k, ((simpleCliqueLiftFin G 2).2.join (⊤ : SimpleGraph (Fin k))).comap
    (cliqueJoinEquiv G.1 k).symm⟩

private def cliqueJoinFin_iso (G : SimpleGraph.FinGraph) (k : ℕ) :
    (cliqueJoinFin G k).2.toDigraph.Iso
      ((simpleCliqueLiftFin G 2).2.join (⊤ : SimpleGraph (Fin k))).toDigraph where
  toEquiv := (cliqueJoinEquiv G.1 k).symm
  map_rel_iff' := Iff.rfl

private lemma huntingNumber_cliqueJoinFin_bounds (G : SimpleGraph.FinGraph) {k : ℕ}
    (hk : 2 ≤ k) :
    2 * huntingNumber G.2.toDigraph + k - 1 ≤ huntingNumber (cliqueJoinFin G k).2.toDigraph ∧
      huntingNumber (cliqueJoinFin G k).2.toDigraph ≤ 2 * huntingNumber G.2.toDigraph + k := by
  have hiso := huntingNumber_congr_iso (cliqueJoinFin_iso G k)
  rw [← hiso, simpleGraphJoin_toDigraph]
  have hb := huntingNumber_digraphJoin_completeGraph (simpleCliqueLiftFin G 2).2.toDigraph hk
  rwa [huntingNumber_simpleCliqueLiftFin] at hb

private lemma huntingNumber_cliqueJoinFin_of_zero {G : SimpleGraph.FinGraph} (hG0 : G.1 = 0)
    {k : ℕ} (hk : 2 ≤ k) : huntingNumber (cliqueJoinFin G k).2.toDigraph = k - 1 := by
  have h0 : (simpleCliqueLiftFin G 2).1 = 0 := by change G.1 * 2 = 0; omega
  let e : Fin k ≃ Fin (simpleCliqueLiftFin G 2).1 ⊕ Fin k :=
    { toFun := Sum.inr
      invFun := Sum.elim (fun x ↦ False.elim (Nat.not_lt_zero _ (x.2.trans_eq h0))) id
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | .inl y => False.elim (Nat.not_lt_zero _ (y.2.trans_eq h0)) | .inr _ => rfl }
  let φ : (⊤ : SimpleGraph (Fin k)).toDigraph.Iso
      ((simpleCliqueLiftFin G 2).2.join (⊤ : SimpleGraph (Fin k))).toDigraph :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦
        show ((simpleCliqueLiftFin G 2).2.join ⊤).Adj (Sum.inr a) (Sum.inr b) ↔ _ from
          SimpleGraph.join_adj_inr }
  rw [← huntingNumber_congr_iso (cliqueJoinFin_iso G k), huntingNumber_congr_iso φ]
  exact huntingNumber_completeGraph hk

private lemma cliqueJoinFin_adj_bit (G : SimpleGraph.FinGraph) (k : ℕ)
    (u v : Fin (2 * G.1 + k)) :
    (let _ := Classical.propDecidable ((cliqueJoinFin G k).2.Adj u v)
     decide ((cliqueJoinFin G k).2.Adj u v)) =
      if u.1 < 2 * G.1 then
        if v.1 < 2 * G.1 then
          (SimpleGraph.encodeFinGraph G).getD ((u.1 / 2) * G.1 + (v.1 / 2)) false
        else true
      else
        if v.1 < 2 * G.1 then true else !(decide (u.1 = v.1)) := by
  classical
  by_cases hu : u.1 < 2 * G.1 <;> by_cases hv : v.1 < 2 * G.1
  · have hbit := simpleCliqueLiftFin_adj_bit G (by omega : 1 ≤ 2) ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
    simp only [hu, hv, ↓reduceIte, ← hbit]; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; dsimp only [cliqueJoinFin, simpleCliqueLiftFin]
    rw [SimpleGraph.comap_adj]; dsimp only [cliqueJoinEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_left hu, dite_eq_left hv, SimpleGraph.join_adj_inl, SimpleGraph.comap_adj]
  · simp only [hu, hv, ↓reduceIte, decide_eq_true_eq]
    dsimp only [cliqueJoinFin, simpleCliqueLiftFin]; rw [SimpleGraph.comap_adj]
    dsimp only [cliqueJoinEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_left hu, dite_eq_right hv]; exact SimpleGraph.join_adj_inl_inr _ _
  · simp only [hu, hv, ↓reduceIte, decide_eq_true_eq]
    dsimp only [cliqueJoinFin, simpleCliqueLiftFin]; rw [SimpleGraph.comap_adj]
    dsimp only [cliqueJoinEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_right hu, dite_eq_left hv]; exact SimpleGraph.join_adj_inr_inl _ _
  · simp only [hu, hv, ↓reduceIte]; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    dsimp only [cliqueJoinFin, simpleCliqueLiftFin]; rw [SimpleGraph.comap_adj]
    dsimp only [cliqueJoinEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_right hu, dite_eq_right hv, SimpleGraph.join_adj_inr, SimpleGraph.top_adj]
    simp only [ne_eq, Fin.ext_iff]; omega

private lemma computableInPolyTime_cliqueJoinFin {k : SimpleGraph.FinGraph → ℕ}
    (hk : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit k) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (fun G ↦ cliqueJoinFin G (k G)) := by
  have hn2 := fg2_G.comp polyTime_finGraph_n
  have h2n2 := pmul (pconst 2) hn2
  have hlift := pgetD (fg2_G.comp polyTime_finGraph_bits)
    (padd (pmul (pdiv fg2_u (pconst 2)) hn2) (pdiv fg2_v (pconst 2)))
  have hadj := ComputableInPolyTime.ite (plt fg2_u h2n2)
    (ComputableInPolyTime.ite (plt fg2_v h2n2) hlift (pconst true))
    (ComputableInPolyTime.ite (plt fg2_v h2n2) (pconst true) (peq fg2_u fg2_v).not)
  refine polyTime_finGraph_of_adj (padd (pmul (pconst 2) polyTime_finGraph_n) hk) hadj
    (fun _ ↦ rfl) fun G u v ↦ ?_
  exact (cliqueJoinFin_adj_bit G (k G) u v).trans
    (by simp only [decide_eq_true_eq, Function.comp_apply])

private lemma cliqueJoinFin_dense_bounds {N₀ C₀ d : ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hC2 : 2 ≤ C₀) (hN₀ : N₀ ≤ C₀) (hCpow : 3 < c * (C₀ : ℝ) ^ ε) (hd : 1 ≤ (d : ℝ) * ε)
    (G : SimpleGraph.FinGraph) :
    let k := C₀ * (max G.1 1) ^ d
    2 ≤ k ∧ N₀ ≤ (cliqueJoinFin G k).1 ∧
      ((cliqueJoinFin G k).1 : ℝ) - huntingNumber (cliqueJoinFin G k).2.toDigraph ≤
        c * ((cliqueJoinFin G k).1 : ℝ) ^ ε := by
  intro k
  have hk_ge : C₀ ≤ k := Nat.le_mul_of_pos_right C₀ (Nat.pow_pos (by omega))
  have hk2 : 2 ≤ k := hC2.trans hk_ge
  have hb := (huntingNumber_cliqueJoinFin_bounds G hk2).1
  have hgap : (k : ℝ) - 1 ≤ huntingNumber (cliqueJoinFin G k).2.toDigraph := by
    have : (2 * huntingNumber G.2.toDigraph + k : ℝ) ≤
        huntingNumber (cliqueJoinFin G k).2.toDigraph + 1 := by exact_mod_cast (by omega :
      2 * huntingNumber G.2.toDigraph + k ≤ huntingNumber (cliqueJoinFin G k).2.toDigraph + 1)
    linarith [Nat.cast_nonneg (α := ℝ) (huntingNumber G.2.toDigraph)]
  have hlen : ((cliqueJoinFin G k).1 : ℝ) = 2 * G.1 + k := by
    change ((2 * G.1 + k : ℕ) : ℝ) = _; push_cast; rfl
  have h3 : (2 * (G.1 : ℝ) + 1) ≤ 3 * ((max G.1 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * G.1 + 1 ≤ 3 * max G.1 1)
  have hrpow := scale_rpow_ge (m := (cliqueJoinFin G k).1) hε (by omega) hd (le_max_right G.1 1)
    (Nat.le_add_left k (2 * G.1))
  refine ⟨hk2, hN₀.trans (hk_ge.trans (Nat.le_add_left k (2 * G.1))), ?_⟩
  calc ((cliqueJoinFin G k).1 : ℝ) - huntingNumber (cliqueJoinFin G k).2.toDigraph
      ≤ 3 * ((max G.1 1 : ℕ) : ℝ) := by linarith
    _ ≤ (c * (C₀ : ℝ) ^ ε) * ((max G.1 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hCpow.le (Nat.cast_nonneg _)
    _ = c * ((C₀ : ℝ) ^ ε * ((max G.1 1 : ℕ) : ℝ)) := by ring
    _ ≤ c * ((cliqueJoinFin G k).1 : ℝ) ^ ε := mul_le_mul_of_nonneg_left hrpow hc.le

/-- **Theorem 4.5 (dense regime, `IsNPHard`)**: `simpleHuntingLanguage` restricted to graphs
of order `≥ N₀` satisfying `n - h(G) ≤ c * n^ε` is NP-hard for every `ε > 0`, `N₀`, and `c > 0`. -/
theorem theorem45_dense_isNPHard {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) {c : ℝ} (hc : 0 < c) :
    IsNPHard encodeSimpleHunting
      {I : SimpleHuntingInstance | N₀ ≤ I.1.1 ∧
        (I.1.1 : ℝ) - huntingNumber I.1.2.toDigraph ≤ c * (I.1.1 : ℝ) ^ ε ∧
        I ∈ simpleHuntingLanguage} := by
  obtain ⟨C₀, d, hC2, hN₀, hCpow, hd⟩ :=
    exists_poly_scale_params N₀ 2 hε hc (by norm_num : (0 : ℝ) < 3)
  let kFn : SimpleGraph.FinGraph → ℕ := fun G ↦ C₀ * (max G.1 1) ^ d
  have hkP := computableInPolyTime_scaleFn C₀ d
  let red : SimpleHuntingInstance → SimpleHuntingInstance :=
    fun I ↦ (cliqueJoinFin I.1 (kFn I.1), 2 * I.2 + kFn I.1)
  refine IsNPHard.of_manyOneReducible simpleHuntingLanguage_isNPHard ?_
  rw [polyTimeManyOneReducible_iff]
  refine ⟨red, polyTime_reencode_out
    ((inst_fst.comp (computableInPolyTime_cliqueJoinFin hkP)).prodMk
      (padd (pmul (pconst 2) inst_snd) (inst_fst.comp hkP)))
    fun _ ↦ by rw [encodeSimpleHunting_def]; rfl, fun I ↦ ?_⟩
  obtain ⟨hk2, hN_le, hgap⟩ := cliqueJoinFin_dense_bounds hε hc hC2 hN₀ hCpow hd I.1
  have hb := huntingNumber_cliqueJoinFin_bounds I.1 hk2
  simp only [Set.mem_ofPred_eq, mem_simpleHuntingLanguage_iff, red, kFn]
  exact ⟨fun hmem ↦ ⟨hN_le, hgap, by omega⟩, fun ⟨_, _, hmem⟩ ↦ by omega⟩

/-- **Theorem 4.5 (dense regime, exact-algorithm collapse)**: any polynomial-time algorithm
computing `h(G)` exactly on graphs with `N₀ ≤ n` and `n - h(G) ≤ c * n^ε` implies
`simpleHuntingLanguage ∈ P` and `P = NP` on 3-SAT. -/
theorem theorem45_dense_exact_alg {ε : ℝ} (hε : 0 < ε) {alg : SimpleGraph.FinGraph → ℕ}
    (halg : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit alg)
    (hexact : ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ G : SimpleGraph.FinGraph, N₀ ≤ G.1 →
      (G.1 : ℝ) - huntingNumber G.2.toDigraph ≤ c * (G.1 : ℝ) ^ ε →
        alg G = huntingNumber G.2.toDigraph) :
    InP encodeSimpleHunting simpleHuntingLanguage ∧
      {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S} := by
  obtain ⟨N₀, c, hc, hex⟩ := hexact
  obtain ⟨C₀, d, hC2, hN₀, hCpow, hd⟩ :=
    exists_poly_scale_params N₀ 2 hε hc (by norm_num : (0 : ℝ) < 3)
  let kFn : SimpleGraph.FinGraph → ℕ := fun G ↦ C₀ * (max G.1 1) ^ d
  have hkP := computableInPolyTime_scaleFn C₀ d
  have hjoinP := computableInPolyTime_cliqueJoinFin hkP
  refine inP_simple_of_exact_alg (pdiv (psub (padd (hjoinP.comp halg) (pconst 1)) hkP) (pconst 2))
    fun G ↦ ?_
  obtain ⟨hk2, hN_le, hgap⟩ := cliqueJoinFin_dense_bounds hε hc hC2 hN₀ hCpow hd G
  have hb := huntingNumber_cliqueJoinFin_bounds G hk2
  dsimp only [Function.comp_apply, kFn] at *
  rw [hex (cliqueJoinFin G (C₀ * (max G.1 1) ^ d)) hN_le hgap]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private def addIsolatedFin (G : SimpleGraph.FinGraph) (s : ℕ) : SimpleGraph.FinGraph :=
  ⟨G.1 + s, (G.2 ⊕g (⊥ : SimpleGraph (Fin s))).comap (finAddEquiv G.1 s).symm⟩

private def addIsolatedFin_iso (G : SimpleGraph.FinGraph) (s : ℕ) :
    (addIsolatedFin G s).2.toDigraph.Iso (G.2 ⊕g (⊥ : SimpleGraph (Fin s))).toDigraph :=
  { toEquiv := (finAddEquiv G.1 s).symm, map_rel_iff' := Iff.rfl }

private lemma huntingNumber_sum_bot {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) :
    huntingNumber (G ⊕g (⊥ : SimpleGraph W)).toDigraph = huntingNumber G.toDigraph := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    obtain ⟨f, hf, hwin⟩ := (huntingNumber_le_iff G.toDigraph _).mp le_rfl
    obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
    have hf' := strategyUses_iff.mp hf
    refine ⟨fun t ↦ Sum.inl '' f t, strategyUses_iff.mpr fun t ↦ ⟨(hf' t).1.image _, ?_⟩,
      isWinningStrategy_iff.mpr ⟨T + 1, ?_⟩⟩
    · rw [Set.ncard_image_of_injective _ Sum.inl_injective]; exact (hf' t).2
    · have hsub_inl : ∀ t, Sum.inl ⁻¹' rabbitTerritory (G ⊕g (⊥ : SimpleGraph W)).toDigraph
          Set.univ (fun t ↦ Sum.inl '' f t) t ⊆ rabbitTerritory G.toDigraph Set.univ f t := by
        intro t; induction t with
        | zero =>
          intro u hu; rw [Set.mem_preimage, rabbitTerritory_zero] at hu; rw [rabbitTerritory_zero]
          exact ⟨Set.mem_univ _, fun hmem ↦ hu.2 ⟨u, hmem, rfl⟩⟩
        | succ t ih =>
          intro v hv; rw [Set.mem_preimage, rabbitTerritory_succ] at hv
          obtain ⟨⟨y, hyR, hadj⟩, hvF⟩ := hv; rw [rabbitTerritory_succ]
          refine ⟨?_, fun hmem ↦ hvF ⟨v, hmem, rfl⟩⟩
          simp only [SimpleGraph.toDigraph_adj, SimpleGraph.sum_adj] at hadj
          rcases y with u | w <;> [exact ⟨u, ih hyR, hadj⟩; exact False.elim hadj]
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rcases x with v | w
      · intro hv; have h := hsub_inl (T + 1) hv; rwa [rabbitTerritory_empty_succ hT] at h
      · intro hw; rw [rabbitTerritory_succ] at hw; obtain ⟨y, _, hadj⟩ := hw.1
        simp only [SimpleGraph.toDigraph_adj, SimpleGraph.sum_adj] at hadj
        rcases y with u | w' <;> exact hadj
  · rw [huntingNumber_le_iff]
    obtain ⟨F, hF, hwin⟩ :=
      (huntingNumber_le_iff (G ⊕g (⊥ : SimpleGraph W)).toDigraph _).mp le_rfl
    obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
    have hF' := strategyUses_iff.mp hF
    refine ⟨fun t ↦ Sum.inl ⁻¹' F t, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, ?_⟩,
      isWinningStrategy_iff.mpr ⟨T, ?_⟩⟩
    · have hcard := Set.ncard_le_ncard (Set.image_preimage_subset Sum.inl (F t)) (hF' t).1
      rw [Set.ncard_image_of_injective _ Sum.inl_injective] at hcard; exact hcard.trans (hF' t).2
    · have hsub : ∀ t, Sum.inl '' rabbitTerritory G.toDigraph Set.univ (fun t ↦ Sum.inl ⁻¹' F t) t
          ⊆ rabbitTerritory (G ⊕g (⊥ : SimpleGraph W)).toDigraph Set.univ F t := by
        intro t; induction t with
        | zero => rintro _ ⟨u, hu, rfl⟩; rw [rabbitTerritory_zero] at hu ⊢; exact ⟨⟨⟩, hu.2⟩
        | succ t ih =>
          rintro _ ⟨v, hv, rfl⟩; rw [rabbitTerritory_succ] at hv ⊢
          obtain ⟨⟨u, huR, hadj⟩, hvW⟩ := hv
          exact ⟨⟨Sum.inl u, ih ⟨u, huR, rfl⟩, hadj⟩, hvW⟩
      ext v; simp only [Set.mem_empty_iff_false, iff_false]
      intro hv; have h := hsub T ⟨v, hv, rfl⟩; rwa [hT] at h

private lemma huntingNumber_addIsolatedFin (G : SimpleGraph.FinGraph) (s : ℕ) :
    huntingNumber (addIsolatedFin G s).2.toDigraph = huntingNumber G.2.toDigraph :=
  (huntingNumber_congr_iso (addIsolatedFin_iso G s)).symm.trans (huntingNumber_sum_bot G.2)

private lemma isBipartite_addIsolatedFin_iff (G : SimpleGraph.FinGraph) (s : ℕ) :
    (addIsolatedFin G s).2.IsBipartite ↔ G.2.IsBipartite := by
  let e := finAddEquiv G.1 s
  constructor
  · intro h; obtain ⟨A, B, hAB⟩ := h.exists_isBipartiteWith
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {u : Fin G.1 | e (.inl u) ∈ A}) (t := {u : Fin G.1 | e (.inl u) ∈ B})
      ⟨Set.disjoint_left.mpr fun u huA huB ↦ Set.disjoint_left.mp hAB.disjoint huA huB,
       fun {u v} huv ↦ hAB.mem_of_adj ?_⟩
    change (G.2 ⊕g (⊥ : SimpleGraph (Fin s))).Adj (e.symm (e (.inl u))) (e.symm (e (.inl v)))
    simpa [SimpleGraph.sum_adj] using huv
  · intro h; obtain ⟨A, B, hAB⟩ := h.exists_isBipartiteWith
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := e.symm ⁻¹' (Sum.inl '' A)) (t := e.symm ⁻¹' (Sum.inl '' B))
      ⟨Set.disjoint_left.mpr fun _ ⟨_, haA, ha⟩ ⟨_, hbB, hb⟩ ↦
         Set.disjoint_left.mp hAB.disjoint haA (Sum.inl_injective (ha.trans hb.symm) ▸ hbB),
       fun {u v} huv ↦ ?_⟩
    change (G.2 ⊕g (⊥ : SimpleGraph (Fin s))).Adj (e.symm u) (e.symm v) at huv
    cases hu : e.symm u <;> cases hv : e.symm v <;> rw [hu, hv, SimpleGraph.sum_adj] at huv
    · rcases hAB.mem_of_adj huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact Or.inl ⟨⟨_, h1, hu.symm⟩, ⟨_, h2, hv.symm⟩⟩;
         exact Or.inr ⟨⟨_, h1, hu.symm⟩, ⟨_, h2, hv.symm⟩⟩]
    all_goals exact False.elim huv

private lemma addIsolatedFin_adj_bit (G : SimpleGraph.FinGraph) (s : ℕ) (u v : Fin (G.1 + s)) :
    (let _ := Classical.propDecidable ((addIsolatedFin G s).2.Adj u v)
     decide ((addIsolatedFin G s).2.Adj u v)) =
      if u.1 < G.1 then
        if v.1 < G.1 then (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false else false
      else false := by
  classical
  by_cases hu : u.1 < G.1 <;> by_cases hv : v.1 < G.1
  · simp only [hu, hv, ↓reduceIte]; rw [encodeFinGraph_getD_entry G ⟨u.1, hu⟩ ⟨v.1, hv⟩]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    dsimp only [addIsolatedFin]; rw [SimpleGraph.comap_adj]
    dsimp only [finAddEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_left hu, dite_eq_left hv]; simp [SimpleGraph.sum_adj]
  all_goals
    simp only [hu, hv, ↓reduceIte, decide_eq_false_iff_not]
    dsimp only [addIsolatedFin]; rw [SimpleGraph.comap_adj]
    dsimp only [finAddEquiv, Equiv.coe_fn_symm_mk]; split_ifs; simp [SimpleGraph.sum_adj]

private lemma computableInPolyTime_addIsolatedFin {s : SimpleGraph.FinGraph → ℕ}
    (hs : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit s) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (fun G ↦ addIsolatedFin G (s G)) := by
  have hn2 := fg2_G.comp polyTime_finGraph_n
  have hadj := ComputableInPolyTime.ite (plt fg2_u hn2)
    (ComputableInPolyTime.ite (plt fg2_v hn2)
      (pgetD (fg2_G.comp polyTime_finGraph_bits) (padd (pmul fg2_u hn2) fg2_v)) (pconst false))
    (pconst false)
  refine polyTime_finGraph_of_adj (padd polyTime_finGraph_n hs) hadj (fun _ ↦ rfl) fun G u v ↦ ?_
  exact (addIsolatedFin_adj_bit G (s G) u v).trans
    (by simp only [decide_eq_true_eq, Function.comp_apply])

private lemma computableInPolyTime_addIsolatedInst (C₀ d : ℕ) :
    ComputableInPolyTime encodeSimpleHunting encodeSimpleHunting
      (fun I ↦ (addIsolatedFin I.1 (C₀ * (max I.1.1 1) ^ d), I.2)) :=
  polyTime_reencode_out
    ((inst_fst.comp (computableInPolyTime_addIsolatedFin
      (computableInPolyTime_scaleFn C₀ d))).prodMk inst_snd)
    fun _ ↦ by rw [encodeSimpleHunting_def]; rfl

private lemma addIsolatedFin_sparse_bounds {N₀ C₀ d : ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hC1 : 1 ≤ C₀) (hN₀ : N₀ ≤ C₀) (hCpow : 1 < c * (C₀ : ℝ) ^ ε) (hd : 1 ≤ (d : ℝ) * ε)
    (G : SimpleGraph.FinGraph) :
    let s := C₀ * (max G.1 1) ^ d
    N₀ ≤ (addIsolatedFin G s).1 ∧
      (huntingNumber (addIsolatedFin G s).2.toDigraph : ℝ) ≤
        c * ((addIsolatedFin G s).1 : ℝ) ^ ε := by
  intro s
  have hs_ge : C₀ ≤ s := Nat.le_mul_of_pos_right C₀ (Nat.pow_pos (by omega))
  have hh_real : (huntingNumber (addIsolatedFin G s).2.toDigraph : ℝ) ≤
      ((max G.1 1 : ℕ) : ℝ) := by
    exact_mod_cast show huntingNumber (addIsolatedFin G s).2.toDigraph ≤ max G.1 1 by
      rw [huntingNumber_addIsolatedFin]
      have hcard := huntingNumber_le_card G.2.toDigraph
      rw [Nat.card_fin] at hcard; exact hcard.trans (le_max_left G.1 1)
  have hrpow := scale_rpow_ge (m := (addIsolatedFin G s).1) hε hC1 hd (le_max_right G.1 1)
    (Nat.le_add_left s G.1)
  have hm1 : (0 : ℝ) ≤ (max G.1 1 : ℕ) := Nat.cast_nonneg _
  refine ⟨hN₀.trans (hs_ge.trans (Nat.le_add_left s G.1)), ?_⟩
  calc (huntingNumber (addIsolatedFin G s).2.toDigraph : ℝ)
      ≤ ((max G.1 1 : ℕ) : ℝ) := hh_real
    _ ≤ (c * (C₀ : ℝ) ^ ε) * ((max G.1 1 : ℕ) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hCpow.le hm1
    _ = c * ((C₀ : ℝ) ^ ε * ((max G.1 1 : ℕ) : ℝ)) := by ring
    _ ≤ c * ((addIsolatedFin G s).1 : ℝ) ^ ε := mul_le_mul_of_nonneg_left hrpow hc.le

/-- **Theorem 4.5 (sparse regime, bipartite `IsNPHard`)**: `bipartiteHuntingLanguage` restricted
to graphs of order `≥ N₀` satisfying `h(G) ≤ c * n^ε` is NP-hard for every `ε > 0`, `N₀`, and
`c > 0`. -/
theorem theorem45_sparse_bipartite_isNPHard {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) {c : ℝ} (hc : 0 < c) :
    IsNPHard encodeSimpleHunting
      {I : SimpleHuntingInstance | N₀ ≤ I.1.1 ∧
        (huntingNumber I.1.2.toDigraph : ℝ) ≤ c * (I.1.1 : ℝ) ^ ε ∧
        I ∈ bipartiteHuntingLanguage} := by
  obtain ⟨C₀, d, hC1, hN₀, hCpow, hd⟩ := exists_poly_scale_params N₀ 1 hε hc zero_lt_one
  refine IsNPHard.of_manyOneReducible bipartiteHuntingLanguage_isNPHard
    (polyTimeManyOneReducible_iff.mpr ⟨_, computableInPolyTime_addIsolatedInst C₀ d, fun I ↦ ?_⟩)
  obtain ⟨hN_le, hsparse⟩ := addIsolatedFin_sparse_bounds hε hc hC1 hN₀ hCpow hd I.1
  simp only [Set.mem_ofPred_eq, mem_bipartiteHuntingLanguage_iff,
    huntingNumber_addIsolatedFin, isBipartite_addIsolatedFin_iff]
  exact ⟨fun h ↦ ⟨hN_le, by simpa [huntingNumber_addIsolatedFin] using hsparse, h⟩,
    fun ⟨_, _, h⟩ ↦ h⟩

/-- **Theorem 4.5 (sparse regime, general simple `IsNPHard`)**: `simpleHuntingLanguage` restricted
to graphs of order `≥ N₀` satisfying `h(G) ≤ c * n^ε` is NP-hard for every `ε > 0`, `N₀`, and
`c > 0`. -/
theorem theorem45_sparse_simple_isNPHard {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) {c : ℝ} (hc : 0 < c) :
    IsNPHard encodeSimpleHunting
      {I : SimpleHuntingInstance | N₀ ≤ I.1.1 ∧
        (huntingNumber I.1.2.toDigraph : ℝ) ≤ c * (I.1.1 : ℝ) ^ ε ∧
        I ∈ simpleHuntingLanguage} := by
  obtain ⟨C₀, d, hC1, hN₀, hCpow, hd⟩ := exists_poly_scale_params N₀ 1 hε hc zero_lt_one
  refine IsNPHard.of_manyOneReducible simpleHuntingLanguage_isNPHard
    (polyTimeManyOneReducible_iff.mpr ⟨_, computableInPolyTime_addIsolatedInst C₀ d, fun I ↦ ?_⟩)
  obtain ⟨hN_le, hsparse⟩ := addIsolatedFin_sparse_bounds hε hc hC1 hN₀ hCpow hd I.1
  simp only [Set.mem_ofPred_eq, mem_simpleHuntingLanguage_iff, huntingNumber_addIsolatedFin]
  exact ⟨fun h ↦ ⟨hN_le, by simpa [huntingNumber_addIsolatedFin] using hsparse, h⟩,
    fun ⟨_, _, h⟩ ↦ h⟩

/-- **Theorem 4.5 (sparse regime, exact-algorithm collapse)**: any polynomial-time algorithm
computing `h(G)` exactly on bipartite graphs with `N₀ ≤ n` and `h(G) ≤ c * n^ε` implies
`bipartiteHuntingLanguage ∈ P` and `P = NP` on 3-SAT. -/
theorem theorem45_sparse_exact_alg {ε : ℝ} (hε : 0 < ε) {alg : SimpleGraph.FinGraph → ℕ}
    (halg : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit alg)
    (hexact : ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ G : SimpleGraph.FinGraph, G.2.IsBipartite →
      N₀ ≤ G.1 → (huntingNumber G.2.toDigraph : ℝ) ≤ c * (G.1 : ℝ) ^ ε →
        alg G = huntingNumber G.2.toDigraph) :
    InP encodeSimpleHunting bipartiteHuntingLanguage ∧
      {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S} := by
  obtain ⟨N₀, c, hc, hex⟩ := hexact
  obtain ⟨C₀, d, hC1, hN₀, hCpow, hd⟩ := exists_poly_scale_params N₀ 1 hε hc zero_lt_one
  have haddP := computableInPolyTime_addIsolatedFin (computableInPolyTime_scaleFn C₀ d)
  refine inP_bipartite_of_exact_alg (haddP.comp halg) fun G hGbip ↦ ?_
  obtain ⟨hN_le, hsparse⟩ := addIsolatedFin_sparse_bounds hε hc hC1 hN₀ hCpow hd G
  dsimp only [Function.comp_apply]
  rw [hex _ ((isBipartite_addIsolatedFin_iff G _).mpr hGbip) hN_le hsparse,
    huntingNumber_addIsolatedFin]

end Theorem45

end Papers.arxiv_2502_15982
