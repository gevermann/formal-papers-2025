module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PinkusUniversal
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2512_09355.PolyMultiset

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPNN Universal Approximation Theorems and Symmetric Selector Counterexample

Formalizes `thm:obj` and `thm:sol` (`main.tex:357-374`), the canonical Polish/Borel structure on
`StandardMILP`, and the asymmetric-selector counterexample (`not_thm_sol_asymmetric_selector`).
-/

public section

namespace Papers.arxiv_2512_09355

open scoped Matrix Topology ENNReal
open NeuralNetwork MeasureTheory
open StandardMILP (isLPFeasible_iff isLPOptimal_def lpOptVal_def lpOptVal_eq_coe_of_isLPOptimal
  lpFeasibleSet_def mem_lpFeasibleSet_iff isLPOptimal_iff_dotProduct_eq_lpOptVal
  mem_varNeighbors_iff mem_consNeighbors_iff)
open BipartiteMPNN (layerStates_zero layerStates_succ eval_def isMLP_def)
open Finset (mem_univ single_le_sum sum_congr sum_eq_zero sum_sub_distrib sum_le_card_nsmul
  sum_lt_sum card_le_univ sum_le_sum sum_const card_univ sum_nonneg)
open Set (mem_preimage mem_image mem_image_of_mem mem_iUnion mem_iInter mem_inter_iff mem_ofPred_eq
  mem_Iio mem_Iic mem_union mem_compl_iff mem_range mem_prod mem_singleton_iff)
open WithLp (toLp toLp_add toLp_sub toLp_sum ofLp_toLp)
open PiLp (continuous_toLp continuous_ofLp)

/-! ### Finite-Dataset Objective and Solution Theorems -/

/-- Generalized finite-dataset LP objective approximation without requiring `r = 0`. -/
theorem thm_obj_general (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D, |(∑ j : Fin x.1.2, net.eval x.2 j 0) - x.2.lpOptVal.toReal| < δ := by
  let supF (y : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := 2 * (y.1.1 + y.1.2); let L := D.sup supF
  let target : {m n : ℕ} → StandardMILP m n → Fin n → (Fin 1 → ℝ) :=
    fun {_ n} P _ ↦ ![P.lpOptVal.toReal / (n : ℝ)]
  obtain ⟨net, hmlp, heval⟩ := exists_relu_mpnn_realizing_bipartiteWL D L 1 target
    (fun x₁ hx₁ x₂ hx₂ _ _ hc hv _ ↦ by
      have h1 : supF x₁ ≤ L := Finset.le_sup (f := supF) hx₁
      have h2 : supF x₂ ≤ L := Finset.le_sup (f := supF) hx₂; dsimp only [supF] at h1 h2
      have hn : x₁.1.2 = x₂.1.2 := by
        simpa [bipartiteVarMultiset_def] using congrArg Multiset.card hv
      simp only [target, lpOptVal_eq_of_bipartiteWL_eq (by omega) hc hv, hn])
  refine ⟨L, net, hmlp, fun x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos x.1.2 with hn0 | hn
  · rcases x with ⟨⟨m, n⟩, P⟩; dsimp only at hn0; subst hn0
    obtain ⟨y, hy⟩ := P.exists_isLPOptimal_of_finite_lpOptVal (hD ⟨(m, 0), P⟩ hx)
    simpa [lpOptVal_eq_coe_of_isLPOptimal hy, dotProduct] using hδ
  · have hsum : ∑ j : Fin x.1.2, net.eval x.2 j 0 = x.2.lpOptVal.toReal := by
      rw [sum_congr rfl fun j _ ↦ congrFun (heval x hx j) 0]
      simp [target, mul_div_cancel₀ x.2.lpOptVal.toReal (Nat.cast_ne_zero.mpr hn.ne')]
    simpa [hsum] using hδ

/-- Finite LP-relaxation datasets are approximated in objective value by 1D ReLU MPNNs. -/
theorem thm_obj (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D, |(∑ j : Fin x.1.2, net.eval x.2 j 0) - x.2.lpOptVal.toReal| < δ :=
  thm_obj_general D (fun x hx ↦ (hD x hx).2) hδ

/-- Generalized finite-dataset minimum-`ℓ₂`-norm LP solution approximation without `r = 0`. -/
theorem thm_sol_finite_general (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D,
        Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2) < δ := by
  let supF (y : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := 2 * (y.1.1 + y.1.2); let L := D.sup supF
  let target : {m n : ℕ} → StandardMILP m n → Fin n → (Fin 1 → ℝ) :=
    fun P j ↦ ![minNormOptSol P j]
  obtain ⟨net, hmlp, heval⟩ := exists_relu_mpnn_realizing_bipartiteWL D L 1 target
    (fun x₁ hx₁ x₂ hx₂ _ _ hc hv hcol ↦ by
      have h1 : supF x₁ ≤ L := Finset.le_sup (f := supF) hx₁
      have h2 : supF x₂ ≤ L := Finset.le_sup (f := supF) hx₂; dsimp only [supF] at h1 h2
      simp [target, minNormOptSol_eq_of_bipartiteWL_eq (by omega) hc hv (hD x₁ hx₁) hcol])
  refine ⟨L, net, hmlp, fun x hx ↦ ?_⟩
  have h0 : ∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2 = 0 :=
    sum_eq_zero fun j _ ↦ by rw [congrFun (heval x hx j) 0]; simp [target]
  simpa [h0] using hδ

/-- Finite LP datasets are approximated in `ℓ₂` norm around `minNormOptSol` by 1D ReLU MPNNs. -/
theorem thm_sol_finite (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (hD : ∀ x ∈ D, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧ ∀ x ∈ D,
        Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2) < δ :=
  thm_sol_finite_general D (fun x hx ↦ (hD x hx).2) hδ

/-! ### Asymmetric LP Selector Counterexample -/

/-- Symmetric 1-constraint, 2-variable LP `min x₀ + x₁` subject to `-x₀ - x₁ ≤ -1`, `x ≥ 0`. -/
def asymmetricMPNNMILP : StandardMILP 1 2 where
  c := ![1, 1]; A := Matrix.of ![![-1, -1]]; b := ![-1]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0; hr := Nat.zero_le 2

lemma asymmetricMPNNMILP_def :
    asymmetricMPNNMILP =
      { c := ![1, 1], A := Matrix.of ![![-1, -1]], b := ![-1],
        l := fun _ ↦ ((0 : ℝ) : WithBot ℝ), u := fun _ ↦ (⊤ : WithTop ℝ),
        r := 0, hr := Nat.zero_le 2 } := by
  unfold asymmetricMPNNMILP; rfl
/-- Asymmetric optimal LP solution `(0, 1)` for `asymmetricMPNNMILP`. -/
def asymmetricSelector : Fin 2 → ℝ := ![0, 1]
lemma asymmetricSelector_def : asymmetricSelector = ![0, 1] := by unfold asymmetricSelector; rfl

lemma asymmetricMPNNMILP_isLPOptimal : asymmetricMPNNMILP.IsLPOptimal asymmetricSelector := by
  rw [isLPOptimal_def, isLPFeasible_iff]
  refine ⟨⟨fun i ↦ by fin_cases i; simp [asymmetricMPNNMILP_def, asymmetricSelector_def,
    Matrix.mulVec, dotProduct], fun j ↦ by fin_cases j <;> simp [asymmetricMPNNMILP_def,
    asymmetricSelector_def]⟩, fun x hx ↦ ?_⟩
  rw [isLPFeasible_iff] at hx; have hi := hx.1 0; have hl0 := (hx.2 0).1; have hl1 := (hx.2 1).1
  simp only [asymmetricMPNNMILP_def, asymmetricSelector_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_mul, one_mul, zero_add] at hi hl0 hl1 ⊢; linarith

lemma eval_asymmetricMPNNMILP_eq {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut) :
    net.eval asymmetricMPNNMILP 0 = net.eval asymmetricMPNNMILP 1 := by
  have hvar : varFeatureVec asymmetricMPNNMILP 0 = varFeatureVec asymmetricMPNNMILP 1 := by
    rw [varFeatureVec_eq_iff]; simp [asymmetricMPNNMILP_def]
  have hnbr : asymmetricMPNNMILP.consNeighbors 0 = asymmetricMPNNMILP.consNeighbors 1 := by
    ext i; fin_cases i; simp [asymmetricMPNNMILP_def]
  have hst : ∀ l, (net.layerStates asymmetricMPNNMILP l).2 0 =
      (net.layerStates asymmetricMPNNMILP l).2 1 := fun l ↦ by
    induction l with | zero => simp [layerStates_zero, hvar] | succ l ih =>
      simp only [layerStates_succ, ih]; congr 1; rw [hnbr]
      exact sum_congr rfl fun i _ ↦ by fin_cases i; rfl
  simp only [eval_def, hst L]

/-- No bipartite MPNN can approximate `asymmetricSelector` on `asymmetricMPNNMILP` within ½. -/
theorem not_thm_sol_asymmetric_selector {L : ℕ} {dV dW mV mW : ℕ → ℕ}
    (net : BipartiteMPNN L dV dW mV mW 1) :
    1 / 2 < Real.sqrt (∑ j : Fin 2,
      (net.eval asymmetricMPNNMILP j 0 - asymmetricSelector j) ^ 2) := by
  set y := net.eval asymmetricMPNNMILP 0 0
  have hsum : ∑ j : Fin 2, (net.eval asymmetricMPNNMILP j 0 - asymmetricSelector j) ^ 2 =
      2 * (y - 1 / 2) ^ 2 + 1 / 2 := by
    rw [Fin.sum_univ_two, congrFun (eval_asymmetricMPNNMILP_eq net).symm 0]
    simp only [asymmetricSelector_def, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hsum, Real.lt_sqrt (by norm_num)]; nlinarith [sq_nonneg (y - 1 / 2)]

/-! ### Canonical Polish & Borel Space on `StandardMILP m n` -/

/-- Canonical Euclidean/discrete flat ambient space encoding `StandardMILP m n`. -/
abbrev FlatCode (m n : ℕ) : Type := (Fin n → ℝ) × (Fin m → Fin n → ℝ) ×
  (Fin m → ℝ) × (Fin n → Bool × ℝ) × (Fin n → Bool × ℝ) × Fin (n + 1)
private def botEnc (a : WithBot ℝ) : Bool × ℝ :=
  WithBot.recBotCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) a
private def topEnc (a : WithTop ℝ) : Bool × ℝ :=
  WithTop.recTopCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) a

/-- Closed embedding of `StandardMILP m n` into `FlatCode m n`. -/
def flatEmbed {m n : ℕ} (P : StandardMILP m n) : FlatCode m n :=
  (P.c, (fun i j ↦ P.A i j), P.b,
    fun j ↦ WithBot.recBotCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.l j),
    fun j ↦ WithTop.recTopCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.u j),
    ⟨P.r, Nat.lt_succ_of_le P.hr⟩)
lemma flatEmbed_def {m n : ℕ} (P : StandardMILP m n) : flatEmbed P = (P.c, (fun i j ↦ P.A i j),
    P.b, fun j ↦ WithBot.recBotCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.l j),
    fun j ↦ WithTop.recTopCoe (C := fun _ ↦ Bool × ℝ) (false, 0) (fun r ↦ (true, r)) (P.u j),
    ⟨P.r, Nat.lt_succ_of_le P.hr⟩) := by unfold flatEmbed; rfl

private lemma botEnc_inj {a b : WithBot ℝ} (h : botEnc a = botEnc b) : a = b := by
  cases a <;> cases b <;> simp_all [botEnc]
private lemma topEnc_inj {a b : WithTop ℝ} (h : topEnc a = topEnc b) : a = b := by
  cases a <;> cases b <;> simp_all [topEnc]
private lemma flatEmbed_injective {m n : ℕ} :
    Function.Injective (flatEmbed (m := m) (n := n)) := fun P₁ P₂ h ↦ by
  simp only [flatEmbed_def, Prod.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨hc, hA, hb, hl, hu, hr⟩
  exact StandardMILP.ext hc (Matrix.ext fun i j ↦ congrFun (congrFun hA i) j) hb
    (funext fun j ↦ botEnc_inj (congrFun hl j)) (funext fun j ↦ topEnc_inj (congrFun hu j)) hr

private lemma isClosed_range_flatEmbed {m n : ℕ} :
    IsClosed (Set.range (flatEmbed (m := m) (n := n))) := by
  let P (p : Bool × ℝ) := p = (false, 0) ∨ p.1 = true
  have hP (π : FlatCode m n → Fin n → Bool × ℝ) (hπ : Continuous π) :
      IsClosed (⋂ j : Fin n, {z | P (π z j)}) := isClosed_iInter fun j ↦
    (isClosed_eq ((continuous_apply j).comp hπ) continuous_const).union
      (isClosed_eq (continuous_fst.comp ((continuous_apply j).comp hπ)) continuous_const)
  rw [show Set.range (flatEmbed (m := m) (n := n)) =
      (⋂ j, {z | P (z.2.2.2.1 j)}) ∩ (⋂ j, {z | P (z.2.2.2.2.1 j)}) from by
    ext z; simp only [mem_range, mem_inter_iff, mem_iInter, mem_ofPred_eq, P]
    refine ⟨fun ⟨Q, hQ⟩ ↦ by subst hQ; simp only [flatEmbed_def]; exact ⟨fun j ↦ by
      cases Q.l j <;> simp, fun j ↦ by cases Q.u j <;> simp⟩, fun ⟨hl, hu⟩ ↦ ⟨⟨z.1,
      Matrix.of z.2.1, z.2.2.1, fun j ↦ if (z.2.2.2.1 j).1 then ((z.2.2.2.1 j).2 : WithBot ℝ)
      else ⊥, fun j ↦ if (z.2.2.2.2.1 j).1 then ((z.2.2.2.2.1 j).2 : WithTop ℝ) else ⊤,
      z.2.2.2.2.2.1, Nat.lt_succ_iff.mp z.2.2.2.2.2.2⟩, by
      rw [flatEmbed_def]; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext
        (funext fun j ↦ by rcases hl j with h | h <;> simp [Prod.ext_iff, h])
        (Prod.ext (funext fun j ↦ by rcases hu j with h | h <;> simp [Prod.ext_iff, h]) rfl))))⟩⟩]
  exact (hP _ (by fun_prop)).inter (hP _ (by fun_prop))

/-- Canonical Polish topology on `StandardMILP m n` induced by `flatEmbed`. -/
scoped instance instTopologicalSpaceStandardMILP (m n : ℕ) :
    TopologicalSpace (StandardMILP m n) :=
  TopologicalSpace.induced (flatEmbed (m := m) (n := n)) inferInstance
private lemma isClosedEmbedding_flatEmbed (m n : ℕ) :
    Topology.IsClosedEmbedding (flatEmbed (m := m) (n := n)) :=
  ⟨⟨⟨rfl⟩, flatEmbed_injective⟩, isClosed_range_flatEmbed⟩
scoped instance instT2SpaceStandardMILP (m n : ℕ) : T2Space (StandardMILP m n) :=
  (isClosedEmbedding_flatEmbed m n).isEmbedding.t2Space
scoped instance instSecondCountableTopologyStandardMILP (m n : ℕ) :
    SecondCountableTopology (StandardMILP m n) :=
  (isClosedEmbedding_flatEmbed m n).isEmbedding.secondCountableTopology
scoped instance instPolishSpaceStandardMILP (m n : ℕ) : PolishSpace (StandardMILP m n) := by
  have : PolishSpace ((Fin n → Bool × ℝ) × (Fin n → Bool × ℝ) × Fin (n + 1)) := inferInstance
  exact (isClosedEmbedding_flatEmbed m n).polishSpace
/-- Canonical Borel measurable space on `StandardMILP m n`. -/
scoped instance instMeasurableSpaceStandardMILP (m n : ℕ) : MeasurableSpace (StandardMILP m n) :=
  borel (StandardMILP m n)
scoped instance instBorelSpaceStandardMILP (m n : ℕ) : BorelSpace (StandardMILP m n) := ⟨rfl⟩

private lemma continuous_flatEmbed {m n : ℕ} : Continuous (flatEmbed (m := m) (n := n)) :=
  (isClosedEmbedding_flatEmbed m n).continuous
lemma continuous_c {m n : ℕ} : Continuous (fun P : StandardMILP m n ↦ P.c) :=
  continuous_fst.comp continuous_flatEmbed
lemma continuous_A {m n : ℕ} : Continuous (fun P : StandardMILP m n ↦ P.A) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.1).comp continuous_flatEmbed
lemma continuous_b {m n : ℕ} : Continuous (fun P : StandardMILP m n ↦ P.b) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.2.1).comp continuous_flatEmbed
private lemma continuous_botEnc {m n : ℕ} (j : Fin n) :
    Continuous (fun P : StandardMILP m n ↦ botEnc (P.l j)) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.2.2.1 j).comp continuous_flatEmbed
private lemma continuous_topEnc {m n : ℕ} (j : Fin n) :
    Continuous (fun P : StandardMILP m n ↦ topEnc (P.u j)) :=
  (by fun_prop : Continuous fun z : FlatCode m n ↦ z.2.2.2.2.1 j).comp continuous_flatEmbed
lemma continuous_consFeatureVec {m n : ℕ} (i : Fin m) :
    Continuous (fun P : StandardMILP m n ↦ consFeatureVec P i) := by
  simp_rw [consFeatureVec_def]; exact continuous_pi fun _ ↦ (continuous_apply i).comp continuous_b

lemma continuous_varFeatureVec {m n : ℕ} (j : Fin n) :
    Continuous (fun P : StandardMILP m n ↦ varFeatureVec P j) := by
  have hI : Continuous fun b : Bool ↦ if b then (1 : ℝ) else 0 := continuous_of_discreteTopology
  refine continuous_pi fun k ↦ ?_; simp_rw [varFeatureVec_def]; fin_cases k
  · exact ((continuous_apply j).comp continuous_c).congr fun _ ↦
      (varFeatureEncode_apply_zero _ _ _ _).symm
  · exact (hI.comp (continuous_fst.comp (continuous_botEnc j))).congr fun P ↦ by
      cases h : P.l j <;> simp [h, botEnc, varFeatureEncode_apply_one]
  · exact (continuous_snd.comp (continuous_botEnc j)).congr fun P ↦ by
      cases h : P.l j <;> simp [h, botEnc, varFeatureEncode_apply_two]
  · exact (hI.comp (continuous_fst.comp (continuous_topEnc j))).congr fun P ↦ by
      cases h : P.u j <;> simp [h, topEnc, varFeatureEncode_apply_three]
  · exact (continuous_snd.comp (continuous_topEnc j)).congr fun P ↦ by
      cases h : P.u j <;> simp [h, topEnc, varFeatureEncode_apply_four]
  · exact ((continuous_of_discreteTopology (f := fun r : Fin (n + 1) ↦ if decide (j.val < r.val)
      then (1 : ℝ) else 0)).comp ((by fun_prop : Continuous fun z : FlatCode m n ↦
        z.2.2.2.2.2).comp continuous_flatEmbed)).congr fun _ ↦
          (varFeatureEncode_apply_five _ _ _ _).symm

private lemma continuous_bipartite_agg {α : Type*} [TopologicalSpace α] {a b dS dT dM dOut : ℕ}
    (nbr : α → Fin a → Finset (Fin b)) (A : α → Fin a → Fin b → ℝ)
    (s : α → Fin a → Fin dS → ℝ) (t : α → Fin b → Fin dT → ℝ)
    (p : (Fin dS → ℝ) → (Fin dM → ℝ) → Fin dOut → ℝ) (f : (Fin dT → ℝ) → ℝ → Fin dM → ℝ)
    (hp : Continuous fun q : (Fin dS → ℝ) × (Fin dM → ℝ) ↦ p q.1 q.2)
    (hf : Continuous fun q : (Fin dT → ℝ) × ℝ ↦ f q.1 q.2)
    (h0 : ∀ x i j, j ∉ nbr x i → f (t x j) (A x i j) = 0)
    (hs : Continuous s) (ht : Continuous t) (hA : Continuous A) :
    Continuous fun x i ↦ p (s x i) (∑ j ∈ nbr x i, f (t x j) (A x i j)) :=
  continuous_pi fun i ↦ hp.comp (((continuous_apply i).comp hs).prodMk
    ((continuous_finsetSum Finset.univ fun j _ ↦ hf.comp (((continuous_apply j).comp ht).prodMk
      ((continuous_apply j).comp ((continuous_apply i).comp hA)))).congr fun x ↦
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ h0 x i j hj).symm))

/-- Every layer state of `polyBipartiteMPNN m n L` is continuous on `StandardMILP m n`. -/
theorem continuous_polyBipartiteMPNN_layerStates (m n L l : ℕ) :
    Continuous (fun P : StandardMILP m n ↦ (polyBipartiteMPNN m n L).layerStates P l) := by
  let net := polyBipartiteMPNN m n L; induction l with
  | zero =>
    simp_rw [layerStates_zero]
    exact (continuous_pi fun i ↦ (continuous_polyBipartiteMPNN_p0 m n L).comp
      (continuous_consFeatureVec i)).prodMk (continuous_pi fun j ↦
        (continuous_polyBipartiteMPNN_q0 m n L).comp (continuous_varFeatureVec j))
  | succ l ih =>
    simp_rw [layerStates_succ]
    refine (continuous_bipartite_agg StandardMILP.varNeighbors StandardMILP.A _ _ (net.p l)
      (net.f l) (continuous_polyBipartiteMPNN_p m n L l) (continuous_polyBipartiteMPNN_f m n L l)
      (fun P i j hj ↦ by simp [net, not_not.mp fun h ↦ hj ((mem_varNeighbors_iff P i j).mpr h)])
      (continuous_fst.comp ih) (continuous_snd.comp ih) continuous_A).prodMk
      (continuous_bipartite_agg StandardMILP.consNeighbors (fun P j i ↦ P.A i j) _ _ (net.q l)
      (net.g l) (continuous_polyBipartiteMPNN_q m n L l) (continuous_polyBipartiteMPNN_g m n L l)
      (fun P j i hi ↦ by simp [net, not_not.mp fun h ↦ hi ((mem_consNeighbors_iff P j i).mpr h)])
      (continuous_snd.comp ih) (continuous_fst.comp ih) (continuous_pi fun j ↦ continuous_pi
        fun i ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_A)))

/-! ### Measurability of `lpOptVal` and `finiteMinNormOptSol` -/

private lemma continuous_dot_prod {m n : ℕ} {α : Type*} [TopologicalSpace α]
    (π : α → StandardMILP m n) (hπ : Continuous π) :
    Continuous (fun p : α × (Fin n → ℝ) ↦ (π p.1).c ⬝ᵥ p.2) :=
  continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp
    (continuous_c.comp (hπ.comp continuous_fst))).mul ((continuous_apply j).comp continuous_snd)

private lemma isClosed_isLPFeasible {m n : ℕ} :
    IsClosed {p : StandardMILP m n × (Fin n → ℝ) | p.1.IsLPFeasible p.2} := by
  let hb (j : Fin n) := (continuous_botEnc (m := m) j).comp (continuous_fst (Y := Fin n → ℝ))
  let ht (j : Fin n) := (continuous_topEnc (m := m) j).comp (continuous_fst (Y := Fin n → ℝ))
  have hbot (a : WithBot ℝ) (y : ℝ) : ((botEnc a).1 = false ∨ (botEnc a).2 ≤ y) ↔ a ≤ y := by
    cases a <;> simp [botEnc]
  have htop (a : WithTop ℝ) (y : ℝ) : ((topEnc a).1 = false ∨ y ≤ (topEnc a).2) ↔ y ≤ a := by
    cases a <;> simp [topEnc]
  rw [show {p : StandardMILP m n × (Fin n → ℝ) | p.1.IsLPFeasible p.2} =
      (⋂ i : Fin m, {p | (∑ j : Fin n, p.1.A i j * p.2 j) ≤ p.1.b i}) ∩
      (⋂ j : Fin n, {p | (botEnc (p.1.l j)).1 = false ∨ (botEnc (p.1.l j)).2 ≤ p.2 j}) ∩
      (⋂ j : Fin n, {p | (topEnc (p.1.u j)).1 = false ∨ p.2 j ≤ (topEnc (p.1.u j)).2}) from by
    ext ⟨P, x⟩
    simp only [isLPFeasible_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, hbot, htop,
      forall_and]; tauto]
  exact ((isClosed_iInter fun i ↦ isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_A.comp
      continuous_fst))).mul ((continuous_apply j).comp continuous_snd))
    ((continuous_apply i).comp (continuous_b.comp continuous_fst))).inter (isClosed_iInter fun j ↦
      (isClosed_eq (continuous_fst.comp (hb j)) continuous_const).union (isClosed_le
        (continuous_snd.comp (hb j)) ((continuous_apply j).comp continuous_snd)))).inter
    (isClosed_iInter fun j ↦ (isClosed_eq (continuous_fst.comp (ht j)) continuous_const).union
      (isClosed_le ((continuous_apply j).comp continuous_snd) (continuous_snd.comp (ht j))))

private def Box (n N : ℕ) : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ j, |x j| ≤ (N : ℝ)}
private lemma exists_mem_box {n : ℕ} (x : Fin n → ℝ) : ∃ N : ℕ, x ∈ Box n N :=
  let ⟨N, hN⟩ := exists_nat_gt (∑ j : Fin n, |x j|)
  ⟨N, fun j ↦ (single_le_sum (f := fun j' ↦ |x j'|) (fun _ _ ↦ abs_nonneg _)
    (mem_univ j)).trans hN.le⟩
private lemma isClosed_exists_box {n : ℕ} {α : Type*} [TopologicalSpace α] (N : ℕ)
    {S : Set (α × (Fin n → ℝ))} (hS : IsClosed S) :
    IsClosed {a : α | ∃ x ∈ Box n N, (a, x) ∈ S} := by
  have hcomp : CompactSpace (Box n N) := isCompact_iff_compactSpace.mp ((show Box n N =
      Set.univ.pi fun _ : Fin n ↦ Set.Icc (-(N : ℝ)) (N : ℝ) from by ext x; simp [Box, abs_le,
        Pi.le_def, forall_and]) ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [show {a : α | ∃ x ∈ Box n N, (a, x) ∈ S} =
      Prod.fst '' ((fun p : α × Box n N ↦ (p.1, p.2.1)) ⁻¹' S) from by
    ext a; simp only [mem_ofPred_eq, mem_image, mem_preimage, Prod.exists, Subtype.exists]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨a, x, hx, h, rfl⟩, fun ⟨_, x, hx, h, rfl⟩ ↦ ⟨x, hx, h⟩⟩]
  exact @isClosedMap_fst_of_compactSpace α (Box n N) _ _ hcomp _
    (hS.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- The LP optimal value `P ↦ P.lpOptVal` is Borel measurable on `StandardMILP m n`. -/
theorem measurable_lpOptVal {m n : ℕ} : Measurable (fun P : StandardMILP m n ↦ P.lpOptVal) := by
  refine measurable_of_Iio fun a ↦ ?_; induction a using EReal.rec with
  | bot => simp [Set.preimage]
  | top =>
    rw [show (fun P : StandardMILP m n ↦ P.lpOptVal) ⁻¹' Set.Iio ⊤ =
        ⋃ N : ℕ, {P : StandardMILP m n | ∃ x ∈ Box n N, P.IsLPFeasible x} from by
      ext P; simp only [mem_preimage, mem_Iio, lt_top_iff_ne_top, lpOptVal_def, ne_eq,
        subsetOptVal_eq_top_iff, ← Set.nonempty_iff_ne_empty, lpFeasibleSet_def, Set.Nonempty,
        mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨x, hx⟩ ↦ let ⟨N, hN⟩ := exists_mem_box x; ⟨N, x, hN, hx⟩,
        fun ⟨_, x, _, h⟩ ↦ ⟨x, h⟩⟩]
    exact MeasurableSet.iUnion fun N ↦ (isClosed_exists_box N isClosed_isLPFeasible).measurableSet
  | coe t =>
    rw [show (fun P : StandardMILP m n ↦ P.lpOptVal) ⁻¹' Set.Iio (t : EReal) = ⋃ N : ℕ, ⋃ k : ℕ,
        {P : StandardMILP m n | ∃ x ∈ Box n N, P.IsLPFeasible x ∧ P.c ⬝ᵥ x ≤ t - 1 / ((k : ℝ) + 1)}
      from by
      ext P; simp only [mem_preimage, mem_Iio, lpOptVal_def, subsetOptVal_def, sInf_lt_iff,
        mem_image, mem_lpFeasibleSet_iff, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hlt⟩ ↦ ?_, fun ⟨_, k, x, _, hx, hle⟩ ↦ ?_⟩
      · rw [EReal.coe_lt_coe_iff] at hlt; obtain ⟨N, hN⟩ := exists_mem_box x
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - P.c ⬝ᵥ x))
        have hk' : (1 : ℝ) / ((k : ℝ) + 1) ≤ t - P.c ⬝ᵥ x :=
          (div_le_comm₀ (by positivity) (sub_pos.mpr hlt)).mpr (by linarith)
        exact ⟨N, k, x, hN, hx, by linarith⟩
      · exact ⟨(P.c ⬝ᵥ x : ℝ), ⟨x, hx, rfl⟩, EReal.coe_lt_coe_iff.mpr
          (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun k ↦ (isClosed_exists_box N
      (isClosed_isLPFeasible.inter (isClosed_le (continuous_dot_prod id continuous_id)
        continuous_const))).measurableSet

/-- Canonical minimum-`ℓ₂`-norm LP optimal solution, zero-extended outside finite-LP instances. -/
noncomputable def finiteMinNormOptSol {m n : ℕ} (P : StandardMILP m n) : Fin n → ℝ :=
  if _ : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥ then minNormOptSol P else 0
lemma finiteMinNormOptSol_def {m n : ℕ} (P : StandardMILP m n) : finiteMinNormOptSol P =
    if _ : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥ then minNormOptSol P else 0 := by
  unfold finiteMinNormOptSol; rfl
lemma finiteMinNormOptSol_of_finite {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) : finiteMinNormOptSol P = minNormOptSol P := by
  rw [finiteMinNormOptSol_def]; exact dite_eq_left hfin
lemma finiteMinNormOptSol_of_not_finite {m n : ℕ} {P : StandardMILP m n}
    (hfin : ¬(P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥)) : finiteMinNormOptSol P = 0 := by
  rw [finiteMinNormOptSol_def]; exact dite_eq_right hfin

private lemma isLPOptimal_of_dot_le {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) {x : Fin n → ℝ} (hfeas : P.IsLPFeasible x)
    (hle : P.c ⬝ᵥ x ≤ P.lpOptVal.toReal) : P.IsLPOptimal x := by
  have hc_ge : P.lpOptVal.toReal ≤ P.c ⬝ᵥ x := by
    rw [lpOptVal_eq_coe_of_isLPOptimal (minNormOptSol_isLPOptimal hfin), EReal.toReal_coe]
    exact ((isLPOptimal_def _ _).mp (minNormOptSol_isLPOptimal hfin)).2 x hfeas
  rw [isLPOptimal_iff_dotProduct_eq_lpOptVal]
  exact ⟨hfeas, by rw [le_antisymm hle hc_ge, EReal.coe_toReal hfin.1 hfin.2]⟩
private lemma minNormOptSol_dot_le {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) : P.c ⬝ᵥ minNormOptSol P ≤ P.lpOptVal.toReal := by
  rw [lpOptVal_eq_coe_of_isLPOptimal (minNormOptSol_isLPOptimal hfin), EReal.toReal_coe]

private lemma measurable_of_finLP_box {m n : ℕ} {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {f : StandardMILP m n → ℝ} {G : StandardMILP m n → α}
    (hG : Measurable G) (hf0 : ∀ P, ¬(P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) → f P = 0)
    (hS : ∀ t : ℝ, ∃ S : Set (α × (Fin n → ℝ)), IsClosed S ∧
      ∀ P, (P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) → (f P ≤ t ↔ ∃ x : Fin n → ℝ, (G P, x) ∈ S)) :
    Measurable f := measurable_of_Iic fun t ↦ by
  obtain ⟨S, hS_cl, hiff⟩ := hS t
  let F := {P : StandardMILP m n | P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥}
  have hFm : MeasurableSet F := (measurable_lpOptVal (measurableSet_singleton ⊤).compl).inter
    (measurable_lpOptVal (measurableSet_singleton ⊥).compl)
  rw [show f ⁻¹' Set.Iic t = (F ∩ G ⁻¹' ⋃ N : ℕ, {q | ∃ x ∈ Box n N, (q, x) ∈ S}) ∪
      (if 0 ≤ t then Fᶜ else ∅) from by
    ext P; simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iUnion, F]
    by_cases hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥
    · rw [hiff P hfin]
      exact ⟨fun ⟨x, hx⟩ ↦ Or.inl ⟨hfin, let ⟨N, hN⟩ := exists_mem_box x; ⟨N, x, hN, hx⟩⟩,
        fun h ↦ h.elim (fun ⟨_, _, x, _, hx⟩ ↦ ⟨x, hx⟩) (fun h ↦ by split_ifs at h <;> simp_all)⟩
    · rw [hf0 P hfin]; split_ifs <;> simp [*]]
  exact (hFm.inter (hG (MeasurableSet.iUnion fun N ↦
    (isClosed_exists_box N hS_cl).measurableSet))).union (by
      split_ifs; exacts [hFm.compl, MeasurableSet.empty])

private lemma isClosed_lp_bounds {m n : ℕ} {α : Type*} [TopologicalSpace α]
    (g₁ g₂ : StandardMILP m n × α → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IsClosed {p : (StandardMILP m n × α) × (Fin n → ℝ) |
      p.1.1.IsLPFeasible p.2 ∧ p.1.1.c ⬝ᵥ p.2 ≤ g₁ p.1 ∧ ∑ j : Fin n, (p.2 j) ^ 2 ≤ g₂ p.1} :=
  (isClosed_isLPFeasible.preimage ((continuous_fst.comp continuous_fst).prodMk
    continuous_snd)).inter ((isClosed_le (continuous_dot_prod Prod.fst continuous_fst)
      (hg₁.comp continuous_fst)).inter (isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).pow 2) (hg₂.comp continuous_fst)))

private lemma measurable_minSqNorm {m n : ℕ} :
    Measurable (fun P : StandardMILP m n ↦ ∑ j : Fin n, (finiteMinNormOptSol P j) ^ 2) := by
  refine measurable_of_finLP_box (measurable_id.prodMk measurable_lpOptVal.ereal_toReal)
    (fun P hnf ↦ by simp [finiteMinNormOptSol_of_not_finite hnf]) fun t ↦ ⟨_, isClosed_lp_bounds
      Prod.snd (fun _ ↦ t) continuous_snd continuous_const, fun P hfin ↦ ?_⟩
  rw [finiteMinNormOptSol_of_finite hfin]
  exact ⟨fun hle ↦ ⟨minNormOptSol P, ((isLPOptimal_def _ _).mp
      (minNormOptSol_isLPOptimal hfin)).1, minNormOptSol_dot_le hfin, hle⟩,
    fun ⟨x, hfeas, hle_c, hle_sq⟩ ↦
      (minNormOptSol_sum_sq_le hfin (isLPOptimal_of_dot_le hfin hfeas hle_c)).trans hle_sq⟩

/-- Each coordinate `P ↦ finiteMinNormOptSol P k` is Borel measurable on `StandardMILP m n`. -/
theorem measurable_finiteMinNormOptSol {m n : ℕ} (k : Fin n) :
    Measurable (fun P : StandardMILP m n ↦ finiteMinNormOptSol P k) := by
  refine measurable_of_finLP_box (measurable_id.prodMk
    (measurable_lpOptVal.ereal_toReal.prodMk measurable_minSqNorm))
    (fun P hnf ↦ by simp [finiteMinNormOptSol_of_not_finite hnf]) fun a ↦ ⟨_,
      (isClosed_lp_bounds (fun p ↦ p.2.1) (fun p ↦ p.2.2) (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).inter
        (isClosed_le ((continuous_apply k).comp continuous_snd) (continuous_const (y := a))),
      fun P hfin ↦ ?_⟩
  rw [finiteMinNormOptSol_of_finite hfin]
  exact ⟨fun hka ↦ ⟨minNormOptSol P, ⟨((isLPOptimal_def _ _).mp
      (minNormOptSol_isLPOptimal hfin)).1, minNormOptSol_dot_le hfin, le_rfl⟩, hka⟩,
    fun ⟨x, ⟨hfeas, hle_c, hle_sq⟩, hxka⟩ ↦ by
      rwa [← eq_minNormOptSol_of_sum_sq_le hfin (isLPOptimal_of_dot_le hfin hfeas hle_c) hle_sq]⟩

/-- Coordinate `P ↦ minNormOptSol P.1 k` is Borel measurable on the finite-LP locus. -/
theorem measurable_minNormOptSol_subtype {m n : ℕ} (k : Fin n) :
    Measurable (fun P : {P : StandardMILP m n | P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥} ↦
      minNormOptSol P.1 k) := by
  rw [show (fun P : {P : StandardMILP m n | P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥} ↦
      minNormOptSol P.1 k) = fun P ↦ finiteMinNormOptSol P.1 k from
    funext fun P ↦ (congrFun (finiteMinNormOptSol_of_finite P.2) k).symm]
  exact (measurable_finiteMinNormOptSol k).comp measurable_subtype_coe

/-! ### Layerwise ReLU Approximation and Measurable-Dataset Theorem (`thm:sol`) -/

private lemma continuous_fin_append {a b : ℕ} :
    Continuous (fun p : (Fin a → ℝ) × (Fin b → ℝ) ↦ Fin.append p.1 p.2) :=
  continuous_pi fun k ↦ Fin.addCases (fun i ↦ ((continuous_apply i).comp continuous_fst).congr
    fun _ ↦ by simp) (fun j ↦ ((continuous_apply j).comp continuous_snd).congr fun _ ↦ by simp) k
private lemma fin_append_sub {a b : ℕ} (u₁ u₂ : Fin a → ℝ) (v₁ v₂ : Fin b → ℝ) :
    Fin.append u₁ v₁ - Fin.append u₂ v₂ = Fin.append (u₁ - u₂) (v₁ - v₂) :=
  funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
private lemma norm_toLp_append_le {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    ‖toLp 2 (Fin.append u v)‖ ≤ ‖toLp 2 u‖ + ‖toLp 2 v‖ := by
  have hsq : ‖toLp 2 (Fin.append u v)‖ ^ 2 = ‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  exact le_of_sq_le_sq (by rw [hsq]; nlinarith [norm_nonneg (toLp 2 u), norm_nonneg (toLp 2 v)])
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
private lemma norm_toLp_finOne (x : Fin 1 → ℝ) : ‖toLp 2 x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma exists_bound_on_compact {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {φ : α → ℝ} (hφ : Continuous φ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, φ a ≤ R :=
  let ⟨B, hB⟩ := hK.bddAbove_image hφ.continuousOn
  ⟨max B 0, le_max_right _ _, fun _ ha ↦ (hB (mem_image_of_mem φ ha)).trans (le_max_left _ _)⟩
private lemma exists_sum_norm_bound {α : Type*} [TopologicalSpace α] {ι d : ℕ} {K : Set α}
    (hK : IsCompact K) (f : α → Fin ι → Fin d → ℝ) (hf : ∀ i, Continuous (fun a ↦ f a i)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, ∑ i : Fin ι, ‖toLp 2 (f a i)‖ ≤ R :=
  exists_bound_on_compact hK (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_norm.comp ((continuous_toLp 2 _).comp (hf i)))
private lemma norm_toLp_le_sum {ι d : ℕ} {f : Fin ι → Fin d → ℝ} {R : ℝ}
    (hR : ∑ i : Fin ι, ‖toLp 2 (f i)‖ ≤ R) (i : Fin ι) : ‖toLp 2 (f i)‖ ≤ R :=
  (single_le_sum (f := fun j ↦ ‖toLp 2 (f j)‖) (fun _ _ ↦ norm_nonneg _) (mem_univ i)).trans hR
private lemma norm_sum_toLp_le {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → Fin d → ℝ} {B : ℝ}
    (h : ∑ i ∈ s, ‖toLp 2 (f i)‖ ≤ B) : ‖toLp 2 (∑ i ∈ s, f i)‖ ≤ B := by
  rw [toLp_sum]; exact (norm_sum_le _ _).trans h

private lemma exists_relu_mlp_approx_near_closedBall {dIn dOut : ℕ}
    (g : (Fin dIn → ℝ) → (Fin dOut → ℝ)) (hg : Continuous g) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (Φ : ANN) (_hin : Φ.inDim = dIn) (_hout : Φ.outDim = dOut), 0 < δ ∧ δ ≤ 1 ∧
      ∀ x x₀ : Fin dIn → ℝ, ‖toLp 2 x₀‖ ≤ R → ‖toLp 2 (x - x₀)‖ < δ →
        ‖toLp 2 (Φ.realizeAt relu _hin _hout x - g x₀)‖ < ε := by
  let R' := max R 0 + 1; let gE := fun z : EuclideanSpace ℝ (Fin dIn) ↦ toLp 2 (g z.ofLp)
  have hgE : Continuous gE := (continuous_toLp 2 _).comp (hg.comp (continuous_ofLp 2 _))
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0 :
    EuclideanSpace ℝ (Fin dIn)) R').uniformContinuousOn_of_continuous hgE.continuousOn)
    (ε / 2) (half_pos hε)
  have hnp : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, relu x = p.eval x := fun ⟨p, hp⟩ ↦ by
    have hp0 := Polynomial.eq_zero_of_infinite_isRoot p ((Set.Iio_infinite 0).mono fun x hx ↦
      (hp x).symm.trans (relu_eq_zero_of_nonpos (mem_Iio.mp hx).le))
    simpa [hp0, relu_eq_self_of_nonneg zero_le_one] using hp 1
  obtain ⟨_, W₁, b₁, W₂, b₂, hap⟩ := exists_singleHiddenLayerVec_approx_compact continuous_relu
    hnp (isCompact_closedBall 0 R') hgE.continuousOn (half_pos hε)
  refine ⟨min δ₀ 1, ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂, ANN.inDim_singleHiddenLayerVec _ _ _ _,
    ANN.outDim_singleHiddenLayerVec _ _ _ _, lt_min hδ₀ zero_lt_one, min_le_right _ _,
    fun x x₀ hx₀ hdx ↦ ?_⟩
  have hmem₀ : toLp 2 x₀ ∈ Metric.closedBall 0 R' := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
  have hmem : toLp 2 x ∈ Metric.closedBall 0 R' := by
    have ht := norm_add_le (toLp 2 x₀) (toLp 2 (x - x₀))
    rw [← toLp_add, add_sub_cancel] at ht; rw [Metric.mem_closedBall, dist_zero_right]
    linarith [le_max_left R 0, hdx.trans_le (min_le_right δ₀ 1)]
  have hap_x : ‖toLp 2 ((ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂).realizeAt relu
      (ANN.inDim_singleHiddenLayerVec _ _ _ _) (ANN.outDim_singleHiddenLayerVec _ _ _ _) x) -
      gE (toLp 2 x)‖ < ε / 2 := hap (toLp 2 x) hmem
  rw [toLp_sub]
  exact (sub_add_sub_cancel _ (gE (toLp 2 x)) _ ▸ norm_add_le _ _).trans_lt ((add_lt_add hap_x
    (huc _ hmem _ hmem₀ (by
      simpa [dist_eq_norm, ← toLp_sub] using hdx.trans_le (min_le_left δ₀ 1)))).trans_eq
    (add_halves ε))

private lemma exists_relu_pair_approx {d₁ d₂ dOut : ℕ}
    (fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ))
    (hfn : Continuous fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ fn p.1 p.2) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∃ fnHat : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ),
      IsReluMLPTwo fnHat ∧ ∀ x x₀ y y₀, ‖toLp 2 x₀‖ + ‖toLp 2 y₀‖ ≤ R →
        ‖toLp 2 (x - x₀)‖ + ‖toLp 2 (y - y₀)‖ < δ → ‖toLp 2 (fnHat x y - fn x₀ y₀)‖ < ε := by
  have hcL : Continuous (finLeft (m := d₁) (n := d₂)) := continuous_pi fun i ↦
    (continuous_apply (Fin.castAdd d₂ i)).congr fun z ↦ by
      rw [← Fin.append_left (finLeft z) (finRight z) i, append_finLeft_finRight]
  have hcR : Continuous (finRight (m := d₁) (n := d₂)) := continuous_pi fun j ↦
    (continuous_apply (Fin.natAdd d₁ j)).congr fun z ↦ by
      rw [← Fin.append_right (finLeft z) (finRight z) j, append_finLeft_finRight]
  obtain ⟨δ, Φ, hin, hout, hδ, _, hap⟩ := exists_relu_mlp_approx_near_closedBall
    (fun z : Fin (d₁ + d₂) → ℝ ↦ fn (finLeft z) (finRight z)) (hfn.comp (hcL.prodMk hcR)) R hε
  exact ⟨δ, hδ, fun a b ↦ Φ.realizeAt relu hin hout (Fin.append a b),
    (isReluMLPTwo_iff _).mpr ⟨Φ, hin, hout, fun _ _ ↦ rfl⟩, fun x x₀ y y₀ hR hd ↦ by
      simpa [finLeft_append, finRight_append] using hap (Fin.append x y) (Fin.append x₀ y₀)
        ((norm_toLp_append_le x₀ y₀).trans hR)
        (by rw [fin_append_sub]; exact (norm_toLp_append_le _ _).trans_lt hd)⟩

private lemma exists_agg_mlp_approx {m n a b dS dT dM dOut : ℕ} {K : Set (StandardMILP m n)}
    (hK : IsCompact K) (nbr : StandardMILP m n → Fin a → Finset (Fin b))
    (A : StandardMILP m n → Fin a → Fin b → ℝ) (RA : ℝ) (hRA : ∀ P ∈ K, ∀ i j, |A P i j| ≤ RA)
    (s₀ : StandardMILP m n → Fin a → Fin dS → ℝ) (hs : Continuous s₀)
    (t₀ : StandardMILP m n → Fin b → Fin dT → ℝ) (ht : Continuous t₀)
    (f₀ : (Fin dT → ℝ) → ℝ → Fin dM → ℝ) (hf : Continuous fun q : (Fin dT → ℝ) × ℝ ↦ f₀ q.1 q.2)
    (p₀ : (Fin dS → ℝ) → (Fin dM → ℝ) → Fin dOut → ℝ)
    (hp : Continuous fun q : (Fin dS → ℝ) × (Fin dM → ℝ) ↦ p₀ q.1 q.2) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ (fHat : (Fin dT → ℝ) → ℝ → Fin dM → ℝ)
        (pHat : (Fin dS → ℝ) → (Fin dM → ℝ) → Fin dOut → ℝ),
      IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ fHat t (e 0)) ∧ IsReluMLPTwo pHat ∧
      ∀ P ∈ K, ∀ (sP : Fin a → Fin dS → ℝ) (tP : Fin b → Fin dT → ℝ),
        (∀ i, ‖toLp 2 (sP i - s₀ P i)‖ < δ) → (∀ j, ‖toLp 2 (tP j - t₀ P j)‖ < δ) →
        ∀ i, ‖toLp 2 (pHat (sP i) (∑ j ∈ nbr P i, fHat (tP j) (A P i j)) -
          p₀ (s₀ P i) (∑ j ∈ nbr P i, f₀ (t₀ P j) (A P i j)))‖ < η := by
  obtain ⟨RS, _, hRS⟩ := exists_sum_norm_bound hK s₀ fun i ↦ (continuous_apply i).comp hs
  obtain ⟨RT, _, hRT⟩ := exists_sum_norm_bound hK t₀ fun j ↦ (continuous_apply j).comp ht
  obtain ⟨Rf, hRf_nn, hRf⟩ := exists_bound_on_compact ((isCompact_closedBall (0 : EuclideanSpace
    ℝ (Fin dT)) RT).prod isCompact_Icc) ((continuous_norm.comp ((continuous_toLp 2 _).comp
      hf)).comp ((continuous_ofLp 2 _).prodMap continuous_id))
  obtain ⟨δp, hδp, pHat, hp_mlp, hp_ap⟩ := exists_relu_pair_approx p₀ hp (RS + b * Rf) hη
  obtain ⟨δf, hδf, f₂, hf₂, hf_ap⟩ := exists_relu_pair_approx (d₁ := dT) (d₂ := 1)
    (fun t e ↦ f₀ t (e 0)) (hf.comp (continuous_fst.prodMk ((continuous_apply 0).comp
      continuous_snd))) (RT + RA) (ε := (δp / 2) / ((b : ℝ) + 1)) (by positivity)
  have hf_eq : (fun t (e : Fin 1 → ℝ) ↦ f₂ t (fun _ ↦ e 0)) = f₂ := funext fun t ↦ funext fun e ↦
    congrArg (f₂ t) (funext fun u ↦ congrArg e (Subsingleton.elim 0 u))
  refine ⟨min (δp / 2) δf, by positivity, fun t a ↦ f₂ t (fun _ ↦ a), pHat, hf_eq ▸ hf₂,
    hp_mlp, fun P hP sP tP hs_err ht_err i ↦ ?_⟩
  let msg := ∑ j ∈ nbr P i, f₂ (tP j) (fun _ ↦ A P i j)
  let msg₀ := ∑ j ∈ nbr P i, f₀ (t₀ P j) (A P i j)
  have hcard : ((nbr P i).card : ℝ) ≤ b :=
    Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin b))
  have hmsg₀ : ‖toLp 2 msg₀‖ ≤ (b : ℝ) * Rf := norm_sum_toLp_le (nbr P i)
    ((sum_le_card_nsmul (nbr P i) _ Rf fun j _ ↦ hRf (toLp 2 (t₀ P j), A P i j)
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using norm_toLp_le_sum (hRT P hP) j,
        abs_le.mp (hRA P hP i j)⟩).trans (by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hRf_nn))
  have hmsg_err : ‖toLp 2 (msg - msg₀)‖ < δp / 2 := by
    have hf_b : ∀ j ∈ nbr P i, ‖toLp 2 (f₂ (tP j) (fun _ ↦ A P i j) -
        f₀ (t₀ P j) (A P i j))‖ ≤ (δp / 2) / ((b : ℝ) + 1) := fun j _ ↦
      (hf_ap (tP j) (t₀ P j) (fun _ ↦ A P i j) (fun _ ↦ A P i j) (by
          simpa [norm_toLp_finOne] using add_le_add (norm_toLp_le_sum (hRT P hP) j) (hRA P hP i j))
        (by simpa [sub_self] using (ht_err j).trans_le (min_le_right _ _))).le
    rw [← sum_sub_distrib]
    have hlt : (b : ℝ) * ((δp / 2) / ((b : ℝ) + 1)) < δp / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [half_pos hδp]
    exact ((norm_sum_toLp_le (nbr P i) (sum_le_card_nsmul (nbr P i) _ _ hf_b)).trans_eq
      (nsmul_eq_mul _ _)).trans_lt
        ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_lt hlt)
  exact hp_ap (sP i) (s₀ P i) msg msg₀ (add_le_add (norm_toLp_le_sum (hRS P hP) i) hmsg₀)
    ((add_lt_add ((hs_err i).trans_le (min_le_left _ _)) hmsg_err).trans_eq (add_halves δp))

private lemma layerStates_congr_lt {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net₁ net₂ : BipartiteMPNN L dV dW mV mW dOut) {m n : ℕ} (P : StandardMILP m n) :
    ∀ k : ℕ, net₁.p0 = net₂.p0 → net₁.q0 = net₂.q0 → (∀ l < k, net₁.p l = net₂.p l ∧
      net₁.q l = net₂.q l ∧ net₁.f l = net₂.f l ∧ net₁.g l = net₂.g l) →
      net₁.layerStates P k = net₂.layerStates P k := fun k hp0 hq0 hlt ↦ by
  induction k with | zero => simp [layerStates_zero, hp0, hq0] | succ k ih =>
    obtain ⟨hp, hq, hf, hg⟩ := hlt k (Nat.lt_succ_self k)
    simp [layerStates_succ, ih fun l hl ↦ hlt l (Nat.lt_succ_of_lt hl), hp, hq, hf, hg]

private def IsMLPPrefix {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut) (k : ℕ) : Prop :=
  IsReluMLP net.p0 ∧ IsReluMLP net.q0 ∧ ∀ l < k, IsReluMLPTwo (net.p l) ∧
    IsReluMLPTwo (net.q l) ∧ IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0)) ∧
    IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))

private lemma exists_relu_mpnn_prefix_approx (m n L₀ : ℕ) {K : Set (StandardMILP m n)}
    (hK : IsCompact K) : ∀ k : ℕ, ∀ {η : ℝ}, 0 < η →
      ∃ net : BipartiteMPNN (L₀ + 1) (polyDV m n L₀) (polyDW m n L₀)
        (polyMV m n L₀) (polyMW m n L₀) 1, IsMLPPrefix net k ∧ ∀ P ∈ K,
          (∀ i : Fin m, ‖toLp 2 ((net.layerStates P k).1 i -
            ((polyBipartiteMPNN m n L₀).layerStates P k).1 i)‖ < η) ∧ (∀ j : Fin n,
          ‖toLp 2 ((net.layerStates P k).2 j -
            ((polyBipartiteMPNN m n L₀).layerStates P k).2 j)‖ < η)
  | 0, η, hη => by
    obtain ⟨RV0, _, hRV0⟩ := exists_sum_norm_bound hK consFeatureVec continuous_consFeatureVec
    obtain ⟨RW0, _, hRW0⟩ := exists_sum_norm_bound hK varFeatureVec continuous_varFeatureVec
    obtain ⟨_, Φp0, hinp, houtp, hδp0, _, hp0_ap⟩ := exists_relu_mlp_approx_near_closedBall
      (polyBipartiteMPNN m n L₀).p0 (continuous_polyBipartiteMPNN_p0 m n L₀) RV0 hη
    obtain ⟨_, Φq0, hinq, houtq, hδq0, _, hq0_ap⟩ := exists_relu_mlp_approx_near_closedBall
      (polyBipartiteMPNN m n L₀).q0 (continuous_polyBipartiteMPNN_q0 m n L₀) RW0 hη
    exact ⟨⟨Φp0.realizeAt relu hinp houtp, Φq0.realizeAt relu hinq houtq, 0, 0, 0, 0, 0⟩,
      ⟨(isReluMLP_def _).mpr ⟨Φp0, hinp, houtp, fun _ ↦ rfl⟩, (isReluMLP_def _).mpr
        ⟨Φq0, hinq, houtq, fun _ ↦ rfl⟩, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩, fun P hP ↦ by
      rw [layerStates_zero, layerStates_zero]
      exact ⟨fun i ↦ hp0_ap _ _ (norm_toLp_le_sum (hRV0 P hP) i) (by simpa using hδp0),
        fun j ↦ hq0_ap _ _ (norm_toLp_le_sum (hRW0 P hP) j) (by simpa using hδq0)⟩⟩
  | k + 1, η, hη => by
    let net₀ := polyBipartiteMPNN m n L₀
    have hck := continuous_polyBipartiteMPNN_layerStates m n L₀ k
    obtain ⟨RA, _, hRA⟩ := exists_bound_on_compact hK (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_A)).abs)
    have hRA_P (P : StandardMILP m n) (hP : P ∈ K) (i : Fin m) (j : Fin n) : |P.A i j| ≤ RA :=
      (single_le_sum (f := fun j' ↦ |P.A i j'|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans
        ((single_le_sum (f := fun i' ↦ ∑ j', |P.A i' j'|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans (hRA P hP))
    obtain ⟨δV, hδV, f_k, p_k, hf_mlp, hp_mlp, hp_upd⟩ := exists_agg_mlp_approx hK
      StandardMILP.varNeighbors StandardMILP.A RA hRA_P (fun P ↦ (net₀.layerStates P k).1)
      (continuous_fst.comp hck) (fun P ↦ (net₀.layerStates P k).2) (continuous_snd.comp hck)
      (net₀.f k) (continuous_polyBipartiteMPNN_f m n L₀ k) (net₀.p k)
      (continuous_polyBipartiteMPNN_p m n L₀ k) hη
    obtain ⟨δW, hδW, g_k, q_k, hg_mlp, hq_mlp, hq_upd⟩ := exists_agg_mlp_approx hK
      StandardMILP.consNeighbors (fun P j i ↦ P.A i j) RA (fun P hP j i ↦ hRA_P P hP i j)
      (fun P ↦ (net₀.layerStates P k).2) (continuous_snd.comp hck)
      (fun P ↦ (net₀.layerStates P k).1) (continuous_fst.comp hck) (net₀.g k)
      (continuous_polyBipartiteMPNN_g m n L₀ k) (net₀.q k)
      (continuous_polyBipartiteMPNN_q m n L₀ k) hη
    obtain ⟨netP, ⟨hp0P, hq0P, hprevMLP⟩, hprevErr⟩ :=
      exists_relu_mpnn_prefix_approx m n L₀ hK k (η := min δV δW) (lt_min hδV hδW)
    let net : BipartiteMPNN (L₀ + 1) (polyDV m n L₀) (polyDW m n L₀)
        (polyMV m n L₀) (polyMW m n L₀) 1 := ⟨netP.p0, netP.q0,
      fun l ↦ if h : l = k then h ▸ p_k else netP.p l,
      fun l ↦ if h : l = k then h ▸ q_k else netP.q l,
      fun l ↦ if h : l = k then h ▸ f_k else netP.f l,
      fun l ↦ if h : l = k then h ▸ g_k else netP.g l, netP.r⟩
    refine ⟨net, ⟨hp0P, hq0P, fun l hl ↦ ?_⟩, fun P hP ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
      · simp only [net, dite_eq_right hlt.ne]; exact hprevMLP l hlt
      · simpa [net] using ⟨hp_mlp, hq_mlp, hf_mlp, hg_mlp⟩
    · obtain ⟨hV_err, hW_err⟩ := hprevErr P hP
      rw [layerStates_succ, layerStates_succ,
        layerStates_congr_lt net netP P k rfl rfl fun l hl ↦ by simp [net, dite_eq_right hl.ne]]
      simp only [net]
      exact ⟨hp_upd P hP _ _ (fun i ↦ (hV_err i).trans_le (min_le_left _ _))
          (fun j ↦ (hW_err j).trans_le (min_le_left _ _)),
        hq_upd P hP _ _ (fun j ↦ (hW_err j).trans_le (min_le_right _ _))
          (fun i ↦ (hV_err i).trans_le (min_le_right _ _))⟩

/-- Measurable-dataset `minNormOptSol` approximation by ReLU bipartite MPNNs. -/
theorem thm_sol_measurable {m n : ℕ} (μ : MeasureTheory.Measure (StandardMILP m n))
    (D : Set (StandardMILP m n)) (hDm : MeasurableSet D) (hDfin : μ D < ⊤)
    (hDlp : ∀ P ∈ D, P.r = 0 ∧ P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
      net.IsMLP ∧
        μ {P ∈ D | δ < Real.sqrt (∑ j : Fin n, (net.eval P j 0 - minNormOptSol P j) ^ 2)} <
          ENNReal.ofReal ε := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨L, net, hmlp, _⟩ := thm_sol_finite ∅ (by simp) hδ
    refine ⟨L, _, _, _, _, net, hmlp, ?_⟩
    rw [show {P ∈ D | δ < Real.sqrt (∑ j : Fin 0, (net.eval P j 0 - minNormOptSol P j) ^ 2)} = ∅
      from by ext; simp [hδ.le], measure_empty]; exact ENNReal.ofReal_pos.mpr hε
  · let B (R : ℕ) := D ∩ {P | ∀ j : Fin n, |finiteMinNormOptSol P j| ≤ (R : ℝ)}
    have hBm (R : ℕ) : MeasurableSet (B R) := hDm.inter (by
      rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun j ↦
        (continuous_abs.measurable.comp (measurable_finiteMinNormOptSol j)) measurableSet_Iic)
    have hUnion : (⋃ R : ℕ, B R) = D := Set.Subset.antisymm
      (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) fun P hP ↦
      let ⟨R, hR⟩ := exists_mem_box (finiteMinNormOptSol P); mem_iUnion.mpr ⟨R, hP, hR⟩
    have htend := tendsto_measure_iInter_atTop (μ := μ)
      (fun R ↦ (hDm.diff (hBm R)).nullMeasurableSet) (fun _ _ hle P ⟨h1, h2⟩ ↦ ⟨h1,
        fun hB ↦ h2 ⟨hB.1, fun j ↦ (hB.2 j).trans (by exact_mod_cast hle)⟩⟩)
      ⟨0, ne_top_of_le_ne_top hDfin.ne (measure_mono Set.sdiff_subset)⟩
    rw [show (⋂ R : ℕ, D \ B R) = ∅ by rw [← Set.sdiff_iUnion, hUnion, Set.sdiff_self],
      measure_empty] at htend
    obtain ⟨R, hR_lt⟩ := (htend.eventually
      (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
    have hRn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let rInt := δ / (4 * Real.sqrt (n : ℝ)); have hrInt : 0 < rInt := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((R : ℝ) / rInt)
    let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N
    have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ by simp⟩
    let κ (P : StandardMILP m n) (j : Fin n) := ⌊finiteMinNormOptSol P j / rInt⌋
    let cPt (z : ℤ) := (z : ℝ) * rInt + rInt / 2
    have hκ_mem : ∀ P ∈ B R, κ P ∈ S := fun P hP ↦ Fintype.mem_piFinset.mpr fun j ↦ by
      obtain ⟨hL, hU⟩ := abs_le.mp (hP.2 j)
      refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, (Int.floor_lt.mpr ?_).le⟩
      · rw [Int.cast_neg, Int.cast_natCast, neg_le, ← neg_div]
        exact (div_le_div_of_nonneg_right (by linarith) hrInt.le).trans hN.le
      · rw [Int.cast_natCast]; exact (div_le_div_of_nonneg_right hU hrInt.le).trans_lt hN
    have hκ_rad (x : ℝ) : |x - cPt ⌊x / rInt⌋| ≤ rInt / 2 := by
      have := (le_div_iff₀ hrInt).mp (Int.floor_le (x / rInt))
      have := (div_lt_iff₀ hrInt).mp (Int.lt_floor_add_one (x / rInt))
      rw [abs_le]; constructor <;> dsimp [cPt] <;> linarith
    let A (τ : Fin n → ℤ) := B R ∩ {P | ∀ j, κ P j = τ j}
    have hA_disj : Pairwise fun τ₁ τ₂ ↦ Disjoint (A τ₁) (A τ₂) := fun _ _ hne ↦
      let ⟨j, hj⟩ := Function.ne_iff.mp hne
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ hj ((h1.2 j).symm.trans (h2.2 j))
    let ηCell := ENNReal.ofReal (ε / 2) / (S.card : ℝ≥0∞)
    have hK_each (τ : Fin n → ℤ) : ∃ Kτ ⊆ A τ, IsCompact Kτ ∧ μ (A τ \ Kτ) < ηCell :=
      ((hBm R).inter (by
        rw [show {P | ∀ j, κ P j = τ j} = ⋂ j, (fun P ↦ finiteMinNormOptSol P j / rInt) ⁻¹'
          Set.Ico (τ j : ℝ) (τ j + 1) from by ext P; simp [κ, Int.floor_eq_iff]]
        exact MeasurableSet.iInter fun j ↦ ((measurable_finiteMinNormOptSol j).div_const rInt)
          measurableSet_Ico)).exists_isCompact_sdiff_lt (ne_top_of_le_ne_top hDfin.ne
        (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)))
        (ne_of_gt (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
          (ENNReal.natCast_ne_top _)))
    choose Ksub hKsub_A hKsub_comp hKsub_lt using hK_each
    let K := ⋃ τ : S, Ksub τ.1
    have hK_comp : IsCompact K := isCompact_iUnion fun τ ↦ hKsub_comp τ.1
    have hK_sub_D : K ⊆ D := Set.iUnion_subset fun τ ↦
      (hKsub_A τ.1).trans (Set.inter_subset_left.trans Set.inter_subset_left)
    have hDK_meas : μ (D \ K) < ENNReal.ofReal ε := by
      have hDK_sub : D \ K ⊆ (D \ B R) ∪ ⋃ τ : S, (A τ.1 \ Ksub τ.1) := fun P ⟨hPD, hPK⟩ ↦ by
        by_cases hPB : P ∈ B R
        · exact Or.inr (mem_iUnion.mpr ⟨⟨κ P, hκ_mem P hPB⟩, ⟨hPB, fun _ ↦ rfl⟩,
            fun hKτ ↦ hPK (mem_iUnion.mpr ⟨⟨κ P, _⟩, hKτ⟩)⟩)
        · exact Or.inl ⟨hPD, hPB⟩
      have h2 := (measure_iUnion_fintype_le (μ := μ) fun τ : S ↦ A τ.1 \ Ksub τ.1).trans
        ((sum_le_card_nsmul Finset.univ _ ηCell fun τ _ ↦ (hKsub_lt τ.1).le).trans_eq (by
          simp only [card_univ, Fintype.card_coe, nsmul_eq_mul, ηCell]
          exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hS_pos.ne')
            (ENNReal.natCast_ne_top _)))
      simpa [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] using
        ((measure_mono hDK_sub).trans (measure_union_le _ _)).trans_lt
          (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) hR_lt h2)
    let s (P : StandardMILP m n) (j : Fin n) : ℝ :=
      if h : ∃ τ : S, P ∈ Ksub τ.1 then cPt ((Classical.choose h).1 j) else 0
    have hs_eq {τ : S} {P} (hPτ : P ∈ Ksub τ.1) : s P = fun j ↦ cPt (τ.1 j) := by
      have hex : ∃ τ' : S, P ∈ Ksub τ'.1 := ⟨τ, hPτ⟩
      have heq : Classical.choose hex = τ := Subtype.ext (by_contra fun hne ↦ Set.disjoint_left.mp
        (hA_disj hne) (hKsub_A _ (Classical.choose_spec hex)) (hKsub_A _ hPτ))
      funext j; dsimp only [s]; rw [dite_eq_left hex, heq]
    have hs_err : ∀ P ∈ K, ∀ j : Fin n, |s P j - minNormOptSol P j| ≤ rInt / 2 := fun P hPK j ↦ by
      obtain ⟨τ, hPτ⟩ := mem_iUnion.mp hPK
      rw [hs_eq hPτ, ← congrFun (finiteMinNormOptSol_of_finite (hDlp P (hK_sub_D hPK)).2) j]
      dsimp only; rw [← (hKsub_A τ.1 hPτ).2 j, abs_sub_comm]; exact hκ_rad _
    have hsK_cont : Continuous (fun x : K × Fin n ↦ s x.1.1 x.2) := by
      rw [continuous_iff_isClosed]; intro F hF
      rw [show (fun x : K × Fin n ↦ s x.1.1 x.2) ⁻¹' F = ⋃ p ∈ {p : S × Fin n |
          cPt (p.1.1 p.2) ∈ F}, (Subtype.val ⁻¹' Ksub p.1.1) ×ˢ {p.2} from by
        ext ⟨⟨P, hPK⟩, j⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff,
          mem_ofPred_eq, exists_prop]
        exact ⟨fun hm ↦ let ⟨τ, hPτ⟩ := mem_iUnion.mp hPK
          ⟨(τ, j), by rwa [← congrFun (hs_eq hPτ) j], hPτ, rfl⟩,
          fun ⟨⟨τ, _⟩, _, hPτ, rfl⟩ ↦ by rwa [congrFun (hs_eq hPτ) j]⟩]
      exact (Set.toFinite _).isClosed_biUnion fun p _ ↦
        ((hKsub_comp p.1.1).isClosed.preimage continuous_subtype_val).prod isClosed_singleton
    let L₀ := 2 * (m + n); let net₀ := polyBipartiteMPNN m n L₀
    let readVec (P : StandardMILP m n) (j : Fin n) := toLp 2
      (Fin.append (∑ i, (net₀.layerStates P (L₀ + 1)).1 i) (Fin.append
        (∑ j', (net₀.layerStates P (L₀ + 1)).2 j') ((net₀.layerStates P (L₀ + 1)).2 j)))
    have hcont_L := continuous_polyBipartiteMPNN_layerStates m n L₀ (L₀ + 1)
    have hst : Continuous fun p : K ↦ net₀.layerStates p.1 (L₀ + 1) :=
      hcont_L.comp continuous_subtype_val
    have hread_cont : Continuous (fun x : K × Fin n ↦ readVec x.1.1 x.2) :=
      continuous_prod_of_discrete_right.mpr fun j ↦ (continuous_toLp 2 _).comp
        (continuous_fin_append.comp ((continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).comp (continuous_fst.comp hst)).prodMk (continuous_fin_append.comp
          ((continuous_finsetSum Finset.univ fun j' _ ↦ (continuous_apply j').comp
            (continuous_snd.comp hst)).prodMk ((continuous_apply j).comp
              (continuous_snd.comp hst))))))
    let Z := Set.range (fun x : K × Fin n ↦ readVec x.1.1 x.2)
    have hK_sp : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    let q : K × Fin n → Z := fun x ↦ ⟨readVec x.1.1 x.2, x, rfl⟩
    let r₀ : Z → ℝ := fun z ↦ s (Classical.choose z.2).1.1 (Classical.choose z.2).2
    have hr₀_eq (x : K × Fin n) : r₀ (q x) = s x.1.1 x.2 := by
      rcases x with ⟨⟨P₁, hP₁⟩, j₁⟩; let x₂ := Classical.choose (q ⟨⟨P₁, hP₁⟩, j₁⟩).2
      have hof := congrArg WithLp.ofLp (Classical.choose_spec (q ⟨⟨P₁, hP₁⟩, j₁⟩).2)
      have h23 := congrArg finRight hof; simp only [readVec, q, finRight_append] at h23
      obtain ⟨hc, hv, hcol⟩ := polyBipartiteMPNN_injective
        (by simpa only [readVec, q, ofLp_toLp, finLeft_append] using congrArg finLeft hof)
        (by simpa only [finLeft_append] using congrArg finLeft h23)
        (by simpa only [finRight_append] using congrArg finRight h23)
      have hsol := minNormOptSol_eq_of_bipartiteWL_eq (by omega : m + n + m + n ≤ L₀) hc hv
        (hDlp x₂.1.1 (hK_sub_D x₂.1.2)).2 hcol
      obtain ⟨τ₂, hPτ₂⟩ := mem_iUnion.mp x₂.1.2; obtain ⟨τ₁, hPτ₁⟩ := mem_iUnion.mp hP₁
      have hk : κ x₂.1.1 x₂.2 = κ P₁ j₁ := by
        simp only [κ]; rw [finiteMinNormOptSol_of_finite (hDlp _ (hK_sub_D x₂.1.2)).2,
          finiteMinNormOptSol_of_finite (hDlp P₁ (hK_sub_D hP₁)).2, hsol]
      change s x₂.1.1 x₂.2 = s P₁ j₁
      rw [congrFun (hs_eq hPτ₂) x₂.2, congrFun (hs_eq hPτ₁) j₁, ← (hKsub_A τ₂.1 hPτ₂).2 x₂.2,
        ← (hKsub_A τ₁.1 hPτ₁).2 j₁, hk]
    have hr₀_cont : Continuous r₀ := continuous_iff_isClosed.mpr fun F hF ↦ by
      rw [show r₀ ⁻¹' F = q '' ((fun x : K × Fin n ↦ s x.1.1 x.2) ⁻¹' F) from by
        ext ⟨_, x, rfl⟩; simp only [mem_preimage, mem_image]
        exact ⟨fun h ↦ ⟨x, by rwa [← hr₀_eq x], rfl⟩, fun ⟨x', hx', hqx⟩ ↦ by
          rwa [show r₀ (q x) = r₀ (q x') from congrArg r₀ hqx.symm, hr₀_eq x']⟩]
      exact ((hF.preimage hsK_cont).isCompact.image (hread_cont.subtype_mk _)).isClosed
    obtain ⟨rExt, hrExt⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hread_cont).isClosed
      ⟨r₀, hr₀_cont⟩
    obtain ⟨RV, _, hRV⟩ := exists_sum_norm_bound hK_comp (fun P i ↦
      (net₀.layerStates P (L₀ + 1)).1 i) fun i ↦ (continuous_apply i).comp
        (continuous_fst.comp hcont_L)
    obtain ⟨RW, _, hRW⟩ := exists_sum_norm_bound hK_comp (fun P j ↦
      (net₀.layerStates P (L₀ + 1)).2 j) fun j ↦ (continuous_apply j).comp
        (continuous_snd.comp hcont_L)
    let rFlat (z : Fin (polyDV m n L₀ (L₀ + 1) + (polyDW m n L₀ (L₀ + 1) +
        polyDW m n L₀ (L₀ + 1))) → ℝ) (_ : Fin 1) := rExt (toLp 2 z)
    obtain ⟨δr, Φr, hinr, houtr, hδr, _, hr_ap⟩ := exists_relu_mlp_approx_near_closedBall rFlat
      (continuous_pi fun _ ↦ rExt.continuous.comp (continuous_toLp 2 _)) (RV + RW + RW) hrInt
    let η := δr / ((m : ℝ) + 2 * (n : ℝ) + 2)
    obtain ⟨netP, ⟨hp0P, hq0P, hprevMLP⟩, hprevErr⟩ :=
      exists_relu_mpnn_prefix_approx m n L₀ hK_comp (L₀ + 1) (η := η) (by positivity)
    let net : BipartiteMPNN (L₀ + 1) (polyDV m n L₀) (polyDW m n L₀)
        (polyMV m n L₀) (polyMW m n L₀) 1 := ⟨netP.p0, netP.q0, netP.p, netP.q, netP.f, netP.g,
      fun a b c ↦ Φr.realizeAt relu hinr houtr (Fin.append a (Fin.append b c))⟩
    have hmlp : net.IsMLP := (isMLP_def net).mpr ⟨hp0P, hq0P, fun l hl ↦ (hprevMLP l hl).1,
      fun l hl ↦ (hprevMLP l hl).2.1, fun l hl ↦ (hprevMLP l hl).2.2.1,
      fun l hl ↦ (hprevMLP l hl).2.2.2,
      (isReluMLPThree_iff _).mpr ⟨Φr, hinr, houtr, fun _ _ _ ↦ rfl⟩⟩
    have happrox : ∀ P ∈ K, ∀ j : Fin n, |net.eval P j 0 - rExt (readVec P j)| < rInt :=
        fun P hP j ↦ by
      obtain ⟨hV_err, hW_err⟩ := hprevErr P hP
      let sP := (netP.layerStates P (L₀ + 1)).1; let tP := (netP.layerStates P (L₀ + 1)).2
      let s₀ := (net₀.layerStates P (L₀ + 1)).1; let t₀ := (net₀.layerStates P (L₀ + 1)).2
      have hsum_err {ι d : ℕ} {a b : Fin ι → Fin d → ℝ} (h : ∀ i, ‖toLp 2 (a i - b i)‖ < η) :
          ‖toLp 2 ((∑ i, a i) - ∑ i, b i)‖ ≤ (ι : ℝ) * η := by
        rw [← sum_sub_distrib]
        exact norm_sum_toLp_le Finset.univ ((sum_le_sum fun i _ ↦ (h i).le).trans_eq (by simp))
      have hVs := hsum_err hV_err; have hWs := hsum_err hW_err
      have hlt_sum : (m : ℝ) * η + (n : ℝ) * η + η < δr := by
        rw [show (m : ℝ) * η + (n : ℝ) * η + η = ((m : ℝ) + n + 1) * (δr / (m + 2 * n + 2)) by
          dsimp [η]; ring, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      let vP := Fin.append (∑ i, sP i) (Fin.append (∑ j', tP j') (tP j))
      let v₀ := Fin.append (∑ i, s₀ i) (Fin.append (∑ j', t₀ j') (t₀ j))
      have hR : ‖toLp 2 v₀‖ ≤ RV + RW + RW := by
        linarith [norm_toLp_append_le (∑ i, s₀ i) (Fin.append (∑ j', t₀ j') (t₀ j)),
          norm_toLp_append_le (∑ j', t₀ j') (t₀ j), norm_sum_toLp_le Finset.univ (hRV P hP),
          norm_sum_toLp_le Finset.univ (hRW P hP), norm_toLp_le_sum (hRW P hP) j]
      have hD : ‖toLp 2 (vP - v₀)‖ < δr := by
        dsimp only [vP, v₀]; rw [fin_append_sub, fin_append_sub]
        linarith [norm_toLp_append_le ((∑ i, sP i) - ∑ i, s₀ i)
            (Fin.append ((∑ j', tP j') - ∑ j', t₀ j') (tP j - t₀ j)),
          norm_toLp_append_le ((∑ j', tP j') - ∑ j', t₀ j') (tP j - t₀ j), hW_err j]
      have hdiff := hr_ap vP v₀ hR hD; rw [norm_toLp_finOne] at hdiff
      simpa only [eval_def, layerStates_congr_lt net netP P (L₀ + 1) rfl rfl
        fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, net, rFlat, readVec, vP, v₀, Pi.sub_apply] using hdiff
    refine ⟨L₀ + 1, _, _, _, _, net, hmlp, (measure_mono ?_).trans_lt hDK_meas⟩
    intro P ⟨hPD, hPgt⟩; refine ⟨hPD, fun hPK ↦ ?_⟩
    have hcoord (j : Fin n) : |net.eval P j 0 - minNormOptSol P j| < 2 * rInt := by
      have h1 := happrox P hPK j
      rw [show rExt (readVec P j) = s P j from
        (congrArg (fun f : C(Z, ℝ) ↦ f (q (⟨P, hPK⟩, j))) hrExt).trans (hr₀_eq _)] at h1
      linarith [(hs_err P hPK j).trans_lt (half_lt_self hrInt),
        abs_sub_le (net.eval P j 0) (s P j) (minNormOptSol P j)]
    have hsq (j : Fin n) : (net.eval P j 0 - minNormOptSol P j) ^ 2 < (2 * rInt) ^ 2 :=
      sq_lt_sq' (by linarith [abs_lt.mp (hcoord j)]) (abs_lt.mp (hcoord j)).2
    refine lt_asymm hPgt ((Real.sqrt_lt' hδ).mpr (lt_trans (sum_lt_sum (fun j _ ↦ (hsq j).le)
      ⟨⟨0, hn⟩, mem_univ _, hsq ⟨0, hn⟩⟩) ?_))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (n : ℝ) * (2 * rInt) ^ 2 = δ ^ 2 / 4 by
      dsimp [rInt]; field_simp [hRn.ne', Nat.cast_ne_zero.mpr hn.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring]
    nlinarith [sq_pos_of_pos hδ]

/-! ### Necessity Counterexamples for Omitted Hypotheses of `thm:sol` and Non-Vacuity Witness -/

/-- Infeasible `1 × 1` LP (`x₀ ≤ -1` and `x₀ ≥ 0`). -/
def infeasibleLP : StandardMILP 1 1 where
  c := ![1]; A := Matrix.of ![![1]]; b := ![-1]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0; hr := Nat.zero_le 1

/-- Unbounded-below `0 × 1` LP (`min -x₀` subject to `x₀ ≥ 0`). -/
def unboundedLP : StandardMILP 0 1 where
  c := ![-1]; A := 0; b := 0
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0; hr := Nat.zero_le 1

/-- An infeasible LP admits no optimal solution in `ℝ^n`. -/
theorem not_exists_isLPOptimal_infeasible : ¬ ∃ x : Fin 1 → ℝ, infeasibleLP.IsLPOptimal x := by
  rintro ⟨x, hx⟩
  rw [isLPOptimal_def, isLPFeasible_iff] at hx
  have h1 := hx.1.1 0
  have h2 := (hx.1.2 0).1
  simp only [infeasibleLP, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_fin_one, one_mul, WithBot.coe_le_coe] at h1 h2
  linarith

/-- An unbounded-below LP admits no optimal solution in `ℝ^n`. -/
theorem not_exists_isLPOptimal_unbounded : ¬ ∃ x : Fin 1 → ℝ, unboundedLP.IsLPOptimal x := by
  rintro ⟨x, hx⟩
  rw [isLPOptimal_def] at hx
  let x' : Fin 1 → ℝ := ![max (x 0) 0 + 1]
  have hx' : unboundedLP.IsLPFeasible x' := by
    rw [isLPFeasible_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    fin_cases j
    have hge : ((0 : ℝ) : WithBot ℝ) ≤ ((x' 0 : ℝ) : WithBot ℝ) :=
      WithBot.coe_le_coe.mpr (by dsimp [x']; linarith [le_max_right (x 0) 0])
    simpa [unboundedLP, x'] using hge
  have hle := hx.2 x' hx'
  simp only [unboundedLP, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, neg_mul, one_mul,
    x'] at hle
  linarith [le_max_left (x 0) 0]

private noncomputable def infRayLP (k : ℕ) : StandardMILP 1 1 where
  c := ![1]
  A := Matrix.of ![![-(1 / ((k : ℝ) + 1))]]
  b := ![-((k : ℝ) + 1)]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ)
  u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0
  hr := Nat.zero_le 1

private lemma infRayLP_injective : Function.Injective infRayLP := by
  intro k₁ k₂ h
  have hb := congrFun (congrArg StandardMILP.b h) 0
  simp only [infRayLP, Matrix.cons_val_zero, neg_inj, add_left_inj, Nat.cast_inj] at hb
  exact hb

private lemma infRayLP_isLPFeasible_iff (k : ℕ) (x : Fin 1 → ℝ) :
    (infRayLP k).IsLPFeasible x ↔ ((k : ℝ) + 1) ^ 2 ≤ x 0 := by
  rw [isLPFeasible_iff]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [infRayLP, Pi.le_def, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_fin_one, WithBot.coe_le_coe, le_top, and_true]
  constructor
  · rintro ⟨hA, _⟩
    have hmul : (k : ℝ) + 1 ≤ (1 / ((k : ℝ) + 1)) * x 0 := by linarith
    have hdiv : (k : ℝ) + 1 ≤ x 0 / ((k : ℝ) + 1) := by
      simpa [one_div, div_eq_inv_mul, mul_comm] using hmul
    rw [le_div_iff₀ hk] at hdiv
    nlinarith
  · intro hx
    have hx0 : 0 ≤ x 0 := by nlinarith
    have hdiv : (k : ℝ) + 1 ≤ x 0 / ((k : ℝ) + 1) := (le_div_iff₀ hk).mpr (by nlinarith)
    have hmul : (k : ℝ) + 1 ≤ (1 / ((k : ℝ) + 1)) * x 0 := by
      simpa [one_div, div_eq_inv_mul, mul_comm] using hdiv
    exact ⟨by linarith, hx0⟩

private lemma infRayLP_props (k : ℕ) :
    (infRayLP k).r = 0 ∧
      ((infRayLP k).lpOptVal ≠ ⊤ ∧ (infRayLP k).lpOptVal ≠ ⊥) ∧
      minNormOptSol (infRayLP k) 0 = ((k : ℝ) + 1) ^ 2 := by
  let x₀ : Fin 1 → ℝ := ![((k : ℝ) + 1) ^ 2]
  have hx₀_opt : (infRayLP k).IsLPOptimal x₀ := by
    rw [isLPOptimal_def, infRayLP_isLPFeasible_iff]
    refine ⟨le_rfl, fun x' hx' ↦ ?_⟩
    rw [infRayLP_isLPFeasible_iff] at hx'
    simpa [infRayLP, dotProduct, Fin.sum_univ_one, x₀] using hx'
  have hval : (infRayLP k).lpOptVal = ((((k : ℝ) + 1) ^ 2 : ℝ) : EReal) := by
    simpa [infRayLP, dotProduct, Fin.sum_univ_one, x₀] using
      lpOptVal_eq_coe_of_isLPOptimal hx₀_opt
  have hfin : (infRayLP k).lpOptVal ≠ ⊤ ∧ (infRayLP k).lpOptVal ≠ ⊥ := by
    rw [hval]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hopt_min := minNormOptSol_isLPOptimal hfin
  have hx_ge : ((k : ℝ) + 1) ^ 2 ≤ minNormOptSol (infRayLP k) 0 :=
    (infRayLP_isLPFeasible_iff k _).mp ((isLPOptimal_def _ _).mp hopt_min).1
  have hx_le : minNormOptSol (infRayLP k) 0 ≤ ((k : ℝ) + 1) ^ 2 := by
    have h2 := ((isLPOptimal_def _ _).mp hopt_min).2 x₀
      ((infRayLP_isLPFeasible_iff k x₀).mpr le_rfl)
    simpa [infRayLP, dotProduct, Fin.sum_univ_one, x₀] using h2
  exact ⟨rfl, hfin, le_antisymm hx_le hx_ge⟩

private lemma norm_toLp_le_sum_abs {d : ℕ} (x : Fin d → ℝ) :
    ‖toLp 2 x‖ ≤ ∑ i : Fin d, |x i| := by
  have hx : toLp 2 x = ∑ i : Fin d, toLp 2 (Pi.single i (x i)) := by
    rw [← toLp_sum]
    congr 1
    ext j
    simp
  rw [hx]
  refine (norm_sum_le Finset.univ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ j : Fin d, ‖(Pi.single i (x i) : Fin d → ℝ) j‖ ^ 2) = (x i) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (mem_univ i) hi
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma norm_apply_le_toLp {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ ‖toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  simpa [Real.norm_eq_abs, sq_abs] using
    (single_le_sum (f := fun j : Fin d ↦ (x j) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))

private lemma norm_toLp_castVec {m n : ℕ} (h : m = n) (x : Fin n → ℝ) :
    ‖toLp 2 (castVec h x)‖ = ‖toLp 2 x‖ := by
  subst h; rfl

private lemma exists_affine_norm_bound_affineLayer {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ x : Fin dIn → ℝ, ‖toLp 2 (L.eval x)‖ ≤ M * ‖toLp 2 x‖ + B := by
  let M : ℝ := ∑ i : Fin dOut, ∑ j : Fin dIn, |L.weight i j|
  let B : ℝ := ‖toLp 2 L.bias‖
  refine ⟨M, B, sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _, norm_nonneg _,
    fun x ↦ ?_⟩
  rw [AffineLayer.eval_def, toLp_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_toLp_le_sum_abs (L.weight *ᵥ x)).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_apply_le_toLp x j) (abs_nonneg _)

private lemma exists_affine_norm_bound_annChain :
    ∀ {dIn dOut : ℕ} (c : ANNChain dIn dOut),
      ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
        ∀ x : Fin dIn → ℝ, ‖toLp 2 (c.realize relu x)‖ ≤ M * ‖toLp 2 x‖ + B
  | _, _, ANNChain.single L => by
    simpa [ANNChain.realize_single] using exists_affine_norm_bound_affineLayer L
  | _, _, ANNChain.cons head tail => by
    obtain ⟨M₁, B₁, hM₁, hB₁, hhead⟩ := exists_affine_norm_bound_affineLayer head
    obtain ⟨M₂, B₂, hM₂, hB₂, htail⟩ := exists_affine_norm_bound_annChain tail
    refine ⟨M₂ * M₁, M₂ * B₁ + B₂, mul_nonneg hM₂ hM₁, by positivity, fun x ↦ ?_⟩
    rw [ANNChain.realize_cons]
    have hact : ‖toLp 2 (multidimAct relu (head.eval x))‖ ≤ ‖toLp 2 (head.eval x)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
      simp only [multidimAct_apply, Real.norm_eq_abs, sq_abs]
      rw [relu_def]
      rcases le_total (head.eval x i) 0 with hle | hle
      · rw [max_eq_right hle]; simp [sq_nonneg]
      · rw [max_eq_left hle]
    have h1 : ‖toLp 2 (head.eval x)‖ ≤ M₁ * ‖toLp 2 x‖ + B₁ := hhead x
    calc
      ‖toLp 2 (tail.realize relu (multidimAct relu (head.eval x)))‖
          ≤ M₂ * ‖toLp 2 (multidimAct relu (head.eval x))‖ + B₂ := htail _
      _ ≤ M₂ * (M₁ * ‖toLp 2 x‖ + B₁) + B₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hact.trans h1) hM₂) le_rfl
      _ = (M₂ * M₁) * ‖toLp 2 x‖ + (M₂ * B₁ + B₂) := by ring

private lemma exists_affine_norm_bound_isReluMLP {dIn dOut : ℕ}
    {fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLP fn) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ x : Fin dIn → ℝ, ‖toLp 2 (fn x)‖ ≤ M * ‖toLp 2 x‖ + B := by
  rw [isReluMLP_def] at hfn
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := hfn
  obtain ⟨M, B, hM, hB, hc⟩ := exists_affine_norm_bound_annChain c
  refine ⟨M, B, hM, hB, fun x ↦ ?_⟩
  rw [hΦ x, ANN.realizeAt_def, ANN.realize_mk, norm_toLp_castVec hout.symm]
  simpa [norm_toLp_castVec hin] using hc (castVec hin x)

private lemma exists_affine_norm_bound_isReluMLPTwo {d₁ d₂ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLPTwo fn) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ x y, ‖toLp 2 (fn x y)‖ ≤ M * (‖toLp 2 x‖ + ‖toLp 2 y‖) + B := by
  rw [isReluMLPTwo_iff] at hfn
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := hfn
  obtain ⟨M, B, hM, hB, hc⟩ := exists_affine_norm_bound_annChain c
  refine ⟨M, B, hM, hB, fun x y ↦ ?_⟩
  rw [hΦ x y, ANN.realizeAt_def, ANN.realize_mk, norm_toLp_castVec hout.symm]
  have h1 : ‖toLp 2 (c.realize relu (castVec hin (Fin.append x y)))‖ ≤
      M * ‖toLp 2 (Fin.append x y)‖ + B := by
    simpa [norm_toLp_castVec hin] using hc (castVec hin (Fin.append x y))
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (norm_toLp_append_le x y) hM) le_rfl)

private lemma exists_affine_norm_bound_isReluMLPThree {d₁ d₂ d₃ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin d₃ → ℝ) → (Fin dOut → ℝ)}
    (hfn : IsReluMLPThree fn) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ x y w, ‖toLp 2 (fn x y w)‖ ≤ M * (‖toLp 2 x‖ + ‖toLp 2 y‖ + ‖toLp 2 w‖) + B := by
  rw [isReluMLPThree_iff] at hfn
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := hfn
  obtain ⟨M, B, hM, hB, hc⟩ := exists_affine_norm_bound_annChain c
  refine ⟨M, B, hM, hB, fun x y w ↦ ?_⟩
  rw [hΦ x y w, ANN.realizeAt_def, ANN.realize_mk, norm_toLp_castVec hout.symm]
  have h1 : ‖toLp 2 (c.realize relu (castVec hin (Fin.append x (Fin.append y w))))‖ ≤
      M * ‖toLp 2 (Fin.append x (Fin.append y w))‖ + B := by
    simpa [norm_toLp_castVec hin] using hc (castVec hin (Fin.append x (Fin.append y w)))
  have hnorm : ‖toLp 2 (Fin.append x (Fin.append y w))‖ ≤
      ‖toLp 2 x‖ + ‖toLp 2 y‖ + ‖toLp 2 w‖ := by
    linarith [norm_toLp_append_le x (Fin.append y w), norm_toLp_append_le y w]
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hnorm hM) le_rfl)

private lemma infRayLP_mpnn_linear_bound {L : ℕ} {dV dW mV mW : ℕ → ℕ}
    (net : BipartiteMPNN L dV dW mV mW 1) (hmlp : net.IsMLP) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ k : ℕ, |net.eval (infRayLP k) 0 0| ≤ M * ((k : ℝ) + 1) + B := by
  rw [isMLP_def] at hmlp
  obtain ⟨hp0, hq0, hp, hq, hf, hg, hr⟩ := hmlp
  have hstates : ∀ l ≤ L, ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ k : ℕ, ‖toLp 2 ((net.layerStates (infRayLP k) l).1 0)‖ ≤ M * ((k : ℝ) + 1) + B ∧
        ‖toLp 2 ((net.layerStates (infRayLP k) l).2 0)‖ ≤ M * ((k : ℝ) + 1) + B := by
    intro l
    induction l with
    | zero =>
      intro _
      obtain ⟨Mp, Bp, hMp, hBp, hp_bd⟩ := exists_affine_norm_bound_isReluMLP hp0
      obtain ⟨Mq, Bq, hMq, hBq, hq_bd⟩ := exists_affine_norm_bound_isReluMLP hq0
      refine ⟨max Mp Mq, max Bp (Mq * 2 + Bq), le_max_of_le_left hMp, le_max_of_le_left hBp,
        fun k ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcons : ‖toLp 2 (consFeatureVec (infRayLP k) 0)‖ ≤ (k : ℝ) + 1 := by
        rw [consFeatureVec_def, norm_toLp_finOne]
        have hb : (infRayLP k).b 0 = -((k : ℝ) + 1) := rfl
        rw [hb, abs_neg, abs_of_pos hk_pos]
      have hvar : ‖toLp 2 (varFeatureVec (infRayLP k) 0)‖ ≤ 2 := by
        refine (norm_toLp_le_sum_abs _).trans ?_
        rw [Fin.sum_univ_six, varFeatureVec_def,
          varFeatureEncode_apply_zero, varFeatureEncode_apply_one,
          varFeatureEncode_apply_two, varFeatureEncode_apply_three,
          varFeatureEncode_apply_four, varFeatureEncode_apply_five]
        have hc0 : (infRayLP k).c 0 = 1 := rfl
        have hl0 : (infRayLP k).l 0 = ((0 : ℝ) : WithBot ℝ) := rfl
        have hu0 : (infRayLP k).u 0 = (⊤ : WithTop ℝ) := rfl
        have hr0 : (infRayLP k).r = 0 := rfl
        rw [hc0, hl0, hu0, hr0]
        simp only [WithBot.recBotCoe_coe, WithTop.recTopCoe_top, id_eq, Nat.not_lt_zero]
        norm_num
      rw [layerStates_zero]
      constructor
      · refine (hp_bd _).trans (add_le_add (mul_le_mul (le_max_left Mp Mq) hcons
          (norm_nonneg _) (le_max_of_le_left hMp)) (le_max_left _ _))
      · have h1 := (hq_bd _).trans (add_le_add (mul_le_mul_of_nonneg_left hvar hMq) le_rfl)
        have h2 : Mq * 2 + Bq ≤ max Bp (Mq * 2 + Bq) := le_max_right _ _
        have h3 : 0 ≤ max Mp Mq * ((k : ℝ) + 1) :=
          mul_nonneg (le_max_of_le_left hMp) hk_pos.le
        linarith
    | succ l ih =>
      intro hl
      have hlt : l < L := hl
      obtain ⟨Ms, Bs, hMs, hBs, ihs⟩ := ih hlt.le
      obtain ⟨Mp, Bp, hMp, hBp, hp_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hp l hlt)
      obtain ⟨Mq, Bq, hMq, hBq, hq_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hq l hlt)
      obtain ⟨Mf, Bf, hMf, hBf, hf_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hf l hlt)
      obtain ⟨Mg, Bg, hMg, hBg, hg_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hg l hlt)
      let M₁ := max (Mp * (Ms + Mf * Ms)) (Mq * (Ms + Mg * Ms))
      let B₁ := max (Mp * (Bs + Mf * (Bs + 1) + Bf) + Bp)
        (Mq * (Bs + Mg * (Bs + 1) + Bg) + Bq)
      refine ⟨M₁, B₁, le_max_of_le_left (by positivity), le_max_of_le_left (by positivity),
        fun k ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hne : (infRayLP k).A 0 0 ≠ 0 := by
        simp only [infRayLP, Matrix.of_apply, Matrix.cons_val_fin_one,
          ne_eq, neg_eq_zero, one_div, inv_eq_zero]
        exact hk_pos.ne'
      have hA_le : |(infRayLP k).A 0 0| ≤ 1 := by
        simp only [infRayLP, Matrix.of_apply, Matrix.cons_val_fin_one,
          abs_neg, one_div, abs_inv]
        rw [abs_of_pos hk_pos]
        exact inv_le_one_of_one_le₀ (by linarith)
      have hvn : (infRayLP k).varNeighbors 0 = {0} := by
        ext j; fin_cases j; simp [hne]
      have hcn : (infRayLP k).consNeighbors 0 = {0} := by
        ext i; fin_cases i; simp [hne]
      obtain ⟨ihV, ihW⟩ := ihs k
      have hf_k : ‖toLp 2 (net.f l ((net.layerStates (infRayLP k) l).2 0)
          ((infRayLP k).A 0 0))‖ ≤ (Mf * Ms) * ((k : ℝ) + 1) + (Mf * (Bs + 1) + Bf) := by
        have h1 := hf_bd ((net.layerStates (infRayLP k) l).2 0) (fun _ ↦ (infRayLP k).A 0 0)
        rw [norm_toLp_finOne] at h1
        have h2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).2 0)‖ + |(infRayLP k).A 0 0| ≤
            Ms * ((k : ℝ) + 1) + (Bs + 1) := by linarith
        calc
          ‖toLp 2 (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0))‖
              ≤ Mf * (Ms * ((k : ℝ) + 1) + (Bs + 1)) + Bf :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hMf) le_rfl)
          _ = (Mf * Ms) * ((k : ℝ) + 1) + (Mf * (Bs + 1) + Bf) := by ring
      have hg_k : ‖toLp 2 (net.g l ((net.layerStates (infRayLP k) l).1 0)
          ((infRayLP k).A 0 0))‖ ≤ (Mg * Ms) * ((k : ℝ) + 1) + (Mg * (Bs + 1) + Bg) := by
        have h1 := hg_bd ((net.layerStates (infRayLP k) l).1 0) (fun _ ↦ (infRayLP k).A 0 0)
        rw [norm_toLp_finOne] at h1
        have h2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).1 0)‖ + |(infRayLP k).A 0 0| ≤
            Ms * ((k : ℝ) + 1) + (Bs + 1) := by linarith
        calc
          ‖toLp 2 (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0))‖
              ≤ Mg * (Ms * ((k : ℝ) + 1) + (Bs + 1)) + Bg :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hMg) le_rfl)
          _ = (Mg * Ms) * ((k : ℝ) + 1) + (Mg * (Bs + 1) + Bg) := by ring
      rw [layerStates_succ]
      constructor
      · dsimp only
        rw [hvn, Finset.sum_singleton]
        have hp1 := hp_bd ((net.layerStates (infRayLP k) l).1 0)
          (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0))
        have hp2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).1 0)‖ +
            ‖toLp 2 (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0))‖ ≤
            (Ms + Mf * Ms) * ((k : ℝ) + 1) + (Bs + Mf * (Bs + 1) + Bf) := by linarith
        calc
          ‖toLp 2 (net.p l ((net.layerStates (infRayLP k) l).1 0)
              (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0)))‖
              ≤ Mp * ((Ms + Mf * Ms) * ((k : ℝ) + 1) + (Bs + Mf * (Bs + 1) + Bf)) + Bp :=
            hp1.trans (add_le_add (mul_le_mul_of_nonneg_left hp2 hMp) le_rfl)
          _ = (Mp * (Ms + Mf * Ms)) * ((k : ℝ) + 1) +
              (Mp * (Bs + Mf * (Bs + 1) + Bf) + Bp) := by ring
          _ ≤ M₁ * ((k : ℝ) + 1) + B₁ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hk_pos.le) (le_max_left _ _)
      · dsimp only
        rw [hcn, Finset.sum_singleton]
        have hq1 := hq_bd ((net.layerStates (infRayLP k) l).2 0)
          (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0))
        have hq2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).2 0)‖ +
            ‖toLp 2 (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0))‖ ≤
            (Ms + Mg * Ms) * ((k : ℝ) + 1) + (Bs + Mg * (Bs + 1) + Bg) := by linarith
        calc
          ‖toLp 2 (net.q l ((net.layerStates (infRayLP k) l).2 0)
              (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0)))‖
              ≤ Mq * ((Ms + Mg * Ms) * ((k : ℝ) + 1) + (Bs + Mg * (Bs + 1) + Bg)) + Bq :=
            hq1.trans (add_le_add (mul_le_mul_of_nonneg_left hq2 hMq) le_rfl)
          _ = (Mq * (Ms + Mg * Ms)) * ((k : ℝ) + 1) +
              (Mq * (Bs + Mg * (Bs + 1) + Bg) + Bq) := by ring
          _ ≤ M₁ * ((k : ℝ) + 1) + B₁ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le)
              (le_max_right _ _)
  obtain ⟨Ms, Bs, hMs, hBs, hL⟩ := hstates L le_rfl
  obtain ⟨Mr, Br, hMr, hBr, hr_bd⟩ := exists_affine_norm_bound_isReluMLPThree hr
  refine ⟨3 * (Mr * Ms), 3 * (Mr * Bs) + Br, by positivity, by positivity, fun k ↦ ?_⟩
  obtain ⟨hV, hW⟩ := hL k
  have hev := hr_bd (∑ i : Fin 1, (net.layerStates (infRayLP k) L).1 i)
    (∑ j' : Fin 1, (net.layerStates (infRayLP k) L).2 j')
    ((net.layerStates (infRayLP k) L).2 0)
  rw [← eval_def, norm_toLp_finOne] at hev
  simp only [Fin.sum_univ_one] at hev
  have hsum : ‖toLp 2 ((net.layerStates (infRayLP k) L).1 0)‖ +
      ‖toLp 2 ((net.layerStates (infRayLP k) L).2 0)‖ +
      ‖toLp 2 ((net.layerStates (infRayLP k) L).2 0)‖ ≤
      3 * (Ms * ((k : ℝ) + 1) + Bs) := by linarith
  calc
    |net.eval (infRayLP k) 0 0|
        ≤ Mr * (3 * (Ms * ((k : ℝ) + 1) + Bs)) + Br :=
      hev.trans (add_le_add (mul_le_mul_of_nonneg_left hsum hMr) le_rfl)
    _ = (3 * (Mr * Ms)) * ((k : ℝ) + 1) + (3 * (Mr * Bs) + Br) := by ring

/-- Necessity of `μ D < ∞` in `thm:sol`: when `μ` is counting measure on an infinite family of
`1 × 1` LPs whose minimum-norm optimal solutions grow quadratically in `k` while node features grow
linearly, every ReLU `BipartiteMPNN` incurs error `> 1` on a set of infinite measure. -/
theorem not_thm_sol_infinite_measure :
    ∃ (μ : MeasureTheory.Measure (StandardMILP 1 1)) (D : Set (StandardMILP 1 1)),
      MeasurableSet D ∧
      (∀ P ∈ D, P.r = 0 ∧ P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) ∧
      ∀ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
        net.IsMLP →
          ¬ (μ {P ∈ D | 1 < Real.sqrt (∑ j : Fin 1, (net.eval P j 0 - minNormOptSol P j) ^ 2)} <
            ENNReal.ofReal 1) := by
  let μ : MeasureTheory.Measure (StandardMILP 1 1) := Measure.count
  let D : Set (StandardMILP 1 1) := Set.range infRayLP
  refine ⟨μ, D, (Set.countable_range infRayLP).measurableSet, ?_,
    fun L dV dW mV mW net hmlp hlt ↦ ?_⟩
  · rintro P ⟨k, rfl⟩
    exact ⟨(infRayLP_props k).1, (infRayLP_props k).2.1⟩
  · obtain ⟨M, B, hM, hB, hbd⟩ := infRayLP_mpnn_linear_bound net hmlp
    obtain ⟨K, hK⟩ := exists_nat_gt (M + B + 2)
    let E := {P ∈ D | 1 < Real.sqrt (∑ j : Fin 1, (net.eval P j 0 - minNormOptSol P j) ^ 2)}
    have hsub : infRayLP '' Set.Ici K ⊆ E := by
      rintro P ⟨k, hk, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      have hk1 : M + B + 2 < (k : ℝ) + 1 := by
        have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hev := hbd k
      have hsol := (infRayLP_props k).2.2
      have hdiff : 1 < |net.eval (infRayLP k) 0 0 - minNormOptSol (infRayLP k) 0| := by
        have hle_abs : net.eval (infRayLP k) 0 0 ≤ M * ((k : ℝ) + 1) + B :=
          (le_abs_self _).trans hev
        have hM_le : M * ((k : ℝ) + 1) ≤ (M + B + 2) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
        have hB_le : B ≤ B * ((k : ℝ) + 1) := le_mul_of_one_le_right hB (by linarith)
        have hquad : M * ((k : ℝ) + 1) + B + 1 < ((k : ℝ) + 1) ^ 2 := by
          nlinarith
        rw [hsol]
        exact lt_abs.mpr (Or.inr (by linarith))
      simpa only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hdiff
    have hinf : E.Infinite :=
      ((Set.Ici_infinite K).image infRayLP_injective.injOn).mono hsub
    have htop : μ E = ⊤ := Measure.count_apply_infinite hinf
    rw [htop] at hlt
    exact (not_top_lt hlt).elim

/-- Concrete `2 × 2` LP instance witnessing joint non-vacuity of `thm_obj` and `thm_sol`. -/
noncomputable def nonvacuityLP : StandardMILP 2 2 where
  c := ![1, 1]
  A := Matrix.of ![![-2, -1], ![-1, -2]]
  b := ![-3 / 2, -3 / 2]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ)
  u := fun _ ↦ ((2 : ℝ) : WithTop ℝ)
  r := 0
  hr := Nat.zero_le 2

private lemma nonvacuityLP_isLPFeasible_iff (x : Fin 2 → ℝ) :
    nonvacuityLP.IsLPFeasible x ↔
      3 / 2 ≤ 2 * x 0 + x 1 ∧ 3 / 2 ≤ x 0 + 2 * x 1 ∧
        0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [isLPFeasible_iff]
  simp only [nonvacuityLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.le_def,
    Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithBot.coe_le_coe, WithTop.coe_le_coe]
  exact ⟨fun ⟨⟨hA0, hA1⟩, h0, h1⟩ ↦ ⟨by linarith, by linarith, h0.1, h0.2, h1.1, h1.2⟩,
    fun ⟨hc0, hc1, h0l, h0u, h1l, h1u⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩⟩

private lemma nonvacuityLP_dot (x : Fin 2 → ℝ) : nonvacuityLP.c ⬝ᵥ x = x 0 + x 1 := by
  simp [nonvacuityLP, dotProduct, Fin.sum_univ_two]

private lemma nonvacuityLP_props :
    nonvacuityLP.r = 0 ∧
      nonvacuityLP.lpOptVal = ((1 : ℝ) : EReal) ∧
      minNormOptSol nonvacuityLP = ![1 / 2, 1 / 2] := by
  have hopt : nonvacuityLP.IsLPOptimal ![1 / 2, 1 / 2] := by
    rw [isLPOptimal_def]
    refine ⟨(nonvacuityLP_isLPFeasible_iff _).mpr (by norm_num), fun x' hx' ↦ ?_⟩
    obtain ⟨hc0, hc1, _⟩ := (nonvacuityLP_isLPFeasible_iff x').mp hx'
    rw [nonvacuityLP_dot, nonvacuityLP_dot]
    norm_num
    linarith
  have hval : nonvacuityLP.lpOptVal = ((1 : ℝ) : EReal) := by
    have hv := lpOptVal_eq_coe_of_isLPOptimal hopt
    rwa [nonvacuityLP_dot, show (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 +
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = 1 by norm_num] at hv
  have hfin : nonvacuityLP.lpOptVal ≠ ⊤ ∧ nonvacuityLP.lpOptVal ≠ ⊥ := by
    rw [hval]
    exact ⟨EReal.coe_ne_top 1, EReal.coe_ne_bot 1⟩
  have hsol : minNormOptSol nonvacuityLP = ![1 / 2, 1 / 2] := by
    have hm := minNormOptSol_isLPOptimal hfin
    rw [isLPOptimal_def] at hm
    obtain ⟨hc0, hc1, _⟩ := (nonvacuityLP_isLPFeasible_iff _).mp hm.1
    have hle := hm.2 ![1 / 2, 1 / 2] ((nonvacuityLP_isLPFeasible_iff _).mpr (by norm_num))
    rw [nonvacuityLP_dot, nonvacuityLP_dot] at hle
    norm_num at hle
    ext j
    fin_cases j <;> simp <;> linarith
  exact ⟨rfl, hval, hsol⟩

/-- Joint non-vacuity witness for `thm_obj`, `thm_sol_finite`, and `thm_sol_measurable` on a
nontrivial `2 × 2` LP with unique fractional canonical solution `(1 / 2, 1 / 2)`. -/
theorem thm_obj_and_sol_nonvacuity_witness :
    nonvacuityLP.r = 0 ∧
      nonvacuityLP.lpOptVal = ((1 : ℝ) : EReal) ∧
      minNormOptSol nonvacuityLP = ![1 / 2, 1 / 2] ∧
      (∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
        net.IsMLP ∧ |(∑ j : Fin 2, net.eval nonvacuityLP j 0) - 1| < 1 / 8) ∧
      (∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
        net.IsMLP ∧
          Real.sqrt (∑ j : Fin 2, (net.eval nonvacuityLP j 0 - minNormOptSol nonvacuityLP j) ^ 2) <
            1 / 8) ∧
      (∃ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
        net.IsMLP ∧
          Measure.dirac nonvacuityLP {P ∈ ({nonvacuityLP} : Set (StandardMILP 2 2)) |
            1 / 8 < Real.sqrt (∑ j : Fin 2, (net.eval P j 0 - minNormOptSol P j) ^ 2)} <
              ENNReal.ofReal (1 / 8)) := by
  obtain ⟨hr, hval, hsol⟩ := nonvacuityLP_props
  have hfin : nonvacuityLP.r = 0 ∧ nonvacuityLP.lpOptVal ≠ ⊤ ∧ nonvacuityLP.lpOptVal ≠ ⊥ := by
    rw [hval]
    exact ⟨hr, EReal.coe_ne_top 1, EReal.coe_ne_bot 1⟩
  let Dfin : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := {⟨(2, 2), nonvacuityLP⟩}
  have hDfin : ∀ x ∈ Dfin, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥ := by
    intro x hx
    simp only [Dfin, Finset.mem_singleton] at hx
    subst hx
    exact hfin
  obtain ⟨L₁, net₁, hmlp₁, hobj⟩ := thm_obj Dfin hDfin (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨L₂, net₂, hmlp₂, hsolf⟩ := thm_sol_finite Dfin hDfin (by norm_num : (0 : ℝ) < 1 / 8)
  let Dset : Set (StandardMILP 2 2) := {nonvacuityLP}
  have hDmeas : MeasurableSet Dset := measurableSet_singleton nonvacuityLP
  have hDlt : Measure.dirac nonvacuityLP Dset < ⊤ := by simp [Dset]
  have hDlp : ∀ P ∈ Dset, P.r = 0 ∧ P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥ := by
    rintro P rfl
    exact hfin
  obtain ⟨L₃, dV, dW, mV, mW, net₃, hmlp₃, hsolm⟩ :=
    thm_sol_measurable (Measure.dirac nonvacuityLP) Dset hDmeas hDlt hDlp
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 1 / 8)
  have hobj' := hobj ⟨(2, 2), nonvacuityLP⟩ (Finset.mem_singleton.mpr rfl)
  rw [hval, EReal.toReal_coe] at hobj'
  exact ⟨hr, hval, hsol, ⟨L₁, net₁, hmlp₁, hobj'⟩,
    ⟨L₂, net₂, hmlp₂, hsolf ⟨(2, 2), nonvacuityLP⟩ (Finset.mem_singleton.mpr rfl)⟩,
    ⟨L₃, dV, dW, mV, mW, net₃, hmlp₃, hsolm⟩⟩

end Papers.arxiv_2512_09355
