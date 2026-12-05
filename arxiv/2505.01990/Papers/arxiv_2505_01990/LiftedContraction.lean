module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.LiftedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contraction of the Lifted Vertex-Resampling Operator (`claim:contr`)

Formalizes the contraction estimates for the lifted vertex-resampling operator (`claim:contr`,
`anti.tex:60-62, 92-121`) and the Case-1 witness showing that the leading vertex permutation
maps individual subspaces $W'_{A, B}$ across the $S_n$-orbit while preserving the graded spaces
$W_{\le D}$ and $W_{> D}$, for Ansh Nagda and Prasad Raghavendra, *On optimal distinguishers
for Planted Clique* (`arXiv:2505.01990`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `noiseOp_liftedChainNoPerm_apply_WSubspace`, `claim_contr_noPerm`: exact
  $p^{(|V(A)| + |B|)/2}$-contraction of $T^*_p : W'_{A, B} \to W_{A, B}$.
* `claim_contr_WLeq`, `claim_contr_WGt`: invariance of $W_{\le D}$ and
  $p^{(D + 1)/2}$-contraction of $T^*$ on $W_{> D}$.
* `claim_contr_counterexample_with_perm`: compiling witness showing $T^* w \notin W_{A, B}$ for
  a single-edge character $w \in W'_{A, \emptyset}$ on $n = 3$ vertices.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability Cslib.BitString
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Contraction (`claim:contr`) and Case-1 Witness -/

section Contraction

/-- Single-bit action of vertex resampling on a $(pq)$-biased character (`anti.tex:98-102`,
correcting the minor typo $x_i - p \mapsto x_i - q$ and $1 - p \mapsto 1 - q$). -/
private theorem bit_resample_pBiasedBitChar {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) :
    (1 - p) * pBiasedBitChar (p * q) false + p * pBiasedBitChar (p * q) b =
      Real.sqrt (p * (1 - q) / (1 - p * q)) * pBiasedBitChar q b := by
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q < 1 := (mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1pq : 0 < 1 - p * q := sub_pos.mpr hpq1
  have hs1 : Real.sqrt (p * q * (1 - p * q)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hpq0 h1pq)).ne'
  have hs2 : Real.sqrt (q * (1 - q)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hq0 h1q)).ne'
  have hsq : Real.sqrt (p * (1 - q) / (1 - p * q)) * Real.sqrt (p * q * (1 - p * q)) =
      p * Real.sqrt (q * (1 - q)) := by
    rw [← Real.sqrt_mul (by positivity),
      show p * (1 - q) / (1 - p * q) * (p * q * (1 - p * q)) = p ^ 2 * (q * (1 - q)) by
        field_simp [h1pq.ne'],
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
  cases b
  · simp only [pBiasedBitChar_eq_div, Bool.false_eq_true, ↓reduceIte]
    field_simp [hs1, hs2]
    linear_combination q * hsq
  · simp only [pBiasedBitChar_eq_div, Bool.false_eq_true, ↓reduceIte]
    field_simp [hs1, hs2]
    linear_combination -(1 - q) * hsq

/-- Relative-density bound on a coordinate subset $V$: if $h \ge 0$ depends only on coordinates
in $V$, then $\mathbb{E}_{\mathrm{Ber}(q)^{\otimes n}}[h] \le p^{-|V|}
\mathbb{E}_{\mathrm{Ber}(pq)^{\otimes n}}[h]$ (`anti.tex:114-116`). -/
private theorem bernoulliAverage_le_inv_pow_mul_of_dependsOn {n : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {V : Finset (Fin n)} {h : (Fin n → Bool) → ℝ}
    (hnn : ∀ x, 0 ≤ h x) (hdep : ∀ x y, (∀ v ∈ V, x v = y v) → h x = h y) :
    Cslib.BitString.bernoulliAverage q h ≤
      p⁻¹ ^ V.card * Cslib.BitString.bernoulliAverage (p * q) h := by
  classical
  -- Marginalize any `bernoulliAverage r h` to a sum over `u : V → Bool` using `extend u`.
  let extend : (V → Bool) → (Fin n → Bool) := fun u i ↦ if hi : i ∈ V then u ⟨i, hi⟩ else false
  have hmarg (r : ℝ) :
      Cslib.BitString.bernoulliAverage r h =
        ∑ u : V → Bool, (∏ v : V, if u v = true then r else 1 - r) * h (extend u) := by
    let proj : (Fin n → Bool) → (V → Bool) := fun x v ↦ x v.1
    rw [Cslib.BitString.bernoulliAverage]
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun u _ ↦ ?_
    have hfib (x : Fin n → Bool) (hx : proj x = u) :
        Cslib.BitString.bernoulliWeight r x * h x =
          ((∏ v : V, if u v = true then r else 1 - r) * h (extend u)) *
            ∏ i ∈ Vᶜ, if x i = true then r else 1 - r := by
      have hheq : h x = h (extend u) := by
        refine hdep x (extend u) fun v hv ↦ ?_
        have := congrFun hx ⟨v, hv⟩
        simpa [proj, extend, hv] using this
      have hwt : Cslib.BitString.bernoulliWeight r x =
          (∏ v : V, if u v = true then r else 1 - r) *
            ∏ i ∈ Vᶜ, if x i = true then r else 1 - r := by
        rw [Cslib.BitString.bernoulliWeight, ← prod_mul_prod_compl V]
        congr 1
        rw [← Finset.prod_attach V]
        refine prod_congr rfl fun v _ ↦ ?_
        have := congrFun hx v
        simpa [proj] using congrArg (fun b ↦ if b = true then r else 1 - r) this
      rw [hheq, hwt]; ring
    have hsum_fib : ∑ x ∈ univ.filter (fun x ↦ proj x = u),
          Cslib.BitString.bernoulliWeight r x * h x =
        ((∏ v : V, if u v = true then r else 1 - r) * h (extend u)) *
          ∑ x ∈ univ.filter (fun x ↦ proj x = u), ∏ i ∈ Vᶜ, if x i = true then r else 1 - r := by
      rw [mul_sum]
      exact sum_congr rfl fun x hx ↦ hfib x (mem_filter.mp hx).2
    rw [hsum_fib]
    have hcompl_sum : (∑ x ∈ univ.filter (fun x ↦ proj x = u),
        ∏ i ∈ Vᶜ, (if x i = true then r else 1 - r)) = 1 := by
      let Vc : Finset (Fin n) := Vᶜ
      have hbij : (∑ x ∈ univ.filter (fun x ↦ proj x = u),
            ∏ i ∈ Vc, (if x i = true then r else 1 - r)) =
          ∑ y : Vc → Bool, ∏ i : Vc, (if y i = true then r else 1 - r) := by
        refine sum_bij (fun x _ i ↦ x i.1) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          funext j
          by_cases hj : j ∈ V
          · have h1 := congrFun (mem_filter.mp hx₁).2 ⟨j, hj⟩
            have h2 := congrFun (mem_filter.mp hx₂).2 ⟨j, hj⟩
            exact h1.trans h2.symm
          · exact congrFun heq ⟨j, mem_compl.mpr hj⟩
        · intro y _
          refine ⟨fun j ↦ if hj : j ∈ V then u ⟨j, hj⟩ else y ⟨j, mem_compl.mpr hj⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            funext v; simp [proj, v.2]
          · funext i
            have hi : i.1 ∉ V := mem_compl.mp i.2
            simp [hi]
        · intro x _
          rw [← Finset.prod_attach Vc]
          rfl
      change (∑ x ∈ univ.filter (fun x ↦ proj x = u),
        ∏ i ∈ Vc, (if x i = true then r else 1 - r)) = 1
      rw [hbij, ← Fintype.prod_sum (fun (_ : Vc) b ↦ if b = true then r else 1 - r)]
      refine prod_eq_one fun _ _ ↦ ?_
      rw [Fintype.sum_bool]
      simp
    rw [hcompl_sum, mul_one]
  rw [hmarg q, hmarg (p * q), mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  have hbit (v : V) :
      (if u v = true then q else 1 - q) ≤ p⁻¹ * (if u v = true then p * q else 1 - p * q) := by
    cases u v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : 1 - q ≤ 1 - p * q := by nlinarith
      have h2 : 1 ≤ p⁻¹ := (one_le_inv₀ hp0).mpr hp1
      nlinarith [mul_le_of_le_one_left hq0 hp1]
    · simp only [↓reduceIte]
      field_simp [hp0.ne']
      exact le_rfl
  have hprod : (∏ v : V, if u v = true then q else 1 - q) ≤
      p⁻¹ ^ V.card * ∏ v : V, if u v = true then p * q else 1 - p * q := by
    calc (∏ v : V, if u v = true then q else 1 - q)
        ≤ ∏ v : V, (p⁻¹ * if u v = true then p * q else 1 - p * q) := by
          refine prod_le_prod₀ (fun v _ ↦ ?_) (fun v _ ↦ hbit v)
          cases u v <;> simp <;> linarith
      _ = (∏ _v : V, p⁻¹) * ∏ v : V, if u v = true then p * q else 1 - p * q := prod_mul_distrib
      _ = p⁻¹ ^ V.card * ∏ v : V, if u v = true then p * q else 1 - p * q := by
          rw [prod_const, card_univ, Fintype.card_coe]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprod (hnn (extend u))

/-- Exact action of the unpermuted lifted operator $T^*_p$ on $w \in W'_{A, B}$
(`anti.tex:93-107`). -/
theorem noiseOp_liftedChainNoPerm_apply_WSubspace {n : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {A : Finset (Edge n)} {B : Finset (Fin n)} (hvalid : IsValidPair n A B)
    {r : (Fin n → Bool) → ℝ} (hr : ∀ x y, (∀ v ∈ edgeVertices n A, x v = y v) → r x = r y)
    (xG : (Fin n → Bool) × GraphBits n) :
    noiseOp (liftedChainNoPerm n p hp0.le hp1.le)
        (fun yH ↦ graphChi n A yH.2 * pBiasedChar (p * q) B yH.1 * r yH.1) xG =
      p ^ (edgeVertices n A).card *
        Real.sqrt (p * (1 - q) / (1 - p * q)) ^ B.card *
        (graphChi n A xG.2 * pBiasedChar q B xG.1 * r xG.1) := by
  classical
  rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
  change expectPMF ((bernoulliPi n p hp0.le hp1.le).bind fun z ↦
      (erdosRenyi n).map fun R ↦
        (fun i ↦ xG.1 i && z i, fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e))
      (fun yH ↦ graphChi n A yH.2 * pBiasedChar (p * q) B yH.1 * r yH.1) = _
  rw [expectPMF_bind]
  have hinner (z : Fin n → Bool) :
      expectPMF ((erdosRenyi n).map fun R ↦
          (fun i ↦ xG.1 i && z i, fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e))
        (fun yH ↦ graphChi n A yH.2 * pBiasedChar (p * q) B yH.1 * r yH.1) =
      (graphChi n A xG.2 * r xG.1) *
        ((if ∀ v ∈ edgeVertices n A, z v = true then (1 : ℝ) else 0) *
          pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i)) := by
    rw [expectPMF_map]
    have hpull : expectPMF (erdosRenyi n) (fun R ↦
          graphChi n A (fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e) *
            pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i) * r (fun i ↦ xG.1 i && z i)) =
        expectPMF (erdosRenyi n) (fun R ↦
            graphChi n A (fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e)) *
          (pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i) * r (fun i ↦ xG.1 i && z i)) := by
      have h1 : (fun R : GraphBits n ↦
            graphChi n A (fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e) *
            pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i) * r (fun i ↦ xG.1 i && z i)) =
          fun R : GraphBits n ↦ graphChi n A (fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e) *
            (pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i) * r (fun i ↦ xG.1 i && z i)) :=
        funext fun R ↦ by ring
      rw [h1, expectPMF_mul_const]
    rw [hpull]
    -- Compute `E_R [ graphChi n A (if z_u && z_v then G_e else R_e) ]`.
    let Ekeep : Finset (Edge n) := A.filter fun e ↦ z e.1.1 = true ∧ z e.1.2 = true
    let Efree : Finset (Edge n) := A.filter fun e ↦ ¬(z e.1.1 = true ∧ z e.1.2 = true)
    have hER : expectPMF (erdosRenyi n)
          (fun R ↦ graphChi n A (fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e)) =
        (if ∀ v ∈ edgeVertices n A, z v = true then (1 : ℝ) else 0) * graphChi n A xG.2 := by
      have hpt (R : GraphBits n) :
          graphChi n A (fun e ↦ if z e.1.1 && z e.1.2 then xG.2 e else R e) =
            graphChi n Ekeep xG.2 * graphChi n Efree R := by
        rw [graphChi_eq_prod, graphChi_eq_prod, graphChi_eq_prod,
          ← prod_filter_mul_prod_filter_not A
          (fun e ↦ z e.1.1 = true ∧ z e.1.2 = true)]
        congr 1
        · refine prod_congr rfl fun e he ↦ ?_
          have hz := (mem_filter.mp he).2; simp [hz.1, hz.2]
        · refine prod_congr rfl fun e he ↦ ?_
          have hz := (mem_filter.mp he).2
          have hf : (z e.1.1 && z e.1.2) = false := by
            cases h1 : z e.1.1 <;> cases h2 : z e.1.2 <;> simp_all
          simp [hf]
      simp_rw [hpt, expectPMF_const_mul, expectPMF_erdosRenyi_graphChi]
      have hiff : Efree = ∅ ↔ ∀ v ∈ edgeVertices n A, z v = true := by
        constructor
        · intro hemp v hv
          obtain ⟨e, heA, rfl | rfl⟩ := mem_edgeVertices_iff.mp hv
          · by_contra hne
            have hmem : e ∈ Efree := mem_filter.mpr ⟨heA, fun h ↦ hne h.1⟩
            rw [hemp] at hmem; simp at hmem
          · by_contra hne
            have hmem : e ∈ Efree := mem_filter.mpr ⟨heA, fun h ↦ hne h.2⟩
            rw [hemp] at hmem; simp at hmem
        · intro hall
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heA, hnot⟩ := mem_filter.mp he
          have hend := endpoints_mem_edgeVertices heA
          exact hnot ⟨hall _ hend.1, hall _ hend.2⟩
      have hite : (if ∀ v ∈ edgeVertices n A, z v = true then (1 : ℝ) else 0) =
          if Efree = ∅ then 1 else 0 := ite_congr (propext hiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [hite]
      by_cases h1 : Efree = ∅
      · have h2 := hiff.mp h1
        have hEkeep : Ekeep = A := by
          ext e; simp only [Ekeep, mem_filter, and_iff_left_iff_imp]
          intro heA; have hend := endpoints_mem_edgeVertices heA
          exact ⟨h2 _ hend.1, h2 _ hend.2⟩
        simp [h1, hEkeep]
      · simp [h1]
    rw [hER]
    split_ifs with hz
    · have hreq : r (fun i ↦ xG.1 i && z i) = r xG.1 :=
        hr _ _ fun v hv ↦ by simp [hz v hv]
      rw [hreq]; ring
    · ring
  simp_rw [hinner, expectPMF_const_mul, expectPMF_bernoulliPi]
  have hprod (z : Fin n → Bool) :
      (if ∀ v ∈ edgeVertices n A, z v = true then (1 : ℝ) else 0) *
          pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i) =
        ∏ i : Fin n, (if i ∈ edgeVertices n A then (if z i then (1 : ℝ) else 0)
          else if i ∈ B then pBiasedBitChar (p * q) (xG.1 i && z i) else 1) := by
    have hdisj := hvalid
    have h1 : (if ∀ v ∈ edgeVertices n A, z v = true then (1 : ℝ) else 0) =
        ∏ i : Fin n, if i ∈ edgeVertices n A then (if z i then (1 : ℝ) else 0) else 1 := by
      split_ifs with hz
      · symm; refine prod_eq_one fun i _ ↦ ?_
        by_cases hi : i ∈ edgeVertices n A
        · simp [hi, hz i hi]
        · simp [hi]
      · push Not at hz
        obtain ⟨v₀, hv₀, hzv₀⟩ := hz
        symm; refine prod_eq_zero (mem_univ v₀) ?_
        simp [hv₀, hzv₀]
    have h2 : pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i) =
        ∏ i : Fin n, if i ∈ B then pBiasedBitChar (p * q) (xG.1 i && z i) else 1 := by
      rw [pBiasedChar_eq_prod, prod_ite_mem, univ_inter]
    rw [h1, h2, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hiA : i ∈ edgeVertices n A
    · have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
      simp [hiA, hiB]
    · simp [hiA]
  rw [show (fun z : Fin n → Bool ↦ (if ∀ v ∈ edgeVertices n A, z v = true then (1 : ℝ) else 0) *
        pBiasedChar (p * q) B (fun i ↦ xG.1 i && z i)) =
      fun z ↦ ∏ i : Fin n, (if i ∈ edgeVertices n A then (if z i then (1 : ℝ) else 0)
        else if i ∈ B then pBiasedBitChar (p * q) (xG.1 i && z i) else 1) from funext hprod,
    Cslib.BitString.bernoulliAverage_prod (g := fun i b ↦
      if i ∈ edgeVertices n A then (if b then (1 : ℝ) else 0)
      else if i ∈ B then pBiasedBitChar (p * q) (xG.1 i && b) else 1)]
  have hprod_eq : (∏ i : Fin n, ((1 - p) * (if i ∈ edgeVertices n A then
          (if false = true then (1 : ℝ) else 0)
          else if i ∈ B then pBiasedBitChar (p * q) (xG.1 i && false) else 1) +
        p * (if i ∈ edgeVertices n A then (if true = true then (1 : ℝ) else 0)
          else if i ∈ B then pBiasedBitChar (p * q) (xG.1 i && true) else 1))) =
      ∏ i : Fin n, ((if i ∈ edgeVertices n A then p else 1) *
        (if i ∈ B then Real.sqrt (p * (1 - q) / (1 - p * q)) * pBiasedBitChar q (xG.1 i)
          else 1)) := by
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hiA : i ∈ edgeVertices n A
    · have hiB : i ∉ B := Finset.disjoint_left.mp hvalid hiA
      simp [hiA, hiB]
    · by_cases hiB : i ∈ B
      · simp only [hiA, hiB, ↓reduceIte, Bool.and_false, Bool.and_true, one_mul]
        exact bit_resample_pBiasedBitChar hp0 hp1 hq0 hq1 (xG.1 i)
      · simp [hiA, hiB]
  rw [hprod_eq, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_ite_mem,
    univ_inter, prod_mul_distrib, prod_const, ← pBiasedChar_eq_prod]
  ring

/-- **Unpermuted contraction (`claim:contr`, `anti.tex:60-62`, exact statement for $T^*_p$)**:
for every valid pair $(A, B)$ and $w \in W'_{A, B}$, $T^*_p w \in W_{A, B}$ and
$\|T^*_p w\|_{2, \Psi} \le p^{(|V(A)| + |B|)/2} \|w\|_{2, \Psi'}$. -/
theorem claim_contr_noPerm {n : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {A : Finset (Edge n)} {B : Finset (Fin n)} (hvalid : IsValidPair n A B)
    {w : (Fin n → Bool) × GraphBits n → ℝ} (hw : w ∈ WSubspace n (p * q) A B) :
    noiseOp (liftedChainNoPerm n p hp0.le hp1.le) w ∈ WSubspace n q A B ∧
      l2NormPMF (liftedPsi n q hq0.le hq1.le)
        (noiseOp (liftedChainNoPerm n p hp0.le hp1.le) w) ^ 2 ≤
        p ^ ((edgeVertices n A).card + B.card) *
          l2NormPMF (liftedPsi n (p * q) (mul_pos hp0 hq0).le
            ((mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)).le) w ^ 2 := by
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q < 1 := (mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)
  obtain ⟨r, hr, rfl⟩ := hw
  let c : ℝ := p ^ (edgeVertices n A).card * Real.sqrt (p * (1 - q) / (1 - p * q)) ^ B.card
  have hact : noiseOp (liftedChainNoPerm n p hp0.le hp1.le)
        (fun yH ↦ graphChi n A yH.2 * pBiasedChar (p * q) B yH.1 * r yH.1) =
      fun xG ↦ graphChi n A xG.2 * pBiasedChar q B xG.1 * (c * r xG.1) := by
    funext xG
    rw [noiseOp_liftedChainNoPerm_apply_WSubspace hp0 hp1 hq0 hq1 hvalid hr xG]
    ring
  refine ⟨⟨fun x ↦ c * r x, fun x y hxy ↦ by dsimp only; rw [hr x y hxy], hact⟩, ?_⟩
  -- Norm calculation (`anti.tex:109-120`).
  have hnorm_sq (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      l2NormPMF (liftedPsi n t ht0.le ht1.le)
          (fun p ↦ graphChi n A p.2 * pBiasedChar t B p.1 * r p.1) ^ 2 =
        Cslib.BitString.bernoulliAverage t (fun x ↦ r x ^ 2) := by
    rw [l2NormPMF_sq]
    have hpt (xG : (Fin n → Bool) × GraphBits n) :
        (graphChi n A xG.2 * pBiasedChar t B xG.1 * r xG.1) ^ 2 =
          (pBiasedChar t B xG.1 ^ 2 * r xG.1 ^ 2) * 1 := by
      have hchi2 : graphChi n A xG.2 ^ 2 = 1 := by
        rw [graphChi_eq_prod, ← prod_pow]
        refine prod_eq_one fun e _ ↦ by cases xG.2 e <;> norm_num [signOfBool_eq_ite]
      linear_combination (pBiasedChar t B xG.1 ^ 2 * r xG.1 ^ 2) * hchi2
    rw [show (fun xG : (Fin n → Bool) × GraphBits n ↦
          (graphChi n A xG.2 * pBiasedChar t B xG.1 * r xG.1) ^ 2) =
        fun xG ↦ (pBiasedChar t B xG.1 ^ 2 * r xG.1 ^ 2) * (1 : ℝ) from funext hpt,
      expectPMF_liftedPsi_mul (a := fun x ↦ pBiasedChar t B x ^ 2 * r x ^ 2)
        (b := fun _ ↦ (1 : ℝ)), expectPMF_const, mul_one, expectPMF_bernoulliPi]
    -- Factor out `pBiasedChar t B ^ 2` by expanding `r^2` in `pBiasedChar t U` (`U ⊆ V(A)`).
    have hr2_dep : ∀ x y, (∀ v ∈ edgeVertices n A, x v = y v) → r x ^ 2 = r y ^ 2 :=
      fun x y hxy ↦ by rw [hr x y hxy]
    have hr2_exp (x : Fin n → Bool) :
        r x ^ 2 = ∑ U ∈ (edgeVertices n A).powerset,
          pBiasedCoeff t (fun y ↦ r y ^ 2) U * pBiasedChar t U x := by
      rw [← sum_pBiasedCoeff_mul_char ht0 ht1 (fun y ↦ r y ^ 2) x]
      symm
      refine sum_subset (subset_univ _) fun U _ hU ↦ ?_
      have hnot : ¬(U ⊆ edgeVertices n A) := by simpa [mem_powerset] using hU
      rw [pBiasedCoeff_eq_zero_of_not_subset ht0 ht1 hr2_dep hnot, zero_mul]
    have hterm (x : Fin n → Bool) :
        pBiasedChar t B x ^ 2 * r x ^ 2 =
          ∑ U ∈ (edgeVertices n A).powerset,
            pBiasedCoeff t (fun y ↦ r y ^ 2) U *
              (pBiasedChar t B x ^ 2 * pBiasedChar t U x) := by
      rw [hr2_exp x, mul_sum]
      exact sum_congr rfl fun U _ ↦ by ring
    simp_rw [hterm, Cslib.BitString.bernoulliAverage_sum,
      Cslib.BitString.bernoulliAverage_const_mul]
    have hUeval (U : Finset (Fin n)) (hU : U ∈ (edgeVertices n A).powerset) :
        Cslib.BitString.bernoulliAverage t (fun x ↦ pBiasedChar t B x ^ 2 * pBiasedChar t U x) =
          if U = ∅ then 1 else 0 := by
      have hdisj : Disjoint B U := Disjoint.symm (Disjoint.mono_left (mem_powerset.mp hU) hvalid)
      have hprod (x : Fin n → Bool) :
          pBiasedChar t B x ^ 2 * pBiasedChar t U x =
            ∏ i : Fin n, (if i ∈ B then pBiasedBitChar t (x i) ^ 2
              else if i ∈ U then pBiasedBitChar t (x i) else 1) := by
        have hB : pBiasedChar t B x ^ 2 =
            ∏ i : Fin n, if i ∈ B then pBiasedBitChar t (x i) ^ 2 else 1 := by
          rw [pBiasedChar_eq_prod, ← prod_pow, prod_ite_mem, univ_inter]
        have hUc : pBiasedChar t U x =
            ∏ i : Fin n, if i ∈ U then pBiasedBitChar t (x i) else 1 := by
          rw [pBiasedChar_eq_prod, prod_ite_mem, univ_inter]
        rw [hB, hUc, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ ↦ ?_
        by_cases hiB : i ∈ B
        · have hiU : i ∉ U := Finset.disjoint_left.mp hdisj hiB
          simp [hiB, hiU]
        · simp [hiB]
      rw [show (fun x : Fin n → Bool ↦ pBiasedChar t B x ^ 2 * pBiasedChar t U x) =
          fun x ↦ ∏ i : Fin n, (if i ∈ B then pBiasedBitChar t (x i) ^ 2
            else if i ∈ U then pBiasedBitChar t (x i) else 1) from funext hprod,
        Cslib.BitString.bernoulliAverage_prod (g := fun i b ↦
          if i ∈ B then pBiasedBitChar t b ^ 2
          else if i ∈ U then pBiasedBitChar t b else 1)]
      by_cases hU0 : U = ∅
      · subst hU0
        simp only [↓reduceIte, notMem_empty]
        refine prod_eq_one fun i _ ↦ ?_
        by_cases hiB : i ∈ B
        · simp only [hiB, ↓reduceIte]
          exact pBiasedBitChar_sq_mean ht0 ht1
        · simp [hiB]
      · simp only [hU0, ↓reduceIte]
        obtain ⟨i₀, hi₀U⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
        have hi₀B : i₀ ∉ B := Finset.disjoint_right.mp hdisj hi₀U
        refine prod_eq_zero (mem_univ i₀) ?_
        simp only [hi₀B, hi₀U, ↓reduceIte]
        exact pBiasedBitChar_mean ht0 ht1
    have hsum : ∑ U ∈ (edgeVertices n A).powerset,
          pBiasedCoeff t (fun y ↦ r y ^ 2) U *
            Cslib.BitString.bernoulliAverage t (fun x ↦ pBiasedChar t B x ^ 2 * pBiasedChar t U x) =
        pBiasedCoeff t (fun y ↦ r y ^ 2) ∅ := by
      rw [Finset.sum_eq_single ∅]
      · rw [hUeval ∅ (empty_mem_powerset _)]; simp
      · intro U hU hne; rw [hUeval U hU]; simp [hne]
      · intro h; exact False.elim (h (empty_mem_powerset _))
    rw [hsum, pBiasedCoeff_eq_bernoulliAverage]
    simp [pBiasedChar_eq_prod]
  have hLHS : l2NormPMF (liftedPsi n q hq0.le hq1.le)
        (noiseOp (liftedChainNoPerm n p hp0.le hp1.le)
          (fun yH ↦ graphChi n A yH.2 * pBiasedChar (p * q) B yH.1 * r yH.1)) ^ 2 =
      c ^ 2 * Cslib.BitString.bernoulliAverage q (fun x ↦ r x ^ 2) := by
    rw [hact, l2NormPMF_sq]
    have hpull : (fun xG : (Fin n → Bool) × GraphBits n ↦
          (graphChi n A xG.2 * pBiasedChar q B xG.1 * (c * r xG.1)) ^ 2) =
        fun xG ↦ c ^ 2 * (graphChi n A xG.2 * pBiasedChar q B xG.1 * r xG.1) ^ 2 :=
      funext fun xG ↦ by ring
    rw [hpull, expectPMF_const_mul, ← l2NormPMF_sq, hnorm_sq q hq0 hq1]
  have hc2_le : c ^ 2 ≤ p ^ (2 * (edgeVertices n A).card + B.card) := by
    have hfrac : p * (1 - q) / (1 - p * q) ≤ p := by
      have h1pq : 0 < 1 - p * q := sub_pos.mpr hpq1
      rw [div_le_iff₀ h1pq]
      nlinarith
    have hsq : Real.sqrt (p * (1 - q) / (1 - p * q)) ^ 2 = p * (1 - q) / (1 - p * q) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hq1.le)) (sub_pos.mpr hpq1).le)
    calc c ^ 2
        = (p ^ (edgeVertices n A).card) ^ 2 *
            (Real.sqrt (p * (1 - q) / (1 - p * q)) ^ 2) ^ B.card := by
          simp only [c]; rw [mul_pow]; congr 1
          rw [← pow_mul, mul_comm B.card 2, pow_mul]
      _ = p ^ (2 * (edgeVertices n A).card) * (p * (1 - q) / (1 - p * q)) ^ B.card := by
          rw [hsq, ← pow_mul, mul_comm (edgeVertices n A).card 2]
      _ ≤ p ^ (2 * (edgeVertices n A).card) * p ^ B.card :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hq1.le))
              (sub_pos.mpr hpq1).le) hfrac _)
            (pow_nonneg hp0.le _)
      _ = p ^ (2 * (edgeVertices n A).card + B.card) := (pow_add p _ _).symm
  have hrel := bernoulliAverage_le_inv_pow_mul_of_dependsOn hp0 hp1.le hq0.le hq1.le
    (V := edgeVertices n A) (h := fun x ↦ r x ^ 2) (fun _ ↦ sq_nonneg _)
    (fun x y hxy ↦ by rw [hr x y hxy])
  have havg_nn : 0 ≤ Cslib.BitString.bernoulliAverage q (fun x ↦ r x ^ 2) := by
    rw [← expectPMF_bernoulliPi hq0.le hq1.le]
    exact expectPMF_nonneg _ fun _ ↦ sq_nonneg _
  rw [hLHS, hnorm_sq (p * q) hpq0 hpq1]
  calc c ^ 2 * Cslib.BitString.bernoulliAverage q (fun x ↦ r x ^ 2)
      ≤ p ^ (2 * (edgeVertices n A).card + B.card) *
          Cslib.BitString.bernoulliAverage q (fun x ↦ r x ^ 2) :=
        mul_le_mul_of_nonneg_right hc2_le havg_nn
    _ ≤ p ^ (2 * (edgeVertices n A).card + B.card) *
          (p⁻¹ ^ (edgeVertices n A).card *
            Cslib.BitString.bernoulliAverage (p * q) (fun x ↦ r x ^ 2)) :=
        mul_le_mul_of_nonneg_left hrel (pow_nonneg hp0.le _)
    _ = p ^ ((edgeVertices n A).card + B.card) *
          Cslib.BitString.bernoulliAverage (p * q) (fun x ↦ r x ^ 2) := by
        rw [← mul_assoc]
        congr 1
        rw [show 2 * (edgeVertices n A).card + B.card =
            ((edgeVertices n A).card + B.card) + (edgeVertices n A).card by omega,
          pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, mul_one]

/-- Permuting a lifted character preserves `liftedDeg`. -/
private theorem liftedChar_permuteLifted {n : ℕ} {q : ℝ} (π : Equiv.Perm (Fin n))
    (A : Finset (Edge n)) (S : Finset (Fin n)) (xG : (Fin n → Bool) × GraphBits n) :
    liftedChar n q A S (permuteLifted π xG) =
      liftedChar n q (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) (S.map π⁻¹.toEmbedding) xG := by
  simp only [liftedChar_eq_mul, permuteLifted_eq_prod, graphChi_permuteGraph, pBiasedChar_eq_prod,
    prod_map]
  rfl

/-- `liftedDeg` is invariant under vertex permutations. -/
private theorem liftedDeg_permute {n : ℕ} (π : Equiv.Perm (Fin n))
    (A : Finset (Edge n)) (S : Finset (Fin n)) :
    liftedDeg n (A.map (permuteEdgeEquiv π).toEmbedding) (S.map π.toEmbedding) =
      liftedDeg n A S := by
  classical
  have hV : edgeVertices n (A.map (permuteEdgeEquiv π).toEmbedding) =
      (edgeVertices n A).map π.toEmbedding := by
    ext v
    simp only [mem_edgeVertices_iff, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨e, ⟨e₀, he₀, rfl⟩, hv⟩
      change v = (permuteEdge π e₀).1.1 ∨ v = (permuteEdge π e₀).1.2 at hv
      have hset : v = π e₀.1.1 ∨ v = π e₀.1.2 := by
        rw [permuteEdge_eq_ite] at hv; split_ifs at hv
        · exact hv
        · exact hv.symm
      rcases hset with rfl | rfl
      · exact ⟨e₀.1.1, ⟨e₀, he₀, Or.inl rfl⟩, rfl⟩
      · exact ⟨e₀.1.2, ⟨e₀, he₀, Or.inr rfl⟩, rfl⟩
    · rintro ⟨u, ⟨e₀, he₀, rfl | rfl⟩, rfl⟩
      · refine ⟨permuteEdge π e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
        rw [permuteEdge_eq_ite]; split_ifs <;> simp
      · refine ⟨permuteEdge π e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
        rw [permuteEdge_eq_ite]; split_ifs <;> simp
  have hsdiff : S.map π.toEmbedding \ (edgeVertices n A).map π.toEmbedding =
      (S \ edgeVertices n A).map π.toEmbedding := by
    ext v
    simp only [mem_sdiff, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
      exact ⟨u, ⟨hu, fun hv ↦ hnot ⟨u, hv, rfl⟩⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ hv (π.injective heq ▸ hu')⟩
  rw [liftedDeg_eq_add, liftedDeg_eq_add, hV, hsdiff, card_map, card_map]

/-- `noiseOp (liftedPermuteChain n)` preserves `WLeq n q D` and `WGt n q D`. -/
theorem noiseOp_liftedPermuteChain_mem_WLeq {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    {w : (Fin n → Bool) × GraphBits n → ℝ} (hw : w ∈ WLeq n q D) :
    noiseOp (liftedPermuteChain n) w ∈ WLeq n q D := by
  classical
  have hw_eq : w = ∑ A : Finset (Edge n), ∑ S ∈ univ.filter (fun S ↦ liftedDeg n A S ≤ D),
      liftedCoeff n q hq0.le hq1.le w A S • liftedChar n q A S := by
    funext p
    rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 w p]
    simp only [Finset.sum_apply, sum_filter]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun S _ ↦ ?_
    by_cases hS : liftedDeg n A S ≤ D
    · simp [hS]
    · simp [hS, (mem_WLeq_iff hq0 hq1 D w).mp hw A S (not_le.mp hS)]
  rw [hw_eq, map_sum]
  refine Submodule.sum_mem _ fun A _ ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hP : noiseOp (liftedPermuteChain n) (liftedChar n q A S) =
      ∑ π : Equiv.Perm (Fin n),
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n)) π).toReal) •
          liftedChar n q (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) (S.map π⁻¹.toEmbedding) := by
    funext xG
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
    change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteLifted π xG))
      (liftedChar n q A S) = _
    rw [expectPMF_map, expectPMF_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftedChar_permuteLifted]
  rw [hP]
  refine Submodule.sum_mem _ fun π _ ↦ Submodule.smul_mem _ _ ?_
  rw [mem_WLeq_iff hq0 hq1 D]
  intro A' S' hdeg
  rw [liftedCoeff_eq_innerPMF, innerPMF_liftedPsi_liftedChar hq0 hq1]
  split_ifs with heq
  · exfalso
    rcases heq with ⟨rfl, rfl⟩
    rw [liftedDeg_permute] at hdeg
    exact absurd (mem_filter.mp hS).2 (not_le.mpr hdeg)
  · rfl

/-- `noiseOp (liftedPermuteChain n)` preserves `WGt n q D`. -/
theorem noiseOp_liftedPermuteChain_mem_WGt {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    {w : (Fin n → Bool) × GraphBits n → ℝ} (hw : w ∈ WGt n q D) :
    noiseOp (liftedPermuteChain n) w ∈ WGt n q D := by
  classical
  have hw_eq : w = ∑ A : Finset (Edge n), ∑ S ∈ univ.filter (fun S ↦ D < liftedDeg n A S),
      liftedCoeff n q hq0.le hq1.le w A S • liftedChar n q A S := by
    funext p
    rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 w p]
    simp only [Finset.sum_apply, sum_filter]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun S _ ↦ ?_
    by_cases hS : D < liftedDeg n A S
    · simp [hS]
    · simp [hS, (mem_WGt_iff hq0 hq1 D w).mp hw A S (not_lt.mp hS)]
  rw [hw_eq, map_sum]
  refine Submodule.sum_mem _ fun A _ ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hP : noiseOp (liftedPermuteChain n) (liftedChar n q A S) =
      ∑ π : Equiv.Perm (Fin n),
        ((PMF.uniformOfFintype (Equiv.Perm (Fin n)) π).toReal) •
          liftedChar n q (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) (S.map π⁻¹.toEmbedding) := by
    funext xG
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
    change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteLifted π xG))
      (liftedChar n q A S) = _
    rw [expectPMF_map, expectPMF_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftedChar_permuteLifted]
  rw [hP]
  refine Submodule.sum_mem _ fun π _ ↦ Submodule.smul_mem _ _ ?_
  rw [mem_WGt_iff hq0 hq1 D]
  intro A' S' hdeg
  rw [liftedCoeff_eq_innerPMF, innerPMF_liftedPsi_liftedChar hq0 hq1]
  split_ifs with heq
  · exfalso
    rcases heq with ⟨rfl, rfl⟩
    rw [liftedDeg_permute] at hdeg
    exact absurd (mem_filter.mp hS).2 (not_lt.mpr hdeg)
  · rfl

/-- **Repaired `claim:contr` for the permuted lifted operator $T^*$ (`anti.tex:60-62`)**:
$T^*$ maps `WLeq n (pq) D` into `WLeq n q D`, and maps `WGt n (pq) D` into `WGt n q D` with
contraction factor $p^{(D + 1) / 2}$ (hence $p^{2d}$ when $D = 4d$, matching `eqn:killed-g`). -/
theorem claim_contr_WLeq {n : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    {w : (Fin n → Bool) × GraphBits n → ℝ} (hw : w ∈ WLeq n (p * q) D) :
    noiseOp (liftedChain n p hp0.le hp1.le) w ∈ WLeq n q D := by
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q < 1 := (mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)
  rw [liftedChain_eq_mul, noiseOp_mul]
  refine noiseOp_liftedPermuteChain_mem_WLeq hq0 hq1 D ?_
  have hsub : WLeq n (p * q) D ≤
      (WLeq n q D).comap (noiseOp (liftedChainNoPerm n p hp0.le hp1.le)) := by
    rw [WLeq_eq_iSup, iSup_le_iff]; intro A
    rw [iSup_le_iff]; intro B
    rw [iSup_le_iff]; intro hv
    rw [iSup_le_iff]; intro hle u hu
    change noiseOp (liftedChainNoPerm n p hp0.le hp1.le) u ∈ WLeq n q D
    have hW : WSubspace n q A B ≤ WLeq n q D :=
      le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hv (le_iSup_of_le hle le_rfl)))
    exact hW (claim_contr_noPerm hp0 hp1 hq0 hq1 hv hu).1
  exact hsub hw

/-- **Graded contraction on `WGt` for the permuted lifted operator $T^*$ (`claim:contr`,
`eqn:killed-g`, `anti.tex:60-62, 72-73`)**: for every $w \in W_{> D}'$, $T^* w \in W_{> D}$ and
$\|T^* w\|_{2, \Psi}^2 \le p^{D + 1} \|w\|_{2, \Psi'}^2$. -/
theorem claim_contr_WGt {n : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (D : ℕ)
    {w : (Fin n → Bool) × GraphBits n → ℝ} (hw : w ∈ WGt n (p * q) D) :
    noiseOp (liftedChain n p hp0.le hp1.le) w ∈ WGt n q D ∧
      l2NormPMF (liftedPsi n q hq0.le hq1.le) (noiseOp (liftedChain n p hp0.le hp1.le) w) ^ 2 ≤
        p ^ (D + 1) *
          l2NormPMF (liftedPsi n (p * q) (mul_pos hp0 hq0).le
            ((mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)).le) w ^ 2 := by
  classical
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q < 1 := (mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)
  -- Decompose `w = ∑_{(A, B) valid, |V(A)| + |B| > D} w_{A, B}` orthogonally in `L²(Ψ')`.
  let validGt : Finset (Finset (Edge n) × Finset (Fin n)) :=
    univ.filter fun AB ↦ Disjoint (edgeVertices n AB.1) AB.2 ∧
      D < (edgeVertices n AB.1).card + AB.2.card
  let wComp (AB : Finset (Edge n) × Finset (Fin n)) (xG : (Fin n → Bool) × GraphBits n) : ℝ :=
    ∑ U ∈ (edgeVertices n AB.1).powerset,
      liftedCoeff n (p * q) hpq0.le hpq1.le w AB.1 (AB.2 ∪ U) *
        liftedChar n (p * q) AB.1 (AB.2 ∪ U) xG
  have hwComp_mem (AB : Finset (Edge n) × Finset (Fin n)) (hAB : AB ∈ validGt) :
      wComp AB ∈ WSubspace n (p * q) AB.1 AB.2 := by
    have hv : IsValidPair n AB.1 AB.2 := (mem_filter.mp hAB).2.1
    rw [mem_WSubspace_iff_liftedCoeff_eq_zero hpq0 hpq1 hv]
    intro A' S' hne
    rw [liftedCoeff_eq_innerPMF, innerPMF_eq_expectPMF]
    have hpt (xG : (Fin n → Bool) × GraphBits n) :
        wComp AB xG * liftedChar n (p * q) A' S' xG =
          ∑ U ∈ (edgeVertices n AB.1).powerset,
            liftedCoeff n (p * q) hpq0.le hpq1.le w AB.1 (AB.2 ∪ U) *
              (liftedChar n (p * q) AB.1 (AB.2 ∪ U) xG * liftedChar n (p * q) A' S' xG) := by
      simp only [wComp, sum_mul]
      exact sum_congr rfl fun U _ ↦ by ring
    simp_rw [hpt, expectPMF_sum, expectPMF_const_mul]
    refine sum_eq_zero fun U hU ↦ ?_
    rw [← innerPMF_eq_expectPMF, innerPMF_liftedPsi_liftedChar hpq0 hpq1]
    have hnot : ¬(AB.1 = A' ∧ AB.2 ∪ U = S') := by
      rintro ⟨hA, hS⟩
      rcases hne with hAne | hBne
      · exact hAne hA.symm
      · subst hA; subst hS
        apply hBne
        ext v
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hB | hU', hv'⟩
          · exact hB
          · exact False.elim (hv' (mem_powerset.mp hU hU'))
        · intro hB
          exact ⟨Or.inl hB, Finset.disjoint_right.mp hv hB⟩
    simp [hnot]
  have hw_decomp : w = ∑ AB ∈ validGt, wComp AB := by
    funext xG
    rw [← sum_liftedCoeff_mul_liftedChar hpq0 hpq1 w xG]
    simp only [Finset.sum_apply, wComp]
    -- Group `(A, S)` by `(A, S \ V(A))` and `U = S ∩ V(A)`.
    have hzero := (mem_WGt_iff hpq0 hpq1 D w).mp hw
    have hL : ∑ A : Finset (Edge n), ∑ S : Finset (Fin n),
          liftedCoeff n (p * q) hpq0.le hpq1.le w A S * liftedChar n (p * q) A S xG =
        ∑ AS ∈ (univ : Finset (Finset (Edge n) × Finset (Fin n))).filter
            (fun AS ↦ D < liftedDeg n AS.1 AS.2),
          liftedCoeff n (p * q) hpq0.le hpq1.le w AS.1 AS.2 *
            liftedChar n (p * q) AS.1 AS.2 xG := by
      rw [← Fintype.sum_prod_type', sum_filter]
      refine sum_congr rfl fun AS _ ↦ ?_
      by_cases hgt : D < liftedDeg n AS.1 AS.2
      · simp [hgt]
      · simp [hgt, hzero AS.1 AS.2 (not_lt.mp hgt)]
    rw [hL]
    symm
    rw [show (∑ c ∈ validGt, ∑ U ∈ (edgeVertices n c.1).powerset,
          liftedCoeff n (p * q) hpq0.le hpq1.le w c.1 (c.2 ∪ U) *
            liftedChar n (p * q) c.1 (c.2 ∪ U) xG) =
        ∑ t ∈ validGt.sigma (fun c ↦ (edgeVertices n c.1).powerset),
          liftedCoeff n (p * q) hpq0.le hpq1.le w t.1.1 (t.1.2 ∪ t.2) *
            liftedChar n (p * q) t.1.1 (t.1.2 ∪ t.2) xG from
      (Finset.sum_sigma validGt (fun c ↦ (edgeVertices n c.1).powerset)
        (fun t ↦ liftedCoeff n (p * q) hpq0.le hpq1.le w t.1.1 (t.1.2 ∪ t.2) *
          liftedChar n (p * q) t.1.1 (t.1.2 ∪ t.2) xG)).symm]
    refine sum_bij (fun (t : Σ AB : Finset (Edge n) × Finset (Fin n), Finset (Fin n)) _ ↦
        (t.1.1, t.1.2 ∪ t.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨A, B⟩, U⟩ ht
      simp only [mem_sigma, validGt, mem_filter, mem_univ, true_and, mem_powerset] at ht
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [liftedDeg_eq_add]
      have hsdiff : (B ∪ U) \ edgeVertices n A = B := by
        ext v; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hB | hU, hv⟩
          · exact hB
          · exact False.elim (hv (ht.2 hU))
        · intro hB; exact ⟨Or.inl hB, Finset.disjoint_right.mp ht.1.1 hB⟩
      rw [hsdiff]
      exact ht.1.2
    · rintro ⟨⟨A₁, B₁⟩, U₁⟩ h1 ⟨⟨A₂, B₂⟩, U₂⟩ h2 heq
      simp only [mem_sigma, validGt, mem_filter, mem_univ, true_and, mem_powerset] at h1 h2
      rcases Prod.mk.inj heq with ⟨rfl, hBU⟩
      have hB : B₁ = B₂ := by
        have hsd (B U : Finset (Fin n)) (hv : Disjoint (edgeVertices n A₁) B)
            (hU : U ⊆ edgeVertices n A₁) : (B ∪ U) \ edgeVertices n A₁ = B := by
          ext v; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨hB | hU', hv'⟩
            · exact hB
            · exact False.elim (hv' (hU hU'))
          · intro hB; exact ⟨Or.inl hB, Finset.disjoint_right.mp hv hB⟩
        rw [← hsd B₁ U₁ h1.1.1 h1.2, hBU, hsd B₂ U₂ h2.1.1 h2.2]
      subst hB
      have hU : U₁ = U₂ := by
        have hint (B U : Finset (Fin n)) (hv : Disjoint (edgeVertices n A₁) B)
            (hU : U ⊆ edgeVertices n A₁) : (B ∪ U) ∩ edgeVertices n A₁ = U := by
          ext v; simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨hB | hU', hv'⟩
            · exact False.elim (Finset.disjoint_left.mp hv hv' hB)
            · exact hU'
          · intro hU'; exact ⟨Or.inr hU', hU hU'⟩
        rw [← hint B₁ U₁ h1.1.1 h1.2, hBU, hint B₁ U₂ h2.1.1 h2.2]
      subst hU; rfl
    · rintro ⟨A, S⟩ hAS
      rw [mem_filter] at hAS
      have hdeg : D < liftedDeg n A S := hAS.2
      rw [liftedDeg_eq_add] at hdeg
      refine ⟨⟨(A, S \ edgeVertices n A), S ∩ edgeVertices n A⟩, ?_, ?_⟩
      · simp only [mem_sigma, validGt, mem_filter, mem_univ, true_and, mem_powerset]
        refine ⟨⟨?_, hdeg⟩, inter_subset_right⟩
        rw [Finset.disjoint_right]; intro v hv; exact (mem_sdiff.mp hv).2
      · refine Prod.ext rfl ?_
        ext v
        simp only [mem_union, mem_sdiff, mem_inter]
        tauto
    · intro _ _; rfl
  -- Step 1: Membership `T* w ∈ WGt n q D`.
  have hT0_mem : noiseOp (liftedChainNoPerm n p hp0.le hp1.le) w ∈ WGt n q D := by
    rw [hw_decomp, map_sum]
    refine Submodule.sum_mem _ fun AB hAB ↦ ?_
    have hv : IsValidPair n AB.1 AB.2 := (mem_filter.mp hAB).2.1
    have hgt : D < (edgeVertices n AB.1).card + AB.2.card := (mem_filter.mp hAB).2.2
    have hW : WSubspace n q AB.1 AB.2 ≤ WGt n q D :=
      le_iSup_of_le AB.1 (le_iSup_of_le AB.2 (le_iSup_of_le hv (le_iSup_of_le hgt le_rfl)))
    exact hW (claim_contr_noPerm hp0 hp1 hq0 hq1 hv (hwComp_mem AB hAB)).1
  have hmem : noiseOp (liftedChain n p hp0.le hp1.le) w ∈ WGt n q D := by
    rw [liftedChain_eq_mul, noiseOp_mul]
    exact noiseOp_liftedPermuteChain_mem_WGt hq0 hq1 D hT0_mem
  refine ⟨hmem, ?_⟩
  -- Step 2: Norm bound using orthogonality of `W_{A, B}` and contractivity of `liftedPermuteChain`.
  have hsum_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
      (f : Finset (Edge n) × Finset (Fin n) → ((Fin n → Bool) × GraphBits n) → ℝ)
      (hf : ∀ AB ∈ validGt, f AB ∈ WSubspace n t AB.1 AB.2) :
      l2NormPMF (liftedPsi n t ht0.le ht1.le) (∑ AB ∈ validGt, f AB) ^ 2 =
        ∑ AB ∈ validGt, l2NormPMF (liftedPsi n t ht0.le ht1.le) (f AB) ^ 2 := by
    rw [l2NormPMF_sq]
    have hsq : expectPMF (liftedPsi n t ht0.le ht1.le) (fun x ↦ (∑ AB ∈ validGt, f AB) x ^ 2) =
        innerPMF (liftedPsi n t ht0.le ht1.le) (∑ AB ∈ validGt, f AB) (∑ AB ∈ validGt, f AB) := by
      simp only [innerPMF_eq_expectPMF, sq]
    rw [hsq]
    have hbilin : innerPMF (liftedPsi n t ht0.le ht1.le)
          (∑ AB₁ ∈ validGt, f AB₁) (∑ AB₂ ∈ validGt, f AB₂) =
        ∑ AB₁ ∈ validGt, ∑ AB₂ ∈ validGt,
          innerPMF (liftedPsi n t ht0.le ht1.le) (f AB₁) (f AB₂) := by
      rw [innerPMF_eq_expectPMF]
      have hpt (x : (Fin n → Bool) × GraphBits n) :
          (∑ AB₁ ∈ validGt, f AB₁) x * (∑ AB₂ ∈ validGt, f AB₂) x =
            ∑ AB₁ ∈ validGt, ∑ AB₂ ∈ validGt, f AB₁ x * f AB₂ x := by
        simp only [Finset.sum_apply, sum_mul, mul_sum]
        exact sum_comm
      simp_rw [hpt, expectPMF_sum]
      rfl
    rw [hbilin]
    refine sum_congr rfl fun AB₁ hAB₁ ↦ ?_
    rw [Finset.sum_eq_single AB₁]
    · rw [innerPMF_eq_expectPMF, show (fun x ↦ f AB₁ x * f AB₁ x) =
      fun x ↦ f AB₁ x ^ 2 from funext fun _ ↦
        (sq _).symm, ← l2NormPMF_sq]
    · intro AB₂ hAB₂ hne
      have hne' : AB₁.1 ≠ AB₂.1 ∨ AB₁.2 ≠ AB₂.2 := by
        by_contra h; push Not at h
        exact hne (Prod.ext h.1 h.2).symm
      exact fact_sub_orth_orthogonal ht0 ht1 (mem_filter.mp hAB₁).2.1 (mem_filter.mp hAB₂).2.1
        hne' (hf AB₁ hAB₁) (hf AB₂ hAB₂)
    · intro h; exact False.elim (h hAB₁)
  have hperm_le : l2NormPMF (liftedPsi n q hq0.le hq1.le)
        (noiseOp (liftedChain n p hp0.le hp1.le) w) ^ 2 ≤
      l2NormPMF (liftedPsi n q hq0.le hq1.le)
        (noiseOp (liftedChainNoPerm n p hp0.le hp1.le) w) ^ 2 := by
    rw [liftedChain_eq_mul, noiseOp_mul]
    exact pow_le_pow_left₀ (l2NormPMF_nonneg _ _)
      (l2NormPMF_noiseOp_liftedPermuteChain_le n hq0.le hq1.le _) 2
  refine hperm_le.trans ?_
  rw [hw_decomp, map_sum]
  rw [hsum_sq hq0 hq1 (fun AB ↦ noiseOp (liftedChainNoPerm n p hp0.le hp1.le) (wComp AB))
    (fun AB hAB ↦ (claim_contr_noPerm hp0 hp1 hq0 hq1 (mem_filter.mp hAB).2.1
      (hwComp_mem AB hAB)).1)]
  rw [hsum_sq hpq0 hpq1 wComp hwComp_mem, mul_sum]
  refine sum_le_sum fun AB hAB ↦ ?_
  have hv : IsValidPair n AB.1 AB.2 := (mem_filter.mp hAB).2.1
  have hgt : D + 1 ≤ (edgeVertices n AB.1).card + AB.2.card := (mem_filter.mp hAB).2.2
  have hc := (claim_contr_noPerm hp0 hp1 hq0 hq1 hv (hwComp_mem AB hAB)).2
  exact hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp0.le hp1.le hgt) (sq_nonneg _))

/-- **Case-1 counterexample to literal `claim:contr` (`anti.tex:60-62`) for permuted $T^*$**:
for $n = 3$, $p = q = 1/2$, $A = \{\{0, 1\}\}$, $B = \emptyset$, the function
$w(y, H) = \chi_A(H) \in W'_{A, B}$ satisfies $T^* w \notin W_{A, B}$ because the leading
random vertex permutation symmetrizes $\chi_{\{0,1\}}$ across all three edges of $K_3$. -/
theorem claim_contr_counterexample_with_perm :
    ∃ (n : ℕ) (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      0 < q ∧ q < 1 ∧
      ∃ (A : Finset (Edge n)) (B : Finset (Fin n)) (w : (Fin n → Bool) × GraphBits n → ℝ),
        IsValidPair n A B ∧
        w ∈ WSubspace n (p * q) A B ∧
        noiseOp (liftedChain n p hp0.le hp1.le) w ∉ WSubspace n q A B := by
  let e01 : Edge 3 := ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩
  let e02 : Edge 3 := ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩
  let A : Finset (Edge 3) := {e01}
  let B : Finset (Fin 3) := ∅
  let w : (Fin 3 → Bool) × GraphBits 3 → ℝ := fun yH ↦ graphChi 3 A yH.2
  refine ⟨3, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, A, B, w,
    by simp [isValidPair_iff, B], ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl, funext fun yH ↦ ?_⟩
    simp [w, B, pBiasedChar_eq_prod]
  · intro hmem
    have hzero := (mem_WSubspace_iff_liftedCoeff_eq_zero (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1) (by simp [isValidPair_iff, B]) _).mp hmem {e02} ∅
      (Or.inl (by decide))
    -- Compute `T*_p w = (1/4) * graphChi 3 {e01}`.
    have hT0 : noiseOp (liftedChainNoPerm 3 (1 / 2) (by norm_num) (by norm_num)) w =
        (1 / 4 : ℝ) • fun xG ↦ graphChi 3 A xG.2 := by
      funext xG
      have h1 := noiseOp_liftedChainNoPerm_apply_WSubspace (n := 3) (p := 1 / 2) (q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (A := A) (B := B)
        (by simp [isValidPair_iff, B]) (r := fun _ ↦ 1) (fun _ _ _ ↦ rfl) xG
      have hcardV : (edgeVertices 3 A).card = 2 := by
        have hV : edgeVertices 3 A = {0, 1} := by
          ext v; simp [A, e01, mem_edgeVertices_iff]
        rw [hV]; decide
      simp only [B, pBiasedChar_eq_prod, prod_empty, mul_one, card_empty, pow_zero, hcardV] at h1
      simp only [w, Pi.smul_apply, smul_eq_mul]
      rw [h1]
      norm_num
    -- Compute `liftedCoeff` of `T* w` on `({e02}, ∅)`: it equals `(1/4) * Pr_π[π⁻¹({e01}) = {e02}]
    -- > 0`.
    have hpos : 0 < liftedCoeff 3 (1 / 2) (by norm_num) (by norm_num)
        (noiseOp (liftedChain 3 (1 / 2) (by norm_num) (by norm_num)) w) {e02} ∅ := by
      rw [liftedChain_eq_mul, noiseOp_mul, hT0, map_smul, liftedCoeff_eq_innerPMF]
      change 0 < innerPMF (liftedPsi 3 (1 / 2) (by norm_num) (by norm_num))
        (fun x ↦ (1 / 4 : ℝ) * noiseOp (liftedPermuteChain 3) (fun xG ↦ graphChi 3 A xG.2) x)
        (liftedChar 3 (1 / 2) {e02} ∅)
      rw [innerPMF_const_mul_left]
      refine mul_pos (by norm_num) ?_
      have hstep (xG : (Fin 3 → Bool) × GraphBits 3) :
          noiseOp (liftedPermuteChain 3) (fun yH ↦ graphChi 3 A yH.2) xG =
            expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin 3)))
              (fun π ↦ graphChi 3 (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) xG.2) := by
        rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
        change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin 3))).map
            (fun π ↦ permuteLifted π xG)) (fun yH ↦ graphChi 3 A yH.2) = _
        rw [expectPMF_map]
        refine sum_congr rfl fun π _ ↦ ?_
        dsimp only
        rw [permuteLifted_eq_prod, graphChi_permuteGraph]
      rw [innerPMF_eq_expectPMF]
      simp_rw [hstep, liftedChar_eq_mul, pBiasedChar_eq_prod, prod_empty, mul_one, expectPMF_eq_sum,
        sum_mul, mul_sum]
      rw [sum_comm]
      have hterm (π : Equiv.Perm (Fin 3)) :
          ∑ xG : (Fin 3 → Bool) × GraphBits 3,
              (liftedPsi 3 (1 / 2) (by norm_num) (by norm_num) xG).toReal *
                (((PMF.uniformOfFintype (Equiv.Perm (Fin 3)) π).toReal *
                  graphChi 3 (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) xG.2) *
                  graphChi 3 {e02} xG.2) =
            (PMF.uniformOfFintype (Equiv.Perm (Fin 3)) π).toReal *
              if A.map (permuteEdgeEquiv π⁻¹).toEmbedding = {e02} then 1 else 0 := by
        have hpull : ∑ xG : (Fin 3 → Bool) × GraphBits 3,
              (liftedPsi 3 (1 / 2) (by norm_num) (by norm_num) xG).toReal *
                (((PMF.uniformOfFintype (Equiv.Perm (Fin 3)) π).toReal *
                  graphChi 3 (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) xG.2) *
                  graphChi 3 {e02} xG.2) =
            (PMF.uniformOfFintype (Equiv.Perm (Fin 3)) π).toReal *
              expectPMF (liftedPsi 3 (1 / 2) (by norm_num) (by norm_num))
                (fun xG ↦ (1 : ℝ) *
                  (graphChi 3 (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) xG.2 *
                    graphChi 3 {e02} xG.2)) := by
          rw [expectPMF_eq_sum, mul_sum]
          exact sum_congr rfl fun xG _ ↦ by ring
        rw [hpull,
          expectPMF_liftedPsi_mul (a := fun _ ↦ (1 : ℝ))
            (b := fun G ↦ graphChi 3 (A.map (permuteEdgeEquiv π⁻¹).toEmbedding) G *
              graphChi 3 {e02} G),
          expectPMF_const, one_mul, ← innerPMF_eq_expectPMF, innerPMF_erdosRenyi_graphChi]
      simp_rw [hterm]
      -- Swap `1` and `2` maps `e01` to `e02`, giving a strictly positive term.
      let τ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) (2 : Fin 3)
      have hτ : A.map (permuteEdgeEquiv τ⁻¹).toEmbedding = {e02} := by
        ext e
        simp only [A, mem_map, mem_singleton, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨e', rfl, rfl⟩
          apply Subtype.ext; apply Prod.ext <;> decide
        · intro he; subst he
          refine ⟨e01, rfl, ?_⟩
          apply Subtype.ext; apply Prod.ext <;> decide
      have hτ_pos : 0 < (PMF.uniformOfFintype (Equiv.Perm (Fin 3)) τ).toReal *
          if A.map (permuteEdgeEquiv τ⁻¹).toEmbedding = {e02} then (1 : ℝ) else 0 := by
        simp only [hτ, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply]
        exact ENNReal.toReal_pos (by simp) (by simp)
      exact Finset.sum_pos' (fun π _ ↦ by split_ifs <;> positivity) ⟨τ, mem_univ τ, hτ_pos⟩
    linarith

end Contraction

end Papers.arxiv_2505_01990
