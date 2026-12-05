module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.ABP
public import Papers.arxiv_2504_17020.PartialDerivatives
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_17020.SignCircuits

/-!
# Small-Depth Circuits and ABPs for pMC Value Functions and Partial Derivatives

This module formalizes Theorems 5, 7, and 9 (`thm:circuit-val`, `thm:part-der-val`, `thm:pmc2pds`,
`main.tex:396–431`) of `arXiv:2504.17020`, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using the restricted constant alphabet `SignConst = {-1, 0, 1}`:

* `thm_circuit_val`: **Theorem 5 (`thm:circuit-val`, `main.tex:396–398`)** — `SignConst` circuits
  `N i, D i` of size `|M|^{O(1)}` and depth `O(log |M| · log(nd))` representing every value
  function `g_i = ⟦N i⟧ / ⟦D i⟧`.
* `thm_part_der_val`: **Theorem 7 (`thm:part-der-val`, `main.tex:412–414`)** — `SignConst`
  multi-output circuits of size `|M|^{O(1)}` and depth `O(log |M| · log(nd))` representing
  `(g_i, ∂g_i/∂x₁, …, ∂g_i/∂xₘ)` with strictly positive squared denominator on all nonsingular
  valuations.
* `thm_pmc2pds`: **Theorem 9 (`thm:pmc2pds`, `main.tex:429–431`)** — ABPs of width `≤ 4`, size
  `|M|^{O(log(nd))}`, and unit-linear edge labels representing every partial derivative
  `∂g_i / ∂x_k`.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix Cslib.Circuits

/-! ### Theorem 5 (`thm:circuit-val`, `main.tex:396–398`) -/

/-- **Theorem 5 (`thm:circuit-val`, `main.tex:396–398`)**: For any pMC `M` with `n` states and
maximal transition degree `d = M.maxDegree`, there exist two families of `SignConst`-constant
polynomial arithmetic circuits `N i, D i` (`i : Fin n`) of polynomial size `|M|^{O(1)}` and depth
`O(log |M| · log(nd))` such that `⟦N i⟧ / ⟦D i⟧` equals the `i`-th value function `g_i` (both
pointwise on all nonsingular valuations and formally in `ℚ(x₁, …, xₘ)`). -/
theorem thm_circuit_val {m n : ℕ} (M : ParametricMC m n) :
    ∃ (N D : Fin n → Circuit (arithSignature SignConst) m 1),
      (∀ i : Fin n,
        (N i).size ≤ 10 ^ 8 * M.pmcSize ^ 26 ∧ (D i).size ≤ 10 ^ 8 * M.pmcSize ^ 26) ∧
      (∀ i : Fin n,
        (N i).depth ≤ 50 * (Nat.clog 2 M.pmcSize + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1) ∧
        (D i).depth ≤ 50 * (Nat.clog 2 M.pmcSize + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1)) ∧
      (∀ i : Fin n, ∀ v : Fin m → ℝ, (M.evalReachMatrix v).det ≠ 0 →
        evalReal (signCircPoly (D i) 0) v ≠ 0 ∧
        evalReal (signCircPoly (N i) 0) v / evalReal (signCircPoly (D i) 0) v =
          M.valueFunction i v) ∧
      (∀ i : Fin n,
        polyToRatFun m (signCircPoly (N i) 0) / polyToRatFun m (signCircPoly (D i) 0) =
          M.rationalValueFunction i) := by
  obtain ⟨cD, hcD_poly, hcD_sz, hcD_dep⟩ :=
    exists_signCircuit_det_of_intReachMatrix M (intReachMatrix M) (fun _ _ => Or.inl rfl)
  have hN_each : ∀ i : Fin n,
      ∃ cN : Circuit (arithSignature SignConst) m 1,
        signCircPoly cN 0 = ((intReachMatrix M).updateRow M.target (Pi.single i 1)).det ∧
        cN.size ≤ 10 ^ 8 * M.pmcSize ^ 26 ∧
        cN.depth ≤ 50 * (Nat.clog 2 M.pmcSize + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1) := by
    intro i
    refine exists_signCircuit_det_of_intReachMatrix M
      ((intReachMatrix M).updateRow M.target (Pi.single i 1)) fun r c => ?_
    by_cases hrt : r = M.target
    · subst hrt; simp only [Matrix.updateRow_self]
      by_cases hci : c = i
      · subst hci; right; right; simp [Pi.single_eq_same]
      · right; left; simp [Pi.single_eq_of_ne hci]
    · left; simp [Matrix.updateRow_ne hrt]
  choose cN hcN_poly hcN_sz hcN_dep using hN_each
  have hprod_pos : (0 : ℝ) < (rowDenProd M : ℝ) := by exact_mod_cast rowDenProd_pos M
  have hprod_neR : (rowDenProd M : ℝ) ≠ 0 := ne_of_gt hprod_pos
  have hprod_neQ : (rowDenProd M : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (rowDenProd_pos M))
  have hC_ne : polyToRatFun m (C (rowDenProd M : ℚ)) ≠ 0 := by
    intro h
    have h0 : C (rowDenProd M : ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (RatFun m)) (by simpa using h)
    exact hprod_neQ (MvPolynomial.C_injective (Fin m) ℚ (by simpa using h0))
  refine ⟨cN, fun _ => cD, fun i => ⟨hcN_sz i, hcD_sz⟩, fun i => ⟨hcN_dep i, hcD_dep⟩, ?_, ?_⟩
  · intro i v hdet
    have hD_ev : evalReal (signCircPoly cD 0) v = (rowDenProd M : ℝ) * evalReal M.valueDen v := by
      rw [hcD_poly, det_intReachMatrix, evalReal_mul, evalReal_C]; norm_cast
    have hN_ev : evalReal (signCircPoly (cN i) 0) v =
        (rowDenProd M : ℝ) * evalReal (M.valueNum i) v := by
      rw [hcN_poly i, adjugate_intReachMatrix_eq_det, evalReal_mul, evalReal_C]; norm_cast
    have hvden_ne : evalReal M.valueDen v ≠ 0 := by rwa [ParametricMC.evalReal_valueDen]
    refine ⟨by rw [hD_ev]; exact mul_ne_zero hprod_neR hvden_ne, ?_⟩
    rw [hN_ev, hD_ev, mul_div_mul_left _ _ hprod_neR, ParametricMC.valueFunction_eq_div]
  · intro i
    rw [hcN_poly i, hcD_poly, adjugate_intReachMatrix_eq_det, det_intReachMatrix,
      map_mul, map_mul, mul_div_mul_left _ _ hC_ne, ParametricMC.rationalValueFunction_eq_div]

/-! ### Active Variables and Multi-Output `SignConst` Embedding Helpers -/

private theorem SignProg.embedProgram {m : ℕ} (P : SignProg m) :
    ∀ {g : ℕ} (p : Program (arithSignature SignConst) m g),
      ∃ P' : SignProg m,
        P'.size ≤ P.size + g ∧ P.Extends P' ∧
        ∀ w : Wire m g,
          P'.HasWire (p.trace (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X w)
            (p.wireDepths w) := by
  intro g p
  induction p with
  | empty =>
    refine ⟨P, by simp, P.extends_refl, fun w => ?_⟩
    cases w with | input i => exact ⟨.input i, rfl, by simp⟩ | gate j => exact j.elim0
  | @gate g p line ih =>
    obtain ⟨P₁, hs₁, he₁, hPw⟩ := ih
    rcases line with ⟨op, ws⟩
    cases op with
    | const s =>
      obtain ⟨P₂, hs₂, he₂, hwc⟩ := P₁.push_const s
      refine ⟨P₂, by omega, P.extends_trans he₁ he₂, fun w => ?_⟩
      cases w with
      | input i => exact ⟨.input i, rfl, by simp⟩
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          simpa [Program.trace_gate_castSucc, Program.wireDepths_gateWire,
            Program.depths_gate_castSucc] using he₂ _ _ (hPw (.gate j'))
        | last =>
          rw [DepthProg.program_trace_gate_last]
          exact SignProg.hasWire_mono hwc (by simp [Program.wireDepths_gateWire,
            Program.depths_gate_last, Line.depth])
    | add =>
      obtain ⟨P₂, hs₂, he₂, hwa⟩ := P₁.push_add (hPw (ws 0)) (hPw (ws 1))
      refine ⟨P₂, by omega, P.extends_trans he₁ he₂, fun w => ?_⟩
      cases w with
      | input i => exact ⟨.input i, rfl, by simp⟩
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          simpa [Program.trace_gate_castSucc, Program.wireDepths_gateWire,
            Program.depths_gate_castSucc] using he₂ _ _ (hPw (.gate j'))
        | last =>
          rw [DepthProg.program_trace_gate_last]
          have hdep : max (p.wireDepths (ws 0)) (p.wireDepths (ws 1)) + 1 ≤
              (p.gate ⟨.add, ws⟩).wireDepths (.gate (Fin.last g)) := by
            simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
            let ln : Line (arithSignature SignConst) m g := ⟨ArithOp.add, ws⟩
            have hle := (Line.depth_le_add_one_iff
              (d := ln.depth p.wireDepths - 1) ln p.wireDepths).mp (by simp [ln, Line.depth])
            have h0 : p.wireDepths (ws 0) ≤ ln.depth p.wireDepths - 1 := hle 0
            have h1 : p.wireDepths (ws 1) ≤ ln.depth p.wireDepths - 1 := hle 1
            have hpos : 1 ≤ ln.depth p.wireDepths := by simp [ln, Line.depth]
            change max (p.wireDepths (ws 0)) (p.wireDepths (ws 1)) + 1 ≤ ln.depth p.wireDepths
            omega
          exact SignProg.hasWire_mono hwa hdep
    | mul =>
      obtain ⟨P₂, hs₂, he₂, hwm⟩ := P₁.push_mul (hPw (ws 0)) (hPw (ws 1))
      refine ⟨P₂, by omega, P.extends_trans he₁ he₂, fun w => ?_⟩
      cases w with
      | input i => exact ⟨.input i, rfl, by simp⟩
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          simpa [Program.trace_gate_castSucc, Program.wireDepths_gateWire,
            Program.depths_gate_castSucc] using he₂ _ _ (hPw (.gate j'))
        | last =>
          rw [DepthProg.program_trace_gate_last]
          have hdep : max (p.wireDepths (ws 0)) (p.wireDepths (ws 1)) + 1 ≤
              (p.gate ⟨.mul, ws⟩).wireDepths (.gate (Fin.last g)) := by
            simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
            let ln : Line (arithSignature SignConst) m g := ⟨ArithOp.mul, ws⟩
            have hle := (Line.depth_le_add_one_iff
              (d := ln.depth p.wireDepths - 1) ln p.wireDepths).mp (by simp [ln, Line.depth])
            have h0 : p.wireDepths (ws 0) ≤ ln.depth p.wireDepths - 1 := hle 0
            have h1 : p.wireDepths (ws 1) ≤ ln.depth p.wireDepths - 1 := hle 1
            have hpos : 1 ≤ ln.depth p.wireDepths := by simp [ln, Line.depth]
            change max (p.wireDepths (ws 0)) (p.wireDepths (ws 1)) + 1 ≤ ln.depth p.wireDepths
            omega
          exact SignProg.hasWire_mono hwm hdep

/-- Variables actually occurring in some transition polynomial of `M`. -/
private noncomputable def usedVars {m n : ℕ} (M : ParametricMC m n) : Finset (Fin m) :=
  Finset.univ.biUnion fun rc : Fin n × Fin n => (M.P rc.1 rc.2).support.biUnion Finsupp.support

private theorem usedVars_card_le_pmcSize {m n : ℕ} (M : ParametricMC m n) :
    (usedVars M).card ≤ M.pmcSize := by
  unfold usedVars
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ rc : Fin n × Fin n, ((M.P rc.1 rc.2).support.biUnion Finsupp.support).card
      ≤ ∑ rc : Fin n × Fin n, polyRepSize (M.P rc.1 rc.2) := by
        refine Finset.sum_le_sum fun rc _ => (Finset.card_biUnion_le).trans ?_
        calc ∑ α ∈ (M.P rc.1 rc.2).support, α.support.card
            ≤ ∑ _α ∈ (M.P rc.1 rc.2).support, (M.P rc.1 rc.2).totalDegree := by
              refine Finset.sum_le_sum fun α hα => ?_
              have hc : α.support.card ≤ α.sum (fun _ k => k) := by
                rw [Finsupp.sum]
                calc α.support.card = ∑ _k ∈ α.support, 1 := by simp
                  _ ≤ ∑ k ∈ α.support, α k :=
                      Finset.sum_le_sum fun k hk =>
                        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              exact hc.trans (MvPolynomial.le_totalDegree hα)
          _ = (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree := by simp
          _ ≤ polyRepSize (M.P rc.1 rc.2) := by
              rw [polyRepSize_eq_mul]
              have h1 : (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree ≤
                  (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree + 1 := Nat.le_succ _
              have h2 : 1 ≤ Nat.log 2 (maxCoeff (M.P rc.1 rc.2)) + 2 := by omega
              calc (M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree
                  = ((M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree) * 1 :=
                    (mul_one _).symm
                _ ≤ ((M.P rc.1 rc.2).support.card * (M.P rc.1 rc.2).totalDegree + 1) *
                      (Nat.log 2 (maxCoeff (M.P rc.1 rc.2)) + 2) := Nat.mul_le_mul h1 h2
    _ = M.pmcSize := by rw [ParametricMC.pmcSize_eq_sum, Fintype.sum_prod_type]

private theorem pderiv_det_eq_zero_of_entry {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ)) (k : Fin m)
    (h0 : ∀ r c : Fin n, pderiv k (A r c) = 0) : pderiv k A.det = 0 := by
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hsign : pderiv k ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) = 0 := by
    rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℚ) =
      C ((Equiv.Perm.sign σ : ℤ) : ℚ) by simp, pderiv_C]
  have hprod : pderiv k (∏ i : Fin n, A (σ i) i) = 0 := by
    suffices hgen : ∀ (s : Finset (Fin n)), pderiv k (∏ i ∈ s, A (σ i) i) = 0 from hgen Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h0 (σ a) a, ih,
        mul_zero, mul_zero, add_zero]
  rw [hsign, hprod, mul_zero, mul_zero, add_zero]

private theorem pderiv_intReachMatrix_eq_zero_of_notMem {m n : ℕ} (M : ParametricMC m n)
    {k : Fin m} (hk : k ∉ usedVars M) (r c : Fin n) : pderiv k (intReachMatrix M r c) = 0 := by
  have hp0 : pderiv k (M.P r c) = 0 := by
    ext α
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hmem : α + Finsupp.single k 1 ∈ (M.P r c).support
    · exfalso; apply hk
      unfold usedVars
      rw [Finset.mem_biUnion]
      refine ⟨(r, c), Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨α + Finsupp.single k 1, hmem, ?_⟩⟩
      simp [Finsupp.mem_support_iff, Finsupp.add_apply]
    · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
  rw [intReachMatrix_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero,
    add_zero]
  have hrm : pderiv k (M.reachMatrix r c) = 0 := by
    rw [ParametricMC.reachMatrix_apply]
    by_cases hex : r = M.sink ∨ r = M.target
    · simp only [hex, ite_true, sub_zero]
      by_cases hrc : r = c <;> simp [hrc]
    · simp only [hex, ite_false]
      rw [map_sub, hp0, sub_zero]
      split_ifs <;> simp
  rw [hrm, mul_zero]

/-! ### Theorem 7 (`thm:part-der-val`, `main.tex:412–414`) -/

/-- **Theorem 7 (`thm:part-der-val`, `main.tex:412–414`)**: For any pMC `M` with `n` states and
maximal transition degree `d = M.maxDegree`, there exist two families of multi-output
`SignConst`-constant polynomial circuits `N i, D i : Circuit (arithSignature SignConst) m (m + 1)`
of size `|M|^{O(1)}` and depth `O(log |M| · log(nd))` such that:
* output `0` computes `g_i = ⟦N i⟧₀ / ⟦D i⟧₀`,
* output `k.succ` computes `∂g_i / ∂x_k = ⟦N i⟧_{k+1} / ⟦D i⟧_{k+1}` (both formally in
  `ℚ(x₁, …, xₘ)` and analytically via `HasDerivAt`), and
* the denominator `⟦D i⟧_j` is strictly positive on every nonsingular valuation. -/
theorem thm_part_der_val {m n : ℕ} (M : ParametricMC m n) :
    ∃ (N D : Fin n → Circuit (arithSignature SignConst) m (m + 1)),
      (∀ i : Fin n,
        (N i).size ≤ 2 * 10 ^ 9 * M.pmcSize ^ 26 ∧ (D i).size ≤ 2 * 10 ^ 8 * M.pmcSize ^ 26) ∧
      (∀ i : Fin n,
        (N i).depth ≤ 220 * (Nat.clog 2 M.pmcSize + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1) ∧
        (D i).depth ≤ 60 * (Nat.clog 2 M.pmcSize + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1)) ∧
      (∀ i : Fin n, ∀ v : Fin m → ℝ, (M.evalReachMatrix v).det ≠ 0 →
        (∀ j : Fin (m + 1), 0 < evalReal (signCircPoly (D i) j) v) ∧
        evalReal (signCircPoly (N i) 0) v / evalReal (signCircPoly (D i) 0) v =
          M.valueFunction i v ∧
        ∀ k : Fin m,
          evalReal (signCircPoly (N i) k.succ) v / evalReal (signCircPoly (D i) k.succ) v =
            M.valuePartialDeriv i k v ∧
          HasDerivAt (fun t : ℝ => M.valueFunction i (Function.update v k t))
            (evalReal (signCircPoly (N i) k.succ) v / evalReal (signCircPoly (D i) k.succ) v)
            (v k)) ∧
      (∀ i : Fin n,
        polyToRatFun m (signCircPoly (N i) 0) / polyToRatFun m (signCircPoly (D i) 0) =
          M.rationalValueFunction i ∧
        ∀ k : Fin m,
          polyToRatFun m (signCircPoly (N i) k.succ) / polyToRatFun m (signCircPoly (D i) k.succ) =
            ratPDeriv k (M.rationalValueFunction i)) := by
  set L := M.pmcSize with hL_def
  have hL8 : 8 ≤ L := by have := M.two_mul_sq_le_pmcSize; have := M.hn; nlinarith
  set H := (Nat.clog 2 L + 1) * (Nat.clog 2 (n * M.maxDegree + 2) + 1)
  have hH1 : 1 ≤ H := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  -- Obtain the denominator circuit `cD₀` for `det(intReachMatrix M)` and its gradient `cD'`.
  obtain ⟨cD₀, hcD₀_poly, hcD₀_sz, hcD₀_dep⟩ :=
    exists_signCircuit_det_of_intReachMatrix M (intReachMatrix M) (fun _ _ => Or.inl rfl)
  rw [← hL_def] at hcD₀_sz hcD₀_dep
  rw [mul_assoc] at hcD₀_dep
  obtain ⟨cD', hcD'_sz, hcD'_dep, hcD'_0, hcD'_pd⟩ := thm_part_der_sign cD₀
  -- Build the squared denominator circuit `cDsq : Circuit (arithSignature SignConst) m (m + 1)`.
  let P_D0 : SignProg m := ⟨cD₀.size, cD₀.program⟩
  have hwD0 : P_D0.HasWire (signCircPoly cD₀ 0) cD₀.depth :=
    ⟨cD₀.outputs 0, rfl, (Circuit.depth_le_iff cD₀).mp le_rfl 0⟩
  obtain ⟨P_Dsq, hsDsq, _, wDsq, hwDsq, hdDsq⟩ := P_D0.push_mul hwD0 hwD0
  let cDsq : Circuit (arithSignature SignConst) m (m + 1) := ⟨P_Dsq.prog, fun _ => wDsq⟩
  have hcDsq_poly : ∀ j : Fin (m + 1), signCircPoly cDsq j =
    signCircPoly cD₀ 0 * signCircPoly cD₀ 0 :=
    fun _ => hwDsq
  have hcDsq_sz : cDsq.size ≤ 2 * 10 ^ 8 * L ^ 26 := by
    change P_Dsq.size ≤ 2 * 10 ^ 8 * L ^ 26
    have : 1 ≤ L ^ 26 := Nat.one_le_pow 26 L (by omega)
    dsimp only [P_D0] at hsDsq; omega
  have hcDsq_dep : cDsq.depth ≤ 60 * H := by
    rw [Circuit.depth_le_iff]; intro _; exact hdDsq.trans (by omega)
  -- For each state `i`, build the multi-output numerator circuit `cN i`.
  have hEach : ∀ i : Fin n,
      ∃ cN : Circuit (arithSignature SignConst) m (m + 1),
        cN.size ≤ 2 * 10 ^ 9 * L ^ 26 ∧
        cN.depth ≤ 220 * H ∧
        signCircPoly cN 0 = ((intReachMatrix M).updateRow M.target (Pi.single i 1)).det *
          (intReachMatrix M).det ∧
        ∀ k : Fin m, signCircPoly cN k.succ =
          pderiv k ((intReachMatrix M).updateRow M.target (Pi.single i 1)).det *
            (intReachMatrix M).det -
          ((intReachMatrix M).updateRow M.target (Pi.single i 1)).det *
            pderiv k (intReachMatrix M).det := by
    intro i
    let A_i := (intReachMatrix M).updateRow M.target (Pi.single i 1)
    obtain ⟨cN₀, hcN₀_poly, hcN₀_sz, hcN₀_dep⟩ :=
      exists_signCircuit_det_of_intReachMatrix M A_i fun r c => by
        by_cases hrt : r = M.target
        · subst hrt; simp only [A_i, Matrix.updateRow_self]
          by_cases hci : c = i
          · subst hci; right; right; simp [Pi.single_eq_same]
          · right; left; simp [Pi.single_eq_of_ne hci]
        · left; simp [A_i, Matrix.updateRow_ne hrt]
    rw [← hL_def] at hcN₀_sz hcN₀_dep
    rw [mul_assoc] at hcN₀_dep
    obtain ⟨cN', hcN'_sz, hcN'_dep, hcN'_0, hcN'_pd⟩ := thm_part_der_sign cN₀
    let P_empty : SignProg m := ⟨0, .empty⟩
    obtain ⟨P_1, hs1, _, hw0⟩ := P_empty.push_const .zero
    obtain ⟨P_2, hs2, he2, hwm1⟩ := P_1.push_const .negOne
    obtain ⟨P_3, hs3, he3, hPN'⟩ := P_2.embedProgram cN'.program
    obtain ⟨P_4, hs4, he4, hPD'⟩ := P_3.embedProgram cD'.program
    let Dbase := 4 * (50 * H) + 2
    have hN'D : cN'.depth ≤ Dbase := hcN'_dep.trans (by dsimp only [Dbase]; omega)
    have hD'D : cD'.depth ≤ Dbase := hcD'_dep.trans (by dsimp only [Dbase]; omega)
    have hwN0 : P_4.HasWire A_i.det Dbase := by
      have h := he4 _ _ (hPN' (cN'.outputs 0))
      have heq : cN'.program.trace (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X
          (cN'.outputs 0) = A_i.det := by
        change signCircPoly cN' 0 = A_i.det; rw [← hcN₀_poly]; exact hcN'_0
      rw [heq] at h
      exact SignProg.hasWire_mono h (((Circuit.depth_le_iff cN').mp le_rfl 0).trans hN'D)
    have hwD0' : P_4.HasWire (intReachMatrix M).det Dbase := by
      have h := hPD' (cD'.outputs 0)
      have heq : cD'.program.trace (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X
          (cD'.outputs 0) = (intReachMatrix M).det := by
        change signCircPoly cD' 0 = (intReachMatrix M).det; rw [← hcD₀_poly]; exact hcD'_0
      rw [heq] at h
      exact SignProg.hasWire_mono h (((Circuit.depth_le_iff cD').mp le_rfl 0).trans hD'D)
    have hwNpd : ∀ k : Fin m, P_4.HasWire (pderiv k A_i.det) Dbase := fun k => by
      have h := he4 _ _ (hPN' (cN'.outputs k.succ))
      have heq : cN'.program.trace (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X
          (cN'.outputs k.succ) = pderiv k A_i.det := by
        change signCircPoly cN' k.succ = pderiv k A_i.det; rw [← hcN₀_poly]; exact hcN'_pd k
      rw [heq] at h
      exact SignProg.hasWire_mono h (((Circuit.depth_le_iff cN').mp le_rfl k.succ).trans hN'D)
    have hwDpd : ∀ k : Fin m, P_4.HasWire (pderiv k (intReachMatrix M).det) Dbase := fun k => by
      have h := hPD' (cD'.outputs k.succ)
      have heq : cD'.program.trace (arithInterpretationWith SignConst (C ∘ SignConst.toRat)) X
          (cD'.outputs k.succ) = pderiv k (intReachMatrix M).det := by
        change signCircPoly cD' k.succ = pderiv k (intReachMatrix M).det
        rw [← hcD₀_poly]; exact hcD'_pd k
      rw [heq] at h
      exact SignProg.hasWire_mono h (((Circuit.depth_le_iff cD').mp le_rfl k.succ).trans hD'D)
    have hw0_4 : P_4.HasWire 0 1 := by simpa using he4 _ _ (he3 _ _ (he2 _ _ hw0))
    have hwm1_4 : P_4.HasWire (C (-1)) 1 := by simpa using he4 _ _ (he3 _ _ hwm1)
    obtain ⟨P_5, hs5, he5, hwND⟩ := P_4.push_mul hwN0 hwD0'
    -- Synthesize quotient numerators only for `k ∈ usedVars M` (`≤ L` variables, 4 gates each).
    let activeList : List (Fin m) := (usedVars M).toList
    have hQuotList : ∀ (ks : List (Fin m)),
        ∃ P : SignProg m,
          P.size ≤ P_5.size + 4 * ks.length ∧ P_5.Extends P ∧
          ∀ k ∈ ks, P.HasWire (pderiv k A_i.det * (intReachMatrix M).det -
            A_i.det * pderiv k (intReachMatrix M).det) (Dbase + 3) := by
      intro ks
      induction ks with
      | nil => exact ⟨P_5, by simp, P_5.extends_refl, fun _ h => by simp at h⟩
      | cons k rest ih =>
        obtain ⟨P, hsP, heP, hdone⟩ := ih
        have hP4P : P_4.Extends P := P_4.extends_trans he5 heP
        obtain ⟨Q₁, hq1, heq1, ht1⟩ := P.push_mul (hP4P _ _ (hwNpd k)) (hP4P _ _ hwD0')
        obtain ⟨Q₂, hq2, heq2, ht2⟩ :=
          Q₁.push_mul (heq1 _ _ (hP4P _ _ hwN0)) (heq1 _ _ (hP4P _ _ (hwDpd k)))
        obtain ⟨Q₃, hq3, heq3, ht2neg⟩ :=
          Q₂.push_mul (heq2 _ _ (heq1 _ _ (hP4P _ _ hwm1_4))) ht2
        obtain ⟨Q₄, hq4, heq4, hqsum⟩ := Q₃.push_add (heq3 _ _ (heq2 _ _ ht1)) ht2neg
        have hsub_eq : pderiv k A_i.det * (intReachMatrix M).det +
            C (-1 : ℚ) * (A_i.det * pderiv k (intReachMatrix M).det) =
            pderiv k A_i.det * (intReachMatrix M).det -
              A_i.det * pderiv k (intReachMatrix M).det := by
          simp [sub_eq_add_neg]
        rw [hsub_eq] at hqsum
        have he_step : P.Extends Q₄ :=
          P.extends_trans heq1 (Q₁.extends_trans heq2 (Q₂.extends_trans heq3 heq4))
        refine ⟨Q₄, by simp only [List.length_cons]; omega, P_5.extends_trans heP he_step,
          fun r hr => ?_⟩
        rw [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact SignProg.hasWire_mono hqsum (by omega)
        · exact he_step _ _ (hdone r hr)
    obtain ⟨P_fin, hsFin, heFin, hFin_act⟩ := hQuotList activeList
    have hD_fin : Dbase + 3 ≤ 220 * H := by dsimp only [Dbase]; omega
    obtain ⟨w0, hw0_fin, hd0_fin⟩ :=
      SignProg.hasWire_mono (heFin _ _ hwND) (by omega : max Dbase Dbase + 1 ≤ 220 * H)
    have hAllPD : ∀ k : Fin m,
        P_fin.HasWire (pderiv k A_i.det * (intReachMatrix M).det -
          A_i.det * pderiv k (intReachMatrix M).det) (220 * H) := by
      intro k
      by_cases hk : k ∈ usedVars M
      · exact SignProg.hasWire_mono (hFin_act k (Finset.mem_toList.mpr hk)) hD_fin
      · have hD0 : pderiv k (intReachMatrix M).det = 0 :=
          pderiv_det_eq_zero_of_entry (intReachMatrix M) k
            (pderiv_intReachMatrix_eq_zero_of_notMem M hk)
        have hN0 : pderiv k A_i.det = 0 := by
          refine pderiv_det_eq_zero_of_entry A_i k fun r c => ?_
          by_cases hrt : r = M.target
          · subst hrt; simp only [A_i, Matrix.updateRow_self]
            by_cases hci : c = i
            · subst hci; simp [Pi.single_eq_same]
            · simp [Pi.single_eq_of_ne hci]
          · simp only [A_i, Matrix.updateRow_ne hrt]
            exact pderiv_intReachMatrix_eq_zero_of_notMem M hk r c
        rw [hN0, hD0, zero_mul, mul_zero, sub_self]
        exact SignProg.hasWire_mono (heFin _ _ (he5 _ _ hw0_4)) (by omega)
    choose wpd hwpd hdpd using hAllPD
    let outs : Fin (m + 1) → Wire m P_fin.size := Fin.cases w0 wpd
    refine ⟨⟨P_fin.prog, outs⟩, ?_, ?_, hw0_fin, fun k => hwpd k⟩
    · change P_fin.size ≤ 2 * 10 ^ 9 * L ^ 26
      have hact_le : activeList.length ≤ L := by
        dsimp only [activeList]; rw [Finset.length_toList]; exact usedVars_card_le_pmcSize M
      have hL26 : L ≤ L ^ 26 := Nat.le_self_pow (by decide) L
      have h1L26 : 1 ≤ L ^ 26 := Nat.one_le_pow 26 L (by omega)
      dsimp only [P_empty] at hs1
      omega
    · rw [Circuit.depth_le_iff]
      intro j; induction j using Fin.cases with | zero => exact hd0_fin | succ k => exact hdpd k
  choose cN hcN_sz hcN_dep hcN_0 hcN_pd using hEach
  have hprod_pos : (0 : ℝ) < (rowDenProd M : ℝ) := by exact_mod_cast rowDenProd_pos M
  have hprod_neR : (rowDenProd M : ℝ) ≠ 0 := ne_of_gt hprod_pos
  have hprod_neQ : (rowDenProd M : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (rowDenProd_pos M))
  have hC_ne : polyToRatFun m (C (rowDenProd M : ℚ)) ≠ 0 := by
    intro h
    have h0 : C (rowDenProd M : ℚ) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (RatFun m)) (by simpa using h)
    exact hprod_neQ (MvPolynomial.C_injective (Fin m) ℚ (by simpa using h0))
  refine ⟨cN, fun _ => cDsq, fun i => ⟨hcN_sz i, hcDsq_sz⟩,
    fun i => ⟨by rw [mul_assoc]; exact hcN_dep i, by rw [mul_assoc]; exact hcDsq_dep⟩, ?_, ?_⟩
  · intro i v hdet
    have hvden_ne : evalReal M.valueDen v ≠ 0 := by rwa [ParametricMC.evalReal_valueDen]
    have hD0_ev : evalReal (signCircPoly cD₀ 0) v = (rowDenProd M : ℝ) * evalReal M.valueDen v := by
      rw [hcD₀_poly, det_intReachMatrix, evalReal_mul, evalReal_C]; norm_cast
    have hD0_ne : evalReal (signCircPoly cD₀ 0) v ≠ 0 := by
      rw [hD0_ev]; exact mul_ne_zero hprod_neR hvden_ne
    have hDsq_ev : ∀ j : Fin (m + 1), evalReal (signCircPoly cDsq j) v =
        (rowDenProd M : ℝ) ^ 2 * (evalReal M.valueDen v) ^ 2 := fun j => by
      rw [hcDsq_poly j, evalReal_mul, hD0_ev]; ring
    refine ⟨fun j => by rw [hcDsq_poly j, evalReal_mul]; exact mul_self_pos.mpr hD0_ne, ?_, ?_⟩
    · rw [hcN_0 i, hcDsq_poly 0, adjugate_intReachMatrix_eq_det, det_intReachMatrix, hcD₀_poly,
        det_intReachMatrix]
      simp only [evalReal_mul, evalReal_C]
      have hsq_ne : ((rowDenProd M : ℚ) : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hprod_neR)
      rw [ParametricMC.valueFunction_eq_div]
      field_simp [hsq_ne, hvden_ne]
    · intro k
      have hpd_val : evalReal (signCircPoly (cN i) k.succ) v /
            evalReal (signCircPoly cDsq k.succ) v = M.valuePartialDeriv i k v := by
        rw [hcN_pd i k, hDsq_ev k.succ, adjugate_intReachMatrix_eq_det, det_intReachMatrix]
        have hpdN : pderiv k (C (rowDenProd M : ℚ) * M.valueNum i) =
            C (rowDenProd M : ℚ) * pderiv k (M.valueNum i) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero]
        have hpdD : pderiv k (C (rowDenProd M : ℚ) * M.valueDen) =
            C (rowDenProd M : ℚ) * pderiv k M.valueDen := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero]
        rw [hpdN, hpdD, ParametricMC.valuePartialDeriv_eq_div, ParametricMC.valuePartialDerivNum_eq,
          ParametricMC.valuePartialDerivDen_eq]
        simp only [evalReal_sub, evalReal_mul, evalReal_C, sq]
        push_cast
        have hsq_ne : (rowDenProd M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hprod_neR
        field_simp [hsq_ne, hvden_ne]
      exact ⟨hpd_val, hpd_val.symm ▸ M.hasDerivAt_valueFunction_update i k v hdet⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [hcN_0 i, hcDsq_poly 0, hcD₀_poly, adjugate_intReachMatrix_eq_det, det_intReachMatrix,
        ParametricMC.rationalValueFunction_eq_div]
      simp only [map_mul]
      by_cases hD0 : polyToRatFun m M.valueDen = 0
      · simp [hD0]
      · field_simp [hC_ne, hD0]
    · intro k
      rw [hcN_pd i k, hcDsq_poly k.succ, hcD₀_poly, adjugate_intReachMatrix_eq_det,
        det_intReachMatrix]
      have hpdN : pderiv k (C (rowDenProd M : ℚ) * M.valueNum i) =
          C (rowDenProd M : ℚ) * pderiv k (M.valueNum i) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero]
      have hpdD : pderiv k (C (rowDenProd M : ℚ) * M.valueDen) =
          C (rowDenProd M : ℚ) * pderiv k M.valueDen := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero]
      rw [hpdN, hpdD, ParametricMC.rationalValueFunction_eq_div]
      by_cases hD0 : polyToRatFun m M.valueDen = 0
      · simp [hD0]
      · rw [ratPDeriv_div k hD0, ratPDeriv_poly, ratPDeriv_poly]
        simp only [map_sub, map_mul]
        field_simp [hC_ne, hD0]
        ring

/-! ### Theorem 9 (`thm:pmc2pds`, `main.tex:429–431`) -/

/-- **Theorem 9 (`thm:pmc2pds`, `main.tex:429–431`)**: For any pMC `M` with `n` states and maximal
transition degree `d = M.maxDegree`, there exist families of algebraic branching programs
`N i k, D i k : ABP m` (`i : Fin n`, `k : Fin m`) of width `≤ 4`, quasi-polynomial size
`≤ |M|^{884 · (⌈log₂(nd + 2)⌉ + 1)}`, and unit-linear edge labels (`maxEdgeSupport ≤ 1`,
`maxEdgeCoeff ≤ 1`, `maxEdgeRepSize ≤ 4`) such that `⟦N i k⟧ / ⟦D i k⟧` equals `∂g_i / ∂x_k`
(with `⟦D i k⟧(v) > 0` at every nonsingular valuation `v`). -/
theorem thm_pmc2pds {m n : ℕ} (M : ParametricMC m n) :
    ∃ (N D : Fin n → Fin m → ABP m),
      (∀ i k, (N i k).width ≤ 4 ∧ (D i k).width ≤ 4) ∧
      (∀ i k,
        (N i k).size ≤ M.pmcSize ^ (884 * (Nat.clog 2 (n * M.maxDegree + 2) + 1)) ∧
        (D i k).size ≤ M.pmcSize ^ (884 * (Nat.clog 2 (n * M.maxDegree + 2) + 1))) ∧
      (∀ i k,
        (N i k).maxEdgeSupport ≤ 1 ∧ (N i k).maxEdgeCoeff ≤ 1 ∧ (N i k).maxEdgeRepSize ≤ 4 ∧
        (D i k).maxEdgeSupport ≤ 1 ∧ (D i k).maxEdgeCoeff ≤ 1 ∧ (D i k).maxEdgeRepSize ≤ 4) ∧
      (∀ i k, ∀ v : Fin m → ℝ, (M.evalReachMatrix v).det ≠ 0 →
        0 < evalReal (D i k).eval v ∧
        evalReal (N i k).eval v / evalReal (D i k).eval v = M.valuePartialDeriv i k v ∧
        HasDerivAt (fun t : ℝ => M.valueFunction i (Function.update v k t))
          (evalReal (N i k).eval v / evalReal (D i k).eval v) (v k)) ∧
      (∀ i k,
        polyToRatFun m (N i k).eval / polyToRatFun m (D i k).eval =
          ratPDeriv k (M.rationalValueFunction i)) := by
  let L := M.pmcSize
  have hL8 : 8 ≤ L := by have := M.two_mul_sq_le_pmcSize; have := M.hn; nlinarith
  set H := Nat.clog 2 (n * M.maxDegree + 2) + 1
  have hH1 : 1 ≤ H := Nat.succ_pos _
  -- Key exponent bound: `3 * 4 ^ dep + 2 ≤ L ^ (884 * H)` when `dep ≤ 220 * (clog 2 L + 1) * H`.
  have hPowBound : ∀ dep : ℕ, dep ≤ 220 * (Nat.clog 2 L + 1) * H →
      3 * 4 ^ dep + 2 ≤ L ^ (884 * H) := by
    intro dep hdep
    have h2clog : 2 ^ Nat.clog 2 L ≤ 2 * L := by
      have hk_pos : 0 < Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
      have hprev : 2 ^ (Nat.clog 2 L - 1) < L := by
        by_contra h; push Not at h
        have := Nat.clog_le_of_le_pow h; omega
      have hsplit : 2 ^ Nat.clog 2 L = 2 * 2 ^ (Nat.clog 2 L - 1) := by
        conv_lhs => rw [show Nat.clog 2 L = (Nat.clog 2 L - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have h4L : 4 ^ (Nat.clog 2 L + 1) ≤ L ^ 4 := by
      have h4eq : 4 ^ (Nat.clog 2 L + 1) = 4 * (2 ^ Nat.clog 2 L) ^ 2 := by
        rw [pow_succ, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm 2 (Nat.clog 2 L),
          pow_mul, mul_comm]
      rw [h4eq]
      have h16 : 16 ≤ L ^ 2 := by nlinarith
      calc 4 * (2 ^ Nat.clog 2 L) ^ 2 ≤ 4 * (2 * L) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2clog 2)
        _ = 16 * L ^ 2 := by ring
        _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) h16
        _ = L ^ 4 := by ring
    have hclog_ge1 : 1 ≤ Nat.clog 2 L := Nat.clog_pos (by decide) (by omega)
    have hdep2 : dep + 2 ≤ (Nat.clog 2 L + 1) * (221 * H) := by
      have hmul : 2 ≤ (Nat.clog 2 L + 1) * H := by
        calc 2 = 2 * 1 := (mul_one 2).symm
          _ ≤ (Nat.clog 2 L + 1) * H := Nat.mul_le_mul (by omega) hH1
      calc dep + 2 ≤ 220 * (Nat.clog 2 L + 1) * H + 2 := Nat.add_le_add_right hdep 2
        _ ≤ 220 * (Nat.clog 2 L + 1) * H + (Nat.clog 2 L + 1) * H := Nat.add_le_add_left hmul _
        _ = (Nat.clog 2 L + 1) * (221 * H) := by ring
    calc 3 * 4 ^ dep + 2 ≤ 4 ^ (dep + 2) := by
          have : 1 ≤ 4 ^ dep := Nat.one_le_pow dep 4 (by decide)
          rw [pow_succ, pow_succ]; omega
      _ ≤ 4 ^ ((Nat.clog 2 L + 1) * (221 * H)) := Nat.pow_le_pow_right (by decide) hdep2
      _ = (4 ^ (Nat.clog 2 L + 1)) ^ (221 * H) := by rw [pow_mul]
      _ ≤ (L ^ 4) ^ (221 * H) := Nat.pow_le_pow_left h4L _
      _ = L ^ (884 * H) := by rw [← pow_mul, show 4 * (221 * H) = 884 * H by ring]
  obtain ⟨cN, cD, _, hdep, hreal, hrat⟩ := thm_part_der_val M
  have hProj : ∀ (c : Circuit (arithSignature SignConst) m (m + 1)) (j : Fin (m + 1)),
      ∃ c1 : Circuit (arithSignature SignConst) m 1,
        signCircPoly c1 0 = signCircPoly c j ∧ c1.depth ≤ c.depth := fun c j =>
    ⟨⟨c.program, fun _ => c.outputs j⟩, rfl, by
      rw [Circuit.depth_le_iff]; intro _; exact (Circuit.depth_le_iff c).mp le_rfl j⟩
  have hBuild : ∀ (i : Fin n) (k : Fin m),
      ∃ (AN AD : ABP m),
        AN.eval = signCircPoly (cN i) k.succ ∧ AD.eval = signCircPoly (cD i) k.succ ∧
        AN.width ≤ 4 ∧ AD.width ≤ 4 ∧
        AN.size ≤ L ^ (884 * H) ∧ AD.size ≤ L ^ (884 * H) ∧
        AN.maxEdgeSupport ≤ 1 ∧ AN.maxEdgeCoeff ≤ 1 ∧ AN.maxEdgeRepSize ≤ 4 ∧
        AD.maxEdgeSupport ≤ 1 ∧ AD.maxEdgeCoeff ≤ 1 ∧ AD.maxEdgeRepSize ≤ 4 := by
    intro i k
    obtain ⟨cN1, hcN1_eq, hcN1_dep⟩ := hProj (cN i) k.succ
    obtain ⟨cD1, hcD1_eq, hcD1_dep⟩ := hProj (cD i) k.succ
    obtain ⟨AN, hAN_ev, hAN_w, hAN_sz, hAN_s, hAN_c, hAN_r⟩ := thm_ben_or_cleve_sign cN1
    obtain ⟨AD, hAD_ev, hAD_w, hAD_sz, hAD_s, hAD_c, hAD_r⟩ := thm_ben_or_cleve_sign cD1
    have hD_dep_le : 60 * (Nat.clog 2 L + 1) * H ≤ 220 * (Nat.clog 2 L + 1) * H :=
      Nat.mul_le_mul_right H (Nat.mul_le_mul_right (Nat.clog 2 L + 1) (by decide))
    refine ⟨AN, AD, hAN_ev.trans hcN1_eq, hAD_ev.trans hcD1_eq, hAN_w, hAD_w,
      hAN_sz.trans (hPowBound cN1.depth (hcN1_dep.trans (hdep i).1)),
      hAD_sz.trans (hPowBound cD1.depth (hcD1_dep.trans ((hdep i).2.trans hD_dep_le))),
      hAN_s, hAN_c, hAN_r, hAD_s, hAD_c, hAD_r⟩
  choose AN AD hAN_ev hAD_ev hAN_w hAD_w hAN_sz hAD_sz hAN_s hAN_c hAN_r hAD_s hAD_c hAD_r using
    hBuild
  refine ⟨AN, AD, fun i k => ⟨hAN_w i k, hAD_w i k⟩, fun i k => ⟨hAN_sz i k, hAD_sz i k⟩,
    fun i k => ⟨hAN_s i k, hAN_c i k, hAN_r i k, hAD_s i k, hAD_c i k, hAD_r i k⟩, ?_, ?_⟩
  · intro i k v hdet
    obtain ⟨hDpos, _, hpd⟩ := hreal i v hdet
    rw [hAN_ev i k, hAD_ev i k]
    exact ⟨hDpos k.succ, (hpd k).1, (hpd k).2⟩
  · intro i k
    rw [hAN_ev i k, hAD_ev i k]
    exact (hrat i).2 k

end Papers.arxiv_2504_17020
