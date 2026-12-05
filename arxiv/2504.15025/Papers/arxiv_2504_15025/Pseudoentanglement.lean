module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.Pseudoresources
public import Papers.arxiv_2504_15025.RelativeEntropyEntanglement

/-!
# Cryptography from Pure and Mixed Pseudoentanglement (`arXiv:2504.15025`, §5.1–5.2)

This module formalizes Sections 5.1 and 5.2 of `arXiv:2504.15025`:
* `KeyedQPTStateGenerator.traceRight` and `EnsembleCompIndistinguishable.partialTraceRight`:
  subsystem-tracing combinators preserving QPT generation and computational indistinguishability.
* `PurePseudoentanglement` (Definition `def:P-PES`, `main.tex:639–654`), **Theorem
  `lem:polypseudo`** (`purePseudoentanglement_implies_epfi` and the stronger
  `purePseudoentanglement_implies_epfi_of_inv_poly` for any `η ≥ 1/poly`), and **Remark 5.3**
  (`purePseudoentanglement_implies_epfi_of_subsystem_indist`, `main.tex:695–701`).
* `MixedPseudoentanglement` (Definition `def:M-PSE`, `main.tex:710–723`), **Corollary
  `lem:mixpolypseudo`** (`mixedPseudoentanglement_implies_epfi`, `main.tex:747–749`), and the
  asymptotic computational entanglement-gap corollary (`comp_entanglement_gap_implies_epfi`,
  `main.tex:739–753`).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Cslib.Crypto Turing.MultiTapeTM Filter
open scoped MatrixOrder ComplexOrder Kronecker NNReal Topology

section SubsystemTraceAndPurePseudoentanglement

/-! ### Tracing out subsystem `B` for QPT generators and distinguishers (Section 5.1) -/

/-- Tracing out the `nB(λ)` right qubits of a `KeyedQPTStateGenerator` producing `nA(λ) + nB(λ)`
qubits simply moves those `nB(λ)` qubits into the ancilla register (identical gate list). -/
@[expose] def KeyedQPTStateGenerator.traceRight {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    {nA nB : ℕ → ℕ} (hn : G.outQubits = fun lam => nA lam + nB lam)
    (hnA : ComputableInPolyTime nA encUnary encUnary)
    (hnB : ComputableInPolyTime nB encUnary encUnary) :
    KeyedQPTStateGenerator κ where
  outQubits := nA
  ancQubits lam := nB lam + G.ancQubits lam
  gates := G.gates
  computable_out := hnA
  computable_anc := ComputableInPolyTime.unary_add' hnB G.computable_anc
  computable_gates := G.computable_gates
  wf lam k g hg := by
    have h := G.wf lam k g hg
    rw [congrFun hn lam, add_assoc] at h
    exact h

/-- `G.traceRight` outputs exactly `Tr_B(ρ_{AB}^k)` on `Fin (nA lam) → Bool`. -/
theorem KeyedQPTStateGenerator.outputState_traceRight {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    {nA nB : ℕ → ℕ} (hn : G.outQubits = fun lam => nA lam + nB lam)
    (hnA : ComputableInPolyTime nA encUnary encUnary)
    (hnB : ComputableInPolyTime nB encUnary encUnary)
    (lam : ℕ) (k : Fin (κ lam) → Bool) :
    (G.traceRight hn hnA hnB).outputState lam k =
      Cslib.Quantum.partialTraceRight (unflattenBipartite (nA lam) (nB lam)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hn lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hn lam)) (Equiv.refl Bool))
          (G.outputState lam k))) := by
  let a := nA lam
  let b := nB lam
  let anc := G.ancQubits lam
  have hdim : G.outQubits lam + anc = a + (b + anc) := by
    rw [congrFun hn lam]; omega
  refine Matrix.ext fun (x₁ x₂ : Fin a → Bool) => ?_
  have h1 : (G.traceRight hn hnA hnB).outputState lam k x₁ x₂ =
      ∑ r : Fin (b + anc) → Bool,
        ((G.traceRight hn hnA hnB).pureVec lam k).ofLp (x₁, r) *
          star (((G.traceRight hn hnA hnB).pureVec lam k).ofLp (x₂, r)) :=
    (G.traceRight hn hnA hnB).outputState_apply lam k x₁ x₂
  rw [h1, Cslib.Quantum.partialTraceRight_apply]
  have hrhs_term : ∀ (yB : Fin b → Bool),
      unflattenBipartite a b
        (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hn lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hn lam)) (Equiv.refl Bool))
          (G.outputState lam k)) (x₁, yB) (x₂, yB) =
      ∑ r₀ : Fin anc → Bool,
        (G.pureVec lam k).ofLp
            (bitAppend x₁ yB ∘ finCongr (congrFun hn lam), r₀) *
          star ((G.pureVec lam k).ofLp
            (bitAppend x₂ yB ∘ finCongr (congrFun hn lam), r₀)) := fun yB => by
    rw [unflattenBipartite_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.arrowCongr_symm, Equiv.refl_symm]
    exact G.outputState_apply lam k _ _
  rw [Finset.sum_congr rfl fun yB _ => hrhs_term yB]
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv (bitAppendEquiv b anc).symm _ _ (fun r => ?_)]
  have hba : ∀ (xA : Fin a → Bool),
      bitAppend (bitAppend xA ((bitAppendEquiv b anc).symm r).1 ∘ finCongr (congrFun hn lam))
          ((bitAppendEquiv b anc).symm r).2 ∘ finCongr hdim.symm =
        bitAppend xA r := by
    intro xA
    have hr_eq : bitAppend ((bitAppendEquiv b anc).symm r).1 ((bitAppendEquiv b anc).symm r).2 =
        r := (bitAppendEquiv b anc).apply_symm_apply r
    funext i
    simp only [Function.comp_apply, bitAppend_apply, finCongr_apply, Fin.val_cast]
    by_cases hi1 : (i : ℕ) < a
    · have hi2 : (i : ℕ) < G.outQubits lam := by rw [congrFun hn lam]; omega
      simp only [hi1, hi2, ↓reduceDIte]
    · by_cases hi2 : (i : ℕ) < G.outQubits lam
      · have hi_ab : (i : ℕ) < a + b := by rw [← congrFun hn lam]; exact hi2
        have hlt_b : (i : ℕ) - a < b := by omega
        simp only [hi1, hi2, ↓reduceDIte]
        have hr_val := congrFun hr_eq ⟨(i : ℕ) - a, by omega⟩
        simp only [bitAppend_apply, hlt_b, ↓reduceDIte] at hr_val
        exact hr_val
      · have hge_b : ¬((i : ℕ) - a < b) := by
          have : a + b ≤ (i : ℕ) := by rw [← congrFun hn lam]; omega
          omega
        simp only [hi1, hi2, ↓reduceDIte]
        have hr_val := congrFun hr_eq ⟨(i : ℕ) - a, by omega⟩
        simp only [bitAppend_apply, hge_b, ↓reduceDIte] at hr_val
        have hsub : (i : ℕ) - G.outQubits lam = (i : ℕ) - a - b := by
          rw [congrFun hn lam]; omega
        rw [← hr_val]
        exact congrArg ((bitAppendEquiv b anc).symm r).2 (Fin.ext hsub)
  have hpure_eq : ∀ (xA : Fin a → Bool),
      ((G.traceRight hn hnA hnB).pureVec lam k).ofLp (xA, r) =
        (G.pureVec lam k).ofLp
          (bitAppend xA ((bitAppendEquiv b anc).symm r).1 ∘ finCongr (congrFun hn lam),
            ((bitAppendEquiv b anc).symm r).2) := fun xA => by
    have hp1 := (G.traceRight hn hnA hnB).pureVec_apply lam k xA r
    have hp2 := G.pureVec_apply lam k
      (bitAppend xA ((bitAppendEquiv b anc).symm r).1 ∘ finCongr (congrFun hn lam))
      ((bitAppendEquiv b anc).symm r).2
    rw [hp1, hp2]
    have hmat := ofCodes_matrix_finCongr hdim (G.gates lam k)
      (bitAppend (bitAppend xA ((bitAppendEquiv b anc).symm r).1 ∘ finCongr (congrFun hn lam))
        ((bitAppendEquiv b anc).symm r).2)
      (fun _ => false)
    rw [hba xA] at hmat
    exact hmat
  rw [hpure_eq x₁, hpure_eq x₂]

/-- Wire embedding placing `D`'s `r * nA + adv + anc` wires onto the `A`-blocks and advice/ancilla
blocks of a `(r * (nA + nB) + adv + anc)`-qubit distinguisher `D'`, leaving the `r * nB` `B`-qubits
untouched. -/
private def liftTraceRightMap (r nA nB : ℕ) (w : ℕ) : ℕ :=
  if w < r * nA then (w / nA) * (nA + nB) + w % nA else r * (nA + nB) + (w - r * nA)

private def liftTraceRightEmb (r nA nB adv anc : ℕ) :
    Fin (r * nA + adv + anc) ↪ Fin (r * (nA + nB) + adv + anc) where
  toFun w := ⟨liftTraceRightMap r nA nB w, by
    unfold liftTraceRightMap
    split_ifs with hw
    · have hnA_pos : 0 < nA := by
        by_contra h0; push Not at h0
        have hzero : nA = 0 := by omega
        simp [hzero] at hw
      have hw' : (w : ℕ) < nA * r := by linarith [mul_comm r nA]
      have hdiv : (w : ℕ) / nA < r := Nat.div_lt_of_lt_mul hw'
      have hmod : (w : ℕ) % nA < nA := Nat.mod_lt _ hnA_pos
      have hmul : ((w : ℕ) / nA + 1) * (nA + nB) ≤ r * (nA + nB) :=
        Nat.mul_le_mul_right (nA + nB) (by omega)
      nlinarith
    · have hmul : r * nA ≤ r * (nA + nB) := Nat.mul_le_mul_left r (Nat.le_add_right nA nB)
      omega⟩
  inj' w₁ w₂ h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    unfold liftTraceRightMap at hv
    split_ifs at hv with h1 h2 h2
    · have hnA_pos : 0 < nA := by
        by_contra h0; push Not at h0
        have hzero : nA = 0 := by omega
        simp [hzero] at h1
      have hmod1 : (w₁ : ℕ) % nA < nA + nB := (Nat.mod_lt _ hnA_pos).trans_le (Nat.le_add_right _ _)
      have hmod2 : (w₂ : ℕ) % nA < nA + nB := (Nat.mod_lt _ hnA_pos).trans_le (Nat.le_add_right _ _)
      have hAB_pos : 0 < nA + nB := by omega
      have hdiv_eq : (w₁ : ℕ) / nA = (w₂ : ℕ) / nA := by
        have hq := congrArg (· / (nA + nB)) hv
        have h1' : ((w₁ : ℕ) / nA) * (nA + nB) + (w₁ : ℕ) % nA =
            (nA + nB) * ((w₁ : ℕ) / nA) + (w₁ : ℕ) % nA := by ring
        have h2' : ((w₂ : ℕ) / nA) * (nA + nB) + (w₂ : ℕ) % nA =
            (nA + nB) * ((w₂ : ℕ) / nA) + (w₂ : ℕ) % nA := by ring
        rw [h1', h2', Nat.mul_add_div hAB_pos, Nat.mul_add_div hAB_pos,
          Nat.div_eq_of_lt hmod1, Nat.div_eq_of_lt hmod2, add_zero, add_zero] at hq
        exact hq
      have hmod_eq : (w₁ : ℕ) % nA = (w₂ : ℕ) % nA := by rw [hdiv_eq] at hv; omega
      have hdm1 := Nat.div_add_mod w₁.1 nA
      have hdm2 := Nat.div_add_mod w₂.1 nA
      exact Fin.ext (by rw [← hdm1, ← hdm2, hdiv_eq, hmod_eq])
    · have hnA_pos : 0 < nA := by
        by_contra h0; push Not at h0
        have hzero : nA = 0 := by omega
        simp [hzero] at h1
      have hw1' : (w₁ : ℕ) < nA * r := by linarith [mul_comm r nA]
      have hdiv : (w₁ : ℕ) / nA < r := Nat.div_lt_of_lt_mul hw1'
      have hmod : (w₁ : ℕ) % nA < nA := Nat.mod_lt _ hnA_pos
      have hmul : ((w₁ : ℕ) / nA + 1) * (nA + nB) ≤ r * (nA + nB) :=
        Nat.mul_le_mul_right (nA + nB) (by omega)
      nlinarith
    · have hnA_pos : 0 < nA := by
        by_contra h0; push Not at h0
        have hzero : nA = 0 := by omega
        simp [hzero] at h2
      have hw2' : (w₂ : ℕ) < nA * r := by linarith [mul_comm r nA]
      have hdiv : (w₂ : ℕ) / nA < r := Nat.div_lt_of_lt_mul hw2'
      have hmod : (w₂ : ℕ) % nA < nA := Nat.mod_lt _ hnA_pos
      have hmul : ((w₂ : ℕ) / nA + 1) * (nA + nB) ≤ r * (nA + nB) :=
        Nat.mul_le_mul_right (nA + nB) (by omega)
      nlinarith
    · exact Fin.ext (by omega)

/-- Splitting equivalence separating `liftTraceRightEmb` wires from the `r * nB` `B`-qubits. -/
private def liftTraceRightEquiv (r nA nB adv anc : ℕ) :
    (Fin (r * nA + adv + anc) → Bool) × (Fin r → Fin nB → Bool) ≃
      (Fin (r * (nA + nB) + adv + anc) → Bool) where
  toFun p w :=
    if hw : (w : ℕ) < r * (nA + nB) then
      have hAB_pos : 0 < nA + nB := by
        by_contra h0; push Not at h0
        have hz : nA + nB = 0 := by omega
        simp [hz] at hw
      let j : Fin r := ⟨w / (nA + nB), Nat.div_lt_of_lt_mul (by linarith [mul_comm r (nA + nB)])⟩
      let rem := (w : ℕ) % (nA + nB)
      if hrem : rem < nA then
        p.1 ⟨j * nA + rem, by
          have : (j + 1) * nA ≤ r * nA := Nat.mul_le_mul_right nA (by omega)
          nlinarith⟩
      else
        p.2 j ⟨rem - nA, by have := Nat.mod_lt w.1 hAB_pos; omega⟩
    else
      p.1 ⟨r * nA + ((w : ℕ) - r * (nA + nB)), by omega⟩
  invFun y :=
    (y ∘ liftTraceRightEmb r nA nB adv anc,
      fun j b => y ⟨j * (nA + nB) + nA + b, by
        have : (j + 1) * (nA + nB) ≤ r * (nA + nB) :=
          Nat.mul_le_mul_right (nA + nB) (by omega)
        nlinarith [b.2]⟩)
  left_inv p := by
    ext w
    · simp only [Function.comp_apply]
      have hval : (liftTraceRightEmb r nA nB adv anc w : ℕ) = liftTraceRightMap r nA nB w := rfl
      by_cases hw : (w : ℕ) < r * nA
      · have hnA_pos : 0 < nA := by
          by_contra h0; push Not at h0
          have hz : nA = 0 := by omega
          simp [hz] at hw
        have hAB_pos : 0 < nA + nB := by omega
        have hmap : (liftTraceRightEmb r nA nB adv anc w : ℕ) =
            (w / nA) * (nA + nB) + w % nA := by simp [hval, liftTraceRightMap, hw]
        have hdiv : (w : ℕ) / nA < r :=
          Nat.div_lt_of_lt_mul (by linarith [mul_comm r nA])
        have hmod : (w : ℕ) % nA < nA := Nat.mod_lt _ hnA_pos
        have hlt_ab : (liftTraceRightEmb r nA nB adv anc w : ℕ) < r * (nA + nB) := by
          rw [hmap]
          have : ((w : ℕ) / nA + 1) * (nA + nB) ≤ r * (nA + nB) :=
            Nat.mul_le_mul_right (nA + nB) (by omega)
          nlinarith
        have hq : (liftTraceRightEmb r nA nB adv anc w : ℕ) / (nA + nB) = (w : ℕ) / nA := by
          rw [hmap, show (w / nA) * (nA + nB) + w % nA = (nA + nB) * (w / nA) + w % nA by ring,
            Nat.mul_add_div hAB_pos, Nat.div_eq_of_lt (by omega : w % nA < nA + nB), add_zero]
        have hrem : (liftTraceRightEmb r nA nB adv anc w : ℕ) % (nA + nB) = (w : ℕ) % nA := by
          rw [hmap, show (w / nA) * (nA + nB) + w % nA = (nA + nB) * (w / nA) + w % nA by ring,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : w % nA < nA + nB)]
        simp only [hlt_ab, ↓reduceDIte, hrem, hmod]
        exact congrArg p.1 (Fin.ext (by
          change (liftTraceRightEmb r nA nB adv anc w : ℕ) / (nA + nB) * nA + w % nA = w
          rw [hq]; simpa [mul_comm] using Nat.div_add_mod w.1 nA))
      · have hmap : (liftTraceRightEmb r nA nB adv anc w : ℕ) =
            r * (nA + nB) + (w - r * nA) := by simp [hval, liftTraceRightMap, hw]
        have hnlt : ¬((liftTraceRightEmb r nA nB adv anc w : ℕ) < r * (nA + nB)) := by omega
        simp only [hnlt, ↓reduceDIte]
        exact congrArg p.1 (Fin.ext (by
          change r * nA + ((liftTraceRightEmb r nA nB adv anc w : ℕ) - r * (nA + nB)) = w
          omega))
    · rename_i b
      have hAB_pos : 0 < nA + nB := by have := b.2; omega
      have hlt : (w : ℕ) * (nA + nB) + nA + b < r * (nA + nB) := by
        have : (w + 1) * (nA + nB) ≤ r * (nA + nB) := Nat.mul_le_mul_right (nA + nB) (by omega)
        nlinarith [b.2]
      have hq : ((w : ℕ) * (nA + nB) + nA + b) / (nA + nB) = w := by
        rw [show (w : ℕ) * (nA + nB) + nA + b = (nA + nB) * w + (nA + b) by ring,
          Nat.mul_add_div hAB_pos, Nat.div_eq_of_lt (by omega : nA + (b : ℕ) < nA + nB), add_zero]
      have hrem : ((w : ℕ) * (nA + nB) + nA + b) % (nA + nB) = nA + b := by
        rw [show (w : ℕ) * (nA + nB) + nA + b = (nA + nB) * w + (nA + b) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : nA + (b : ℕ) < nA + nB)]
      have hnlt : ¬(nA + (b : ℕ) < nA) := by omega
      simp only [hlt, ↓reduceDIte, hrem, hnlt]
      exact congrArg₂ p.2 (Fin.ext hq) (Fin.ext (by change (nA + (b : ℕ)) - nA = b; omega))
  right_inv y := by
    funext w
    by_cases hw : (w : ℕ) < r * (nA + nB)
    · have hAB_pos : 0 < nA + nB := by
        by_contra h0; push Not at h0
        have hz : nA + nB = 0 := by omega
        simp [hz] at hw
      simp only [hw, ↓reduceDIte]
      by_cases hrem : (w : ℕ) % (nA + nB) < nA
      · simp only [hrem, ↓reduceDIte, Function.comp_apply]
        congr 1; apply Fin.ext
        have hlt_a : ((w : ℕ) / (nA + nB)) * nA + (w : ℕ) % (nA + nB) < r * nA := by
          have hdiv : (w : ℕ) / (nA + nB) < r :=
            Nat.div_lt_of_lt_mul (by linarith [mul_comm r (nA + nB)])
          have : ((w : ℕ) / (nA + nB) + 1) * nA ≤ r * nA := Nat.mul_le_mul_right nA (by omega)
          nlinarith
        have hnA_pos : 0 < nA := by omega
        have hq : (((w : ℕ) / (nA + nB)) * nA + (w : ℕ) % (nA + nB)) / nA =
            (w : ℕ) / (nA + nB) := by
          rw [show ((w : ℕ) / (nA + nB)) * nA + (w : ℕ) % (nA + nB) =
              nA * ((w : ℕ) / (nA + nB)) + (w : ℕ) % (nA + nB) by ring,
            Nat.mul_add_div hnA_pos, Nat.div_eq_of_lt hrem, add_zero]
        have hr' : (((w : ℕ) / (nA + nB)) * nA + (w : ℕ) % (nA + nB)) % nA =
            (w : ℕ) % (nA + nB) := by
          rw [show ((w : ℕ) / (nA + nB)) * nA + (w : ℕ) % (nA + nB) =
              nA * ((w : ℕ) / (nA + nB)) + (w : ℕ) % (nA + nB) by ring,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        change liftTraceRightMap r nA nB _ = w.1
        simp only [liftTraceRightMap, hlt_a, ↓reduceIte, hq, hr']
        simpa [mul_comm] using Nat.div_add_mod w.1 (nA + nB)
      · simp only [hrem, ↓reduceDIte]
        congr 1; apply Fin.ext
        change (w : ℕ) / (nA + nB) * (nA + nB) + nA + ((w : ℕ) % (nA + nB) - nA) = w.1
        have hdm := Nat.div_add_mod w.1 (nA + nB)
        have hmul : (w : ℕ) / (nA + nB) * (nA + nB) = (nA + nB) * ((w : ℕ) / (nA + nB)) :=
          mul_comm _ _
        omega
    · simp only [hw, ↓reduceDIte, Function.comp_apply]
      congr 1; apply Fin.ext
      change liftTraceRightMap r nA nB (r * nA + ((w : ℕ) - r * (nA + nB))) = w.1
      have hnlt : ¬(r * nA + ((w : ℕ) - r * (nA + nB)) < r * nA) := by omega
      simp only [liftTraceRightMap, hnlt, ↓reduceIte]
      omega

/-- **Distinguisher lifting for partial trace (`main.tex:673–674`)**: if two keyed ensembles of
bipartite states on `nA(λ) + nB(λ)` qubits are computationally indistinguishable, then their reduced
ensembles on subsystem `A` (`nA(λ)` qubits) are also computationally indistinguishable. -/
theorem EnsembleCompIndistinguishable.partialTraceRight {κ nA nB : ℕ → ℕ}
    {ρ₀ ρ₁ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
        ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ}
    (hind : EnsembleCompIndistinguishable κ (fun lam => nA lam + nB lam)
      (fun lam k => flattenBipartite (nA lam) (nB lam) (ρ₀ lam k))
      (fun lam k => flattenBipartite (nA lam) (nB lam) (ρ₁ lam k))) :
    EnsembleCompIndistinguishable κ nA
      (fun lam k => Cslib.Quantum.partialTraceRight (ρ₀ lam k))
      (fun lam k => Cslib.Quantum.partialTraceRight (ρ₁ lam k)) := by
  intro m D
  let emb : ∀ lam, Fin (D.width lam) ↪
      Fin (m.eval lam * (nA lam + nB lam) + D.advQubits lam + D.ancQubits lam) := fun lam =>
    liftTraceRightEmb (m.eval lam) (nA lam) (nB lam) (D.advQubits lam) (D.ancQubits lam)
  let t0 : ℕ → ℕ := fun lam => (emb lam ⟨0, D.hwidth_pos lam⟩).1
  let D' : NonUniformQPTDistinguisher (fun lam => m.eval lam * (nA lam + nB lam)) :=
    { advQubits := D.advQubits
      ancQubits := D.ancQubits
      advice := D.advice
      advice_isDensity := D.advice_isDensity
      gates := fun lam =>
        (D.gates lam).map (remapGateCode (liftTraceRightMap (m.eval lam) (nA lam) (nB lam))) ++
          swapGates (t0 lam)
      hwidth_pos := fun lam => by
        have hpos := D.hwidth_pos lam
        have hle : m.eval lam * nA lam ≤ m.eval lam * (nA lam + nB lam) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        omega
      wf := fun lam g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
          exact GateCode.WellFormed.remap (emb lam) (fun _ => rfl) (D.wf lam g₀ hg₀)
        · have hpos : 0 < m.eval lam * (nA lam + nB lam) + D.advQubits lam + D.ancQubits lam := by
            have hle : m.eval lam * nA lam ≤ m.eval lam * (nA lam + nB lam) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            linarith [D.hwidth_pos lam]
          exact swapGates_wellFormed hpos (emb lam ⟨0, D.hwidth_pos lam⟩).2 g hg
      poly_size := by
        obtain ⟨p, hp⟩ := D.poly_size
        refine ⟨p + Polynomial.C 3, fun lam => ?_⟩
        simp only [List.length_append, List.length_map, Polynomial.eval_add, Polynomial.eval_C]
        have h1 := hp lam
        have h2 := swapGates_length_le (t0 lam)
        omega }
  have hneg := hind m D'
  -- Prove `D'.acceptProb` on `r` copies of `flattenBipartite ρ` equals `D.acceptProb` on `r`
  -- copies of `partialTraceRight ρ`.
  have haccept : ∀ (lam : ℕ)
      (ρ : Matrix ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool))
        ((Fin (nA lam) → Bool) × (Fin (nB lam) → Bool)) ℂ),
      D'.acceptProb lam (flatKroneckerPower (flattenBipartite (nA lam) (nB lam) ρ) (m.eval lam)) =
        D.acceptProb lam (flatKroneckerPower (Cslib.Quantum.partialTraceRight ρ) (m.eval lam)) := by
    intro lam ρ
    let r := m.eval lam
    let a := nA lam
    let b := nB lam
    let adv := D.advQubits lam
    let anc := D.ancQubits lam
    let eL := liftTraceRightEquiv r a b adv anc
    let C := Circuit.ofCodes (D.width lam) (D.gates lam)
    let U : Matrix (Fin (r * a + adv + anc) → Bool) (Fin (r * a + adv + anc) → Bool) ℂ :=
      (Circuit.matrix C).1
    let gs_emb := (D.gates lam).map (remapGateCode (liftTraceRightMap r a b))
    let U_emb : Matrix (Fin (r * (a + b) + adv + anc) → Bool)
        (Fin (r * (a + b) + adv + anc) → Bool) ℂ :=
      (Circuit.matrix (Circuit.ofCodes (D'.width lam) gs_emb)).1
    let ρIn' : Matrix (Fin (r * (a + b) + adv + anc) → Bool)
        (Fin (r * (a + b) + adv + anc) → Bool) ℂ :=
      D'.fullInputState lam (flatKroneckerPower (flattenBipartite a b ρ) r)
    let ρIn : Matrix (Fin (r * a + adv + anc) → Bool) (Fin (r * a + adv + anc) → Bool) ℂ :=
      D.fullInputState lam (flatKroneckerPower (Cslib.Quantum.partialTraceRight ρ) r)
    have hof_emb : Circuit.ofCodes (r * (a + b) + adv + anc) gs_emb =
        Circuit.mapWires (emb lam) C :=
      Circuit.ofCodes_map_remap (emb lam) (fun _ => rfl) (D.wf lam)
    have hswap := sum_diag_append_swapGates (D'.hwidth_pos lam)
      (emb lam ⟨0, D.hwidth_pos lam⟩).2 gs_emb
      (D'.fullInputState lam (flatKroneckerPower (flattenBipartite a b ρ) r))
    rw [NonUniformQPTDistinguisher.acceptProb_eq, NonUniformQPTDistinguisher.acceptProb_eq]
    refine hswap.trans ?_
    have hUemb_apply : ∀ (z₁ z₂ : Fin (r * a + adv + anc) → Bool)
        (b₁ b₂ : Fin r → Fin b → Bool),
        U_emb (eL (z₁, b₁)) (eL (z₂, b₂)) = if b₁ = b₂ then U z₁ z₂ else 0 := by
      intro z₁ z₂ b₁ b₂
      change (Circuit.matrix (Circuit.ofCodes (r * (a + b) + adv + anc) gs_emb)).1 _ _ = _
      rw [hof_emb, Circuit.matrix_mapWires]
      have hcomp1 : eL (z₁, b₁) ∘ emb lam = z₁ := congrArg Prod.fst (eL.left_inv (z₁, b₁))
      have hcomp2 : eL (z₂, b₂) ∘ emb lam = z₂ := congrArg Prod.fst (eL.left_inv (z₂, b₂))
      have hagree : AgreeOff (emb lam) (eL (z₁, b₁)) (eL (z₂, b₂)) ↔ b₁ = b₂ := by
        constructor
        · intro hag
          funext j idx
          let w : Fin (r * (a + b) + adv + anc) := ⟨j * (a + b) + a + idx, by
            have : (j + 1) * (a + b) ≤ r * (a + b) := Nat.mul_le_mul_right (a + b) (by omega)
            nlinarith [idx.2]⟩
          have hnot : ∀ i : Fin (r * a + adv + anc), emb lam i ≠ w := fun i hi => by
            have hv := congrArg Fin.val hi
            change liftTraceRightMap r a b i = j * (a + b) + a + idx at hv
            unfold liftTraceRightMap at hv
            split_ifs at hv with hi_lt
            · have ha_pos : 0 < a :=
                Nat.pos_of_ne_zero fun hz => by simp [hz] at hi_lt
              have hAB_pos : 0 < a + b := by omega
              have hmod_l : ((i : ℕ) / a * (a + b) + i % a) % (a + b) = i % a := by
                rw [show (i : ℕ) / a * (a + b) + i % a = (a + b) * (i / a) + i % a by ring,
                  Nat.mul_add_mod,
                  Nat.mod_eq_of_lt ((Nat.mod_lt _ ha_pos).trans_le (Nat.le_add_right _ _))]
              have hmod_r : (j * (a + b) + a + idx) % (a + b) = a + idx := by
                rw [show j * (a + b) + a + idx = (a + b) * j + (a + idx) by ring,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a + (idx : ℕ) < a + b)]
              have heq_m := congrArg (· % (a + b)) hv
              rw [hmod_l, hmod_r] at heq_m
              have := Nat.mod_lt i.1 ha_pos
              omega
            · have : (j + 1) * (a + b) ≤ r * (a + b) := Nat.mul_le_mul_right (a + b) (by omega)
              nlinarith [idx.2]
          have h1 := hag w hnot
          have hb1 : eL (z₁, b₁) w = b₁ j idx :=
            congrFun (congrFun (congrArg Prod.snd (eL.left_inv (z₁, b₁))) j) idx
          have hb2 : eL (z₂, b₂) w = b₂ j idx :=
            congrFun (congrFun (congrArg Prod.snd (eL.left_inv (z₂, b₂))) j) idx
          rwa [hb1, hb2] at h1
        · intro hb w hnot
          subst hb
          have hw_eq := congrFun (eL.right_inv (eL (z₁, b₁))) w
          have hnot_a : ∀ (hw : (w : ℕ) < r * (a + b)), ¬((w : ℕ) % (a + b) < a) := by
            intro hw hrem
            have hAB_pos : 0 < a + b :=
              Nat.pos_of_ne_zero fun hz => by simp [hz] at hw
            have hdiv : (w : ℕ) / (a + b) < r :=
              Nat.div_lt_of_lt_mul (by linarith [mul_comm r (a + b)])
            have hlt_a : ((w : ℕ) / (a + b)) * a + (w : ℕ) % (a + b) < r * a := by
              have : ((w : ℕ) / (a + b) + 1) * a ≤ r * a := Nat.mul_le_mul_right a (by omega)
              nlinarith
            let i : Fin (r * a + adv + anc) :=
              ⟨((w : ℕ) / (a + b)) * a + (w : ℕ) % (a + b), by omega⟩
            refine hnot i (Fin.ext ?_)
            change liftTraceRightMap r a b i = w.1
            have ha_pos : 0 < a := by omega
            have hq : (i : ℕ) / a = (w : ℕ) / (a + b) := by
              change (((w : ℕ) / (a + b)) * a + (w : ℕ) % (a + b)) / a = _
              rw [show ((w : ℕ) / (a + b)) * a + (w : ℕ) % (a + b) =
                  a * ((w : ℕ) / (a + b)) + (w : ℕ) % (a + b) by ring,
                Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hrem, add_zero]
            have hr' : (i : ℕ) % a = (w : ℕ) % (a + b) := by
              change (((w : ℕ) / (a + b)) * a + (w : ℕ) % (a + b)) % a = _
              rw [show ((w : ℕ) / (a + b)) * a + (w : ℕ) % (a + b) =
                  a * ((w : ℕ) / (a + b)) + (w : ℕ) % (a + b) by ring,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
            simp only [liftTraceRightMap, show (i : ℕ) < r * a from hlt_a, ↓reduceIte, hq, hr']
            simpa [mul_comm] using Nat.div_add_mod w.1 (a + b)
          have hw_lt : (w : ℕ) < r * (a + b) := by
            by_contra hge
            have hw2 : (w : ℕ) < r * (a + b) + adv + anc := w.2
            let i : Fin (r * a + adv + anc) := ⟨r * a + ((w : ℕ) - r * (a + b)), by omega⟩
            refine hnot i (Fin.ext ?_)
            change liftTraceRightMap r a b i = w.1
            have hnlt : ¬((i : ℕ) < r * a) := by dsimp [i]; omega
            simp only [liftTraceRightMap, hnlt, ↓reduceIte]
            dsimp [i]; omega
          have hrem := hnot_a hw_lt
          simp only [eL, liftTraceRightEquiv, Equiv.coe_fn_mk, hw_lt, hrem, ↓reduceDIte]
      by_cases hb : b₁ = b₂
      · rw [ite_eq_left (hagree.mpr hb), ite_eq_left hb, hcomp1, hcomp2]
      · rw [ite_eq_right (hagree.not.mpr hb), ite_eq_right hb]
    -- Factor `D'.fullInputState` at `eL (z₁, bArr)` and `eL (z₂, bArr)` and sum over `bArr`
    have hsum_input : ∀ z₁ z₂ : Fin (r * a + adv + anc) → Bool,
        ∑ bArr : Fin r → Fin b → Bool,
          D'.fullInputState lam (flatKroneckerPower (flattenBipartite a b ρ) r)
            (eL (z₁, bArr)) (eL (z₂, bArr)) =
        D.fullInputState lam (flatKroneckerPower (Cslib.Quantum.partialTraceRight ρ) r) z₁ z₂ := by
      intro z₁ z₂
      -- Split `z₁, z₂` into input, advice, ancilla pieces via `eD`
      let eD : ((Fin (r * a) → Bool) × (Fin adv → Bool)) × (Fin anc → Bool) ≃
          (Fin (r * a + adv + anc) → Bool) :=
        (Equiv.prodCongr (bitAppendEquiv (r * a) adv) (Equiv.refl _)).trans
          (bitAppendEquiv (r * a + adv) anc)
      let eD' : ((Fin (r * (a + b)) → Bool) × (Fin adv → Bool)) × (Fin anc → Bool) ≃
          (Fin (r * (a + b) + adv + anc) → Bool) :=
        (Equiv.prodCongr (bitAppendEquiv (r * (a + b)) adv) (Equiv.refl _)).trans
          (bitAppendEquiv (r * (a + b) + adv) anc)
      have heD'_parts : ∀ (z : Fin (r * a + adv + anc) → Bool) (bArr : Fin r → Fin b → Bool),
          (eD'.symm (eL (z, bArr))).2 = (eD.symm z).2 ∧
          (eD'.symm (eL (z, bArr))).1.2 = (eD.symm z).1.2 ∧
          ∀ j : Fin r,
            (bitAppendEquiv a b).symm
                ((flatPowerEquiv r (a + b)).symm (eD'.symm (eL (z, bArr))).1.1 j) =
              ((flatPowerEquiv r a).symm (eD.symm z).1.1 j, bArr j) := by
        intro z bArr
        refine ⟨?_, ?_, ?_⟩
        · funext i
          simp only [eD', eD, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, bitAppendEquiv_symm_apply]
          have hnlt : ¬(r * (a + b) + adv + (i : ℕ) < r * (a + b)) := by omega
          simp only [eL, liftTraceRightEquiv, Equiv.coe_fn_mk, hnlt, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · funext i
          simp only [eD', eD, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, bitAppendEquiv_symm_apply]
          have hnlt : ¬(r * (a + b) + (i : ℕ) < r * (a + b)) := by omega
          simp only [eL, liftTraceRightEquiv, Equiv.coe_fn_mk, hnlt, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · intro j
          ext i
          · simp only [bitAppendEquiv_symm_apply, flatPowerEquiv_symm_apply, eD', eD,
              Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
              Equiv.refl_symm, Equiv.refl_apply]
            have hi := i.2
            have hAB_pos : 0 < a + b := by omega
            let iAB : Fin (a + b) := ⟨i.1, by omega⟩
            have hidx : (finProdFinEquiv (j, iAB) : ℕ) = (a + b) * j + i := by
              simp only [finProdFinEquiv, Equiv.coe_fn_mk, iAB]; ring
            have hlt : (finProdFinEquiv (j, iAB) : ℕ) < r * (a + b) :=
              (finProdFinEquiv (j, iAB)).2
            have hq : (finProdFinEquiv (j, iAB) : ℕ) / (a + b) = j := by
              rw [hidx, Nat.mul_add_div hAB_pos, Nat.div_eq_of_lt (by omega : (i : ℕ) < a + b),
                add_zero]
            have hrem : (finProdFinEquiv (j, iAB) : ℕ) % (a + b) = i := by
              rw [hidx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : (i : ℕ) < a + b)]
            simp only [eL, liftTraceRightEquiv, Equiv.coe_fn_mk, show (finProdFinEquiv
                (j, (⟨i.1, by omega⟩ : Fin (a + b))) : ℕ) < r * (a + b) from hlt, ↓reduceDIte]
            have hrem' : (finProdFinEquiv (j, (⟨i.1, by omega⟩ : Fin (a + b))) : ℕ) % (a + b) =
                i := hrem
            have hq' : (finProdFinEquiv (j, (⟨i.1, by omega⟩ : Fin (a + b))) : ℕ) / (a + b) =
                j := hq
            simp only [hrem', hi, ↓reduceDIte]
            congr 1
            exact Fin.ext (by
              dsimp only
              rw [hq']
              simp only [finProdFinEquiv, Equiv.coe_fn_mk]
              ring)
          · simp only [bitAppendEquiv_symm_apply, flatPowerEquiv_symm_apply, eD',
              Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
              Equiv.refl_symm, Equiv.refl_apply]
            have hi := i.2
            have hAB_pos : 0 < a + b := by omega
            let iAB : Fin (a + b) := ⟨a + i.1, by omega⟩
            have hidx : (finProdFinEquiv (j, iAB) : ℕ) = (a + b) * j + (a + i) := by
              simp only [finProdFinEquiv, Equiv.coe_fn_mk, iAB]; ring
            have hlt : (finProdFinEquiv (j, iAB) : ℕ) < r * (a + b) :=
              (finProdFinEquiv (j, iAB)).2
            have hq : (finProdFinEquiv (j, iAB) : ℕ) / (a + b) = j := by
              rw [hidx, Nat.mul_add_div hAB_pos,
                Nat.div_eq_of_lt (by omega : a + (i : ℕ) < a + b), add_zero]
            have hrem : (finProdFinEquiv (j, iAB) : ℕ) % (a + b) = a + i := by
              rw [hidx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a + (i : ℕ) < a + b)]
            have hnlt : ¬(a + (i : ℕ) < a) := by omega
            simp only [eL, liftTraceRightEquiv, Equiv.coe_fn_mk, show (finProdFinEquiv
                (j, (⟨a + i.1, by omega⟩ : Fin (a + b))) : ℕ) < r * (a + b) from hlt, ↓reduceDIte]
            have hrem' : (finProdFinEquiv (j, (⟨a + i.1, by omega⟩ : Fin (a + b))) : ℕ) % (a + b) =
                a + i := hrem
            have hq' : (finProdFinEquiv (j, (⟨a + i.1, by omega⟩ : Fin (a + b))) : ℕ) / (a + b) =
                j := hq
            simp only [hrem', hnlt, ↓reduceDIte]
            congr 1
            · exact Fin.ext hq'
            · exact Fin.ext (by dsimp; omega)
      have hterm : ∀ bArr : Fin r → Fin b → Bool,
          D'.fullInputState lam (flatKroneckerPower (flattenBipartite a b ρ) r)
            (eL (z₁, bArr)) (eL (z₂, bArr)) =
          (∏ j : Fin r, ρ ((flatPowerEquiv r a).symm (eD.symm z₁).1.1 j, bArr j)
              ((flatPowerEquiv r a).symm (eD.symm z₂).1.1 j, bArr j)) *
            (D.advice lam (eD.symm z₁).1.2 (eD.symm z₂).1.2 *
              pureState (ket (fun _ : Fin anc => false)) (eD.symm z₁).2 (eD.symm z₂).2) := by
        intro bArr
        have h1 := heD'_parts z₁ bArr
        have h2 := heD'_parts z₂ bArr
        change ((flatKroneckerPower (flattenBipartite a b ρ) r ⊗ₖ D.advice lam) ⊗ₖ
            pureState (ket (fun _ : Fin anc => false)))
            (eD'.symm (eL (z₁, bArr))) (eD'.symm (eL (z₂, bArr))) = _
        simp only [kroneckerMap_apply]
        rw [flatKroneckerPower_apply]
        simp only [flattenBipartite_apply]
        rw [h1.1, h1.2.1, h2.1, h2.2.1]
        simp_rw [h1.2.2, h2.2.2, mul_assoc]
      simp_rw [hterm]
      rw [← Finset.sum_mul]
      have hps : ∑ bArr : Fin r → Fin b → Bool,
          ∏ j : Fin r, ρ ((flatPowerEquiv r a).symm (eD.symm z₁).1.1 j, bArr j)
            ((flatPowerEquiv r a).symm (eD.symm z₂).1.1 j, bArr j) =
          ∏ j : Fin r, ∑ x : Fin b → Bool,
            ρ ((flatPowerEquiv r a).symm (eD.symm z₁).1.1 j, x)
              ((flatPowerEquiv r a).symm (eD.symm z₂).1.1 j, x) :=
        (Fintype.prod_sum fun (j : Fin r) (x : Fin b → Bool) =>
          ρ ((flatPowerEquiv r a).symm (eD.symm z₁).1.1 j, x)
            ((flatPowerEquiv r a).symm (eD.symm z₂).1.1 j, x)).symm
      rw [hps]
      change _ = ((flatKroneckerPower (Cslib.Quantum.partialTraceRight ρ) r ⊗ₖ D.advice lam) ⊗ₖ
          pureState (ket (fun _ : Fin anc => false))) (eD.symm z₁) (eD.symm z₂)
      simp only [kroneckerMap_apply]
      rw [flatKroneckerPower_apply]
      simp only [Cslib.Quantum.partialTraceRight_apply, mul_assoc]
      rfl
    -- Now expand the LHS sum over `y = eL (z, bArr)` with `y (emb lam 0) = true`
    let M' : Matrix (Fin (r * (a + b) + adv + anc) → Bool)
        (Fin (r * (a + b) + adv + anc) → Bool) ℂ :=
      U_emb * ρIn' * U_embᴴ
    have hlhs_eq :
        ∑ y ∈ Finset.univ.filter (fun y : Fin (r * (a + b) + adv + anc) → Bool =>
            y ⟨t0 lam, (emb lam ⟨0, D.hwidth_pos lam⟩).2⟩ = true), (M' y y).re =
        ∑ z ∈ Finset.univ.filter (fun z : Fin (r * a + adv + anc) → Bool =>
            z ⟨0, D.hwidth_pos lam⟩ = true),
          ∑ bArr : Fin r → Fin b → Bool, (M' (eL (z, bArr)) (eL (z, bArr))).re := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun y => eL.symm y) (fun p => eL p)
        (fun y hy => ?_) (fun p hp => ?_)
        (fun y _ => eL.apply_symm_apply y) (fun p _ => eL.symm_apply_apply p)
        (fun y _ => by rw [Prod.mk.eta, eL.apply_symm_apply])
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hy, trivial⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomp := congrArg Prod.fst (eL.left_inv p)
        have hval := congrFun hcomp ⟨0, D.hwidth_pos lam⟩
        exact hval.trans hp.1
    refine hlhs_eq.trans (Finset.sum_congr rfl fun (z : Fin (r * a + adv + anc) → Bool) _ => ?_)
    have hrow : ∀ bArr : Fin r → Fin b → Bool,
        M' (eL (z, bArr)) (eL (z, bArr)) =
        ∑ z₁ : Fin (r * a + adv + anc) → Bool, ∑ z₂ : Fin (r * a + adv + anc) → Bool,
          U z z₁ * ρIn' (eL (z₁, bArr)) (eL (z₂, bArr)) * star (U z z₂) := by
      intro bArr
      dsimp only [M']
      simp only [Matrix.mul_apply, conjTranspose_apply]
      rw [Fintype.sum_equiv eL.symm _
        (fun p₂ => (∑ x, U_emb (eL (z, bArr)) x * ρIn' x (eL p₂)) *
          star (U_emb (eL (z, bArr)) (eL p₂))) (fun x => by simp)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ z₂ : Fin (r * a + adv + anc) → Bool,
          ∑ b₂ : Fin r → Fin b → Bool,
            (∑ x, U_emb (eL (z, bArr)) x * ρIn' x (eL (z₂, b₂))) *
              star (U_emb (eL (z, bArr)) (eL (z₂, b₂))) =
          ∑ z₁ : Fin (r * a + adv + anc) → Bool,
            U z z₁ * ρIn' (eL (z₁, bArr)) (eL (z₂, bArr)) * star (U z z₂) := by
        intro z₂
        rw [Finset.sum_eq_single bArr]
        · rw [hUemb_apply z z₂ bArr bArr, ite_eq_left rfl]
          rw [Fintype.sum_equiv eL.symm _
            (fun p₁ => U_emb (eL (z, bArr)) (eL p₁) * ρIn' (eL p₁) (eL (z₂, bArr)))
            (fun x => by simp),
            Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_eq_single bArr]
          · rw [hUemb_apply z z₁ bArr bArr, ite_eq_left rfl]
          · intro b₁ _ hne; rw [hUemb_apply z z₁ bArr b₁, ite_eq_right (Ne.symm hne), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro b₂ _ hne
          rw [hUemb_apply z z₂ bArr b₂, ite_eq_right (Ne.symm hne), star_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hinner]
      exact Finset.sum_comm
    simp_rw [hrow, ← Complex.re_sum]
    change (∑ bArr : Fin r → Fin b → Bool, ∑ z₁ : Fin (r * a + adv + anc) → Bool,
        ∑ z₂ : Fin (r * a + adv + anc) → Bool,
          U z z₁ * ρIn' (eL (z₁, bArr)) (eL (z₂, bArr)) * star (U z z₂)).re =
      ((U * ρIn * Uᴴ) z z).re
    congr 1
    rw [Finset.sum_comm]
    have hswap2 : ∑ z₁ : Fin (r * a + adv + anc) → Bool,
          ∑ bArr : Fin r → Fin b → Bool, ∑ z₂ : Fin (r * a + adv + anc) → Bool,
            U z z₁ * ρIn' (eL (z₁, bArr)) (eL (z₂, bArr)) * star (U z z₂) =
        ∑ z₁ : Fin (r * a + adv + anc) → Bool, ∑ z₂ : Fin (r * a + adv + anc) → Bool,
          U z z₁ * (∑ bArr : Fin r → Fin b → Bool, ρIn' (eL (z₁, bArr)) (eL (z₂, bArr))) *
            star (U z z₂) := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hswap2]
    have hsum_in : ∀ z₁ z₂ : Fin (r * a + adv + anc) → Bool,
        ∑ bArr : Fin r → Fin b → Bool, ρIn' (eL (z₁, bArr)) (eL (z₂, bArr)) = ρIn z₁ z₂ :=
      hsum_input
    simp_rw [hsum_in]
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  refine hneg.congr' (Filter.Eventually.of_forall fun lam => ?_)
  dsimp only
  have h0 : ensembleAcceptProb D' lam
      (fun k => flatKroneckerPower (flattenBipartite (nA lam) (nB lam) (ρ₀ lam k)) (m.eval lam)) =
      ensembleAcceptProb D lam
        (fun k =>
          flatKroneckerPower (Cslib.Quantum.partialTraceRight (ρ₀ lam k)) (m.eval lam)) := by
    simp only [ensembleAcceptProb_eq, haccept]
  have h1 : ensembleAcceptProb D' lam
      (fun k => flatKroneckerPower (flattenBipartite (nA lam) (nB lam) (ρ₁ lam k)) (m.eval lam)) =
      ensembleAcceptProb D lam
        (fun k =>
          flatKroneckerPower (Cslib.Quantum.partialTraceRight (ρ₁ lam k)) (m.eval lam)) := by
    simp only [ensembleAcceptProb_eq, haccept]
  rw [h0, h1]

/-! ### Section 5.1: Pure-state pseudoentanglement & `lem:polypseudo` (`main.tex:639–701`) -/

/-- **Pure `η`-gap pseudoentanglement** (Definition `def:P-PES`, `main.tex:639–654`): a pair of
keyed QPT-generated bipartite pure-state ensembles `{|ψ^{k(λ)}⟩_{AB}}` and `{|ϕ^{k'(λ)}⟩_{AB}}` on
`nA(λ) + nB(λ)` qubits (zero ancillas `ancQubits = 0`) with an `η(λ)` entanglement entropy gap
across all key pairs `(k, k')` that are computationally indistinguishable. -/
structure PurePseudoentanglement where
  /-- Key length `κ(λ)` indexing both pure-state ensembles. -/
  κ : ℕ → ℕ
  /-- Number of Alice's qubits `nA(λ)`. -/
  nA : ℕ → ℕ
  /-- Number of Bob's qubits `nB(λ)`. -/
  nB : ℕ → ℕ
  computable_nA : ComputableInPolyTime nA encUnary encUnary
  computable_nB : ComputableInPolyTime nB encUnary encUnary
  /-- Uniform QPT generator for the first pure-state ensemble `{|ψ^{k(λ)}⟩_{AB}}`. -/
  gen0 : KeyedQPTStateGenerator κ
  /-- Uniform QPT generator for the second pure-state ensemble `{|ϕ^{k'(λ)}⟩_{AB}}`. -/
  gen1 : KeyedQPTStateGenerator κ
  hout0 : gen0.outQubits = fun lam => nA lam + nB lam
  hout1 : gen1.outQubits = fun lam => nA lam + nB lam
  hanc0 : gen0.ancQubits = fun _ => 0
  hanc1 : gen1.ancQubits = fun _ => 0
  /-- Entanglement-entropy gap `η(λ)` separating the two ensembles. -/
  η : ℕ → ℝ
  entanglement_gap :
    ∀ᶠ lam in Filter.atTop, ∀ k k' : Fin (κ lam) → Bool,
      η lam ≤
        |entanglementEntropy (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (gen0.outputState lam k))) -
          entanglementEntropy (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (gen1.outputState lam k')))|
  comp_ind :
    EnsembleCompIndistinguishable κ (fun lam => nA lam + nB lam)
      (fun lam k =>
        Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
          (gen0.outputState lam k))
      (fun lam k' =>
        Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
          (gen1.outputState lam k'))

/-- **Remark 5.3 (`main.tex:695–701`) & stronger Theorem `lem:polypseudo`**: given any two keyed
QPT-generated bipartite state ensembles on `nA(λ) + nB(λ)` qubits whose reduced `A`-subsystems are
computationally indistinguishable and have an entanglement-entropy gap `η(λ) ≥ 1 / poly(λ)` (no
`1/(2e)` threshold needed thanks to the sharp Fannes–Audenaert inequality!), the reduced
`A`-subsystem ensembles form an `EPFIPair`. -/
def purePseudoentanglement_implies_epfi_of_subsystem_indist {κ nA nB : ℕ → ℕ}
    (hnA : ComputableInPolyTime nA encUnary encUnary)
    (hnB : ComputableInPolyTime nB encUnary encUnary)
    (gen0 gen1 : KeyedQPTStateGenerator κ)
    (hout0 : gen0.outQubits = fun lam => nA lam + nB lam)
    (hout1 : gen1.outQubits = fun lam => nA lam + nB lam)
    (η : ℕ → ℝ)
    (hgap : ∀ᶠ lam in Filter.atTop, ∀ k k' : Fin (κ lam) → Bool,
      η lam ≤
        |entanglementEntropy (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (gen0.outputState lam k))) -
          entanglementEntropy (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (gen1.outputState lam k')))|)
    (hsub_ind : EnsembleCompIndistinguishable κ nA
      (fun lam k => Cslib.Quantum.partialTraceRight (unflattenBipartite (nA lam) (nB lam)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
          (gen0.outputState lam k))))
      (fun lam k' => Cslib.Quantum.partialTraceRight (unflattenBipartite (nA lam) (nB lam)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
          (gen1.outputState lam k')))))
    (hη : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ η lam) :
    EPFIPair where
  κ := κ
  gen0 := gen0.traceRight hout0 hnA hnB
  gen1 := gen1.traceRight hout1 hnA hnB
  hout := rfl
  pairwise_far := by
    obtain ⟨q, hq_pos, hq_ev⟩ := hη
    obtain ⟨pA, hpA_pos, hpA_le⟩ := exists_pos_polynomial_bound_of_computable_unary hnA
    let rPoly : Polynomial ℕ := (q * (pA + Polynomial.C 5)) ^ 2
    refine ⟨rPoly, fun lam => by
        simp only [rPoly, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C]
        exact pow_pos (Nat.mul_pos (hq_pos lam) (by omega)) 2, ?_⟩
    filter_upwards [hgap, hq_ev] with lam hgap_lam hη_lam k k'
    let ρA : Matrix (Fin (nA lam) → Bool) (Fin (nA lam) → Bool) ℂ :=
      (gen0.traceRight hout0 hnA hnB).outputState lam k
    let σA : Matrix (Fin (nA lam) → Bool) (Fin (nA lam) → Bool) ℂ :=
      (gen1.traceRight hout1 hnA hnB).outputState lam k'
    have hρA_eq := gen0.outputState_traceRight hout0 hnA hnB lam k
    have hσA_eq := gen1.outputState_traceRight hout1 hnA hnB lam k'
    have hρA_dens : IsDensityMatrix ρA :=
      (gen0.traceRight hout0 hnA hnB).isDensityMatrix_outputState lam k
    have hσA_dens : IsDensityMatrix σA :=
      (gen1.traceRight hout1 hnA hnB).isDensityMatrix_outputState lam k'
    have hreidx_id : Matrix.reindex
        (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
          (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
        (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
          (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
        ((gen1.traceRight hout1 hnA hnB).outputState lam k') = σA := by
      refine Matrix.ext fun (x y : Fin (nA lam) → Bool) => ?_
      change σA (x ∘ finCongr rfl) (y ∘ finCongr rfl) = σA x y
      rfl
    have hfan := fannes_audenaert_bits_le_logb hρA_dens hσA_dens
    have hcard : Real.logb 2 (Fintype.card (Fin (nA lam) → Bool)) = (nA lam : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hcard] at hfan
    have hΔ0 : 0 ≤ traceDistance ρA σA := traceDistance_nonneg ρA σA
    have hΔ1 : traceDistance ρA σA ≤ 1 := traceDistance_le_one hρA_dens hσA_dens
    have hΔ_le_sqrt : traceDistance ρA σA ≤ Real.sqrt (traceDistance ρA σA) := by
      have hsq : Real.sqrt (traceDistance ρA σA) * Real.sqrt (traceDistance ρA σA) =
          traceDistance ρA σA := Real.mul_self_sqrt hΔ0
      have hs1 : Real.sqrt (traceDistance ρA σA) ≤ 1 :=
        (Real.sqrt_le_sqrt hΔ1).trans_eq Real.sqrt_one
      nlinarith [Real.sqrt_nonneg (traceDistance ρA σA)]
    have hbin := binEntropyBits_le_five_mul_sqrt hΔ0 hΔ1
    have hgap_k := hgap_lam k k'
    rw [entanglementEntropy_eq, entanglementEntropy_eq, ← hρA_eq, ← hσA_eq] at hgap_k
    have hq_pos_r : (0 : ℝ) < ((q.eval lam : ℕ) : ℝ) := Nat.cast_pos.mpr (hq_pos lam)
    have hnA_le_r : (nA lam : ℝ) ≤ ((pA.eval lam : ℕ) : ℝ) := Nat.cast_le.mpr (hpA_le lam)
    have hlin : ((q.eval lam : ℕ) : ℝ)⁻¹ ≤
        (((pA.eval lam : ℕ) : ℝ) + 5) * Real.sqrt (traceDistance ρA σA) := by
      have h1 : traceDistance ρA σA * (nA lam : ℝ) ≤
          Real.sqrt (traceDistance ρA σA) * ((pA.eval lam : ℕ) : ℝ) :=
        mul_le_mul hΔ_le_sqrt hnA_le_r (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      linarith
    have hp5_pos : (0 : ℝ) < ((pA.eval lam : ℕ) : ℝ) + 5 := by positivity
    have hsqrt_ge : (((q.eval lam : ℕ) : ℝ) * (((pA.eval lam : ℕ) : ℝ) + 5))⁻¹ ≤
        Real.sqrt (traceDistance ρA σA) := by
      rw [inv_eq_one_div, div_le_iff₀ (mul_pos hq_pos_r hp5_pos)]
      have hmul := mul_le_mul_of_nonneg_left hlin hq_pos_r.le
      have hcancel : ((q.eval lam : ℕ) : ℝ) * ((q.eval lam : ℕ) : ℝ)⁻¹ = 1 :=
        mul_inv_cancel₀ hq_pos_r.ne'
      linarith
    have hsq := mul_le_mul hsqrt_ge hsqrt_ge (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hΔ0, ← sq, inv_pow] at hsq
    have hr_val : ((rPoly.eval lam : ℕ) : ℝ) =
        (((q.eval lam : ℕ) : ℝ) * (((pA.eval lam : ℕ) : ℝ) + 5)) ^ 2 := by
      simp [rPoly, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add]
    have hres : ((rPoly.eval lam : ℕ) : ℝ)⁻¹ ≤ traceDistance ρA σA := by
      rw [hr_val]; exact hsq
    exact hres.trans_eq (congrArg (traceDistance ρA) hreidx_id.symm)
  comp_ind := by
    intro m D
    let D₀ : NonUniformQPTDistinguisher (fun lam => m.eval lam * nA lam) := D
    refine (hsub_ind m D₀).congr' (Filter.Eventually.of_forall fun lam => ?_)
    have h0 : ∀ k, (gen0.traceRight hout0 hnA hnB).outputState lam k =
        Cslib.Quantum.partialTraceRight (unflattenBipartite (nA lam) (nB lam)
          (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
            (gen0.outputState lam k))) :=
      gen0.outputState_traceRight hout0 hnA hnB lam
    have h1 : ∀ k',
        Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
            (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
            (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
          ((gen1.traceRight hout1 hnA hnB).outputState lam k') =
        Cslib.Quantum.partialTraceRight (unflattenBipartite (nA lam) (nB lam)
          (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
            (gen1.outputState lam k'))) := fun k' => by
      have hre : Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
            (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
            (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
          ((gen1.traceRight hout1 hnA hnB).outputState lam k') =
          (gen1.traceRight hout1 hnA hnB).outputState lam k' := by
        refine Matrix.ext fun (x y : Fin (nA lam) → Bool) => rfl
      exact hre.trans (gen1.outputState_traceRight hout1 hnA hnB lam k')
    have hacc0 : ensembleAcceptProb D₀ lam
        (fun k => flatKroneckerPower (Cslib.Quantum.partialTraceRight
          (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (gen0.outputState lam k)))) (m.eval lam)) =
        ensembleAcceptProb D lam
          (fun k => flatKroneckerPower ((gen0.traceRight hout0 hnA hnB).outputState lam k)
            (m.eval lam)) := by
      rw [ensembleAcceptProb_eq, ensembleAcceptProb_eq]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (D₀.acceptProb lam)
        (congrArg (fun σ => flatKroneckerPower σ (m.eval lam)) (h0 k).symm)
    have hacc1 : ensembleAcceptProb D₀ lam
        (fun k' => flatKroneckerPower (Cslib.Quantum.partialTraceRight
          (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (gen1.outputState lam k')))) (m.eval lam)) =
        ensembleAcceptProb D lam
          (fun k' => flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
              (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun (rfl : (gen0.traceRight hout0 hnA hnB).outQubits =
              (gen1.traceRight hout1 hnA hnB).outQubits) lam).symm) (Equiv.refl Bool))
            ((gen1.traceRight hout1 hnA hnB).outputState lam k')) (m.eval lam)) := by
      rw [ensembleAcceptProb_eq, ensembleAcceptProb_eq]
      congr 1; refine Finset.sum_congr rfl fun k' _ => ?_
      exact congrArg (D₀.acceptProb lam)
        (congrArg (fun σ => flatKroneckerPower σ (m.eval lam)) (h1 k').symm)
    exact congrArg (fun x => Real.toNNReal |x|) (congrArg₂ (· - ·) hacc0 hacc1)

/-- **Sharpened Theorem `lem:polypseudo`**: every pure `η`-gap pseudoentangled ensemble pair with
*any* inverse-polynomial entanglement gap `η(λ) ≥ 1 / poly(λ)` yields an `EPFIPair`. -/
def purePseudoentanglement_implies_epfi_of_inv_poly (P : PurePseudoentanglement)
    (hη : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ P.η lam) :
    EPFIPair := by
  have hsub_ind : EnsembleCompIndistinguishable P.κ P.nA
      (fun lam k => Cslib.Quantum.partialTraceRight (unflattenBipartite (P.nA lam) (P.nB lam)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun P.hout0 lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun P.hout0 lam)) (Equiv.refl Bool))
          (P.gen0.outputState lam k))))
      (fun lam k' => Cslib.Quantum.partialTraceRight (unflattenBipartite (P.nA lam) (P.nB lam)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun P.hout1 lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun P.hout1 lam)) (Equiv.refl Bool))
          (P.gen1.outputState lam k')))) := by
    refine EnsembleCompIndistinguishable.partialTraceRight ?_
    intro m D
    refine (P.comp_ind m D).congr' (Filter.Eventually.of_forall fun lam => ?_)
    dsimp only
    simp_rw [flattenBipartite_unflattenBipartite]
  exact purePseudoentanglement_implies_epfi_of_subsystem_indist P.computable_nA P.computable_nB
    P.gen0 P.gen1 P.hout0 P.hout1 P.η P.entanglement_gap hsub_ind hη

/-- **Theorem `lem:polypseudo` (`main.tex:658–688`)**: for any `η ≥ 1 / (2e) + 1 / poly(λ)`,
pure `η`-gap pseudoentanglement implies the existence of an `EPFIPair`. -/
def purePseudoentanglement_implies_epfi (P : PurePseudoentanglement)
    (hη : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, 1 / (2 * Real.exp 1) + ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ P.η lam) :
    EPFIPair :=
  purePseudoentanglement_implies_epfi_of_inv_poly P (by
    obtain ⟨q, hq_pos, hq_ev⟩ := hη
    refine ⟨q, hq_pos, hq_ev.mono fun lam hlam => ?_⟩
    have he : (0 : ℝ) ≤ 1 / (2 * Real.exp 1) := by positivity
    linarith)

end SubsystemTraceAndPurePseudoentanglement

section MixedPseudoentanglement

/-! ### Section 5.2: Mixed-state pseudoentanglement and Corollary `lem:mixpolypseudo` -/

/-- **Mixed `η`-gap pseudoentanglement** (Definition `def:M-PSE`, `main.tex:710–723`): a pair of
keyed QPT-generated bipartite mixed-state ensembles `{ψ_{AB}^{k(λ)}}` and `{ϕ_{AB}^{k'(λ)}}` on
`nA(λ) + nB(λ)` qubits whose regularised relative entropies of entanglement `E_R^∞` differ by at
least `η(λ)` across all key pairs `(k, k')`, yet are computationally indistinguishable. -/
structure MixedPseudoentanglement where
  /-- Key length `κ(λ)` indexing both mixed-state ensembles. -/
  κ : ℕ → ℕ
  /-- Number of Alice's qubits `nA(λ)`. -/
  nA : ℕ → ℕ
  /-- Number of Bob's qubits `nB(λ)`. -/
  nB : ℕ → ℕ
  /-- Uniform QPT generator for the first mixed-state ensemble `{ψ_{AB}^{k(λ)}}`. -/
  gen0 : KeyedQPTStateGenerator κ
  /-- Uniform QPT generator for the second mixed-state ensemble `{ϕ_{AB}^{k'(λ)}}`. -/
  gen1 : KeyedQPTStateGenerator κ
  hout0 : gen0.outQubits = fun lam => nA lam + nB lam
  hout1 : gen1.outQubits = fun lam => nA lam + nB lam
  /-- Regularised relative-entropy-of-entanglement gap `η(λ)`. -/
  η : ℕ → ℝ
  entanglement_gap :
    ∀ᶠ lam in Filter.atTop, ∀ k k' : Fin (κ lam) → Bool,
      η lam ≤
        |regularisedRelativeEntropyOfEntanglement (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout0 lam)) (Equiv.refl Bool))
              (gen0.outputState lam k))) -
          regularisedRelativeEntropyOfEntanglement (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun hout1 lam)) (Equiv.refl Bool))
              (gen1.outputState lam k')))|
  comp_ind :
    EnsembleCompIndistinguishable κ gen0.outQubits gen0.outputState
      (fun lam k' =>
        Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun (hout0.trans hout1.symm) lam).symm)
            (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun (hout0.trans hout1.symm) lam).symm)
            (Equiv.refl Bool))
          (gen1.outputState lam k'))

/-- **Corollary `lem:mixpolypseudo` (`main.tex:747–751`)**: for any `η ≥ 2 + 1 / poly(λ)`,
mixed `η`-gap pseudoentanglement implies the existence of an `EPFIPair` via Lemma 2.16
(`winter_regularisedRelativeEntropyOfEntanglement_continuity`). -/
def mixedPseudoentanglement_implies_epfi (M : MixedPseudoentanglement)
    (hη : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, 2 + ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ M.η lam) :
    EPFIPair where
  κ := M.κ
  gen0 := M.gen0
  gen1 := M.gen1
  hout := M.hout0.trans M.hout1.symm
  pairwise_far := by
    obtain ⟨q, hq_pos, hq_ev⟩ := hη
    obtain ⟨p, hp_pos, hp_le⟩ :=
      exists_pos_polynomial_bound_of_computable_unary M.gen0.computable_out
    refine ⟨p * q, fun lam => by
        rw [Polynomial.eval_mul]; exact Nat.mul_pos (hp_pos lam) (hq_pos lam), ?_⟩
    filter_upwards [M.entanglement_gap, hq_ev] with lam hgap_lam hη_lam k k'
    let ρ := unflattenBipartite (M.nA lam) (M.nB lam)
      (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun M.hout0 lam)) (Equiv.refl Bool))
        (Equiv.arrowCongr (finCongr (congrFun M.hout0 lam)) (Equiv.refl Bool))
        (M.gen0.outputState lam k))
    let σ := unflattenBipartite (M.nA lam) (M.nB lam)
      (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun M.hout1 lam)) (Equiv.refl Bool))
        (Equiv.arrowCongr (finCongr (congrFun M.hout1 lam)) (Equiv.refl Bool))
        (M.gen1.outputState lam k'))
    have hρ : IsDensityMatrix ρ :=
      isDensityMatrix_unflattenBipartite (isDensityMatrix_reindex _
        (M.gen0.isDensityMatrix_outputState lam k))
    have hσ : IsDensityMatrix σ :=
      isDensityMatrix_unflattenBipartite (isDensityMatrix_reindex _
        (M.gen1.isDensityMatrix_outputState lam k'))
    have hΔ_eq : traceDistance ρ σ =
        traceDistance (M.gen0.outputState lam k)
          (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun (M.hout0.trans M.hout1.symm) lam).symm)
              (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun (M.hout0.trans M.hout1.symm) lam).symm)
              (Equiv.refl Bool))
            (M.gen1.outputState lam k')) := by
      rw [traceDistance_unflattenBipartite]
      have hre := traceDistance_reindex
        (Equiv.arrowCongr (finCongr (congrFun M.hout0 lam)) (Equiv.refl Bool))
        (M.gen0.outputState lam k)
        (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun (M.hout0.trans M.hout1.symm) lam).symm)
            (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun (M.hout0.trans M.hout1.symm) lam).symm)
            (Equiv.refl Bool))
          (M.gen1.outputState lam k'))
      rw [← hre]
      congr 1
    have hwin := winter_regularisedRelativeEntropyOfEntanglement_continuity hρ hσ le_rfl
    have hcard : Real.logb 2 (Fintype.card ((Fin (M.nA lam) → Bool) × (Fin (M.nB lam) → Bool))) =
        ((M.nA lam + M.nB lam : ℕ) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have htwo := winter_binEntropyBits_term_le_two (traceDistance_nonneg ρ σ)
      (traceDistance_le_one hρ hσ)
    have hdim_le : ((M.nA lam + M.nB lam : ℕ) : ℝ) ≤ ((p.eval lam : ℕ) : ℝ) := by
      have h1 := hp_le lam
      rw [congrFun M.hout0 lam] at h1
      exact Nat.cast_le.mpr h1
    have hgap_k := hgap_lam k k'
    have hΔ_nn : 0 ≤ traceDistance ρ σ := traceDistance_nonneg ρ σ
    have hp_pos_r : (0 : ℝ) < ((p.eval lam : ℕ) : ℝ) := Nat.cast_pos.mpr (hp_pos lam)
    have hstep : ((q.eval lam : ℕ) : ℝ)⁻¹ ≤
        traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ) := by
      have hmul : traceDistance ρ σ * ((M.nA lam + M.nB lam : ℕ) : ℝ) ≤
          traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hdim_le hΔ_nn
      rw [hcard] at hwin
      linarith
    have hpq : (((p * q).eval lam : ℕ) : ℝ)⁻¹ =
        ((p.eval lam : ℕ) : ℝ)⁻¹ * ((q.eval lam : ℕ) : ℝ)⁻¹ := by
      rw [Polynomial.eval_mul, Nat.cast_mul, mul_inv]
    rw [← hΔ_eq, hpq]
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hp_pos_r.le)
    have hrhs : ((p.eval lam : ℕ) : ℝ)⁻¹ * (traceDistance ρ σ * ((p.eval lam : ℕ) : ℝ)) =
        traceDistance ρ σ := by field_simp [hp_pos_r.ne']
    linarith
  comp_ind := M.comp_ind

/-- **Computational entanglement gap implies EPFI pairs (`main.tex:739–753`)**: combining the
relaxation inequality `asymptotic_comp_gap_implies_regularisedRelativeEntropy_gap` with Corollary
`lem:mixpolypseudo`, any computationally indistinguishable pair of keyed QPT-generated bipartite
ensembles whose asymptotic computational distillable entanglement `Ê_D^∞` of one exceeds the
asymptotic computational entanglement cost `Ê_C^∞` of the other by `d(λ) - c(λ) ≥ 2 + 1 / poly(λ)`
yields an `EPFIPair`. -/
def comp_entanglement_gap_implies_epfi {κ nA nB : ℕ → ℕ}
    (genLow genHigh : KeyedQPTStateGenerator κ)
    (houtLow : genLow.outQubits = fun lam => nA lam + nB lam)
    (houtHigh : genHigh.outQubits = fun lam => nA lam + nB lam)
    (G₁ G₂ : ℕ → ℕ → ℕ) (c d : ℕ → ℝ)
    (hcomp_high : ∀ᶠ lam in Filter.atTop, ∀ k' : Fin (κ lam) → Bool,
      d lam ≤ asymptoticCompDistillableEntanglement (G₁ lam)
        (unflattenBipartite (nA lam) (nB lam)
          (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun houtHigh lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun houtHigh lam)) (Equiv.refl Bool))
            (genHigh.outputState lam k'))))
    (hcomp_low : ∀ᶠ lam in Filter.atTop, ∀ k : Fin (κ lam) → Bool,
      let ψ := unflattenBipartite (nA lam) (nB lam)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun houtLow lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun houtLow lam)) (Equiv.refl Bool))
          (genLow.outputState lam k))
      asymptoticCompEntanglementCost (G₂ lam) ψ ≤ c lam ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ t : ℕ in Filter.atTop,
        {r : ℝ | ∃ (m : ℕ) (C : LOCCCircuit m m (t * nA lam) (t * nB lam)),
          C.gateCount ≤ G₂ lam t ∧ r = (m : ℝ) ∧
          1 - fidelity (flatBipartitePower ψ t) (C.apply (eprState m)) ≤ ε}.Nonempty) ∧
      BddAbove {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        x = Filter.limsup (fun t : ℕ =>
          boundedCompOneShotEntanglementCost (t * nA lam) (t * nB lam) (G₂ lam t) ε
            (flatBipartitePower ψ t) / (t : ℝ)) Filter.atTop} ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
          boundedCompOneShotEntanglementCost (t * nA lam) (t * nB lam) (G₂ lam t) ε
            (flatBipartitePower ψ t) / (t : ℝ))))
    (hgap : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, 2 + ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ d lam - c lam)
    (hind : EnsembleCompIndistinguishable κ genLow.outQubits genLow.outputState
      (fun lam k' =>
        Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun (houtLow.trans houtHigh.symm) lam).symm)
            (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun (houtLow.trans houtHigh.symm) lam).symm)
            (Equiv.refl Bool))
          (genHigh.outputState lam k'))) :
    EPFIPair :=
  mixedPseudoentanglement_implies_epfi
    { κ := κ
      nA := nA
      nB := nB
      gen0 := genLow
      gen1 := genHigh
      hout0 := houtLow
      hout1 := houtHigh
      η := fun lam => d lam - c lam
      entanglement_gap := by
        filter_upwards [hcomp_high, hcomp_low] with lam hhi hlo k k'
        obtain ⟨hc, hfeas, hbdd, hbdd_seq⟩ := hlo k
        have hψ : IsDensityMatrix (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun houtLow lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun houtLow lam)) (Equiv.refl Bool))
              (genLow.outputState lam k))) :=
          isDensityMatrix_unflattenBipartite (isDensityMatrix_reindex _
            (genLow.isDensityMatrix_outputState lam k))
        have hϕ : IsDensityMatrix (unflattenBipartite (nA lam) (nB lam)
            (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun houtHigh lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun houtHigh lam)) (Equiv.refl Bool))
              (genHigh.outputState lam k'))) :=
          isDensityMatrix_unflattenBipartite (isDensityMatrix_reindex _
            (genHigh.isDensityMatrix_outputState lam k'))
        have hER := asymptotic_comp_gap_implies_regularisedRelativeEntropy_gap
          (G₁ lam) (G₂ lam) hϕ hψ (hhi k') hc hfeas hbdd hbdd_seq
        rw [abs_sub_comm]
        exact hER.trans (le_abs_self _)
      comp_ind := hind } hgap

end MixedPseudoentanglement

end Papers.arxiv_2504_15025
