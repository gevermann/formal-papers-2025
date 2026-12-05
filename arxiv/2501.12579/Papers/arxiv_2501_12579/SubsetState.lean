module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.UniformSuperposition
public import Papers.arxiv_2501_12579.PermAlgorithms
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conjugacy-Class Subset-State Preparation (Lemma 3)

This module assembles the polynomial-size quantum circuit for **Lemma 3** (`lemma:subset_state`,
`main.tex:652-659, 754-900`) of Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`): given any
permutation `g ∈ Sₙ`, a uniform-polynomial-size quantum circuit `Q` on `W ≤ P(n)` qubits with
gate arity `≤ 3` prepares the exact product state
`|E_g⟩_{R₀} ⊗ |0⟩_{R₁} ⊗ |C_g⟩_{R₂} ⊗ |0⟩_{R₃,Scr}` from `|0^W⟩`, so that tracing out all
registers outside `R₂` yields the exact pure conjugacy-class subset state `|C_g⟩⟨C_g|`.

## Main definitions

* `encodedConjClassState`: the `permBits n`-qubit encoded subset state
  `|C_g⟩ = |C_g|^{-1/2} ∑_{h ∈ C_g} |encodePerm h⟩`.
* `encodedCentralizerState`: the `permBits n`-qubit encoded centralizer subset state
  `|E_g⟩ = |E_g|^{-1/2} ∑_{b ∈ E_g} |encodePerm b⟩`.
* `subsetStateReducedDensity`: the reduced density matrix obtained by tracing out all qubits
  outside a chosen `Fin m ↪ Fin W` output register.

## Main results

* `lemma_subset_state`: **Lemma 3 (`lemma:subset_state`, `main.tex:652-659, 754-900`)** — existence
  of a single polynomial `P : Polynomial ℕ` such that for every `n : ℕ` and
  `g : Equiv.Perm (Fin n)`, there is a quantum circuit `Q : Cslib.Quantum.Circuit W` of width
  `W ≤ P.eval n`, length `Q.length ≤ P.eval n`, and gate arity `≤ 3`, together with an output
  register embedding `eOut : Fin (permBits n) ↪ Fin W`, whose action on `|0^W⟩` prepares `|C_g⟩`
  on `eOut` in exact product form (reduced density matrix equal to `|C_g⟩⟨C_g|`).
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators
open Cslib.Quantum Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 1: Encoded subset states and partial-trace reduced density matrix -/

/-- The `permBits n`-qubit encoded conjugacy-class subset state
`|C_g⟩ = |C_g|^{-1/2} ∑_{h ∈ C_g} |encodePerm h⟩` (`main.tex:657`). -/
noncomputable def encodedConjClassState {n : ℕ} (g : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Fin (permBits n) → Bool) :=
  ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
    ∑ h ∈ conjClassFinset g, ket (encodePerm h)

/-- The `permBits n`-qubit encoded centralizer subset state
`|E_g⟩ = |E_g|^{-1/2} ∑_{b ∈ E_g} |encodePerm b⟩` (`main.tex:790`). -/
noncomputable def encodedCentralizerState {n : ℕ} (g : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Fin (permBits n) → Bool) :=
  ((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
    ∑ b ∈ centralizerFinset g, ket (encodePerm b)

theorem encodedConjClassState_apply {n : ℕ} (g : Equiv.Perm (Fin n))
    (z : Fin (permBits n) → Bool) :
    (encodedConjClassState g).ofLp z =
      if ∃ h ∈ conjClassFinset g, encodePerm h = z then
        ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹
      else 0 := by
  classical
  simp only [encodedConjClassState, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, ket, EuclideanSpace.single, PiLp.single_apply]
  by_cases h : ∃ h₀ ∈ conjClassFinset g, encodePerm h₀ = z
  · rw [ite_eq_left h]
    rcases h with ⟨h₀, hh₀, rfl⟩
    rw [Finset.sum_eq_single h₀]
    · simp
    · intro k _ hne
      have hne' : encodePerm h₀ ≠ encodePerm k := fun heq => hne (encodePerm_injective n heq.symm)
      simp [hne']
    · intro hnot; exact absurd hh₀ hnot
  · rw [ite_eq_right h, Finset.sum_eq_zero, mul_zero]
    intro k hk
    have hne : z ≠ encodePerm k := fun heq => h ⟨k, hk, heq.symm⟩
    simp [hne]

theorem encodedCentralizerState_apply {n : ℕ} (g : Equiv.Perm (Fin n))
    (z : Fin (permBits n) → Bool) :
    (encodedCentralizerState g).ofLp z =
      if ∃ b ∈ centralizerFinset g, encodePerm b = z then
        ((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹
      else 0 := by
  classical
  simp only [encodedCentralizerState, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, ket, EuclideanSpace.single, PiLp.single_apply]
  by_cases h : ∃ b₀ ∈ centralizerFinset g, encodePerm b₀ = z
  · rw [ite_eq_left h]
    rcases h with ⟨b₀, hb₀, rfl⟩
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro k _ hne
      have hne' : encodePerm b₀ ≠ encodePerm k := fun heq => hne (encodePerm_injective n heq.symm)
      simp [hne']
    · intro hnot; exact absurd hb₀ hnot
  · rw [ite_eq_right h, Finset.sum_eq_zero, mul_zero]
    intro k hk
    have hne : z ≠ encodePerm k := fun heq => h ⟨k, hk, heq.symm⟩
    simp [hne]

/-- Combine an output register assignment `z : Fin m → Bool` on `eOut : Fin m ↪ Fin W` with an
environment assignment `env : {q : Fin W // q ∉ Set.range eOut} → Bool` on all other qubits. -/
noncomputable def combineRegister {m W : ℕ} (eOut : Fin m ↪ Fin W) (z : Fin m → Bool)
    (env : {q : Fin W // q ∉ Set.range eOut} → Bool) : Fin W → Bool := by
  classical
  exact fun q =>
    if h : ∃ j : Fin m, eOut j = q then z h.choose else env ⟨q, by simpa using h⟩

/-- Reduced density matrix `Tr_{¬eOut}(|ψ⟩⟨ψ|)` on the `m`-qubit register `eOut : Fin m ↪ Fin W`. -/
noncomputable def subsetStateReducedDensity {m W : ℕ} (eOut : Fin m ↪ Fin W)
    (ψ : EuclideanSpace ℂ (Fin W → Bool)) (z₁ z₂ : Fin m → Bool) : ℂ :=
  ∑ env : {q : Fin W // q ∉ Set.range eOut} → Bool,
    ψ.ofLp (combineRegister eOut z₁ env) * star (ψ.ofLp (combineRegister eOut z₂ env))

/-! ### Part 2: Bit-encoded polynomial-time functions for the six reversible stages -/

private def bitLehmerToPerm (p : List ℕ × List Bool) : List Bool :=
  let n := p.1.length
  encodeTupleList n (lehmerToPermList n (decodeTupleList n p.2))

private def bitPermToLehmer (p : List ℕ × List Bool) : List Bool :=
  let n := p.1.length
  encodeTupleList n (permToLehmerList n (decodeTupleList n p.2))

private def bitPermConj (p : List ℕ × List Bool) : List Bool :=
  let n := p.1.length
  encodeTupleList n (permConjList n p.1 (decodeTupleList n p.2))

private def bitCanonConj (p : List ℕ × List Bool) : List Bool :=
  let n := p.1.length
  encodeTupleList n (canonConjList n p.1 (decodeTupleList n p.2))

private def bitInvMul (p : List ℕ × List Bool) : List Bool :=
  let n := p.1.length
  let m := permBits n
  encodeTupleList n
    (permMulList n (permInvList n (decodeTupleList n (p.2.drop m)))
      (decodeTupleList n (p.2.take m)))

private def bitMul (p : List ℕ × List Bool) : List Bool :=
  let n := p.1.length
  let m := permBits n
  encodeTupleList n
    (permMulList n (decodeTupleList n (p.2.drop m)) (decodeTupleList n (p.2.take m)))

private theorem computableInPolyTime_lenA :
    ComputableInPolyTime (fun p : List ℕ × List Bool => p.1.length)
      (encPair (encList encUnary) encBits) encUnary :=
  (ComputableInPolyTime.length encUnary).comp (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_permBitsA :
    ComputableInPolyTime (fun a : List ℕ => permBits a.length)
      (encList encUnary) encUnary :=
  computableInPolyTime_permBits.comp (ComputableInPolyTime.length encUnary)

private theorem computableInPolyTime_twoPermBitsA :
    ComputableInPolyTime (fun a : List ℕ => 2 * permBits a.length)
      (encList encUnary) encUnary :=
  (ComputableInPolyTime.unary_add.comp
    (computableInPolyTime_permBitsA.prod computableInPolyTime_permBitsA)).of_enc_eq fun a => by
    congr 1; dsimp only [Function.comp_apply]; omega

private theorem computableInPolyTime_bitLehmerToPerm :
    ComputableInPolyTime bitLehmerToPerm (encPair (encList encUnary) encBits) encBits := by
  have hdec := computableInPolyTime_decodeTupleList.comp
    (computableInPolyTime_lenA.prod (ComputableInPolyTime.snd _ _))
  have hfn := computableInPolyTime_lehmerToPermList.comp (computableInPolyTime_lenA.prod hdec)
  exact (computableInPolyTime_encodeTupleList.comp
    (computableInPolyTime_lenA.prod hfn)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bitPermToLehmer :
    ComputableInPolyTime bitPermToLehmer (encPair (encList encUnary) encBits) encBits := by
  have hdec := computableInPolyTime_decodeTupleList.comp
    (computableInPolyTime_lenA.prod (ComputableInPolyTime.snd _ _))
  have hfn := computableInPolyTime_permToLehmerList.comp (computableInPolyTime_lenA.prod hdec)
  exact (computableInPolyTime_encodeTupleList.comp
    (computableInPolyTime_lenA.prod hfn)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bitPermConj :
    ComputableInPolyTime bitPermConj (encPair (encList encUnary) encBits) encBits := by
  have hdec := computableInPolyTime_decodeTupleList.comp
    (computableInPolyTime_lenA.prod (ComputableInPolyTime.snd _ _))
  have hfn := computableInPolyTime_permConjList.comp
    ((computableInPolyTime_lenA.prod (ComputableInPolyTime.fst _ _)).prod hdec)
  exact (computableInPolyTime_encodeTupleList.comp
    (computableInPolyTime_lenA.prod hfn)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bitCanonConj :
    ComputableInPolyTime bitCanonConj (encPair (encList encUnary) encBits) encBits := by
  have hdec := computableInPolyTime_decodeTupleList.comp
    (computableInPolyTime_lenA.prod (ComputableInPolyTime.snd _ _))
  have hfn := computableInPolyTime_canonConjList.comp
    ((computableInPolyTime_lenA.prod (ComputableInPolyTime.fst _ _)).prod hdec)
  exact (computableInPolyTime_encodeTupleList.comp
    (computableInPolyTime_lenA.prod hfn)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bitInvMul :
    ComputableInPolyTime bitInvMul (encPair (encList encUnary) encBits) encBits := by
  have hm := computableInPolyTime_permBits.comp computableInPolyTime_lenA
  have htake := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hm
  have hdrop := ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _) hm
  have he := computableInPolyTime_decodeTupleList.comp (computableInPolyTime_lenA.prod htake)
  have hf := computableInPolyTime_decodeTupleList.comp (computableInPolyTime_lenA.prod hdrop)
  have hfinv := computableInPolyTime_permInvList.comp (computableInPolyTime_lenA.prod hf)
  have hmul := computableInPolyTime_permMulList.comp
    ((computableInPolyTime_lenA.prod hfinv).prod he)
  exact (computableInPolyTime_encodeTupleList.comp
    (computableInPolyTime_lenA.prod hmul)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bitMul :
    ComputableInPolyTime bitMul (encPair (encList encUnary) encBits) encBits := by
  have hm := computableInPolyTime_permBits.comp computableInPolyTime_lenA
  have htake := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hm
  have hdrop := ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _) hm
  have hb := computableInPolyTime_decodeTupleList.comp (computableInPolyTime_lenA.prod htake)
  have hf := computableInPolyTime_decodeTupleList.comp (computableInPolyTime_lenA.prod hdrop)
  have hmul := computableInPolyTime_permMulList.comp
    ((computableInPolyTime_lenA.prod hf).prod hb)
  exact (computableInPolyTime_encodeTupleList.comp
    (computableInPolyTime_lenA.prod hmul)).of_enc_eq fun _ => rfl

/-! ### Part 3: Five-register layout (`R₀, R₁, R₂, R₃, Scr`) and XOR update lemmas -/

private def regEmb (m S r : ℕ) (hr : r < 4) : Fin m ↪ Fin (4 * m + S) :=
  { toFun := fun j => ⟨r * m + j.val, by
      have hj := j.isLt
      have hmul : (r + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m hr
      rw [Nat.add_mul, one_mul] at hmul; omega⟩
    inj' := fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }

private theorem regEmb_val (m S r : ℕ) (hr : r < 4) (j : Fin m) :
    (regEmb m S r hr j).val = r * m + j.val := rfl

private def scrEmb (m S k : ℕ) (hk : k ≤ S) : Fin k ↪ Fin (4 * m + S) :=
  { toFun := fun j => ⟨4 * m + j.val, by have := j.isLt; omega⟩
    inj' := fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }

private theorem scrEmb_val (m S k : ℕ) (hk : k ≤ S) (j : Fin k) :
    (scrEmb m S k hk j).val = 4 * m + j.val := rfl

private def pairRegEmb (m S r₁ r₂ : ℕ) (h₁ : r₁ < 4) (h₂ : r₂ < 4) (hne : r₁ ≠ r₂) :
    Fin (2 * m) ↪ Fin (4 * m + S) :=
  { toFun := fun j =>
      if hj : j.val < m then regEmb m S r₁ h₁ ⟨j.val, hj⟩
      else regEmb m S r₂ h₂ ⟨j.val - m, by have := j.isLt; omega⟩
    inj' := fun j₁ j₂ h => by
      dsimp only at h
      split_ifs at h with h1 h2 h2
      · have := congrArg Fin.val (regEmb m S r₁ h₁ |>.injective h); exact Fin.ext this
      · exfalso
        have hv := congrArg Fin.val h
        rw [regEmb_val, regEmb_val] at hv
        have hj1 : j₁.val < m := h1
        have hj2 : j₂.val - m < m := by have := j₂.isLt; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (r₁ + 1) * m ≤ r₂ * m := Nat.mul_le_mul_right m hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (r₂ + 1) * m ≤ r₁ * m := Nat.mul_le_mul_right m hgt
          rw [Nat.add_mul, one_mul] at this; omega
      · exfalso
        have hv := congrArg Fin.val h
        rw [regEmb_val, regEmb_val] at hv
        have hj1 : j₁.val - m < m := by have := j₁.isLt; omega
        have hj2 : j₂.val < m := h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (r₁ + 1) * m ≤ r₂ * m := Nat.mul_le_mul_right m hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (r₂ + 1) * m ≤ r₁ * m := Nat.mul_le_mul_right m hgt
          rw [Nat.add_mul, one_mul] at this; omega
      · have hv := congrArg Fin.val (regEmb m S r₂ h₂ |>.injective h)
        dsimp at hv; exact Fin.ext (by omega) }

private theorem regEmb_ne_regEmb {m S r₁ r₂ : ℕ} (h₁ : r₁ < 4) (h₂ : r₂ < 4) (hne : r₁ ≠ r₂)
    (i j : Fin m) : regEmb m S r₁ h₁ i ≠ regEmb m S r₂ h₂ j := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [regEmb_val, regEmb_val] at hv
  have hi := i.isLt; have hj := j.isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (r₁ + 1) * m ≤ r₂ * m := Nat.mul_le_mul_right m hlt
    rw [Nat.add_mul, one_mul] at this; omega
  · have : (r₂ + 1) * m ≤ r₁ * m := Nat.mul_le_mul_right m hgt
    rw [Nat.add_mul, one_mul] at this; omega

private theorem regEmb_ne_scrEmb {m S r k : ℕ} (hr : r < 4) (hk : k ≤ S)
    (i : Fin m) (j : Fin k) : regEmb m S r hr i ≠ scrEmb m S k hk j := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [regEmb_val, scrEmb_val] at hv
  have hi := i.isLt
  have : (r + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m hr
  rw [Nat.add_mul, one_mul] at this; omega

private theorem pairRegEmb_apply (m S r₁ r₂ : ℕ) (h₁ : r₁ < 4) (h₂ : r₂ < 4) (hne : r₁ ≠ r₂)
    (j : Fin (2 * m)) :
    pairRegEmb m S r₁ r₂ h₁ h₂ hne j =
      if hj : j.val < m then regEmb m S r₁ h₁ ⟨j.val, hj⟩
      else regEmb m S r₂ h₂ ⟨j.val - m, by have := j.isLt; omega⟩ := rfl

private theorem pairRegEmb_ne_regEmb {m S r₁ r₂ r₃ : ℕ} (h₁ : r₁ < 4) (h₂ : r₂ < 4) (h₃ : r₃ < 4)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) (i : Fin (2 * m)) (j : Fin m) :
    pairRegEmb m S r₁ r₂ h₁ h₂ h12 i ≠ regEmb m S r₃ h₃ j := by
  rw [pairRegEmb_apply]
  split_ifs
  · exact regEmb_ne_regEmb h₁ h₃ h13 _ _
  · exact regEmb_ne_regEmb h₂ h₃ h23 _ _

private theorem pairRegEmb_ne_scrEmb {m S r₁ r₂ k : ℕ} (h₁ : r₁ < 4) (h₂ : r₂ < 4) (h12 : r₁ ≠ r₂)
    (hk : k ≤ S) (i : Fin (2 * m)) (j : Fin k) :
    pairRegEmb m S r₁ r₂ h₁ h₂ h12 i ≠ scrEmb m S k hk j := by
  rw [pairRegEmb_apply]
  split_ifs
  · exact regEmb_ne_scrEmb h₁ hk _ _
  · exact regEmb_ne_scrEmb h₂ hk _ _

private def state5 {m S : ℕ} (r0 r1 r2 r3 : Fin m → Bool) : Fin (4 * m + S) → Bool :=
  fun q =>
    if h0 : q.val < m then r0 ⟨q.val, h0⟩
    else if h1 : q.val < 2 * m then r1 ⟨q.val - m, by omega⟩
    else if h2 : q.val < 3 * m then r2 ⟨q.val - 2 * m, by omega⟩
    else if h3 : q.val < 4 * m then r3 ⟨q.val - 3 * m, by omega⟩
    else false

private theorem state5_zero {m S : ℕ} :
    state5 (m := m) (S := S) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) =
      fun _ => false := by
  funext q; unfold state5; split_ifs <;> rfl

private theorem state5_comp_reg0 {m S : ℕ} (r0 r1 r2 r3 : Fin m → Bool) :
    state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 0 (by decide) = r0 := by
  funext j
  simp only [Function.comp_apply, state5]
  rw [dite_eq_left (by rw [regEmb_val]; have := j.isLt; omega)]
  exact congrArg r0 (Fin.ext (by rw [regEmb_val]; omega))

private theorem state5_comp_reg1 {m S : ℕ} (r0 r1 r2 r3 : Fin m → Bool) :
    state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 1 (by decide) = r1 := by
  funext j
  have hj := j.isLt
  simp only [Function.comp_apply, state5]
  rw [dite_eq_right (by rw [regEmb_val]; omega),
    dite_eq_left (by rw [regEmb_val]; omega)]
  exact congrArg r1 (Fin.ext (by dsimp only; rw [regEmb_val]; omega))

private theorem state5_comp_reg2 {m S : ℕ} (r0 r1 r2 r3 : Fin m → Bool) :
    state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 2 (by decide) = r2 := by
  funext j
  have hj := j.isLt
  simp only [Function.comp_apply, state5]
  rw [dite_eq_right (by rw [regEmb_val]; omega),
    dite_eq_right (by rw [regEmb_val]; omega),
    dite_eq_left (by rw [regEmb_val]; omega)]
  exact congrArg r2 (Fin.ext (by dsimp only; rw [regEmb_val]; omega))

private theorem state5_comp_reg3 {m S : ℕ} (r0 r1 r2 r3 : Fin m → Bool) :
    state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 3 (by decide) = r3 := by
  funext j
  have hj := j.isLt
  simp only [Function.comp_apply, state5]
  rw [dite_eq_right (by rw [regEmb_val]; omega),
    dite_eq_right (by rw [regEmb_val]; omega),
    dite_eq_right (by rw [regEmb_val]; omega),
    dite_eq_left (by rw [regEmb_val]; omega)]
  exact congrArg r3 (Fin.ext (by dsimp only; rw [regEmb_val]; omega))

private theorem state5_apply_scr {m S k : ℕ} (hk : k ≤ S) (r0 r1 r2 r3 : Fin m → Bool)
    (j : Fin k) : state5 (S := S) r0 r1 r2 r3 (scrEmb m S k hk j) = false := by
  simp only [state5]
  rw [dite_eq_right (by rw [scrEmb_val]; omega),
    dite_eq_right (by rw [scrEmb_val]; omega),
    dite_eq_right (by rw [scrEmb_val]; omega),
    dite_eq_right (by rw [scrEmb_val]; omega)]

private theorem ofFn_comp_pairRegEmb {m S r₁ r₂ : ℕ} (h₁ : r₁ < 4) (h₂ : r₂ < 4) (hne : r₁ ≠ r₂)
    (X : Fin (4 * m + S) → Bool) :
    List.ofFn (X ∘ pairRegEmb m S r₁ r₂ h₁ h₂ hne) =
      List.ofFn (X ∘ regEmb m S r₁ h₁) ++ List.ofFn (X ∘ regEmb m S r₂ h₂) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi : i < 2 * m := by simpa using hi1
    simp only [List.getElem_ofFn, Function.comp_apply, pairRegEmb_apply]
    by_cases hlt : i < m
    · rw [dite_eq_left hlt, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      rfl
    · rw [dite_eq_right hlt, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [List.length_ofFn, Function.comp_apply]

private theorem xorOn_reg0_state5 {m S : ℕ} (v r0 r1 r2 r3 : Fin m → Bool) :
    xorOn (regEmb m S 0 (by decide)) v (state5 (S := S) r0 r1 r2 r3) =
      state5 (S := S) (fun j => r0 j ^^ v j) r1 r2 r3 := by
  funext q
  by_cases h0 : q.val < m
  · have hq : regEmb m S 0 (by decide) ⟨q.val, h0⟩ = q :=
      Fin.ext (by rw [regEmb_val]; dsimp only; omega)
    rw [← hq, xorOn_apply_emb]
    change ((state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 0 (by decide)) ⟨q.val, h0⟩ ^^
        v ⟨q.val, h0⟩) =
      (state5 (S := S) (fun j => r0 j ^^ v j) r1 r2 r3 ∘ regEmb m S 0 (by decide)) ⟨q.val, h0⟩
    rw [state5_comp_reg0, state5_comp_reg0]
  · rw [xorOn_of_not _ _ _ (fun j hj => h0 (by
      have := congrArg Fin.val hj; rw [regEmb_val] at this; have := j.isLt; omega))]
    simp only [state5, dite_eq_right h0]

private theorem xorOn_reg1_state5 {m S : ℕ} (v r0 r1 r2 r3 : Fin m → Bool) :
    xorOn (regEmb m S 1 (by decide)) v (state5 (S := S) r0 r1 r2 r3) =
      state5 (S := S) r0 (fun j => r1 j ^^ v j) r2 r3 := by
  funext q
  by_cases h1 : m ≤ q.val ∧ q.val < 2 * m
  · have hq : regEmb m S 1 (by decide) ⟨q.val - m, by omega⟩ = q :=
      Fin.ext (by rw [regEmb_val]; dsimp only; omega)
    rw [← hq, xorOn_apply_emb]
    change ((state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 1 (by decide)) ⟨q.val - m, by omega⟩ ^^
        v ⟨q.val - m, by omega⟩) =
      (state5 (S := S) r0 (fun j => r1 j ^^ v j) r2 r3 ∘ regEmb m S 1 (by decide))
        ⟨q.val - m, by omega⟩
    rw [state5_comp_reg1, state5_comp_reg1]
  · rw [xorOn_of_not _ _ _ (fun j hj => h1 (by
      have := congrArg Fin.val hj; rw [regEmb_val] at this; have := j.isLt; omega))]
    unfold state5
    by_cases h0 : q.val < m
    · rw [dite_eq_left h0, dite_eq_left h0]
    · have h2 : ¬ q.val < 2 * m := by omega
      rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h2, dite_eq_right h2]

private theorem xorOn_reg2_state5 {m S : ℕ} (v r0 r1 r2 r3 : Fin m → Bool) :
    xorOn (regEmb m S 2 (by decide)) v (state5 (S := S) r0 r1 r2 r3) =
      state5 (S := S) r0 r1 (fun j => r2 j ^^ v j) r3 := by
  funext q
  by_cases h2 : 2 * m ≤ q.val ∧ q.val < 3 * m
  · have hq : regEmb m S 2 (by decide) ⟨q.val - 2 * m, by omega⟩ = q :=
      Fin.ext (by rw [regEmb_val]; dsimp only; omega)
    rw [← hq, xorOn_apply_emb]
    change ((state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 2 (by decide)) ⟨q.val - 2 * m, by omega⟩ ^^
        v ⟨q.val - 2 * m, by omega⟩) =
      (state5 (S := S) r0 r1 (fun j => r2 j ^^ v j) r3 ∘ regEmb m S 2 (by decide))
        ⟨q.val - 2 * m, by omega⟩
    rw [state5_comp_reg2, state5_comp_reg2]
  · rw [xorOn_of_not _ _ _ (fun j hj => h2 (by
      have := congrArg Fin.val hj; rw [regEmb_val] at this; have := j.isLt; omega))]
    unfold state5
    by_cases h0 : q.val < m
    · rw [dite_eq_left h0, dite_eq_left h0]
    · by_cases h1 : q.val < 2 * m
      · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_left h1]
      · have h3 : ¬ q.val < 3 * m := by omega
        rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
          dite_eq_right h3, dite_eq_right h3]

private theorem xorOn_reg3_state5 {m S : ℕ} (v r0 r1 r2 r3 : Fin m → Bool) :
    xorOn (regEmb m S 3 (by decide)) v (state5 (S := S) r0 r1 r2 r3) =
      state5 (S := S) r0 r1 r2 (fun j => r3 j ^^ v j) := by
  funext q
  by_cases h3 : 3 * m ≤ q.val ∧ q.val < 4 * m
  · have hq : regEmb m S 3 (by decide) ⟨q.val - 3 * m, by omega⟩ = q :=
      Fin.ext (by rw [regEmb_val]; dsimp only; omega)
    rw [← hq, xorOn_apply_emb]
    change ((state5 (S := S) r0 r1 r2 r3 ∘ regEmb m S 3 (by decide)) ⟨q.val - 3 * m, by omega⟩ ^^
        v ⟨q.val - 3 * m, by omega⟩) =
      (state5 (S := S) r0 r1 r2 (fun j => r3 j ^^ v j) ∘ regEmb m S 3 (by decide))
        ⟨q.val - 3 * m, by omega⟩
    rw [state5_comp_reg3, state5_comp_reg3]
  · rw [xorOn_of_not _ _ _ (fun j hj => h3 (by
      have := congrArg Fin.val hj; rw [regEmb_val] at this; have := j.isLt; omega))]
    unfold state5
    by_cases h0 : q.val < m
    · rw [dite_eq_left h0, dite_eq_left h0]
    · by_cases h1 : q.val < 2 * m
      · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_left h1]
      · by_cases h2 : q.val < 3 * m
        · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
            dite_eq_left h2, dite_eq_left h2]
        · have h4 : ¬ q.val < 4 * m := by omega
          rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
            dite_eq_right h2, dite_eq_right h2, dite_eq_right h4, dite_eq_right h4]

private theorem glue_reg0_state5 {m S : ℕ} (v r0 r1 r2 r3 : Fin m → Bool) :
    glue (regEmb m S 0 (by decide)) v (state5 (S := S) r0 r1 r2 r3) =
      state5 (S := S) v r1 r2 r3 := by
  funext q
  by_cases h0 : q.val < m
  · have hq : regEmb m S 0 (by decide) ⟨q.val, h0⟩ = q :=
      Fin.ext (by rw [regEmb_val]; dsimp only; omega)
    rw [← hq, glue_apply_emb]
    exact (congrFun (state5_comp_reg0 (S := S) v r1 r2 r3) ⟨q.val, h0⟩).symm
  · have hnot : ∀ j : Fin m, regEmb m S 0 (by decide) j ≠ q := fun j hj => h0 (by
      have := congrArg Fin.val hj; rw [regEmb_val] at this; have := j.isLt; omega)
    rw [glue, dite_eq_right (by simpa using hnot)]
    simp only [state5, dite_eq_right h0]

private theorem state5_eq_iff {m S : ℕ} {a0 a1 a2 a3 b0 b1 b2 b3 : Fin m → Bool} :
    state5 (S := S) a0 a1 a2 a3 = state5 (S := S) b0 b1 b2 b3 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← state5_comp_reg0 (S := S) a0 a1 a2 a3, ← state5_comp_reg0 (S := S) b0 b1 b2 b3, h]
    · rw [← state5_comp_reg1 (S := S) a0 a1 a2 a3, ← state5_comp_reg1 (S := S) b0 b1 b2 b3, h]
    · rw [← state5_comp_reg2 (S := S) a0 a1 a2 a3, ← state5_comp_reg2 (S := S) b0 b1 b2 b3, h]
    · rw [← state5_comp_reg3 (S := S) a0 a1 a2 a3, ← state5_comp_reg3 (S := S) b0 b1 b2 b3, h]
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem ofFn_getD_eq {m : ℕ} (v : Fin m → Bool) (j : Fin m) :
    (List.ofFn v).getD j.val false = v j := by
  simp [List.getD_eq_getElem?_getD]

private theorem permList_eq_ofFn {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permList p = List.ofFn fun i => (p i).val := by
  apply List.ext_getElem
  · simp [permList_length]
  · intro i hi1 hi2
    have hi : i < n := by simpa using hi2
    have h := permList_getD p ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ hi1] at h
    simpa using h

private theorem encodePerm_eq_encodeTuple {n : ℕ} (p : Equiv.Perm (Fin n)) :
    encodePerm p = encodeTuple n (fun i => (p i).val) := by
  funext q
  have hb : 0 < elemBits n := elemBits_pos n
  have hi : q.val / elemBits n < n :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, ← permBits_eq]; exact q.isLt)
  have hk : q.val % elemBits n < elemBits n := Nat.mod_lt q.val hb
  have hlt : q.val / elemBits n * elemBits n + q.val % elemBits n < permBits n := by
    rw [mul_comm, Nat.div_add_mod]; exact q.isLt
  have hq : q = ⟨(⟨q.val / elemBits n, hi⟩ : Fin n).val * elemBits n +
      (⟨q.val % elemBits n, hk⟩ : Fin (elemBits n)).val, hlt⟩ :=
    Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod])
  conv_lhs => rw [hq]
  conv_rhs => rw [hq]
  rw [encodePerm_apply_block, encodeTuple_apply_block]

private def castCircuit {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : Cslib.Circuits.Circuit signature n₁ m₁) : Cslib.Circuits.Circuit signature n₂ m₂ :=
  hn ▸ hm ▸ C

private theorem castCircuit_size {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : Cslib.Circuits.Circuit signature n₁ m₁) :
    (castCircuit hn hm C).size = C.size := by
  rcases hn with rfl; rcases hm with rfl; rfl

private theorem castCircuit_eval {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : Cslib.Circuits.Circuit signature n₁ m₁) (F : List Bool → List Bool)
    (hsem : ∀ (x : Fin n₁ → Bool) (j : Fin m₁),
      C.eval interpretation x j = (F (List.ofFn x)).getD j.val false)
    (x : Fin n₂ → Bool) (j : Fin m₂) :
    (castCircuit hn hm C).eval interpretation x j = (F (List.ofFn x)).getD j.val false := by
  rcases hn with rfl; rcases hm with rfl; exact hsem x j

/-! ### Part 4: Lemma 3 (`lemma:subset_state`, `main.tex:652-659, 754-900`) -/

/-- **Lemma 3 (`lemma:subset_state`, `main.tex:652-659, 754-900`)**:
There exists a single polynomial `P : Polynomial ℕ` such that for every `n : ℕ` and every
permutation `g ∈ Sₙ`, there is a quantum circuit `Q` on `W ≤ P(n)` qubits with `Q.length ≤ P(n)`
gates of arity `≤ 3` and an output register `eOut : Fin (permBits n) ↪ Fin W` such that:
1. Starting from `|0^W⟩`, `Q` prepares the exact unentangled product state
   `|E_g⟩_{R₀} ⊗ |0⟩_{R₁} ⊗ |C_g⟩_{R₂} ⊗ |0⟩_{R₃,Scr}` (`main.tex:790-791`);
2. Tracing out all qubits outside `eOut` yields the exact pure-state reduced density matrix
   `|C_g⟩⟨C_g|` of `encodedConjClassState g` (`main.tex:657-659`). -/
theorem lemma_subset_state :
    ∃ P : Polynomial ℕ, ∀ (n : ℕ) (g : Equiv.Perm (Fin n)),
      ∃ (W : ℕ) (Q : Circuit W) (eOut : Fin (permBits n) ↪ Fin W),
        W ≤ P.eval n ∧
        Q.length ≤ P.eval n ∧
        (∀ gate ∈ Q, gate.arity ≤ 3) ∧
        (∀ z₁ z₂ : Fin (permBits n) → Bool,
          subsetStateReducedDensity eOut (Circuit.eval Q (ket fun _ => false)) z₁ z₂ =
            (encodedConjClassState g).ofLp z₁ * star ((encodedConjClassState g).ofLp z₂)) := by
  obtain ⟨C1, c1, d1, hsz1, hsem1⟩ := exists_polySize_circuitFamily
    computableInPolyTime_permBitsA computableInPolyTime_permBitsA
    computableInPolyTime_bitLehmerToPerm
  obtain ⟨C2, c2, d2, hsz2, hsem2⟩ := exists_polySize_circuitFamily
    computableInPolyTime_permBitsA computableInPolyTime_permBitsA
    computableInPolyTime_bitPermToLehmer
  obtain ⟨C3, c3, d3, hsz3, hsem3⟩ := exists_polySize_circuitFamily
    computableInPolyTime_permBitsA computableInPolyTime_permBitsA
    computableInPolyTime_bitPermConj
  obtain ⟨C4, c4, d4, hsz4, hsem4⟩ := exists_polySize_circuitFamily
    computableInPolyTime_permBitsA computableInPolyTime_permBitsA
    computableInPolyTime_bitCanonConj
  obtain ⟨C5, c5, d5, hsz5, hsem5⟩ := exists_polySize_circuitFamily
    computableInPolyTime_twoPermBitsA computableInPolyTime_permBitsA
    computableInPolyTime_bitInvMul
  obtain ⟨C6, c6, d6, hsz6, hsem6⟩ := exists_polySize_circuitFamily
    computableInPolyTime_twoPermBitsA computableInPolyTime_permBitsA
    computableInPolyTime_bitMul
  let D : ℕ := max 2 (max d1 (max d2 (max d3 (max d4 (max d5 d6)))))
  let cSum : ℕ := c1 + c2 + c3 + c4 + c5 + c6 + 1
  let K : ℕ := 50 * cSum * 3 ^ D + 20
  refine ⟨Polynomial.C K * (Polynomial.X + 1) ^ (2 * D), fun n g => ?_⟩
  let a : List ℕ := permList g
  have ha_len : a.length = n := permList_length g
  have ha_enc : (encList encUnary a).length + 1 ≤ 3 * (n + 1) ^ 2 := by
    have h := length_encList_permList g
    nlinarith
  let m : ℕ := permBits n
  have hm_eq : permBits a.length = m := by rw [ha_len]
  have h2m_eq : 2 * permBits a.length = 2 * m := by rw [hm_eq]
  -- Cast the 6 compiled circuits along `a.length = n` to exact widths `m` and `2 * m`.
  let ckt1 : Cslib.Circuits.Circuit signature m m := castCircuit hm_eq hm_eq (C1 a)
  let ckt2 : Cslib.Circuits.Circuit signature m m := castCircuit hm_eq hm_eq (C2 a)
  let ckt3 : Cslib.Circuits.Circuit signature m m := castCircuit hm_eq hm_eq (C3 a)
  let ckt4 : Cslib.Circuits.Circuit signature m m := castCircuit hm_eq hm_eq (C4 a)
  let ckt5 : Cslib.Circuits.Circuit signature (2 * m) m := castCircuit h2m_eq hm_eq (C5 a)
  let ckt6 : Cslib.Circuits.Circuit signature (2 * m) m := castCircuit h2m_eq hm_eq (C6 a)
  have hckt1_sz : ckt1.size = (C1 a).size := castCircuit_size hm_eq hm_eq (C1 a)
  have hckt2_sz : ckt2.size = (C2 a).size := castCircuit_size hm_eq hm_eq (C2 a)
  have hckt3_sz : ckt3.size = (C3 a).size := castCircuit_size hm_eq hm_eq (C3 a)
  have hckt4_sz : ckt4.size = (C4 a).size := castCircuit_size hm_eq hm_eq (C4 a)
  have hckt5_sz : ckt5.size = (C5 a).size := castCircuit_size h2m_eq hm_eq (C5 a)
  have hckt6_sz : ckt6.size = (C6 a).size := castCircuit_size h2m_eq hm_eq (C6 a)
  have hckt1_eval : ∀ x j, ckt1.eval interpretation x j =
      (bitLehmerToPerm (a, List.ofFn x)).getD j.val false :=
    castCircuit_eval hm_eq hm_eq (C1 a) (fun bs => bitLehmerToPerm (a, bs)) (hsem1 a)
  have hckt2_eval : ∀ x j, ckt2.eval interpretation x j =
      (bitPermToLehmer (a, List.ofFn x)).getD j.val false :=
    castCircuit_eval hm_eq hm_eq (C2 a) (fun bs => bitPermToLehmer (a, bs)) (hsem2 a)
  have hckt3_eval : ∀ x j, ckt3.eval interpretation x j =
      (bitPermConj (a, List.ofFn x)).getD j.val false :=
    castCircuit_eval hm_eq hm_eq (C3 a) (fun bs => bitPermConj (a, bs)) (hsem3 a)
  have hckt4_eval : ∀ x j, ckt4.eval interpretation x j =
      (bitCanonConj (a, List.ofFn x)).getD j.val false :=
    castCircuit_eval hm_eq hm_eq (C4 a) (fun bs => bitCanonConj (a, bs)) (hsem4 a)
  have hckt5_eval : ∀ x j, ckt5.eval interpretation x j =
      (bitInvMul (a, List.ofFn x)).getD j.val false :=
    castCircuit_eval h2m_eq hm_eq (C5 a) (fun bs => bitInvMul (a, bs)) (hsem5 a)
  have hckt6_eval : ∀ x j, ckt6.eval interpretation x j =
      (bitMul (a, List.ofFn x)).getD j.val false :=
    castCircuit_eval h2m_eq hm_eq (C6 a) (fun bs => bitMul (a, bs)) (hsem6 a)
  let S : ℕ := max (ckt1.size + 1) (max (ckt2.size + 1) (max (ckt3.size + 1)
    (max (ckt4.size + 1) (max (ckt5.size + 1) (ckt6.size + 1)))))
  let W : ℕ := 4 * m + S
  let e0 := regEmb m S 0 (by decide)
  let e1 := regEmb m S 1 (by decide)
  let e2 := regEmb m S 2 (by decide)
  let e3 := regEmb m S 3 (by decide)
  let e13 := pairRegEmb m S 1 3 (by decide) (by decide) (by decide)
  let e03 := pairRegEmb m S 0 3 (by decide) (by decide) (by decide)
  have hs1 : ckt1.size + 1 ≤ S := le_max_left ..
  have hs2 : ckt2.size + 1 ≤ S := le_trans (le_max_left ..) (le_max_right ..)
  have hs3 : ckt3.size + 1 ≤ S :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have hs4 : ckt4.size + 1 ≤ S :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..)
      (le_max_right ..)))
  have hs5 : ckt5.size + 1 ≤ S :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..)
      (le_trans (le_max_right ..) (le_max_right ..))))
  have hs6 : ckt6.size + 1 ≤ S :=
    le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_trans (le_max_right ..)
      (le_trans (le_max_right ..) (le_max_right ..))))
  let Q0 : Circuit W := Circuit.mapWires e0 (uniformLehmerCircuit n)
  let Q1 : Circuit W := embedBennett ckt1 e0 (scrEmb m S _ hs1) e1
    (regEmb_ne_scrEmb (r := 0) (by decide) hs1)
    (regEmb_ne_regEmb (r₁ := 0) (r₂ := 1) (by decide) (by decide) (by decide))
    (fun k j => (regEmb_ne_scrEmb (r := 1) (by decide) hs1 j k).symm)
  let Q2 : Circuit W := embedBennett ckt2 e1 (scrEmb m S _ hs2) e0
    (regEmb_ne_scrEmb (r := 1) (by decide) hs2)
    (regEmb_ne_regEmb (r₁ := 1) (r₂ := 0) (by decide) (by decide) (by decide))
    (fun k j => (regEmb_ne_scrEmb (r := 0) (by decide) hs2 j k).symm)
  let Q3 : Circuit W := embedBennett ckt3 e1 (scrEmb m S _ hs3) e2
    (regEmb_ne_scrEmb (r := 1) (by decide) hs3)
    (regEmb_ne_regEmb (r₁ := 1) (r₂ := 2) (by decide) (by decide) (by decide))
    (fun k j => (regEmb_ne_scrEmb (r := 2) (by decide) hs3 j k).symm)
  let Q4 : Circuit W := embedBennett ckt4 e2 (scrEmb m S _ hs4) e3
    (regEmb_ne_scrEmb (r := 2) (by decide) hs4)
    (regEmb_ne_regEmb (r₁ := 2) (r₂ := 3) (by decide) (by decide) (by decide))
    (fun k j => (regEmb_ne_scrEmb (r := 3) (by decide) hs4 j k).symm)
  let Q5 : Circuit W := embedBennett ckt5 e13 (scrEmb m S _ hs5) e0
    (pairRegEmb_ne_scrEmb (r₁ := 1) (r₂ := 3) (by decide) (by decide) (by decide) hs5)
    (pairRegEmb_ne_regEmb (r₁ := 1) (r₂ := 3) (r₃ := 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (fun k j => (regEmb_ne_scrEmb (r := 0) (by decide) hs5 j k).symm)
  let Q6 : Circuit W := embedBennett ckt6 e03 (scrEmb m S _ hs6) e1
    (pairRegEmb_ne_scrEmb (r₁ := 0) (r₂ := 3) (by decide) (by decide) (by decide) hs6)
    (pairRegEmb_ne_regEmb (r₁ := 0) (r₂ := 3) (r₃ := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (fun k j => (regEmb_ne_scrEmb (r := 1) (by decide) hs6 j k).symm)
  -- Order of `Circuit.eval (A ++ B) = Circuit.eval B (Circuit.eval A _)`:
  -- execute Q0, then Q1, Q2, Q3, Q4, Q5, Q6, Q4 (reusing Q4 for 𝒬⁻¹!).
  let Q : Circuit W := Q0 ++ Q1 ++ Q2 ++ Q3 ++ Q4 ++ Q5 ++ Q6 ++ Q4
  refine ⟨W, Q, e2, ?_, ?_, ?_, ?_⟩
  · -- Polynomial width bound `W ≤ P.eval n`.
    have hpow_le : ∀ {c d : ℕ}, c ≤ cSum → d ≤ D →
        c * ((encList encUnary a).length + 1) ^ d ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) := by
      intro c d hc hd
      have h1 : ((encList encUnary a).length + 1) ^ d ≤ (3 * (n + 1) ^ 2) ^ D :=
        le_trans (Nat.pow_le_pow_left ha_enc d)
          (Nat.pow_le_pow_right (by positivity) hd)
      rw [mul_pow, ← pow_mul] at h1
      calc c * ((encList encUnary a).length + 1) ^ d
          ≤ cSum * (3 ^ D * (n + 1) ^ (2 * D)) := Nat.mul_le_mul hc h1
        _ = cSum * 3 ^ D * (n + 1) ^ (2 * D) := by ring
    have hB1 : ckt1.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt1_sz ▸ le_trans (hsz1 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_max_right ..)))
    have hB2 : ckt2.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt2_sz ▸ le_trans (hsz2 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))))
    have hB3 : ckt3.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt3_sz ▸ le_trans (hsz3 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_max_right ..)))))
    have hB4 : ckt4.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt4_sz ▸ le_trans (hsz4 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))))))
    have hB5 : ckt5.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt5_sz ▸ le_trans (hsz5 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_trans (le_max_right ..)
            (le_trans (le_max_right ..) (le_max_right ..)))))))
    have hB6 : ckt6.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt6_sz ▸ le_trans (hsz6 a) (hpow_le (by omega)
        (le_trans (le_max_right ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_trans (le_max_right ..)
            (le_trans (le_max_right ..) (le_max_right ..)))))))
    have hS : S ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) + 1 := by
      dsimp only [S]; omega
    have hm_le : m ≤ (n + 1) ^ (2 * D) := by
      have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (2 * D) :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (by have : 2 ≤ D := le_max_left ..; omega)
      have h1 : m ≤ n * (n + 1) := permBits_le n
      have h12 : n * (n + 1) ≤ (n + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right (n + 1) (Nat.le_succ n)
      exact le_trans h1 (le_trans h12 h2)
    have hpow_pos : 1 ≤ (n + 1) ^ (2 * D) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have hK_mul : K * (n + 1) ^ (2 * D) =
        50 * (cSum * 3 ^ D * (n + 1) ^ (2 * D)) + 20 * (n + 1) ^ (2 * D) := by
      dsimp only [K]; ring
    rw [hK_mul]
    dsimp only [W]
    omega
  · -- Polynomial gate-count bound `Q.length ≤ P.eval n`.
    have hpow_le : ∀ {c d : ℕ}, c ≤ cSum → d ≤ D →
        c * ((encList encUnary a).length + 1) ^ d ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) := by
      intro c d hc hd
      have h1 : ((encList encUnary a).length + 1) ^ d ≤ (3 * (n + 1) ^ 2) ^ D :=
        le_trans (Nat.pow_le_pow_left ha_enc d)
          (Nat.pow_le_pow_right (by positivity) hd)
      rw [mul_pow, ← pow_mul] at h1
      calc c * ((encList encUnary a).length + 1) ^ d
          ≤ cSum * (3 ^ D * (n + 1) ^ (2 * D)) := Nat.mul_le_mul hc h1
        _ = cSum * 3 ^ D * (n + 1) ^ (2 * D) := by ring
    have hB1 : ckt1.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt1_sz ▸ le_trans (hsz1 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_max_right ..)))
    have hB2 : ckt2.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt2_sz ▸ le_trans (hsz2 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))))
    have hB3 : ckt3.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt3_sz ▸ le_trans (hsz3 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_max_right ..)))))
    have hB4 : ckt4.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt4_sz ▸ le_trans (hsz4 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))))))
    have hB5 : ckt5.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt5_sz ▸ le_trans (hsz5 a) (hpow_le (by omega)
        (le_trans (le_max_left ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_trans (le_max_right ..)
            (le_trans (le_max_right ..) (le_max_right ..)))))))
    have hB6 : ckt6.size ≤ cSum * 3 ^ D * (n + 1) ^ (2 * D) :=
      hckt6_sz ▸ le_trans (hsz6 a) (hpow_le (by omega)
        (le_trans (le_max_right ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_trans (le_max_right ..)
            (le_trans (le_max_right ..) (le_max_right ..)))))))
    have hL0 : Q0.length ≤ 2 * m := by
      simp only [Q0, Circuit.mapWires, List.length_map]
      exact uniformLehmerCircuit_length_le n
    have hL1 : Q1.length ≤ 6 * ckt1.size + m :=
      embedBennett_length_le ckt1 e0 (scrEmb m S _ hs1) e1 _ _ _
    have hL2 : Q2.length ≤ 6 * ckt2.size + m :=
      embedBennett_length_le ckt2 e1 (scrEmb m S _ hs2) e0 _ _ _
    have hL3 : Q3.length ≤ 6 * ckt3.size + m :=
      embedBennett_length_le ckt3 e1 (scrEmb m S _ hs3) e2 _ _ _
    have hL4 : Q4.length ≤ 6 * ckt4.size + m :=
      embedBennett_length_le ckt4 e2 (scrEmb m S _ hs4) e3 _ _ _
    have hL5 : Q5.length ≤ 6 * ckt5.size + m :=
      embedBennett_length_le ckt5 e13 (scrEmb m S _ hs5) e0 _ _ _
    have hL6 : Q6.length ≤ 6 * ckt6.size + m :=
      embedBennett_length_le ckt6 e03 (scrEmb m S _ hs6) e1 _ _ _
    have hm_le : m ≤ (n + 1) ^ (2 * D) := by
      have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (2 * D) :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (by have : 2 ≤ D := le_max_left ..; omega)
      have h1 : m ≤ n * (n + 1) := permBits_le n
      have h12 : n * (n + 1) ≤ (n + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right (n + 1) (Nat.le_succ n)
      exact le_trans h1 (le_trans h12 h2)
    simp only [Q, List.length_append, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have hK_mul : K * (n + 1) ^ (2 * D) =
        50 * (cSum * 3 ^ D * (n + 1) ^ (2 * D)) + 20 * (n + 1) ^ (2 * D) := by
      dsimp only [K]; ring
    rw [hK_mul]
    omega
  · -- Gate arity bound `≤ 3`.
    intro gate hgate
    simp only [Q, List.mem_append] at hgate
    rcases hgate with ((((((hg0 | hg1) | hg2) | hg3) | hg4) | hg5) | hg6) | hg7
    · rcases List.mem_map.mp hg0 with ⟨g', hg', rfl⟩
      exact le_trans (uniformLehmerCircuit_arity_le n g' hg') (by decide)
    · exact embedBennett_arity_le _ _ _ _ _ _ _ gate hg1
    · exact embedBennett_arity_le _ _ _ _ _ _ _ gate hg2
    · exact embedBennett_arity_le _ _ _ _ _ _ _ gate hg3
    · exact embedBennett_arity_le _ _ _ _ _ _ _ gate hg4
    · exact embedBennett_arity_le _ _ _ _ _ _ _ gate hg5
    · exact embedBennett_arity_le _ _ _ _ _ _ _ gate hg6
    · exact embedBennett_arity_le _ _ _ _ _ _ _ gate hg7
  · -- Exact 7-stage circuit evaluation & reduced density matrix on register `e2`.
    let z0 : Fin m → Bool := fun _ => false
    -- Stage 1: prepare uniform superposition over Lehmer codes in register `R₀`.
    have hStage0 : Circuit.eval Q0 (ket fun _ => false) =
        ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)⁻¹ •
          ∑ c ∈ lehmerCodes n, ket (state5 (S := S) (encodeTuple n c) z0 z0 z0) := by
      rw [← state5_zero (m := m) (S := S)]
      change Circuit.eval (Circuit.mapWires e0 (uniformLehmerCircuit n))
        (ket (state5 (S := S) z0 z0 z0 z0)) = _
      rw [eval_mapWires_ket, state5_comp_reg0, uniformLehmerCircuit_run n]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      simp_rw [mul_smul, ← Finset.smul_sum]
      congr 1
      have hket_val : ∀ (c : Fin n → ℕ) (z : Fin m → Bool),
          (ket (encodeTuple n c)).ofLp z = if z = encodeTuple n c then (1 : ℂ) else 0 :=
        fun c z => by simp [ket, EuclideanSpace.single, PiLp.single_apply]
      simp_rw [hket_val, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (encodeTuple n c)]
      · simp only [↓reduceIte, one_smul]
        rw [show e0 = regEmb m S 0 (by decide) from rfl, glue_reg0_state5]
      · intro z _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    -- Stages 2–7 on each basis term `c ∈ lehmerCodes n`.
    have hStages : ∀ (c : Fin n → ℕ) (hc : c ∈ lehmerCodes n),
        Circuit.eval (Q1 ++ Q2 ++ Q3 ++ Q4 ++ Q5 ++ Q6 ++ Q4)
          (ket (state5 (S := S) (encodeTuple n c) z0 z0 z0)) =
        let e := lehmerToPerm c hc
        let h := e * g * e⁻¹
        let f := canonicalConjugator g h
        let b := f⁻¹ * e
        ket (state5 (S := S) (encodePerm b) z0 (encodePerm h) z0) := by
      intro c hc
      let e := lehmerToPerm c hc
      let h := e * g * e⁻¹
      have hgh : IsConj g h := isConj_iff.mpr ⟨e, rfl⟩
      let f := canonicalConjugator g h
      let b := f⁻¹ * e
      have hc_lt : ∀ i : Fin n, c i < 2 ^ elemBits n := fun i =>
        lt_trans (Nat.lt_of_lt_of_le (mem_lehmerCodes_iff.mp hc i) (Nat.sub_le n i.val))
          (lt_two_pow_elemBits n)
      have hperm_lt : ∀ (p : Equiv.Perm (Fin n)) (i : Fin n), (p i).val < 2 ^ elemBits n :=
        fun p i => lt_trans (p i).isLt (lt_two_pow_elemBits n)
      -- Evaluate each compiled circuit on its exact input register.
      have hev1 : ckt1.eval interpretation (encodeTuple n c) = encodePerm e := by
        funext j
        rw [hckt1_eval]
        simp only [bitLehmerToPerm, ha_len, decodeTupleList_encodeTuple n c hc_lt,
          ← permList_lehmerToPerm c hc, permList_eq_ofFn, encodeTupleList_ofFn, ofFn_getD_eq,
          encodePerm_eq_encodeTuple]
        rfl
      have hev2 : ckt2.eval interpretation (encodePerm e) = encodeTuple n c := by
        funext j
        rw [hckt2_eval]
        simp only [bitPermToLehmer, ha_len, encodePerm_eq_encodeTuple,
          decodeTupleList_encodeTuple n _ (hperm_lt e), ← permList_eq_ofFn e]
        rw [permToLehmerList_lehmerToPerm c hc, encodeTupleList_ofFn, ofFn_getD_eq]
      have hev3 : ckt3.eval interpretation (encodePerm e) = encodePerm h := by
        funext j
        rw [hckt3_eval]
        simp only [bitPermConj, ha_len, encodePerm_eq_encodeTuple,
          decodeTupleList_encodeTuple n _ (hperm_lt e), ← permList_eq_ofFn e]
        change (encodeTupleList n (permConjList n (permList g) (permList e))).getD j.val false = _
        rw [permConjList_permList, permList_eq_ofFn, encodeTupleList_ofFn, ofFn_getD_eq]
      have hev4 : ckt4.eval interpretation (encodePerm h) = encodePerm f := by
        funext j
        rw [hckt4_eval]
        simp only [bitCanonConj, ha_len, encodePerm_eq_encodeTuple,
          decodeTupleList_encodeTuple n _ (hperm_lt h), ← permList_eq_ofFn h]
        change (encodeTupleList n (canonConjList n (permList g) (permList h))).getD j.val false = _
        rw [← permList_canonicalConjugator hgh, permList_eq_ofFn, encodeTupleList_ofFn,
          ofFn_getD_eq]
      have hev5 : ckt5.eval interpretation
          (state5 (S := S) z0 (encodePerm e) (encodePerm h) (encodePerm f) ∘ e13) =
          encodePerm b := by
        funext j
        rw [hckt5_eval]
        simp only [bitInvMul, ha_len]
        rw [show e13 = pairRegEmb m S 1 3 (by decide) (by decide) (by decide) from rfl,
          ofFn_comp_pairRegEmb, state5_comp_reg1, state5_comp_reg3,
          List.take_left' (List.length_ofFn (f := encodePerm e)),
          List.drop_left' (List.length_ofFn (f := encodePerm e))]
        simp only [encodePerm_eq_encodeTuple, decodeTupleList_encodeTuple n _ (hperm_lt e),
          decodeTupleList_encodeTuple n _ (hperm_lt f), ← permList_eq_ofFn e,
          ← permList_eq_ofFn f]
        rw [permInvList_permList, permMulList_permList, permList_eq_ofFn, encodeTupleList_ofFn,
          ofFn_getD_eq]
      have hev6 : ckt6.eval interpretation
          (state5 (S := S) (encodePerm b) (encodePerm e) (encodePerm h) (encodePerm f) ∘ e03) =
          encodePerm e := by
        funext j
        rw [hckt6_eval]
        simp only [bitMul, ha_len]
        rw [show e03 = pairRegEmb m S 0 3 (by decide) (by decide) (by decide) from rfl,
          ofFn_comp_pairRegEmb, state5_comp_reg0, state5_comp_reg3,
          List.take_left' (List.length_ofFn (f := encodePerm b)),
          List.drop_left' (List.length_ofFn (f := encodePerm b))]
        simp only [encodePerm_eq_encodeTuple, decodeTupleList_encodeTuple n _ (hperm_lt b),
          decodeTupleList_encodeTuple n _ (hperm_lt f), ← permList_eq_ofFn b,
          ← permList_eq_ofFn f]
        rw [permMulList_permList, show f * b = e by simp [b], permList_eq_ofFn,
          encodeTupleList_ofFn, ofFn_getD_eq]
      have hfxor : ∀ v : Fin m → Bool, (fun j => z0 j ^^ v j) = v := fun v => by
        funext j; simp [z0]
      have hsxor : ∀ v : Fin m → Bool, (fun j => v j ^^ v j) = z0 := fun v => by
        funext j; simp [z0]
      simp only [Circuit.eval_append]
      rw [embedBennett_eval_ket _ _ _ _ _ _ _ _ (fun j => state5_apply_scr hs1 _ _ _ _ j),
        state5_comp_reg0, hev1, xorOn_reg1_state5, hfxor]
      rw [embedBennett_eval_ket _ _ _ _ _ _ _ _ (fun j => state5_apply_scr hs2 _ _ _ _ j),
        state5_comp_reg1, hev2, xorOn_reg0_state5, hsxor]
      rw [embedBennett_eval_ket _ _ _ _ _ _ _ _ (fun j => state5_apply_scr hs3 _ _ _ _ j),
        state5_comp_reg1, hev3, xorOn_reg2_state5, hfxor]
      rw [embedBennett_eval_ket _ _ _ _ _ _ _ _ (fun j => state5_apply_scr hs4 _ _ _ _ j),
        state5_comp_reg2, hev4, xorOn_reg3_state5, hfxor]
      rw [embedBennett_eval_ket _ _ _ _ _ _ _ _ (fun j => state5_apply_scr hs5 _ _ _ _ j),
        hev5, xorOn_reg0_state5, hfxor]
      rw [embedBennett_eval_ket _ _ _ _ _ _ _ _ (fun j => state5_apply_scr hs6 _ _ _ _ j),
        hev6, xorOn_reg1_state5, hsxor]
      rw [embedBennett_eval_ket _ _ _ _ _ _ _ _ (fun j => state5_apply_scr hs4 _ _ _ _ j),
        state5_comp_reg2, hev4, xorOn_reg3_state5, hsxor]
    -- Combine Stage 1 and Stages 2–7 and apply orbit–stabilizer decomposition.
    have hFull : Circuit.eval Q (ket fun _ => false) =
        ((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
          ((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
          ∑ h ∈ conjClassFinset g, ∑ b ∈ centralizerFinset g,
            ket (state5 (S := S) (encodePerm b) z0 (encodePerm h) z0) := by
      have hQ_assoc : Q = Q0 ++ (Q1 ++ Q2 ++ Q3 ++ Q4 ++ Q5 ++ Q6 ++ Q4) := by
        simp [Q, List.append_assoc]
      rw [hQ_assoc, Circuit.eval_append, hStage0, map_smul, map_sum]
      have hsum_lehmer :
          (∑ c ∈ lehmerCodes n,
            Circuit.eval (Q1 ++ Q2 ++ Q3 ++ Q4 ++ Q5 ++ Q6 ++ Q4)
              (ket (state5 (S := S) (encodeTuple n c) z0 z0 z0))) =
          ∑ e : Equiv.Perm (Fin n),
            ket (state5 (S := S) (encodePerm ((canonicalConjugator g (e * g * e⁻¹))⁻¹ * e))
              z0 (encodePerm (e * g * e⁻¹)) z0) := by
        rw [← Finset.sum_coe_sort (lehmerCodes n)]
        have hstep :
            (∑ c : lehmerCodes n,
              Circuit.eval (Q1 ++ Q2 ++ Q3 ++ Q4 ++ Q5 ++ Q6 ++ Q4)
                (ket (state5 (S := S) (encodeTuple n c.1) z0 z0 z0))) =
            ∑ c : lehmerCodes n,
              ket (state5 (S := S)
                (encodePerm ((canonicalConjugator g
                  (lehmerToPerm c.1 c.2 * g * (lehmerToPerm c.1 c.2)⁻¹))⁻¹ *
                  lehmerToPerm c.1 c.2))
                z0 (encodePerm (lehmerToPerm c.1 c.2 * g * (lehmerToPerm c.1 c.2)⁻¹)) z0) :=
          Finset.sum_congr rfl fun c _ => hStages c.1 c.2
        rw [hstep]
        exact Fintype.sum_equiv (lehmerEquivPerm n) _ _ fun c => by
          rw [lehmerEquivPerm_apply c.1 c.2]
      rw [hsum_lehmer, orbitStabilizer_sum_eq g]
      have hinner :
          (∑ h ∈ conjClassFinset g, ∑ b ∈ centralizerFinset g,
            ket (state5 (S := S)
              (encodePerm ((canonicalConjugator g
                ((canonicalConjugator g h * b) * g * (canonicalConjugator g h * b)⁻¹))⁻¹ *
                (canonicalConjugator g h * b)))
              z0 (encodePerm ((canonicalConjugator g h * b) * g * (canonicalConjugator g h * b)⁻¹))
              z0)) =
          ∑ h ∈ conjClassFinset g, ∑ b ∈ centralizerFinset g,
            ket (state5 (S := S) (encodePerm b) z0 (encodePerm h) z0) := by
        refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun b hb => ?_
        have hconj : IsConj g h := mem_conjClassFinset.mp hh
        have hcomm : g * b = b * g := mem_centralizerFinset.mp hb
        have hEq : (canonicalConjugator g h * b) * g * (canonicalConjugator g h * b)⁻¹ = h := by
          calc (canonicalConjugator g h * b) * g * (canonicalConjugator g h * b)⁻¹
              = canonicalConjugator g h * (b * g) * b⁻¹ * (canonicalConjugator g h)⁻¹ := by group
            _ = canonicalConjugator g h * (g * b) * b⁻¹ * (canonicalConjugator g h)⁻¹ := by
              rw [hcomm]
            _ = canonicalConjugator g h * g * (canonicalConjugator g h)⁻¹ := by group
            _ = h := canonicalConjugator_conj hconj
        rw [hEq]
        have hbEq : (canonicalConjugator g h)⁻¹ * (canonicalConjugator g h * b) = b := by group
        rw [hbEq]
      rw [hinner, smul_smul]
      congr 1
      have hfact : n.factorial = (conjClassFinset g).card * (centralizerFinset g).card := by
        rw [card_centralizerFinset, card_conjClassFinset_mul_centralizerSize]
      have hsqrt : Real.sqrt (n.factorial : ℝ) =
          Real.sqrt ((conjClassFinset g).card : ℝ) *
            Real.sqrt ((centralizerFinset g).card : ℝ) := by
        rw [hfact, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      rw [hsqrt, Complex.ofReal_mul, mul_inv]
    -- Compute the reduced density matrix by tracing out all qubits outside `e2`.
    intro z₁ z₂
    unfold subsetStateReducedDensity
    rw [hFull]
    have hcoeff : ∀ (X : Fin W → Bool),
        (((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
          ((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
          ∑ h ∈ conjClassFinset g, ∑ b ∈ centralizerFinset g,
            ket (state5 (S := S) (encodePerm b) z0 (encodePerm h) z0)).ofLp X =
        (encodedConjClassState g).ofLp (X ∘ e2) *
          (encodedCentralizerState g).ofLp (X ∘ e0) *
          if X = state5 (S := S) (X ∘ e0) z0 (X ∘ e2) z0 then 1 else 0 := by
      intro X
      classical
      simp only [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
        ket, EuclideanSpace.single, PiLp.single_apply, encodedConjClassState_apply,
        encodedCentralizerState_apply]
      by_cases hform : X = state5 (S := S) (X ∘ e0) z0 (X ∘ e2) z0
      · rw [ite_eq_left hform, mul_one]
        by_cases hh : ∃ h ∈ conjClassFinset g, encodePerm h = X ∘ e2
        · by_cases hb : ∃ b ∈ centralizerFinset g, encodePerm b = X ∘ e0
          · rw [ite_eq_left hh, ite_eq_left hb]
            rcases hh with ⟨h₀, hh₀, hh₀_eq⟩
            rcases hb with ⟨b₀, hb₀, hb₀_eq⟩
            rw [Finset.sum_eq_single h₀]
            · rw [Finset.sum_eq_single b₀]
              · have hX : state5 (S := S) (encodePerm b₀) z0 (encodePerm h₀) z0 = X := by
                  rw [hb₀_eq, hh₀_eq]; exact hform.symm
                simp [hX]
              · intro b _ hne
                have hne' : X ≠ state5 (S := S) (encodePerm b) z0 (encodePerm h₀) z0 := by
                  intro hEq
                  rw [hform, state5_eq_iff] at hEq
                  exact hne (encodePerm_injective n (hEq.1.symm.trans hb₀_eq.symm))
                simp [hne']
              · intro hnot; exact absurd hb₀ hnot
            · intro h _ hne
              refine Finset.sum_eq_zero fun b _ => ?_
              have hne' : X ≠ state5 (S := S) (encodePerm b) z0 (encodePerm h) z0 := by
                intro hEq
                rw [hform, state5_eq_iff] at hEq
                exact hne (encodePerm_injective n (hEq.2.2.1.symm.trans hh₀_eq.symm))
              simp [hne']
            · intro hnot; exact absurd hh₀ hnot
          · rw [ite_eq_left hh, ite_eq_right hb, mul_zero]
            have hzero : ∀ h ∈ conjClassFinset g, ∀ b ∈ centralizerFinset g,
                X ≠ state5 (S := S) (encodePerm b) z0 (encodePerm h) z0 := by
              intro h _ b hb_mem hEq
              rw [hform, state5_eq_iff] at hEq
              exact hb ⟨b, hb_mem, hEq.1.symm⟩
            rw [Finset.sum_eq_zero fun h hh' => Finset.sum_eq_zero fun b hb' => by
              simp [hzero h hh' b hb']]
            simp
        · rw [ite_eq_right hh, zero_mul]
          have hzero : ∀ h ∈ conjClassFinset g, ∀ b ∈ centralizerFinset g,
              X ≠ state5 (S := S) (encodePerm b) z0 (encodePerm h) z0 := by
            intro h hh_mem b _ hEq
            rw [hform, state5_eq_iff] at hEq
            exact hh ⟨h, hh_mem, hEq.2.2.1.symm⟩
          rw [Finset.sum_eq_zero fun h hh' => Finset.sum_eq_zero fun b hb' => by
            simp [hzero h hh' b hb']]
          simp
      · rw [ite_eq_right hform, mul_zero]
        have hzero : ∀ h ∈ conjClassFinset g, ∀ b ∈ centralizerFinset g,
            X ≠ state5 (S := S) (encodePerm b) z0 (encodePerm h) z0 := by
          intro h _ b _ hEq
          apply hform
          have he0 : X ∘ e0 = encodePerm b := by rw [hEq]; exact state5_comp_reg0 ..
          have he2 : X ∘ e2 = encodePerm h := by rw [hEq]; exact state5_comp_reg2 ..
          rw [he0, he2]; exact hEq
        rw [Finset.sum_eq_zero fun h hh' => Finset.sum_eq_zero fun b hb' => by
          simp [hzero h hh' b hb']]
        simp
    have hcomb_e2 : ∀ (z : Fin m → Bool) (env : {q : Fin W // q ∉ Set.range e2} → Bool),
        combineRegister e2 z env ∘ e2 = z := by
      intro z env; funext j
      classical
      simp only [Function.comp_apply, combineRegister]
      have hex : ∃ j', e2 j' = e2 j := ⟨j, rfl⟩
      rw [dite_eq_left hex, e2.injective hex.choose_spec]
    have hcomb_ne : ∀ (z₁' z₂' : Fin m → Bool) (env : {q : Fin W // q ∉ Set.range e2} → Bool)
        (q : Fin W) (hq : q ∉ Set.range e2),
        combineRegister e2 z₁' env q = env ⟨q, hq⟩ := by
      intro z₁' _ env q hq
      classical
      have hnot : ¬ ∃ j : Fin m, e2 j = q := fun ⟨j, hj⟩ => hq ⟨j, hj⟩
      simp only [combineRegister, dite_eq_right hnot]
    have hcomb_e0 : ∀ (z : Fin m → Bool) (env : {q : Fin W // q ∉ Set.range e2} → Bool),
        combineRegister e2 z env ∘ e0 =
          fun j => env ⟨e0 j, by
            rintro ⟨k, hk⟩; exact regEmb_ne_regEmb (by decide) (by decide) (by decide) k j hk⟩ := by
      intro z env; funext j
      exact hcomb_ne z z env (e0 j) (by
        rintro ⟨k, hk⟩; exact regEmb_ne_regEmb (by decide) (by decide) (by decide) k j hk)
    let envOf (r0 : Fin m → Bool) : {q : Fin W // q ∉ Set.range e2} → Bool :=
      fun q => state5 (S := S) r0 z0 z0 z0 q.1
    have hcomb_eq_state5 : ∀ (z : Fin m → Bool) (env : {q : Fin W // q ∉ Set.range e2} → Bool),
        combineRegister e2 z env = state5 (S := S) (combineRegister e2 z env ∘ e0) z0 z z0 ↔
          env = envOf (combineRegister e2 z env ∘ e0) := by
      intro z env
      constructor
      · intro h
        funext ⟨q, hq⟩
        have hq' := congrFun h q
        rw [hcomb_ne z z env q hq] at hq'
        rw [hq']
        simp only [envOf, state5]
        by_cases h0 : q.val < m
        · rw [dite_eq_left h0, dite_eq_left h0]
        · by_cases h1 : q.val < 2 * m
          · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_left h1]
          · have h2 : ¬ q.val < 3 * m := by
              intro hlt
              apply hq
              refine ⟨⟨q.val - 2 * m, by omega⟩, Fin.ext ?_⟩
              dsimp only [e2]; rw [regEmb_val]; dsimp only; omega
            rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
              dite_eq_right h2, dite_eq_right h2]
      · intro henv
        funext q
        by_cases hq : q ∈ Set.range e2
        · rcases hq with ⟨j, rfl⟩
          have h1 := congrFun (hcomb_e2 z env) j
          have h2 := congrFun (state5_comp_reg2 (S := S) (combineRegister e2 z env ∘ e0) z0 z z0) j
          simpa [Function.comp_apply] using h1.trans h2.symm
        · conv_lhs => rw [hcomb_ne z z env q hq, henv]
          simp only [envOf, state5]
          by_cases h0 : q.val < m
          · rw [dite_eq_left h0, dite_eq_left h0]
          · by_cases h1 : q.val < 2 * m
            · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_left h1]
            · have h2 : ¬ q.val < 3 * m := by
                intro hlt
                apply hq
                refine ⟨⟨q.val - 2 * m, by omega⟩, Fin.ext ?_⟩
                dsimp only [e2]; rw [regEmb_val]; dsimp only; omega
              rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1,
                dite_eq_right h2, dite_eq_right h2]
    -- Factor out `(encodedConjClassState g).ofLp z₁ * star ((encodedConjClassState g).ofLp z₂)`.
    let r0Of (env : {q : Fin W // q ∉ Set.range e2} → Bool) : Fin m → Bool :=
      fun j => env ⟨e0 j, by
        rintro ⟨k, hk⟩; exact regEmb_ne_regEmb (by decide) (by decide) (by decide) k j hk⟩
    have hsum_factor :
        (∑ env : {q : Fin W // q ∉ Set.range e2} → Bool,
          (((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
            ((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
            ∑ h ∈ conjClassFinset g, ∑ b ∈ centralizerFinset g,
              ket (state5 (S := S) (encodePerm b) z0 (encodePerm h) z0)).ofLp
              (combineRegister e2 z₁ env) *
          star ((((Real.sqrt ((conjClassFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
            ((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ •
            ∑ h ∈ conjClassFinset g, ∑ b ∈ centralizerFinset g,
              ket (state5 (S := S) (encodePerm b) z0 (encodePerm h) z0)).ofLp
              (combineRegister e2 z₂ env))) =
        (encodedConjClassState g).ofLp z₁ * star ((encodedConjClassState g).ofLp z₂) *
          ∑ env : {q : Fin W // q ∉ Set.range e2} → Bool,
            if env = envOf (r0Of env) then
              (encodedCentralizerState g).ofLp (r0Of env) *
                star ((encodedCentralizerState g).ofLp (r0Of env))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun env _ => ?_
      rw [hcoeff (combineRegister e2 z₁ env), hcoeff (combineRegister e2 z₂ env)]
      simp only [hcomb_e2]
      have hiff1 :
          combineRegister e2 z₁ env = state5 (S := S) (combineRegister e2 z₁ env ∘ e0) z0 z₁ z0 ↔
            env = envOf (r0Of env) := by
        rw [hcomb_eq_state5 z₁ env, hcomb_e0 z₁ env]
      have hiff2 :
          combineRegister e2 z₂ env = state5 (S := S) (combineRegister e2 z₂ env ∘ e0) z0 z₂ z0 ↔
            env = envOf (r0Of env) := by
        rw [hcomb_eq_state5 z₂ env, hcomb_e0 z₂ env]
      by_cases hgood : env = envOf (r0Of env)
      · rw [ite_eq_left (hiff1.mpr hgood), ite_eq_left (hiff2.mpr hgood), ite_eq_left hgood,
          hcomb_e0 z₁ env, hcomb_e0 z₂ env]
        simp only [r0Of, mul_one, star_mul']
        ring
      · rw [ite_eq_right (mt hiff1.mp hgood), ite_eq_right hgood, mul_zero, zero_mul, mul_zero]
    rw [hsum_factor]
    -- The remaining environment sum is `‖encodedCentralizerState g‖² = 1`.
    have hnorm_E :
        (∑ env : {q : Fin W // q ∉ Set.range e2} → Bool,
          if env = envOf (r0Of env) then
            (encodedCentralizerState g).ofLp (r0Of env) *
              star ((encodedCentralizerState g).ofLp (r0Of env))
          else 0) = 1 := by
      have hbij :
          (∑ env : {q : Fin W // q ∉ Set.range e2} → Bool,
            if env = envOf (r0Of env) then
              (encodedCentralizerState g).ofLp (r0Of env) *
                star ((encodedCentralizerState g).ofLp (r0Of env))
            else 0) =
          ∑ r0 : Fin m → Bool,
            (encodedCentralizerState g).ofLp r0 * star ((encodedCentralizerState g).ofLp r0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' r0Of envOf ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r0 _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hr : r0Of (envOf r0) = r0 := by
            funext j
            exact congrFun (state5_comp_reg0 (S := S) r0 z0 z0 z0) j
          rw [hr]
        · intro env henv
          exact (Finset.mem_filter.mp henv).2.symm
        · intro r0 _
          funext j
          exact congrFun (state5_comp_reg0 (S := S) r0 z0 z0 z0) j
        · intro _ _; rfl
      rw [hbij]
      have hcard_pos : 0 < (centralizerFinset g).card :=
        Finset.card_pos.mpr ⟨1, mem_centralizerFinset.mpr (by simp)⟩
      have hsum_E :
          (∑ r0 : Fin m → Bool,
            (encodedCentralizerState g).ofLp r0 * star ((encodedCentralizerState g).ofLp r0)) =
          ∑ b ∈ centralizerFinset g,
            (((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ *
              star (((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹)) := by
        classical
        have hsupp :
            (∑ r0 : Fin m → Bool,
              (encodedCentralizerState g).ofLp r0 * star ((encodedCentralizerState g).ofLp r0)) =
            ∑ r0 ∈ (centralizerFinset g).image encodePerm,
              (encodedCentralizerState g).ofLp r0 * star ((encodedCentralizerState g).ofLp r0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r0 _ hr0 => ?_
          rw [encodedCentralizerState_apply g r0, ite_eq_right]
          · simp
          · rintro ⟨b, hb, rfl⟩; exact hr0 (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
        rw [hsupp, Finset.sum_image (fun b₁ _ b₂ _ heq => encodePerm_injective n heq)]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [encodedCentralizerState_apply g (encodePerm b), ite_eq_left ⟨b, hb, rfl⟩]
      rw [hsum_E, Finset.sum_const, nsmul_eq_mul]
      have hstar : star (((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹) =
          ((Real.sqrt ((centralizerFinset g).card : ℝ) : ℝ) : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [hstar, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')]
    rw [hnorm_E, mul_one]

end Papers.arxiv_2501_12579
