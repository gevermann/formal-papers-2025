module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Jens Eisert, Anna Pappa,
   "Unifying communication paradigms in measurement-based delegated quantum computing",
   arXiv:2506.21988, https://arxiv.org/abs/2506.21988, DOI: https://doi.org/10.1145/3800578.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21988.AbstractCrypto
public import Papers.arxiv_2506_21988.GraphStates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verification by Stabilizer Testing in `PS` and `RM` (Section 3.1 & Appendix B)

This module formalizes the general stabilizer-testing paradigm translation of Wiesner, Eisert,
and Pappa (`arXiv:2506.21988`, Section 3.1 `main.tex:358-518` and Appendix B `main.tex:763-788`):

1. **Outcome-distribution equivalence (`main.tex:377-496`)**: exact pointwise equality
   `stabPSOutcomeProb G σ r = stabRMOutcomeProb G σ r` for every graph `G`, Pauli string `σ`,
   and outcome vector `r : stabSupp σ → Bool`, yielding probability-`1` honest acceptance and
   probability-`0` rejection for every `+1`-stabilizer of `|G⟩`.
2. **EPR partial trace & Simulator 3 (`sim:S`, `main.tex:763-787`)**: exact EPR partial trace
   identities for all four single-qubit Paulis `{I, X, Y, Z}`, the Formalization Note
   counterexample to literal eq. (783), and the exact `ε = 0` composable reduction
   `π_C^{g, PS} QC = π_C^{g, RM'} QC σ_S = π_C^{g, RM} QC (σ'_S ∘ σ_S)` for arbitrary adaptive
   dishonest server instruments and every graph-state stabilizer (via even `Y`-parity).

Protocol 2 (`proto:StabPS`, two-colorable `[HM15]` verification in `PS`) is formalized in
`TwoColorableVerification.lean`.

## Main definitions

* `Papers.arxiv_2506_21988.stabSupp`, `stabNonSupp`, `stabZSupp`, `stabZeta`, `stabEtaProj`:
  support partition `V_g`, `\overline{V}_g`, `V_Z`, indicator `ζ`, and projected states `|η_n⟩`.
* `Papers.arxiv_2506_21988.stabRMOutcomeProb`, `stabPSOutcomeProb`: honest outcome distributions
  in `RM` and `PS`.
* `Papers.arxiv_2506_21988.stabPSJointState`, `stabRMPrimeSimJointState`,
  `stabRMSimPrimeJointState`: joint `(client_accept, server_view)` states under arbitrary adaptive
  server instruments for `π_C^{g, PS}`, `π_C^{g, RM'} ∘ σ_S`, and `π_C^{g, RM} ∘ (σ'_S ∘ σ_S)`.

## Main results

* `Papers.arxiv_2506_21988.stabRM_even_sum_eq_one`, `stabRM_odd_sum_eq_zero`: eqs. (377), (382).
* `Papers.arxiv_2506_21988.stabPSOutcomeProb_eq_stabRMOutcomeProb`: exact pointwise equivalence
  between `PS` and `RM` stabilizer testing (eqs. (388)–(496)).
* `Papers.arxiv_2506_21988.stabPS_odd_sum_eq_zero`, `stabPS_even_sum_eq_one`: eq. (496) & honesty.
* `Papers.arxiv_2506_21988.epr_partialTrace_pauliY_repaired`, `appendixB_eq783_counterexample`:
  repaired EPR partial trace for `Y` and counterexample to literal eq. (783).
* `Papers.arxiv_2506_21988.stabPSJointState_eq_stabRMPrimeSimJointState`,
  `stabRMPrimeSimJointState_eq_stabRMSimPrimeJointState`, `stabPS_ac_secure_reduction`:
  exact `ε = 0` composable reduction for arbitrary graph-state stabilizers (`main.tex:361, 787`).
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Helper lemmas for `bfkAngle` half-turns and partial-set tensor sums -/

section Helpers

theorem zRot_bfkAngle_add_four (ℓ : Fin 8) :
    zRot (bfkAngle (ℓ + 4)) = zRot (bfkAngle ℓ) * pauliZ := by
  have hpi : zRot (bfkAngle ℓ + Real.pi) = zRot (bfkAngle ℓ) * pauliZ := by
    rw [zRot_add, zRot_pi]
  by_cases h : ℓ.val < 4
  · have hv : (ℓ + 4 : Fin 8).val = ℓ.val + 4 := by
      change (ℓ.val + 4) % 8 = ℓ.val + 4
      omega
    have hang : bfkAngle (ℓ + 4) = bfkAngle ℓ + Real.pi := by
      simp only [bfkAngle_eq, hv, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hang, hpi]
  · have hv : (ℓ + 4 : Fin 8).val + 8 = ℓ.val + 4 := by
      change (ℓ.val + 4) % 8 + 8 = ℓ.val + 4
      omega
    have hang : bfkAngle (ℓ + 4) + 2 * Real.pi = bfkAngle ℓ + Real.pi := by
      have hcast : ((ℓ + 4 : Fin 8).val : ℝ) + 8 = (ℓ.val : ℝ) + 4 := by exact_mod_cast hv
      simp only [bfkAngle_eq]
      linear_combination (Real.pi / 4) * hcast
    rw [← zRot_add_two_pi, hang, hpi]

theorem zRot_bfkAngle_add_bit (ℓ : Fin 8) (b : Bool) :
    zRot (bfkAngle (ℓ + if b then 4 else 0)) = zRot (bfkAngle ℓ) * pauliZBit b := by
  cases b
  · simp
  · simpa using zRot_bfkAngle_add_four ℓ

theorem fin8_add_four_bit_cancel (ℓ : Fin 8) (b m : Bool) :
    (ℓ + if m then 4 else 0) + (if (b ^^ m) then 4 else 0) = ℓ + if b then 4 else 0 := by
  have h44 : (4 : Fin 8) + 4 = 0 := by decide
  cases b <;> cases m <;> simp [add_assoc, h44]

private theorem sum_tensorOp_on_finset {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V)
    (A : V → Bool → Matrix Bool Bool ℂ) (B : V → Matrix Bool Bool ℂ) :
    ∑ f : s → Bool, tensorOp (fun v => if h : v ∈ s then A v (f ⟨v, h⟩) else B v) =
      tensorOp (fun v => if v ∈ s then A v false + A v true else B v) := by
  ext x y
  rw [Matrix.sum_apply, tensorOp_apply]
  have hsplit (f : s → Bool) :
      (tensorOp fun v => if h : v ∈ s then A v (f ⟨v, h⟩) else B v) x y =
        (∏ v : s, A v.1 (f v) (x v.1) (y v.1)) * (∏ v ∈ sᶜ, B v (x v) (y v)) := by
    rw [tensorOp_apply, ← Finset.prod_mul_prod_compl s]
    congr 1
    · rw [← Finset.prod_attach s]
      refine Finset.prod_bij (fun v _ => v) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => h) (fun v _ => ⟨v, Finset.mem_attach _ _, rfl⟩) (fun v _ => ?_)
      simp [v.2]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hnv : v ∉ s := Finset.mem_compl.mp hv
      simp [hnv]
  simp_rw [hsplit, ← Finset.sum_mul]
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · have hps := (Fintype.prod_sum fun (v : s) (b : Bool) => A v.1 b (x v.1) (y v.1)).symm
    rw [hps, ← Finset.prod_attach s]
    refine Finset.prod_bij (fun v _ => v) (fun _ _ => Finset.mem_attach _ _)
      (fun _ _ _ _ h => h) (fun v _ => ⟨v, Finset.mem_univ _, rfl⟩) (fun v _ => ?_)
    simp [v.2, add_comm]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hnv : v ∉ s := Finset.mem_compl.mp hv
    simp [hnv]

private theorem prod_signVal_on_finset {V : Type*} (s : Finset V) (r : s → Bool) :
    (∏ v : s, (signVal (r v) : ℂ)) = (signVal (∑ v : s, r v) : ℂ) := by
  classical
  have haux : ∀ t : Finset s,
      (∏ v ∈ t, (signVal (r v) : ℂ)) = (signVal (∑ v ∈ t, r v) : ℂ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      change (1 : ℂ) = (signVal false : ℂ)
      simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (signVal_xor (r a) (∑ v ∈ t, r v)).symm
  exact haux Finset.univ

private theorem sum_true_eq_false_of_even_card {α : Type*} (s : Finset α) (he : Even s.card) :
    (∑ _a ∈ s, (true : Bool)) = false := by
  obtain ⟨k, hk⟩ := he
  have haux : ∀ (t : Finset α), (∑ _a ∈ t, (true : Bool)) = decide (Odd t.card) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.card_empty]
      rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha]
      rcases Nat.even_or_odd t.card with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : ¬ Odd t.card := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
        have h2 : Odd (t.card + 1) := ⟨m, by omega⟩
        simp [h1, h2]
        rfl
      · have h1 : Odd t.card := ⟨m, hm⟩
        have h2 : ¬ Odd (t.card + 1) := Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
        simp [h1, h2]
        rfl
  rw [haux s]
  have hno : ¬ Odd s.card := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
  simp [hno]

end Helpers

/-! ### Section 3.1 (Part 2): Stabilizer testing equivalence between `RM` and `PS` -/

section StabilizerEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Support `V_g = {n ∈ V | σ_n ≠ I}` of a Pauli string `σ` (`main.tex:375`). -/
def stabSupp (σ : V → SinglePauli) : Finset V :=
  Finset.univ.filter fun n => σ n ≠ .I

omit [DecidableEq V] in
@[simp] theorem mem_stabSupp (σ : V → SinglePauli) (n : V) :
    n ∈ stabSupp σ ↔ σ n ≠ .I := by
  simp [stabSupp]

/-- Complement `\overline{V}_g = V \ V_g` (`main.tex:375`). -/
def stabNonSupp (σ : V → SinglePauli) : Finset V :=
  (stabSupp σ)ᶜ

/-- `Z`-support `V_Z = {n ∈ V | σ_n = Z}` (`main.tex:471`). -/
def stabZSupp (σ : V → SinglePauli) : Finset V :=
  Finset.univ.filter fun n => σ n = .Z

omit [DecidableEq V] in
@[simp] theorem mem_stabZSupp (σ : V → SinglePauli) (n : V) :
    n ∈ stabZSupp σ ↔ σ n = .Z := by
  simp [stabZSupp]

/-- Indicator `ζ(n) = 0` if `σ_n = Z` and `1` otherwise (`main.tex:380`). -/
def stabZeta (σ : V → SinglePauli) (n : V) : Bool :=
  decide (σ n ≠ .Z)

/-- Projected state `|η_n⟩⟨η_n| = X^{r_n (ζ(n) ⊕ 1)} |σ_n(0)⟩⟨σ_n(0)| X^{r_n (ζ(n) ⊕ 1)}`
(`main.tex:385`). Equals `|r_n⟩⟨r_n|` when `σ_n = Z`, and `|σ_n(0)⟩⟨σ_n(0)|` when
`σ_n ∈ {X, Y}`. -/
noncomputable def stabEtaProj (σ : V → SinglePauli) (r : V → Bool) (n : V) :
    Matrix Bool Bool ℂ :=
  pauliXBit (r n && !stabZeta σ n) * pauliEigProj (σ n) false * pauliXBit (r n && !stabZeta σ n)

omit [Fintype V] [DecidableEq V] in
theorem stabEtaProj_of_Z {σ : V → SinglePauli} {r : V → Bool} {n : V} (hZ : σ n = .Z) :
    stabEtaProj σ r n = pauliEigProj .Z (r n) := by
  simp only [stabEtaProj, stabZeta, hZ, ne_eq, not_true_eq_false, decide_false, Bool.not_false,
    Bool.and_true]
  cases r n
  · simp
  · simpa using pauliEigProj_Z_conj_pauliX false

omit [Fintype V] [DecidableEq V] in
theorem stabEtaProj_of_ne_Z {σ : V → SinglePauli} {r : V → Bool} {n : V} (hZ : σ n ≠ .Z) :
    stabEtaProj σ r n = pauliEigProj (σ n) false := by
  simp [stabEtaProj, stabZeta, hZ]

/-- Extension of a support outcome `r : stabSupp σ → Bool` by `false` outside `V_g`. -/
def extSuppOutcome (σ : V → SinglePauli) (r : stabSupp σ → Bool) (n : V) : Bool :=
  if h : n ∈ stabSupp σ then r ⟨n, h⟩ else false

theorem extSuppOutcome_of_mem (σ : V → SinglePauli) (r : stabSupp σ → Bool) {n : V}
    (hn : n ∈ stabSupp σ) : extSuppOutcome σ r n = r ⟨n, hn⟩ := by
  simp [extSuppOutcome, hn]

omit [DecidableEq V] in
theorem pauliEigProj_eq_z_eta (σ : V → SinglePauli) (r : V → Bool) {n : V}
    (hn : n ∈ stabSupp σ) :
    pauliEigProj (σ n) (r n) =
      pauliZBit (r n && stabZeta σ n) * stabEtaProj σ r n * pauliZBit (r n && stabZeta σ n) := by
  have hne : σ n ≠ .I := (Finset.mem_filter.mp hn).2
  cases hp : σ n
  · exact absurd hp hne
  · cases hr : r n
    · simp [stabEtaProj, stabZeta, hp, hr]
    · simp only [stabEtaProj, stabZeta, hp, hr, ne_eq, reduceCtorEq, not_false_eq_true,
        decide_true, Bool.and_true, Bool.not_true, Bool.and_false, pauliXBit_false,
        Matrix.one_mul, Matrix.mul_one, pauliZBit_true]
      simpa using (pauliEigProj_conj_pauliZ (p := .X) false).symm
  · cases hr : r n
    · simp [stabEtaProj, stabZeta, hp, hr]
    · simp only [stabEtaProj, stabZeta, hp, hr, ne_eq, reduceCtorEq, not_false_eq_true,
        decide_true, Bool.and_true, Bool.not_true, Bool.and_false, pauliXBit_false,
        Matrix.one_mul, Matrix.mul_one, pauliZBit_true]
      simpa using (pauliEigProj_conj_pauliZ (p := .Y) false).symm
  · cases hr : r n
    · simp [stabEtaProj, stabZeta, hp, hr]
    · simp only [stabEtaProj, stabZeta, hp, hr, ne_eq, not_true_eq_false, decide_false,
        Bool.and_false, Bool.not_false, Bool.and_true, pauliZBit_false, Matrix.one_mul,
        Matrix.mul_one, pauliXBit_true]
      exact (pauliEigProj_Z_conj_pauliX false).symm

/-- Outcome probability `p_RM(r)` for stabilizer measurement `σ` on graph state `|G⟩`
(`main.tex:377, 382`). -/
noncomputable def stabRMOutcomeProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → SinglePauli) (r : stabSupp σ → Bool) : ℂ :=
  (tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
    pureState (graphState G)).trace

theorem stabRMOutcomeProb_eq_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → SinglePauli) (r : stabSupp σ → Bool) :
    stabRMOutcomeProb G σ r =
      (tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
        pureState (graphState G)).trace := by
  rfl

/-- Outcome probability `p_PS(r)` for the prepare-and-send stabilizer test corresponding to `σ`
on graph `G` (`main.tex:496, 516`), including the uniform `2^{-|V_Z|}` preparation weight on
`V_Z`. -/
noncomputable def stabPSOutcomeProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → SinglePauli) (r : stabSupp σ → Bool) : ℂ :=
  ((2 ^ (stabZSupp σ).card : ℂ)⁻¹) *
    (tensorOp (fun n =>
        if n ∈ stabSupp σ ∧ σ n ≠ .Z then
          pauliZBit (extSuppOutcome σ r n) * ketPlusProj 0 * pauliZBit (extSuppOutcome σ r n)
        else 1) *
      (czGraphUnitary G *
        tensorOp (fun n =>
          if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
          else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
        czGraphUnitary G)).trace

theorem stabPSOutcomeProb_eq_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → SinglePauli) (r : stabSupp σ → Bool) :
    stabPSOutcomeProb G σ r =
      ((2 ^ (stabZSupp σ).card : ℂ)⁻¹) *
        (tensorOp (fun n =>
            if n ∈ stabSupp σ ∧ σ n ≠ .Z then
              pauliZBit (extSuppOutcome σ r n) * ketPlusProj 0 * pauliZBit (extSuppOutcome σ r n)
            else 1) *
          (czGraphUnitary G *
            tensorOp (fun n =>
              if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
              else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
            czGraphUnitary G)).trace := by
  rfl

theorem stabRM_sum_all_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → SinglePauli) :
    ∑ r : stabSupp σ → Bool, stabRMOutcomeProb G σ r = 1 := by
  simp only [stabRMOutcomeProb, ← trace_sum, ← Matrix.sum_mul]
  rw [sum_tensorOp_on_finset (stabSupp σ) (fun n b => pauliEigProj (σ n) b) (fun _ => 1)]
  have h1 : tensorOp (fun n => if n ∈ stabSupp σ then
      pauliEigProj (σ n) false + pauliEigProj (σ n) true else 1) = 1 := by
    rw [← tensorOp_one]
    congr 1
    funext n
    by_cases hn : n ∈ stabSupp σ
    · simp only [hn, ↓reduceIte]
      exact pauliEigProj_sum (Finset.mem_filter.mp hn).2
    · simp [hn]
  rw [h1, Matrix.one_mul, pureState_graphState, trace_mul_cycle, czGraphUnitary_mul_self,
    Matrix.one_mul, tensorOp_trace]
  exact Finset.prod_eq_one fun _ _ => (isDensityMatrix_ketPlusProj 0).trace_eq_one

theorem stabRM_signed_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → SinglePauli)
    (hstab : tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp) :
    ∑ r : stabSupp σ → Bool, (signVal (∑ i : stabSupp σ, r i) : ℂ) * stabRMOutcomeProb G σ r =
      1 := by
  have hterm (r : stabSupp σ → Bool) :
      (signVal (∑ i : stabSupp σ, r i) : ℂ) * stabRMOutcomeProb G σ r =
        (tensorOp (fun n => if h : n ∈ stabSupp σ then
            (signVal (r ⟨n, h⟩) : ℂ) • pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
          pureState (graphState G)).trace := by
    rw [stabRMOutcomeProb, ← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul]
    congr 2
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul, tensorOp_apply, tensorOp_apply, ← prod_signVal_on_finset]
    rw [← Finset.prod_mul_prod_compl (stabSupp σ), ← Finset.prod_mul_prod_compl (stabSupp σ)]
    rw [← mul_assoc]
    congr 1
    · rw [← Finset.prod_attach (stabSupp σ), ← Finset.prod_attach (stabSupp σ)]
      have hrew : (∏ v : stabSupp σ, (signVal (r v) : ℂ)) =
          ∏ v ∈ (stabSupp σ).attach, (signVal (r v) : ℂ) := by
        refine Finset.prod_bij (fun v _ => v) (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => h) (fun v _ => ⟨v, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hrew, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [v.2]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hnv : v ∉ stabSupp σ := Finset.mem_compl.mp hv
      simp [hnv]
  simp_rw [hterm]
  rw [← trace_sum, ← Matrix.sum_mul,
    sum_tensorOp_on_finset (stabSupp σ) (fun n b => (signVal b : ℂ) • pauliEigProj (σ n) b)
      (fun _ => 1)]
  have hop : tensorOp (fun n => if n ∈ stabSupp σ then
      (signVal false : ℂ) • pauliEigProj (σ n) false +
        (signVal true : ℂ) • pauliEigProj (σ n) true else 1) =
      tensorOp (fun n => singlePauliMat (σ n)) := by
    congr 1
    funext n
    by_cases hn : n ∈ stabSupp σ
    · simp only [hn, ↓reduceIte, signVal_false, signVal_true, Complex.ofReal_one, one_smul,
        Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
      exact pauliEigProj_sub (Finset.mem_filter.mp hn).2
    · have hI : σ n = .I := by
        simpa [stabSupp] using hn
      simp [hn, hI]
  rw [hop]
  have hmul : tensorOp (fun n => singlePauliMat (σ n)) * pureState (graphState G) =
      pureState (graphState G) := by
    ext x y
    simp only [Matrix.mul_apply, pureState_apply]
    have hx := congr_fun hstab x
    simp only [mulVec, dotProduct] at hx
    calc ∑ z : V → Bool, tensorOp (fun n => singlePauliMat (σ n)) x z *
            ((graphState G).ofLp z * star ((graphState G).ofLp y))
        = (∑ z : V → Bool, tensorOp (fun n => singlePauliMat (σ n)) x z *
            (graphState G).ofLp z) * star ((graphState G).ofLp y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (graphState G).ofLp x * star ((graphState G).ofLp y) := by rw [hx]
  rw [hmul, pureState_graphState, trace_mul_cycle, czGraphUnitary_mul_self, Matrix.one_mul,
    tensorOp_trace]
  exact Finset.prod_eq_one fun _ _ => (isDensityMatrix_ketPlusProj 0).trace_eq_one

/-- **Equation (377) (`main.tex:377`)**: for any `+1`-stabilizer `σ` of `|G⟩`, the even-parity
outcomes in `RM` sum to `1`. -/
theorem stabRM_even_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → SinglePauli)
    (hstab : tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp) :
    ∑ r ∈ Finset.univ.filter (fun r : stabSupp σ → Bool => ∑ i : stabSupp σ, r i = false),
      stabRMOutcomeProb G σ r = 1 := by
  have hall := stabRM_sum_all_eq_one G σ
  have hsgn := stabRM_signed_sum_eq_one G σ hstab
  let parity (r : stabSupp σ → Bool) : Bool := ∑ i : stabSupp σ, r i
  let ev := Finset.univ.filter fun r : stabSupp σ → Bool => parity r = false
  let od := Finset.univ.filter fun r : stabSupp σ → Bool => parity r = true
  have hcompl : Finset.univ.filter (fun r : stabSupp σ → Bool => ¬ parity r = false) = od := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, od, Bool.not_eq_false]
  have hall' : ∑ r ∈ ev, stabRMOutcomeProb G σ r + ∑ r ∈ od, stabRMOutcomeProb G σ r = 1 := by
    rw [← hcompl, Finset.sum_filter_add_sum_filter_not]
    exact hall
  have hsgn' : ∑ r ∈ ev, stabRMOutcomeProb G σ r - ∑ r ∈ od, stabRMOutcomeProb G σ r = 1 := by
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : stabSupp σ → Bool => parity r = false)
      (fun r => (signVal (parity r) : ℂ) * stabRMOutcomeProb G σ r)).symm
    rw [hsgn] at hsp
    have hev : ∑ r ∈ ev, (signVal (parity r) : ℂ) * stabRMOutcomeProb G σ r =
        ∑ r ∈ ev, stabRMOutcomeProb G σ r :=
      Finset.sum_congr rfl fun r hr => by
        rw [(Finset.mem_filter.mp hr).2]
        simp
    have hod : ∑ r ∈ od, (signVal (parity r) : ℂ) * stabRMOutcomeProb G σ r =
        - ∑ r ∈ od, stabRMOutcomeProb G σ r := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r hr => by
        rw [(Finset.mem_filter.mp hr).2]
        simp
    rw [hcompl, hev, hod] at hsp
    linear_combination -hsp
  have h2 : (2 : ℂ) * ∑ r ∈ ev, stabRMOutcomeProb G σ r = 2 := by linear_combination hall' + hsgn'
  have h1 : ∑ r ∈ ev, stabRMOutcomeProb G σ r = 1 :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by rw [mul_one]; exact h2)
  exact h1

/-- **Equation (382) (`main.tex:382`)**: for any `+1`-stabilizer `σ` of `|G⟩`, the odd-parity
(rejection) outcomes in `RM` sum to `0`. -/
theorem stabRM_odd_sum_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → SinglePauli)
    (hstab : tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp) :
    ∑ r ∈ Finset.univ.filter (fun r : stabSupp σ → Bool => ∑ i : stabSupp σ, r i = true),
      stabRMOutcomeProb G σ r = 0 := by
  have hall := stabRM_sum_all_eq_one G σ
  have hev := stabRM_even_sum_eq_one G σ hstab
  let parity (r : stabSupp σ → Bool) : Bool := ∑ i : stabSupp σ, r i
  have hcompl : Finset.univ.filter (fun r : stabSupp σ → Bool => ¬ parity r = false) =
      Finset.univ.filter (fun r : stabSupp σ → Bool => parity r = true) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
  have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : stabSupp σ → Bool => parity r = false) (stabRMOutcomeProb G σ)
  rw [hcompl, hev, hall] at hsp
  linear_combination hsp

/-- **Equation (388) (`main.tex:388`)**: inserting any `Z`-string `s` supported on
`\overline{V}_g` onto the initial `|+⟩` product state leaves every `RM` outcome probability
unchanged. -/
theorem stabRM_trace_insert_Z_nonSupp (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → SinglePauli) (r : stabSupp σ → Bool) (s : stabNonSupp σ → Bool) :
    (tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
      (czGraphUnitary G *
        tensorOp (fun n =>
          if h : n ∈ stabNonSupp σ then
            pauliZBit (s ⟨n, h⟩) * ketPlusProj 0 * pauliZBit (s ⟨n, h⟩)
          else ketPlusProj 0) *
        czGraphUnitary G)).trace =
      stabRMOutcomeProb G σ r := by
  let sb : V → Bool := fun n => if h : n ∈ stabNonSupp σ then s ⟨n, h⟩ else false
  let Zs : Matrix (V → Bool) (V → Bool) ℂ := tensorOp fun n => pauliZBit (sb n)
  have hZs_comm_E : Zs * czGraphUnitary G = czGraphUnitary G * Zs := by
    rw [show Zs = pauliZPow sb from tensorOp_pauliZBit sb]
    exact (czGraphUnitary_comm_pauliZPow G sb).symm
  have hinit :
      tensorOp (fun n =>
          if h : n ∈ stabNonSupp σ then
            pauliZBit (s ⟨n, h⟩) * ketPlusProj 0 * pauliZBit (s ⟨n, h⟩)
          else ketPlusProj 0) =
        Zs * tensorOp (fun _ => ketPlusProj 0) * Zs := by
    rw [tensorOp_mul, tensorOp_mul]
    congr 1; funext n
    by_cases h : n ∈ stabNonSupp σ <;> simp [sb, h]
  have hcomm_M :
      Zs * tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
          Zs =
        tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) := by
    rw [tensorOp_mul, tensorOp_mul]
    congr 1; funext n
    by_cases h : n ∈ stabSupp σ
    · have hnc : n ∉ stabNonSupp σ := by simp [stabNonSupp, h]
      simp [sb, h, hnc]
    · simp [h, pauliZBit_mul_self]
  rw [hinit, stabRMOutcomeProb, pureState_graphState]
  calc (tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
        (czGraphUnitary G * (Zs * tensorOp (fun _ => ketPlusProj 0) * Zs) *
          czGraphUnitary G)).trace
      = (tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
          (Zs * (czGraphUnitary G * tensorOp (fun _ => ketPlusProj 0) * czGraphUnitary G) *
            Zs)).trace := by
        congr 2
        calc czGraphUnitary G * (Zs * tensorOp (fun _ => ketPlusProj 0) * Zs) * czGraphUnitary G
            = (czGraphUnitary G * Zs) * tensorOp (fun _ => ketPlusProj 0) *
                (Zs * czGraphUnitary G) := by simp only [Matrix.mul_assoc]
          _ = (Zs * czGraphUnitary G) * tensorOp (fun _ => ketPlusProj 0) *
                (czGraphUnitary G * Zs) := by rw [hZs_comm_E]
          _ = Zs * (czGraphUnitary G * tensorOp (fun _ => ketPlusProj 0) * czGraphUnitary G) *
                Zs := by simp only [Matrix.mul_assoc]
    _ = ((Zs * tensorOp (fun n => if h : n ∈ stabSupp σ then
            pauliEigProj (σ n) (r ⟨n, h⟩) else 1) * Zs) *
          (czGraphUnitary G * tensorOp (fun _ => ketPlusProj 0) * czGraphUnitary G)).trace := by
        rw [← Matrix.mul_assoc, trace_mul_cycle]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcomm_M]

private theorem plus_z_sum_eq_one :
    pauliZBit false * ketPlusProj 0 * pauliZBit false +
      pauliZBit true * ketPlusProj 0 * pauliZBit true = 1 := by
  simp only [pauliZBit_false, pauliZBit_true, Matrix.one_mul, Matrix.mul_one,
    pauliZ_mul_ketPlusProj]
  simpa using ketPlusProj_add_ketPlusProj_pi 0

private theorem trace_conj_Z_move (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Bool) (A B : Matrix (V → Bool) (V → Bool) ℂ) :
    ((tensorOp fun n => pauliZBit (s n)) * A * (tensorOp fun n => pauliZBit (s n)) *
      (czGraphUnitary G * B * czGraphUnitary G)).trace =
    (A * (czGraphUnitary G *
      ((tensorOp fun n => pauliZBit (s n)) * B * (tensorOp fun n => pauliZBit (s n))) *
      czGraphUnitary G)).trace := by
  let Zs : Matrix (V → Bool) (V → Bool) ℂ := tensorOp fun n => pauliZBit (s n)
  have hcomm : Zs * czGraphUnitary G = czGraphUnitary G * Zs := by
    rw [show Zs = pauliZPow s from tensorOp_pauliZBit s]
    exact (czGraphUnitary_comm_pauliZPow G s).symm
  change (Zs * A * Zs * (czGraphUnitary G * B * czGraphUnitary G)).trace =
    (A * (czGraphUnitary G * (Zs * B * Zs) * czGraphUnitary G)).trace
  calc (Zs * A * Zs * (czGraphUnitary G * B * czGraphUnitary G)).trace
      = (A * (Zs * (czGraphUnitary G * B * czGraphUnitary G) * Zs)).trace := by
        rw [Matrix.mul_assoc Zs A, Matrix.mul_assoc Zs, trace_mul_comm Zs]
        simp only [Matrix.mul_assoc]
    _ = (A * (czGraphUnitary G * (Zs * B * Zs) * czGraphUnitary G)).trace := by
        congr 2
        calc Zs * (czGraphUnitary G * B * czGraphUnitary G) * Zs
            = (Zs * czGraphUnitary G) * B * (czGraphUnitary G * Zs) := by
              simp only [Matrix.mul_assoc]
          _ = (czGraphUnitary G * Zs) * B * (Zs * czGraphUnitary G) := by rw [hcomm]
          _ = czGraphUnitary G * (Zs * B * Zs) * czGraphUnitary G := by
              simp only [Matrix.mul_assoc]

/-- **Exact pointwise `PS` ↔ `RM` stabilizer-testing equivalence (`main.tex:392-496`)**:
for every graph `G`, Pauli string `σ`, and outcome vector `r : stabSupp σ → Bool`, the `PS`
outcome probability equals the `RM` outcome probability verbatim. -/
theorem stabPSOutcomeProb_eq_stabRMOutcomeProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → SinglePauli) (r : stabSupp σ → Bool) :
    stabPSOutcomeProb G σ r = stabRMOutcomeProb G σ r := by
  let Zrn : Matrix (V → Bool) (V → Bool) ℂ :=
    tensorOp fun n => pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
  have hM_decomp :
      tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) =
        Zrn * tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
          else 1) * Zrn := by
    rw [tensorOp_mul, tensorOp_mul]
    congr 1; funext n
    by_cases h : n ∈ stabSupp σ
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      have heq := pauliEigProj_eq_z_eta σ (extSuppOutcome σ r) h
      simpa [extSuppOutcome, h] using heq
    · simp [h, extSuppOutcome]
  -- Step 1 (eqs. 392-413): average over `s : stabNonSupp σ → Bool` and move `Zrn` across `ℰ_G`
  have hstep1 :
      stabRMOutcomeProb G σ r =
        (tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
            else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
          (czGraphUnitary G *
            tensorOp (fun n =>
              if n ∈ stabSupp σ then
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                  pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
              else 1) *
            czGraphUnitary G)).trace := by
    have hcard : (2 ^ (stabNonSupp σ).card : ℂ) ≠ 0 := by positivity
    have havg : stabRMOutcomeProb G σ r =
        ((2 ^ (stabNonSupp σ).card : ℂ)⁻¹) *
          ∑ s : stabNonSupp σ → Bool,
            (tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r ⟨n, h⟩) else 1) *
              (czGraphUnitary G *
                tensorOp (fun n =>
                  if h : n ∈ stabNonSupp σ then
                    pauliZBit (s ⟨n, h⟩) * ketPlusProj 0 * pauliZBit (s ⟨n, h⟩)
                  else ketPlusProj 0) *
                czGraphUnitary G)).trace := by
      simp_rw [stabRM_trace_insert_Z_nonSupp G σ r]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    rw [havg, ← trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [sum_tensorOp_on_finset (stabNonSupp σ)
      (fun _ b => pauliZBit b * ketPlusProj 0 * pauliZBit b) (fun _ => ketPlusProj 0)]
    have hsum_simp :
        tensorOp (fun n => if n ∈ stabNonSupp σ then
            pauliZBit false * ketPlusProj 0 * pauliZBit false +
              pauliZBit true * ketPlusProj 0 * pauliZBit true
          else ketPlusProj 0) =
        tensorOp (fun n => if n ∈ stabSupp σ then ketPlusProj 0 else 1) := by
      congr 1; funext n
      by_cases h : n ∈ stabSupp σ
      · have hnc : n ∉ stabNonSupp σ := by simp [stabNonSupp, h]
        simp [h, hnc]
      · have hc : n ∈ stabNonSupp σ := by simp [stabNonSupp, h]
        rw [ite_eq_left hc, ite_eq_right h, plus_z_sum_eq_one]
    rw [hsum_simp, hM_decomp]
    have hscale :
        ((2 ^ (stabNonSupp σ).card : ℂ)⁻¹) •
          tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n else 1) =
        tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
          else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
      ext x y
      rw [Matrix.smul_apply, smul_eq_mul, tensorOp_apply, tensorOp_apply]
      have hpow : ((2 ^ (stabNonSupp σ).card : ℂ)⁻¹) =
          ∏ n : V, if n ∈ stabSupp σ then (1 : ℂ) else 2⁻¹ := by
        rw [← Finset.prod_filter_of_ne (p := fun n => n ∈ stabNonSupp σ) fun n _ hne => by
          by_contra hmem
          have hs : n ∈ stabSupp σ := by simpa [stabNonSupp] using hmem
          exact hne (by simp [hs])]
        have hf : Finset.univ.filter (fun n => n ∈ stabNonSupp σ) = stabNonSupp σ := by
          ext n; simp
        rw [hf]
        calc ((2 ^ (stabNonSupp σ).card : ℂ)⁻¹)
            = (2⁻¹ : ℂ) ^ (stabNonSupp σ).card := by rw [inv_pow]
          _ = ∏ _n ∈ stabNonSupp σ, (2⁻¹ : ℂ) := (Finset.prod_const _).symm
          _ = ∏ n ∈ stabNonSupp σ, if n ∈ stabSupp σ then (1 : ℂ) else 2⁻¹ :=
              Finset.prod_congr rfl fun n hn => by
                have hns : n ∉ stabSupp σ := by simpa [stabNonSupp] using hn
                simp [hns]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      by_cases h : n ∈ stabSupp σ <;> simp [h]
    have hconj :
        Zrn * tensorOp (fun n => if n ∈ stabSupp σ then ketPlusProj 0 else 1) * Zrn =
          tensorOp (fun n =>
            if n ∈ stabSupp σ then
              pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
            else 1) := by
      rw [tensorOp_mul, tensorOp_mul]
      congr 1; funext n
      by_cases h : n ∈ stabSupp σ
      · simp [h]
      · simp [h, pauliZBit_mul_self]
    rw [trace_conj_Z_move G (fun n => extSuppOutcome σ r n && stabZeta σ n), hconj,
      ← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul, hscale]
  -- Step 2 (eqs. 433-496): swap trace order, insert `Z^b` on `V_Z`, and average over `b`
  rw [hstep1]
  have hswap :
      (tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
            else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
          (czGraphUnitary G *
            tensorOp (fun n =>
              if n ∈ stabSupp σ then
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                  pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
              else 1) *
            czGraphUnitary G)).trace =
        (tensorOp (fun n =>
            if n ∈ stabSupp σ then
              pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
            else 1) *
          (czGraphUnitary G *
            tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
              else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
            czGraphUnitary G)).trace := by
    have h1 :
        (tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
            else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
          (czGraphUnitary G *
            tensorOp (fun n =>
              if n ∈ stabSupp σ then
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                  pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
              else 1) *
            czGraphUnitary G)) =
        (tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
            else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) * czGraphUnitary G) *
          (tensorOp (fun n =>
              if n ∈ stabSupp σ then
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                  pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
              else 1) * czGraphUnitary G) := by
      simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hswap]
  have hinv_b (b : stabZSupp σ → Bool) :
      (tensorOp (fun n =>
            if h : n ∈ stabZSupp σ then
              pauliZBit (b ⟨n, h⟩) * ketPlusProj 0 * pauliZBit (b ⟨n, h⟩)
            else if n ∈ stabSupp σ then
              pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
            else 1) *
          (czGraphUnitary G *
            tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
              else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
            czGraphUnitary G)).trace =
        (tensorOp (fun n =>
            if n ∈ stabSupp σ then
              pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
            else 1) *
          (czGraphUnitary G *
            tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
              else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
            czGraphUnitary G)).trace := by
    let bb : V → Bool := fun n => if h : n ∈ stabZSupp σ then b ⟨n, h⟩ else false
    have hL :
        tensorOp (fun n =>
            if h : n ∈ stabZSupp σ then
              pauliZBit (b ⟨n, h⟩) * ketPlusProj 0 * pauliZBit (b ⟨n, h⟩)
            else if n ∈ stabSupp σ then
              pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
            else 1) =
        (tensorOp fun n => pauliZBit (bb n)) *
          tensorOp (fun n =>
            if n ∈ stabSupp σ then
              pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
            else 1) *
          (tensorOp fun n => pauliZBit (bb n)) := by
      rw [tensorOp_mul, tensorOp_mul]
      congr 1; funext n
      by_cases hZ : n ∈ stabZSupp σ
      · have hσZ : σ n = .Z := (Finset.mem_filter.mp hZ).2
        have hS : n ∈ stabSupp σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσZ]⟩
        simp [bb, hZ, hS, stabZeta, hσZ]
      · simp only [bb, hZ, ↓reduceDIte, pauliZBit_false, Matrix.one_mul, Matrix.mul_one]
    have hR :
        (tensorOp fun n => pauliZBit (bb n)) *
          tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
            else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
          (tensorOp fun n => pauliZBit (bb n)) =
        tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
            else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
      rw [tensorOp_mul, tensorOp_mul]
      congr 1; funext n
      by_cases hZ : n ∈ stabZSupp σ
      · have hσZ : σ n = .Z := (Finset.mem_filter.mp hZ).2
        have hS : n ∈ stabSupp σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσZ]⟩
        simp only [bb, hZ, hS, ↓reduceDIte, ↓reduceIte, stabEtaProj, stabZeta, hσZ, ne_eq,
          not_true_eq_false, decide_false, Bool.not_false, Bool.and_true]
        have hη : pauliXBit (extSuppOutcome σ r n) * pauliEigProj .Z false *
            pauliXBit (extSuppOutcome σ r n) = pauliEigProj .Z (extSuppOutcome σ r n) := by
          cases extSuppOutcome σ r n
          · simp
          · simpa using pauliEigProj_Z_conj_pauliX false
        rw [hη]
        cases b ⟨n, hZ⟩
        · simp
        · simpa using pauliEigProj_conj_pauliZ (p := .Z) (extSuppOutcome σ r n)
      · simp only [bb, hZ, ↓reduceDIte, pauliZBit_false, Matrix.one_mul, Matrix.mul_one]
    rw [hL, trace_conj_Z_move G bb, hR]
  have hcardZ : (2 ^ (stabZSupp σ).card : ℂ) ≠ 0 := by positivity
  have havgZ :
      (tensorOp (fun n =>
          if n ∈ stabSupp σ then
            pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
              pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
          else 1) *
        (czGraphUnitary G *
          tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
            else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
          czGraphUnitary G)).trace =
      ((2 ^ (stabZSupp σ).card : ℂ)⁻¹) *
        ∑ b : stabZSupp σ → Bool,
          (tensorOp (fun n =>
              if h : n ∈ stabZSupp σ then
                pauliZBit (b ⟨n, h⟩) * ketPlusProj 0 * pauliZBit (b ⟨n, h⟩)
              else if n ∈ stabSupp σ then
                pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
                  pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
              else 1) *
            (czGraphUnitary G *
              tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ (extSuppOutcome σ r) n
                else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) *
              czGraphUnitary G)).trace := by
    simp_rw [hinv_b]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hinv : ((2 ^ (stabZSupp σ).card : ℂ)⁻¹) * ((2 : ℂ) ^ (stabZSupp σ).card) = 1 :=
      inv_mul_cancel₀ hcardZ
    rw [← mul_assoc ((2 ^ (stabZSupp σ).card : ℂ)⁻¹), hinv, one_mul]
  rw [havgZ, stabPSOutcomeProb]
  congr 1
  rw [← trace_sum, ← Matrix.sum_mul,
    sum_tensorOp_on_finset (stabZSupp σ)
      (fun _ b => pauliZBit b * ketPlusProj 0 * pauliZBit b)
      (fun n => if n ∈ stabSupp σ then
        pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
          pauliZBit (extSuppOutcome σ r n && stabZeta σ n) else 1)]
  have hop_eq :
      tensorOp (fun n =>
        if n ∈ stabSupp σ ∧ σ n ≠ .Z then
          pauliZBit (extSuppOutcome σ r n) * ketPlusProj 0 * pauliZBit (extSuppOutcome σ r n)
        else 1) =
      tensorOp (fun n =>
        if n ∈ stabZSupp σ then
          pauliZBit false * ketPlusProj 0 * pauliZBit false +
            pauliZBit true * ketPlusProj 0 * pauliZBit true
        else if n ∈ stabSupp σ then
          pauliZBit (extSuppOutcome σ r n && stabZeta σ n) * ketPlusProj 0 *
            pauliZBit (extSuppOutcome σ r n && stabZeta σ n)
        else 1) := by
    congr 1; funext n
    by_cases hZ : n ∈ stabZSupp σ
    · have hσZ : σ n = .Z := (Finset.mem_filter.mp hZ).2
      rw [ite_eq_left hZ, plus_z_sum_eq_one]
      simp [hσZ]
    · have hσZ : σ n ≠ .Z := by simpa [stabZSupp] using hZ
      rw [ite_eq_right hZ]
      by_cases hS : n ∈ stabSupp σ
      · simp [hS, hσZ, stabZeta]
      · simp [hS]
  rw [hop_eq]

/-- **Equation (496) (`main.tex:496`)**: for any `+1`-stabilizer `σ` of `|G⟩`, the `PS` test
rejects an honest server with probability `0`. -/
theorem stabPS_odd_sum_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → SinglePauli)
    (hstab : tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp) :
    ∑ r ∈ Finset.univ.filter (fun r : stabSupp σ → Bool => ∑ i : stabSupp σ, r i = true),
      stabPSOutcomeProb G σ r = 0 := by
  simp_rw [stabPSOutcomeProb_eq_stabRMOutcomeProb]
  exact stabRM_odd_sum_eq_zero G σ hstab

/-- Honest acceptance probability of the `PS` stabilizer test is identically `1`. -/
theorem stabPS_even_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → SinglePauli)
    (hstab : tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp) :
    ∑ r ∈ Finset.univ.filter (fun r : stabSupp σ → Bool => ∑ i : stabSupp σ, r i = false),
      stabPSOutcomeProb G σ r = 1 := by
  simp_rw [stabPSOutcomeProb_eq_stabRMOutcomeProb]
  exact stabRM_even_sum_eq_one G σ hstab

end StabilizerEquivalence

/-! ### Appendix B: EPR partial trace, Simulator 3 (`sim:S`), and `ε = 0` reduction -/

section AppendixBReduction

/-- **Repaired Equation (782–783) (`main.tex:782-783`)**: exact EPR partial trace when the client
measures half `n` in the `Y`-eigenbasis `|Y(r)⟩⟨Y(r)|` and the simulator applies `Z^{θ}` to half
`n'`. Includes both the outcome-probability factor `1/2` and the adjoint `(zRot θ)ᴴ` on the
rightmost factor. -/
theorem epr_partialTrace_pauliY_repaired (r : Bool) (θ : ℝ) :
    partialTraceLeft
        (((pauliZBit r * pauliEigProj .Y false * pauliZBit r) ⊗ₖ zRot θ) *
          pureState bell * ((1 : Matrix Bool Bool ℂ) ⊗ₖ (zRot θ)ᴴ)) =
      (2⁻¹ : ℂ) • (zRot θ * pauliZBit (!r) * pauliEigProj .Y false *
        pauliZBit (!r) * (zRot θ)ᴴ) := by
  rw [partialTraceLeft_bell]
  have hY : pauliZBit r * pauliEigProj .Y false * pauliZBit r = pauliEigProj .Y r := by
    cases r
    · simp
    · simpa using pauliEigProj_conj_pauliZ (p := .Y) false
  have hY' : pauliZBit (!r) * pauliEigProj .Y false * pauliZBit (!r) = pauliEigProj .Y (!r) := by
    cases r
    · simpa using pauliEigProj_conj_pauliZ (p := .Y) false
    · simp
  rw [hY, pauliEigProj_transpose]
  simp only [↓reduceIte, ← hY', Matrix.mul_assoc]

/-- Exact EPR partial trace for all four single-qubit Paulis `{I, X, Y, Z}` under Simulator 3. -/
theorem epr_partialTrace_all_paulis (p : SinglePauli) (r : Bool) (θ : ℝ) :
    partialTraceLeft
        ((pauliEigProj p r ⊗ₖ zRot θ) * pureState bell *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ (zRot θ)ᴴ)) =
      (2⁻¹ : ℂ) •
        match p with
        | .I => (1 : Matrix Bool Bool ℂ)
        | .Z => pauliEigProj .Z r
        | .X => zRot θ * pauliEigProj .X r * (zRot θ)ᴴ
        | .Y => zRot θ * pauliEigProj .Y (!r) * (zRot θ)ᴴ := by
  rw [partialTraceLeft_bell, pauliEigProj_transpose]
  cases p
  · rw [pauliEigProj_I, Matrix.mul_one, zRot_conjTranspose, ← zRot_add, add_neg_cancel, zRot_zero]
  · simp
  · simp
  · simp only [reduceCtorEq, ↓reduceIte, zRot_conj_pauliEigProj_Z]

/-- **Formalization Note Counterexample (`main.tex:783`)**: the literal RHS of eq. (783),
`Z^θ Z^{!r} |Y(0)⟩⟨Y(0)| Z^{!r} Z^θ` (omitting `1/2` and the adjoint `†` on the rightmost `Z^θ`),
fails to be Hermitian at `r = false, θ = π/2` (and has trace `1 ≠ 1/2` at `r = false, θ = 0`), so
it does not equal the Hermitian partial-trace LHS. -/
theorem appendixB_eq783_counterexample :
    let rhs (r : Bool) (θ : ℝ) : Matrix Bool Bool ℂ :=
      zRot θ * pauliZBit (!r) * pauliEigProj .Y false * pauliZBit (!r) * zRot θ
    ¬ (rhs false (Real.pi / 2)).IsHermitian ∧ (rhs false 0).trace = 1 := by
  intro rhs
  have hY0 : pauliEigProj .Y false = (2⁻¹ : ℂ) • (1 + pauliY) := by
    simpa [singlePauliMat_Y] using
      pauliEigProj_eq_half_one_add (by decide : SinglePauli.Y ≠ .I) false
  have hpi2 : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    have : Complex.I * ↑(Real.pi / 2) = (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  constructor
  · intro hHerm
    have h01 := congr_fun (congr_fun hHerm.eq false) true
    simp only [conjTranspose_apply, rhs, Bool.not_false, Bool.not_true, pauliZBit_true, hY0,
      Matrix.mul_apply, Fintype.sum_bool, zRot_apply, pauliZ_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, pauliY_apply, hpi2, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      neg_mul, mul_neg, neg_neg, Complex.star_def, map_add, map_neg, map_mul, map_inv₀,
      map_ofNat, Complex.conj_I] at h01
    ring_nf at h01
    rw [Complex.I_sq] at h01
    norm_num at h01
  · simp only [rhs, Bool.not_false, pauliZBit_true, hY0, zRot_zero, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
      pauliZ_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliY_apply,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, smul_eq_mul]
    norm_num

section GeneralStabReduction

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Single-qubit state prepared by the client in `π_C^{g, PS}` for Pauli label `p`, angle index
`θ ∈ Fin 8`, and `Z`-basis choice `rZ ∈ Bool` (`main.tex:516, 762, 780`). -/
noncomputable def stabPSPrepQubit (p : SinglePauli) (θ : Fin 8) (rZ : Bool) :
    Matrix Bool Bool ℂ :=
  match p with
  | .I => (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)
  | .Z => pauliEigProj .Z rZ
  | .X => zRot (bfkAngle θ) * pauliEigProj .X false * (zRot (bfkAngle θ))ᴴ
  | .Y => zRot (bfkAngle θ) * pauliEigProj .Y false * (zRot (bfkAngle θ))ᴴ

/-- Every single-qubit state prepared by the client in `π_C^{g, PS}` has unit trace. -/
theorem trace_stabPSPrepQubit (p : SinglePauli) (θ : Fin 8) (rZ : Bool) :
    (stabPSPrepQubit p θ rZ).trace = 1 := by
  have hz : (zRot (bfkAngle θ))ᴴ * zRot (bfkAngle θ) = 1 := by
    rw [zRot_conjTranspose, ← zRot_add, neg_add_cancel, zRot_zero]
  cases p
  · simp [stabPSPrepQubit, Matrix.trace, Matrix.diag_apply]
  · rw [stabPSPrepQubit, trace_mul_cycle, hz, Matrix.one_mul]
    simp only [pauliEigProj_X, ketPlusProj_apply, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    norm_num
  · rw [stabPSPrepQubit, trace_mul_cycle, hz, Matrix.one_mul]
    simp only [pauliEigProj_Y, ketPlusProj_apply, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    norm_num
  · cases rZ <;>
      simp [stabPSPrepQubit, pauliEigProj_Z, pureState_apply, ket_apply, Matrix.trace,
        Matrix.diag_apply]

/-- Unnormalized single-qubit post-measurement state received by the server under Simulator 3
(`sim:S`, `main.tex:763-777`) when the client in `π_C^{g, RM'}` measures half `n` of the EPR pair
in `p` with outcome `m` (averaged over dummy `m ∈ Bool` with weight `1/2` when `p = I`). -/
@[expose] noncomputable def simSEprPostQubit (p : SinglePauli) (m : Bool) (θ : Fin 8) :
    Matrix Bool Bool ℂ :=
  partialTraceLeft
    (((if p = .I then (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) else pauliEigProj p m) ⊗ₖ
        zRot (bfkAngle θ)) *
      pureState bell * ((1 : Matrix Bool Bool ℂ) ⊗ₖ (zRot (bfkAngle θ))ᴴ))

/-- Unnormalized single-qubit post-measurement state under composite simulator `σ'_S ∘ σ_S`
(`main.tex:778, 787`), where `σ'_S` blindly applies `Z^{s_n}` to half `n` before handing it to
`π_C^{g, RM}`. -/
@[expose] noncomputable def simSPrimeEprPostQubit (p : SinglePauli) (m s : Bool) (θ : Fin 8) :
    Matrix Bool Bool ℂ :=
  partialTraceLeft
    (((pauliZBit s * (if p = .I then (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)
          else pauliEigProj p m) * pauliZBit s) ⊗ₖ zRot (bfkAngle θ)) *
      pureState bell * ((1 : Matrix Bool Bool ℂ) ⊗ₖ (zRot (bfkAngle θ))ᴴ))

/-- Joint `(client_accept, server_view)` state of the real `PS` stabilizer-testing protocol
`π_C^{g, PS}` interacting with an arbitrary adaptive server instrument `𝒜` (`main.tex:787`). -/
noncomputable def stabPSJointState (σ : V → SinglePauli)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  ((32 ^ Fintype.card V : ℂ)⁻¹) •
    ∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
      pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then rZ n else s' n ^^ r' n))) ⊗ₖ
        𝒜 (fun n => θ n + if r' n then 4 else 0) s'
          (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n))

theorem stabPSJointState_eq_sum (σ : V → SinglePauli)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    stabPSJointState σ 𝒜 =
      ((32 ^ Fintype.card V : ℂ)⁻¹) •
        ∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
          pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then rZ n else s' n ^^ r' n))) ⊗ₖ
            𝒜 (fun n => θ n + if r' n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n)) := by
  rfl

/-- Joint `(client_accept, server_view)` state of the intermediate `RM'` protocol interacting with
Simulator 3 (`π_C^{g, RM'} QC σ_S`, `main.tex:778, 787`). -/
@[expose] noncomputable def stabRMPrimeSimJointState (σ : V → SinglePauli)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  ((16 ^ Fintype.card V : ℂ)⁻¹) •
    ∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
      pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then m n else m n ^^ (s' n ^^ b n)))) ⊗ₖ
        𝒜 (fun n => θ n + if b n then 4 else 0) s'
          (tensorOp fun n => simSEprPostQubit (σ n) (m n) (θ n))

/-- Joint `(client_accept, server_view)` state of the original `RM` protocol interacting with the
composite simulator `σ'_S ∘ σ_S` (`π_C^{g, RM} QC (σ'_S ∘ σ_S)`, `main.tex:778, 787`). -/
@[expose] noncomputable def stabRMSimPrimeJointState (σ : V → SinglePauli)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  ((16 ^ Fintype.card V : ℂ)⁻¹) •
    ∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
      pureState (ket (!(∑ n ∈ stabSupp σ, m n))) ⊗ₖ
        𝒜 (fun n => θ n + if b n then 4 else 0) s'
          (tensorOp fun n => simSPrimeEprPostQubit (σ n) (m n) (s' n ^^ b n) (θ n))

theorem simSPrimeEprPostQubit_eq (p : SinglePauli) (m s : Bool) (θ : Fin 8) :
    simSPrimeEprPostQubit p m s θ =
      simSEprPostQubit p (if p = .X ∨ p = .Y then m ^^ s else m) θ := by
  simp only [simSPrimeEprPostQubit, simSEprPostQubit]
  congr 4
  by_cases hI : p = .I
  · subst hI
    simp [pauliZBit_mul_self]
  · simp only [hI, ↓reduceIte]
    cases s
    · simp
    · simpa [pauliZBit_true] using pauliEigProj_conj_pauliZ (p := p) m

/-- Helper: involutive coordinate-wise XOR reindexing on `V → Bool`. -/
theorem sum_xor_shift_bool {M : Type*} [AddCommMonoid M] (mask : V → Bool)
    (f : (V → Bool) → M) :
    ∑ m : V → Bool, f (fun n => m n ^^ mask n) = ∑ m : V → Bool, f m := by
  let e : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun m n => m n ^^ mask n
      invFun := fun m n => m n ^^ mask n
      left_inv := fun m => by funext n; simp
      right_inv := fun m => by funext n; simp }
  exact Equiv.sum_comp e f

/-- Helper: involutive coordinate-wise `+4` reindexing on `V → Fin 8`. -/
theorem sum_add4_shift_fin8 {M : Type*} [AddCommMonoid M] (mask : V → Bool)
    (f : (V → Fin 8) → M) :
    ∑ θ : V → Fin 8, f (fun n => θ n + if mask n then 4 else 0) = ∑ θ : V → Fin 8, f θ := by
  let e : (V → Fin 8) ≃ (V → Fin 8) :=
    { toFun := fun θ n => θ n + if mask n then 4 else 0
      invFun := fun θ n => θ n + if mask n then 4 else 0
      left_inv := fun θ => by
        funext n; have h44 : (4 : Fin 8) + 4 = 0 := by decide
        cases h : mask n <;> simp [h, add_assoc, h44]
      right_inv := fun θ => by
        funext n; have h44 : (4 : Fin 8) + 4 = 0 := by decide
        cases h : mask n <;> simp [h, add_assoc, h44] }
  exact Equiv.sum_comp e f

/-- **Second equality of the `ε = 0` reduction (`π_C^{g, RM'} QC σ_S = π_C^{g, RM} QC (σ'_S ∘ σ_S)`,
`main.tex:778, 787`)**: holds for EVERY Pauli string `σ` and EVERY adaptive server instrument `𝒜`,
where `σ'_S` blindly applies `Z_n^{s_n}` without knowing `σ`. -/
theorem stabRMPrimeSimJointState_eq_stabRMSimPrimeJointState (σ : V → SinglePauli)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    stabRMPrimeSimJointState σ 𝒜 = stabRMSimPrimeJointState σ 𝒜 := by
  simp only [stabRMPrimeSimJointState, stabRMSimPrimeJointState]
  congr 1
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [← sum_xor_shift_bool (fun n => if σ n = .X ∨ σ n = .Y then s' n ^^ b n else false)]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2
  · congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    have hne : σ n ≠ .I := (Finset.mem_filter.mp hn).2
    cases hσ : σ n
    · exact absurd hσ hne
    · simp [hσ]
    · simp [hσ]
    · simp [hσ]
  · congr 1
    funext n
    rw [simSPrimeEprPostQubit_eq]
    by_cases hXY : σ n = .X ∨ σ n = .Y <;> simp [hXY]

/-- Angle-flip bit induced by Simulator 3's EPR measurement for Pauli label `p` and outcome `m`. -/
def yFlipBit (p : SinglePauli) (m : Bool) : Bool :=
  match p with
  | .X => m
  | .Y => !m
  | _ => false

@[simp] theorem yFlipBit_X (m : Bool) : yFlipBit .X m = m := by rfl
@[simp] theorem yFlipBit_Y (m : Bool) : yFlipBit .Y m = !m := by rfl
@[simp] theorem yFlipBit_Z (m : Bool) : yFlipBit .Z m = false := by rfl
@[simp] theorem yFlipBit_I (m : Bool) : yFlipBit .I m = false := by rfl

theorem simSEprPostQubit_eq_half_prep (p : SinglePauli) (m : Bool) (θ : Fin 8) :
    simSEprPostQubit p m θ =
      (2⁻¹ : ℂ) • stabPSPrepQubit p (θ + if yFlipBit p m then 4 else 0) m := by
  cases p
  · simp only [simSEprPostQubit, ↓reduceIte, stabPSPrepQubit]
    rw [smul_kronecker, Matrix.smul_mul, Matrix.smul_mul]
    have hpt : partialTraceLeft ((2⁻¹ : ℂ) •
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ zRot (bfkAngle θ)) * pureState bell *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ (zRot (bfkAngle θ))ᴴ))) =
        (2⁻¹ : ℂ) • partialTraceLeft
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ zRot (bfkAngle θ)) * pureState bell *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ (zRot (bfkAngle θ))ᴴ)) := by
      ext i j; simp [partialTraceLeft_apply]; ring
    rw [hpt]
    have hI := epr_partialTrace_all_paulis .I m (bfkAngle θ)
    simpa [pauliEigProj_I] using congrArg ((2⁻¹ : ℂ) • ·) hI
  · cases m
    · rw [simSEprPostQubit]
      simp only [reduceCtorEq, ↓reduceIte, yFlipBit, Bool.false_eq_true, add_zero, stabPSPrepQubit]
      exact epr_partialTrace_all_paulis .X false (bfkAngle θ)
    · simp only [simSEprPostQubit, reduceCtorEq, ↓reduceIte, yFlipBit, stabPSPrepQubit]
      rw [epr_partialTrace_all_paulis .X true (bfkAngle θ), zRot_bfkAngle_add_four,
        conjTranspose_mul, pauliZ_isHermitian.eq]
      dsimp only
      congr 1
      have hX : pauliZ * pauliEigProj .X false * pauliZ = pauliEigProj .X true := by
        simpa using pauliEigProj_conj_pauliZ (p := .X) false
      rw [← hX]
      simp only [Matrix.mul_assoc]
  · cases m
    · simp only [simSEprPostQubit, reduceCtorEq, ↓reduceIte, yFlipBit, Bool.not_false,
        stabPSPrepQubit]
      rw [epr_partialTrace_all_paulis .Y false (bfkAngle θ), zRot_bfkAngle_add_four,
        conjTranspose_mul, pauliZ_isHermitian.eq]
      dsimp only
      congr 1
      have hY : pauliZ * pauliEigProj .Y false * pauliZ = pauliEigProj .Y true := by
        simpa using pauliEigProj_conj_pauliZ (p := .Y) false
      rw [Bool.not_false, ← hY]
      simp only [Matrix.mul_assoc]
    · rw [simSEprPostQubit]
      simp only [reduceCtorEq, ↓reduceIte, yFlipBit, Bool.not_true, Bool.false_eq_true, add_zero,
        stabPSPrepQubit]
      exact epr_partialTrace_all_paulis .Y true (bfkAngle θ)
  · simp only [simSEprPostQubit, reduceCtorEq, ↓reduceIte, stabPSPrepQubit]
    exact epr_partialTrace_all_paulis .Z m (bfkAngle θ)

/-- **First equality of the `ε = 0` reduction (`π_C^{g, PS} QC = π_C^{g, RM'} QC σ_S`,
`main.tex:361, 786-787`)**: for every Pauli string `σ` with an even number of `Y` sites (in
particular, every graph-state stabilizer via `even_card_pauliY_of_stabilizer`) and every adaptive
dishonest server instrument `𝒜`, the real `PS` joint state equals the `sim:S`-simulated `RM'`
joint state identically. -/
theorem stabPSJointState_eq_stabRMPrimeSimJointState (σ : V → SinglePauli)
    (hevenY : Even (Finset.univ.filter fun n => σ n = .Y).card)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    stabPSJointState σ 𝒜 = stabRMPrimeSimJointState σ 𝒜 := by
  simp only [stabPSJointState, stabRMPrimeSimJointState]
  have hpow : ((32 ^ Fintype.card V : ℂ)⁻¹) =
      ((16 ^ Fintype.card V : ℂ)⁻¹) * ((2 ^ Fintype.card V : ℂ)⁻¹) := by
    rw [← mul_inv, ← mul_pow]; norm_num
  have htensor_half (m : V → Bool) (θ : V → Fin 8) :
      tensorOp (fun n => simSEprPostQubit (σ n) (m n) (θ n)) =
        ((2 ^ Fintype.card V : ℂ)⁻¹) •
          tensorOp (fun n => stabPSPrepQubit (σ n)
            (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n)) := by
    ext x y
    simp_rw [simSEprPostQubit_eq_half_prep]
    simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, inv_pow]
  have hparity (m s' b : V → Bool) :
      (∑ n ∈ stabSupp σ, if σ n = .Z then m n else m n ^^ (s' n ^^ b n)) =
        ∑ n ∈ stabSupp σ,
          if σ n = .Z then m n else s' n ^^ (b n ^^ yFlipBit (σ n) (m n)) := by
    have hpt (n : V) (hn : n ∈ stabSupp σ) :
        (if σ n = .Z then m n else m n ^^ (s' n ^^ b n)) =
          (if σ n = .Z then m n else s' n ^^ (b n ^^ yFlipBit (σ n) (m n))) +
            if σ n = .Y then true else false := by
      have hne : σ n ≠ .I := (Finset.mem_filter.mp hn).2
      cases hσ : σ n
      · exact absurd hσ hne
      · simp only [yFlipBit]
        cases m n <;> cases s' n <;> cases b n <;> rfl
      · simp only [↓reduceIte, yFlipBit]
        cases m n <;> cases s' n <;> cases b n <;> rfl
      · simp only [↓reduceIte]
        exact (add_zero _).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have hYsum : (∑ n ∈ stabSupp σ, if σ n = .Y then (true : Bool) else 0) = false := by
      rw [← Finset.sum_filter]
      have hfilt : (stabSupp σ).filter (fun n => σ n = .Y) =
          Finset.univ.filter (fun n => σ n = .Y) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, stabSupp, and_iff_right_iff_imp]
        intro h; rw [h]; decide
      rw [hfilt]
      exact sum_true_eq_false_of_even_card _ hevenY
    change _ + (∑ n ∈ stabSupp σ, if σ n = .Y then (true : Bool) else 0) = _
    rw [hYsum]
    exact add_zero _
  have hR_rew :
      ((16 ^ Fintype.card V : ℂ)⁻¹) •
        ∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
          pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then m n else m n ^^ (s' n ^^ b n)))) ⊗ₖ
            𝒜 (fun n => θ n + if b n then 4 else 0) s'
              (tensorOp fun n => simSEprPostQubit (σ n) (m n) (θ n)) =
      ((32 ^ Fintype.card V : ℂ)⁻¹) •
        ∑ m : V → Bool, ∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ s' : V → Bool,
          pureState (ket (!(∑ n ∈ stabSupp σ,
              if σ n = .Z then m n else s' n ^^ (b n ^^ yFlipBit (σ n) (m n))))) ⊗ₖ
            𝒜 (fun n => (θ n + if yFlipBit (σ n) (m n) then 4 else 0) +
                if (b n ^^ yFlipBit (σ n) (m n)) then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n)
                (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n)) := by
    simp_rw [htensor_half, map_smul, kronecker_smul, ← Finset.smul_sum, smul_smul, ← hpow]
    congr 1
    have hsw1 : ∀ θ : V → Fin 8,
        (∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
          pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then m n else m n ^^ (s' n ^^ b n)))) ⊗ₖ
            𝒜 (fun n => θ n + if b n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n)
                (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n))) =
        ∑ m : V → Bool, ∑ b : V → Bool, ∑ s' : V → Bool,
          pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then m n else m n ^^ (s' n ^^ b n)))) ⊗ₖ
            𝒜 (fun n => θ n + if b n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n)
                (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n)) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun θ _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [hparity m s' b]
    have hδ : (fun n => θ n + if b n then 4 else 0) =
        fun n => (θ n + if yFlipBit (σ n) (m n) then 4 else 0) +
          if (b n ^^ yFlipBit (σ n) (m n)) then 4 else 0 :=
      funext fun n => (fin8_add_four_bit_cancel (θ n) (b n) (yFlipBit (σ n) (m n))).symm
    rw [hδ]
  rw [hR_rew]
  congr 1
  have hL_sw :
      (∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
        pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then rZ n else s' n ^^ r' n))) ⊗ₖ
          𝒜 (fun n => θ n + if r' n then 4 else 0) s'
            (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n))) =
      ∑ rZ : V → Bool, ∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ s' : V → Bool,
        pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then rZ n else s' n ^^ r' n))) ⊗ₖ
          𝒜 (fun n => θ n + if r' n then 4 else 0) s'
            (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n)) := by
    have h1 : ∀ θ : V → Fin 8,
        (∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
          pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then rZ n else s' n ^^ r' n))) ⊗ₖ
            𝒜 (fun n => θ n + if r' n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n))) =
        ∑ rZ : V → Bool, ∑ r' : V → Bool, ∑ s' : V → Bool,
          pureState (ket (!(∑ n ∈ stabSupp σ, if σ n = .Z then rZ n else s' n ^^ r' n))) ⊗ₖ
            𝒜 (fun n => θ n + if r' n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n)) :=
      fun _ => Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hL_sw]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sum_add4_shift_fin8 (fun n => yFlipBit (σ n) (m n))]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← sum_xor_shift_bool (fun n => yFlipBit (σ n) (m n))]

/-- **Headline Theorem (Section 3.1 Summary & Appendix B, `main.tex:361, 787`)**:
For any graph `G`, any `+1`-stabilizer `σ` of `|G⟩`, and any adaptive dishonest server instrument
`𝒜`, the `PS` stabilizer test `π_C^{g, PS} QC` is perfectly indistinguishable (`ε = 0`) from the
`RM` stabilizer test composed with the universal simulator `σ'_S ∘ σ_S`
(`π_C^{g, RM} QC (σ'_S ∘ σ_S)`), and yields `0`-error `SecureConstruction` in
`quantumChannelACSystem`. -/
theorem stabPS_ac_secure_reduction {In : Type*} [Fintype In] [DecidableEq In] [Nonempty In]
    [Fintype E] [DecidableEq E]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → SinglePauli)
    (hstab : tensorOp (fun n => singlePauliMat (σ n)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ]
      (Matrix In In ℂ →ₗ[ℂ] Matrix E E ℂ))
    (chPS chRMSim : CPTPMap In (Bool × E))
    (hPS : ∀ ρ, chPS.apply ρ = stabPSJointState σ (fun δ s' => (𝒜 δ s').flip ρ))
    (hRMSim : ∀ ρ, chRMSim.apply ρ = stabRMSimPrimeJointState σ (fun δ s' => (𝒜 δ s').flip ρ)) :
    let A := quantumChannelACSystem Bool In (Bool × E)
    let R_real : FilteredResource A := ⟨chPS, fun S => A.idConv S⟩
    let S_ideal : FilteredResource A := ⟨chRMSim, fun S => A.idConv S⟩
    SecureConstruction A R_real S_ideal {true} (Protocol.id A) 0 :=
  quantumChannelACSystem_secureConstruction_zero_of_apply_eq {true} chPS chRMSim fun ρ => by
    rw [hPS ρ, hRMSim ρ,
      stabPSJointState_eq_stabRMPrimeSimJointState σ (even_card_pauliY_of_stabilizer G σ hstab),
      stabRMPrimeSimJointState_eq_stabRMSimPrimeJointState σ]

end GeneralStabReduction

end AppendixBReduction

end Papers.arxiv_2506_21988
