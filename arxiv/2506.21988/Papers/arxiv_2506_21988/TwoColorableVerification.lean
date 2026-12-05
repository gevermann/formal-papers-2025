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

public import Papers.arxiv_2506_21988.StabilizerTesting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Protocol 2 (`proto:StabPS`): Two-Colorable Graph-State Verification in `PS` (Appendix B)

This module formalizes Protocol 2 (`proto:StabPS`, Appendix B of `arXiv:2506.21988`,
`main.tex:704-778`), the prepare-and-send translation of Hayashi–Morimae (`[HM15]`) two-colorable
graph-state verification:

* Repaired per-generator stabilizer acceptance check `hm15AcceptCheck` (repairing the literal
  global parity check in `main.tex:749`).
* Exact outcome-distribution equivalence `hm15PSOutcomeProb_eq_hm15RMOutcomeProb` and closed form
  `hm15RMOutcomeProb_eq`.
* Probability-`1` honest acceptance `hm15PS_honest_accept`.
* Exact `ε = 0` composable reduction `hm15PSJointState_eq_hm15RMSimJointState` and
  `hm15PS_ac_secure_reduction` (`π_C^{StabPS} QC = π_C^{HM15} QC (σ'_S ∘ σ_S)`).
* Formalization Note counterexample `stabPS_globalParity_honest_abort`: on the 3-vertex path
  `P₃`, the literal global parity check aborts an honest server with probability `1/2`.

## Main definitions

* `Papers.arxiv_2506_21988.IsProperTwoColoring`, `hm15Pattern`, `hm15AcceptCheck`:
  proper 2-coloring, `[HM15]` test pattern, and per-generator acceptance check.
* `Papers.arxiv_2506_21988.hm15RMOutcomeProb`, `hm15PSOutcomeProb`: honest test distributions.
* `Papers.arxiv_2506_21988.hm15PSJointState`, `hm15RMSimJointState`: joint states under
  arbitrary adaptive dishonest server instruments.

## Main results

* `Papers.arxiv_2506_21988.hm15PSOutcomeProb_eq_hm15RMOutcomeProb`: `PS` = `RM` outcome law.
* `Papers.arxiv_2506_21988.hm15PS_honest_accept`: honest server passes with probability `1`.
* `Papers.arxiv_2506_21988.hm15PSJointState_eq_hm15RMSimJointState`,
  `hm15PS_ac_secure_reduction`: exact `ε = 0` composable reduction to `[HM15]`.
* `Papers.arxiv_2506_21988.stabPS_globalParity_honest_abort`: `P₃` counterexample (`1/2` abort).
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

section Protocol2HM15

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Proper 2-coloring `B ∪ W = V` of a graph `G` (`main.tex:736`): adjacent vertices receive
distinct colors (`false` for `B`, `true` for `W`). -/
@[expose] def IsProperTwoColoring (G : SimpleGraph V) (col : V → Bool) : Prop :=
  ∀ u v : V, G.Adj u v → col u ≠ col v

/-- Pauli measurement pattern for an `[HM15]` test round of type `c : Bool` (`c = false` is `T₁`:
`B` measured in `Z`, `W` in `X`; `c = true` is `T₂`: `W` in `Z`, `B` in `X`; `main.tex:742-743`). -/
@[expose] def hm15Pattern (col : V → Bool) (c : Bool) (n : V) : SinglePauli :=
  if col n = c then .Z else .X

/-- **Repaired Protocol 2 per-generator acceptance check** (`[HM15]`, repairing `main.tex:749`):
every `X`-measured vertex `w` (`col w ≠ c`) must satisfy `r_w = ⨁_{u ∈ N_G(w)} r_u`. -/
@[expose] def hm15AcceptCheck (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool) (r : V → Bool) : Bool :=
  decide (∀ w : V, col w ≠ c → r w = ∑ u ∈ G.neighborFinset w, r u)

/-- Full-vertex outcome probability for an `[HM15]` test round in `RM` on `|G⟩`. -/
noncomputable def hm15RMOutcomeProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool) (r : V → Bool) : ℂ :=
  (tensorOp (fun n => pauliEigProj (hm15Pattern col c n) (r n)) * pureState (graphState G)).trace

/-- Full-vertex outcome probability for an `[HM15]` test round in `PS` on `|G⟩`. -/
noncomputable def hm15PSOutcomeProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool) (r : V → Bool) : ℂ :=
  ((2 ^ (Finset.univ.filter fun n => col n = c).card : ℂ)⁻¹) *
    (tensorOp (fun n =>
        if col n = c then 1 else pauliZBit (r n) * ketPlusProj 0 * pauliZBit (r n)) *
      (czGraphUnitary G *
        tensorOp (fun n => if col n = c then pauliEigProj .Z (r n) else pauliEigProj .X false) *
        czGraphUnitary G)).trace

theorem hm15PSOutcomeProb_eq_hm15RMOutcomeProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool) (r : V → Bool) :
    hm15PSOutcomeProb G col c r = hm15RMOutcomeProb G col c r := by
  let σ := hm15Pattern col c
  have hsupp : stabSupp σ = Finset.univ := by
    ext n; simp only [mem_stabSupp, Finset.mem_univ, iff_true, σ, hm15Pattern]
    split_ifs <;> decide
  have hZsupp : stabZSupp σ = Finset.univ.filter fun n => col n = c := by
    ext n; simp only [mem_stabZSupp, Finset.mem_filter, Finset.mem_univ, true_and, σ, hm15Pattern]
    split_ifs with h <;> simp [h]
  let r' : stabSupp σ → Bool := fun v => r v.1
  have hext : extSuppOutcome σ r' = r := by
    funext n
    have hn : n ∈ stabSupp σ := by rw [hsupp]; exact Finset.mem_univ n
    rw [extSuppOutcome_of_mem σ r' hn]
  have h := stabPSOutcomeProb_eq_stabRMOutcomeProb G σ r'
  have hRM : stabRMOutcomeProb G σ r' = hm15RMOutcomeProb G col c r := by
    rw [stabRMOutcomeProb_eq_trace, hm15RMOutcomeProb]
    have hM : tensorOp (fun n => if h : n ∈ stabSupp σ then pauliEigProj (σ n) (r' ⟨n, h⟩) else 1) =
        tensorOp (fun n => pauliEigProj (hm15Pattern col c n) (r n)) := by
      congr 1; funext n
      have hn : n ∈ stabSupp σ := by rw [hsupp]; exact Finset.mem_univ n
      simp [hn, r', σ]
    rw [hM]
  have hPS : stabPSOutcomeProb G σ r' = hm15PSOutcomeProb G col c r := by
    rw [stabPSOutcomeProb_eq_trace, hm15PSOutcomeProb, hZsupp, hext]
    have hM1 : tensorOp (fun n => if n ∈ stabSupp σ ∧ σ n ≠ .Z then
          pauliZBit (r n) * ketPlusProj 0 * pauliZBit (r n) else 1) =
        tensorOp (fun n => if col n = c then 1
          else pauliZBit (r n) * ketPlusProj 0 * pauliZBit (r n)) := by
      congr 1; funext n
      have hn : n ∈ stabSupp σ := by rw [hsupp]; exact Finset.mem_univ n
      by_cases hc : col n = c <;> simp [hn, σ, hm15Pattern, hc]
    have hM2 : tensorOp (fun n => if n ∈ stabSupp σ then stabEtaProj σ r n
          else (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) =
        tensorOp (fun n => if col n = c then pauliEigProj .Z (r n) else pauliEigProj .X false) := by
      congr 1; funext n
      have hn : n ∈ stabSupp σ := by rw [hsupp]; exact Finset.mem_univ n
      by_cases hc : col n = c
      · have hZ : σ n = .Z := by simp [σ, hm15Pattern, hc]
        simp only [hn, hc, ↓reduceIte]
        exact stabEtaProj_of_Z hZ
      · have hX : σ n = .X := by simp [σ, hm15Pattern, hc]
        have hneZ : σ n ≠ .Z := by rw [hX]; decide
        simp only [hn, hc, ↓reduceIte]
        rw [stabEtaProj_of_ne_Z hneZ, hX]
    rw [hM1, hM2]
  rw [← hPS, h, hRM]

private theorem trace_ketPlusProj_zero_pi :
    (ketPlusProj 0 * ketPlusProj Real.pi).trace = 0 := by
  have hp : ketPlusProj Real.pi = pauliZ * ketPlusProj 0 * pauliZ := by
    simpa using (pauliZ_mul_ketPlusProj 0).symm
  rw [hp, show ketPlusProj 0 * (pauliZ * ketPlusProj 0 * pauliZ) =
      ketPlusProj 0 * pauliZ * ketPlusProj 0 * pauliZ by simp only [Matrix.mul_assoc]]
  have hz := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .Z .Z
  rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_Z] at hz
  simpa using hz

/-- Exact formula for the `[HM15]` outcome probability on any properly 2-colored graph `G`:
equals `2^{-|V_Z|}` if every `X`-vertex satisfies its stabilizer parity check
`r_w = ⨁_{u ∈ N_G(w)} r_u`, and `0` otherwise. -/
theorem hm15RMOutcomeProb_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {col : V → Bool} (hcol : IsProperTwoColoring G col) (c : Bool) (r : V → Bool) :
    hm15RMOutcomeProb G col c r =
      if hm15AcceptCheck G col c r = true then
        ((2 ^ (Finset.univ.filter fun n => col n = c).card : ℂ)⁻¹)
      else 0 := by
  rw [← hm15PSOutcomeProb_eq_hm15RMOutcomeProb, hm15PSOutcomeProb]
  let D : Finset V := Finset.univ.filter fun n => col n = c
  let T : Finset V := Finset.univ.filter fun n => col n ≠ c
  have hdisj : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro v hvT hvD
    exact (Finset.mem_filter.mp hvT).2 (Finset.mem_filter.mp hvD).2
  have hiso : ∀ t ∈ T, ∀ u : V, G.Adj t u → u ∈ D := by
    intro t ht u hadj
    have htc : col t ≠ c := (Finset.mem_filter.mp ht).2
    have hne : col t ≠ col u := hcol t u hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases h1 : col t <;> cases h2 : col u <;> cases c <;> simp_all
  have hbreak := czGraphUnitary_break_isolated G D T hdisj hiso r (fun _ => pauliEigProj .X false)
  have hRHS_eq :
      czGraphUnitary G *
        tensorOp (fun n => if col n = c then pauliEigProj .Z (r n) else pauliEigProj .X false) *
        czGraphUnitary G =
      tensorOp (fun n =>
        if col n = c then pauliEigProj .Z (r n)
        else pauliZBit (dummyNeighborParity G D r n) * pauliEigProj .X false *
          pauliZBit (dummyNeighborParity G D r n)) := by
    have hL :
        tensorOp (fun n => if col n = c then pauliEigProj .Z (r n) else pauliEigProj .X false) =
        tensorOp (fun n => if n ∈ D then pauliEigProj .Z (r n)
          else if n ∈ T then pauliEigProj .X false else 1) := by
      congr 1; funext n
      by_cases h : col n = c <;> simp [D, T, h]
    rw [hL, hbreak]
    congr 1; funext n
    by_cases h : col n = c <;> simp [D, T, h]
  rw [hRHS_eq, tensorOp_mul, tensorOp_trace]
  have hsite (n : V) :
      ((if col n = c then (1 : Matrix Bool Bool ℂ)
          else pauliZBit (r n) * ketPlusProj 0 * pauliZBit (r n)) *
        (if col n = c then pauliEigProj .Z (r n)
          else pauliZBit (dummyNeighborParity G D r n) * pauliEigProj .X false *
            pauliZBit (dummyNeighborParity G D r n))).trace =
      if col n = c then (1 : ℂ)
      else if r n = ∑ u ∈ G.neighborFinset n, r u then 1 else 0 := by
    by_cases hc : col n = c
    · simp only [hc, ↓reduceIte, Matrix.one_mul, pauliEigProj_Z]
      exact (isDensityMatrix_pureState (norm_ket (r n))).trace_eq_one
    · simp only [hc, ↓reduceIte, pauliEigProj_X, Bool.false_eq_true]
      have hpar : dummyNeighborParity G D r n = ∑ u ∈ G.neighborFinset n, r u := by
        rw [dummyNeighborParity_eq_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, D, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun hadj => ⟨(Finset.mem_filter.mp (hiso n
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩) u hadj)).2, hadj⟩⟩
      rw [hpar, pauliZBit_mul_ketPlusProj (r n) 0,
        pauliZBit_mul_ketPlusProj (∑ u ∈ G.neighborFinset n, r u) 0, zero_add, zero_add]
      cases h1 : r n <;> cases h2 : ∑ u ∈ G.neighborFinset n, r u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .I .I
        rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_I, Matrix.mul_one, Matrix.mul_one] at h
        simpa using h
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact trace_ketPlusProj_zero_pi
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [trace_mul_comm]
        exact trace_ketPlusProj_zero_pi
      · simp only [↓reduceIte]
        have h := trace_ketPlusProj_pauli_ketPlusProj_pauli Real.pi .I .I
        rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_I, Matrix.mul_one, Matrix.mul_one] at h
        simpa using h
  simp_rw [hsite]
  by_cases hacc : hm15AcceptCheck G col c r = true
  · simp only [hacc, ↓reduceIte]
    have hall : ∀ w : V, col w ≠ c → r w = ∑ u ∈ G.neighborFinset w, r u := by
      simpa [hm15AcceptCheck] using hacc
    have hprod1 : (∏ n : V, if col n = c then (1 : ℂ)
        else if r n = ∑ u ∈ G.neighborFinset n, r u then 1 else 0) = 1 :=
      Finset.prod_eq_one fun n _ => by
        by_cases hc : col n = c
        · simp [hc]
        · simp [hc, hall n hc]
    rw [hprod1, mul_one]
  · rw [ite_eq_right hacc]
    have hex : ∃ w : V, col w ≠ c ∧ r w ≠ ∑ u ∈ G.neighborFinset w, r u := by
      have hn : ¬ ∀ w : V, col w ≠ c → r w = ∑ u ∈ G.neighborFinset w, r u := by
        simpa [hm15AcceptCheck] using hacc
      push Not at hn
      exact hn
    obtain ⟨w, hwc, hwr⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hwc, hwr]), mul_zero]

/-- **Repaired Protocol 2 Honesty (`main.tex:761`)**: on any properly 2-colored graph `(G, col)`
and either test round type `c ∈ {false, true}`, an honest server passes the per-generator
stabilizer check `hm15AcceptCheck` with probability `1`. -/
theorem hm15PS_honest_accept (G : SimpleGraph V) [DecidableRel G.Adj]
    {col : V → Bool} (hcol : IsProperTwoColoring G col) (c : Bool) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => hm15AcceptCheck G col c r = true),
      hm15PSOutcomeProb G col c r = 1 := by
  simp_rw [hm15PSOutcomeProb_eq_hm15RMOutcomeProb, hm15RMOutcomeProb_eq G hcol c]
  have hsum :
      ∑ r ∈ Finset.univ.filter (fun r : V → Bool => hm15AcceptCheck G col c r = true),
        (if hm15AcceptCheck G col c r = true then
          ((2 ^ (Finset.univ.filter fun n => col n = c).card : ℂ)⁻¹) else 0) =
      ((Finset.univ.filter (fun r : V → Bool => hm15AcceptCheck G col c r = true)).card : ℂ) *
        ((2 ^ (Finset.univ.filter fun n => col n = c).card : ℂ)⁻¹) := by
    calc _ = ∑ _r ∈ Finset.univ.filter (fun r : V → Bool => hm15AcceptCheck G col c r = true),
            ((2 ^ (Finset.univ.filter fun n => col n = c).card : ℂ)⁻¹) :=
          Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_filter.mp hr).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  let D : Finset V := Finset.univ.filter fun n => col n = c
  have hcard : (Finset.univ.filter (fun r : V → Bool => hm15AcceptCheck G col c r = true)).card =
      2 ^ D.card := by
    have hbij : (Finset.univ.filter (fun r : V → Bool => hm15AcceptCheck G col c r = true)).card =
        Fintype.card (D → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun r _ d => r d.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : ∀ w, col w ≠ c → r₁ w = ∑ u ∈ G.neighborFinset w, r₁ u := by
          simpa [hm15AcceptCheck] using (Finset.mem_filter.mp hr₁).2
        have h2 : ∀ w, col w ≠ c → r₂ w = ∑ u ∈ G.neighborFinset w, r₂ u := by
          simpa [hm15AcceptCheck] using (Finset.mem_filter.mp hr₂).2
        funext v
        by_cases hv : col v = c
        · exact congr_fun heq ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        · rw [h1 v hv, h2 v hv]
          refine Finset.sum_congr rfl fun u hu => ?_
          have huD : col u = c := by
            have hne := hcol v u ((G.mem_neighborFinset v u).mp hu)
            cases hcv : col v <;> cases hcu : col u <;> cases c <;> simp_all
          exact congr_fun heq ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huD⟩⟩
      · intro f _
        let r : V → Bool := fun v =>
          if hv : col v = c then f ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
          else ∑ u ∈ G.neighborFinset v,
            if hu : col u = c then f ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩ else false
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [hm15AcceptCheck, decide_eq_true_eq]
          intro w hwc
          simp only [r, hwc, ↓reduceDIte]
          refine Finset.sum_congr rfl fun u hu => ?_
          have huD : col u = c := by
            have hne := hcol w u ((G.mem_neighborFinset w u).mp hu)
            cases hcw : col w <;> cases hcu : col u <;> cases c <;> simp_all
          simp [huD]
        · funext d
          have hd : col d.1 = c := (Finset.mem_filter.mp d.2).2
          simp [r, hd]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]

/-- Joint `(client_accept, server_view)` state of repaired Protocol 2 (`proto:StabPS`) in `PS`
for a test round of type `c`. -/
noncomputable def hm15PSJointState (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  ((32 ^ Fintype.card V : ℂ)⁻¹) •
    ∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
      pureState (ket (hm15AcceptCheck G col c fun n =>
          if col n = c then rZ n else s' n ^^ r' n)) ⊗ₖ
        𝒜 (fun n => θ n + if r' n then 4 else 0) s'
          (tensorOp fun n => stabPSPrepQubit (hm15Pattern col c n) (θ n) (rZ n))

theorem hm15PSJointState_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    hm15PSJointState G col c 𝒜 =
      ((32 ^ Fintype.card V : ℂ)⁻¹) •
        ∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
          pureState (ket (hm15AcceptCheck G col c fun n =>
              if col n = c then rZ n else s' n ^^ r' n)) ⊗ₖ
            𝒜 (fun n => θ n + if r' n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (hm15Pattern col c n) (θ n) (rZ n)) := by
  rfl

/-- Joint `(client_accept, server_view)` state of `[HM15]` in `RM` composed with universal
simulator `σ'_S ∘ σ_S` (`main.tex:778`). -/
@[expose] noncomputable def hm15RMSimJointState (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  ((16 ^ Fintype.card V : ℂ)⁻¹) •
    ∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
      pureState (ket (hm15AcceptCheck G col c m)) ⊗ₖ
        𝒜 (fun n => θ n + if b n then 4 else 0) s'
          (tensorOp fun n => simSPrimeEprPostQubit (hm15Pattern col c n) (m n) (s' n ^^ b n) (θ n))

/-- **Appendix B Protocol 2 Composable `ε = 0` Reduction (`main.tex:778`)**:
exact equality `π_C^{StabPS} QC = π_C^{HM15} QC (σ'_S ∘ σ_S)` for every 2-colored graph `(G, col)`,
test round type `c`, and arbitrary adaptive dishonest server instrument `𝒜`. -/
theorem hm15PSJointState_eq_hm15RMSimJointState (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool) (c : Bool)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    hm15PSJointState G col c 𝒜 = hm15RMSimJointState G col c 𝒜 := by
  let σ := hm15Pattern col c
  have hstep1 :
      hm15RMSimJointState G col c 𝒜 =
      ((16 ^ Fintype.card V : ℂ)⁻¹) •
        ∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
          pureState (ket (hm15AcceptCheck G col c fun n =>
              if col n = c then m n else m n ^^ (s' n ^^ b n))) ⊗ₖ
            𝒜 (fun n => θ n + if b n then 4 else 0) s'
              (tensorOp fun n => simSEprPostQubit (σ n) (m n) (θ n)) := by
    simp only [hm15RMSimJointState]
    refine congrArg (((16 ^ Fintype.card V : ℂ)⁻¹) • ·) ?_
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← sum_xor_shift_bool (fun n => if col n = c then false else s' n ^^ b n)]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine congrArg₂ (· ⊗ₖ ·) ?_ ?_
    · refine congrArg (fun b' => pureState (ket (hm15AcceptCheck G col c b'))) (funext fun n => ?_)
      by_cases hc : col n = c <;> simp [hc]
    · refine congrArg (𝒜 (fun n => θ n + if b n then 4 else 0) s')
        (congrArg tensorOp (funext fun n => ?_))
      rw [simSPrimeEprPostQubit_eq]
      by_cases hc : col n = c <;> simp [σ, hm15Pattern, hc]
  rw [hstep1, hm15PSJointState]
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
  simp_rw [htensor_half, map_smul, kronecker_smul, ← Finset.smul_sum, smul_smul, ← hpow]
  refine congrArg (((32 ^ Fintype.card V : ℂ)⁻¹) • ·) ?_
  have hL_sw :
      (∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
        pureState (ket (hm15AcceptCheck G col c fun n =>
            if col n = c then rZ n else s' n ^^ r' n)) ⊗ₖ
          𝒜 (fun n => θ n + if r' n then 4 else 0) s'
            (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n))) =
      ∑ rZ : V → Bool, ∑ θ : V → Fin 8, ∑ r' : V → Bool, ∑ s' : V → Bool,
        pureState (ket (hm15AcceptCheck G col c fun n =>
            if col n = c then rZ n else s' n ^^ r' n)) ⊗ₖ
          𝒜 (fun n => θ n + if r' n then 4 else 0) s'
            (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n)) := by
    have h1 : ∀ θ : V → Fin 8,
        (∑ r' : V → Bool, ∑ rZ : V → Bool, ∑ s' : V → Bool,
          pureState (ket (hm15AcceptCheck G col c fun n =>
              if col n = c then rZ n else s' n ^^ r' n)) ⊗ₖ
            𝒜 (fun n => θ n + if r' n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n))) =
        ∑ rZ : V → Bool, ∑ r' : V → Bool, ∑ s' : V → Bool,
          pureState (ket (hm15AcceptCheck G col c fun n =>
              if col n = c then rZ n else s' n ^^ r' n)) ⊗ₖ
            𝒜 (fun n => θ n + if r' n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n) (θ n) (rZ n)) :=
      fun _ => Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  have hR_sw :
      (∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
        pureState (ket (hm15AcceptCheck G col c fun n =>
            if col n = c then m n else m n ^^ (s' n ^^ b n))) ⊗ₖ
          𝒜 (fun n => θ n + if b n then 4 else 0) s'
            (tensorOp fun n => stabPSPrepQubit (σ n)
              (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n))) =
      ∑ m : V → Bool, ∑ θ : V → Fin 8, ∑ b : V → Bool, ∑ s' : V → Bool,
        pureState (ket (hm15AcceptCheck G col c fun n =>
            if col n = c then m n else m n ^^ (s' n ^^ b n))) ⊗ₖ
          𝒜 (fun n => θ n + if b n then 4 else 0) s'
            (tensorOp fun n => stabPSPrepQubit (σ n)
              (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n)) := by
    have h1 : ∀ θ : V → Fin 8,
        (∑ b : V → Bool, ∑ m : V → Bool, ∑ s' : V → Bool,
          pureState (ket (hm15AcceptCheck G col c fun n =>
              if col n = c then m n else m n ^^ (s' n ^^ b n))) ⊗ₖ
            𝒜 (fun n => θ n + if b n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n)
                (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n))) =
        ∑ m : V → Bool, ∑ b : V → Bool, ∑ s' : V → Bool,
          pureState (ket (hm15AcceptCheck G col c fun n =>
              if col n = c then m n else m n ^^ (s' n ^^ b n))) ⊗ₖ
            𝒜 (fun n => θ n + if b n then 4 else 0) s'
              (tensorOp fun n => stabPSPrepQubit (σ n)
                (θ n + if yFlipBit (σ n) (m n) then 4 else 0) (m n)) :=
      fun _ => Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hL_sw, hR_sw]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sum_add4_shift_fin8 (fun n => yFlipBit (σ n) (m n))]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← sum_xor_shift_bool (fun n => yFlipBit (σ n) (m n))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s' _ => ?_
  have hacc : (fun n => if col n = c then m n else s' n ^^ (b n ^^ yFlipBit (σ n) (m n))) =
      fun n => if col n = c then m n else m n ^^ (s' n ^^ b n) := by
    funext n
    by_cases hc : col n = c
    · simp [hc]
    · simp only [hc, ↓reduceIte, σ, hm15Pattern, yFlipBit_X]
      cases m n <;> cases s' n <;> cases b n <;> rfl
  have hδ : (fun n => (θ n + if yFlipBit (σ n) (m n) then 4 else 0) +
        if (b n ^^ yFlipBit (σ n) (m n)) then 4 else 0) =
      fun n => θ n + if b n then 4 else 0 :=
    funext fun n => fin8_add_four_bit_cancel (θ n) (b n) (yFlipBit (σ n) (m n))
  rw [hacc, hδ]

/-- **Protocol 2 AC `ε = 0` Composable Reduction** (`main.tex:778`). -/
theorem hm15PS_ac_secure_reduction {In : Type*} [Fintype In] [DecidableEq In] [Nonempty In]
    [Fintype E] [DecidableEq E]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → Bool) (c : Bool)
    (𝒜 : (V → Fin 8) → (V → Bool) → Matrix (V → Bool) (V → Bool) ℂ →ₗ[ℂ]
      (Matrix In In ℂ →ₗ[ℂ] Matrix E E ℂ))
    (chPS chRMSim : CPTPMap In (Bool × E))
    (hPS : ∀ ρ, chPS.apply ρ = hm15PSJointState G col c (fun δ s' => (𝒜 δ s').flip ρ))
    (hRMSim : ∀ ρ, chRMSim.apply ρ = hm15RMSimJointState G col c (fun δ s' => (𝒜 δ s').flip ρ)) :
    let A := quantumChannelACSystem Bool In (Bool × E)
    let R_real : FilteredResource A := ⟨chPS, fun S => A.idConv S⟩
    let S_ideal : FilteredResource A := ⟨chRMSim, fun S => A.idConv S⟩
    SecureConstruction A R_real S_ideal {true} (Protocol.id A) 0 :=
  quantumChannelACSystem_secureConstruction_zero_of_apply_eq {true} chPS chRMSim fun ρ => by
    rw [hPS ρ, hRMSim ρ, hm15PSJointState_eq_hm15RMSimJointState]

/-- **Formalization Note Counterexample (`main.tex:749`, Protocol 2 global parity check)**:
On the 3-vertex path graph `P₃` (`0 — 1 — 2`) with proper 2-coloring `B = {1}`, `W = {0, 2}`,
measuring `B` in `Z` and `W` in `X` (a `T₁` test round) on an honest graph state `|P₃⟩` produces
outcomes `r 0 = r 1 = r 2` with `Pr[r 1 = true] = 1/2`. Hence the literal global parity check
`⨁_{n ∈ V} r_n = 1` (`main.tex:749`) aborts an honest server with probability `1/2`, whereas the
per-generator check `hm15AcceptCheck` accepts with probability `1` (`hm15PS_honest_accept`). -/
theorem stabPS_globalParity_honest_abort :
    let P3 : SimpleGraph (Fin 3) :=
      { Adj := fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        symm := ⟨fun _ _ h => by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
        loopless := ⟨fun i h => by
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
    let col : Fin 3 → Bool := fun i => decide (i ≠ 1)
    IsProperTwoColoring P3 col ∧
      (∑ r ∈ Finset.univ.filter (fun r : Fin 3 → Bool => (∑ i : Fin 3, r i) = true),
        hm15PSOutcomeProb P3 col false r) = (2⁻¹ : ℂ) := by
  intro P3 col
  have hcol : IsProperTwoColoring P3 col := by
    intro u v hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨hcol, ?_⟩
  simp_rw [hm15PSOutcomeProb_eq_hm15RMOutcomeProb, hm15RMOutcomeProb_eq P3 hcol false]
  have hcard1 : (Finset.univ.filter fun n : Fin 3 => col n = false).card = 1 := by
    decide
  rw [hcard1, pow_one]
  let rTrue : Fin 3 → Bool := fun _ => true
  have hrTrue_acc : hm15AcceptCheck P3 col false rTrue = true := by
    simp only [hm15AcceptCheck, decide_eq_true_eq]
    intro w hw
    fin_cases w
    · have hnb : P3.neighborFinset 0 = {1} := by
        ext u; simp [SimpleGraph.mem_neighborFinset, P3]
      simp [hnb, rTrue]
    · exact absurd (by decide : col 1 = false) hw
    · have hnb : P3.neighborFinset 2 = {1} := by
        ext u; simp [SimpleGraph.mem_neighborFinset, P3]
      simp [hnb, rTrue]
  have hrTrue_par : (∑ i : Fin 3, rTrue i) = true := by
    rw [Fin.sum_univ_three]; rfl
  rw [Finset.sum_eq_single rTrue]
  · simp [hrTrue_acc]
  · intro r hr hne
    by_cases hacc : hm15AcceptCheck P3 col false r = true
    · exfalso
      have hall : ∀ w : Fin 3, col w ≠ false → r w = ∑ u ∈ P3.neighborFinset w, r u := by
        simpa [hm15AcceptCheck] using hacc
      have hnb0 : P3.neighborFinset 0 = {1} := by
        ext u; simp [SimpleGraph.mem_neighborFinset, P3]
      have hnb2 : P3.neighborFinset 2 = {1} := by
        ext u; simp [SimpleGraph.mem_neighborFinset, P3]
      have hr0 : r 0 = r 1 := by
        have := hall 0 (by decide); simpa [hnb0] using this
      have hr2 : r 2 = r 1 := by
        have := hall 2 (by decide); simpa [hnb2] using this
      have hpar : (∑ i : Fin 3, r i) = true := (Finset.mem_filter.mp hr).2
      rw [Fin.sum_univ_three, hr0, hr2] at hpar
      have hr1 : r 1 = true := by
        cases h : r 1
        · rw [h] at hpar; exact absurd hpar (by decide)
        · rfl
      apply hne
      funext i
      fin_cases i
      · exact hr0.trans hr1
      · exact hr1
      · exact hr2.trans hr1
    · simp [hacc]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ rTrue, hrTrue_par⟩) hnot

end Protocol2HM15

end Papers.arxiv_2506_21988
