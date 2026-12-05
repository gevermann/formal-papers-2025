module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Fedoriaka, "Quantum Circuits for
   Elementary Cellular Automata", arXiv:2501.06648, https://arxiv.org/abs/2501.06648. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06648.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reversibility Lemma and Elementary Quantum Circuit Synthesis (Section 3)

Formalizes the Lemma of Section 3 of Dmytro Fedoriaka, *Quantum Circuits for Elementary Cellular
Automata* (`arXiv:2501.06648`, `main.tex:90-94`): an ECA transition function
`F : {0,1}^N → {0,1}^N` can be implemented by a quantum circuit if and only if `F` is injective.

In addition to the unitary / permutation-matrix equivalence (`unitaryImplements_iff_injective`) and
the general `Cslib.Quantum.Circuit` equivalence (`circuitImplements_iff_injective`), we prove a
strong elementary-gate synthesis theorem (`elementaryCircuitImplements_iff_injective`) decomposing
every permutation of `{0,1}^N` explicitly into single-qubit unitaries and two-qubit `CNOT` gates
(matching the reference to Nielsen & Chuang §4.5 in `main.tex:92`) purely under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2501_06648.IsElementaryGate`: predicate for single-qubit gates and `CNOT`.
* `Papers.arxiv_2501_06648.IsElementaryCircuit`: predicate for circuits built solely from
  single-qubit gates and `CNOT`.

## Main results

* `Papers.arxiv_2501_06648.injective_of_unitaryImplements`: unitarity forces injectivity.
* `Papers.arxiv_2501_06648.permMatrix_eq_of_unitaryImplements`: any unitary implementing `F` is
  the permutation matrix of `F`.
* `Papers.arxiv_2501_06648.unitaryImplements_iff_injective`: unitary implementability iff
  injectivity (`main.tex:90-94`).
* `Papers.arxiv_2501_06648.circuitImplements_iff_injective`: quantum circuit implementability
  iff injectivity (`main.tex:90-94`).
* `Papers.arxiv_2501_06648.elementaryCircuitImplements_iff_injective`: implementability by an
  elementary `{1-qubit, CNOT}` circuit iff injectivity.
* `Papers.arxiv_2501_06648.eca_circuitImplements_iff_isReversible`: specialization to ECA
  transition functions (`main.tex:90`).
-/

public section

namespace Papers.arxiv_2501_06648

open Cslib.Quantum

/-- A placed gate is *elementary* if it is a single-qubit unitary or a two-qubit `CNOT` gate. -/
def IsElementaryGate {N : ℕ} (g : PlacedGate N) : Prop :=
  g.arity = 1 ∨ (∃ h : g.arity = 2, h ▸ g.gate = Gate.cnot)

/-- A quantum circuit is *elementary* if every gate in it is a single-qubit unitary or `CNOT`. -/
def IsElementaryCircuit {N : ℕ} (C : Circuit N) : Prop :=
  ∀ g ∈ C, IsElementaryGate g

/-- Every elementary circuit has all gates acting on at most 2 qubits. -/
theorem allGatesArityLe_two_of_isElementaryCircuit {N : ℕ} {C : Circuit N}
    (hC : IsElementaryCircuit C) : AllGatesArityLe 2 C := by
  rw [allGatesArityLe_iff]
  intro g hg
  rcases hC g hg with h1 | ⟨h2, _⟩ <;> omega

/-! ### Unitary / permutation-matrix characterization -/

/-- Basis states `ket a` are distinct for distinct bit strings `a`. -/
theorem ket_injective {N : ℕ} : Function.Injective (ket (ι := Fin N → Bool)) := by
  intro a b hab
  have h := congrArg (fun ψ : Qubits N ↦ ψ.ofLp a) hab
  simp only [ket_apply, ↓reduceIte] at h
  by_contra hne
  rw [ite_eq_right hne] at h
  exact one_ne_zero h

/-- If a unitary `U` implements `F`, then `F` is injective (`main.tex:94`). -/
theorem injective_of_unitaryImplements {N : ℕ} {U : Matrix.unitaryGroup (Fin N → Bool) ℂ}
    {F : (Fin N → Bool) → (Fin N → Bool)} (hU : UnitaryImplements U F) :
    Function.Injective F := by
  intro a b hab
  have hzero : unitaryEquiv U (ket a - ket b) = 0 := by
    rw [map_sub, hU.eval_ket a, hU.eval_ket b, hab, sub_self]
  have hsub : ket a - ket b = 0 := (unitaryEquiv U).injective (by simpa using hzero)
  exact ket_injective (sub_eq_zero.mp hsub)

/-- If a quantum circuit `C` implements `F`, then `F` is injective (`main.tex:94`). -/
theorem injective_of_circuitImplements {N : ℕ} {C : Circuit N}
    {F : (Fin N → Bool) → (Fin N → Bool)} (hC : CircuitImplements C F) :
    Function.Injective F :=
  injective_of_unitaryImplements ((circuitImplements_iff_unitaryImplements C F).mp hC)

/-- Any unitary `U` implementing an injective `F` is the permutation matrix of `F`
(`main.tex:92`). -/
theorem permMatrix_eq_of_unitaryImplements {N : ℕ} {U : Matrix.unitaryGroup (Fin N → Bool) ℂ}
    {F : (Fin N → Bool) → (Fin N → Bool)} (hU : UnitaryImplements U F) :
    (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      Equiv.Perm.permMatrix ℂ
        (Equiv.ofBijective F (injective_of_unitaryImplements hU).bijective_of_finite :
          Equiv.Perm (Fin N → Bool))⁻¹ := by
  let σ : Equiv.Perm (Fin N → Bool) :=
    Equiv.ofBijective F (injective_of_unitaryImplements hU).bijective_of_finite
  ext y x
  have hcol : (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      (unitaryEquiv U (ket x)).ofLp y := by
    simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [hcol, hU.eval_ket x, ket_apply]
  have hperm := Gate.ofPerm_apply σ y x
  change (if y = F x then 1 else 0) = (Gate.ofPerm σ : Matrix _ _ ℂ) y x
  rw [hperm]
  rfl

/-- **Section 3 Lemma (unitary form, `main.tex:90-94`)**: `F : {0,1}^N → {0,1}^N` can be
implemented by a unitary matrix if and only if `F` is injective. -/
theorem unitaryImplements_iff_injective {N : ℕ} (F : (Fin N → Bool) → (Fin N → Bool)) :
    (∃ U : Matrix.unitaryGroup (Fin N → Bool) ℂ, UnitaryImplements U F) ↔
      Function.Injective F := by
  constructor
  · rintro ⟨U, hU⟩
    exact injective_of_unitaryImplements hU
  · intro hF
    let σ : Equiv.Perm (Fin N → Bool) := Equiv.ofBijective F hF.bijective_of_finite
    refine ⟨Gate.ofPerm σ, (unitaryImplements_iff _ _).mpr fun a ↦ ?_⟩
    ext y
    have hcol : (unitaryEquiv (Gate.ofPerm σ) (ket a)).ofLp y =
        (Gate.ofPerm σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y a := by
      simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [hcol, Gate.ofPerm_apply, ket_apply]
    rfl

/-! ### Elementary `{1-qubit, CNOT}` decomposition of permutations -/

private noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0, by
    have hnorm : Complex.exp (Complex.I * θ) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.exp (Complex.I * θ) else 1) else 0) *
            star (if x 0 = b then (if b then Complex.exp (Complex.I * θ) else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [hnorm]⟩

private def singleWire {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩

private lemma singleWire_apply {N : ℕ} (q : Fin N) (i : Fin 1) : singleWire q i = q := rfl

private noncomputable def placePhase {N : ℕ} (q : Fin N) (θ : ℝ) : PlacedGate N where
  arity := 1
  gate := phaseGate θ
  wires := singleWire q

private noncomputable def placeH {N : ℕ} (q : Fin N) : PlacedGate N where
  arity := 1
  gate := Gate.hadamard
  wires := singleWire q

private lemma isElementaryGate_placeX {N : ℕ} (q : Fin N) : IsElementaryGate (placeX q) :=
  Or.inl (arity_placeX q)

private lemma isElementaryGate_placePhase {N : ℕ} (q : Fin N) (θ : ℝ) :
    IsElementaryGate (placePhase q θ) :=
  Or.inl rfl

private lemma isElementaryGate_placeH {N : ℕ} (q : Fin N) : IsElementaryGate (placeH q) :=
  Or.inl rfl

private lemma isElementaryGate_placeCnot {N : ℕ} (c t : Fin N) (hne : c ≠ t) :
    IsElementaryGate (placeCnot c t hne) :=
  Or.inr (gate_placeCnot c t hne)

private lemma isElementaryCircuit_append {N : ℕ} {C D : Circuit N}
    (hC : IsElementaryCircuit C) (hD : IsElementaryCircuit D) :
    IsElementaryCircuit (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

private lemma eval_placePhase_ket {N : ℕ} (q : Fin N) (θ : ℝ) (a : Fin N → Bool) :
    (placePhase q θ).eval (ket a) =
      (if a q then Complex.exp (Complex.I * θ) else 1) • ket a := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = a j then
      (phaseGate θ : Matrix _ _ ℂ) (y ∘ singleWire q) (a ∘ singleWire q) else 0) = _
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hya : y = a
  · subst hya
    rw [ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl, mul_one]
    change (if y q = y q then (if y q then Complex.exp (Complex.I * θ) else 1) else 0) = _
    simp
  · rw [ite_eq_right hya, mul_zero]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = a j
    · rw [ite_eq_left hoff]
      change (if y q = a q then (if a q then Complex.exp (Complex.I * θ) else 1) else 0) = 0
      have hne : y q ≠ a q := by
        intro hq
        apply hya
        funext j
        rcases eq_or_ne j q with rfl | hj
        · exact hq
        · exact hoff j fun ⟨i, h⟩ ↦ hj (singleWire_apply q i ▸ h).symm
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

private lemma eval_placeH_ket {N : ℕ} (q : Fin N) (a : Fin N → Bool) :
    (placeH q).eval (ket a) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update a q false) +
          (if a q then (-1 : ℂ) else 1) • ket (Function.update a q true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = a j then
      (Gate.hadamard : Matrix _ _ ℂ) (y ∘ singleWire q) (a ∘ singleWire q) else 0) = _
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
  by_cases hoff : ∀ j, (¬∃ i : Fin 1, singleWire q i = j) → y j = a j
  · rw [ite_eq_left hoff]
    have hy_eq : ∀ b : Bool, (y = Function.update a q b) ↔ y q = b := by
      intro b
      constructor
      · intro h; rw [h, Function.update_self]
      · intro h
        funext j
        rcases eq_or_ne j q with rfl | hj
        · simp [h]
        · rw [Function.update_of_ne hj]
          exact hoff j fun ⟨i, hi⟩ ↦ hj (singleWire_apply q i ▸ hi).symm
    rw [if_congr (hy_eq false) rfl rfl, if_congr (hy_eq true) rfl rfl]
    change ((if y q && a q then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = _
    cases y q <;> cases a q <;> simp [mul_comm]
  · rw [ite_eq_right hoff]
    have hne : ∀ b : Bool, y ≠ Function.update a q b := by
      intro b h
      apply hoff
      intro j hj
      have hne' : j ≠ q := fun hjq ↦ hj ⟨0, hjq.symm⟩
      rw [h, Function.update_of_ne hne']
    rw [ite_eq_right (hne false), ite_eq_right (hne true)]
    simp

private lemma eval_placeH_twice {N : ℕ} (q : Fin N) (ψ : Qubits N) :
    (placeH q).eval ((placeH q).eval ψ) = ψ := by
  have hmul : (placeH q).matrix * (placeH q).matrix = 1 := by
    change place (singleWire q) Gate.hadamard * place (singleWire q) Gate.hadamard = 1
    rw [← map_mul, Gate.hadamard_mul_self, map_one]
  rw [PlacedGate.eval, ← unitaryEquiv_mul, hmul, unitaryEquiv_one]

private lemma ctrlPhaseOne_exists {N : ℕ} (c t : Fin N) (hne : c ≠ t) (θ : ℝ) :
    ∃ C : Circuit N, IsElementaryCircuit C ∧
      ∀ a : Fin N → Bool,
        C.eval (ket a) = (if a c && a t then Complex.exp (Complex.I * θ) else 1) • ket a := by
  let C : Circuit N :=
    [placePhase c (θ / 2), placePhase t (θ / 2), placeCnot c t hne,
      placePhase t (-(θ / 2)), placeCnot c t hne]
  refine ⟨C, ?_, fun a ↦ ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact isElementaryGate_placePhase c (θ / 2)
    · exact isElementaryGate_placePhase t (θ / 2)
    · exact isElementaryGate_placeCnot c t hne
    · exact isElementaryGate_placePhase t (-(θ / 2))
    · exact isElementaryGate_placeCnot c t hne
  · simp only [C, Circuit.eval_cons, Circuit.eval_nil, eval_placePhase_ket, map_smul,
      eval_placeCnot_ket, Function.update_self, Function.update_of_ne hne, smul_smul]
    have hrest : Function.update (Function.update a t (xor (a t) (a c))) t
        (xor (xor (a t) (a c)) (a c)) = a := by
      funext j
      rcases eq_or_ne j t with rfl | hj
      · simp
      · simp [Function.update_of_ne hj]
    rw [hrest]
    congr 1
    cases hac : a c <;> cases hat : a t
    · simp
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_mul]
      rw [← Complex.exp_add]
      have h0 : Complex.I * ↑(θ / 2) + Complex.I * ↑(-(θ / 2)) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, one_mul]
      rw [← Complex.exp_add]
      have h0 : Complex.I * ↑(θ / 2) + Complex.I * ↑(-(θ / 2)) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    · simp only [Bool.and_self, ↓reduceIte, Bool.xor_self, Bool.false_eq_true, mul_one]
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring

private lemma h_conj_ctrlPhase_eq_mcx {N : ℕ} {cs : List (Fin N)} {t : Fin N} (ht : t ∉ cs)
    {C : Circuit N}
    (hC : ∀ a : Fin N → Bool,
      C.eval (ket a) =
        (if cs.all a && a t then Complex.exp (Complex.I * Real.pi) else 1) • ket a) :
    ∀ a : Fin N → Bool,
      Circuit.eval ([placeH t] ++ C ++ [placeH t]) (ket a) =
        ket (Function.update a t (xor (a t) (cs.all a))) := by
  intro a
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hall_upd : ∀ b : Bool, cs.all (Function.update a t b) = cs.all a := by
    intro b
    have hgen : ∀ l : List (Fin N), t ∉ l → l.all (Function.update a t b) = l.all a := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ihl =>
        intro htl
        have hne : x ≠ t := fun h ↦ htl (h ▸ List.mem_cons_self)
        have htl' : t ∉ l := fun h ↦ htl (List.mem_cons_of_mem x h)
        simp only [List.all_cons, Function.update_of_ne hne, ihl htl']
    exact hgen cs ht
  rw [Circuit.eval_append, Circuit.eval_append]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placeH_ket, (Circuit.eval C).map_smul, (Circuit.eval C).map_add,
    (Circuit.eval C).map_smul, hC, hC, hall_upd false, hall_upd true]
  simp only [Function.update_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    one_smul, hpi]
  by_cases hcs : cs.all a = true
  · simp only [hcs, ↓reduceIte, Bool.xor_true, smul_smul]
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update a t false) +
          ((if a t then (-1 : ℂ) else 1) * (-1)) • ket (Function.update a t true)) =
        (placeH t).eval (ket (Function.update a t (!a t))) := by
      rw [eval_placeH_ket]
      have hff : Function.update (Function.update a t (!a t)) t false =
          Function.update a t false := by
        funext j; rcases eq_or_ne j t with rfl | hj
        · simp
        · simp [hj]
      have htt : Function.update (Function.update a t (!a t)) t true =
          Function.update a t true := by
        funext j; rcases eq_or_ne j t with rfl | hj
        · simp
        · simp [hj]
      rw [hff, htt, Function.update_self]
      cases a t <;> simp
    rw [h1, eval_placeH_twice]
  · simp only [Bool.not_eq_true] at hcs
    simp only [hcs, Bool.false_eq_true, ↓reduceIte, one_smul, Bool.xor_false]
    rw [← eval_placeH_ket, eval_placeH_twice]
    have hsame : Function.update a t (a t) = a := by
      funext j; rcases eq_or_ne j t with rfl | hj
      · simp
      · simp [hj]
    rw [hsame]

private lemma ctrlPhase_exists {N : ℕ} :
    ∀ (k : ℕ) (cs : List (Fin N)) (t : Fin N),
      cs.length = k → cs.Nodup → t ∉ cs → ∀ θ : ℝ,
        ∃ C : Circuit N, IsElementaryCircuit C ∧
          ∀ a : Fin N → Bool,
            C.eval (ket a) =
              (if cs.all a && a t then Complex.exp (Complex.I * θ) else 1) • ket a := by
  intro k
  induction k with
  | zero =>
    intro cs t hlen _ _ θ
    obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero hlen
    refine ⟨[placePhase t θ], fun g hg ↦ ?_, fun a ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hg
      exact isElementaryGate_placePhase t θ
    · simp [Circuit.eval_cons, eval_placePhase_ket]
  | succ k ih =>
    intro cs t hlen hnd ht θ
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      rw [List.length_cons] at hlen
      have hlen' : cs'.length = k := Nat.succ.inj hlen
      rw [List.nodup_cons] at hnd
      have hc_not_cs' : c ∉ cs' := hnd.1
      have hnd' : cs'.Nodup := hnd.2
      have hct : c ≠ t := fun h ↦ ht (h ▸ List.mem_cons_self)
      have ht_cs' : t ∉ cs' := fun h ↦ ht (List.mem_cons_of_mem c h)
      obtain ⟨C1, hC1_el, hC1⟩ := ctrlPhaseOne_exists c t hct (θ / 2)
      obtain ⟨C1neg, hC1neg_el, hC1neg⟩ := ctrlPhaseOne_exists c t hct (-(θ / 2))
      obtain ⟨Cpi, hCpi_el, hCpi⟩ := ih cs' c hlen' hnd' hc_not_cs' Real.pi
      obtain ⟨Chalf, hChalf_el, hChalf⟩ := ih cs' t hlen' hnd' ht_cs' (θ / 2)
      let Cmcx : Circuit N := [placeH c] ++ Cpi ++ [placeH c]
      have hCmcx_el : IsElementaryCircuit Cmcx :=
        isElementaryCircuit_append
          (isElementaryCircuit_append
            (fun g hg ↦ by obtain rfl := List.mem_singleton.mp hg; exact isElementaryGate_placeH c)
            hCpi_el)
          (fun g hg ↦ by obtain rfl := List.mem_singleton.mp hg; exact isElementaryGate_placeH c)
      have hCmcx : ∀ a : Fin N → Bool,
          Cmcx.eval (ket a) = ket (Function.update a c (xor (a c) (cs'.all a))) :=
        h_conj_ctrlPhase_eq_mcx hc_not_cs' hCpi
      let C : Circuit N := C1 ++ Cmcx ++ C1neg ++ Cmcx ++ Chalf
      refine ⟨C, ?_, fun a ↦ ?_⟩
      · exact isElementaryCircuit_append
          (isElementaryCircuit_append
            (isElementaryCircuit_append
              (isElementaryCircuit_append hC1_el hCmcx_el) hC1neg_el) hCmcx_el) hChalf_el
      · have hall_upd : ∀ b : Bool, cs'.all (Function.update a c b) = cs'.all a := by
          intro b
          have hgen : ∀ l : List (Fin N), c ∉ l → l.all (Function.update a c b) = l.all a := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons x l ihl =>
              intro hcl
              have hne : x ≠ c := fun h ↦ hcl (h ▸ List.mem_cons_self)
              have hcl' : c ∉ l := fun h ↦ hcl (List.mem_cons_of_mem x h)
              simp only [List.all_cons, Function.update_of_ne hne, ihl hcl']
          exact hgen cs' hc_not_cs'
        have hrest : Function.update (Function.update a c (xor (a c) (cs'.all a))) c
            (xor (xor (a c) (cs'.all a)) (cs'.all a)) = a := by
          funext j
          rcases eq_or_ne j c with rfl | hj
          · simp
          · simp [Function.update_of_ne hj]
        simp only [C, Circuit.eval_append, hC1, map_smul, hCmcx, hC1neg, Function.update_self,
          Function.update_of_ne hct.symm, hall_upd, hrest, hChalf, smul_smul, List.all_cons]
        congr 1
        rcases Bool.eq_false_or_eq_true (a c) with hbc | hbc <;>
          rcases Bool.eq_false_or_eq_true (cs'.all a) with hbcs | hbcs <;>
          rcases Bool.eq_false_or_eq_true (a t) with hbt | hbt <;>
          simp only [hbc, hbcs, hbt, Bool.and_false, Bool.and_true,
            Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, mul_one, one_mul]
        · rw [← Complex.exp_add]
          congr 1
          push_cast; ring
        · rw [← Complex.exp_add]
          have h0 : Complex.I * ↑(θ / 2) + Complex.I * ↑(-(θ / 2)) = 0 := by push_cast; ring
          rw [h0, Complex.exp_zero]
        · rw [← Complex.exp_add]
          have h0 : Complex.I * ↑(-(θ / 2)) + Complex.I * ↑(θ / 2) = 0 := by push_cast; ring
          rw [h0, Complex.exp_zero]

private lemma mcx_exists {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : cs.Nodup) (ht : t ∉ cs) :
    ∃ C : Circuit N, IsElementaryCircuit C ∧
      CircuitImplements C (fun a ↦ Function.update a t (xor (a t) (cs.all a))) := by
  obtain ⟨Cpi, hCpi_el, hCpi⟩ := ctrlPhase_exists cs.length cs t rfl hnd ht Real.pi
  refine ⟨[placeH t] ++ Cpi ++ [placeH t], ?_,
    (circuitImplements_iff _ _).mpr (h_conj_ctrlPhase_eq_mcx ht hCpi)⟩
  exact isElementaryCircuit_append
    (isElementaryCircuit_append
      (fun g hg ↦ by obtain rfl := List.mem_singleton.mp hg; exact isElementaryGate_placeH t)
      hCpi_el)
    (fun g hg ↦ by obtain rfl := List.mem_singleton.mp hg; exact isElementaryGate_placeH t)

private lemma cnotFan_exists {N : ℕ} (t : Fin N) (S : List (Fin N))
    (hnd : S.Nodup) (ht : t ∉ S) :
    ∃ C : Circuit N, IsElementaryCircuit C ∧
      CircuitImplements C (fun a i ↦ if i ∈ S then xor (a i) (a t) else a i) := by
  induction S with
  | nil =>
    refine ⟨[], fun _ h ↦ by simp at h, (circuitImplements_iff _ _).mpr fun a ↦ by
      simp [Circuit.eval_nil]⟩
  | cons j S' ih =>
    rw [List.nodup_cons] at hnd
    have hne : t ≠ j := fun h ↦ ht (h ▸ List.mem_cons_self)
    have ht' : t ∉ S' := fun h ↦ ht (List.mem_cons_of_mem j h)
    obtain ⟨C', hC'_el, hC'⟩ := ih hnd.2 ht'
    refine ⟨placeCnot t j hne :: C', ?_, (circuitImplements_iff _ _).mpr fun a ↦ ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact isElementaryGate_placeCnot t j hne
      · exact hC'_el g hmem
    · rw [Circuit.eval_cons, eval_placeCnot_ket, hC'.eval_ket]
      congr 1
      funext i
      rcases eq_or_ne i j with rfl | hij
      · simp [hnd.1, Function.update_self]
      · simp [hij, Function.update_of_ne hne]

private lemma xFan_exists {N : ℕ} (S : List (Fin N)) (hnd : S.Nodup) :
    ∃ C : Circuit N, IsElementaryCircuit C ∧
      CircuitImplements C (fun a i ↦ if i ∈ S then !a i else a i) := by
  induction S with
  | nil =>
    refine ⟨[], fun _ h ↦ by simp at h, (circuitImplements_iff _ _).mpr fun a ↦ by
      simp [Circuit.eval_nil]⟩
  | cons j S' ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨C', hC'_el, hC'⟩ := ih hnd.2
    refine ⟨placeX j :: C', ?_, (circuitImplements_iff _ _).mpr fun a ↦ ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact isElementaryGate_placeX j
      · exact hC'_el g hmem
    · rw [Circuit.eval_cons, eval_placeX_ket, hC'.eval_ket]
      congr 1
      funext i
      rcases eq_or_ne i j with rfl | hij
      · simp [hnd.1]
      · simp [hij]

private lemma swap_elementary_exists {N : ℕ} (x y : Fin N → Bool) (hxy : x ≠ y) :
    ∃ C : Circuit N, IsElementaryCircuit C ∧ CircuitImplements C (Equiv.swap x y) := by
  have hdiff : ∃ t : Fin N, x t ≠ y t := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  obtain ⟨t, ht_ne⟩ := hdiff
  suffices hmain : ∀ u v : Fin N → Bool, u t = false → v t = true →
      ∃ C : Circuit N, IsElementaryCircuit C ∧ CircuitImplements C (Equiv.swap u v) by
    cases hx : x t <;> cases hy : y t
    · exact absurd (hx.trans hy.symm) ht_ne
    · exact hmain x y hx hy
    · simpa [Equiv.swap_comm] using hmain y x hy hx
    · exact absurd (hx.trans hy.symm) ht_ne
  intro u v hu hv
  let S : List (Fin N) := (List.finRange N).filter fun j ↦ decide (j ≠ t ∧ u j ≠ v j)
  have hS_nd : S.Nodup := (List.nodup_finRange N).filter _
  have ht_not_S : t ∉ S := by simp [S]
  let T : List (Fin N) := (List.finRange N).filter fun j ↦ decide (j ≠ t ∧ u j = false)
  have hT_nd : T.Nodup := (List.nodup_finRange N).filter _
  let cs : List (Fin N) := (List.finRange N).filter fun j ↦ decide (j ≠ t)
  have hcs_nd : cs.Nodup := (List.nodup_finRange N).filter _
  have ht_not_cs : t ∉ cs := by simp [cs]
  obtain ⟨CD, hCD_el, hCD⟩ := cnotFan_exists t S hS_nd ht_not_S
  obtain ⟨CE, hCE_el, hCE⟩ := xFan_exists T hT_nd
  obtain ⟨CM, hCM_el, hCM⟩ := mcx_exists cs t hcs_nd ht_not_cs
  let fD : (Fin N → Bool) → Fin N → Bool := fun a i ↦ if i ∈ S then xor (a i) (a t) else a i
  let fE : (Fin N → Bool) → Fin N → Bool := fun a i ↦ if i ∈ T then !a i else a i
  let fM : (Fin N → Bool) → Fin N → Bool := fun a ↦ Function.update a t (xor (a t) (cs.all a))
  have hfD_inv : ∀ a, fD (fD a) = a := by
    intro a; funext i
    by_cases hi : i ∈ S
    · simp [fD, hi, ht_not_S]
    · simp [fD, hi]
  have hfE_inv : ∀ a, fE (fE a) = a := by
    intro a; funext i; by_cases hi : i ∈ T <;> simp [fE, hi]
  have hM_eq_swap : ∀ a, fM a =
      if (∀ j, j ≠ t → a j = true) then Function.update a t (!a t) else a := by
    intro a
    have hall : cs.all a = true ↔ ∀ j, j ≠ t → a j = true := by
      simp only [cs, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
    by_cases h : ∀ j, j ≠ t → a j = true
    · rw [ite_eq_left h]
      simp [fM, hall.mpr h]
    · rw [ite_eq_right h]
      have hfalse : cs.all a = false := Bool.eq_false_iff.mpr fun ht' ↦ h (hall.mp ht')
      funext i
      rcases eq_or_ne i t with rfl | hi
      · simp [fM, hfalse]
      · simp [fM, hi]
  have hfED_iff : ∀ a, (∀ j, j ≠ t → fE (fD a) j = true) ↔ a = u ∨ a = v := by
    intro a
    constructor
    · intro hall
      cases hat : a t
      · left
        funext j
        rcases eq_or_ne j t with rfl | hjt
        · exact hat.trans hu.symm
        · have hj := hall j hjt
          have hnotS : fD a j = a j := by
            by_cases hmem : j ∈ S <;> simp [fD, hmem, hat]
          have hmemT : j ∈ T ↔ u j = false := by simp [T, hjt]
          simp only [fE, hnotS, hmemT] at hj
          cases huj : u j <;> cases haj : a j <;> simp [huj, haj] at hj ⊢
      · right
        funext j
        rcases eq_or_ne j t with rfl | hjt
        · exact hat.trans hv.symm
        · have hj := hall j hjt
          have hmemS : j ∈ S ↔ u j ≠ v j := by simp [S, hjt]
          have hmemT : j ∈ T ↔ u j = false := by simp [T, hjt]
          simp only [fE, fD, hmemS, hmemT, hat, Bool.xor_true] at hj
          cases huj : u j <;> cases hvj : v j <;> cases haj : a j <;>
            simp [huj, hvj, haj] at hj ⊢
    · rintro (ha | ha) j hjt
      · rw [ha]
        have hmemT : j ∈ T ↔ u j = false := by simp [T, hjt]
        simp only [fE, fD, hmemT, hu, Bool.xor_false, ite_self]
        cases huj : u j <;> simp
      · rw [ha]
        have hmemS : j ∈ S ↔ u j ≠ v j := by simp [S, hjt]
        have hmemT : j ∈ T ↔ u j = false := by simp [T, hjt]
        simp only [fE, fD, hmemS, hmemT, hv, Bool.xor_true]
        cases huj : u j <;> cases hvj : v j <;> simp
  have hnt : t ∉ T := by simp [T]
  have hfED_u : fD (fE (Function.update (fE (fD u)) t (!(fE (fD u) t)))) = v := by
    funext j
    rcases eq_or_ne j t with rfl | hjt
    · simp [fD, fE, ht_not_S, hnt, hu, hv]
    · have hmemS : j ∈ S ↔ u j ≠ v j := by simp [S, hjt]
      have hmemT : j ∈ T ↔ u j = false := by simp [T, hjt]
      simp only [fD, fE, Function.update_self, Function.update_of_ne hjt, hnt,
        hmemS, hmemT, hu, ↓reduceIte, Bool.not_false, Bool.xor_false, Bool.xor_true, ite_self]
      cases huj : u j <;> cases hvj : v j <;> simp
  have hfED_v : fD (fE (Function.update (fE (fD v)) t (!(fE (fD v) t)))) = u := by
    funext j
    rcases eq_or_ne j t with rfl | hjt
    · simp [fD, fE, ht_not_S, hnt, hu, hv]
    · have hmemS : j ∈ S ↔ u j ≠ v j := by simp [S, hjt]
      have hmemT : j ∈ T ↔ u j = false := by simp [T, hjt]
      simp only [fD, fE, Function.update_self, Function.update_of_ne hjt, ht_not_S, hnt,
        hmemS, hmemT, hv, ↓reduceIte, Bool.not_true, Bool.xor_false, Bool.xor_true, ite_self]
      cases huj : u j <;> cases hvj : v j <;> simp
  refine ⟨CD ++ CE ++ CM ++ CE ++ CD, ?_, (circuitImplements_iff _ _).mpr fun a ↦ ?_⟩
  · exact isElementaryCircuit_append
      (isElementaryCircuit_append
        (isElementaryCircuit_append (isElementaryCircuit_append hCD_el hCE_el) hCM_el) hCE_el)
      hCD_el
  · simp only [Circuit.eval_append, hCD.eval_ket, hCE.eval_ket, hCM.eval_ket]
    congr 1
    change fD (fE (fM (fE (fD a)))) = Equiv.swap u v a
    rw [hM_eq_swap]
    by_cases hau : a = u
    · rw [hau, ite_eq_left ((hfED_iff u).mpr (Or.inl rfl)), hfED_u, Equiv.swap_apply_left]
    · by_cases hav : a = v
      · rw [hav, ite_eq_left ((hfED_iff v).mpr (Or.inr rfl)), hfED_v, Equiv.swap_apply_right]
      · have hnot : ¬∀ j, j ≠ t → fE (fD a) j = true := fun h ↦ by
          rcases (hfED_iff a).mp h with rfl | rfl
          · exact hau rfl
          · exact hav rfl
        rw [ite_eq_right hnot, hfE_inv, hfD_inv, Equiv.swap_apply_of_ne_of_ne hau hav]

/-- **Section 3 Lemma (elementary `{1-qubit, CNOT}` circuit form, `main.tex:90-94`)**:
`F : {0,1}^N → {0,1}^N` can be implemented by an elementary quantum circuit using only single-qubit
gates and `CNOT` if and only if `F` is injective. -/
theorem elementaryCircuitImplements_iff_injective {N : ℕ}
    (F : (Fin N → Bool) → (Fin N → Bool)) :
    (∃ C : Circuit N, IsElementaryCircuit C ∧ CircuitImplements C F) ↔
      Function.Injective F := by
  constructor
  · rintro ⟨C, _, hC⟩
    exact injective_of_circuitImplements hC
  · intro hF
    let σ : Equiv.Perm (Fin N → Bool) := Equiv.ofBijective F hF.bijective_of_finite
    suffices hperm : ∀ τ : Equiv.Perm (Fin N → Bool),
        ∃ C : Circuit N, IsElementaryCircuit C ∧ CircuitImplements C τ by
      obtain ⟨C, hC_el, hC⟩ := hperm σ
      exact ⟨C, hC_el, hC⟩
    intro τ
    refine Equiv.Perm.swap_induction_on τ ?_ ?_
    · exact ⟨[], fun _ h ↦ by simp at h, circuitImplements_nil⟩
    · intro f x y hxy ⟨Cf, hCf_el, hCf⟩
      obtain ⟨Cs, hCs_el, hCs⟩ := swap_elementary_exists x y hxy
      refine ⟨Cf ++ Cs, isElementaryCircuit_append hCf_el hCs_el, ?_⟩
      exact (circuitImplements_append hCf hCs).congr fun _ ↦ rfl

/-- **Section 3 Lemma (`main.tex:90-94`)**: `F : {0,1}^N → {0,1}^N` can be implemented by a
quantum circuit if and only if `F` is injective. -/
theorem circuitImplements_iff_injective {N : ℕ} (F : (Fin N → Bool) → (Fin N → Bool)) :
    (∃ C : Circuit N, CircuitImplements C F) ↔ Function.Injective F := by
  constructor
  · rintro ⟨C, hC⟩
    exact injective_of_circuitImplements hC
  · intro hF
    obtain ⟨C, _, hC⟩ := (elementaryCircuitImplements_iff_injective F).mpr hF
    exact ⟨C, hC⟩

/-- **Section 3 Lemma for ECAs (`main.tex:90`)**: an Elementary Cellular Automaton `(r, bc, N)`
can be implemented by a quantum circuit if and only if it is reversible. -/
theorem eca_circuitImplements_iff_isReversible (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) :
    (∃ C : Circuit N, CircuitImplements C (ecaStep r bc N)) ↔ IsReversible r bc N :=
  circuitImplements_iff_injective (ecaStep r bc N)

end Papers.arxiv_2501_06648
