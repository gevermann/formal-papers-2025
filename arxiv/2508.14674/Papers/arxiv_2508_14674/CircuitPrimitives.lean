module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.MatricesCircuits

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Multi-Controlled Gate Primitives and Barenco 4-Step Reduction

This module builds the low-level exact Clifford-cyclotomic circuit primitives over `𝒢_n`
(`8 ∣ n`, `n ≠ 0`) under standard Lean axioms, providing the foundation for `CircuitSynthesis.lean`:

* Ancilla-free circuit inversion, powers, wire placement, and `𝒢_d ⊆ ⟨𝒢_n⟩` closure
  (`HasCircuitOver`).
* Multi-controlled single-qubit operators `ctrlOp S t M` and their multiplication, adjoint,
  power, and conjugation laws.
* Explicit elementary circuits over `𝒢_8` for `H`, `S`, `T_n`, `CX`, `Z`, `X`, `A = S H T_8 H`,
  `CH` (7 gates), `C^1(G_T)` (4 gates), and the 15-gate Toffoli `C^2(X)` gate.
* The Barenco 4-step dirty-ancilla conjugation identity (`barenco_four_step`).

## Main definitions

* `Papers.arxiv_2508_14674.HasCircuitOver`: exact representation of a bitstring-indexed unitary
  matrix by an ancilla-free circuit over `𝒢_n`.
* `Papers.arxiv_2508_14674.ctrlOp`: multi-controlled single-qubit operator `C^S(M)` targeting
  wire `t`.
* `Papers.arxiv_2508_14674.matGT`, `matGH`, `matGX`: the `SU_2(ℛ_8)` two-level generators
  `G_T = diag(ζ_8, ζ_8⁻¹)`, `G_H = Z H`, and `G_X = Z X`.

## Main results

* `hasCircuitOver_CH`, `hasCircuitOver_C1_GT`, `hasCircuitOver_toffoli`: explicit circuits over
  `𝒢_8` for controlled Hadamard, `C^1(G_T)`, and the 15-gate Toffoli gate.
* `barenco_four_step`: Barenco–Bennett–Cleve–DiVincenzo–Margolus–Shor–Sleator–Smolin–Weinfurter
  (1995) 4-step dirty-ancilla identity.
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix Cslib.Quantum

/-! ### Ancilla-free circuit representability (`HasCircuitOver`) -/

/-- A bitstring-indexed matrix `U` on `N` qubits has an exact ancilla-free circuit over `𝒢_n`. -/
def HasCircuitOver (n N : ℕ) (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : Prop :=
  ∃ C : Circuit N, Circuit.IsOver (cliffordCyclotomicGateSet n) C ∧
    (C.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = U

/-- Identity matrix has an empty circuit over `𝒢_n`. -/
theorem HasCircuitOver.one (n N : ℕ) : HasCircuitOver n N 1 :=
  ⟨[], fun _ hg => absurd hg List.not_mem_nil, by simp⟩

/-- Composition of circuits: if `U` and `V` have circuits over `𝒢_n`, so does `V * U`. -/
theorem HasCircuitOver.mul {n N : ℕ} {U V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hV : HasCircuitOver n N V) (hU : HasCircuitOver n N U) : HasCircuitOver n N (V * U) := by
  rcases hU with ⟨C₁, hC₁, hM₁⟩
  rcases hV with ⟨C₂, hC₂, hM₂⟩
  refine ⟨C₁ ++ C₂, fun g hg => ?_, ?_⟩
  · rcases List.mem_append.mp hg with h | h
    · exact hC₁ g h
    · exact hC₂ g h
  · rw [Circuit.matrix_append, Submonoid.coe_mul, hM₁, hM₂]

/-- Powers of a representable matrix are representable. -/
theorem HasCircuitOver.pow {n N : ℕ} {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hU : HasCircuitOver n N U) (r : ℕ) : HasCircuitOver n N (U ^ r) := by
  induction r with
  | zero => exact HasCircuitOver.one n N
  | succ r ih => rw [pow_succ]; exact ih.mul hU

/-- Every single gate in `𝒢_n` placed on arbitrary wires has a 1-gate circuit. -/
theorem hasCircuitOver_placed {n N : ℕ} {k : ℕ} (g : Gate k) (w : Fin k ↪ Fin N)
    (hg : (⟨k, g⟩ : Σ r, Gate r) ∈ cliffordCyclotomicGateSet n) :
    HasCircuitOver n N (place w g : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  ⟨[⟨k, g, w⟩], fun g' hg' => by rw [List.mem_singleton.mp hg']; exact hg, by
    simp [PlacedGate.matrix]⟩

/-- Wire-embedding functoriality: if `U` has a circuit on `k` qubits and `e : Fin k ↪ Fin N`,
then placing `U` on wires `e` has a circuit on `N` qubits. -/
theorem HasCircuitOver.mapWires {n k N : ℕ} {U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hU : HasCircuitOver n k U) (e : Fin k ↪ Fin N) :
    HasCircuitOver n N (Matrix.of fun y x =>
      if AgreeOff e y x then U (y ∘ e) (x ∘ e) else 0) := by
  rcases hU with ⟨C, hC, hM⟩
  refine ⟨Circuit.mapWires e C, fun g hg => ?_, ?_⟩
  · rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hC g₀ hg₀
  · ext y x
    rw [Circuit.matrix_mapWires, hM, Matrix.of_apply]

/-- Gate-set monotonicity for `HasCircuitOver`: if `d ∣ n` and `n ≠ 0`, `𝒢_d ⊆ ⟨𝒢_n⟩`. -/
theorem HasCircuitOver.of_dvd {d n N : ℕ} (hdn : d ∣ n) (hn : n ≠ 0)
    {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hU : HasCircuitOver d N U) :
    HasCircuitOver n N U := by
  have hrep : HasExactRepWithAncillas d N 0 (Matrix.reindex (bitsEquivFin N) (bitsEquivFin N) U)
    := by
    rcases hU with ⟨C, hC, hM⟩
    refine ⟨C, exactRepWithAncillas_zero_iff.mpr ⟨hC, ?_⟩⟩
    ext i j
    simp [circuitMatFin_apply, hM]
  rcases hasExactRepWithAncillas_of_dvd hdn hn hrep with ⟨C', hC'⟩
  rcases exactRepWithAncillas_zero_iff.mp hC' with ⟨hover, hmat⟩
  refine ⟨C', hover, ?_⟩
  ext y x
  have h := congrFun (congrFun hmat (bitsEquivFin N y)) (bitsEquivFin N x)
  simpa [circuitMatFin_apply] using h

/-- Adjoint closure (`n ≠ 0`): every gate in `𝒢_n` has finite order, so if `U` has a circuit over
`𝒢_n`, then so does `Uᴴ`. -/
theorem HasCircuitOver.conjTranspose {n N : ℕ} (hn : n ≠ 0)
    {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hU : HasCircuitOver n N U) :
    HasCircuitOver n N Uᴴ := by
  rcases hU with ⟨C, hC, rfl⟩
  have hgate_inv : ∀ g : PlacedGate N,
      (⟨g.arity, g.gate⟩ : Σ r, Gate r) ∈ cliffordCyclotomicGateSet n →
      HasCircuitOver n N ((g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) := by
    intro g hg
    rcases g with ⟨arity, gate, wires⟩
    have hstar_place : ∀ (k : ℕ) (G : Gate k) (w : Fin k ↪ Fin N),
        ((place w G : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) =
        (place w (star G) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
      intro k G w
      ext y x
      rw [Matrix.conjTranspose_apply, place_apply, place_apply]
      have hiff : (∀ j, (¬ ∃ i, w i = j) → x j = y j) ↔ (∀ j, (¬ ∃ i, w i = j) → y j = x j) :=
        forall_congr' fun _ => imp_congr_right fun _ => eq_comm
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp
    rcases hg with h | h | h | h
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      have hgate' : gate = gateH := eq_of_heq hgate
      subst hgate'
      have hHstar : star gateH = gateH := by
        apply Subtype.ext; ext y x
        cases hy : y 0 <;> cases hx : x 0 <;>
          simp [Matrix.star_apply, Gate.hadamard_apply, hy, hx]
      rw [PlacedGate.matrix, hstar_place, hHstar]
      exact hasCircuitOver_placed gateH wires (Or.inl rfl)
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      have hgate' : gate = gateS := eq_of_heq hgate
      subst hgate'
      have hSstar : star gateS = gateS ^ 3 := by
        apply Subtype.ext; ext y x
        have hS2 : ∀ u v : Fin 1 → Bool,
            ((gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
              (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) u v =
            if u 0 = v 0 then (if v 0 then -1 else 1) else 0 := by
          intro u v
          rw [Matrix.mul_apply]
          have hs := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
            (fun z => (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) u z *
              (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z v)
            (fun b => (if u 0 = b then (if b then Complex.I else 1) else 0) *
              (if b = v 0 then (if v 0 then Complex.I else 1) else 0))
            (fun z => by rw [gateS_apply, gateS_apply]; rfl)
          rw [hs, Fintype.sum_bool]
          cases u 0 <;> cases v 0 <;> simp
        have hS3 : ((gateS ^ 3 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
            if y 0 = x 0 then (if x 0 then -Complex.I else 1) else 0 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, Submonoid.coe_mul,
            Submonoid.coe_mul, Matrix.mul_apply]
          have hs := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
            (fun z => ((gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
              (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y z *
              (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z x)
            (fun b => (if y 0 = b then (if b then -1 else 1) else 0) *
              (if b = x 0 then (if x 0 then Complex.I else 1) else 0))
            (fun z => by rw [hS2, gateS_apply]; rfl)
          rw [hs, Fintype.sum_bool]
          cases y 0 <;> cases x 0 <;> simp
        rw [hS3]
        change star ((gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) x y) = _
        rw [gateS_apply]
        cases hy : y 0 <;> cases hx : x 0 <;> simp
      rw [PlacedGate.matrix, hstar_place, hSstar, map_pow, SubmonoidClass.coe_pow]
      exact (hasCircuitOver_placed gateS wires (Or.inr (Or.inl rfl))).pow 3
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      have hgate' : gate = gateCX := eq_of_heq hgate
      subst hgate'
      have hCXstar : star gateCX = gateCX := by
        apply Subtype.ext; ext y x
        change star ((gateCX : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) x y) = _
        rw [Gate.cnot_apply, Gate.cnot_apply]
        have hiff : (x = Function.update y 1 (y 1 ^^ y 0)) ↔
            (y = Function.update x 1 (x 1 ^^ x 0)) := by
          constructor
          · intro h
            have h0 : x 0 = y 0 := by simpa using congrFun h 0
            have h1 : x 1 = (y 1 ^^ y 0) := by simpa using congrFun h 1
            funext i; fin_cases i
            · simp [h0]
            · simp only [Fin.mk_one, Function.update_self, h0, h1]
              cases y 0 <;> cases y 1 <;> rfl
          · intro h
            have h0 : y 0 = x 0 := by simpa using congrFun h 0
            have h1 : y 1 = (x 1 ^^ x 0) := by simpa using congrFun h 1
            funext i; fin_cases i
            · simp [h0]
            · simp only [Fin.mk_one, Function.update_self, h0, h1]
              cases x 0 <;> cases x 1 <;> rfl
        rw [if_congr hiff rfl rfl]
        split_ifs <;> simp
      rw [PlacedGate.matrix, hstar_place, hCXstar]
      exact hasCircuitOver_placed gateCX wires (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨rfl, hgate⟩ := Sigma.mk.inj_iff.mp h
      have hgate' : gate = gateT n := eq_of_heq hgate
      subst hgate'
      have hTstar : star (gateT n) = gateT n ^ (n - 1) := by
        apply Subtype.ext; ext y x
        rw [gateT_pow_apply hn (n - 1) y x]
        change star ((gateT n : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) x y) = _
        rw [gateT_apply hn x y]
        have hzn : star (zeta n) = zeta n ^ (n - 1) := by
          rw [conj_zeta_eq_inv hn]
          symm
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), zeta_pow_self hn]
        cases hy : y 0 <;> cases hx : x 0 <;> simp [hzn]
      rw [PlacedGate.matrix, hstar_place, hTstar, map_pow, SubmonoidClass.coe_pow]
      exact (hasCircuitOver_placed (gateT n) wires (Or.inr (Or.inr (Or.inr rfl)))).pow (n - 1)
  induction C with
  | nil =>
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.conjTranspose_one]
    exact HasCircuitOver.one n N
  | cons g C ih =>
    rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    have hg := hgate_inv g (hC g List.mem_cons_self)
    have hC' := ih (fun g' hg' => hC g' (List.mem_cons_of_mem g hg'))
    exact hg.mul hC'

/-- Conjugation closure (`n ≠ 0`): if `U, V` have circuits over `𝒢_n`, so does `V * U * Vᴴ`. -/
theorem HasCircuitOver.conj {n N : ℕ} (hn : n ≠ 0)
    {U V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hV : HasCircuitOver n N V) (hU : HasCircuitOver n N U) :
    HasCircuitOver n N (V * U * Vᴴ) :=
  (hV.mul hU).mul (hV.conjTranspose hn)

/-- Bridge from `HasCircuitOver` to ancilla-free `HasExactRepWithAncillas n m 0`. -/
theorem hasExactRepWithAncillas_zero_of_circuit {n m : ℕ}
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : HasCircuitOver n m (Matrix.reindex (bitsEquivFin m).symm (bitsEquivFin m).symm U)) :
    HasExactRepWithAncillas n m 0 U := by
  rcases h with ⟨C, hC, hM⟩
  refine ⟨C, exactRepWithAncillas_zero_iff.mpr ⟨hC, ?_⟩⟩
  ext i j
  simp [circuitMatFin_apply, hM]

/-- Bridge from `HasCircuitOver n (m + 1)` to 1-ancilla `HasExactRepWithAncillas n m 1`. -/
theorem hasExactRepWithAncillas_one_of_circuit {n m : ℕ}
    {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    {W : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ}
    (hW : HasCircuitOver n (m + 1) W)
    (hact : ∀ (y x : Fin m → Bool) (z : Fin 1 → Bool),
      W (Fin.append y z) (Fin.append x (fun _ => false)) =
        if z = fun _ => false then U (bitsEquivFin m y) (bitsEquivFin m x) else 0) :
    HasExactRepWithAncillas n m 1 U := by
  rcases hW with ⟨C, hC, hM⟩
  refine ⟨C, exactRepWithAncillas_iff_entries.mpr ⟨hC, fun y x z => ?_⟩⟩
  rw [hM]
  exact hact y x z

/-! ### Multi-controlled single-qubit operators `ctrlOp S t M` -/

/-- Multi-controlled single-qubit operator `C^S(M)` on `N` qubits: acts as `M` on wire `t` when all
control wires `c ∈ S` are `true`, and as the identity otherwise. -/
def ctrlOp {N : ℕ} (S : Finset (Fin N)) (t : Fin N) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x =>
    if ∀ i, i ≠ t → y i = x i then
      if ∀ c ∈ S, x c = true then M (y t) (x t)
      else if y t = x t then 1 else 0
    else 0

/-- Entry formula for `ctrlOp S t M`. -/
theorem ctrlOp_apply {N : ℕ} (S : Finset (Fin N)) (t : Fin N) (M : Matrix Bool Bool ℂ)
    (y x : Fin N → Bool) :
    ctrlOp S t M y x =
      if ∀ i, i ≠ t → y i = x i then
        if ∀ c ∈ S, x c = true then M (y t) (x t)
        else if y t = x t then 1 else 0
      else 0 := by
  rfl

/-- `ctrlOp S t 1 = 1`. -/
theorem ctrlOp_one {N : ℕ} (S : Finset (Fin N)) (t : Fin N) :
    ctrlOp S t (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y x
  rw [ctrlOp_apply, Matrix.one_apply]
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
    simp only [Matrix.one_apply]
    have hyx : (y = x) ↔ y t = x t := by
      constructor
      · intro h; rw [h]
      · intro ht
        funext i
        by_cases hit : i = t
        · rw [hit, ht]
        · exact hoff i hit
    rw [if_congr hyx rfl rfl]
    split_ifs <;> rfl
  · have hne : y ≠ x := fun h => hoff fun i _ => by rw [h]
    simp [hoff, hne]

/-- Helper: a sum over `Fin N → Bool` supported on functions agreeing with `x` off `t` reduces to a
2-term sum over `b : Bool` at `Function.update x t b`. -/
private theorem sum_update_bool {N : ℕ} (t : Fin N) (x : Fin N → Bool)
    (f : (Fin N → Bool) → ℂ) (hf : ∀ z, (¬ ∀ i, i ≠ t → z i = x i) → f z = 0) :
    ∑ z : Fin N → Bool, f z = ∑ b : Bool, f (Function.update x t b) := by
  have hne : Function.update x t false ≠ Function.update x t true := fun h => by
    have := congrFun h t; simp at this
  rw [← Finset.sum_subset (Finset.subset_univ
      ({Function.update x t false, Function.update x t true} : Finset _))]
  · rw [Finset.sum_pair hne, Fintype.sum_bool, add_comm]
  · intro z _ hz
    apply hf
    intro hall
    have hzeq : z = Function.update x t (z t) := by
      funext i; by_cases hit : i = t
      · rw [hit, Function.update_self]
      · rw [Function.update_of_ne hit]; exact hall i hit
    cases hb : z t <;> rw [hb] at hzeq <;> exact hz (by simp [hzeq])

/-- Composition of two `ctrlOp` operators with the same control set `S` and target `t ∉ S`. -/
theorem ctrlOp_mul {N : ℕ} {S : Finset (Fin N)} {t : Fin N} (ht : t ∉ S)
    (M K : Matrix Bool Bool ℂ) :
    ctrlOp S t M * ctrlOp S t K = ctrlOp S t (M * K) := by
  ext y x
  rw [Matrix.mul_apply, ctrlOp_apply]
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
    rw [sum_update_bool t x _ fun z hnot => by rw [ctrlOp_apply S t K z x]; simp [hnot]]
    have hupd_off_y : ∀ b : Bool, ∀ i, i ≠ t → y i = Function.update x t b i := fun b i hi => by
      rw [Function.update_of_ne hi]; exact hoff i hi
    have hupd_off_x : ∀ b : Bool, ∀ i, i ≠ t → Function.update x t b i = x i := fun b i hi =>
      Function.update_of_ne hi b x
    have hupd_S : ∀ b : Bool, (∀ c ∈ S, Function.update x t b c = true) ↔
        (∀ c ∈ S, x c = true) := fun b =>
      forall₂_congr fun c hc => by
        have hct : c ≠ t := fun h => ht (h ▸ hc)
        rw [Function.update_of_ne hct]
    by_cases hctrl : ∀ c ∈ S, x c = true
    · rw [ite_eq_left_iff.mpr fun h => absurd hctrl h, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ctrlOp_apply, ctrlOp_apply]
      rw [ite_eq_left_iff.mpr fun h => absurd (hupd_off_y b) h,
        ite_eq_left_iff.mpr fun h => absurd (hupd_off_x b) h,
        ite_eq_left_iff.mpr fun h => absurd ((hupd_S b).mpr hctrl) h,
        ite_eq_left_iff.mpr fun h => absurd hctrl h]
      simp only [Function.update_self]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hctrl]
      have hterm : ∀ b : Bool, ctrlOp S t M y (Function.update x t b) *
          ctrlOp S t K (Function.update x t b) x =
          (if y t = b then 1 else 0) * (if b = x t then 1 else 0) := fun b => by
        rw [ctrlOp_apply, ctrlOp_apply]
        rw [ite_eq_left_iff.mpr fun h => absurd (hupd_off_y b) h,
          ite_eq_left_iff.mpr fun h => absurd (hupd_off_x b) h,
          ite_eq_right_iff.mpr fun h => absurd ((hupd_S b).mp h) hctrl,
          ite_eq_right_iff.mpr fun h => absurd h hctrl]
        simp only [Function.update_self]
      simp_rw [hterm, Fintype.sum_bool]
      cases y t <;> cases x t <;> simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i, i ≠ t → y i = z i
    · have h2 : ¬ ∀ i, i ≠ t → z i = x i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
      rw [ctrlOp_apply S t K z x]
      simp [h2]
    · rw [ctrlOp_apply S t M y z]
      simp [h1]

/-- Conjugate transpose of `ctrlOp S t M` when `t ∉ S`. -/
theorem ctrlOp_conjTranspose {N : ℕ} {S : Finset (Fin N)} {t : Fin N} (ht : t ∉ S)
    (M : Matrix Bool Bool ℂ) :
    (ctrlOp S t M)ᴴ = ctrlOp S t Mᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply, ctrlOp_apply, ctrlOp_apply]
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · have hoff' : ∀ i, i ≠ t → x i = y i := fun i hi => (hoff i hi).symm
    have hS : (∀ c ∈ S, x c = true) ↔ (∀ c ∈ S, y c = true) :=
      forall₂_congr fun c hc => by rw [hoff c (fun h => ht (h ▸ hc))]
    rw [ite_eq_left_iff.mpr fun h => absurd hoff h, ite_eq_left_iff.mpr fun h => absurd hoff' h]
    by_cases hctrl : ∀ c ∈ S, x c = true
    · rw [ite_eq_left_iff.mpr fun h => absurd (hS.mp hctrl) h,
        ite_eq_left_iff.mpr fun h => absurd hctrl h, Matrix.conjTranspose_apply]
    · have hctrl' : ¬ ∀ c ∈ S, y c = true := fun h => hctrl (hS.mpr h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hctrl',
        ite_eq_right_iff.mpr fun h => absurd h hctrl]
      by_cases ht' : y t = x t <;> simp [ht', eq_comm]
  · have hoff' : ¬ ∀ i, i ≠ t → x i = y i := fun h => hoff fun i hi => (h i hi).symm
    simp [hoff, hoff']

/-- Powers of `ctrlOp S t M` when `t ∉ S`. -/
theorem ctrlOp_pow {N : ℕ} {S : Finset (Fin N)} {t : Fin N} (ht : t ∉ S)
    (M : Matrix Bool Bool ℂ) (r : ℕ) :
    ctrlOp S t M ^ r = ctrlOp S t (M ^ r) := by
  induction r with
  | zero => exact (ctrlOp_one S t).symm
  | succ r ih => rw [pow_succ, ih, ctrlOp_mul ht, pow_succ]

/-- Single-qubit block multiplication on wire `t`: multiplying `ctrlOp S₁ t M₁` and
`ctrlOp S₂ t M₂` preserves all wires `≠ t` and multiplies the `2 × 2` blocks on wire `t`. -/
theorem ctrlOp_mul_gen {N : ℕ} {S₁ S₂ : Finset (Fin N)} {t : Fin N} (ht₁ : t ∉ S₁) (ht₂ : t ∉ S₂)
    (M₁ M₂ : Matrix Bool Bool ℂ) (y x : Fin N → Bool) :
    (ctrlOp S₁ t M₁ * ctrlOp S₂ t M₂) y x =
      if ∀ i, i ≠ t → y i = x i then
        ((if ∀ c ∈ S₁, x c = true then M₁ else 1) *
         (if ∀ c ∈ S₂, x c = true then M₂ else 1)) (y t) (x t)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · rw [ite_eq_left_iff.mpr fun h => absurd hoff h, Matrix.mul_apply]
    rw [sum_update_bool t x _ fun z hnot => by rw [ctrlOp_apply S₂ t M₂ z x]; simp [hnot]]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hupd_y : ∀ i, i ≠ t → y i = Function.update x t b i := fun i hi => by
      rw [Function.update_of_ne hi]; exact hoff i hi
    have hupd_x : ∀ i, i ≠ t → Function.update x t b i = x i := fun i hi =>
      Function.update_of_ne hi b x
    have hupd_S₁ : (∀ c ∈ S₁, Function.update x t b c = true) ↔ (∀ c ∈ S₁, x c = true) :=
      forall₂_congr fun c hc => by rw [Function.update_of_ne (by intro h; subst h; exact ht₁ hc)]
    rw [ctrlOp_apply, ctrlOp_apply]
    rw [ite_eq_left_iff.mpr fun h => absurd hupd_y h,
      ite_eq_left_iff.mpr fun h => absurd hupd_x h]
    simp only [hupd_S₁, Function.update_self]
    by_cases h1 : ∀ c ∈ S₁, x c = true
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h1 h]
      by_cases h2 : ∀ c ∈ S₂, x c = true
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2, ite_eq_right_iff.mpr fun h => absurd h h2]
        simp [Matrix.one_apply]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h1]
      by_cases h2 : ∀ c ∈ S₂, x c = true
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
        simp [Matrix.one_apply]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2, ite_eq_right_iff.mpr fun h => absurd h h2]
        simp [Matrix.one_apply]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i, i ≠ t → y i = z i
    · have h2 : ¬ ∀ i, i ≠ t → z i = x i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
      rw [ctrlOp_apply S₂ t M₂ z x]; simp [h2]
    · rw [ctrlOp_apply S₁ t M₁ y z]; simp [h1]

/-- Conjugating `ctrlOp S t M` by a single-qubit unitary `V` on wire `t` yields
`ctrlOp S t (V * M * Vᴴ)`. -/
theorem ctrlOp_conj_empty {N : ℕ} {S : Finset (Fin N)} {t : Fin N} (ht : t ∉ S)
    {V M : Matrix Bool Bool ℂ} (hV : V * Vᴴ = 1) :
    ctrlOp ∅ t V * ctrlOp S t M * ctrlOp ∅ t Vᴴ = ctrlOp S t (V * M * Vᴴ) := by
  ext y x
  rw [Matrix.mul_apply, ctrlOp_apply]
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
    rw [sum_update_bool t x _ fun z hnot => by rw [ctrlOp_apply ∅ t Vᴴ z x]; simp [hnot]]
    have hterm : ∀ b : Bool,
        (ctrlOp ∅ t V * ctrlOp S t M) y (Function.update x t b) *
          ctrlOp ∅ t Vᴴ (Function.update x t b) x =
        (V * (if ∀ c ∈ S, x c = true then M else 1)) (y t) b * Vᴴ b (x t) := fun b => by
      rw [ctrlOp_mul_gen (Finset.notMem_empty t) ht, ctrlOp_apply]
      have hy : ∀ i, i ≠ t → y i = Function.update x t b i := fun i hi => by
        rw [Function.update_of_ne hi]; exact hoff i hi
      have hx : ∀ i, i ≠ t → Function.update x t b i = x i := fun i hi =>
        Function.update_of_ne hi b x
      have hS : (∀ c ∈ S, Function.update x t b c = true) ↔ (∀ c ∈ S, x c = true) :=
        forall₂_congr fun c hc => by rw [Function.update_of_ne (by intro h; subst h; exact ht hc)]
      rw [ite_eq_left_iff.mpr fun h => absurd hy h,
        ite_eq_left_iff.mpr fun h => absurd hx h]
      simp only [hS, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
        Function.update_self]
    simp_rw [hterm]
    rw [← Matrix.mul_apply]
    by_cases hctrl : ∀ c ∈ S, x c = true
    · rw [ite_eq_left_iff.mpr fun h => absurd hctrl h,
        ite_eq_left_iff.mpr fun h => absurd hctrl h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hctrl,
        ite_eq_right_iff.mpr fun h => absurd h hctrl, mul_one, hV, Matrix.one_apply]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i, i ≠ t → y i = z i
    · have h2 : ¬ ∀ i, i ≠ t → z i = x i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
      rw [ctrlOp_apply ∅ t Vᴴ z x]; simp [h2]
    · rw [ctrlOp_mul_gen (Finset.notMem_empty t) ht]; simp [h1]

/-! ### `Bool`-indexed elementary `2 × 2` matrices and basic circuits over `𝒢_8` -/

/-- `Bool`-indexed Pauli `X = [[0, 1], [1, 0]]`. -/
@[expose] def matBoolX : Matrix Bool Bool ℂ := Matrix.of fun y x => if y = !x then 1 else 0

/-- `Bool`-indexed Pauli `Z = diag(1, -1)`. -/
@[expose] def matBoolZ : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y = x then (if x then -1 else 1) else 0

/-- `Bool`-indexed Hadamard `H = (1/√2)[[1, 1], [1, -1]]`. -/
@[expose] noncomputable def matBoolH : Matrix Bool Bool ℂ := Gate.hadamardMatrix

/-- `Bool`-indexed phase gate `S = diag(1, i)`. -/
@[expose] def matBoolS : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y = x then (if x then Complex.I else 1) else 0

/-- `Bool`-indexed cyclotomic phase gate `T_n = diag(1, ζ_n)`. -/
@[expose] noncomputable def matBoolT (n : ℕ) : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y = x then (if x then zeta n else 1) else 0

/-- `Bool`-indexed `G_T = diag(ζ_8, ζ_8⁻¹) ∈ SU_2(ℛ_8)`. -/
@[expose] noncomputable def matBoolGT : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y = x then (if x then star (zeta 8) else zeta 8) else 0

/-- `Bool`-indexed `iZ = diag(i, -i) ∈ SU_2(ℛ_8)`. -/
@[expose] def matBoolIZ : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y = x then (if x then -Complex.I else Complex.I) else 0

/-- `Bool`-indexed `iX = [[0, i], [i, 0]] ∈ SU_2(ℛ_8)`. -/
@[expose] def matBoolIX : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y = !x then Complex.I else 0

/-- `Bool`-indexed `iH = i • H ∈ SU_2(ℛ_8)`. -/
@[expose] noncomputable def matBoolIH : Matrix Bool Bool ℂ := Complex.I • matBoolH

/-- `Bool`-indexed `G_H = Z * H = (1/√2)[[1, 1], [-1, 1]] ∈ SU_2(ℛ_8)`. -/
@[expose] noncomputable def matBoolGH : Matrix Bool Bool ℂ := matBoolZ * matBoolH

/-- `Bool`-indexed `G_X = Z * X = [[0, 1], [-1, 0]] ∈ SU_2(ℛ_8)`. -/
@[expose] def matBoolGX : Matrix Bool Bool ℂ := matBoolZ * matBoolX

/-- `Bool`-indexed `A = S * H * T_8 * H` satisfying `A Z A† = H`. -/
@[expose] noncomputable def matBoolA : Matrix Bool Bool ℂ :=
  matBoolS * matBoolH * matBoolT 8 * matBoolH

/-- `Fin 2`-indexed `G_T = diag(ζ_8, ζ_8⁻¹) ∈ SU_2(ℛ_8)`. -/
@[expose] noncomputable def matGT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then (if i = 0 then zeta 8 else star (zeta 8)) else 0

/-- `Fin 2`-indexed `G_H = Z H = (1/√2)[[1, 1], [-1, 1]] ∈ SU_2(ℛ_8)`. -/
@[expose] noncomputable def matGH : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 1 ∧ j = 0 then -1 else 1

/-- `Fin 2`-indexed `G_X = Z X = [[0, 1], [-1, 0]] ∈ SU_2(ℛ_8)`. -/
@[expose] def matGX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0

/-- Entrywise formula for `matBoolX`. -/
theorem matBoolX_apply (y x : Bool) : matBoolX y x = if y = !x then 1 else 0 := rfl

/-- Entrywise formula for `matBoolZ`. -/
theorem matBoolZ_apply (y x : Bool) :
    matBoolZ y x = if y = x then (if x then -1 else 1) else 0 := rfl

/-- Entrywise formula for `matBoolH`. -/
theorem matBoolH_apply (y x : Bool) : matBoolH y x = Gate.hadamardMatrix y x := rfl

/-- Entrywise formula for `matBoolS`. -/
theorem matBoolS_apply (y x : Bool) :
    matBoolS y x = if y = x then (if x then Complex.I else 1) else 0 := rfl

/-- Entrywise formula for `matBoolT n`. -/
theorem matBoolT_apply (n : ℕ) (y x : Bool) :
    matBoolT n y x = if y = x then (if x then zeta n else 1) else 0 := rfl

/-- Entrywise formula for `matBoolGT`. -/
theorem matBoolGT_apply (y x : Bool) :
    matBoolGT y x = if y = x then (if x then star (zeta 8) else zeta 8) else 0 := rfl

/-- Entrywise formula for `matBoolIX`. -/
theorem matBoolIX_apply (y x : Bool) : matBoolIX y x = if y = !x then Complex.I else 0 := rfl

/-- Entrywise formula for `matBoolGH`. -/
theorem matBoolGH_apply (y x : Bool) : matBoolGH y x = (matBoolZ * matBoolH) y x := rfl

/-- Entrywise formula for `matBoolGX`. -/
theorem matBoolGX_apply (y x : Bool) : matBoolGX y x = (matBoolZ * matBoolX) y x := rfl

/-- Entrywise formula for `matGT`. -/
theorem matGT_apply (i j : Fin 2) :
    matGT i j = if i = j then (if i = 0 then zeta 8 else star (zeta 8)) else 0 := rfl

/-- Entrywise formula for `matGH`. -/
theorem matGH_apply (i j : Fin 2) :
    matGH i j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 1 ∧ j = 0 then -1 else 1 := rfl

/-- Entrywise formula for `matGX`. -/
theorem matGX_apply (i j : Fin 2) :
    matGX i j = match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0 := rfl

/-- Helper: `star (zeta 8) * zeta 8 = 1`. -/
theorem star_zeta_eight_mul : star (zeta 8) * zeta 8 = 1 := by
  rw [conj_zeta_eq_inv (by norm_num), inv_mul_cancel₀ (zeta_ne_zero 8)]

private theorem zeta_eight_eq_div_sqrt_two :
    zeta 8 = (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hmul := zeta_eight_mul_inv_sqrt_two
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by push_cast; rfl
  rw [hinv] at hmul
  field_simp [hne] at hmul ⊢
  linear_combination ((Real.sqrt 2 : ℝ) : ℂ) * hmul / 2 + (1 + Complex.I) * hsq / 2

/-- Helper: `zeta 8 + star (zeta 8) = √2`. -/
theorem zeta_eight_add_star : zeta 8 + star (zeta 8) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h1 : zeta 8 = (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := zeta_eight_eq_div_sqrt_two
  have h2 : star (zeta 8) = (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [h1, star_div₀, star_add, star_one, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  rw [h2, h1]
  field_simp [hne]
  linear_combination -hsq

/-- Helper: `zeta 8 - star (zeta 8) = i * √2`. -/
theorem zeta_eight_sub_star : zeta 8 - star (zeta 8) = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h1 : zeta 8 = (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := zeta_eight_eq_div_sqrt_two
  have h2 : star (zeta 8) = (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [h1, star_div₀, star_add, star_one, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  rw [h2, h1]
  field_simp [hne]
  linear_combination -Complex.I * hsq

private theorem inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### `2 × 2` matrix identities -/

theorem matBoolX_mul_self : matBoolX * matBoolX = 1 := by
  ext y x; cases y <;> cases x <;> simp [matBoolX, Matrix.mul_apply]

theorem matBoolH_conjTranspose : matBoolHᴴ = matBoolH :=
  Gate.star_hadamardMatrix

theorem matBoolH_mul_self : matBoolH * matBoolH = 1 := by
  have h := Gate.hadamardMatrix_mem_unitaryGroup.2
  rwa [Gate.star_hadamardMatrix] at h

private theorem matBoolS_sq : matBoolS * matBoolS = matBoolZ := by
  ext y x; cases y <;> cases x <;> simp [matBoolS, matBoolZ, Matrix.mul_apply]

private theorem matBoolH_Z_H : matBoolH * matBoolZ * matBoolH = matBoolX := by
  ext y x
  cases y <;> cases x <;>
    simp [matBoolH, Gate.hadamardMatrix, matBoolZ, matBoolX, Matrix.mul_apply] <;>
    linear_combination 2 * inv_sqrt_two_sq

private theorem matBoolT8_conj_X :
    (matBoolT 8)ᴴ * matBoolX * matBoolT 8 * matBoolX = matBoolGT := by
  ext y x
  cases y <;> cases x <;>
    simp [matBoolT, matBoolX, matBoolGT, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def]

theorem matBoolGT_sq : matBoolGT * matBoolGT = matBoolIZ := by
  have h1 : zeta 8 * zeta 8 = Complex.I := by rw [← sq, zeta_eight_sq]
  have h2 : (starRingEnd ℂ) (zeta 8) * (starRingEnd ℂ) (zeta 8) = -Complex.I := by
    rw [← RCLike.star_def, ← star_mul, h1, RCLike.star_def, Complex.conj_I]
  ext y x
  cases y <;> cases x <;>
    simp [matBoolGT, matBoolIZ, Matrix.mul_apply, RCLike.star_def, h1, h2]

theorem matBoolGT_comm_X :
    matBoolGT * matBoolX * matBoolGTᴴ * matBoolX = matBoolIZ := by
  have h1 : zeta 8 * zeta 8 = Complex.I := by rw [← sq, zeta_eight_sq]
  have h2 : (starRingEnd ℂ) (zeta 8) * (starRingEnd ℂ) (zeta 8) = -Complex.I := by
    rw [← RCLike.star_def, ← star_mul, h1, RCLike.star_def, Complex.conj_I]
  ext y x
  cases y <;> cases x <;>
    simp [matBoolGT, matBoolX, matBoolIZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, h1, h2]

theorem matBoolH_IZ_H : matBoolH * matBoolIZ * matBoolH = matBoolIX := by
  have hIZ : matBoolIZ = Complex.I • matBoolZ := by
    ext y x; cases y <;> cases x <;> simp [matBoolIZ, matBoolZ]
  have hIX : matBoolIX = Complex.I • matBoolX := by
    ext y x; cases y <;> cases x <;> simp [matBoolIX, matBoolX]
  rw [hIZ, hIX, Matrix.mul_smul, Matrix.smul_mul, matBoolH_Z_H]

theorem matBoolA_unitary : matBoolA * matBoolAᴴ = 1 := by
  have hS : matBoolS * matBoolSᴴ = 1 := by
    ext y x; cases y <;> cases x <;>
      simp [matBoolS, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hT : matBoolT 8 * (matBoolT 8)ᴴ = 1 := by
    have hzz : zeta 8 * (starRingEnd ℂ) (zeta 8) = 1 := by
      rw [← RCLike.star_def, mul_comm]; exact star_zeta_eight_mul
    ext y x; cases y <;> cases x <;>
      simp [matBoolT, Matrix.mul_apply, Matrix.conjTranspose_apply, hzz]
  calc matBoolA * matBoolAᴴ
      = matBoolS * matBoolH * matBoolT 8 * (matBoolH * matBoolHᴴ) *
          (matBoolT 8)ᴴ * matBoolHᴴ * matBoolSᴴ := by
        simp only [matBoolA, Matrix.conjTranspose_mul, mul_assoc]
    _ = matBoolS * matBoolH * (matBoolT 8 * (matBoolT 8)ᴴ) * matBoolHᴴ * matBoolSᴴ := by
        rw [matBoolH_conjTranspose, matBoolH_mul_self, mul_one]; simp only [mul_assoc]
    _ = matBoolS * (matBoolH * matBoolHᴴ) * matBoolSᴴ := by
        rw [hT, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [matBoolH_conjTranspose, matBoolH_mul_self, mul_one, hS]

private theorem matBoolSHT_X_THS :
    matBoolS * matBoolH * matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolH * matBoolSᴴ =
      matBoolH := by
  have hadd : zeta 8 + star (zeta 8) = ((Real.sqrt 2 : ℝ) : ℂ) := zeta_eight_add_star
  have hsub : zeta 8 - star (zeta 8) = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) := zeta_eight_sub_star
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcore : matBoolH * matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolH =
      Matrix.of fun y x =>
        if y = false ∧ x = false then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else if y = false ∧ x = true then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else if y = true ∧ x = false then -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    ext y x
    cases y <;> cases x <;>
      simp only [matBoolH, Gate.hadamardMatrix, matBoolT, matBoolX, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_bool, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, Bool.and_self, Bool.and_false,
        Bool.false_and, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, one_mul,
        neg_mul, mul_neg, neg_zero, Complex.ofReal_inv, star_zero, star_one, and_self, and_false,
        false_and]
    · field_simp [hne]; linear_combination hadd
    · field_simp [hne]; linear_combination hsub
    · field_simp [hne]; linear_combination -hsub
    · field_simp [hne]; linear_combination -hadd
  calc matBoolS * matBoolH * matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolH * matBoolSᴴ
      = matBoolS * (matBoolH * matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolH) * matBoolSᴴ := by
        simp only [mul_assoc]
    _ = matBoolH := by
        rw [hcore]
        ext y x
        cases y <;> cases x <;>
          simp [matBoolS, matBoolH, Gate.hadamardMatrix, Matrix.mul_apply,
            Matrix.conjTranspose_apply] <;> ring_nf <;> simp [Complex.I_sq]

private theorem matBoolA_Z_A : matBoolA * matBoolZ * matBoolAᴴ = matBoolH := by
  calc matBoolA * matBoolZ * matBoolAᴴ
      = matBoolS * matBoolH * matBoolT 8 * (matBoolH * matBoolZ * matBoolH) *
          (matBoolT 8)ᴴ * matBoolH * matBoolSᴴ := by
        simp only [matBoolA, Matrix.conjTranspose_mul, matBoolH_conjTranspose, mul_assoc]
    _ = matBoolH := by rw [matBoolH_Z_H, matBoolSHT_X_THS]

theorem matBoolA_IZ_A : matBoolA * matBoolIZ * matBoolAᴴ = matBoolIH := by
  have hIZ : matBoolIZ = Complex.I • matBoolZ := by
    ext y x; cases y <;> cases x <;> simp [matBoolIZ, matBoolZ]
  rw [hIZ, Matrix.mul_smul, Matrix.smul_mul, matBoolA_Z_A, matBoolIH]

theorem matBoolT8_comm_IX :
    (matBoolT 8)ᴴ * matBoolIX * matBoolT 8 * matBoolIXᴴ = matBoolGT := by
  have hIX : matBoolIX = Complex.I • matBoolX := by
    ext y x; cases y <;> cases x <;> simp [matBoolIX, matBoolX]
  have hXstar : matBoolXᴴ = matBoolX := by
    ext y x; cases y <;> cases x <;> simp [matBoolX, Matrix.conjTranspose_apply]
  rw [hIX, Matrix.conjTranspose_smul, hXstar]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hI : star Complex.I * Complex.I = 1 := by simp [RCLike.star_def]
  rw [hI, one_smul, matBoolT8_conj_X]

theorem matBoolIZ_cube_mul_IH : matBoolIZ ^ 3 * matBoolIH = matBoolGH := by
  have hIZ : matBoolIZ = Complex.I • matBoolZ := by
    ext y x; cases y <;> cases x <;> simp [matBoolIZ, matBoolZ]
  have hZ2 : matBoolZ * matBoolZ = 1 := by
    ext y x; cases y <;> cases x <;> simp [matBoolZ, Matrix.mul_apply]
  have hIZ3 : matBoolIZ ^ 3 = (-Complex.I) • matBoolZ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, hIZ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZ2, one_mul]
    congr 1; simp
  rw [hIZ3, matBoolIH, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : -Complex.I * Complex.I = 1 := by simp
  rw [hI, one_smul, matBoolGH]

theorem matBoolIZ_cube_mul_IX : matBoolIZ ^ 3 * matBoolIX = matBoolGX := by
  have hIZ : matBoolIZ = Complex.I • matBoolZ := by
    ext y x; cases y <;> cases x <;> simp [matBoolIZ, matBoolZ]
  have hIX : matBoolIX = Complex.I • matBoolX := by
    ext y x; cases y <;> cases x <;> simp [matBoolIX, matBoolX]
  have hZ2 : matBoolZ * matBoolZ = 1 := by
    ext y x; cases y <;> cases x <;> simp [matBoolZ, Matrix.mul_apply]
  have hIZ3 : matBoolIZ ^ 3 = (-Complex.I) • matBoolZ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, hIZ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZ2, one_mul]
    congr 1; simp
  rw [hIZ3, hIX, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : -Complex.I * Complex.I = 1 := by simp
  rw [hI, one_smul, matBoolGX]

/-! ### Elementary 1-qubit and 2-qubit circuits over `𝒢_n` / `𝒢_8` -/

/-- Helper embedding selecting a single wire `t : Fin N`. -/
private def singleWire {N : ℕ} (t : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => t, fun i j _ => Subsingleton.elim i j⟩

/-- Helper embedding selecting two distinct wires `c, t : Fin N`. -/
private def pairWire {N : ℕ} {c t : Fin N} (hne : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [hne.symm]⟩

private theorem ctrlOp_empty_eq_place_single {N : ℕ} (t : Fin N)
    (M : Matrix Bool Bool ℂ) (g : Gate 1)
    (hMg : ∀ b c : Bool, M b c = g (fun _ => b) (fun _ => c)) :
    ctrlOp ∅ t M = (place (singleWire t) g : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  ext y x
  rw [ctrlOp_apply, place_apply]
  have hiff : (∀ i, i ≠ t → y i = x i) ↔
      (∀ j, (¬ ∃ i : Fin 1, singleWire t i = j) → y j = x j) := by
    refine forall_congr' fun j => imp_congr_left ?_
    exact ⟨fun hjt ⟨_, h⟩ => hjt h.symm, fun h heq => h ⟨0, heq.symm⟩⟩
  rw [if_congr hiff rfl rfl]
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
  split_ifs
  · exact (hMg (y t) (x t)).trans (congrArg₂ g (funext fun _ => rfl) (funext fun _ => rfl))
  · rfl

private theorem ctrlOp_empty_eq_place_H {N : ℕ} (t : Fin N) :
    ctrlOp ∅ t matBoolH = (place (singleWire t) gateH : Matrix (Fin N → Bool) (Fin N →
      Bool) ℂ) :=
  ctrlOp_empty_eq_place_single t matBoolH gateH fun b c => by
    simp only [matBoolH, Gate.hadamardMatrix, Gate.hadamard_apply]

private theorem ctrlOp_empty_eq_place_S {N : ℕ} (t : Fin N) :
    ctrlOp ∅ t matBoolS = (place (singleWire t) gateS : Matrix (Fin N → Bool) (Fin N →
      Bool) ℂ) :=
  ctrlOp_empty_eq_place_single t matBoolS gateS fun b c => by simp [matBoolS, gateS_apply]

private theorem ctrlOp_empty_eq_place_T {n N : ℕ} (hn : n ≠ 0) (t : Fin N) :
    ctrlOp ∅ t (matBoolT n) =
      (place (singleWire t) (gateT n) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
  ctrlOp_empty_eq_place_single t (matBoolT n) (gateT n) fun b c => by
    simp [matBoolT, gateT_apply hn]

private theorem ctrlOp_singleton_X_eq_place_cnot {N : ℕ} {c t : Fin N} (hne : c ≠ t) :
    ctrlOp {c} t matBoolX =
      (place (pairWire hne) gateCX : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  ext y x
  rw [ctrlOp_apply, place_apply, Gate.cnot_apply]
  have hpair0 : pairWire hne 0 = c := rfl
  have hpair1 : pairWire hne 1 = t := rfl
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · have hag : ∀ j, (¬ ∃ i : Fin 2, pairWire hne i = j) → y j = x j := fun j hj =>
      hoff j (fun h => hj ⟨1, h.symm⟩)
    rw [ite_eq_left_iff.mpr fun h => absurd hoff h, ite_eq_left_iff.mpr fun h => absurd hag h]
    have hiff_upd : (y ∘ pairWire hne = Function.update (x ∘ pairWire hne) 1
        ((x ∘ pairWire hne) 1 ^^ (x ∘ pairWire hne) 0)) ↔ y t = (x t ^^ x c) := by
      constructor
      · intro h
        simpa [Function.comp_apply, hpair0, hpair1] using congrFun h 1
      · intro ht'
        funext i; fin_cases i
        · simp [Function.comp_apply, hpair0, hoff c hne]
        · simp [Function.comp_apply, hpair0, hpair1, ht']
    rw [if_congr hiff_upd rfl rfl]
    simp only [Finset.mem_singleton, forall_eq]
    cases hc : x c <;> cases hy : y t <;> cases hx : x t <;> simp [matBoolX]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
    by_cases hag : ∀ j, (¬ ∃ i : Fin 2, pairWire hne i = j) → y j = x j
    · rw [ite_eq_left_iff.mpr fun h => absurd hag h]
      by_cases hct : y c = x c
      · exfalso; apply hoff; intro i hit
        by_cases hic : i = c
        · rw [hic, hct]
        · exact hag i fun ⟨k, hk⟩ => by fin_cases k <;> simp_all [pairWire]
      · have hne_fn : y ∘ pairWire hne ≠ Function.update (x ∘ pairWire hne) 1
            ((x ∘ pairWire hne) 1 ^^ (x ∘ pairWire hne) 0) := fun h =>
          hct (by simpa [Function.comp_apply, hpair0] using congrFun h 0)
        rw [ite_eq_right_iff.mpr fun h => absurd h hne_fn]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hag]

/-- Single-qubit `H` on wire `t` has a circuit over `𝒢_n`. -/
theorem hasCircuitOver_H (n : ℕ) {N : ℕ} (t : Fin N) :
    HasCircuitOver n N (ctrlOp ∅ t matBoolH) := by
  rw [ctrlOp_empty_eq_place_H]
  exact hasCircuitOver_placed gateH (singleWire t) (Or.inl rfl)

/-- Single-qubit `S` on wire `t` has a circuit over `𝒢_n`. -/
theorem hasCircuitOver_S (n : ℕ) {N : ℕ} (t : Fin N) :
    HasCircuitOver n N (ctrlOp ∅ t matBoolS) := by
  rw [ctrlOp_empty_eq_place_S]
  exact hasCircuitOver_placed gateS (singleWire t) (Or.inr (Or.inl rfl))

/-- Single-qubit `T_n` on wire `t` has a circuit over `𝒢_n` (`n ≠ 0`). -/
theorem hasCircuitOver_T {n N : ℕ} (hn : n ≠ 0) (t : Fin N) :
    HasCircuitOver n N (ctrlOp ∅ t (matBoolT n)) := by
  rw [ctrlOp_empty_eq_place_T hn]
  exact hasCircuitOver_placed (gateT n) (singleWire t) (Or.inr (Or.inr (Or.inr rfl)))

/-- Two-qubit `CX(c, t)` has a circuit over `𝒢_n`. -/
theorem hasCircuitOver_CX (n : ℕ) {N : ℕ} {c t : Fin N} (hne : c ≠ t) :
    HasCircuitOver n N (ctrlOp {c} t matBoolX) := by
  rw [ctrlOp_singleton_X_eq_place_cnot hne]
  exact hasCircuitOver_placed gateCX (pairWire hne) (Or.inr (Or.inr (Or.inl rfl)))

/-- Single-qubit `Z = S^2` on wire `t` has a circuit over `𝒢_n`. -/
theorem hasCircuitOver_Z (n : ℕ) {N : ℕ} (t : Fin N) :
    HasCircuitOver n N (ctrlOp ∅ t matBoolZ) := by
  rw [← matBoolS_sq, ← ctrlOp_mul (Finset.notMem_empty t)]
  exact (hasCircuitOver_S n t).mul (hasCircuitOver_S n t)

/-- Single-qubit `X = H Z H` on wire `t` has a circuit over `𝒢_n`. -/
theorem hasCircuitOver_X (n : ℕ) {N : ℕ} (t : Fin N) :
    HasCircuitOver n N (ctrlOp ∅ t matBoolX) := by
  rw [← matBoolH_Z_H, ← ctrlOp_mul (Finset.notMem_empty t), ← ctrlOp_mul (Finset.notMem_empty t)]
  exact ((hasCircuitOver_H n t).mul (hasCircuitOver_Z n t)).mul (hasCircuitOver_H n t)

/-- Single-qubit `A = S H T_8 H` on wire `t` has a circuit over `𝒢_8`. -/
theorem hasCircuitOver_A {N : ℕ} (t : Fin N) :
    HasCircuitOver 8 N (ctrlOp ∅ t matBoolA) := by
  rw [matBoolA, ← ctrlOp_mul (Finset.notMem_empty t), ← ctrlOp_mul (Finset.notMem_empty t),
    ← ctrlOp_mul (Finset.notMem_empty t)]
  exact (((hasCircuitOver_S 8 t).mul (hasCircuitOver_H 8 t)).mul
    (hasCircuitOver_T (by norm_num) t)).mul (hasCircuitOver_H 8 t)

/-- 7-gate `CH(c, t)` over `𝒢_8`: `(S H T_8)(t) CX(c, t) (S H T_8)†(t)`. -/
theorem hasCircuitOver_CH {N : ℕ} {c t : Fin N} (hne : c ≠ t) :
    HasCircuitOver 8 N (ctrlOp {c} t matBoolH) := by
  have ht : t ∉ ({c} : Finset (Fin N)) := by simpa using hne.symm
  let B := matBoolS * matBoolH * matBoolT 8
  have hB_unit : B * Bᴴ = 1 := by
    have h1 := matBoolA_unitary
    have hAB : matBoolA = B * matBoolH := rfl
    rw [hAB, Matrix.conjTranspose_mul, matBoolH_conjTranspose] at h1
    calc B * Bᴴ = B * (matBoolH * matBoolH) * Bᴴ := by rw [matBoolH_mul_self, mul_one]
      _ = B * matBoolH * (matBoolH * Bᴴ) := by simp only [mul_assoc]
      _ = 1 := h1
  have hBXB : B * matBoolX * Bᴴ = matBoolH := by
    simpa only [B, Matrix.conjTranspose_mul, matBoolH_conjTranspose, mul_assoc] using
      matBoolSHT_X_THS
  have hB_circ : HasCircuitOver 8 N (ctrlOp ∅ t B) := by
    rw [← ctrlOp_mul (Finset.notMem_empty t), ← ctrlOp_mul (Finset.notMem_empty t)]
    exact ((hasCircuitOver_S 8 t).mul (hasCircuitOver_H 8 t)).mul (hasCircuitOver_T (by norm_num) t)
  rw [← hBXB, ← ctrlOp_conj_empty ht hB_unit, ← ctrlOp_conjTranspose (Finset.notMem_empty t)]
  exact hB_circ.conj (by norm_num) (hasCircuitOver_CX 8 hne)

/-- 4-gate `C^1(G_T)(c, t)` over `𝒢_8`: `T_8†(t) CX(c, t) T_8(t) CX(c, t)`. -/
theorem hasCircuitOver_C1_GT {N : ℕ} {c t : Fin N} (hne : c ≠ t) :
    HasCircuitOver 8 N (ctrlOp {c} t matBoolGT) := by
  have ht : t ∉ ({c} : Finset (Fin N)) := by simpa using hne.symm
  have heq : ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp {c} t matBoolX *
      ctrlOp ∅ t (matBoolT 8) * ctrlOp {c} t matBoolX = ctrlOp {c} t matBoolGT := by
    have hT_unit : (matBoolT 8)ᴴ * matBoolT 8 = 1 := by
      have hzz : (starRingEnd ℂ) (zeta 8) * zeta 8 = 1 := by
        rw [← RCLike.star_def]; exact star_zeta_eight_mul
      ext y x; cases y <;> cases x <;>
        simp [matBoolT, Matrix.mul_apply, Matrix.conjTranspose_apply, hzz]
    ext y x
    rw [show ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp {c} t matBoolX * ctrlOp ∅ t (matBoolT 8) *
        ctrlOp {c} t matBoolX =
        (ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp {c} t matBoolX) *
        (ctrlOp ∅ t (matBoolT 8) * ctrlOp {c} t matBoolX) by simp only [mul_assoc]]
    rw [Matrix.mul_apply, ctrlOp_apply]
    by_cases hoff : ∀ i, i ≠ t → y i = x i
    · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
      rw [sum_update_bool t x _ fun z hnot => by
        rw [ctrlOp_mul_gen (Finset.notMem_empty t) ht _ _ z x]; simp [hnot]]
      have hterm : ∀ b : Bool,
          (ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp {c} t matBoolX) y (Function.update x t b) *
          (ctrlOp ∅ t (matBoolT 8) * ctrlOp {c} t matBoolX) (Function.update x t b) x =
          ((matBoolT 8)ᴴ * (if x c = true then matBoolX else 1)) (y t) b *
          (matBoolT 8 * (if x c = true then matBoolX else 1)) b (x t) := fun b => by
        rw [ctrlOp_mul_gen (Finset.notMem_empty t) ht, ctrlOp_mul_gen (Finset.notMem_empty t) ht]
        have hy : ∀ i, i ≠ t → y i = Function.update x t b i := fun i hi => by
          rw [Function.update_of_ne hi]; exact hoff i hi
        have hx : ∀ i, i ≠ t → Function.update x t b i = x i := fun i hi =>
          Function.update_of_ne hi b x
        rw [ite_eq_left_iff.mpr fun h => absurd hy h, ite_eq_left_iff.mpr fun h => absurd hx h]
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
          Finset.mem_singleton, forall_eq, Function.update_of_ne hne, Function.update_self,
          ↓reduceIte]
      simp_rw [hterm, ← Matrix.mul_apply]
      cases hc : x c
      · simp only [Finset.mem_singleton, forall_eq, hc, Bool.false_eq_true, ↓reduceIte]
        rw [mul_one, mul_one, hT_unit, Matrix.one_apply]
      · simp only [Finset.mem_singleton, forall_eq, hc, ↓reduceIte]
        rw [show (matBoolT 8)ᴴ * matBoolX * (matBoolT 8 * matBoolX) = matBoolGT by
          rw [← mul_assoc, matBoolT8_conj_X]]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, i ≠ t → y i = z i
      · have h2 : ¬ ∀ i, i ≠ t → z i = x i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
        rw [ctrlOp_mul_gen (Finset.notMem_empty t) ht _ _ z x]; simp [h2]
      · rw [ctrlOp_mul_gen (Finset.notMem_empty t) ht _ _ y z]; simp [h1]
  rw [← heq, ← ctrlOp_conjTranspose (Finset.notMem_empty t)]
  exact ((((hasCircuitOver_T (by norm_num) t).conjTranspose (by norm_num)).mul
    (hasCircuitOver_CX 8 hne)).mul (hasCircuitOver_T (by norm_num) t)).mul
    (hasCircuitOver_CX 8 hne)

/-! ### 15-gate Toffoli `C^2(X)` over `𝒢_8` -/

/-- Exact 15-gate Toffoli circuit `C^2(X)(c₁, c₂; t)` over `𝒢_8` (Nielsen & Chuang Fig. 4.9). -/
theorem hasCircuitOver_toffoli {N : ℕ} {c₁ c₂ t : Fin N}
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    HasCircuitOver 8 N (ctrlOp {c₁, c₂} t matBoolX) := by
  have ht12 : t ∉ ({c₁, c₂} : Finset (Fin N)) := by simp [h1t.symm, h2t.symm]
  have ht1 : t ∉ ({c₁} : Finset (Fin N)) := by simpa using h1t.symm
  have ht2 : t ∉ ({c₂} : Finset (Fin N)) := by simpa using h2t.symm
  -- Part 1: diagonal phase `D = ctrlOp {c₁, c₂} t (i • 1)` via 5 gates on `(c₁, c₂)`:
  -- `CX(c₁, c₂) * T_8†(c₂) * T_8(c₁) * CX(c₁, c₂) * T_8(c₂)`.
  let D : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    ctrlOp {c₁} c₂ matBoolX * ctrlOp ∅ c₂ (matBoolT 8)ᴴ * ctrlOp ∅ c₁ (matBoolT 8) *
      ctrlOp {c₁} c₂ matBoolX * ctrlOp ∅ c₂ (matBoolT 8)
  have hD_circ : HasCircuitOver 8 N D := by
    dsimp only [D]
    rw [← ctrlOp_conjTranspose (Finset.notMem_empty c₂)]
    exact ((((hasCircuitOver_CX 8 h12).mul
      ((hasCircuitOver_T (by norm_num) c₂).conjTranspose (by norm_num))).mul
      (hasCircuitOver_T (by norm_num) c₁)).mul
      (hasCircuitOver_CX 8 h12)).mul (hasCircuitOver_T (by norm_num) c₂)
  have hD_eq : D = ctrlOp {c₁, c₂} t (Complex.I • (1 : Matrix Bool Bool ℂ)) := by
    have hdiag : ∀ (w : Fin N) (f : Bool → ℂ),
        (ctrlOp ∅ w (Matrix.of fun y x => if y = x then f x else 0)) =
        Matrix.diagonal fun x : Fin N → Bool => f (x w) := by
      intro w f; ext y x
      rw [ctrlOp_apply, Matrix.diagonal_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · have : ¬ (∀ i, i ≠ w → y i = x i) ∨ y w ≠ x w := by
          by_contra h; push Not at h; apply hyx; funext i
          by_cases hi : i = w
          · rw [hi, h.2]
          · exact h.1 i hi
        rcases this with h | h <;> simp [hyx, h]
    have hT1 : ctrlOp ∅ c₁ (matBoolT 8) =
        Matrix.diagonal fun x : Fin N → Bool => if x c₁ then zeta 8 else 1 := hdiag c₁ _
    have hT2 : ctrlOp ∅ c₂ (matBoolT 8) =
        Matrix.diagonal fun x : Fin N → Bool => if x c₂ then zeta 8 else 1 := hdiag c₂ _
    have hT2star : ctrlOp ∅ c₂ (matBoolT 8)ᴴ =
        Matrix.diagonal fun x : Fin N → Bool => if x c₂ then star (zeta 8) else 1 := by
      have hmt : (matBoolT 8)ᴴ =
          Matrix.of fun y x => if y = x then (if x then star (zeta 8) else 1) else 0 := by
        ext y x; cases y <;> cases x <;>
          simp [matBoolT, Matrix.conjTranspose_apply, RCLike.star_def]
      rw [hmt]; exact hdiag c₂ _
    let σ (x : Fin N → Bool) : Fin N → Bool :=
      if x c₁ then Function.update x c₂ (!x c₂) else x
    have hσ_inv : Function.Involutive σ := fun x => by
      dsimp only [σ]
      by_cases hc1 : x c₁ = true
      · simp only [hc1, ↓reduceIte, Function.update_of_ne h12]
        funext i; by_cases hi : i = c₂
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      · simp [hc1]
    have hCX_perm : ∀ y x : Fin N → Bool,
        ctrlOp {c₁} c₂ matBoolX y x = if y = σ x then 1 else 0 := fun y x => by
      rw [ctrlOp_apply]
      by_cases hy : y = σ x
      · subst hy
        have hoff : ∀ i, i ≠ c₂ → σ x i = x i := fun i hi => by
          dsimp only [σ]; split_ifs <;> simp [Function.update_of_ne hi]
        rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
        simp only [↓reduceIte, Finset.mem_singleton, forall_eq]
        by_cases hc1 : x c₁ = true <;> simp [σ, hc1, matBoolX]
      · simp only [hy, ↓reduceIte]
        by_cases hoff : ∀ i, i ≠ c₂ → y i = x i
        · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
          simp only [Finset.mem_singleton, forall_eq]
          by_cases hc1 : x c₁ = true
          · simp only [hc1, ↓reduceIte, matBoolX, Matrix.of_apply]
            have hne : y c₂ ≠ !x c₂ := fun h => hy (funext fun i => by
              by_cases hi : i = c₂
              · rw [hi, h]; simp [σ, hc1]
              · simp [σ, hc1, Function.update_of_ne hi, hoff i hi])
            simp [hne]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hc1]
            have hne : y c₂ ≠ x c₂ := fun h => hy (funext fun i => by
              by_cases hi : i = c₂
              · rw [hi, h]; simp [σ, hc1]
              · simp [σ, hc1, hoff i hi])
            simp [hne]
        · simp [hoff]
    have hmul_perm_left : ∀ (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool),
        (ctrlOp {c₁} c₂ matBoolX * A) y x = A (σ y) x := fun A y x => by
      rw [Matrix.mul_apply]
      simp_rw [hCX_perm]
      rw [Finset.sum_eq_single (σ y)]
      · rw [hσ_inv y]; simp
      · intro z _ hz
        have hne : y ≠ σ z := fun h => hz (by rw [h, hσ_inv])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmul_perm_right : ∀ (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool),
        (A * ctrlOp {c₁} c₂ matBoolX) y x = A y (σ x) := fun A y x => by
      rw [Matrix.mul_apply]
      simp_rw [hCX_perm]
      rw [Finset.sum_eq_single (σ x)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext y x
    have hD_assoc : D = (ctrlOp {c₁} c₂ matBoolX *
        ((ctrlOp ∅ c₂ (matBoolT 8)ᴴ * ctrlOp ∅ c₁ (matBoolT 8)) * ctrlOp {c₁} c₂ matBoolX)) *
        ctrlOp ∅ c₂ (matBoolT 8) := by
      simp only [D, mul_assoc]
    rw [hD_assoc, hT2, Matrix.mul_diagonal, hmul_perm_left, hmul_perm_right, hT2star, hT1,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ctrlOp_apply]
    have hσ_eq : σ y = σ x ↔ y = x := hσ_inv.injective.eq_iff
    rw [if_congr hσ_eq rfl rfl]
    by_cases hyx : y = x
    · subst hyx
      have hzz : (starRingEnd ℂ) (zeta 8) * zeta 8 = 1 := by
        rw [← RCLike.star_def]; exact star_zeta_eight_mul
      have hsq : zeta 8 * zeta 8 = Complex.I := by rw [← sq, zeta_eight_sq]
      simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
        Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      cases hc1 : y c₁ <;> cases hc2 : y c₂ <;>
        simp [σ, hc1, hc2, Function.update_of_ne h12, hzz, hsq]
    · have hnot : ¬ (∀ i, i ≠ t → y i = x i) ∨ y t ≠ x t := by
        by_contra h; push Not at h; apply hyx; funext i
        by_cases hi : i = t
        · rw [hi, h.2]
        · exact h.1 i hi
      simp only [hyx, ↓reduceIte]
      rcases hnot with h | h <;> simp [h]
  -- Part 2: `E = ctrlOp {c₁, c₂} t ((-i) • X)` via 10 gates acting only on wire `t`:
  -- `H(t) * T_8(t) * CX(c₁,t) * T_8†(t) * CX(c₂,t) * T_8(t) * CX(c₁,t) * T_8†(t) * CX(c₂,t) *
  -- H(t)`.
  let A1 := ctrlOp {c₁} t matBoolX
  let A2 := ctrlOp {c₂} t matBoolX
  let B0 := ctrlOp ∅ t (matBoolT 8)
  let B1 := ctrlOp ∅ t (matBoolT 8)ᴴ
  let E_mid := B0 * A1 * B1 * A2 * B0 * A1 * B1 * A2
  let E := ctrlOp ∅ t matBoolH * E_mid * ctrlOp ∅ t matBoolH
  have hE_circ : HasCircuitOver 8 N E := by
    have hB0 : HasCircuitOver 8 N B0 := hasCircuitOver_T (by norm_num) t
    have hB1 : HasCircuitOver 8 N B1 := by
      dsimp only [B1]; rw [← ctrlOp_conjTranspose (Finset.notMem_empty t)]
      exact hB0.conjTranspose (by norm_num)
    have hA1 : HasCircuitOver 8 N A1 := hasCircuitOver_CX 8 h1t
    have hA2 : HasCircuitOver 8 N A2 := hasCircuitOver_CX 8 h2t
    have hMid : HasCircuitOver 8 N E_mid :=
      ((((((hB0.mul hA1).mul hB1).mul hA2).mul hB0).mul hA1).mul hB1).mul hA2
    exact ((hasCircuitOver_H 8 t).mul hMid).mul (hasCircuitOver_H 8 t)
  -- Define a 1-wire block predicate to multiply the 8 middle factors cleanly!
  have hblock_mul : ∀ (f g : (Fin N → Bool) → Matrix Bool Bool ℂ),
      (∀ x b, f (Function.update x t b) = f x) →
      (Matrix.of fun y x : Fin N → Bool =>
        if ∀ i, i ≠ t → y i = x i then f x (y t) (x t) else 0) *
      (Matrix.of fun y x : Fin N → Bool =>
        if ∀ i, i ≠ t → y i = x i then g x (y t) (x t) else 0) =
      Matrix.of fun y x : Fin N → Bool =>
        if ∀ i, i ≠ t → y i = x i then (f x * g x) (y t) (x t) else 0 := by
    intro f g hfind
    ext y x
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hoff : ∀ i, i ≠ t → y i = x i
    · rw [ite_eq_left_iff.mpr fun h => absurd hoff h, Matrix.mul_apply]
      rw [sum_update_bool t x _ fun z hnot => by simp [hnot]]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hy : ∀ i, i ≠ t → y i = Function.update x t b i := fun i hi => by
        rw [Function.update_of_ne hi]; exact hoff i hi
      have hx : ∀ i, i ≠ t → Function.update x t b i = x i := fun i hi =>
        Function.update_of_ne hi b x
      simp only [Matrix.of_apply]
      rw [ite_eq_left_iff.mpr fun h => absurd hy h, ite_eq_left_iff.mpr fun h => absurd hx h]
      simp only [Function.update_self, hfind]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, i ≠ t → y i = z i
      · have h2 : ¬ ∀ i, i ≠ t → z i = x i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
        simp [h2]
      · simp [h1]
  have hctrl_block : ∀ (S : Finset (Fin N)) (M : Matrix Bool Bool ℂ),
      ctrlOp S t M = Matrix.of fun y x : Fin N → Bool =>
        if ∀ i, i ≠ t → y i = x i then (if ∀ c ∈ S, x c = true then M else 1) (y t) (x t)
        else 0 := fun S M => by
    ext y x; rw [ctrlOp_apply, Matrix.of_apply]
    split_ifs <;> simp_all [Matrix.one_apply]
  have hE_mid_eq : E_mid = ctrlOp {c₁, c₂} t ((-Complex.I) • matBoolZ) := by
    let fA1 (x : Fin N → Bool) : Matrix Bool Bool ℂ := if x c₁ then matBoolX else 1
    let fA2 (x : Fin N → Bool) : Matrix Bool Bool ℂ := if x c₂ then matBoolX else 1
    have hA1_b : A1 = Matrix.of fun y x : Fin N → Bool => if ∀ i, i ≠ t →
      y i = x i then fA1 x (y t) (x t) else 0 := by
      simpa [A1, fA1] using hctrl_block {c₁} matBoolX
    have hA2_b : A2 = Matrix.of fun y x : Fin N → Bool => if ∀ i, i ≠ t →
      y i = x i then fA2 x (y t) (x t) else 0 := by
      simpa [A2, fA2] using hctrl_block {c₂} matBoolX
    have hB0_b : B0 = Matrix.of fun y x : Fin N → Bool =>
        if ∀ i, i ≠ t → y i = x i then (matBoolT 8) (y t) (x t) else 0 := by
      simpa [B0] using hctrl_block ∅ (matBoolT 8)
    have hB1_b : B1 = Matrix.of fun y x : Fin N → Bool =>
        if ∀ i, i ≠ t → y i = x i then (matBoolT 8)ᴴ (y t) (x t) else 0 := by
      simpa [B1] using hctrl_block ∅ (matBoolT 8)ᴴ
    have hfA1 : ∀ x b, fA1 (Function.update x t b) = fA1 x := fun x b => by
      simp [fA1, Function.update_of_ne h1t]
    have hfA2 : ∀ x b, fA2 (Function.update x t b) = fA2 x := fun x b => by
      simp [fA2, Function.update_of_ne h2t]
    have hprod : E_mid = Matrix.of fun y x : Fin N → Bool =>
        if ∀ i, i ≠ t → y i = x i then
          (matBoolT 8 * fA1 x * (matBoolT 8)ᴴ * fA2 x *
           matBoolT 8 * fA1 x * (matBoolT 8)ᴴ * fA2 x) (y t) (x t)
        else 0 := by
      dsimp only [E_mid]
      rw [hB0_b, hA1_b, hB1_b, hA2_b]
      rw [hblock_mul _ _ (fun _ _ => rfl)]
      rw [hblock_mul _ _ (fun x b => by simp [hfA1])]
      rw [hblock_mul _ _ (fun x b => by simp [hfA1])]
      rw [hblock_mul _ _ (fun x b => by simp [hfA1, hfA2])]
      rw [hblock_mul _ _ (fun x b => by simp [hfA1, hfA2])]
      rw [hblock_mul _ _ (fun x b => by simp [hfA1, hfA2])]
      rw [hblock_mul _ _ (fun x b => by simp [hfA1, hfA2])]
    rw [hprod, hctrl_block]
    ext y x
    simp only [Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq]
    by_cases hoff : ∀ i, i ≠ t → y i = x i
    · rw [ite_eq_left_iff.mpr fun h => absurd hoff h, ite_eq_left_iff.mpr fun h => absurd hoff h]
      have hT_unit : matBoolT 8 * (matBoolT 8)ᴴ = 1 := by
        have hzz : zeta 8 * (starRingEnd ℂ) (zeta 8) = 1 := by
          rw [← RCLike.star_def, mul_comm]; exact star_zeta_eight_mul
        ext a b; cases a <;> cases b <;>
          simp [matBoolT, Matrix.mul_apply, Matrix.conjTranspose_apply, hzz]
      have h11 : matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolX *
          matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolX = (-Complex.I) • matBoolZ := by
        have h2 : zeta 8 * zeta 8 = Complex.I := by rw [← sq, zeta_eight_sq]
        have h2s : (starRingEnd ℂ) (zeta 8) * (starRingEnd ℂ) (zeta 8) = -Complex.I := by
          rw [← RCLike.star_def, ← star_mul, h2, RCLike.star_def, Complex.conj_I]
        have hstep : matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolX =
            Matrix.of fun a b => if a = b then (if a then zeta 8 else star (zeta 8)) else 0 := by
          ext a b; cases a <;> cases b <;>
            simp [matBoolT, matBoolX, Matrix.mul_apply, Matrix.conjTranspose_apply,
              RCLike.star_def]
        calc matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolX *
              matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolX
            = (matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolX) *
              (matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolX) := by simp only [mul_assoc]
          _ = (-Complex.I) • matBoolZ := by
              rw [hstep]; ext a b; cases a <;> cases b <;>
                simp [matBoolZ, Matrix.mul_apply, RCLike.star_def, h2, h2s]
      cases hc1 : x c₁ <;> cases hc2 : x c₂ <;> simp only [fA1, fA2, hc1, hc2, ↓reduceIte,
        Bool.false_eq_true, and_false, false_and, and_self, mul_one]
      · rw [hT_unit, one_mul, hT_unit]
      · rw [hT_unit, one_mul, mul_assoc matBoolX, hT_unit, mul_one, matBoolX_mul_self]
      · rw [show matBoolT 8 * matBoolX * (matBoolT 8)ᴴ * matBoolT 8 * matBoolX * (matBoolT 8)ᴴ =
            matBoolT 8 * matBoolX * ((matBoolT 8)ᴴ * matBoolT 8) * matBoolX * (matBoolT 8)ᴴ by
            simp only [mul_assoc]]
        have hT_unit' : (matBoolT 8)ᴴ * matBoolT 8 = 1 := by
          have hzz : (starRingEnd ℂ) (zeta 8) * zeta 8 = 1 := by
            rw [← RCLike.star_def]; exact star_zeta_eight_mul
          ext a b; cases a <;> cases b <;>
            simp [matBoolT, Matrix.mul_apply, Matrix.conjTranspose_apply, hzz]
        rw [hT_unit', mul_one, mul_assoc (matBoolT 8), matBoolX_mul_self, mul_one, hT_unit]
      · rw [h11]
    · simp [hoff]
  have hE_eq : E = ctrlOp {c₁, c₂} t ((-Complex.I) • matBoolX) := by
    dsimp only [E]
    rw [hE_mid_eq]
    have hH_eq : ctrlOp ∅ t matBoolH = ctrlOp ∅ t matBoolHᴴ := by rw [matBoolH_conjTranspose]
    conv_lhs => rhs; rw [hH_eq]
    rw [ctrlOp_conj_empty ht12 (by rw [matBoolH_conjTranspose]; exact matBoolH_mul_self),
      matBoolH_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, matBoolH_Z_H]
  have hDE : D * E = ctrlOp {c₁, c₂} t matBoolX := by
    rw [hD_eq, hE_eq, ctrlOp_mul ht12, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    have hI : Complex.I * -Complex.I = 1 := by simp
    rw [hI, one_smul]
  rw [← hDE]
  exact hD_circ.mul hE_circ


/-! ### Barenco Lemmas 7.2 & 7.3 (`C^j(X)` with dirty ancillas) -/

/-- Barenco 4-step lemma: for disjoint `S₁, S₂`, target `t ∉ S₁ ∪ S₂`, dirty ancilla
`d ∉ S₁ ∪ S₂ ∪ {t}`, and involutory `M` (`M * M = 1`),
`C^{d ∪ S₂}(M; t) ∘ C^{S₁}(X; d) ∘ C^{d ∪ S₂}(M; t) ∘ C^{S₁}(X; d) = C^{S₁ ∪ S₂}(M; t)`. -/
theorem barenco_four_step {N : ℕ} {S₁ S₂ : Finset (Fin N)} {t d : Fin N}
    (ht1 : t ∉ S₁) (ht2 : t ∉ S₂) (hdt : d ≠ t) (hd1 : d ∉ S₁) (hd2 : d ∉ S₂)
    {M : Matrix Bool Bool ℂ} (hM : M * M = 1) :
    ctrlOp (insert d S₂) t M * ctrlOp S₁ d matBoolX *
      ctrlOp (insert d S₂) t M * ctrlOp S₁ d matBoolX =
      ctrlOp (S₁ ∪ S₂) t M := by
  let σ (x : Fin N → Bool) : Fin N → Bool :=
    if ∀ c ∈ S₁, x c = true then Function.update x d (!x d) else x
  have hσ_inv : Function.Involutive σ := fun x => by
    dsimp only [σ]
    by_cases hp1 : ∀ c ∈ S₁, x c = true
    · have hp1' : ∀ c ∈ S₁, Function.update x d (!x d) c = true := fun c hc => by
        rw [Function.update_of_ne (by intro h; subst h; exact hd1 hc)]; exact hp1 c hc
      rw [ite_eq_left_iff.mpr fun h => absurd hp1 h, ite_eq_left_iff.mpr fun h => absurd hp1' h]
      funext i; by_cases hi : i = d
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    · simp [hp1]
  have hQ1_perm : ∀ y x : Fin N → Bool,
      ctrlOp S₁ d matBoolX y x = if y = σ x then 1 else 0 := fun y x => by
    rw [ctrlOp_apply]
    by_cases hy : y = σ x
    · subst hy
      have hoff : ∀ i, i ≠ d → σ x i = x i := fun i hi => by
        dsimp only [σ]; split_ifs <;> simp [Function.update_of_ne hi]
      rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
      simp only [↓reduceIte]
      by_cases hp1 : ∀ c ∈ S₁, x c = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hp1 h]
        have hσx : σ x = Function.update x d (!x d) := by
          dsimp only [σ]; exact ite_eq_left_iff.mpr fun h => absurd hp1 h
        simp [hσx, matBoolX]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hp1]
        have hσx : σ x = x := by
          dsimp only [σ]; exact ite_eq_right_iff.mpr fun h => absurd h hp1
        simp [hσx]
    · simp only [hy, ↓reduceIte]
      by_cases hoff : ∀ i, i ≠ d → y i = x i
      · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
        by_cases hp1 : ∀ c ∈ S₁, x c = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hp1 h]
          simp only [matBoolX, Matrix.of_apply]
          have hσx : σ x = Function.update x d (!x d) := by
            dsimp only [σ]; exact ite_eq_left_iff.mpr fun h => absurd hp1 h
          have hne : y d ≠ !x d := fun h => hy (funext fun i => by
            rw [hσx]
            by_cases hi : i = d
            · rw [hi, h]; simp
            · rw [Function.update_of_ne hi]; exact hoff i hi)
          simp [hne]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hp1]
          have hσx : σ x = x := by
            dsimp only [σ]; exact ite_eq_right_iff.mpr fun h => absurd h hp1
          have hne : y d ≠ x d := fun h => hy (funext fun i => by
            rw [hσx]
            by_cases hi : i = d
            · rw [hi, h]
            · exact hoff i hi)
          simp [hne]
      · simp [hoff]
  have hmul_right : ∀ (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool),
      (A * ctrlOp S₁ d matBoolX) y x = A y (σ x) := fun A y x => by
    rw [Matrix.mul_apply]; simp_rw [hQ1_perm]
    rw [Finset.sum_eq_single (σ x)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul_left : ∀ (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool),
      (ctrlOp S₁ d matBoolX * A) y x = A (σ y) x := fun A y x => by
    rw [Matrix.mul_apply]; simp_rw [hQ1_perm]
    rw [Finset.sum_eq_single (σ y)]
    · rw [hσ_inv y]; simp
    · intro z _ hz
      have hne : y ≠ σ z := fun h => hz (by rw [h, hσ_inv])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hσ_t : ∀ x, σ x t = x t := fun x => by
    dsimp only [σ]; split_ifs <;> simp [Function.update_of_ne hdt.symm]
  have hσ_S2 : ∀ x c, c ∈ S₂ → σ x c = x c := fun x c hc => by
    have hcd : c ≠ d := fun h => hd2 (h ▸ hc)
    dsimp only [σ]; split_ifs <;> simp [Function.update_of_ne hcd]
  ext y x
  rw [show ctrlOp (insert d S₂) t M * ctrlOp S₁ d matBoolX * ctrlOp (insert d S₂) t M *
      ctrlOp S₁ d matBoolX =
      ctrlOp (insert d S₂) t M * (ctrlOp S₁ d matBoolX *
      (ctrlOp (insert d S₂) t M * ctrlOp S₁ d matBoolX)) by simp only [mul_assoc]]
  rw [Matrix.mul_apply, ctrlOp_apply]
  simp_rw [hmul_left, hmul_right]
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
    rw [sum_update_bool t x _ fun w hnot => by
      have hnot' : ¬ ∀ i, i ≠ t → y i = w i := fun h =>
        hnot fun i hi => (h i hi).symm.trans (hoff i hi)
      rw [ctrlOp_apply (insert d S₂) t M y w]; simp [hnot']]
    have hσ_upd : ∀ b : Bool, σ (Function.update x t b) = Function.update (σ x) t b := fun b => by
      have hp1 : (∀ c ∈ S₁, Function.update x t b c = true) ↔ (∀ c ∈ S₁, x c = true) :=
        forall₂_congr fun c hc => by rw [Function.update_of_ne (by intro h; subst h; exact ht1 hc)]
      funext i
      by_cases hit : i = t
      · rw [hit, hσ_t, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hit]
        dsimp only [σ]
        by_cases hc : ∀ c ∈ S₁, x c = true
        · rw [ite_eq_left_iff.mpr fun h => absurd (hp1.mpr hc) h,
            ite_eq_left_iff.mpr fun h => absurd hc h]
          by_cases hid : i = d
          · subst hid; simp [Function.update_of_ne hdt]
          · simp [Function.update_of_ne hid, Function.update_of_ne hit]
        · rw [ite_eq_right_iff.mpr fun h => absurd (hp1.mp h) hc,
            ite_eq_right_iff.mpr fun h => absurd h hc, Function.update_of_ne hit]
    have hterm : ∀ b : Bool,
        ctrlOp (insert d S₂) t M y (Function.update x t b) *
        ctrlOp (insert d S₂) t M (σ (Function.update x t b)) (σ x) =
        (if x d = true ∧ ∀ c ∈ S₂, x c = true then M else 1) (y t) b *
        (if σ x d = true ∧ ∀ c ∈ S₂, x c = true then M else 1) b (x t) := fun b => by
      rw [hσ_upd b, ctrlOp_apply, ctrlOp_apply]
      have hy : ∀ i, i ≠ t → y i = Function.update x t b i := fun i hi => by
        rw [Function.update_of_ne hi]; exact hoff i hi
      have hx : ∀ i, i ≠ t → Function.update (σ x) t b i = σ x i := fun i hi =>
        Function.update_of_ne hi b (σ x)
      have hctrl1 : (∀ c ∈ insert d S₂, Function.update x t b c = true) ↔
          (x d = true ∧ ∀ c ∈ S₂, x c = true) := by
        simp only [Finset.mem_insert, forall_eq_or_imp, Function.update_of_ne hdt]
        exact and_congr_right fun _ =>
          forall₂_congr fun c hc => by
            rw [Function.update_of_ne (by intro h; subst h; exact ht2 hc)]
      have hctrl2 : (∀ c ∈ insert d S₂, σ x c = true) ↔
          (σ x d = true ∧ ∀ c ∈ S₂, x c = true) := by
        simp only [Finset.mem_insert, forall_eq_or_imp]
        exact and_congr_right fun _ =>
          forall₂_congr fun c hc => by rw [hσ_S2 x c hc]
      rw [ite_eq_left_iff.mpr fun h => absurd hy h, ite_eq_left_iff.mpr fun h => absurd hx h]
      simp only [hctrl1, hctrl2, Function.update_self, hσ_t]
      split_ifs <;> simp_all [Matrix.one_apply]
    simp_rw [hterm, ← Matrix.mul_apply]
    have hunion : (∀ c ∈ S₁ ∪ S₂, x c = true) ↔
        ((∀ c ∈ S₁, x c = true) ∧ (∀ c ∈ S₂, x c = true)) := by
      simp [Finset.mem_union, or_imp, forall_and]
    rw [if_congr hunion rfl rfl]
    by_cases hp2 : ∀ c ∈ S₂, x c = true
    · by_cases hp1 : ∀ c ∈ S₁, x c = true
      · have hσd : σ x d = !x d := by
          dsimp only [σ]; rw [ite_eq_left_iff.mpr fun h => absurd hp1 h]; simp
        have h12 : (∀ c ∈ S₁, x c = true) ∧ (∀ c ∈ S₂, x c = true) := ⟨hp1, hp2⟩
        rw [ite_eq_left_iff.mpr fun h => absurd h12 h]
        cases hxd : x d
        · have hf1 : ¬ (false = true ∧ ∀ c ∈ S₂, x c = true) := by simp
          have ht2' : True ∧ ∀ c ∈ S₂, x c = true := ⟨trivial, hp2⟩
          simp only [hxd, hσd, Bool.not_false]
          rw [ite_eq_right_iff.mpr fun h => absurd h hf1,
            ite_eq_left_iff.mpr fun h => absurd ht2' h, one_mul]
        · have ht1' : True ∧ ∀ c ∈ S₂, x c = true := ⟨trivial, hp2⟩
          have hf2 : ¬ (false = true ∧ ∀ c ∈ S₂, x c = true) := by simp
          simp only [hxd, hσd, Bool.not_true]
          rw [ite_eq_left_iff.mpr fun h => absurd ht1' h,
            ite_eq_right_iff.mpr fun h => absurd h hf2, mul_one]
      · have hσd : σ x d = x d := by
          dsimp only [σ]; rw [ite_eq_right_iff.mpr fun h => absurd h hp1]
        have hnot12 : ¬ ((∀ c ∈ S₁, x c = true) ∧ (∀ c ∈ S₂, x c = true)) := fun h => hp1 h.1
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot12, hσd]
        cases hxd : x d
        · have hf : ¬ (false = true ∧ ∀ c ∈ S₂, x c = true) := by simp
          rw [ite_eq_right_iff.mpr fun h => absurd h hf, one_mul, Matrix.one_apply]
        · have ht' : true = true ∧ ∀ c ∈ S₂, x c = true := ⟨rfl, hp2⟩
          rw [ite_eq_left_iff.mpr fun h => absurd ht' h, hM, Matrix.one_apply]
    · have hnot12 : ¬ ((∀ c ∈ S₁, x c = true) ∧ (∀ c ∈ S₂, x c = true)) := fun h => hp2 h.2
      have hnotA : ¬ (x d = true ∧ ∀ c ∈ S₂, x c = true) := fun h => hp2 h.2
      have hnotB : ¬ (σ x d = true ∧ ∀ c ∈ S₂, x c = true) := fun h => hp2 h.2
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot12,
        ite_eq_right_iff.mpr fun h => absurd h hnotA,
        ite_eq_right_iff.mpr fun h => absurd h hnotB, one_mul, Matrix.one_apply]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : ∀ i, i ≠ t → y i = w i
    · have h2 : ¬ ∀ i, i ≠ t → σ w i = σ x i := by
        intro h
        apply hoff
        intro i hit
        have hw_x : ∀ j, j ≠ t → w j = x j := by
          have hSw : ∀ j, j ≠ t → σ (σ w) j = σ (σ x) j := by
            have hS1 : (∀ c ∈ S₁, σ w c = true) ↔ (∀ c ∈ S₁, σ x c = true) :=
              forall₂_congr fun c hc => by rw [h c (by intro heq; subst heq; exact ht1 hc)]
            intro j hjt
            have hσ_def : ∀ z, σ z = if ∀ c ∈ S₁, z c = true then
                Function.update z d (!z d) else z := fun _ => rfl
            rw [hσ_def (σ w), hσ_def (σ x)]
            by_cases hc : ∀ c ∈ S₁, σ w c = true
            · rw [ite_eq_left_iff.mpr fun h' => absurd hc h',
                ite_eq_left_iff.mpr fun h' => absurd (hS1.mp hc) h']
              by_cases hjd : j = d
              · rw [hjd]; simp [h d hdt]
              · simp [Function.update_of_ne hjd, h j hjt]
            · rw [ite_eq_right_iff.mpr fun h' => absurd h' hc,
                ite_eq_right_iff.mpr fun h' => absurd (hS1.mpr h') hc]
              exact h j hjt
          intro j hjt
          have hj := hSw j hjt
          rw [hσ_inv w, hσ_inv x] at hj
          exact hj
        exact (h1 i hit).trans (hw_x i hit)
      rw [ctrlOp_apply (insert d S₂) t M (σ w) (σ x)]; simp [h2]
    · rw [ctrlOp_apply (insert d S₂) t M y w]; simp [h1]


end Papers.arxiv_2508_14674

end
