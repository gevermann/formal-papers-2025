module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.ElementaryGates
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Quantum Circuit Primitives (`Lemmas 1 and 2`)

This module proves wire-disjoint commutativity, set-localized uncomputation, `𝔽₂`-linearity of
pure-CNOT circuits, and **Lemmas 1 and 2** from Section 2 of Luo–Li–Li (`arXiv:2506.16964`):

* Wire-disjoint commutativity (`matrix_comm_of_disjointWires`, `eval_comm_of_disjointWires`) and
  set-localized uncomputation (`eval_dagger_of_agree_on_set`).
* **Lemma 1** (`lemma:parallelcnot`, `parallelCnot_exists`): `n` CNOTs with distinct controls and a
  common target compiled to depth `≤ 2 ⌈log₂ n⌉ + 1` and size `≤ 2 n` with zero ancillas.
* **Lemma 2** (`lemma:copy`, `fanout_exists`, `fanout_zero_exists`): fanout gate in depth
  `≤ 2 ⌈log₂ n⌉ + 1` and `≤ 2 n` CNOTs (or exact `n` CNOTs and depth `≤ ⌈log₂ (n + 1)⌉` when
  all target qubits start in `|0⟩`).
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum Matrix

/-! ### Wire-disjoint commutativity and localized uncomputation -/

private theorem placedGate_matrix_comm_of_disjoint {N : ℕ} {g₁ g₂ : PlacedGate N}
    (hdisj : ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  have hprod : ∀ (A B : PlacedGate N) (hAB : ∀ (a : Fin A.arity) (b : Fin B.arity),
      A.wires a ≠ B.wires b) (y x : Fin N → Bool),
      ((A.matrix * B.matrix : unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ) y x =
        if ∀ j, (¬∃ a, A.wires a = j) → (¬∃ b, B.wires b = j) → y j = x j then
          (A.gate : Matrix _ _ ℂ) (y ∘ A.wires) (x ∘ A.wires) *
            (B.gate : Matrix _ _ ℂ) (y ∘ B.wires) (x ∘ B.wires)
        else 0 := by
    intro A B hAB y x
    change (A.matrix.1 * B.matrix.1) y x = _
    rw [Matrix.mul_apply]
    classical
    let z₀ : Fin N → Bool :=
      fun j => if ∃ a : Fin A.arity, A.wires a = j then x j else y j
    split_ifs with hagree
    · rw [Finset.sum_eq_single z₀]
      · rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        have hAoff : ∀ j, (¬∃ a, A.wires a = j) → y j = z₀ j := fun j hj => by
          simp [z₀, hj]
        have hBoff : ∀ j, (¬∃ b, B.wires b = j) → z₀ j = x j := fun j hj => by
          dsimp only [z₀]
          split_ifs with hA
          · rfl
          · exact hagree j hA hj
        have hzA : z₀ ∘ A.wires = x ∘ A.wires := by
          funext a; simp only [Function.comp_apply, z₀]
          simp
        have hzB : z₀ ∘ B.wires = y ∘ B.wires := by
          funext b; simp only [Function.comp_apply, z₀]
          have hnex : ¬∃ a : Fin A.arity, A.wires a = B.wires b :=
            fun ⟨a, ha⟩ => hAB a b ha
          simp [hnex]
        split_ifs
        rw [hzA, hzB]
      · intro z _ hzne
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        split_ifs with hA hB
        · exfalso; apply hzne
          funext j; dsimp only [z₀]
          split_ifs with hAj
          · obtain ⟨a, rfl⟩ := hAj
            exact hB (A.wires a) fun ⟨b, hb⟩ => hAB a b hb.symm
          · exact (hA j hAj).symm
        · simp
        · simp
        · simp
      · intro hm; exact absurd (Finset.mem_univ z₀) hm
    · refine Finset.sum_eq_zero fun z _ => ?_
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      split_ifs with hA hB
      · exact absurd (fun j hjA hjB => (hA j hjA).trans (hB j hjB)) hagree
      · simp
      · simp
      · simp
  apply Subtype.ext
  ext y x
  rw [hprod g₁ g₂ hdisj y x, hprod g₂ g₁ (fun b a hba => hdisj a b hba.symm) y x]
  have hiff : (∀ j, (¬∃ a, g₁.wires a = j) → (¬∃ b, g₂.wires b = j) → y j = x j) ↔
      (∀ j, (¬∃ b, g₂.wires b = j) → (¬∃ a, g₁.wires a = j) → y j = x j) :=
    ⟨fun h j hb ha => h j ha hb, fun h j ha hb => h j hb ha⟩
  rw [if_congr hiff (mul_comm _ _) rfl]

/-- Circuits acting on disjoint sets of qubits have commuting unitaries. -/
theorem matrix_comm_of_disjointWires {N : ℕ} {C D : Circuit N} (h : DisjointWires C D) :
    Circuit.matrix C * Circuit.matrix D = Circuit.matrix D * Circuit.matrix C := by
  induction C with
  | nil => simp
  | cons g C ih =>
    have hC : DisjointWires C D := by
      rw [disjointWires_iff] at h ⊢
      intro q ⟨hCq, hDq⟩
      exact h q ⟨(circuitTouches_cons g C q).mpr (Or.inr hCq), hDq⟩
    have hgD : ∀ g' ∈ D, ∀ (a : Fin g.arity) (b : Fin g'.arity), g.wires a ≠ g'.wires b := by
      intro g' hg' a b hab
      rw [disjointWires_iff] at h
      exact h (g.wires a)
        ⟨(circuitTouches_cons g C _).mpr (Or.inl ⟨a, rfl⟩),
         (circuitTouches_iff).mpr ⟨g', hg', b, hab.symm⟩⟩
    have hgcomm : g.matrix * Circuit.matrix D = Circuit.matrix D * g.matrix := by
      clear ih hC h
      induction D with
      | nil => simp
      | cons g' D ihD =>
        have h1 := hgD g' (by simp)
        have h2 : g.matrix * Circuit.matrix D = Circuit.matrix D * g.matrix :=
          ihD fun g'' hg'' => hgD g'' (by simp [hg''])
        rw [Circuit.matrix_cons]
        calc g.matrix * (Circuit.matrix D * g'.matrix)
            = (g.matrix * Circuit.matrix D) * g'.matrix := by rw [mul_assoc]
          _ = (Circuit.matrix D * g.matrix) * g'.matrix := by rw [h2]
          _ = Circuit.matrix D * (g.matrix * g'.matrix) := by rw [mul_assoc]
          _ = Circuit.matrix D * (g'.matrix * g.matrix) := by
            rw [placedGate_matrix_comm_of_disjoint h1]
          _ = (Circuit.matrix D * g'.matrix) * g.matrix := by rw [mul_assoc]
    rw [Circuit.matrix_cons]
    calc (Circuit.matrix C * g.matrix) * Circuit.matrix D
        = Circuit.matrix C * (g.matrix * Circuit.matrix D) := by rw [mul_assoc]
      _ = Circuit.matrix C * (Circuit.matrix D * g.matrix) := by rw [hgcomm]
      _ = (Circuit.matrix C * Circuit.matrix D) * g.matrix := by rw [mul_assoc]
      _ = (Circuit.matrix D * Circuit.matrix C) * g.matrix := by rw [ih hC]
      _ = Circuit.matrix D * (Circuit.matrix C * g.matrix) := by rw [mul_assoc]

/-- Evaluation order of two wire-disjoint circuits can be swapped. -/
theorem eval_comm_of_disjointWires {N : ℕ} {C D : Circuit N} (h : DisjointWires C D)
    (ψ : Qubits N) :
    Circuit.eval C (Circuit.eval D ψ) = Circuit.eval D (Circuit.eval C ψ) := by
  rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, ← unitaryEquiv_mul,
    matrix_comm_of_disjointWires h]

/-- If a circuit does not touch wire `t` and maps `|x⟩ ↦ |y⟩`, then `y t = x t`. -/
theorem eval_ket_untouched_bit {N : ℕ} {P : Circuit N} {t : Fin N} {x y : Fin N → Bool}
    (ht : ¬CircuitTouches P t) (hP : Circuit.eval P (ket x) = ket y) : y t = x t := by
  have hdisj : DisjointWires P [singleGate Gate.pauliZ t] := by
    rw [disjointWires_iff]
    intro q ⟨hPq, hZq⟩
    rw [circuitTouches_singleGate_iff] at hZq
    subst hZq
    exact ht hPq
  have hcomm := eval_comm_of_disjointWires hdisj (ket x)
  rw [hP, ← gatePhase_pi, actsDiagonally_apply (actsDiagonally_gatePhase _ _),
    actsDiagonally_apply (actsDiagonally_gatePhase _ _), map_smul, hP] at hcomm
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hpi] at hcomm
  have hval := congrArg (fun v : Qubits N => v.ofLp y) hcomm
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hval
  cases hyt : y t <;> cases hxt : x t <;> simp [hyt, hxt] at hval ⊢
  · norm_num at hval
  · norm_num at hval

/-- Updating a wire untouched by `P` commutes with classical basis evaluation of `P`. -/
theorem eval_ket_update_of_not_touches {N : ℕ} {P : Circuit N} {t : Fin N} {x y : Fin N → Bool}
    (ht : ¬CircuitTouches P t) (hP : Circuit.eval P (ket x) = ket y) (b : Bool) :
    Circuit.eval P (ket (Function.update x t b)) = ket (Function.update y t b) := by
  have hyx : y t = x t := eval_ket_untouched_bit ht hP
  by_cases hb : b = x t
  · subst hb
    have hx : Function.update x t (x t) = x := by
      funext i; by_cases hi : i = t
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    have hy : Function.update y t (x t) = y := by
      funext i; by_cases hi : i = t
      · subst hi; simp [hyx]
      · simp [Function.update_of_ne hi]
    rw [hx, hy, hP]
  · have hb' : b = !x t := by cases b <;> cases h : x t <;> simp_all
    subst hb'
    have hdisj : DisjointWires P [notGate t] := by
      rw [disjointWires_iff]
      intro q ⟨hPq, hNq⟩
      rw [circuitTouches_notGate_iff] at hNq
      subst hNq
      exact ht hPq
    have hcomm := eval_comm_of_disjointWires hdisj (ket x)
    rw [actsClassically_apply (actsClassically_notGate t), hP,
      actsClassically_apply (actsClassically_notGate t), hyx] at hcomm
    exact hcomm

/-- If `P` only touches wires in `S` and maps `|x⟩ ↦ |y⟩`, then `P` maps any `|x'⟩` agreeing
with `x` on `S` to `|fun w => if w ∈ S then y w else x' w⟩`. -/
theorem eval_ket_of_agree_on_set {N : ℕ} {P : Circuit N} {S : Finset (Fin N)}
    (hS : ∀ w, CircuitTouches P w → w ∈ S) {x y x' : Fin N → Bool}
    (hP : Circuit.eval P (ket x) = ket y) (hagree : ∀ w ∈ S, x' w = x w) :
    Circuit.eval P (ket x') = ket (fun w => if w ∈ S then y w else x' w) := by
  have hyoff : ∀ w, w ∉ S → y w = x w := fun w hw =>
    eval_ket_untouched_bit (fun ht => hw (hS w ht)) hP
  let D : Finset (Fin N) := Finset.univ.filter (fun w => x' w ≠ x w)
  have hDsub : ∀ w ∈ D, w ∉ S := fun w hw hws => by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw (hagree w hws)
  suffices hgen : ∀ (F : Finset (Fin N)), (∀ w ∈ F, w ∉ S) →
      Circuit.eval P (ket (fun w => if w ∈ F then x' w else x w)) =
        ket (fun w => if w ∈ F then x' w else y w) by
    have h1 := hgen D hDsub
    have hEqX : (fun w => if w ∈ D then x' w else x w) = x' := by
      funext w
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · rfl
      · push Not at h; exact h.symm
    have hEqY : (fun w => if w ∈ D then x' w else y w) =
        (fun w => if w ∈ S then y w else x' w) := by
      funext w
      by_cases hwS : w ∈ S
      · have hwD : w ∉ D := fun h => hDsub w h hwS
        simp [hwS, hwD]
      · simp only [hwS, ↓reduceIte, D, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · rfl
        · push Not at h; rw [hyoff w hwS, h]
    rw [hEqX, hEqY] at h1
    exact h1
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _; simpa using hP
  | @insert a F ha ih =>
    intro hF
    have haS : a ∉ S := hF a (Finset.mem_insert_self a F)
    have hF' : ∀ w ∈ F, w ∉ S := fun w hw => hF w (Finset.mem_insert_of_mem hw)
    have hstep := eval_ket_update_of_not_touches (fun ht => haS (hS a ht)) (ih hF') (x' a)
    have hX : Function.update (fun w => if w ∈ F then x' w else x w) a (x' a) =
        (fun w => if w ∈ insert a F then x' w else x w) := by
      funext w; by_cases hw : w = a
      · subst hw; simp
      · simp [hw]
    have hY : Function.update (fun w => if w ∈ F then x' w else y w) a (x' a) =
        (fun w => if w ∈ insert a F then x' w else y w) := by
      funext w; by_cases hw : w = a
      · subst hw; simp
      · simp [hw]
    rw [hX, hY] at hstep
    exact hstep

/-- Localized uncomputation: if `P` only touches wires in `S` and maps `|x⟩ ↦ |y⟩`, then
`dagger P` maps any `|y'⟩` agreeing with `y` on `S` to `|fun w => if w ∈ S then x w else y' w⟩`. -/
theorem eval_dagger_of_agree_on_set {N : ℕ} {P : Circuit N} {S : Finset (Fin N)}
    (hS : ∀ w, CircuitTouches P w → w ∈ S) {x y y' : Fin N → Bool}
    (hP : Circuit.eval P (ket x) = ket y) (hagree : ∀ w ∈ S, y' w = y w) :
    Circuit.eval (dagger P) (ket y') = ket (fun w => if w ∈ S then x w else y' w) := by
  have hS' : ∀ w, CircuitTouches (dagger P) w → w ∈ S := fun w hw =>
    hS w ((circuitTouches_dagger P w).mp hw)
  have hdag : Circuit.eval (dagger P) (ket y) = ket x := by
    rw [← hP, eval_dagger_eval]
  exact eval_ket_of_agree_on_set hS' hdag hagree

/-! ### Pure CNOT circuits and `𝔽₂`-linearity -/

/-- A circuit consisting exclusively of `CNOT` gates. -/
def IsPureCnot {N : ℕ} (C : Circuit N) : Prop :=
  ∀ g ∈ C, (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩

theorem isPureCnot_nil {N : ℕ} : IsPureCnot ([] : Circuit N) := fun _ hg => by simp at hg

theorem isPureCnot_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    IsPureCnot [cnotGate c t h] := by
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact cnotGate_sig c t h

theorem isPureCnot_append {N : ℕ} {C D : Circuit N} (hC : IsPureCnot C) (hD : IsPureCnot D) :
    IsPureCnot (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with hgC | hgD
  · exact hC g hgC
  · exact hD g hgD

theorem isPureCnot_flatten {N : ℕ} {L : List (Circuit N)} (hL : ∀ C ∈ L, IsPureCnot C) :
    IsPureCnot L.flatten := by
  induction L with
  | nil => exact isPureCnot_nil
  | cons C L ih =>
    exact isPureCnot_append (hL C (by simp)) (ih fun C' hC' => hL C' (by simp [hC']))

theorem isPureCnot_isElementary {N : ℕ} {C : Circuit N} (h : IsPureCnot C) : IsElementary C := by
  rw [isElementary_iff]
  intro g hg
  exact Or.inr (h g hg)

private theorem star_cnot_gate : star Gate.cnot = Gate.cnot := by
  apply Subtype.ext
  ext y x
  simp only [Unitary.coe_star, Matrix.star_apply, Gate.cnot_apply]
  have hiff : (x = Function.update y 1 (y 1 ^^ y 0)) ↔
      (y = Function.update x 1 (x 1 ^^ x 0)) := by
    constructor <;> rintro rfl <;> funext i <;> fin_cases i <;> simp
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

theorem isPureCnot_dagger {N : ℕ} {C : Circuit N} (h : IsPureCnot C) : IsPureCnot (dagger C) := by
  induction C with
  | nil => rw [dagger_nil]; exact isPureCnot_nil
  | cons g C ih =>
    rw [dagger_cons]
    refine isPureCnot_append (ih fun g' hg' => h g' (by simp [hg'])) ?_
    intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    have hg := h g (by simp)
    rw [placedGateDagger_sig]
    cases g with | mk arity gate wires =>
    simp only [Sigma.mk.inj_iff] at hg
    obtain ⟨rfl, hgate⟩ := hg
    have hgate' : gate = Gate.cnot := eq_of_heq hgate
    subst hgate'
    rw [star_cnot_gate]

/-- Classical `𝔽₂`-linear action of a pure CNOT circuit on basis strings. -/
noncomputable def cnotAction {N : ℕ} : Circuit N → (Fin N → Bool) → (Fin N → Bool)
  | [], x => x
  | g :: C, x =>
    if h : g.arity = 2 then
      let c := g.wires ⟨0, by omega⟩
      let t := g.wires ⟨1, by omega⟩
      cnotAction C (Function.update x t (x t ^^ x c))
    else
      cnotAction C x

theorem actsClassically_cnotAction {N : ℕ} {C : Circuit N} (hC : IsPureCnot C) :
    ActsClassically C (cnotAction C) := by
  induction C with
  | nil =>
    rw [actsClassically_iff]
    intro x
    simp [cnotAction]
  | cons g C ih =>
    have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ := hC g (by simp)
    have hC' : IsPureCnot C := fun g' hg' => hC g' (by simp [hg'])
    cases g with | mk arity gate wires =>
    simp only [Sigma.mk.inj_iff] at hg
    obtain ⟨rfl, hgate⟩ := hg
    have hgate' : gate = Gate.cnot := eq_of_heq hgate
    subst hgate'
    have hne : wires 0 ≠ wires 1 := fun heq => by
      have := wires.injective heq; exact absurd this (by decide)
    have hg_eq : ({ arity := 2, gate := Gate.cnot, wires := wires } : PlacedGate N) =
        cnotGate (wires 0) (wires 1) hne := by
      rw [cnotGate_eq_mk]
      simp only [PlacedGate.mk.injEq, heq_eq_eq, true_and]
      ext i; fin_cases i <;> simp
    rw [actsClassically_iff]
    intro x
    have hcons : ({ arity := 2, gate := Gate.cnot, wires := wires } : PlacedGate N) :: C =
        [cnotGate (wires 0) (wires 1) hne] ++ C := by rw [hg_eq]; rfl
    rw [hcons, Circuit.eval_append, actsClassically_apply (actsClassically_cnotGate _ _ _),
      actsClassically_apply (ih hC')]
    rw [← hg_eq]
    simp [cnotAction]

theorem cnotAction_xor {N : ℕ} (C : Circuit N) (x y : Fin N → Bool) :
    cnotAction C (fun w => x w ^^ y w) = fun w => cnotAction C x w ^^ cnotAction C y w := by
  induction C generalizing x y with
  | nil => rfl
  | cons g C ih =>
    simp only [cnotAction]
    split_ifs with h
    · set c := g.wires ⟨0, by omega⟩
      set t := g.wires ⟨1, by omega⟩
      have hup : Function.update (fun w => x w ^^ y w) t ((x t ^^ y t) ^^ (x c ^^ y c)) =
          fun w => Function.update x t (x t ^^ x c) w ^^ Function.update y t (y t ^^ y c) w := by
        funext w
        by_cases hw : w = t
        · subst hw
          simp only [Function.update_self]
          cases x t <;> cases y t <;> cases x c <;> cases y c <;> rfl
        · simp [Function.update_of_ne hw]
      rw [hup, ih]
    · exact ih x y

theorem cnotAction_dagger_cancel {N : ℕ} {C : Circuit N} (hC : IsPureCnot C) (x : Fin N → Bool) :
    cnotAction C (cnotAction (dagger C) x) = x := by
  have h1 : Circuit.eval C (Circuit.eval (dagger C) (ket x)) = ket x := eval_eval_dagger C (ket x)
  rw [actsClassically_apply (actsClassically_cnotAction (isPureCnot_dagger hC)),
    actsClassically_apply (actsClassically_cnotAction hC)] at h1
  by_contra hne
  have hval := congrArg (fun v : Qubits N => v.ofLp x) h1
  simp [ket_apply, Ne.symm hne] at hval

/-! ### `Lemma 1` (`lemma:parallelcnot`): Logarithmic-depth parity CNOT tree -/

/-- Exact parity of bits on a list of wires. -/
def listXor {N : ℕ} (ws : List (Fin N)) (x : Fin N → Bool) : Bool :=
  ws.foldl (fun acc w => acc ^^ x w) false

theorem listXor_nil {N : ℕ} (x : Fin N → Bool) : listXor [] x = false := by
  simp [listXor]

theorem listXor_singleton {N : ℕ} (w : Fin N) (x : Fin N → Bool) : listXor [w] x = x w := by
  simp [listXor]

private theorem foldl_xor_init {N : ℕ} (ws : List (Fin N)) (x : Fin N → Bool) (a : Bool) :
    ws.foldl (fun acc w => acc ^^ x w) a = (a ^^ ws.foldl (fun acc w => acc ^^ x w) false) := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (a ^^ x w), ih (x w), Bool.xor_assoc]

theorem listXor_cons {N : ℕ} (w : Fin N) (ws : List (Fin N)) (x : Fin N → Bool) :
    listXor (w :: ws) x = (x w ^^ listXor ws x) := by
  simp only [listXor, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init ws x (x w)

theorem listXor_append {N : ℕ} (L R : List (Fin N)) (x : Fin N → Bool) :
    listXor (L ++ R) x = (listXor L x ^^ listXor R x) := by
  simp only [listXor, List.foldl_append]
  exact foldl_xor_init R x _

/-- Binary parity-folding CNOT tree on a `Nodup` list `ws`: computes `listXor ws x` onto
`ws[0]` (when `ws` is nonempty) in `ws.length - 1` CNOTs and depth `≤ Nat.clog 2 ws.length`. -/
noncomputable def parityFoldTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) : Circuit N :=
  if hlen : ws.length ≤ 1 then
    []
  else
    let mid := ws.length / 2
    let L := ws.take mid
    let R := ws.drop mid
    have hLlen : L.length < ws.length := by simp [L, mid]; omega
    have hRlen : R.length < ws.length := by simp [R, mid]; omega
    have hLpos : 0 < L.length := by simp [L, mid]; omega
    have hRpos : 0 < R.length := by simp [R, mid]; omega
    have hsplit : L ++ R = ws := List.take_append_drop mid ws
    have hndLR : (L ++ R).Nodup := hsplit.symm ▸ hnd
    have hndL : L.Nodup := (List.nodup_append.mp hndLR).1
    have hndR : R.Nodup := (List.nodup_append.mp hndLR).2.1
    have hdisjLR : ∀ a ∈ L, ∀ b ∈ R, a ≠ b := (List.nodup_append.mp hndLR).2.2
    let l0 : Fin N := L[0]'hLpos
    let r0 : Fin N := R[0]'hRpos
    have hne : r0 ≠ l0 := (hdisjLR l0 (List.getElem_mem hLpos) r0 (List.getElem_mem hRpos)).symm
    parityFoldTree L hndL ++ parityFoldTree R hndR ++ [cnotGate r0 l0 hne]
termination_by ws.length

theorem isPureCnot_parityFoldTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    IsPureCnot (parityFoldTree ws hnd) := by
  unfold parityFoldTree
  split_ifs with hlen
  · exact isPureCnot_nil
  · exact isPureCnot_append
      (isPureCnot_append (isPureCnot_parityFoldTree _ _) (isPureCnot_parityFoldTree _ _))
      (isPureCnot_cnotGate _ _ _)
termination_by ws.length

theorem circuitTouches_parityFoldTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) (q : Fin N) :
    CircuitTouches (parityFoldTree ws hnd) q → q ∈ ws := by
  unfold parityFoldTree
  split_ifs with hlen
  · intro hq; exact absurd hq (circuitTouches_nil q)
  · intro hq
    have hsplit : ws.take (ws.length / 2) ++ ws.drop (ws.length / 2) = ws :=
      List.take_append_drop _ _
    rcases (circuitTouches_append _ _ q).mp hq with hLR | hgate
    · rcases (circuitTouches_append _ _ q).mp hLR with hL | hR
      · rw [← hsplit]; exact List.mem_append_left _ (circuitTouches_parityFoldTree _ _ q hL)
      · rw [← hsplit]; exact List.mem_append_right _ (circuitTouches_parityFoldTree _ _ q hR)
    · rw [circuitTouches_cnotGate_iff] at hgate
      rw [← hsplit]
      rcases hgate with rfl | rfl
      · exact List.mem_append_right _ (List.getElem_mem _)
      · exact List.mem_append_left _ (List.getElem_mem _)
termination_by ws.length

theorem circuitSize_parityFoldTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    circuitSize (parityFoldTree ws hnd) = ws.length - 1 := by
  unfold parityFoldTree
  split_ifs with hlen
  · simp; omega
  · simp only [circuitSize_append, circuitSize_cons, circuitSize_nil]
    rw [circuitSize_parityFoldTree, circuitSize_parityFoldTree]
    simp only [List.length_take, List.length_drop]
    omega
termination_by ws.length

private theorem clog_two_half_succ {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 = Nat.clog 2 m := by
  rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < m)]
  have h : m + 2 - 1 = m + 1 := by omega
  rw [h]

theorem circuitDepth_parityFoldTree_le {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    circuitDepth (parityFoldTree ws hnd) ≤ Nat.clog 2 ws.length := by
  unfold parityFoldTree
  split_ifs with hlen
  · simp
  · have hm : 2 ≤ ws.length := by omega
    set mid := ws.length / 2
    set L := ws.take mid
    set R := ws.drop mid
    have hsplit : L ++ R = ws := List.take_append_drop mid ws
    have hndLR : (L ++ R).Nodup := hsplit.symm ▸ hnd
    have hdisj : DisjointWires (parityFoldTree L (List.nodup_append.mp hndLR).1)
        (parityFoldTree R (List.nodup_append.mp hndLR).2.1) := by
      rw [disjointWires_iff]
      intro q ⟨hLq, hRq⟩
      have h1 := circuitTouches_parityFoldTree L _ q hLq
      have h2 := circuitTouches_parityFoldTree R _ q hRq
      exact (List.nodup_append.mp hndLR).2.2 q h1 q h2 rfl
    have hDL := circuitDepth_parityFoldTree_le L (List.nodup_append.mp hndLR).1
    have hDR := circuitDepth_parityFoldTree_le R (List.nodup_append.mp hndLR).2.1
    have hLle : L.length ≤ (ws.length + 1) / 2 := by simp [L, mid]; omega
    have hRle : R.length ≤ (ws.length + 1) / 2 := by simp [R, mid]; omega
    have h1 : Nat.clog 2 L.length ≤ Nat.clog 2 ((ws.length + 1) / 2) := Nat.clog_mono_right 2 hLle
    have h2 : Nat.clog 2 R.length ≤ Nat.clog 2 ((ws.length + 1) / 2) := Nat.clog_mono_right 2 hRle
    calc circuitDepth (parityFoldTree L _ ++ parityFoldTree R _ ++ [cnotGate _ _ _])
        ≤ circuitDepth (parityFoldTree L _ ++ parityFoldTree R _) +
            circuitDepth [cnotGate _ _ _] := circuitDepth_append_le _ _
      _ ≤ max (circuitDepth (parityFoldTree L _)) (circuitDepth (parityFoldTree R _)) + 1 :=
          Nat.add_le_add (circuitDepth_append_of_disjointWires hdisj) (circuitDepth_singleton_le _)
      _ ≤ Nat.clog 2 ((ws.length + 1) / 2) + 1 :=
          Nat.add_le_add (max_le (le_trans hDL h1) (le_trans hDR h2)) le_rfl
      _ = Nat.clog 2 ws.length := clog_two_half_succ hm
termination_by ws.length

theorem cnotAction_parityFoldTree_head {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup)
    (hne : 0 < ws.length) (x : Fin N → Bool) :
    cnotAction (parityFoldTree ws hnd) x (ws[0]'hne) = listXor ws x := by
  unfold parityFoldTree
  split_ifs with hlen
  · match ws with
    | [] => simp at hne
    | [w] => simp [cnotAction, listXor_singleton]
    | _ :: _ :: _ => simp at hlen
  · set mid := ws.length / 2
    set L := ws.take mid
    set R := ws.drop mid
    have hLpos : 0 < L.length := by simp [L, mid]; omega
    have hRpos : 0 < R.length := by simp [R, mid]; omega
    have hsplit : L ++ R = ws := List.take_append_drop mid ws
    have hndLR : (L ++ R).Nodup := hsplit.symm ▸ hnd
    have hndL : L.Nodup := (List.nodup_append.mp hndLR).1
    have hndR : R.Nodup := (List.nodup_append.mp hndLR).2.1
    have hdisjLR : ∀ a ∈ L, ∀ b ∈ R, a ≠ b := (List.nodup_append.mp hndLR).2.2
    let l0 : Fin N := L[0]'hLpos
    let r0 : Fin N := R[0]'hRpos
    have hl0_eq : l0 = ws[0]'hne := by simp [l0, L]
    have hne_rl : r0 ≠ l0 := (hdisjLR l0 (List.getElem_mem hLpos) r0 (List.getElem_mem hRpos)).symm
    have haction : ∀ C D : Circuit N, IsPureCnot C → IsPureCnot D →
        ∀ z : Fin N → Bool, cnotAction (C ++ D) z = cnotAction D (cnotAction C z) := by
      intro C D hC hD z
      have h1 : Circuit.eval (C ++ D) (ket z) = ket (cnotAction (C ++ D) z) :=
        actsClassically_apply (actsClassically_cnotAction (isPureCnot_append hC hD)) z
      have h2 : Circuit.eval (C ++ D) (ket z) = ket (cnotAction D (cnotAction C z)) := by
        rw [Circuit.eval_append, actsClassically_apply (actsClassically_cnotAction hC),
          actsClassically_apply (actsClassically_cnotAction hD)]
      have h3 := h1.symm.trans h2
      by_contra hneq
      have hval := congrArg (fun v : Qubits N => v.ofLp (cnotAction (C ++ D) z)) h3
      simp [ket_apply, hneq] at hval
    have hPL := isPureCnot_parityFoldTree L hndL
    have hPR := isPureCnot_parityFoldTree R hndR
    have hPG := isPureCnot_cnotGate r0 l0 hne_rl
    rw [haction _ _ (isPureCnot_append hPL hPR) hPG, haction _ _ hPL hPR]
    have hgate : ∀ z : Fin N → Bool,
        cnotAction [cnotGate r0 l0 hne_rl] z = Function.update z l0 (z l0 ^^ z r0) := by
      intro z
      have h1 : Circuit.eval [cnotGate r0 l0 hne_rl] (ket z) =
          ket (cnotAction [cnotGate r0 l0 hne_rl] z) :=
        actsClassically_apply (actsClassically_cnotAction hPG) z
      rw [actsClassically_apply (actsClassically_cnotGate r0 l0 hne_rl)] at h1
      by_contra hneq
      have hval := congrArg (fun v : Qubits N => v.ofLp (Function.update z l0 (z l0 ^^ z r0))) h1
      simp only [ket_apply, ↓reduceIte] at hval
      exact hneq (by
        split_ifs at hval with heq
        · exact heq.symm
        · norm_num at hval)
    rw [hgate, ← hl0_eq, Function.update_self]
    have hRL_not : ¬CircuitTouches (parityFoldTree R hndR) l0 := fun ht =>
      hdisjLR l0 (List.getElem_mem hLpos) l0 (circuitTouches_parityFoldTree R hndR l0 ht) rfl
    have hR_pres_l0 : cnotAction (parityFoldTree R hndR) (cnotAction (parityFoldTree L hndL) x) l0 =
        cnotAction (parityFoldTree L hndL) x l0 :=
      eval_ket_untouched_bit hRL_not (actsClassically_apply (actsClassically_cnotAction hPR) _)
    have hL_not_R : ∀ w ∈ R, ¬CircuitTouches (parityFoldTree L hndL) w := fun w hw ht =>
      hdisjLR w (circuitTouches_parityFoldTree L hndL w ht) w hw rfl
    have hL_pres_R : ∀ w ∈ R, cnotAction (parityFoldTree L hndL) x w = x w := fun w hw =>
      eval_ket_untouched_bit (hL_not_R w hw)
        (actsClassically_apply (actsClassically_cnotAction hPL) x)
    have hR_val : cnotAction (parityFoldTree R hndR) (cnotAction (parityFoldTree L hndL) x) r0 =
        listXor R x := by
      rw [cnotAction_parityFoldTree_head R hndR hRpos]
      have hcongr : ∀ (l : List (Fin N)) (a b : Fin N → Bool),
          (∀ w ∈ l, a w = b w) → listXor l a = listXor l b := by
        intro l a b hab
        induction l with
        | nil => rfl
        | cons u us ih =>
          rw [listXor_cons, listXor_cons, hab u (by simp), ih fun w hw => hab w (by simp [hw])]
      exact hcongr R _ x hL_pres_R
    rw [hR_pres_l0, cnotAction_parityFoldTree_head L hndL hLpos, hR_val, ← listXor_append, hsplit]
termination_by ws.length

/-- Logarithmic-depth, linear-size, zero-ancilla circuit implementing `n` CNOTs sharing target `t`
with distinct controls `cs` (`Lemma 1`, `lemma:parallelcnot`, `main.tex:237-239`). -/
noncomputable def parallelCnotCircuit {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) : Circuit N :=
  match cs, hnd with
  | [], _ => []
  | c :: rest, hnd =>
    have hnd_cs : (c :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hct : c ≠ t := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    let P := parityFoldTree (c :: rest) hnd_cs
    P ++ [cnotGate c t hct] ++ dagger P

theorem isPureCnot_parallelCnotCircuit {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) : IsPureCnot (parallelCnotCircuit cs t hnd) := by
  cases cs with
  | nil => exact isPureCnot_nil
  | cons c rest =>
    exact isPureCnot_append
      (isPureCnot_append (isPureCnot_parityFoldTree _ _) (isPureCnot_cnotGate _ _ _))
      (isPureCnot_dagger (isPureCnot_parityFoldTree _ _))

theorem isElementary_parallelCnotCircuit {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) : IsElementary (parallelCnotCircuit cs t hnd) :=
  isPureCnot_isElementary (isPureCnot_parallelCnotCircuit cs t hnd)

theorem circuitTouches_parallelCnotCircuit {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) (q : Fin N) :
    CircuitTouches (parallelCnotCircuit cs t hnd) q → q ∈ t :: cs := by
  cases cs with
  | nil => intro h; exact absurd h (circuitTouches_nil q)
  | cons c rest =>
    intro hq
    rcases (circuitTouches_append _ _ q).mp hq with h1 | h2
    · rcases (circuitTouches_append _ _ q).mp h1 with hP | hg
      · exact List.mem_cons_of_mem t (circuitTouches_parityFoldTree _ _ q hP)
      · rw [circuitTouches_cnotGate_iff] at hg
        rcases hg with rfl | rfl <;> simp
    · rw [circuitTouches_dagger] at h2
      exact List.mem_cons_of_mem t (circuitTouches_parityFoldTree _ _ q h2)

theorem circuitSize_parallelCnotCircuit_le {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) : circuitSize (parallelCnotCircuit cs t hnd) ≤ 2 * cs.length := by
  cases cs with
  | nil => simp [parallelCnotCircuit]
  | cons c rest =>
    simp only [parallelCnotCircuit, circuitSize_append, circuitSize_cons, circuitSize_nil,
      circuitSize_dagger, circuitSize_parityFoldTree, List.length_cons]
    omega

theorem circuitDepth_parallelCnotCircuit_le {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) :
    circuitDepth (parallelCnotCircuit cs t hnd) ≤ 2 * Nat.clog 2 cs.length + 1 := by
  cases cs with
  | nil => simp [parallelCnotCircuit]
  | cons c rest =>
    have hP := circuitDepth_parityFoldTree_le (c :: rest) (List.nodup_cons.mp hnd).2
    calc circuitDepth (parallelCnotCircuit (c :: rest) t hnd)
        ≤ circuitDepth (parityFoldTree (c :: rest) _ ++ [cnotGate c t _]) +
            circuitDepth (dagger (parityFoldTree (c :: rest) _)) :=
          circuitDepth_append_le _ _
      _ ≤ (circuitDepth (parityFoldTree (c :: rest) _) + circuitDepth [cnotGate c t _]) +
            circuitDepth (parityFoldTree (c :: rest) _) := by
          rw [circuitDepth_dagger]
          exact Nat.add_le_add_right (circuitDepth_append_le _ _) _
      _ ≤ (Nat.clog 2 (c :: rest).length + 1) + Nat.clog 2 (c :: rest).length := by
          have hs := circuitDepth_singleton_le (cnotGate c t
            (fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)))
          omega
      _ = 2 * Nat.clog 2 (c :: rest).length + 1 := by omega

theorem actsClassically_parallelCnotCircuit {N : ℕ} (cs : List (Fin N)) (t : Fin N)
    (hnd : (t :: cs).Nodup) :
    ActsClassically (parallelCnotCircuit cs t hnd)
      (fun x => Function.update x t (x t ^^ listXor cs x)) := by
  cases cs with
  | nil =>
    rw [actsClassically_iff]
    intro x
    simp only [parallelCnotCircuit, Circuit.eval_nil, listXor_nil, Bool.xor_false]
    congr 1; funext j; by_cases hj : j = t
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  | cons c rest =>
    rw [actsClassically_iff]
    intro x
    have hnd_cs : (c :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have ht_not_cs : t ∉ c :: rest := (List.nodup_cons.mp hnd).1
    have hct : c ≠ t := fun h => ht_not_cs (h ▸ List.mem_cons_self)
    let P := parityFoldTree (c :: rest) hnd_cs
    have hPt : ¬CircuitTouches P t := fun ht =>
      ht_not_cs (circuitTouches_parityFoldTree (c :: rest) hnd_cs t ht)
    have hPx : Circuit.eval P (ket x) = ket (cnotAction P x) :=
      actsClassically_apply (actsClassically_cnotAction (isPureCnot_parityFoldTree _ _)) x
    have hhead : cnotAction P x c = listXor (c :: rest) x :=
      cnotAction_parityFoldTree_head (c :: rest) hnd_cs (by simp) x
    have hyt : cnotAction P x t = x t := eval_ket_untouched_bit hPt hPx
    have hdag := eval_ket_update_of_not_touches
      (fun ht => hPt ((circuitTouches_dagger P t).mp ht))
      (show Circuit.eval (dagger P) (ket (cnotAction P x)) = ket x by rw [← hPx, eval_dagger_eval])
      (x t ^^ listXor (c :: rest) x)
    simp only [parallelCnotCircuit, Circuit.eval_append]
    rw [hPx, actsClassically_apply (actsClassically_cnotGate c t hct), hhead, hyt]
    exact hdag

/-- **Lemma 1** (`lemma:parallelcnot`, `main.tex:237-239`): any circuit of `n` CNOTs with distinct
controls and identical target admits an equivalent zero-ancilla pure-CNOT circuit of depth
`≤ 2 ⌈log₂ n⌉ + 1` and size `≤ 2 n`. -/
theorem parallelCnot_exists {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) :
    ∃ C : Circuit N,
      IsPureCnot C ∧
      IsElementary C ∧
      (∀ q, CircuitTouches C q → q ∈ t :: cs) ∧
      circuitSize C ≤ 2 * cs.length ∧
      circuitDepth C ≤ 2 * Nat.clog 2 cs.length + 1 ∧
      ActsClassically C (fun x => Function.update x t (x t ^^ listXor cs x)) :=
  ⟨parallelCnotCircuit cs t hnd,
   isPureCnot_parallelCnotCircuit cs t hnd,
   isElementary_parallelCnotCircuit cs t hnd,
   circuitTouches_parallelCnotCircuit cs t hnd,
   circuitSize_parallelCnotCircuit_le cs t hnd,
   circuitDepth_parallelCnotCircuit_le cs t hnd,
   actsClassically_parallelCnotCircuit cs t hnd⟩

/-! ### `Lemma 2` (`lemma:copy`): Logarithmic-depth fanout circuits -/

/-- Binary-tree zero-target fanout CNOT circuit on a `Nodup` list `ws`: when all wires in `ws`
except `ws[0]` start in `|0⟩`, replicates `ws[0]` across all of `ws` using exact `ws.length - 1`
CNOTs and depth `≤ Nat.clog 2 ws.length`. -/
noncomputable def fanoutZeroTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) : Circuit N :=
  if hlen : ws.length ≤ 1 then
    []
  else
    let mid := ws.length / 2
    let L := ws.take mid
    let R := ws.drop mid
    have hLlen : L.length < ws.length := by simp [L, mid]; omega
    have hRlen : R.length < ws.length := by simp [R, mid]; omega
    have hLpos : 0 < L.length := by simp [L, mid]; omega
    have hRpos : 0 < R.length := by simp [R, mid]; omega
    have hsplit : L ++ R = ws := List.take_append_drop mid ws
    have hndLR : (L ++ R).Nodup := hsplit.symm ▸ hnd
    have hndL : L.Nodup := (List.nodup_append.mp hndLR).1
    have hndR : R.Nodup := (List.nodup_append.mp hndLR).2.1
    have hdisjLR : ∀ a ∈ L, ∀ b ∈ R, a ≠ b := (List.nodup_append.mp hndLR).2.2
    let l0 : Fin N := L[0]'hLpos
    let r0 : Fin N := R[0]'hRpos
    have hne : l0 ≠ r0 := hdisjLR l0 (List.getElem_mem hLpos) r0 (List.getElem_mem hRpos)
    [cnotGate l0 r0 hne] ++ fanoutZeroTree L hndL ++ fanoutZeroTree R hndR
termination_by ws.length

theorem isPureCnot_fanoutZeroTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    IsPureCnot (fanoutZeroTree ws hnd) := by
  unfold fanoutZeroTree
  split_ifs with hlen
  · exact isPureCnot_nil
  · exact isPureCnot_append
      (isPureCnot_append (isPureCnot_cnotGate _ _ _) (isPureCnot_fanoutZeroTree _ _))
      (isPureCnot_fanoutZeroTree _ _)
termination_by ws.length

theorem isElementary_fanoutZeroTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    IsElementary (fanoutZeroTree ws hnd) :=
  isPureCnot_isElementary (isPureCnot_fanoutZeroTree ws hnd)

theorem circuitTouches_fanoutZeroTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) (q : Fin N) :
    CircuitTouches (fanoutZeroTree ws hnd) q → q ∈ ws := by
  unfold fanoutZeroTree
  split_ifs with hlen
  · intro hq; exact absurd hq (circuitTouches_nil q)
  · intro hq
    have hsplit : ws.take (ws.length / 2) ++ ws.drop (ws.length / 2) = ws :=
      List.take_append_drop _ _
    rcases (circuitTouches_append _ _ q).mp hq with h1 | hR
    · rcases (circuitTouches_append _ _ q).mp h1 with hgate | hL
      · rw [circuitTouches_cnotGate_iff] at hgate
        rw [← hsplit]
        rcases hgate with rfl | rfl
        · exact List.mem_append_left _ (List.getElem_mem _)
        · exact List.mem_append_right _ (List.getElem_mem _)
      · rw [← hsplit]; exact List.mem_append_left _ (circuitTouches_fanoutZeroTree _ _ q hL)
    · rw [← hsplit]; exact List.mem_append_right _ (circuitTouches_fanoutZeroTree _ _ q hR)
termination_by ws.length

theorem circuitSize_fanoutZeroTree {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    circuitSize (fanoutZeroTree ws hnd) = ws.length - 1 := by
  unfold fanoutZeroTree
  split_ifs with hlen
  · simp; omega
  · simp only [circuitSize_append, circuitSize_cons, circuitSize_nil]
    rw [circuitSize_fanoutZeroTree, circuitSize_fanoutZeroTree]
    simp only [List.length_take, List.length_drop]
    omega
termination_by ws.length

theorem circuitDepth_fanoutZeroTree_le {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup) :
    circuitDepth (fanoutZeroTree ws hnd) ≤ Nat.clog 2 ws.length := by
  unfold fanoutZeroTree
  split_ifs with hlen
  · simp
  · have hm : 2 ≤ ws.length := by omega
    set mid := ws.length / 2
    set L := ws.take mid
    set R := ws.drop mid
    have hsplit : L ++ R = ws := List.take_append_drop mid ws
    have hndLR : (L ++ R).Nodup := hsplit.symm ▸ hnd
    have hdisj : DisjointWires (fanoutZeroTree L (List.nodup_append.mp hndLR).1)
        (fanoutZeroTree R (List.nodup_append.mp hndLR).2.1) := by
      rw [disjointWires_iff]
      intro q ⟨hLq, hRq⟩
      have h1 := circuitTouches_fanoutZeroTree L _ q hLq
      have h2 := circuitTouches_fanoutZeroTree R _ q hRq
      exact (List.nodup_append.mp hndLR).2.2 q h1 q h2 rfl
    have hDL := circuitDepth_fanoutZeroTree_le L (List.nodup_append.mp hndLR).1
    have hDR := circuitDepth_fanoutZeroTree_le R (List.nodup_append.mp hndLR).2.1
    have hLle : L.length ≤ (ws.length + 1) / 2 := by simp [L, mid]; omega
    have hRle : R.length ≤ (ws.length + 1) / 2 := by simp [R, mid]; omega
    have h1 : Nat.clog 2 L.length ≤ Nat.clog 2 ((ws.length + 1) / 2) := Nat.clog_mono_right 2 hLle
    have h2 : Nat.clog 2 R.length ≤ Nat.clog 2 ((ws.length + 1) / 2) := Nat.clog_mono_right 2 hRle
    rw [List.append_assoc]
    calc circuitDepth ([cnotGate _ _ _] ++ (fanoutZeroTree L _ ++ fanoutZeroTree R _))
        ≤ circuitDepth [cnotGate _ _ _] +
            circuitDepth (fanoutZeroTree L _ ++ fanoutZeroTree R _) := circuitDepth_append_le _ _
      _ ≤ 1 + max (circuitDepth (fanoutZeroTree L _)) (circuitDepth (fanoutZeroTree R _)) :=
          Nat.add_le_add (circuitDepth_singleton_le _) (circuitDepth_append_of_disjointWires hdisj)
      _ ≤ 1 + Nat.clog 2 ((ws.length + 1) / 2) :=
          Nat.add_le_add le_rfl (max_le (le_trans hDL h1) (le_trans hDR h2))
      _ = Nat.clog 2 ws.length := by rw [Nat.add_comm, clog_two_half_succ hm]
termination_by ws.length

theorem eval_fanoutZeroTree_of_zero {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup)
    (hne : 0 < ws.length) (x : Fin N → Bool)
    (hzero : ∀ w ∈ ws, w ≠ ws[0]'hne → x w = false) :
    Circuit.eval (fanoutZeroTree ws hnd) (ket x) =
      ket (fun w => if w ∈ ws then x (ws[0]'hne) else x w) := by
  unfold fanoutZeroTree
  split_ifs with hlen
  · match ws with
    | [] => simp at hne
    | [w0] =>
      simp only [Circuit.eval_nil, List.mem_singleton]
      congr 1; funext w; split_ifs with hw
      · subst hw; rfl
      · rfl
    | _ :: _ :: _ => simp at hlen
  · set mid := ws.length / 2
    set L := ws.take mid
    set R := ws.drop mid
    have hLpos : 0 < L.length := by simp [L, mid]; omega
    have hRpos : 0 < R.length := by simp [R, mid]; omega
    have hsplit : L ++ R = ws := List.take_append_drop mid ws
    have hndLR : (L ++ R).Nodup := hsplit.symm ▸ hnd
    have hndL : L.Nodup := (List.nodup_append.mp hndLR).1
    have hndR : R.Nodup := (List.nodup_append.mp hndLR).2.1
    have hdisjLR : ∀ a ∈ L, ∀ b ∈ R, a ≠ b := (List.nodup_append.mp hndLR).2.2
    let l0 : Fin N := L[0]'hLpos
    let r0 : Fin N := R[0]'hRpos
    have hl0_eq : l0 = ws[0]'hne := by simp [l0, L]
    have hne_lr : l0 ≠ r0 := hdisjLR l0 (List.getElem_mem hLpos) r0 (List.getElem_mem hRpos)
    have hr0_zero : x r0 = false := hzero r0
      (hsplit ▸ List.mem_append_right L (List.getElem_mem hRpos)) (hl0_eq ▸ hne_lr.symm)
    rw [Circuit.eval_append, Circuit.eval_append,
      actsClassically_apply (actsClassically_cnotGate l0 r0 hne_lr), hr0_zero, Bool.false_xor]
    set x1 : Fin N → Bool := Function.update x r0 (x l0)
    have hx1_L : ∀ w ∈ L, w ≠ l0 → x1 w = false := fun w hw hwl => by
      have hwr : w ≠ r0 := hdisjLR w hw r0 (List.getElem_mem hRpos)
      rw [show x1 w = x w from Function.update_of_ne hwr _ _]
      exact hzero w (hsplit ▸ List.mem_append_left R hw) (hl0_eq ▸ hwl)
    rw [eval_fanoutZeroTree_of_zero L hndL hLpos x1 hx1_L]
    set x2 : Fin N → Bool := fun w => if w ∈ L then x1 l0 else x1 w
    have hx1_l0 : x1 l0 = x l0 := Function.update_of_ne hne_lr _ _
    have hx2_r0 : x2 r0 = x l0 := by
      have hrL : r0 ∉ L := fun hm => hdisjLR r0 hm r0 (List.getElem_mem hRpos) rfl
      simp [x2, hrL, x1]
    have hx2_R : ∀ w ∈ R, w ≠ r0 → x2 w = false := fun w hw hwr => by
      have hwL : w ∉ L := fun hm => hdisjLR w hm w hw rfl
      simp only [x2, hwL, ↓reduceIte, x1, Function.update_of_ne hwr]
      exact hzero w (hsplit ▸ List.mem_append_right L hw)
        (hl0_eq ▸ (hdisjLR l0 (List.getElem_mem hLpos) w hw).symm)
    rw [eval_fanoutZeroTree_of_zero R hndR hRpos x2 hx2_R]
    congr 1; funext w
    rw [← hl0_eq, ← hsplit]
    simp only [List.mem_append]
    by_cases hwR : w ∈ R
    · simp only [hwR, or_true, ↓reduceIte]; exact hx2_r0
    · by_cases hwL : w ∈ L
      · simp [hwR, hwL, x2, hx1_l0]
      · have hwr0 : w ≠ r0 := fun heq => hwR (heq ▸ List.getElem_mem hRpos)
        simp [hwR, hwL, x2, x1, Function.update_of_ne hwr0]
termination_by ws.length

theorem cnotAction_fanoutZeroTree_of_zero {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup)
    (hne : 0 < ws.length) (x : Fin N → Bool)
    (hzero : ∀ w ∈ ws, w ≠ ws[0]'hne → x w = false) :
    cnotAction (fanoutZeroTree ws hnd) x = fun w => if w ∈ ws then x (ws[0]'hne) else x w := by
  have h1 := actsClassically_apply (actsClassically_cnotAction (isPureCnot_fanoutZeroTree ws hnd)) x
  rw [eval_fanoutZeroTree_of_zero ws hnd hne x hzero] at h1
  by_contra hneq
  have hval := congrArg (fun v : Qubits N => v.ofLp (cnotAction (fanoutZeroTree ws hnd) x)) h1
  simp only [ket_apply, ↓reduceIte] at hval
  exact hneq (by
    split_ifs at hval with heq
    · exact heq
    · norm_num at hval)

/-- Zero-ancilla general fanout circuit (`Lemma 2`, `lemma:copy`, `main.tex:243-249`):
XORs control qubit `root` into every target qubit `t ∈ ts` simultaneously, in depth
`≤ 2 ⌈log₂ |ts|⌉ + 1` and `≤ 2 |ts|` pure CNOT gates. -/
noncomputable def fanoutCircuit {N : ℕ} (root : Fin N) (ts : List (Fin N))
    (hnd : (root :: ts).Nodup) : Circuit N :=
  match ts, hnd with
  | [], _ => []
  | t₀ :: rest, hnd =>
    have hnd_ts : (t₀ :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hrt : root ≠ t₀ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    let T := fanoutZeroTree (t₀ :: rest) hnd_ts
    dagger T ++ [cnotGate root t₀ hrt] ++ T

theorem isPureCnot_fanoutCircuit {N : ℕ} (root : Fin N) (ts : List (Fin N))
    (hnd : (root :: ts).Nodup) : IsPureCnot (fanoutCircuit root ts hnd) := by
  cases ts with
  | nil => exact isPureCnot_nil
  | cons t₀ rest =>
    exact isPureCnot_append
      (isPureCnot_append (isPureCnot_dagger (isPureCnot_fanoutZeroTree _ _))
        (isPureCnot_cnotGate _ _ _))
      (isPureCnot_fanoutZeroTree _ _)

theorem isElementary_fanoutCircuit {N : ℕ} (root : Fin N) (ts : List (Fin N))
    (hnd : (root :: ts).Nodup) : IsElementary (fanoutCircuit root ts hnd) :=
  isPureCnot_isElementary (isPureCnot_fanoutCircuit root ts hnd)

theorem circuitTouches_fanoutCircuit {N : ℕ} (root : Fin N) (ts : List (Fin N))
    (hnd : (root :: ts).Nodup) (q : Fin N) :
    CircuitTouches (fanoutCircuit root ts hnd) q → q ∈ root :: ts := by
  cases ts with
  | nil => intro h; exact absurd h (circuitTouches_nil q)
  | cons t₀ rest =>
    intro hq
    rcases (circuitTouches_append _ _ q).mp hq with h1 | h2
    · rcases (circuitTouches_append _ _ q).mp h1 with hT | hg
      · rw [circuitTouches_dagger] at hT
        exact List.mem_cons_of_mem root (circuitTouches_fanoutZeroTree _ _ q hT)
      · rw [circuitTouches_cnotGate_iff] at hg
        rcases hg with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem root (circuitTouches_fanoutZeroTree _ _ q h2)

theorem circuitSize_fanoutCircuit_le {N : ℕ} (root : Fin N) (ts : List (Fin N))
    (hnd : (root :: ts).Nodup) : circuitSize (fanoutCircuit root ts hnd) ≤ 2 * ts.length := by
  cases ts with
  | nil => simp [fanoutCircuit]
  | cons t₀ rest =>
    simp only [fanoutCircuit, circuitSize_append, circuitSize_cons, circuitSize_nil,
      circuitSize_dagger, circuitSize_fanoutZeroTree, List.length_cons]
    omega

theorem circuitDepth_fanoutCircuit_le {N : ℕ} (root : Fin N) (ts : List (Fin N))
    (hnd : (root :: ts).Nodup) :
    circuitDepth (fanoutCircuit root ts hnd) ≤ 2 * Nat.clog 2 ts.length + 1 := by
  cases ts with
  | nil => simp [fanoutCircuit]
  | cons t₀ rest =>
    have hT := circuitDepth_fanoutZeroTree_le (t₀ :: rest) (List.nodup_cons.mp hnd).2
    calc circuitDepth (fanoutCircuit root (t₀ :: rest) hnd)
        ≤ circuitDepth (dagger (fanoutZeroTree (t₀ :: rest) _) ++ [cnotGate root t₀ _]) +
            circuitDepth (fanoutZeroTree (t₀ :: rest) _) := circuitDepth_append_le _ _
      _ ≤ (circuitDepth (dagger (fanoutZeroTree (t₀ :: rest) _)) +
            circuitDepth [cnotGate root t₀ _]) +
            circuitDepth (fanoutZeroTree (t₀ :: rest) _) :=
          Nat.add_le_add_right (circuitDepth_append_le _ _) _
      _ ≤ (Nat.clog 2 (t₀ :: rest).length + 1) + Nat.clog 2 (t₀ :: rest).length := by
          rw [circuitDepth_dagger]
          have hs := circuitDepth_singleton_le (cnotGate root t₀
            (fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)))
          omega
      _ = 2 * Nat.clog 2 (t₀ :: rest).length + 1 := by omega

theorem actsClassically_fanoutCircuit {N : ℕ} (root : Fin N) (ts : List (Fin N))
    (hnd : (root :: ts).Nodup) :
    ActsClassically (fanoutCircuit root ts hnd)
      (fun x w => if w ∈ ts then x w ^^ x root else x w) := by
  cases ts with
  | nil =>
    rw [actsClassically_iff]
    intro x
    simp [fanoutCircuit]
  | cons t₀ rest =>
    rw [actsClassically_iff]
    intro x
    have hnd_ts : (t₀ :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hr_not_ts : root ∉ t₀ :: rest := (List.nodup_cons.mp hnd).1
    have hrt : root ≠ t₀ := fun h => hr_not_ts (h ▸ List.mem_cons_self)
    let T := fanoutZeroTree (t₀ :: rest) hnd_ts
    have hT_cnot : IsPureCnot T := isPureCnot_fanoutZeroTree _ _
    have hTr : ¬CircuitTouches (dagger T) root := fun ht =>
      hr_not_ts (circuitTouches_fanoutZeroTree _ _ root ((circuitTouches_dagger T root).mp ht))
    let u := cnotAction (dagger T) x
    have hu_eval : Circuit.eval (dagger T) (ket x) = ket u :=
      actsClassically_apply (actsClassically_cnotAction (isPureCnot_dagger hT_cnot)) x
    have hu_root : u root = x root := eval_ket_untouched_bit hTr hu_eval
    let z : Fin N → Bool := fun w => if w = t₀ then x root else false
    have hupd_eq : Function.update u t₀ (u t₀ ^^ u root) = fun w => u w ^^ z w := by
      funext w
      by_cases hw : w = t₀
      · subst hw; simp [z, hu_root]
      · simp [z, hw]
    have hz_zero : ∀ w ∈ t₀ :: rest, w ≠ (t₀ :: rest)[0] → z w = false := fun w _ hne => by
      simp only [List.getElem_cons_zero] at hne
      simp [z, hne]
    have hTz : cnotAction T z = fun w => if w ∈ t₀ :: rest then x root else false := by
      rw [cnotAction_fanoutZeroTree_of_zero (t₀ :: rest) hnd_ts (by simp) z hz_zero]
      funext w
      split_ifs with hw
      · simp [z]
      · have hwt0 : w ≠ t₀ := fun h => hw (h ▸ List.mem_cons_self)
        simp [z, hwt0]
    simp only [fanoutCircuit, Circuit.eval_append]
    rw [hu_eval, actsClassically_apply (actsClassically_cnotGate root t₀ hrt),
      hupd_eq, actsClassically_apply (actsClassically_cnotAction hT_cnot),
      cnotAction_xor, cnotAction_dagger_cancel hT_cnot, hTz]
    congr 1; funext w
    by_cases hw : w ∈ t₀ :: rest
    · simp [hw]
    · simp [hw]

/-- **Lemma 2** (`lemma:copy`, general targets, `main.tex:243-248`): fanout `|x⟩ |b₁⟩⋯|bₙ⟩ ↦
|x⟩ |b₁ ⊕ x⟩⋯|bₙ ⊕ x⟩` in depth `≤ 2 ⌈log₂ n⌉ + 1` using `≤ 2 n` CNOT gates and zero ancillas. -/
theorem fanout_exists {N : ℕ} (root : Fin N) (ts : List (Fin N)) (hnd : (root :: ts).Nodup) :
    ∃ C : Circuit N,
      IsPureCnot C ∧
      IsElementary C ∧
      (∀ q, CircuitTouches C q → q ∈ root :: ts) ∧
      circuitSize C ≤ 2 * ts.length ∧
      circuitDepth C ≤ 2 * Nat.clog 2 ts.length + 1 ∧
      ActsClassically C (fun x w => if w ∈ ts then x w ^^ x root else x w) :=
  ⟨fanoutCircuit root ts hnd,
   isPureCnot_fanoutCircuit root ts hnd,
   isElementary_fanoutCircuit root ts hnd,
   circuitTouches_fanoutCircuit root ts hnd,
   circuitSize_fanoutCircuit_le root ts hnd,
   circuitDepth_fanoutCircuit_le root ts hnd,
   actsClassically_fanoutCircuit root ts hnd⟩

/-- **Lemma 2** (`lemma:copy`, zero-target sharpening, `main.tex:248`): when `b₁ = ⋯ = bₙ = 0`,
fanout uses **exact** `n` CNOT gates and depth `≤ ⌈log₂ (n + 1)⌉` with zero ancillas. -/
theorem fanout_zero_exists {N : ℕ} (root : Fin N) (ts : List (Fin N)) (hnd : (root :: ts).Nodup) :
    ∃ C : Circuit N,
      IsPureCnot C ∧
      IsElementary C ∧
      (∀ q, CircuitTouches C q → q ∈ root :: ts) ∧
      circuitSize C = ts.length ∧
      circuitDepth C ≤ Nat.clog 2 (ts.length + 1) ∧
      ∀ x : Fin N → Bool, (∀ t ∈ ts, x t = false) →
        Circuit.eval C (ket x) = ket (fun w => if w ∈ ts then x root else x w) := by
  refine ⟨fanoutZeroTree (root :: ts) hnd,
    isPureCnot_fanoutZeroTree _ _,
    isElementary_fanoutZeroTree _ _,
    circuitTouches_fanoutZeroTree _ _,
    by simpa using circuitSize_fanoutZeroTree (root :: ts) hnd,
    by simpa using circuitDepth_fanoutZeroTree_le (root :: ts) hnd,
    fun x hx => ?_⟩
  have hzero : ∀ w ∈ root :: ts, w ≠ (root :: ts)[0] → x w = false := by
    intro w hw hne
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact absurd rfl hne
    · exact hx w hwt
  rw [eval_fanoutZeroTree_of_zero (root :: ts) hnd (by simp) x hzero]
  congr 1; funext w
  by_cases hwr : w = root
  · subst hwr; simp [List.nodup_cons.mp hnd]
  · simp [hwr]

end Papers.arxiv_2506_16964
