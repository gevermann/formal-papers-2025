module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnar Zinnatullin, Alexander Vasiliev,
   "Efficient Equivalent of Shallow Quantum Hashing", arXiv:2511.19292,
   https://arxiv.org/abs/2511.19292. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19292.SingleQubitHash
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shallow Quantum Hashing (`arXiv:2511.19292`, Section 4)

This module formalizes Section 4 (Shallow Quantum Hashing) of Ilnar Zinnatullin and Alexander
Vasiliev, *Efficient Equivalent of Shallow Quantum Hashing* (`arXiv:2511.19292`).

## Main definitions

* `Papers.arxiv_2511_19292.bitsOfFin`: MSB-first binary representation
  `Fin (2 ^ n) ≃ (Fin n → Bool)` (`j = j_0 j_1 … j_{n-1}`).
* `Papers.arxiv_2511_19292.blockDiagGate`: control-conditioned single-qubit unitary on `n + 1`
  qubits (block-diagonal across the `2^n` control basis states).
* `Papers.arxiv_2511_19292.ucrCircuit` and `Papers.arxiv_2511_19292.shallowUcrCircuit`: the
  uniformly controlled rotation circuit (`fig:ucr`, `main.tex`, L318) and its shallow two-qubit
  controlled decomposition (`fig:shallow_ucr`, `main.tex`, L325).
* `Papers.arxiv_2511_19292.standardHashState` and
  `Papers.arxiv_2511_19292.standardHashCircuit`: amplitude-form quantum hashing `ψ_B` and its
  circuit (`eq:qh_standard_form`, `fig:qh_standard_form`, `main.tex`, L241–268).
* `Papers.arxiv_2511_19292.linearCombParam`: the linear combination
  `f(S, j) = ∑_{k=0}^{n-1} j_k s_k` (`eq:b_element`, `main.tex`, L271, L364).
* `Papers.arxiv_2511_19292.shallowHash` and `Papers.arxiv_2511_19292.shallowHashCircuit`:
  shallow quantum hashing `ψ̃_S` and its circuit (`fig:qh_shallow_form`, `main.tex`, L342–404).

## Main results

* `Papers.arxiv_2511_19292.shallow_ucr_circuit_equiv`: **Lemma 3** (`lemma:shallow_circuit`,
  `main.tex`, L276–339), proving exact circuit equivalence of `ucrCircuit θ` and
  `shallowUcrCircuit γ γs` whenever `θ j = γ + ∑_{k=0}^{n-1} j_k γ_k`.
* `Papers.arxiv_2511_19292.standardHashCircuit_run`,
  `Papers.arxiv_2511_19292.shallowHashCircuit_run`, and
  `Papers.arxiv_2511_19292.shallowHashCircuit_equiv_standardHashCircuit`: exact state
  preparation and circuit equivalence connecting `fig:qh_standard_form` and `fig:qh_shallow_form`.
* `Papers.arxiv_2511_19292.scalar_product_shallowHash`: **Lemma 4**
  (`lemma:scalar_product_for_shallow_qh`, `main.tex`, L407–447),
  `⟨ψ̃_S(x₁) | ψ̃_S(x₂)⟩ = cos(π (x₁ - x₂) / q · ∑ s_l) ∏_k cos(π s_k (x₁ - x₂) / q)`.
-/

public section

namespace Papers.arxiv_2511_19292

open Matrix Finset Real Cslib.Quantum

/-! ### Binary representation `Fin (2 ^ n) ≃ (Fin n → Bool)` -/

/-- Canonical equivalence splitting `Fin (n + 1) → Bool` into the first `n` control bits and the
final target bit `Fin.last n`. -/
def splitLastEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun z := (fun k => z (Fin.castSucc k), z (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
  right_inv p := by
    ext k
    · simp
    · simp

/-- MSB-first binary representation `Fin (2 ^ n) ≃ (Fin n → Bool)` mapping `j` to
`j_0 j_1 … j_{n-1}` (`main.tex`, L272, L287, L364). -/
def bitsOfFin : (n : ℕ) → Fin (2 ^ n) ≃ (Fin n → Bool)
  | 0 =>
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => ⟨0, by decide⟩
        left_inv := fun j => Fin.ext (by have := j.isLt; simp at this; omega)
        right_inv := fun f => funext fun i => Fin.elim0 i }
  | n + 1 =>
      let splitHalf : Fin (2 ^ (n + 1)) ≃ Bool × Fin (2 ^ n) :=
        { toFun := fun j =>
            (decide (2 ^ n ≤ j.val), ⟨j.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)
          invFun := fun p =>
            ⟨(if p.1 then 2 ^ n else 0) + p.2.val, by
              have hp := p.2.isLt
              have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
              cases p.1 <;> simp <;> omega⟩
          left_inv := fun j => by
            ext
            have hj := j.isLt
            have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
            by_cases h : 2 ^ n ≤ j.val
            · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]
              have hlt : j.val - 2 ^ n < 2 ^ n := by omega
              have hmod : j.val % 2 ^ n = j.val - 2 ^ n := by
                have h1 : j.val = (j.val - 2 ^ n) + 2 ^ n := by omega
                conv_lhs => rw [h1]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
              omega
            · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte, zero_add]
              exact Nat.mod_eq_of_lt (by omega)
          right_inv := fun p => by
            rcases p with ⟨b, r⟩
            have hr := r.isLt
            cases b
            · ext
              · simp [Nat.not_le.mpr hr]
              · simp [Nat.mod_eq_of_lt hr]
            · ext
              · simp
              · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hr] }
      let consEquiv : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun k => f k.succ)
          left_inv := fun p => by ext <;> simp
          right_inv := fun f => by
            funext i
            refine Fin.cases ?_ (fun k => ?_) i <;> simp }
      splitHalf.trans ((Equiv.prodCongr (Equiv.refl Bool) (bitsOfFin n)).trans consEquiv)

/-! ### Block-diagonal control-target gates -/

/-- A control-conditioned unitary on `n + 1` qubits: given `U : (Fin n → Bool) → Gate 1`,
`blockDiagGate U` acts as `U j` on the target qubit `Fin.last n` whenever the `n` control qubits
are in basis state `|j⟩`. -/
noncomputable def blockDiagGate {n : ℕ} (U : (Fin n → Bool) → Gate 1) : Gate (n + 1) :=
  ⟨Matrix.of fun y x =>
      if (fun k : Fin n => y (Fin.castSucc k)) = (fun k : Fin n => x (Fin.castSucc k)) then
        (U (fun k : Fin n => x (Fin.castSucc k)) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y (Fin.last n)) (fun _ => x (Fin.last n))
      else 0, by
    let uMat (j : Fin n → Bool) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := U j
    rw [Matrix.mem_unitaryGroup_iff]
    have hunit (j : Fin n → Bool) (a b : Bool) :
        uMat j (fun _ => a) (fun _ => true) * star (uMat j (fun _ => b) (fun _ => true)) +
          uMat j (fun _ => a) (fun _ => false) * star (uMat j (fun _ => b) (fun _ => false)) =
          if a = b then 1 else 0 := by
      have hU : uMat j * star (uMat j) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (U j).2
      have h1 := congrFun (congrFun hU (fun _ => a)) (fun _ => b)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have heq1 : ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      have hsum1 : (∑ z : Fin 1 → Bool,
          uMat j (fun _ => a) z * star (uMat j (fun _ => b) z)) =
          uMat j (fun _ => a) (fun _ => true) * star (uMat j (fun _ => b) (fun _ => true)) +
            uMat j (fun _ => a) (fun _ => false) * star (uMat j (fun _ => b) (fun _ => false)) := by
        rw [← Fintype.sum_equiv eqv1
          (fun t => uMat j (fun _ => a) (fun _ => t) * star (uMat j (fun _ => b) (fun _ => t))) _
          (fun _ => rfl), Fintype.sum_bool]
      rw [← hsum1]
      exact h1.trans (if_congr heq1 rfl rfl)
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    set yCtrl : Fin n → Bool := fun k => y (Fin.castSucc k)
    set xCtrl : Fin n → Bool := fun k => x (Fin.castSucc k)
    have hsum : (∑ z : Fin (n + 1) → Bool,
        (if yCtrl = (fun k => z (Fin.castSucc k)) then
          uMat (fun k => z (Fin.castSucc k)) (fun _ => y (Fin.last n)) (fun _ => z (Fin.last n))
        else 0) *
        star (if xCtrl = (fun k => z (Fin.castSucc k)) then
          uMat (fun k => z (Fin.castSucc k)) (fun _ => x (Fin.last n)) (fun _ => z (Fin.last n))
        else 0)) =
        ∑ p : (Fin n → Bool) × Bool,
          (if yCtrl = p.1 then uMat p.1 (fun _ => y (Fin.last n)) (fun _ => p.2) else 0) *
          star (if xCtrl = p.1 then uMat p.1 (fun _ => x (Fin.last n)) (fun _ => p.2) else 0) :=
      Fintype.sum_equiv (splitLastEquiv n) _ _ (fun _ => rfl)
    change (∑ z : Fin (n + 1) → Bool,
        (if yCtrl = (fun k => z (Fin.castSucc k)) then
          uMat (fun k => z (Fin.castSucc k)) (fun _ => y (Fin.last n)) (fun _ => z (Fin.last n))
        else 0) *
        star (if xCtrl = (fun k => z (Fin.castSucc k)) then
          uMat (fun k => z (Fin.castSucc k)) (fun _ => x (Fin.last n)) (fun _ => z (Fin.last n))
        else 0)) = _
    rw [hsum, Fintype.sum_prod_type]
    have hcollapse (zCtrl : Fin n → Bool) :
        (∑ b : Bool,
          (if yCtrl = zCtrl then uMat zCtrl (fun _ => y (Fin.last n)) (fun _ => b) else 0) *
          star (if xCtrl = zCtrl then uMat zCtrl (fun _ => x (Fin.last n)) (fun _ => b) else 0)) =
        if zCtrl = yCtrl then
          if xCtrl = yCtrl then if y (Fin.last n) = x (Fin.last n) then 1 else 0 else 0
        else 0 := by
      by_cases hzy : zCtrl = yCtrl
      · rw [hzy]
        simp only [↓reduceIte]
        by_cases hxy : xCtrl = yCtrl
        · rw [hxy]
          simp only [↓reduceIte, Fintype.sum_bool]
          exact hunit yCtrl (y (Fin.last n)) (x (Fin.last n))
        · simp [hxy]
      · simp [hzy, Ne.symm hzy]
    simp_rw [hcollapse]
    rw [Finset.sum_ite_eq' Finset.univ yCtrl]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hyx : (y = x) ↔ (xCtrl = yCtrl ∧ y (Fin.last n) = x (Fin.last n)) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hctrl, hlast⟩
        funext i
        refine Fin.lastCases hlast (fun k => ?_) i
        exact (congrFun hctrl k).symm
    rw [if_congr hyx rfl rfl]
    by_cases hxy : xCtrl = yCtrl <;> simp [hxy]⟩

theorem blockDiagGate_apply {n : ℕ} (U : (Fin n → Bool) → Gate 1) (y x : Fin (n + 1) → Bool) :
    (blockDiagGate U : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if (fun k : Fin n => y (Fin.castSucc k)) = (fun k : Fin n => x (Fin.castSucc k)) then
        (U (fun k : Fin n => x (Fin.castSucc k)) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y (Fin.last n)) (fun _ => x (Fin.last n))
      else 0 := by
  rfl

theorem blockDiagGate_one (n : ℕ) : blockDiagGate (fun _ : Fin n → Bool => (1 : Gate 1)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [blockDiagGate_apply]
  have hyx : (y = x) ↔
      ((fun k : Fin n => y (Fin.castSucc k)) = (fun k : Fin n => x (Fin.castSucc k)) ∧
        y (Fin.last n) = x (Fin.last n)) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨hctrl, hlast⟩
      funext i
      exact Fin.lastCases hlast (fun k => congrFun hctrl k) i
  have h1 : ((fun _ : Fin 1 => y (Fin.last n)) = (fun _ : Fin 1 => x (Fin.last n))) ↔
      y (Fin.last n) = x (Fin.last n) :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  simp only [Submonoid.coe_one, Matrix.one_apply, if_congr hyx rfl rfl, if_congr h1 rfl rfl]
  split_ifs <;> tauto

theorem blockDiagGate_mul {n : ℕ} (U V : (Fin n → Bool) → Gate 1) :
    blockDiagGate U * blockDiagGate V = blockDiagGate (fun j => U j * V j) := by
  let uMat (j : Fin n → Bool) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := U j
  let vMat (j : Fin n → Bool) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V j
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, blockDiagGate_apply]
  set yCtrl : Fin n → Bool := fun k => y (Fin.castSucc k)
  set xCtrl : Fin n → Bool := fun k => x (Fin.castSucc k)
  have hsum : (∑ z : Fin (n + 1) → Bool,
      (if yCtrl = (fun k => z (Fin.castSucc k)) then
        uMat (fun k => z (Fin.castSucc k)) (fun _ => y (Fin.last n)) (fun _ => z (Fin.last n))
      else 0) *
      (if (fun k => z (Fin.castSucc k)) = xCtrl then
        vMat xCtrl (fun _ => z (Fin.last n)) (fun _ => x (Fin.last n))
      else 0)) =
      ∑ p : (Fin n → Bool) × Bool,
        (if yCtrl = p.1 then uMat p.1 (fun _ => y (Fin.last n)) (fun _ => p.2) else 0) *
        (if p.1 = xCtrl then vMat xCtrl (fun _ => p.2) (fun _ => x (Fin.last n)) else 0) :=
    Fintype.sum_equiv (splitLastEquiv n) _ _ (fun _ => rfl)
  change (∑ z : Fin (n + 1) → Bool,
      (if yCtrl = (fun k => z (Fin.castSucc k)) then
        uMat (fun k => z (Fin.castSucc k)) (fun _ => y (Fin.last n)) (fun _ => z (Fin.last n))
      else 0) *
      (if (fun k => z (Fin.castSucc k)) = xCtrl then
        vMat xCtrl (fun _ => z (Fin.last n)) (fun _ => x (Fin.last n))
      else 0)) = _
  rw [hsum, Fintype.sum_prod_type]
  have hcollapse (zCtrl : Fin n → Bool) :
      (∑ b : Bool,
        (if yCtrl = zCtrl then uMat zCtrl (fun _ => y (Fin.last n)) (fun _ => b) else 0) *
        (if zCtrl = xCtrl then vMat xCtrl (fun _ => b) (fun _ => x (Fin.last n)) else 0)) =
      if zCtrl = xCtrl then
        if yCtrl = xCtrl then
          (uMat xCtrl * vMat xCtrl) (fun _ => y (Fin.last n)) (fun _ => x (Fin.last n))
        else 0
      else 0 := by
    by_cases hzx : zCtrl = xCtrl
    · rw [hzx]
      simp only [↓reduceIte]
      by_cases hyx : yCtrl = xCtrl
      · rw [hyx]
        simp only [↓reduceIte, Matrix.mul_apply]
        let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
        exact (Fintype.sum_equiv eqv1 _ _ (fun _ => rfl))
      · simp [hyx]
    · simp [hzx]
  simp_rw [hcollapse]
  rw [Finset.sum_ite_eq' Finset.univ xCtrl]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

theorem multiControlled_eq_blockDiagGate {n : ℕ} (c : Fin n → Bool) (V : Gate 1) :
    multiControlled c V = blockDiagGate (fun j => if j = c then V else 1) := by
  apply Subtype.ext
  ext y x
  rw [multiControlled_apply, blockDiagGate_apply]
  split_ifs with hctrl hc hlast <;> simp_all [funext_iff]

theorem placeControlled_matrix_eq_blockDiagGate {n : ℕ} (k : Fin n) (V : Gate 1) :
    (placeControlled k V).matrix = blockDiagGate (fun j => if j k then V else 1) := by
  apply Subtype.ext
  ext y x
  rw [placeControlled_matrix_apply, blockDiagGate_apply]
  split_ifs with hctrl hk hlast <;> simp_all [funext_iff]

theorem placeSingle_last_matrix_eq_blockDiagGate {n : ℕ} (V : Gate 1) :
    (placeSingle (Fin.last n) V).matrix = blockDiagGate (fun _ => V) := by
  apply Subtype.ext
  ext y x
  rw [placeSingle_matrix_apply, blockDiagGate_apply]
  have hcond : (∀ j : Fin (n + 1), j ≠ Fin.last n → y j = x j) ↔
      (fun k : Fin n => y (Fin.castSucc k)) = (fun k : Fin n => x (Fin.castSucc k)) := by
    constructor
    · intro h
      funext k
      exact h (Fin.castSucc k) (Fin.castSucc_ne_last k)
    · intro h j hj
      refine Fin.lastCases (fun h' => False.elim (h' rfl)) (fun k _ => congrFun h k) j hj
  by_cases hctrl : (fun k : Fin n => y (Fin.castSucc k)) = (fun k : Fin n => x (Fin.castSucc k))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hctrl)),
      ite_eq_left_of_eq_true _ _ (eq_true hctrl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp hctrl)),
      ite_eq_right_of_eq_false _ _ (eq_false hctrl)]

/-! ### Uniformly controlled rotation and Lemma 3 (`main.tex`, L276–339) -/

/-- The uniformly controlled `R_y` rotation circuit (`fig:ucr`, `main.tex`, L318) on `n + 1`
qubits: a sequence of `2^n` multi-qubit controlled rotations applying `R_y(θ j)` to wire
`Fin.last n` conditioned on the `n` control wires being `|j⟩`. -/
noncomputable def ucrCircuit {n : ℕ} (θ : (Fin n → Bool) → ℝ) : Circuit (n + 1) :=
  List.ofFn fun idx : Fin (2 ^ n) =>
    placeAll (multiControlled (bitsOfFin n idx) (ryGate (θ (bitsOfFin n idx))))

/-- The shallow UCR decomposition circuit (`fig:shallow_ucr`, `main.tex`, L325) on `n + 1` qubits:
two-qubit controlled `R_y(γ_k)` gates with control `k` and target `Fin.last n` for `0 ≤ k < n`,
followed by a single-qubit `R_y(γ)` gate on target `Fin.last n`. -/
noncomputable def shallowUcrCircuit {n : ℕ} (γ : ℝ) (γs : Fin n → ℝ) : Circuit (n + 1) :=
  (List.ofFn fun k : Fin n => placeControlled k (ryGate (γs k))) ++
    [placeSingle (Fin.last n) (ryGate γ)]

/-- Helper: circuit matrix of a list of multi-qubit controlled rotations on distinct control
patterns `cs`. -/
private theorem matrix_map_multiControlled {n : ℕ} (cs : List (Fin n → Bool)) (hnd : cs.Nodup)
    (θ : (Fin n → Bool) → ℝ) :
    Circuit.matrix (cs.map fun c => placeAll (multiControlled c (ryGate (θ c)))) =
      blockDiagGate (fun j => if j ∈ cs then ryGate (θ j) else 1) := by
  induction cs with
  | nil =>
      simp [Circuit.matrix_nil, blockDiagGate_one]
  | cons c rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hc_not_mem, hnd_rest⟩
      rw [List.map_cons, Circuit.matrix_cons, ih hnd_rest, placeAll_matrix,
        multiControlled_eq_blockDiagGate, blockDiagGate_mul]
      congr 1
      funext j
      by_cases hjr : j ∈ rest
      · have hjc : j ≠ c := fun h => hc_not_mem (h ▸ hjr)
        simp [hjr, hjc]
      · by_cases hjc : j = c
        · subst hjc
          simp [hjr]
        · simp [hjr, hjc]

theorem ucrCircuit_matrix {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    Circuit.matrix (ucrCircuit θ) = blockDiagGate (fun j => ryGate (θ j)) := by
  let cs : List (Fin n → Bool) := List.ofFn (bitsOfFin n)
  have hucr : ucrCircuit θ = cs.map (fun c => placeAll (multiControlled c (ryGate (θ c)))) := by
    unfold ucrCircuit
    simp [cs, List.map_ofFn]
    rfl
  have hnd : cs.Nodup := by
    rw [List.nodup_ofFn]
    exact (bitsOfFin n).injective
  have hmem : ∀ j : Fin n → Bool, j ∈ cs := by
    intro j
    rw [List.mem_ofFn]
    exact ⟨(bitsOfFin n).symm j, (bitsOfFin n).apply_symm_apply j⟩
  rw [hucr, matrix_map_multiControlled cs hnd θ]
  congr 1
  funext j
  simp [hmem j]

/-- Helper: circuit matrix of a list of two-qubit controlled `R_y(γ_k)` gates on distinct control
wires `ks`. -/
private theorem matrix_map_placeControlled_ry {n : ℕ} (ks : List (Fin n)) (hnd : ks.Nodup)
    (γs : Fin n → ℝ) :
    Circuit.matrix (ks.map fun k => placeControlled k (ryGate (γs k))) =
      blockDiagGate (fun j => ryGate (∑ k ∈ ks.toFinset, if j k then γs k else 0)) := by
  induction ks with
  | nil =>
      simp [Circuit.matrix_nil, blockDiagGate_one]
  | cons k rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hk_not_mem, hnd_rest⟩
      rw [List.map_cons, Circuit.matrix_cons, ih hnd_rest,
        placeControlled_matrix_eq_blockDiagGate, blockDiagGate_mul]
      congr 1
      funext j
      have hnotmem : k ∉ rest.toFinset := by simpa using hk_not_mem
      rw [List.toFinset_cons, Finset.sum_insert hnotmem]
      by_cases hjk : j k = true
      · simp only [hjk, ↓reduceIte, ryGate_mul]
        congr 1
        ring
      · simp only [hjk, Bool.false_eq_true, ↓reduceIte, mul_one, zero_add]

theorem shallowUcrCircuit_matrix {n : ℕ} (γ : ℝ) (γs : Fin n → ℝ) :
    Circuit.matrix (shallowUcrCircuit γ γs) =
      blockDiagGate (fun j => ryGate (γ + ∑ k : Fin n, if j k then γs k else 0)) := by
  unfold shallowUcrCircuit
  rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    placeSingle_last_matrix_eq_blockDiagGate]
  have hlist : (List.ofFn fun k : Fin n => placeControlled k (ryGate (γs k))) =
      (List.finRange n).map (fun k => placeControlled k (ryGate (γs k))) := by
    rw [← List.ofFn_id, List.map_ofFn]
    rfl
  rw [hlist, matrix_map_placeControlled_ry _ (List.nodup_finRange n), blockDiagGate_mul]
  congr 1
  funext j
  rw [ryGate_mul]
  congr 1
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext k
    simp
  rw [hfin]

/-- **Lemma 3** (`lemma:shallow_circuit`, `main.tex`, L276–339):
the uniformly controlled rotation circuit (`fig:ucr`) and its shallow decomposition
(`fig:shallow_ucr`) implement the exact same unitary operator whenever
`θ_j = γ + ∑_{k=0}^{n-1} j_k γ_k` (`eq:theta_decomposition`). -/
theorem shallow_ucr_circuit_equiv {n : ℕ} (θ : (Fin n → Bool) → ℝ) (γ : ℝ) (γs : Fin n → ℝ)
    (hθ : ∀ j : Fin n → Bool, θ j = γ + ∑ k : Fin n, if j k then γs k else 0) :
    Circuit.eval (ucrCircuit θ) = Circuit.eval (shallowUcrCircuit γ γs) := by
  have hmat : Circuit.matrix (ucrCircuit θ) = Circuit.matrix (shallowUcrCircuit γ γs) := by
    rw [ucrCircuit_matrix, shallowUcrCircuit_matrix]
    congr 1
    funext j
    rw [hθ j]
  unfold Circuit.eval
  rw [hmat]

/-! ### Amplitude-form quantum hashing (`ψ_B`) and shallow quantum hashing (`ψ̃_S`) -/

/-- Hadamard layer applying `H` to each of the `n` control qubits `0, …, n - 1` of an
`(n + 1)`-qubit register (`fig:qh_standard_form`, `fig:qh_shallow_form`). -/
noncomputable def controlHadamardLayer (n : ℕ) : Circuit (n + 1) :=
  List.ofFn fun k : Fin n => placeSingle (Fin.castSucc k) Gate.hadamard

/-- Helper: running `controlHadamardLayer n` followed by `blockDiagGate (fun j => ryGate (θ j))`
on `|0…0⟩` produces the uniform superposition `(1 / √(2^n)) ∑_j |j⟩ ⊗ R_y(θ j) |0⟩`. -/
theorem eval_blockDiagRy_after_hadamard {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    unitaryEquiv (blockDiagGate fun j => ryGate (θ j))
        (Circuit.run (controlHadamardLayer n) (fun _ => false)) =
      WithLp.toLp 2 fun y : Fin (n + 1) → Bool =>
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          (if y (Fin.last n) then Real.sin (θ (fun k => y (Fin.castSucc k)) / 2)
          else Real.cos (θ (fun k => y (Fin.castSucc k)) / 2)) := by
  have hhad : Circuit.run (controlHadamardLayer n) (fun _ => false) =
      tensorProductState (fun i b =>
        if i = Fin.last n then (if b = false then 1 else 0)
        else ((Real.sqrt 2)⁻¹ : ℝ)) := by
    unfold Circuit.run controlHadamardLayer
    let ks : List (Fin (n + 1)) := (List.finRange n).map Fin.castSucc
    have hmap : (List.ofFn fun k : Fin n => placeSingle (Fin.castSucc k) Gate.hadamard) =
        ks.map (fun w => placeSingle w Gate.hadamard) := by
      simp only [ks, ← List.ofFn_id, List.map_ofFn]
      rfl
    have hnd : ks.Nodup :=
      (List.nodup_finRange n).map (Fin.castSucc_injective n)
    rw [hmap, ket_eq_tensorProductState,
      eval_map_placeSingle_tensorProductState ks hnd (fun _ => Gate.hadamard)]
    congr 1
    funext i b
    have hmem : i ∈ ks ↔ i ≠ Fin.last n := by
      simp only [ks, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨k, rfl⟩; exact Fin.castSucc_ne_last k
      · intro hne
        exact ⟨i.castPred hne, Fin.castSucc_castPred i hne⟩
    by_cases hlast : i = Fin.last n
    · have hnm : i ∉ ks := fun h => (hmem.mp h) hlast
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnm),
        ite_eq_left_of_eq_true _ _ (eq_true hlast)]
    · have hm : i ∈ ks := hmem.mpr hlast
      simp only [hlast, hm, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, Gate.hadamard_apply, Bool.and_false,
        Bool.false_eq_true, one_mul]
  have hsqrt_pow : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ n = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [inv_pow]
    congr 1
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
    norm_cast
  ext y
  rw [hhad, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  set yCtrl : Fin n → Bool := fun k => y (Fin.castSucc k)
  let ryMat (j : Fin n → Bool) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := ryGate (θ j)
  have hsum : (∑ x : Fin (n + 1) → Bool,
      (blockDiagGate (fun j => ryGate (θ j)) : Matrix _ _ ℂ) y x *
        (tensorProductState (fun i b =>
          if i = Fin.last n then (if b = false then 1 else 0)
          else ((Real.sqrt 2)⁻¹ : ℝ))).ofLp x) =
      ∑ p : (Fin n → Bool) × Bool,
        (if yCtrl = p.1 then ryMat p.1 (fun _ => y (Fin.last n)) (fun _ => p.2) else 0) *
        (if p.2 = false then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) else 0) := by
    refine Fintype.sum_equiv (splitLastEquiv n) _ _ fun x => ?_
    rw [blockDiagGate_apply, tensorProductState_apply]
    congr 1
    rw [Fin.prod_univ_castSucc]
    have hctrl_prod : ∏ k : Fin n,
        (if Fin.castSucc k = Fin.last n then (if x (Fin.castSucc k) = false then (1 : ℂ) else 0)
        else ((Real.sqrt 2)⁻¹ : ℝ)) =
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
      have hterm : ∀ k : Fin n,
          (if Fin.castSucc k = Fin.last n then (if x (Fin.castSucc k) = false then (1 : ℂ) else 0)
          else ((Real.sqrt 2)⁻¹ : ℝ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
        intro k
        simp [Fin.castSucc_ne_last k]
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsqrt_pow]
    rw [hctrl_prod]
    simp only [↓reduceIte, splitLastEquiv, Equiv.coe_fn_mk]
    by_cases hlast : x (Fin.last n) = false <;> simp [hlast]
  rw [hsum, Fintype.sum_prod_type]
  have hcollapse (zCtrl : Fin n → Bool) :
      (∑ b : Bool,
        (if yCtrl = zCtrl then ryMat zCtrl (fun _ => y (Fin.last n)) (fun _ => b) else 0) *
        (if b = false then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) else 0)) =
      if zCtrl = yCtrl then
        ryMat yCtrl (fun _ => y (Fin.last n)) (fun _ => false) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
    by_cases hzy : zCtrl = yCtrl
    · rw [hzy]
      simp
    · simp [hzy, Ne.symm hzy]
  simp_rw [hcollapse]
  rw [Finset.sum_ite_eq' Finset.univ yCtrl]
  simp only [Finset.mem_univ, ↓reduceIte]
  dsimp only [ryMat]
  rw [ryGate_apply, mul_comm]
  by_cases hlast : y (Fin.last n) = true <;> simp [hlast, yCtrl]

/-- Amplitude-form quantum hash state `ψ_B(x)` (`eq:qh_standard_form`, `main.tex`, L241–247) on
`n + 1` qubits (with `d = 2^n` parameters `b : (Fin n → Bool) → ZMod q`). -/
noncomputable def standardHashState (q : ℕ) {n : ℕ} (b : (Fin n → Bool) → ZMod q)
    (x : ZMod q) : Qubits (n + 1) :=
  WithLp.toLp 2 fun y : Fin (n + 1) → Bool =>
    (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
      (if y (Fin.last n) then
        Real.sin (2 * Real.pi * ((b (fun k => y (Fin.castSucc k))).val : ℝ) *
          (x.val : ℝ) / (q : ℝ))
      else
        Real.cos (2 * Real.pi * ((b (fun k => y (Fin.castSucc k))).val : ℝ) *
          (x.val : ℝ) / (q : ℝ)))

/-- The standard amplitude-form quantum hashing circuit (`fig:qh_standard_form`, `main.tex`, L265):
Hadamards on the `n` control qubits followed by `ucrCircuit` with angles `θ_j = 4π b_j x / q`. -/
noncomputable def standardHashCircuit (q : ℕ) {n : ℕ} (b : (Fin n → Bool) → ZMod q)
    (x : ZMod q) : Circuit (n + 1) :=
  controlHadamardLayer n ++
    ucrCircuit (fun j => 4 * Real.pi * ((b j).val : ℝ) * (x.val : ℝ) / (q : ℝ))

theorem standardHashCircuit_run (q : ℕ) {n : ℕ} (b : (Fin n → Bool) → ZMod q) (x : ZMod q) :
    Circuit.run (standardHashCircuit q b x) (fun _ => false) = standardHashState q b x := by
  unfold standardHashCircuit Circuit.run
  rw [Circuit.eval_append, Circuit.eval, ucrCircuit_matrix]
  have h := eval_blockDiagRy_after_hadamard
    (fun j => 4 * Real.pi * ((b j).val : ℝ) * (x.val : ℝ) / (q : ℝ))
  unfold Circuit.run at h
  rw [h]
  ext y
  unfold standardHashState
  have hdiv : ∀ j : Fin n → Bool,
      4 * Real.pi * ((b j).val : ℝ) * (x.val : ℝ) / (q : ℝ) / 2 =
        2 * Real.pi * ((b j).val : ℝ) * (x.val : ℝ) / (q : ℝ) := fun j => by ring
  change (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * _ = _
  rw [hdiv]

/-- The linear combination `f(S, j) = ∑_{k=0}^{n-1} j_k s_k` (`eq:b_element`, `main.tex`, L271,
L364), computed over `ℕ` using canonical `ZMod q` representatives. -/
def linearCombParam {q n : ℕ} (s : Fin n → ZMod q) (j : Fin n → Bool) : ℕ :=
  ∑ k : Fin n, if j k then (s k).val else 0

/-- The shallow quantum hash state `ψ̃_S(x)` (`main.tex`, L401–403) on `n + 1` qubits:
`ψ̃_S(x) = (1 / √(2^n)) ∑_j |j⟩ ⊗ (cos(2π f(S, j) x / q)|0⟩ + sin(2π f(S, j) x / q)|1⟩)`. -/
noncomputable def shallowHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) : Qubits (n + 1) :=
  WithLp.toLp 2 fun y : Fin (n + 1) → Bool =>
    (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
      (if y (Fin.last n) then
        Real.sin (2 * Real.pi * (linearCombParam s (fun k => y (Fin.castSucc k)) : ℝ) *
          (x.val : ℝ) / (q : ℝ))
      else
        Real.cos (2 * Real.pi * (linearCombParam s (fun k => y (Fin.castSucc k)) : ℝ) *
          (x.val : ℝ) / (q : ℝ)))

/-- The shallow quantum hashing circuit (`fig:qh_shallow_form`, `main.tex`, L342–361) on `n + 1`
qubits: Hadamard on wires `0, …, n - 1`, followed by two-qubit controlled rotations
`R_y(4π s_k x / q)` from control `k` to target `Fin.last n` (omitting `R_y(0) = I`). -/
noncomputable def shallowHashCircuit (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit (n + 1) :=
  controlHadamardLayer n ++
    List.ofFn fun k : Fin n =>
      placeControlled k (ryGate (4 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ)))

/-- Running the shallow quantum hashing circuit (`fig:qh_shallow_form`) on `|0…0⟩` produces
`shallowHash q s x` (`main.tex`, L342–404). -/
theorem shallowHashCircuit_run (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit.run (shallowHashCircuit q s x) (fun _ => false) = shallowHash q s x := by
  unfold shallowHashCircuit Circuit.run
  rw [Circuit.eval_append, Circuit.eval]
  have hlist :
      (List.ofFn fun k : Fin n =>
          placeControlled k (ryGate (4 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ)))) =
      (List.finRange n).map (fun k =>
          placeControlled k (ryGate (4 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ)))) := by
    rw [← List.ofFn_id, List.map_ofFn]
    rfl
  rw [hlist, matrix_map_placeControlled_ry _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext k; simp
  rw [hfin]
  have hsum_eq : ∀ j : Fin n → Bool,
      (∑ k : Fin n, if j k then 4 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ) else 0) =
      4 * Real.pi * (linearCombParam s j : ℝ) * (x.val : ℝ) / (q : ℝ) := by
    intro j
    unfold linearCombParam
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases j k <;> simp
  simp_rw [hsum_eq]
  have h := eval_blockDiagRy_after_hadamard
    (fun j => 4 * Real.pi * (linearCombParam s j : ℝ) * (x.val : ℝ) / (q : ℝ))
  unfold Circuit.run at h
  rw [h]
  ext y
  unfold shallowHash
  have hdiv : ∀ j : Fin n → Bool,
      4 * Real.pi * (linearCombParam s j : ℝ) * (x.val : ℝ) / (q : ℝ) / 2 =
        2 * Real.pi * (linearCombParam s j : ℝ) * (x.val : ℝ) / (q : ℝ) := fun j => by ring
  change (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * _ = _
  rw [hdiv]

theorem norm_shallowHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    ‖shallowHash q s x‖ = 1 := by
  rw [← shallowHashCircuit_run]
  exact Circuit.norm_run _ _

/-- Equivalence between `fig:qh_standard_form` (with angles `θ_j = 4π f(S, j) x / q`) and
`fig:qh_shallow_form` (`main.tex`, L342, using Lemma 3 with `γ = 0`). -/
theorem shallowHashCircuit_equiv_ucr (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit.eval
      (controlHadamardLayer n ++
        ucrCircuit (fun j => 4 * Real.pi * (linearCombParam s j : ℝ) * (x.val : ℝ) / (q : ℝ))) =
    Circuit.eval (shallowHashCircuit q s x) := by
  have h1 : Circuit.eval
      (ucrCircuit (fun j => 4 * Real.pi * (linearCombParam s j : ℝ) * (x.val : ℝ) / (q : ℝ))) =
      Circuit.eval (shallowUcrCircuit 0
        (fun k => 4 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ))) := by
    apply shallow_ucr_circuit_equiv
    intro j
    unfold linearCombParam
    push_cast
    rw [zero_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases j k <;> simp
  have h2 : Circuit.matrix (shallowUcrCircuit 0
        (fun k => 4 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ))) =
      Circuit.matrix (List.ofFn fun k : Fin n =>
        placeControlled k (ryGate (4 * Real.pi * ((s k).val : ℝ) * (x.val : ℝ) / (q : ℝ)))) := by
    unfold shallowUcrCircuit
    rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ryGate_zero]
    have hone : (placeSingle (Fin.last n) (1 : Gate 1)).matrix = 1 := by
      rw [placeSingle_last_matrix_eq_blockDiagGate, blockDiagGate_one]
    rw [hone, one_mul]
  ext ψ
  unfold shallowHashCircuit
  rw [Circuit.eval_append, Circuit.eval_append, h1]
  unfold Circuit.eval
  rw [h2]

/-- Note: reducing `f(S, j)` modulo `q` produces the exact same quantum state `ψ_B(x) = ψ̃_S(x)`
(`main.tex`, L401), since `cos` and `sin` are `2π`-periodic. -/
theorem standardHashState_linearComb_eq_shallowHash {q : ℕ} [NeZero q] {n : ℕ}
    (s : Fin n → ZMod q) (x : ZMod q) :
    standardHashState q (fun j => (linearCombParam s j : ZMod q)) x = shallowHash q s x := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext y
  unfold standardHashState shallowHash
  change (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * _ = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * _
  congr 1
  set j : Fin n → Bool := fun k => y (Fin.castSucc k)
  set m : ℕ := linearCombParam s j
  have hmod : ((m : ZMod q).val : ℕ) + (m / q) * q = m := by
    rw [ZMod.val_natCast, add_comm, mul_comm]
    exact Nat.div_add_mod m q
  have hdiff : 2 * Real.pi * (m : ℝ) * (x.val : ℝ) / (q : ℝ) =
      2 * Real.pi * ((m : ZMod q).val : ℝ) * (x.val : ℝ) / (q : ℝ) +
        (((m / q) * x.val : ℕ) : ℝ) * (2 * Real.pi) := by
    have hmR : (m : ℝ) = ((m : ZMod q).val : ℝ) + ((m / q : ℕ) : ℝ) * (q : ℝ) := by
      exact_mod_cast hmod.symm
    rw [hmR]
    push_cast
    field_simp [hq]
  rw [hdiff]
  cases y (Fin.last n)
  · simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_add_nat_mul_two_pi]
    rfl
  · simp only [↓reduceIte, Real.sin_add_nat_mul_two_pi]
    rfl

/-! ### Lemma 4: Inner product of shallow quantum hashes (`main.tex`, L407–447) -/

/-- Sum-to-product identity (`main.tex`, L423):
`cos(u) + cos(u + v) = 2 cos(u + v / 2) cos(v / 2)`. -/
theorem cos_add_cos_add (u v : ℝ) :
    Real.cos u + Real.cos (u + v) = 2 * Real.cos (u + v / 2) * Real.cos (v / 2) := by
  have h : Real.cos ((u + v / 2) - v / 2) + Real.cos ((u + v / 2) + v / 2) =
      2 * Real.cos (u + v / 2) * Real.cos (v / 2) := by
    rw [Real.cos_sub (u + v / 2) (v / 2), Real.cos_add (u + v / 2) (v / 2)]
    ring
  simpa only [show (u + v / 2) - v / 2 = u by ring, show (u + v / 2) + v / 2 = u + v by ring]
    using h

/-- Inductive cosine-average identity (`main.tex`, L434–445):
`(1 / 2^n) ∑_{j ∈ {0,1}^n} cos(α + ∑_k j_k a_k) = cos(α + (1/2) ∑_k a_k) ∏_k cos(a_k / 2)`. -/
theorem avg_cos_subset_sum {n : ℕ} (α : ℝ) (a : Fin n → ℝ) :
    (1 / (2 : ℝ) ^ n) *
      ∑ j : Fin n → Bool, Real.cos (α + ∑ k : Fin n, if j k then a k else 0) =
      Real.cos (α + (1 / 2) * ∑ k : Fin n, a k) * ∏ k : Fin n, Real.cos (a k / 2) := by
  induction n generalizing α with
  | zero =>
      simp
  | succ m ih =>
      have hsum : (∑ j : Fin (m + 1) → Bool,
          Real.cos (α + ∑ k : Fin (m + 1), if j k then a k else 0)) =
          ∑ j' : Fin m → Bool,
            (Real.cos (α + ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0) +
              Real.cos ((α + ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0) +
                a (Fin.last m))) := by
        rw [Fintype.sum_equiv (splitLastEquiv m) _
          (fun p : (Fin m → Bool) × Bool =>
            Real.cos (α + (∑ k : Fin m, if p.1 k then a (Fin.castSucc k) else 0) +
              if p.2 then a (Fin.last m) else 0))]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Fintype.sum_bool, add_comm]
          simp
        · intro j
          simp only [splitLastEquiv, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, add_assoc]
          rfl
      rw [hsum]
      simp_rw [cos_add_cos_add]
      have hfactor :
          (1 / (2 : ℝ) ^ (m + 1)) *
            ∑ j' : Fin m → Bool,
              2 * Real.cos ((α + ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0) +
                a (Fin.last m) / 2) * Real.cos (a (Fin.last m) / 2) =
          Real.cos (a (Fin.last m) / 2) *
            ((1 / (2 : ℝ) ^ m) *
              ∑ j' : Fin m → Bool,
                Real.cos ((α + a (Fin.last m) / 2) +
                  ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0)) := by
        have hrearr : ∀ j' : Fin m → Bool,
            2 * Real.cos ((α + ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0) +
              a (Fin.last m) / 2) * Real.cos (a (Fin.last m) / 2) =
            (2 * Real.cos (a (Fin.last m) / 2)) *
              Real.cos ((α + a (Fin.last m) / 2) +
                ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0) := by
          intro j'
          have harg : (α + ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0) +
              a (Fin.last m) / 2 =
              (α + a (Fin.last m) / 2) +
                ∑ k : Fin m, if j' k then a (Fin.castSucc k) else 0 := by ring
          rw [harg]
          ring
        simp_rw [hrearr, ← Finset.mul_sum]
        rw [pow_succ]
        ring
      rw [hfactor, ih (α + a (Fin.last m) / 2) (fun k => a (Fin.castSucc k)),
        Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      have harg : α + a (Fin.last m) / 2 + 1 / 2 * ∑ k : Fin m, a (Fin.castSucc k) =
          α + 1 / 2 * ((∑ k : Fin m, a (Fin.castSucc k)) + a (Fin.last m)) := by ring
      rw [harg]
      ring

/-- **Lemma 4** (`lemma:scalar_product_for_shallow_qh`, `main.tex`, L407–447):
for any `x₁, x₂ ∈ ZMod q`,
`⟨ψ̃_S(x₁) | ψ̃_S(x₂)⟩ =
  cos(π (x₁ - x₂) / q · ∑_{l=0}^{n-1} s_l) ∏_{k=0}^{n-1} cos(π s_k (x₁ - x₂) / q)`. -/
theorem scalar_product_shallowHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x₁ x₂ : ZMod q) :
    inner ℂ (shallowHash q s x₁) (shallowHash q s x₂) =
      ((Real.cos (Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ) *
          ∑ l : Fin n, ((s l).val : ℝ)) : ℝ) : ℂ) *
        ∏ k : Fin n,
          ((Real.cos (Real.pi * ((s k).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ)) : ℝ) :
            ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hsqrt_sq : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have hsum : (∑ y : Fin (n + 1) → Bool,
      (shallowHash q s x₂).ofLp y * star ((shallowHash q s x₁).ofLp y)) =
      ∑ j : Fin n → Bool,
        ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * (linearCombParam s j : ℝ) *
            ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ)) : ℝ) : ℂ) := by
    rw [Fintype.sum_equiv (splitLastEquiv n) _
      (fun p : (Fin n → Bool) × Bool =>
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          (if p.2 then
            (Real.sin (2 * Real.pi * (linearCombParam s p.1 : ℝ) * (x₁.val : ℝ) / (q : ℝ)) : ℂ) *
              (Real.sin (2 * Real.pi * (linearCombParam s p.1 : ℝ) * (x₂.val : ℝ) / (q : ℝ)) : ℂ)
          else
            (Real.cos (2 * Real.pi * (linearCombParam s p.1 : ℝ) * (x₁.val : ℝ) / (q : ℝ)) : ℂ) *
              (Real.cos (2 * Real.pi * (linearCombParam s p.1 : ℝ) * (x₂.val : ℝ) / (q : ℝ)) : ℂ)))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool, ← mul_add, hsqrt_sq]
      congr 1
      simp only [↓reduceIte, Bool.false_eq_true]
      have hsub : 2 * Real.pi * (linearCombParam s j : ℝ) * ((x₁.val : ℝ) -
        (x₂.val : ℝ)) / (q : ℝ) =
          2 * Real.pi * (linearCombParam s j : ℝ) * (x₁.val : ℝ) / (q : ℝ) -
            2 * Real.pi * (linearCombParam s j : ℝ) * (x₂.val : ℝ) / (q : ℝ) := by ring
      rw [hsub, Real.cos_sub]
      push_cast
      ring
    · intro y
      unfold shallowHash
      simp only [splitLastEquiv, Equiv.coe_fn_mk]
      by_cases hlast : y (Fin.last n) = true
      · simp only [hlast, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        ring
  simp_rw [Pi.star_apply]
  rw [hsum, ← Finset.mul_sum]
  have hcos_real :
      (1 / (2 : ℝ) ^ n) *
        ∑ j : Fin n → Bool,
          Real.cos (2 * Real.pi * (linearCombParam s j : ℝ) *
            ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ)) =
      Real.cos (Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ) *
          ∑ l : Fin n, ((s l).val : ℝ)) *
        ∏ k : Fin n,
          Real.cos (Real.pi * ((s k).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ)) := by
    have havg := avg_cos_subset_sum 0
      (fun k : Fin n => 2 * Real.pi * ((s k).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ))
    have hlhs : ∀ j : Fin n → Bool,
        2 * Real.pi * (linearCombParam s j : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ) =
        0 + ∑ k : Fin n,
          if j k then 2 * Real.pi * ((s k).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ)
          else 0 := by
      intro j
      unfold linearCombParam
      push_cast
      rw [zero_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases j k <;> simp
    simp_rw [hlhs]
    rw [havg]
    congr 1
    · congr 1
      rw [zero_add, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      ring
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hcos_real
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod] at hcast
  exact hcast

end Papers.arxiv_2511_19292
