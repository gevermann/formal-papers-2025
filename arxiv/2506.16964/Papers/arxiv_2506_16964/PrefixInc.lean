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

public import Papers.arxiv_2506_16964.Toffoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Prefix-AND and Symmetric Clean-Ancilla Incrementer

This module provides the logarithmic-depth linear-size building blocks used in
`ToffoliZeroAncilla.lean` for the zero-ancilla `O(log² n)`-depth, `O(n)`-size Toffoli gate of
**Lemma 3** (`lemma:toffoli`, `main.tex:253-255`):

* `leVal`, `incFn`, `notAllFn`: little-endian register arithmetic and bitwise negation.
* `xAllCircuit`: depth-1 layer of `X` gates on a wire list.
* `prefixAndCircuit`: Brent–Kung parallel prefix-AND circuit of size `≤ 360 * X.length` and depth
  `≤ 270 * (Nat.clog 2 (X.length + 1) + 1)`.
* `cleanIncCircuit`: clean-ancilla incrementer `W` on `Y` (`|Y| ≥ 1`, using `|P| = |Y| - 1` and
  `|S| ≥ |Y| - 1` clean ancillas) satisfying the exact algebraic identity
  `X_Y · W · X_Y = dagger W` on ALL basis states (even with dirty ancillas!).
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

/-! ### Little-endian arithmetic, increment function, and bitwise negation -/

/-- Little-endian natural value of the wires `Y` in basis state `x` (`Y[0]` is LSB). -/
def leVal {N : ℕ} : List (Fin N) → (Fin N → Bool) → ℕ
  | [], _ => 0
  | y :: ys, x => (if x y then 1 else 0) + 2 * leVal ys x

theorem leVal_nil {N : ℕ} (x : Fin N → Bool) : leVal [] x = 0 := by
  unfold leVal; rfl

theorem leVal_cons {N : ℕ} (y : Fin N) (ys : List (Fin N)) (x : Fin N → Bool) :
    leVal (y :: ys) x = (if x y then 1 else 0) + 2 * leVal ys x := by
  simp [leVal]

theorem leVal_lt {N : ℕ} (Y : List (Fin N)) (x : Fin N → Bool) : leVal Y x < 2 ^ Y.length := by
  induction Y with
  | nil => simp [leVal]
  | cons y ys ih =>
    simp only [leVal, List.length_cons, pow_succ']
    split_ifs <;> omega

theorem leVal_congr {N : ℕ} (Y : List (Fin N)) {x y : Fin N → Bool}
    (h : ∀ w ∈ Y, x w = y w) : leVal Y x = leVal Y y := by
  induction Y with
  | nil => rfl
  | cons a ys ih =>
    simp only [leVal, h a (by simp), ih fun w hw => h w (by simp [hw])]

theorem leVal_eq_two_pow_sub_one_iff {N : ℕ} (Y : List (Fin N)) (x : Fin N → Bool) :
    leVal Y x = 2 ^ Y.length - 1 ↔ Y.all x = true := by
  induction Y with
  | nil => simp [leVal]
  | cons y ys ih =>
    have hlt := leVal_lt ys x
    have hpow : 1 ≤ 2 ^ ys.length := Nat.one_le_pow _ _ (by omega)
    simp only [leVal, List.length_cons, pow_succ', List.all_cons, Bool.and_eq_true]
    rw [← ih]
    cases x y <;> simp <;> omega

/-- Increment `Y` by `+1 mod 2^{|Y|}` in little-endian order: bit `Y[j]` flips iff every earlier
bit `Y[0], ..., Y[j-1]` is `true`. -/
noncomputable def incFn {N : ℕ} (Y : List (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun w =>
    if h : ∃ j : Fin Y.length, Y[j.val] = w then
      x w ^^ (Y.take (Classical.choose h).val).all x
    else x w

theorem incFn_other {N : ℕ} (Y : List (Fin N)) (x : Fin N → Bool) {w : Fin N} (hw : w ∉ Y) :
    incFn Y x w = x w := by
  have hne : ¬∃ j : Fin Y.length, Y[j.val] = w := by
    rintro ⟨j, hj⟩; exact hw (hj ▸ List.getElem_mem j.isLt)
  simp [incFn, hne]

theorem incFn_getElem {N : ℕ} {Y : List (Fin N)} (hnd : Y.Nodup) (x : Fin N → Bool)
    (j : Fin Y.length) :
    incFn Y x Y[j.val] = (x Y[j.val] ^^ (Y.take j.val).all x) := by
  have hex : ∃ k : Fin Y.length, Y[k.val] = Y[j.val] := ⟨j, rfl⟩
  have hch : Classical.choose hex = j := by
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hnd).mp (Classical.choose_spec hex)
  simp only [incFn, hex, ↓reduceDIte, hch]

theorem incFn_nil {N : ℕ} (x : Fin N → Bool) : incFn [] x = x := by
  funext w; exact incFn_other [] x (by simp)

theorem incFn_cons {N : ℕ} {y : Fin N} {ys : List (Fin N)} (hnd : (y :: ys).Nodup)
    (x : Fin N → Bool) :
    incFn (y :: ys) x =
      if x y then Function.update (incFn ys x) y false
      else Function.update x y true := by
  have hy_not : y ∉ ys := (List.nodup_cons.mp hnd).1
  have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd).2
  funext w
  by_cases hwy : w = y
  · subst hwy
    have h0 := incFn_getElem hnd x ⟨0, by simp⟩
    simp only [List.getElem_cons_zero, List.take_zero, List.all_nil, Bool.xor_true] at h0
    rw [h0]
    cases hx : x w <;> simp
  · by_cases hmem : w ∈ ys
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      have h1 := incFn_getElem hnd x ⟨j + 1, by simp; omega⟩
      have h2 := incFn_getElem hys_nd x ⟨j, hj⟩
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.all_cons] at h1
      rw [h1]
      cases hx : x y
      · simp [Function.update_of_ne hwy]
      · simp [Function.update_of_ne hwy, h2]
    · have hnot : w ∉ y :: ys := by simp [hwy, hmem]
      rw [incFn_other _ x hnot]
      split_ifs <;> simp [Function.update_of_ne hwy, incFn_other ys x hmem]

theorem leVal_incFn {N : ℕ} {Y : List (Fin N)} (hnd : Y.Nodup) (x : Fin N → Bool) :
    leVal Y (incFn Y x) = (leVal Y x + 1) % 2 ^ Y.length := by
  induction Y with
  | nil => simp [leVal]
  | cons y ys ih =>
    have hy_not : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd).2
    rw [incFn_cons hnd]
    have hlt := leVal_lt ys x
    cases hxy : x y
    · simp only [Bool.false_eq_true, ↓reduceIte, leVal_cons, hxy, zero_add,
        Function.update_self, List.length_cons, pow_succ']
      have hcongr : leVal ys (Function.update x y true) = leVal ys x :=
        leVal_congr ys fun w hw =>
          Function.update_of_ne (fun h => by rw [h] at hw; exact hy_not hw) _ _
      rw [hcongr]
      have hlt2 : 1 + 2 * leVal ys x < 2 * 2 ^ ys.length := by omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [↓reduceIte, leVal_cons, hxy, Function.update_self, Bool.false_eq_true,
        zero_add, List.length_cons, pow_succ']
      have hcongr : leVal ys (Function.update (incFn ys x) y false) = leVal ys (incFn ys x) :=
        leVal_congr ys fun w hw =>
          Function.update_of_ne (fun h => by rw [h] at hw; exact hy_not hw) _ _
      rw [hcongr, ih hys_nd]
      have hmul : 1 + 2 * leVal ys x + 1 = 2 * (leVal ys x + 1) := by omega
      rw [hmul, Nat.mul_mod_mul_left]

theorem incFn_append {N : ℕ} {L U : List (Fin N)} (hnd : (L ++ U).Nodup) (x : Fin N → Bool) :
    incFn (L ++ U) x =
      if L.all x then incFn L (incFn U x) else incFn L x := by
  have hL_nd : L.Nodup := (List.nodup_append.mp hnd).1
  have hU_nd : U.Nodup := (List.nodup_append.mp hnd).2.1
  have hLU : ∀ a ∈ L, ∀ b ∈ U, a ≠ b := (List.nodup_append.mp hnd).2.2
  funext w
  by_cases hwL : w ∈ L
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwL
    have hi' : i < (L ++ U).length := by simp; omega
    have hget : (L ++ U)[i]'hi' = L[i]'hi := List.getElem_append_left hi
    have h1 := incFn_getElem hnd x ⟨i, hi'⟩
    have h2 := incFn_getElem hL_nd x ⟨i, hi⟩
    have htake : (L ++ U).take i = L.take i := List.take_append_of_le_length (by omega)
    rw [hget, htake] at h1
    rw [h1]
    split_ifs with hLall
    · have h3 := incFn_getElem hL_nd (incFn U x) ⟨i, hi⟩
      rw [h3]
      have hnotU : L[i] ∉ U := fun h => hLU L[i] (List.getElem_mem hi) L[i] h rfl
      rw [incFn_other U x hnotU]
      congr 1
      have hall_eq : ∀ z ∈ L.take i, incFn U x z = x z := fun z hz =>
        incFn_other U x fun h => hLU z (List.mem_of_mem_take hz) z h rfl
      have hall_congr : ∀ (xs : List (Fin N)) (f g : Fin N → Bool),
          (∀ z ∈ xs, f z = g z) → xs.all f = xs.all g := by
        intro xs f g hfg
        induction xs with
        | nil => rfl
        | cons a l ih => simp [hfg a (by simp), ih fun z hz => hfg z (by simp [hz])]
      exact (hall_congr (L.take i) (incFn U x) x hall_eq).symm
    · exact h2.symm
  · by_cases hwU : w ∈ U
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwU
      have hj' : L.length + j < (L ++ U).length := by simp; omega
      have hget : (L ++ U)[L.length + j]'hj' = U[j]'hj := by
        rw [List.getElem_append_right (by omega)]; simp
      have h1 := incFn_getElem hnd x ⟨L.length + j, hj'⟩
      have h2 := incFn_getElem hU_nd x ⟨j, hj⟩
      have htake : (L ++ U).take (L.length + j) = L ++ U.take j := by
        rw [List.take_append]; simp
      rw [hget, htake, List.all_append] at h1
      rw [h1]
      cases hLall : L.all x
      · simp [incFn_other L x hwL]
      · simp [incFn_other L _ hwL, h2]
    · have hnot : w ∉ L ++ U := by simp [hwL, hwU]
      rw [incFn_other _ x hnot]
      split_ifs <;> simp [incFn_other L _ hwL, incFn_other U _ hwU]

/-- Bitwise negation of all wires in `Y`. -/
def notAllFn {N : ℕ} (Y : List (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun w => if w ∈ Y then !x w else x w

theorem notAllFn_mem {N : ℕ} {Y : List (Fin N)} {w : Fin N} (hw : w ∈ Y) (x : Fin N → Bool) :
    notAllFn Y x w = !x w := by
  simp [notAllFn, hw]

theorem notAllFn_not_mem {N : ℕ} {Y : List (Fin N)} {w : Fin N} (hw : w ∉ Y) (x : Fin N → Bool) :
    notAllFn Y x w = x w := by
  simp [notAllFn, hw]

theorem notAllFn_involutive {N : ℕ} (Y : List (Fin N)) : Function.Involutive (notAllFn Y) := by
  intro x; funext w; dsimp only [notAllFn]; split_ifs <;> simp

theorem notAllFn_incFn_prefix_all {N : ℕ} {Y : List (Fin N)} (hnd : Y.Nodup)
    (x : Fin N → Bool) (k : ℕ) (hk : k ≤ Y.length) :
    (Y.take k).all (notAllFn Y (incFn Y x)) = (Y.take k).all x := by
  by_cases hall : (Y.take k).all x = true
  · rw [hall]
    rw [List.all_eq_true] at hall ⊢
    intro w hw
    have hwY : w ∈ Y := List.mem_of_mem_take hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwY
    have hj_lt_k : j < k := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw
      rw [List.getElem_take] at hget
      have hi_lt : i < Y.length := by
        have := List.length_take (i := k) (l := Y); omega
      have heq : i = j := (List.Nodup.getElem_inj_iff hnd).mp hget
      have := List.length_take (i := k) (l := Y); omega
    have hpref_j : (Y.take j).all x = true := by
      rw [List.all_eq_true]
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      rw [List.getElem_take]
      have hi_lt : i < k := by have := List.length_take (i := j) (l := Y); omega
      have hmem_k : (Y[i]'(by omega)) ∈ Y.take k := by
        have hlen : i < (Y.take k).length := by simp; omega
        have := List.getElem_mem hlen
        simpa [List.getElem_take] using this
      exact hall _ hmem_k
    have hxj : x Y[j] = true := hall _ hw
    simp [notAllFn, hwY, incFn_getElem hnd x ⟨j, hj⟩, hpref_j, hxj]
  · have hfalse : (Y.take k).all x = false := Bool.eq_false_iff.mpr hall
    rw [hfalse]
    have hex : ∃ i, ∃ (_ : i < k), x (Y[i]'(by omega)) = false := by
      by_contra hno
      push Not at hno
      apply hall
      rw [List.all_eq_true]
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi_k : i < k := by have := List.length_take (i := k) (l := Y); omega
      rw [List.getElem_take]
      exact Bool.eq_true_of_not_eq_false (hno i hi_k)
    set i₀ := Nat.find hex
    have hi₀_spec := Nat.find_spec hex
    obtain ⟨hi₀_k, hi₀_false⟩ := hi₀_spec
    have hpref : (Y.take i₀).all x = true := by
      rw [List.all_eq_true]
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have hi_i₀ : i < i₀ := by have := List.length_take (i := i₀) (l := Y); omega
      rw [List.getElem_take]
      exact Bool.eq_true_of_not_eq_false (fun h => Nat.find_min hex hi_i₀ ⟨by omega, h⟩)
    have hmem_k : (Y[i₀]'(by omega)) ∈ Y.take k := by
      have hlen : i₀ < (Y.take k).length := by simp; omega
      have := List.getElem_mem hlen
      simpa [List.getElem_take] using this
    have hmem_Y : (Y[i₀]'(by omega)) ∈ Y := List.getElem_mem (by omega)
    have hval : notAllFn Y (incFn Y x) (Y[i₀]'(by omega)) = false := by
      simp only [notAllFn, hmem_Y, ↓reduceIte, incFn_getElem hnd x ⟨i₀, by omega⟩, hpref,
        Bool.xor_true, Bool.not_eq_false']
      simp [i₀, hi₀_false]
    rw [Bool.eq_false_iff]
    intro ht
    have := (List.all_eq_true.mp ht) _ hmem_k
    rw [hval] at this
    exact Bool.noConfusion this

/-- Any `N`-qubit state vector decomposes in the computational basis `{|x⟩}`. -/
theorem qubits_eq_sum_ket {N : ℕ} (φ : Qubits N) :
    φ = ∑ x : Fin N → Bool, φ.ofLp x • ket x := by
  ext y
  simp [Finset.sum_apply, ket_apply]

/-! ### Depth-1 bitwise-NOT layer `xAllCircuit` -/

/-- Layer of `X` gates applied in parallel to every wire in `Y`. -/
noncomputable def xAllCircuit {N : ℕ} (Y : List (Fin N)) : Circuit N :=
  Y.map notGate

theorem xAllCircuit_props {N : ℕ} (Y : List (Fin N)) (hnd : Y.Nodup) :
    IsElementary (xAllCircuit Y) ∧
    (∀ w, CircuitTouches (xAllCircuit Y) w ↔ w ∈ Y) ∧
    circuitSize (xAllCircuit Y) = Y.length ∧
    circuitDepth (xAllCircuit Y) ≤ 1 ∧
    ActsClassically (xAllCircuit Y) (notAllFn Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · induction Y with
    | nil => exact isElementary_nil
    | cons a ys ih =>
      exact isElementary_cons.mpr ⟨(isElementary_cons.mp (isElementary_notGate a)).1,
        ih (List.nodup_cons.mp hnd).2⟩
  · intro w
    induction Y with
    | nil => simp [xAllCircuit]
    | cons a ys ih =>
      have hnd' := (List.nodup_cons.mp hnd).2
      have hsplit : xAllCircuit (a :: ys) = [notGate a] ++ xAllCircuit ys := rfl
      rw [hsplit, circuitTouches_append, circuitTouches_notGate_iff, ih hnd', List.mem_cons,
        eq_comm]
  · have hsz : ∀ l : List (Fin N), circuitSize (xAllCircuit l) = l.length := by
      intro l; induction l with
      | nil => exact circuitSize_nil
      | cons a ys ih => rw [xAllCircuit, List.map_cons, circuitSize_cons, ← xAllCircuit, ih]; simp
    exact hsz Y
  · have hflat : ∀ l : List (Fin N), xAllCircuit l = (l.map fun y => [notGate y]).flatten := by
      intro l; induction l with
      | nil => rfl
      | cons a ys ih => simp [xAllCircuit, ← ih]
    rw [hflat Y]
    refine circuitDepth_flatten_le_of_pairwise _ 1 ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {a b} hab => ?_) hnd
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      rw [circuitTouches_notGate_iff] at h1 h2
      exact hab (h1.symm.trans h2)
    · intro C hC
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hC
      exact circuitDepth_singleton_le (notGate y)
  · rw [actsClassically_iff]
    intro x
    induction Y generalizing x with
    | nil =>
      simp only [xAllCircuit, List.map_nil, Circuit.eval_nil]
      congr 1
    | cons a ys ih =>
      have ha_not : a ∉ ys := (List.nodup_cons.mp hnd).1
      have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd).2
      have hsplit : xAllCircuit (a :: ys) = [notGate a] ++ xAllCircuit ys := rfl
      rw [hsplit, Circuit.eval_append, actsClassically_apply (actsClassically_notGate a),
        ih hys_nd]
      congr 1; funext w
      by_cases hwa : w = a
      · subst hwa; simp [notAllFn, ha_not]
      · simp [notAllFn, hwa]

theorem eval_dagger_xAllCircuit {N : ℕ} (Y : List (Fin N)) (hnd : Y.Nodup) (ψ : Qubits N) :
    Circuit.eval (dagger (xAllCircuit Y)) ψ = Circuit.eval (xAllCircuit Y) ψ := by
  have hcl := (xAllCircuit_props Y hnd).2.2.2.2
  have hdag : ActsClassically (dagger (xAllCircuit Y)) (notAllFn Y) :=
    actsClassically_dagger_of_involutive hcl (notAllFn_involutive Y)
  rw [qubits_eq_sum_ket ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [actsClassically_apply hdag x, actsClassically_apply hcl x]

theorem eval_xAllCircuit_invol {N : ℕ} (Y : List (Fin N)) (hnd : Y.Nodup) (ψ : Qubits N) :
    Circuit.eval (xAllCircuit Y) (Circuit.eval (xAllCircuit Y) ψ) = ψ := by
  rw [← eval_dagger_xAllCircuit Y hnd (Circuit.eval (xAllCircuit Y) ψ), eval_dagger_eval]

/-! ### Brent–Kung parallel prefix-AND circuit (`O(log r)` depth, `O(r)` size) -/

private theorem nodup_triple_from_append {α : Type*} {A B C : List α}
    (hnd : (A ++ B ++ C).Nodup) {i j k : ℕ} (hi : i < A.length) (hj : j < A.length)
    (hij : i ≠ j) (hk : k < C.length) : [C[k], A[i], A[j]].Nodup := by
  have hAB_C := List.nodup_append.mp hnd
  have hA_B := List.nodup_append.mp hAB_C.1
  have h1 : C[k] ≠ A[i] := fun h => hAB_C.2.2 A[i] (List.mem_append_left _ (List.getElem_mem hi))
    C[k] (List.getElem_mem hk) h.symm
  have h2 : C[k] ≠ A[j] := fun h => hAB_C.2.2 A[j] (List.mem_append_left _ (List.getElem_mem hj))
    C[k] (List.getElem_mem hk) h.symm
  have h3 : A[i] ≠ A[j] := fun h => hij ((List.Nodup.getElem_inj_iff hA_B.1).mp h)
  simp [h1, h2, h3]

private theorem nodup_down_triple {α : Type*} {X P S : List α}
    (hnd : (X ++ P ++ S).Nodup) {i : ℕ} (h1 : 2 * i + 2 < X.length) (h2 : 2 * i + 2 < P.length) :
    [P[2 * i + 2], (P[2 * i + 1]'(by omega)), X[2 * i + 2]].Nodup := by
  have hXP_S := List.nodup_append.mp hnd
  have hX_P := List.nodup_append.mp hXP_S.1
  have ha : P[2 * i + 2] ≠ (P[2 * i + 1]'(by omega)) := fun h => by
    have := (List.Nodup.getElem_inj_iff hX_P.2.1).mp h; omega
  have hb : P[2 * i + 2] ≠ X[2 * i + 2] := fun h =>
    hX_P.2.2 X[2 * i + 2] (List.getElem_mem h1) P[2 * i + 2] (List.getElem_mem h2) h.symm
  have hc : (P[2 * i + 1]'(by omega)) ≠ X[2 * i + 2] := fun h =>
    hX_P.2.2 X[2 * i + 2] (List.getElem_mem h1) (P[2 * i + 1]'(by omega))
      (List.getElem_mem (by omega)) h.symm
  simp [ha, hb, hc]

private theorem nodup_head_pair {α : Type*} {X P S : List α}
    (hnd : (X ++ P ++ S).Nodup) (hX : 0 < X.length) (hP : 0 < P.length) :
    X[0] ≠ P[0] := by
  have hX_P := List.nodup_append.mp (List.nodup_append.mp hnd).1
  exact hX_P.2.2 X[0] (List.getElem_mem hX) P[0] (List.getElem_mem hP)

private theorem nodup_prefix_rec {α : Type*} {X P S : List α}
    (hnd : (X ++ P ++ S).Nodup) (hP : P.length = X.length) :
    let h := X.length / 2
    let Z := S.take h
    let S' := S.drop h
    let P_odd := (List.finRange h).map fun i => (P[2 * i.val + 1]'(by omega))
    (Z ++ P_odd ++ S').Nodup := by
  intro h Z S' P_odd
  have hXP_S := List.nodup_append.mp hnd
  have hX_P := List.nodup_append.mp hXP_S.1
  have hZS' : (Z ++ S').Nodup := by
    have : Z ++ S' = S := List.take_append_drop h S
    rw [this]; exact hXP_S.2.1
  have hZS'_p := List.nodup_append.mp hZS'
  have hPodd_nd : P_odd.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange h)]
    intro i _ j _ hij
    have heq := (List.Nodup.getElem_inj_iff hX_P.2.1).mp hij
    exact Fin.ext (by omega)
  have hPodd_sub : ∀ w ∈ P_odd, w ∈ P := by
    intro w hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact List.getElem_mem _
  have hZ_sub : ∀ w ∈ Z, w ∈ S := fun _ hw => List.mem_of_mem_take hw
  have hS'_sub : ∀ w ∈ S', w ∈ S := fun _ hw => List.mem_of_mem_drop hw
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hZS'_p.1, hPodd_nd, fun a ha b hb heq => ?_⟩, hZS'_p.2.1, fun a ha b hb heq => ?_⟩
  · exact hXP_S.2.2 b (List.mem_append_right _ (hPodd_sub b hb)) a (hZ_sub a ha) heq.symm
  · rcases List.mem_append.mp ha with haZ | haP
    · exact hZS'_p.2.2 a haZ b hb heq
    · exact hXP_S.2.2 a (List.mem_append_right _ (hPodd_sub a haP)) b (hS'_sub b hb) heq

/-- Up-sweep layer: `CCX(X[2i], X[2i+1]; S[i])` for `0 ≤ i < X.length / 2` in parallel. -/
private noncomputable def prefixUpSweep {N : ℕ}
    (X P S : List (Fin N)) (hnd : (X ++ P ++ S).Nodup) (hS : X.length ≤ S.length) : Circuit N :=
  ((List.finRange (X.length / 2)).map fun i =>
    ccxCircuit (X[2 * i.val]'(by omega)) (X[2 * i.val + 1]'(by omega)) (S[i.val]'(by omega))
      (nodup_triple_from_append hnd (by omega) (by omega) (by omega) (by omega))).flatten

/-- Down-sweep layer: `CNOT(X[0] → P[0])` and `CCX(P[2i+1], X[2i+2]; P[2i+2])` in parallel. -/
private noncomputable def prefixDownSweep {N : ℕ}
    (X P S : List (Fin N)) (hnd : (X ++ P ++ S).Nodup)
    (hX : 2 ≤ X.length) (hP : P.length = X.length) : Circuit N :=
  [cnotGate (X[0]'(by omega)) (P[0]'(by omega)) (nodup_head_pair hnd (by omega) (by omega))] ++
  ((List.finRange ((X.length - 1) / 2)).map fun i =>
    ccxCircuit (P[2 * i.val + 1]'(by omega)) (X[2 * i.val + 2]'(by omega))
      (P[2 * i.val + 2]'(by omega)) (nodup_down_triple hnd (by omega) (by omega))).flatten

/-- Brent–Kung parallel prefix-AND circuit: leaves `X` untouched, and when `P` and `S` start at
`false`, sets `P[k] = (X.take (k + 1)).all x` for all `k < X.length` while restoring `S` to
`false`. -/
noncomputable def prefixAndCircuit {N : ℕ}
    (X P S : List (Fin N)) (hnd : (X ++ P ++ S).Nodup)
    (hP : P.length = X.length) (hS : X.length ≤ S.length) : Circuit N :=
  if h2 : 2 ≤ X.length then
    let h := X.length / 2
    let Z := S.take h
    let S' := S.drop h
    let P_odd := (List.finRange h).map fun i => (P[2 * i.val + 1]'(by omega))
    let up := prefixUpSweep X P S hnd hS
    let mid := prefixAndCircuit Z P_odd S' (nodup_prefix_rec hnd hP)
      (by simp [P_odd, Z]; omega) (by simp [Z, S']; omega)
    let down := prefixDownSweep X P S hnd h2 hP
    up ++ mid ++ down ++ up
  else if h1 : 1 ≤ X.length then
    [cnotGate (X[0]'(by omega)) (P[0]'(by omega)) (nodup_head_pair hnd (by omega) (by omega))]
  else []
termination_by X.length
decreasing_by
  simp only [List.length_take]; omega

private theorem list_sum_le_mul_const {α : Type*} (L : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ L, f a ≤ c) : (L.map f).sum ≤ c * L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    omega

private theorem prefixUpSweep_props {N : ℕ}
    (X P S : List (Fin N)) (hnd : (X ++ P ++ S).Nodup) (hS : X.length ≤ S.length) :
    IsElementary (prefixUpSweep X P S hnd hS) ∧
    (∀ w, CircuitTouches (prefixUpSweep X P S hnd hS) w → w ∈ X ++ S.take (X.length / 2)) ∧
    circuitSize (prefixUpSweep X P S hnd hS) ≤ 90 * (X.length / 2) ∧
    circuitDepth (prefixUpSweep X P S hnd hS) ≤ 90 ∧
    ActsClassically (prefixUpSweep X P S hnd hS) (fun x w =>
      if h : ∃ i : Fin (X.length / 2), (S[i.val]'(by omega)) = w then
        let i := Classical.choose h
        x w ^^ (x (X[2 * i.val]'(by omega)) && x (X[2 * i.val + 1]'(by omega)))
      else x w) := by
  have hXP_S := List.nodup_append.mp hnd
  have hX_P := List.nodup_append.mp hXP_S.1
  have hX_nd : X.Nodup := hX_P.1
  have hS_nd : S.Nodup := hXP_S.2.1
  have hXS_disj : ∀ a ∈ X, ∀ b ∈ S, a ≠ b := fun a ha b hb =>
    hXP_S.2.2 a (List.mem_append_left _ ha) b hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [prefixUpSweep, isElementary_flatten]
    intro C hC; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    exact isElementary_ccxCircuit _ _ _ _
  · intro w hw
    rw [prefixUpSweep, circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    rcases circuitTouches_ccxCircuit _ _ _ _ w hwC with rfl | rfl | rfl
    · refine List.mem_append_right _ ?_
      have hi : i.val < (S.take (X.length / 2)).length := by simp; omega
      simpa [List.getElem_take] using List.getElem_mem hi
    · exact List.mem_append_left _ (List.getElem_mem _)
    · exact List.mem_append_left _ (List.getElem_mem _)
  · rw [prefixUpSweep, circuitSize_flatten, List.map_map]
    simp only [Function.comp_def]
    simpa using list_sum_le_mul_const (List.finRange (X.length / 2))
      (fun i => circuitSize (ccxCircuit (X[2 * i.val]'(by omega)) (X[2 * i.val + 1]'(by omega))
        (S[i.val]'(by omega))
        (nodup_triple_from_append hnd (by omega) (by omega) (by omega) (by omega)))) 90
      (fun i _ => circuitSize_ccxCircuit_le _ _ _ _)
  · rw [prefixUpSweep]
    refine circuitDepth_flatten_le_of_pairwise _ 90 ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {i j} hij => ?_) (List.nodup_finRange _)
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      have hm1 := circuitTouches_ccxCircuit _ _ _ _ w h1
      have hm2 := circuitTouches_ccxCircuit _ _ _ _ w h2
      rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with hEq | hEq | hEq
      · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hS_nd).mp hEq))
      · exact hXS_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq.symm
      · exact hXS_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq.symm
      · exact hXS_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
      · have := (List.Nodup.getElem_inj_iff hX_nd).mp hEq; exact hij (Fin.ext (by omega))
      · have := (List.Nodup.getElem_inj_iff hX_nd).mp hEq; omega
      · exact hXS_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
      · have := (List.Nodup.getElem_inj_iff hX_nd).mp hEq; omega
      · have := (List.Nodup.getElem_inj_iff hX_nd).mp hEq; exact hij (Fin.ext (by omega))
    · intro C hC
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
      exact le_trans (circuitDepth_le_circuitSize _) (circuitSize_ccxCircuit_le _ _ _ _)
  · rw [actsClassically_iff]
    intro x
    let gateFn : Fin (X.length / 2) → Circuit N := fun i =>
      ccxCircuit (X[2 * i.val]'(by omega)) (X[2 * i.val + 1]'(by omega)) (S[i.val]'(by omega))
        (nodup_triple_from_append hnd (by omega) (by omega) (by omega) (by omega))
    suffices hgen : ∀ (is : List (Fin (X.length / 2))), is.Nodup →
        Circuit.eval (is.map gateFn).flatten (ket x) =
          ket (fun w =>
            if h : ∃ i ∈ is, (S[i.val]'(by omega)) = w then
              let i := Classical.choose h
              x w ^^ (x (X[2 * i.val]'(by omega)) && x (X[2 * i.val + 1]'(by omega)))
            else x w) by
      have hfull := hgen (List.finRange (X.length / 2)) (List.nodup_finRange _)
      rw [prefixUpSweep]
      convert hfull using 2
      funext w
      have hiff : (∃ i : Fin (X.length / 2), (S[i.val]'(by omega)) = w) ↔
          (∃ i ∈ List.finRange (X.length / 2), (S[i.val]'(by omega)) = w) := by simp
      by_cases h1 : ∃ i : Fin (X.length / 2), (S[i.val]'(by omega)) = w
      · have h2 := hiff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        have heq : Classical.choose h1 = Classical.choose h2 :=
          Fin.ext ((List.Nodup.getElem_inj_iff hS_nd).mp
            ((Classical.choose_spec h1).trans (Classical.choose_spec h2).2.symm))
        simp only [heq]
      · have h2 : ¬∃ i ∈ List.finRange (X.length / 2), (S[i.val]'(by omega)) = w :=
          fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceDIte]
    intro is hnd_is
    induction is using List.reverseRecOn with
    | nil => simp
    | append_singleton is i ih =>
      have hnd' : is.Nodup := (List.nodup_append.mp hnd_is).1
      have hi_not : i ∉ is := fun hm => (List.nodup_append.mp hnd_is).2.2 i hm i (by simp) rfl
      rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        Circuit.eval_append, ih hnd']
      simp only [gateFn]
      rw [actsClassically_apply (actsClassically_ccxCircuit _ _ _ _)]
      congr 1; funext w
      have hna1 : ¬∃ j ∈ is, (S[j.val]'(by omega)) = (X[2 * i.val]'(by omega)) := fun ⟨j, _, hj⟩ =>
        hXS_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hj.symm
      have hna2 : ¬∃ j ∈ is, (S[j.val]'(by omega)) = (X[2 * i.val + 1]'(by omega)) :=
        fun ⟨j, _, hj⟩ =>
        hXS_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hj.symm
      by_cases hw : w = (S[i.val]'(by omega))
      · subst hw
        have hnot_is : ¬∃ j ∈ is, (S[j.val]'(by omega)) = (S[i.val]'(by omega)) := by
          rintro ⟨j, hj, heq⟩
          have := Fin.ext ((List.Nodup.getElem_inj_iff hS_nd).mp heq)
          exact hi_not (this ▸ hj)
        have hex : ∃ j ∈ is ++ [i], (S[j.val]'(by omega)) = (S[i.val]'(by omega)) :=
          ⟨i, by simp, rfl⟩
        simp only [Function.update_self, hnot_is, hna1, hna2, hex, ↓reduceDIte]
        have heq : Classical.choose hex = i :=
          Fin.ext ((List.Nodup.getElem_inj_iff hS_nd).mp (Classical.choose_spec hex).2)
        simp only [heq]
      · rw [Function.update_of_ne hw]
        have hiff : (∃ j ∈ is, (S[j.val]'(by omega)) = w) ↔
            (∃ j ∈ is ++ [i], (S[j.val]'(by omega)) = w) := by
          constructor
          · rintro ⟨j, hj, h⟩; exact ⟨j, List.mem_append_left _ hj, h⟩
          · rintro ⟨j, hj, h⟩
            rcases List.mem_append.mp hj with h1 | h2
            · exact ⟨j, h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hw
        by_cases h1 : ∃ j ∈ is, (S[j.val]'(by omega)) = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            Fin.ext ((List.Nodup.getElem_inj_iff hS_nd).mp
              ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm))
          simp only [heq]
        · have h2 : ¬∃ j ∈ is ++ [i], (S[j.val]'(by omega)) = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]

private theorem prefixDownSweep_props {N : ℕ}
    (X P S : List (Fin N)) (hnd : (X ++ P ++ S).Nodup)
    (hX : 2 ≤ X.length) (hP : P.length = X.length) :
    IsElementary (prefixDownSweep X P S hnd hX hP) ∧
    (∀ w, CircuitTouches (prefixDownSweep X P S hnd hX hP) w → w ∈ X ++ P) ∧
    circuitSize (prefixDownSweep X P S hnd hX hP) ≤ 1 + 90 * ((X.length - 1) / 2) ∧
    circuitDepth (prefixDownSweep X P S hnd hX hP) ≤ 90 ∧
    ActsClassically (prefixDownSweep X P S hnd hX hP) (fun x w =>
      if w = (P[0]'(by omega)) then x w ^^ x (X[0]'(by omega))
      else if h : ∃ i : Fin ((X.length - 1) / 2), (P[2 * i.val + 2]'(by omega)) = w then
        let i := Classical.choose h
        x w ^^ (x (P[2 * i.val + 1]'(by omega)) && x (X[2 * i.val + 2]'(by omega)))
      else x w) := by
  have hXP_S := List.nodup_append.mp hnd
  have hX_P := List.nodup_append.mp hXP_S.1
  have hX_nd : X.Nodup := hX_P.1
  have hP_nd : P.Nodup := hX_P.2.1
  have hXP_disj : ∀ a ∈ X, ∀ b ∈ P, a ≠ b := hX_P.2.2
  let tailC : Circuit N := ((List.finRange ((X.length - 1) / 2)).map fun i =>
    ccxCircuit (P[2 * i.val + 1]'(by omega)) (X[2 * i.val + 2]'(by omega))
      (P[2 * i.val + 2]'(by omega)) (nodup_down_triple hnd (by omega) (by omega))).flatten
  have htail_touch : ∀ w, CircuitTouches tailC w →
      ∃ i : Fin ((X.length - 1) / 2),
        w = (P[2 * i.val + 2]'(by omega)) ∨ w = (P[2 * i.val + 1]'(by omega)) ∨
        w = (X[2 * i.val + 2]'(by omega)) := by
    intro w hw
    rw [circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    exact ⟨i, circuitTouches_ccxCircuit _ _ _ _ w hwC⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine isElementary_append.mpr ⟨isElementary_cnotGate _ _ _, ?_⟩
    rw [isElementary_flatten]
    intro C hC; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    exact isElementary_ccxCircuit _ _ _ _
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
    · rcases (circuitTouches_cnotGate_iff _ _ _ w).mp h1 with rfl | rfl
      · exact List.mem_append_left _ (List.getElem_mem _)
      · exact List.mem_append_right _ (List.getElem_mem _)
    · obtain ⟨i, hi⟩ := htail_touch w h2
      rcases hi with rfl | rfl | rfl
      · exact List.mem_append_right _ (List.getElem_mem _)
      · exact List.mem_append_right _ (List.getElem_mem _)
      · exact List.mem_append_left _ (List.getElem_mem _)
  · simp only [prefixDownSweep, circuitSize_append, circuitSize_cons, circuitSize_nil,
      circuitSize_flatten, List.map_map, Function.comp_def]
    have hsum := list_sum_le_mul_const (List.finRange ((X.length - 1) / 2))
      (fun i => circuitSize (ccxCircuit (P[2 * i.val + 1]'(by omega)) (X[2 * i.val + 2]'(by omega))
        (P[2 * i.val + 2]'(by omega)) (nodup_down_triple hnd (by omega) (by omega))))
      90 (fun i _ => circuitSize_ccxCircuit_le _ _ _ _)
    simpa using Nat.add_le_add_left hsum 1
  · have hdisj_head : DisjointWires
        [cnotGate (X[0]'(by omega)) (P[0]'(by omega)) (nodup_head_pair hnd (by omega) (by omega))]
        tailC := by
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := htail_touch w h2
      rcases (circuitTouches_cnotGate_iff _ _ _ w).mp h1 with rfl | rfl <;>
        rcases hi with hEq | hEq | hEq
      · exact hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
      · exact hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
      · have := (List.Nodup.getElem_inj_iff hX_nd).mp hEq; omega
      · have := (List.Nodup.getElem_inj_iff hP_nd).mp hEq; omega
      · have := (List.Nodup.getElem_inj_iff hP_nd).mp hEq; omega
      · exact hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq.symm
    have htail_dp : circuitDepth tailC ≤ 90 := by
      refine circuitDepth_flatten_le_of_pairwise _ 90 ?_ ?_
      · rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {i j} hij => ?_) (List.nodup_finRange _)
        rw [disjointWires_iff]
        intro w ⟨h1, h2⟩
        have hm1 := circuitTouches_ccxCircuit _ _ _ _ w h1
        have hm2 := circuitTouches_ccxCircuit _ _ _ _ w h2
        rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with hEq | hEq | hEq
        · have := (List.Nodup.getElem_inj_iff hP_nd).mp hEq; exact hij (Fin.ext (by omega))
        · have := (List.Nodup.getElem_inj_iff hP_nd).mp hEq; omega
        · exact hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq.symm
        · have := (List.Nodup.getElem_inj_iff hP_nd).mp hEq; omega
        · have := (List.Nodup.getElem_inj_iff hP_nd).mp hEq; exact hij (Fin.ext (by omega))
        · exact hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq.symm
        · exact hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
        · exact hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hEq
        · have := (List.Nodup.getElem_inj_iff hX_nd).mp hEq; exact hij (Fin.ext (by omega))
      · intro C hC
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        exact le_trans (circuitDepth_le_circuitSize _) (circuitSize_ccxCircuit_le _ _ _ _)
    refine le_trans (circuitDepth_append_of_disjointWires hdisj_head) (max_le ?_ htail_dp)
    exact le_trans (circuitDepth_singleton_le _) (by omega)
  · rw [actsClassically_iff]
    intro x
    rw [prefixDownSweep, Circuit.eval_append,
      actsClassically_apply (actsClassically_cnotGate _ _ _)]
    set x0 := Function.update x (P[0]'(by omega)) (x (P[0]'(by omega)) ^^ x (X[0]'(by omega)))
    let gateFn : Fin ((X.length - 1) / 2) → Circuit N := fun i =>
      ccxCircuit (P[2 * i.val + 1]'(by omega)) (X[2 * i.val + 2]'(by omega))
        (P[2 * i.val + 2]'(by omega)) (nodup_down_triple hnd (by omega) (by omega))
    suffices hgen : ∀ (is : List (Fin ((X.length - 1) / 2))), is.Nodup →
        Circuit.eval (is.map gateFn).flatten (ket x0) =
          ket (fun w =>
            if h : ∃ i ∈ is, (P[2 * i.val + 2]'(by omega)) = w then
              let i := Classical.choose h
              x0 w ^^ (x0 (P[2 * i.val + 1]'(by omega)) && x0 (X[2 * i.val + 2]'(by omega)))
            else x0 w) by
      have hfull := hgen (List.finRange ((X.length - 1) / 2)) (List.nodup_finRange _)
      convert hfull using 2
      funext w
      by_cases hw0 : w = (P[0]'(by omega))
      · subst hw0
        have hnot : ¬∃ i ∈ List.finRange ((X.length - 1) / 2),
            (P[2 * i.val + 2]'(by omega)) = (P[0]'(by omega)) := by
          rintro ⟨i, _, hi⟩
          have := (List.Nodup.getElem_inj_iff hP_nd).mp hi; omega
        simp only [↓reduceIte, hnot, ↓reduceDIte, x0, Function.update_self]
      · simp only [hw0, ↓reduceIte]
        have hiff : (∃ i : Fin ((X.length - 1) / 2), (P[2 * i.val + 2]'(by omega)) = w) ↔
            (∃ i ∈ List.finRange ((X.length - 1) / 2), (P[2 * i.val + 2]'(by omega)) = w) := by simp
        by_cases h1 : ∃ i : Fin ((X.length - 1) / 2), (P[2 * i.val + 2]'(by omega)) = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            Fin.ext (by
              have := (List.Nodup.getElem_inj_iff hP_nd).mp
                ((Classical.choose_spec h1).trans (Classical.choose_spec h2).2.symm)
              omega)
          simp only [heq]
          have hne1 : (P[2 * (Classical.choose h2).val + 1]'(by omega)) ≠ (P[0]'(by omega)) :=
            fun h => by have := (List.Nodup.getElem_inj_iff hP_nd).mp h; omega
          have hne2 : (X[2 * (Classical.choose h2).val + 2]'(by omega)) ≠ (P[0]'(by omega)) :=
            hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _)
          dsimp only [x0]
          rw [Function.update_of_ne hw0, Function.update_of_ne hne1, Function.update_of_ne hne2]
        · have h2 : ¬∃ i ∈ List.finRange ((X.length - 1) / 2),
              (P[2 * i.val + 2]'(by omega)) = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte, x0, Function.update_of_ne hw0]
    intro is hnd_is
    induction is using List.reverseRecOn with
    | nil => simp
    | append_singleton is i ih =>
      have hnd' : is.Nodup := (List.nodup_append.mp hnd_is).1
      have hi_not : i ∉ is := fun hm => (List.nodup_append.mp hnd_is).2.2 i hm i (by simp) rfl
      rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        Circuit.eval_append, ih hnd']
      simp only [gateFn]
      rw [actsClassically_apply (actsClassically_ccxCircuit _ _ _ _)]
      congr 1; funext w
      have hna1 : ¬∃ j ∈ is, (P[2 * j.val + 2]'(by omega)) = (P[2 * i.val + 1]'(by omega)) := by
        rintro ⟨j, _, hj⟩; have := (List.Nodup.getElem_inj_iff hP_nd).mp hj; omega
      have hna2 : ¬∃ j ∈ is, (P[2 * j.val + 2]'(by omega)) = (X[2 * i.val + 2]'(by omega)) :=
        fun ⟨j, _, hj⟩ => hXP_disj _ (List.getElem_mem _) _ (List.getElem_mem _) hj.symm
      by_cases hw : w = (P[2 * i.val + 2]'(by omega))
      · subst hw
        have hnot_is : ¬∃ j ∈ is, (P[2 * j.val + 2]'(by omega)) =
          (P[2 * i.val + 2]'(by omega)) := by
          rintro ⟨j, hj, heq⟩
          have hjeq := (List.Nodup.getElem_inj_iff hP_nd).mp heq
          exact hi_not ((Fin.ext (by omega) : j = i) ▸ hj)
        have hex : ∃ j ∈ is ++ [i], (P[2 * j.val + 2]'(by omega)) = (P[2 * i.val + 2]'(by omega)) :=
          ⟨i, by simp, rfl⟩
        simp only [Function.update_self, hnot_is, hna1, hna2, hex, ↓reduceDIte]
        have heq : Classical.choose hex = i :=
          Fin.ext (by
            have := (List.Nodup.getElem_inj_iff hP_nd).mp (Classical.choose_spec hex).2; omega)
        simp only [heq]
      · rw [Function.update_of_ne hw]
        have hiff : (∃ j ∈ is, (P[2 * j.val + 2]'(by omega)) = w) ↔
            (∃ j ∈ is ++ [i], (P[2 * j.val + 2]'(by omega)) = w) := by
          constructor
          · rintro ⟨j, hj, h⟩; exact ⟨j, List.mem_append_left _ hj, h⟩
          · rintro ⟨j, hj, h⟩
            rcases List.mem_append.mp hj with h1 | h2
            · exact ⟨j, h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hw
        by_cases h1 : ∃ j ∈ is, (P[2 * j.val + 2]'(by omega)) = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            Fin.ext (by
              have := (List.Nodup.getElem_inj_iff hP_nd).mp
                ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
              omega)
          simp only [heq]
        · have h2 : ¬∃ j ∈ is ++ [i], (P[2 * j.val + 2]'(by omega)) = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]

private theorem nat_clog_half_add_one {r : ℕ} (hr : 2 ≤ r) :
    Nat.clog 2 (r / 2 + 1) + 1 ≤ Nat.clog 2 (r + 1) + 1 := by
  have hle : r / 2 + 1 ≤ r + 1 := by omega
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 hle) 1

private theorem nat_clog_half_lt {r : ℕ} (hr : 2 ≤ r) :
    Nat.clog 2 (r / 2 + 1) + 1 ≤ Nat.clog 2 (r + 1) + 1 := nat_clog_half_add_one hr

private theorem nat_clog_two_div_two {r : ℕ} (hr : 2 ≤ r) :
    Nat.clog 2 (r / 2 + 1) + 1 ≤ Nat.clog 2 (r + 1) + 1 := nat_clog_half_add_one hr

private theorem nat_clog_two_half_step {r : ℕ} (hr : 2 ≤ r) :
    Nat.clog 2 (r / 2) + 1 ≤ Nat.clog 2 r := by
  have h1 : 1 ≤ Nat.clog 2 r := by
    rw [Nat.one_le_iff_ne_zero]; intro h0
    have := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega : Nat.clog 2 r ≤ 0)
    omega
  have hle : Nat.clog 2 (r / 2) ≤ Nat.clog 2 r - 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    have hr_le : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by omega) r
    have hpow : 2 ^ Nat.clog 2 r = 2 * 2 ^ (Nat.clog 2 r - 1) := by
      have : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
      conv_lhs => rw [this]; rw [pow_succ']
    omega
  omega

theorem prefixAndCircuit_props {N : ℕ}
    (X P S : List (Fin N)) (hnd : (X ++ P ++ S).Nodup)
    (hP : P.length = X.length) (hS : X.length ≤ S.length) :
    IsElementary (prefixAndCircuit X P S hnd hP hS) ∧
    (∀ w, CircuitTouches (prefixAndCircuit X P S hnd hP hS) w → w ∈ X ++ P ++ S) ∧
    circuitSize (prefixAndCircuit X P S hnd hP hS) ≤ 360 * X.length ∧
    circuitDepth (prefixAndCircuit X P S hnd hP hS) ≤ 270 * (Nat.clog 2 X.length + 1) ∧
    ∃ f : (Fin N → Bool) → (Fin N → Bool),
      ActsClassically (prefixAndCircuit X P S hnd hP hS) f ∧
      (∀ x w, w ∉ P ++ S → f x w = x w) ∧
      (∀ x, (∀ w ∈ P ++ S, x w = false) →
        (∀ k : Fin X.length, f x (P[k.val]'(by omega)) = (X.take (k.val + 1)).all x) ∧
        (∀ w ∈ S, f x w = false)) := by
  suffices hmain : ∀ (r : ℕ) (X P S : List (Fin N)) (hnd : (X ++ P ++ S).Nodup)
      (hP : P.length = X.length) (hS : X.length ≤ S.length), X.length = r →
      IsElementary (prefixAndCircuit X P S hnd hP hS) ∧
      (∀ w, CircuitTouches (prefixAndCircuit X P S hnd hP hS) w → w ∈ X ++ P ++ S) ∧
      circuitSize (prefixAndCircuit X P S hnd hP hS) ≤ 360 * X.length ∧
      circuitDepth (prefixAndCircuit X P S hnd hP hS) ≤ 270 * (Nat.clog 2 X.length + 1) ∧
      ∃ f : (Fin N → Bool) → (Fin N → Bool),
        ActsClassically (prefixAndCircuit X P S hnd hP hS) f ∧
        (∀ x w, w ∉ P ++ S → f x w = x w) ∧
        (∀ x, (∀ w ∈ P ++ S, x w = false) →
          (∀ k : Fin X.length, f x (P[k.val]'(by omega)) = (X.take (k.val + 1)).all x) ∧
          (∀ w ∈ S, f x w = false)) from hmain X.length X P S hnd hP hS rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro X P S hnd hP hS hn
    subst hn
    by_cases h2 : 2 ≤ X.length
    · set h := X.length / 2
      set Z := S.take h
      set S' := S.drop h
      set P_odd := (List.finRange h).map fun i => (P[2 * i.val + 1]'(by omega))
      have hnd_rec := nodup_prefix_rec hnd hP
      have hZ_len : Z.length = h := by simp [Z]; omega
      have hPodd_len : P_odd.length = Z.length := by simp [P_odd, hZ_len]
      have hS'_len : Z.length ≤ S'.length := by simp [S', hZ_len]; omega
      have hup := prefixUpSweep_props X P S hnd hS
      have hmid := ih Z.length (by omega) Z P_odd S' hnd_rec hPodd_len hS'_len rfl
      have hdown := prefixDownSweep_props X P S hnd h2 hP
      have hunf : prefixAndCircuit X P S hnd hP hS =
          prefixUpSweep X P S hnd hS ++
            prefixAndCircuit Z P_odd S' hnd_rec hPodd_len hS'_len ++
            prefixDownSweep X P S hnd h2 hP ++
            prefixUpSweep X P S hnd hS := by
        rw [prefixAndCircuit]; simp only [h2, ↓reduceDIte]; rfl
      have hXP_S := List.nodup_append.mp hnd
      have hX_P := List.nodup_append.mp hXP_S.1
      have hP_nd : P.Nodup := hX_P.2.1
      have hS_nd : S.Nodup := hXP_S.2.1
      have hZ_sub : ∀ w ∈ Z, w ∈ S := fun _ hw => List.mem_of_mem_take hw
      have hS'_sub : ∀ w ∈ S', w ∈ S := fun _ hw => List.mem_of_mem_drop hw
      have hPodd_sub : ∀ w ∈ P_odd, w ∈ P := fun w hw => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact List.getElem_mem _
      have hZS'_disj : ∀ w ∈ Z, w ∉ S' := fun w hwZ hwS' => by
        have hZS' : (Z ++ S').Nodup := by
          have : Z ++ S' = S := List.take_append_drop h S
          rw [this]; exact hS_nd
        exact (List.nodup_append.mp hZS').2.2 w hwZ w hwS' rfl
      rw [hunf]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
          ⟨hup.1, hmid.1⟩, hdown.1⟩, hup.1⟩
      · intro w hw
        rcases (circuitTouches_append _ _ w).mp hw with h13 | h4
        · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
          · rcases (circuitTouches_append _ _ w).mp h12 with h1' | h2'
            · rcases List.mem_append.mp (hup.2.1 w h1') with hX | hZ
              · exact List.mem_append_left _ (List.mem_append_left _ hX)
              · exact List.mem_append_right _ (hZ_sub w hZ)
            · rcases List.mem_append.mp (hmid.2.1 w h2') with hZP | hS'w
              · rcases List.mem_append.mp hZP with hZw | hPw
                · exact List.mem_append_right _ (hZ_sub w hZw)
                · exact List.mem_append_left _ (List.mem_append_right _ (hPodd_sub w hPw))
              · exact List.mem_append_right _ (hS'_sub w hS'w)
          · exact List.mem_append_left _ (hdown.2.1 w h3)
        · rcases List.mem_append.mp (hup.2.1 w h4) with hX | hZ
          · exact List.mem_append_left _ (List.mem_append_left _ hX)
          · exact List.mem_append_right _ (hZ_sub w hZ)
      · simp only [circuitSize_append]
        have := hup.2.2.1; have := hmid.2.2.1; have := hdown.2.2.1
        omega
      · have hd1 := circuitDepth_append_le
          (prefixUpSweep X P S hnd hS ++
            prefixAndCircuit Z P_odd S' hnd_rec hPodd_len hS'_len ++
            prefixDownSweep X P S hnd h2 hP) (prefixUpSweep X P S hnd hS)
        have hd2 := circuitDepth_append_le
          (prefixUpSweep X P S hnd hS ++
            prefixAndCircuit Z P_odd S' hnd_rec hPodd_len hS'_len)
          (prefixDownSweep X P S hnd h2 hP)
        have hd3 := circuitDepth_append_le (prefixUpSweep X P S hnd hS)
          (prefixAndCircuit Z P_odd S' hnd_rec hPodd_len hS'_len)
        have hclog := nat_clog_two_half_step h2
        have hup_dp := hup.2.2.2.1
        have hmid_dp := hmid.2.2.2.1
        have hdown_dp := hdown.2.2.2.1
        rw [hZ_len] at hmid_dp
        dsimp only [h] at hmid_dp
        omega
      · obtain ⟨fMid, hfMid_cl, hfMid_out, hfMid_val⟩ := hmid.2.2.2.2
        let fUp : (Fin N → Bool) → (Fin N → Bool) := fun x w =>
          if h' : ∃ i : Fin h, (S[i.val]'(by omega)) = w then
            let i := Classical.choose h'
            x w ^^ (x (X[2 * i.val]'(by omega)) && x (X[2 * i.val + 1]'(by omega)))
          else x w
        let fDown : (Fin N → Bool) → (Fin N → Bool) := fun x w =>
          if w = (P[0]'(by omega)) then x w ^^ x (X[0]'(by omega))
          else if h' : ∃ i : Fin ((X.length - 1) / 2), (P[2 * i.val + 2]'(by omega)) = w then
            let i := Classical.choose h'
            x w ^^ (x (P[2 * i.val + 1]'(by omega)) && x (X[2 * i.val + 2]'(by omega)))
          else x w
        let f := fun x => fUp (fDown (fMid (fUp x)))
        refine ⟨f, ?_, ?_, ?_⟩
        · exact actsClassically_append (actsClassically_append
            (actsClassically_append hup.2.2.2.2 hfMid_cl) hdown.2.2.2.2) hup.2.2.2.2
        · intro x w hw
          have hwP : w ∉ P := fun h' => hw (List.mem_append_left _ h')
          have hwS : w ∉ S := fun h' => hw (List.mem_append_right _ h')
          have hwPS : w ∉ P_odd ++ S' := by
            intro hm; rcases List.mem_append.mp hm with h1 | h2
            · exact hwP (hPodd_sub w h1)
            · exact hwS (hS'_sub w h2)
          have hnotS : ¬∃ i : Fin h, (S[i.val]'(by omega)) = w := fun ⟨i, hi⟩ =>
            hwS (hi ▸ List.getElem_mem _)
          have hnotP0 : w ≠ (P[0]'(by omega)) := fun h' => hwP (h' ▸ List.getElem_mem _)
          have hnotPe : ¬∃ i : Fin ((X.length - 1) / 2), (P[2 * i.val + 2]'(by omega)) = w :=
            fun ⟨i, hi⟩ => hwP (hi ▸ List.getElem_mem _)
          dsimp only [f]
          have h1 : fUp (fDown (fMid (fUp x))) w = fDown (fMid (fUp x)) w := by
            simp [fUp, hnotS]
          have h2' : fDown (fMid (fUp x)) w = fMid (fUp x) w := by
            simp [fDown, hnotP0, hnotPe]
          have h3 : fMid (fUp x) w = fUp x w := hfMid_out _ w hwPS
          have h4 : fUp x w = x w := by simp [fUp, hnotS]
          rw [h1, h2', h3, h4]
        · intro x hPS0
          set x1 := fUp x
          set x2 := fMid x1
          set x3 := fDown x2
          set x4 := fUp x3
          have hx1_X : ∀ i : Fin X.length, x1 X[i.val] = x X[i.val] := fun i => by
            dsimp only [x1, fUp]
            have hnot : ¬∃ j : Fin h, (S[j.val]'(by omega)) = X[i.val] := fun ⟨j, hj⟩ =>
              hXP_S.2.2 X[i.val] (List.mem_append_left _ (List.getElem_mem _))
                S[j.val] (List.getElem_mem _) hj.symm
            simp [hnot]
          have hx1_P : ∀ w ∈ P, x1 w = false := fun w hw => by
            dsimp only [x1, fUp]
            have hnot : ¬∃ j : Fin h, (S[j.val]'(by omega)) = w := fun ⟨j, hj⟩ =>
              hXP_S.2.2 w (List.mem_append_right _ hw) S[j.val] (List.getElem_mem _) hj.symm
            simp [hnot, hPS0 w (List.mem_append_left _ hw)]
          have hx1_S' : ∀ w ∈ S', x1 w = false := fun w hw => by
            dsimp only [x1, fUp]
            have hnot : ¬∃ j : Fin h, (S[j.val]'(by omega)) = w := by
              rintro ⟨j, hj⟩
              have hjZ : (S[j.val]'(by omega)) ∈ Z := by
                have hj' : j.val < Z.length := by omega
                simpa [Z, List.getElem_take] using List.getElem_mem hj'
              exact hZS'_disj w (hj ▸ hjZ) hw
            simp [hnot, hPS0 w (List.mem_append_right _ (hS'_sub w hw))]
          have hx1_Z : ∀ i : Fin h, x1 (S[i.val]'(by omega)) =
              (x (X[2 * i.val]'(by omega)) && x (X[2 * i.val + 1]'(by omega))) := fun i => by
            dsimp only [x1, fUp]
            have hex : ∃ j : Fin h, (S[j.val]'(by omega)) = (S[i.val]'(by omega)) := ⟨i, rfl⟩
            have hch : Classical.choose hex = i :=
              Fin.ext ((List.Nodup.getElem_inj_iff hS_nd).mp (Classical.choose_spec hex))
            simp only [hex, ↓reduceDIte, hch, hPS0 _ (List.mem_append_right _ (List.getElem_mem _)),
              Bool.false_xor]
          have hx1_PS'_zero : ∀ w ∈ P_odd ++ S', x1 w = false := fun w hw => by
            rcases List.mem_append.mp hw with h1 | h2
            · exact hx1_P w (hPodd_sub w h1)
            · exact hx1_S' w h2
          have hmid_res := hfMid_val x1 hx1_PS'_zero
          have hx2_X : ∀ i : Fin X.length, x2 X[i.val] = x X[i.val] := fun i => by
            have hnot : X[i.val] ∉ P_odd ++ S' := by
              intro hm; rcases List.mem_append.mp hm with h1 | h2
              · exact hX_P.2.2 X[i.val] (List.getElem_mem _) _ (hPodd_sub _ h1) rfl
              · exact hXP_S.2.2 X[i.val] (List.mem_append_left _ (List.getElem_mem _))
                  _ (hS'_sub _ h2) rfl
            dsimp only [x2]; rw [hfMid_out x1 _ hnot, hx1_X i]
          have hx2_Z : ∀ i : Fin h, x2 (S[i.val]'(by omega)) = x1 (S[i.val]'(by omega)) :=
            fun i => by
            have hnot : (S[i.val]'(by omega)) ∉ P_odd ++ S' := by
              intro hm; rcases List.mem_append.mp hm with h1 | h2
              · exact hXP_S.2.2 _ (List.mem_append_right _ (hPodd_sub _ h1))
                  _ (List.getElem_mem _) rfl
              · have hjZ : (S[i.val]'(by omega)) ∈ Z := by
                  have : i.val < Z.length := by omega
                  simpa [Z, List.getElem_take] using List.getElem_mem this
                exact hZS'_disj _ hjZ h2
            dsimp only [x2]; rw [hfMid_out x1 _ hnot]
          have hx2_Podd : ∀ i : Fin h,
              x2 (P[2 * i.val + 1]'(by omega)) = (X.take (2 * i.val + 2)).all x := fun i => by
            have hget := hmid_res.1 ⟨i.val, by omega⟩
            have hPget : P_odd[i.val]'(by simp [P_odd]) = (P[2 * i.val + 1]'(by omega)) := by
              simp [P_odd]
            rw [hPget] at hget
            dsimp only [x2]
            rw [hget]
            -- `(Z.take (i + 1)).all x1 = (X.take (2*i + 2)).all x`
            have hpair_all : ∀ m : ℕ, m ≤ h →
                (Z.take m).all x1 = (X.take (2 * m)).all x := by
              intro m
              induction m with
              | zero => intro _; simp
              | succ m ihm =>
                intro hm
                have hmZ : m < Z.length := by omega
                have h2m1 : 2 * m < X.length := by omega
                have h2m2 : 2 * m + 1 < X.length := by omega
                rw [List.take_succ_eq_append_getElem hmZ, List.all_append, List.all_cons,
                  List.all_nil, Bool.and_true, ihm (by omega)]
                have h2ms : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
                rw [h2ms, List.take_succ_eq_append_getElem h2m2,
                  List.take_succ_eq_append_getElem h2m1, List.all_append, List.all_append,
                  List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_true,
                  Bool.and_assoc]
                congr 1
                have hZg : Z[m]'hmZ = (S[m]'(by omega)) := by simp [Z]
                rw [hZg, hx1_Z ⟨m, by omega⟩]
            exact hpair_all (i.val + 1) (by omega)
          have hx2_Peven : ∀ k : ℕ, (hk : 2 * k < X.length) → x2 (P[2 * k]'(by omega)) = false := by
            intro k hk
            have hnot : (P[2 * k]'(by omega)) ∉ P_odd ++ S' := by
              intro hm; rcases List.mem_append.mp hm with h1 | h2
              · obtain ⟨j, _, hj⟩ := List.mem_map.mp h1
                have := (List.Nodup.getElem_inj_iff hP_nd).mp hj; omega
              · exact hXP_S.2.2 _ (List.mem_append_right _ (List.getElem_mem _))
                  _ (hS'_sub _ h2) rfl
            dsimp only [x2]; rw [hfMid_out x1 _ hnot, hx1_P _ (List.getElem_mem _)]
          have hx3_X : ∀ i : Fin X.length, x3 X[i.val] = x X[i.val] := fun i => by
            dsimp only [x3, fDown]
            have h0 : X[i.val] ≠ (P[0]'(by omega)) :=
              hX_P.2.2 _ (List.getElem_mem _) _ (List.getElem_mem _)
            have he : ¬∃ j : Fin ((X.length - 1) / 2), (P[2 * j.val + 2]'(by omega)) = X[i.val] :=
              fun ⟨j, hj⟩ => hX_P.2.2 _ (List.getElem_mem _) _ (List.getElem_mem _) hj.symm
            simp [h0, he, hx2_X i]
          have hx3_P : ∀ k : Fin X.length,
              x3 (P[k.val]'(by omega)) = (X.take (k.val + 1)).all x := fun k => by
            by_cases hk0 : k.val = 0
            · have hk_eq : (P[k.val]'(by omega)) = (P[0]'(by omega)) := by simp [hk0]
              rw [hk_eq]
              dsimp only [x3, fDown]
              simp only [↓reduceIte, hx2_Peven 0 (by omega), Bool.false_xor, hx2_X ⟨0, by omega⟩]
              rw [hk0, List.take_succ_eq_append_getElem (by omega : 0 < X.length)]
              simp
            · by_cases hodd : k.val % 2 = 1
              · have hne0 : (P[k.val]'(by omega)) ≠ (P[0]'(by omega)) := fun h' => by
                  have := (List.Nodup.getElem_inj_iff hP_nd).mp h'; omega
                have hnee : ¬∃ j : Fin ((X.length - 1) / 2),
                    (P[2 * j.val + 2]'(by omega)) = (P[k.val]'(by omega)) := by
                  rintro ⟨j, hj⟩; have := (List.Nodup.getElem_inj_iff hP_nd).mp hj; omega
                dsimp only [x3, fDown]
                simp only [hne0, ↓reduceIte, hnee, ↓reduceDIte]
                have hk_rw : k.val = 2 * (k.val / 2) + 1 := by omega
                have hP_rw : (P[k.val]'(by omega)) = (P[2 * (k.val / 2) + 1]'(by omega)) := by
                  congr 1
                rw [hP_rw, hx2_Podd ⟨k.val / 2, by omega⟩]
                have hk_eq2 : 2 * (k.val / 2) + 2 = k.val + 1 := by omega
                rw [hk_eq2]
              · have hne0 : (P[k.val]'(by omega)) ≠ (P[0]'(by omega)) := fun h' => by
                  have := (List.Nodup.getElem_inj_iff hP_nd).mp h'; omega
                have hi_lt : (k.val - 2) / 2 < (X.length - 1) / 2 := by omega
                have hk_rw : 2 * ((k.val - 2) / 2) + 2 = k.val := by omega
                have hex : ∃ j : Fin ((X.length - 1) / 2),
                    (P[2 * j.val + 2]'(by omega)) = (P[k.val]'(by omega)) :=
                  ⟨⟨(k.val - 2) / 2, hi_lt⟩, by congr 1⟩
                have hch : (Classical.choose hex).val = (k.val - 2) / 2 := by
                  have := (List.Nodup.getElem_inj_iff hP_nd).mp (Classical.choose_spec hex)
                  omega
                dsimp only [x3, fDown]
                simp only [hne0, ↓reduceIte, hex, ↓reduceDIte]
                have h2_0 : x2 (P[k.val]'(by omega)) = false := by
                  have hrw : (P[k.val]'(by omega)) = (P[2 * (k.val / 2)]'(by omega)) := by
                    congr 1; omega
                  rw [hrw]; exact hx2_Peven (k.val / 2) (by omega)
                rw [h2_0, Bool.false_xor]
                have hidx1 : 2 * (Classical.choose hex).val + 1 = 2 * ((k.val - 2) / 2) + 1 := by
                  omega
                have hidx2 : 2 * (Classical.choose hex).val + 2 = k.val := by omega
                have hP1 : (P[2 * (Classical.choose hex).val + 1]'(by omega)) =
                    (P[2 * ((k.val - 2) / 2) + 1]'(by omega)) := by congr 1
                have hX2 : (X[2 * (Classical.choose hex).val + 2]'(by omega)) = X[k.val] := by
                  congr 1
                rw [hP1, hX2, hx2_Podd ⟨(k.val - 2) / 2, by omega⟩, hx2_X k]
                have htake : 2 * ((k.val - 2) / 2) + 2 = k.val := by omega
                rw [htake, List.take_succ_eq_append_getElem k.isLt, List.all_append]
                simp
          refine ⟨fun k => ?_, fun w hw => ?_⟩
          · dsimp only [f, x4, fUp]
            have hnot : ¬∃ i : Fin h, (S[i.val]'(by omega)) = (P[k.val]'(by omega)) :=
              fun ⟨i, hi⟩ =>
              hXP_S.2.2 _ (List.mem_append_right _ (List.getElem_mem _))
                _ (List.getElem_mem _) hi.symm
            simp only [hnot, ↓reduceDIte]
            exact hx3_P k
          · have hnot_down : x3 w = x2 w := by
              dsimp only [x3, fDown]
              have h0 : w ≠ (P[0]'(by omega)) := fun h' =>
                hXP_S.2.2 _ (List.mem_append_right _ (List.getElem_mem _)) w hw h'.symm
              have he : ¬∃ j : Fin ((X.length - 1) / 2), (P[2 * j.val + 2]'(by omega)) = w :=
                fun ⟨j, hj⟩ =>
                  hXP_S.2.2 _ (List.mem_append_right _ (List.getElem_mem _)) w hw hj
              simp [h0, he]
            by_cases hwZ : ∃ i : Fin h, (S[i.val]'(by omega)) = w
            · obtain ⟨i, rfl⟩ := hwZ
              change fUp x3 (S[i.val]'(by omega)) = false
              dsimp only [fUp]
              have hex : ∃ j : Fin h, (S[j.val]'(by omega)) = (S[i.val]'(by omega)) := ⟨i, rfl⟩
              have hch : Classical.choose hex = i :=
                Fin.ext ((List.Nodup.getElem_inj_iff hS_nd).mp (Classical.choose_spec hex))
              simp only [hex, ↓reduceDIte, hch]
              rw [hnot_down, hx2_Z i, hx1_Z i, hx3_X ⟨2 * i.val, by omega⟩,
                hx3_X ⟨2 * i.val + 1, by omega⟩, Bool.xor_self]
            · change fUp x3 w = false
              dsimp only [fUp]
              simp only [hwZ, ↓reduceDIte]
              rw [hnot_down]
              have hwS' : w ∈ S' := by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                have hih : h ≤ i := by
                  by_contra hlt
                  exact hwZ ⟨⟨i, by omega⟩, rfl⟩
                have hi' : i - h < S'.length := by simp [S']; omega
                have := List.getElem_mem hi'
                simp only [S', List.getElem_drop] at this
                have hadd : h + (i - h) = i := by omega
                simpa [hadd] using this
              exact hmid_res.2 w hwS'
    · by_cases h1 : 1 ≤ X.length
      · have hX1 : X.length = 1 := by omega
        have hunf : prefixAndCircuit X P S hnd hP hS =
            [cnotGate (X[0]'(by omega)) (P[0]'(by omega))
              (nodup_head_pair hnd (by omega) (by omega))] := by
          rw [prefixAndCircuit]; simp only [h2, h1, ↓reduceDIte]
        rw [hunf]
        refine ⟨isElementary_cnotGate _ _ _, ?_, by simp; omega,
          le_trans (circuitDepth_singleton_le _) (by omega), ?_⟩
        · intro w hw
          rcases (circuitTouches_cnotGate_iff _ _ _ w).mp hw with rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _))
          · exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _))
        · refine ⟨fun x => Function.update x (P[0]'(by omega))
              (x (P[0]'(by omega)) ^^ x (X[0]'(by omega))),
            actsClassically_cnotGate _ _ _, ?_, ?_⟩
          · intro x w hw
            have hne : w ≠ (P[0]'(by omega)) := fun h' =>
              hw (List.mem_append_left _ (h' ▸ List.getElem_mem _))
            exact Function.update_of_ne hne _ _
          · intro x hPS0
            refine ⟨fun k => ?_, fun w hw => ?_⟩
            · have hk0 : k.val = 0 := by omega
              have hP0 : (P[k.val]'(by omega)) = (P[0]'(by omega)) := by congr 1
              dsimp only
              rw [hP0, Function.update_self, hPS0 _ (List.mem_append_left _ (List.getElem_mem _)),
                Bool.false_xor, hk0, List.take_succ_eq_append_getElem (by omega : 0 < X.length)]
              simp
            · have hne : w ≠ (P[0]'(by omega)) := fun h' =>
                (List.nodup_append.mp hnd).2.2 _ (List.mem_append_right _ (List.getElem_mem _))
                  w hw h'.symm
              dsimp only
              rw [Function.update_of_ne hne, hPS0 w (List.mem_append_right _ hw)]
      · have hX0 : X.length = 0 := by omega
        have hunf : prefixAndCircuit X P S hnd hP hS = [] := by
          rw [prefixAndCircuit]; simp only [h2, h1, ↓reduceDIte]
        rw [hunf]
        refine ⟨isElementary_nil, by simp, by simp, by simp, id, actsClassically_nil,
          fun _ _ _ => rfl, fun x hPS0 => ⟨fun k => by have := k.isLt; omega,
            fun w hw => hPS0 w (List.mem_append_right _ hw)⟩⟩

end Papers.arxiv_2506_16964
