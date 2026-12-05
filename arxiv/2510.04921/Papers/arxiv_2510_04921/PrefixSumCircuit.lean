module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_04921.PrefixSumDouble
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Prefix Sum Circuits for All `n` in Commutative Depth 16 (Even) / 17 (Odd)

This module formalizes Theorem 1 (`thm:prefix-sum`), Section 3.3 (`fig:P-final-step`), and
Appendix B (`fig:detail-left`) of `arXiv:2510.04921`.

## Main definitions

* `Papers.arxiv_2510_04921.fanoutLayer`: single commuting CNOT fanout layer.
* `Papers.arxiv_2510_04921.prefixSumTwoOddCircuit`: depth-16 circuit for `n = 2m` (`m` odd).
* `Papers.arxiv_2510_04921.prefixSumFourMulCircuit`: depth-16 circuit for `n = 4k` (`k ≥ 1`).

## Main results

* `Papers.arxiv_2510_04921.thm_prefix_sum_even`: depth 16 and size `Θ(n log n)` for all even `n`.
* `Papers.arxiv_2510_04921.thm_prefix_sum_odd`: depth 17 and size `Θ(n log n)` for all odd `n`.
* `Papers.arxiv_2510_04921.thm_prefix_sum`: Theorem 1 (`thm:prefix-sum`) for all `n ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Section 3.3 & Appendix B: Fanout layer, even `n` (depth 16), odd `n` (depth 17) -/

/-- Two unitaries in `unitaryGroup (Fin n → Bool) ℂ` are equal iff they agree on every basis
state `ket x`. -/
private theorem unitary_eq_of_eval_ket {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (h : ∀ x : Fin n → Bool, unitaryEquiv U (ket x) = unitaryEquiv V (ket x)) : U = V := by
  apply Subtype.ext
  ext y x
  have hxy := congrArg (fun ψ : Qubits n => ψ.ofLp y) (h x)
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hxy

/-- Single commuting CNOT fanout layer from control `c` to a list of distinct targets `targets`
(none equal to `c`). -/
noncomputable def fanoutLayer {n : ℕ} (c : Fin n) (targets : List (Fin n))
    (hc : ∀ t ∈ targets, c ≠ t) : Circuit n :=
  targets.attach.map fun t => cnotPlaced c t.1 (hc t.1 t.2)

theorem length_fanoutLayer {n : ℕ} (c : Fin n) (targets : List (Fin n))
    (hc : ∀ t ∈ targets, c ≠ t) :
    (fanoutLayer c targets hc).length = targets.length := by
  simp [fanoutLayer]

theorem isCommutingLayer_fanoutLayer {n : ℕ} (c : Fin n) (targets : List (Fin n))
    (hc : ∀ t ∈ targets, c ≠ t) :
    IsCommutingLayer cnotGateSet (fanoutLayer c targets hc) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨t, _, rfl⟩
    exact cnotPlaced_mem_cnotGateSet _ _ _
  · intro g₁ hg₁ g₂ hg₂
    rcases List.mem_map.mp hg₁ with ⟨t₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨t₂, _, rfl⟩
    exact cnotPlaced_commute_of_disjoint_ctrl_targ _ _ (hc t₂.1 t₂.2) (hc t₁.1 t₁.2).symm

theorem fanoutLayer_eval_ket {n : ℕ} (c : Fin n) (targets : List (Fin n))
    (hc : ∀ t ∈ targets, c ≠ t) (hnd : targets.Nodup) (x : Fin n → Bool) :
    unitaryEquiv (fanoutLayer c targets hc).matrix (ket x) =
      ket (fun i => if i ∈ targets then (x i ^^ x c) else x i) := by
  induction targets generalizing x with
  | nil =>
    simp [fanoutLayer]
  | cons t ts ih =>
    rcases List.nodup_cons.mp hnd with ⟨ht_not, hts⟩
    have hc_t : c ≠ t := hc t (by simp)
    have hc_ts : ∀ u ∈ ts, c ≠ u := fun u hu => hc u (by simp [hu])
    have hcons : fanoutLayer c (t :: ts) hc =
        cnotPlaced c t hc_t :: fanoutLayer c ts hc_ts := by
      simp [fanoutLayer, List.attach_cons]
    rw [hcons, Circuit.matrix_cons, unitaryEquiv_mul, cnotPlaced_eq_linearPerm_transvection,
      linearPermUnitary_eval_ket, applyBinMat_transvectionGL, ih hc_ts hts]
    congr 1
    funext i
    by_cases hit : i = t
    · subst hit
      simp [ht_not]
    · by_cases hits : i ∈ ts
      · simp [hit, hits, Function.update_of_ne hc_t]
      · simp [hit, hits]

/-- Evaluation of `place e (linearPermUnitary M)` on a basis state `ket x`. -/
private theorem place_linearPermUnitary_eval_ket {k n : ℕ} (e : Fin k ↪ Fin n)
    (M : GL (Fin k) (ZMod 2)) (x : Fin n → Bool) :
    unitaryEquiv (place e (linearPermUnitary M)) (ket x) =
      ket (fun j =>
        if h : ∃ i : Fin k, e i = j then
          applyBinMat M.val (x ∘ e) h.choose
        else x j) := by
  let y0 : Fin n → Bool := fun j =>
    if h : ∃ i : Fin k, e i = j then
      applyBinMat M.val (x ∘ e) h.choose
    else x j
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, place_apply, linearPermUnitary_apply,
    ket_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]
    have hiff : ((∀ j, (¬∃ i : Fin k, e i = j) → y j = x j) ∧
        y ∘ e = applyBinMat M.val (x ∘ e)) ↔ y = y0 := by
      constructor
      · rintro ⟨hoff, hon⟩
        funext j
        dsimp only [y0]
        by_cases hj : ∃ i : Fin k, e i = j
        · rw [dite_eq_left hj]
          have h1 := congrFun hon hj.choose
          dsimp only [Function.comp_apply] at h1
          rwa [hj.choose_spec] at h1
        · rw [dite_eq_right hj]
          exact hoff j hj
      · intro hy
        subst hy
        refine ⟨fun j hj => by simp [y0, hj], ?_⟩
        funext i
        dsimp only [Function.comp_apply, y0]
        have hex : ∃ t : Fin k, e t = e i := ⟨i, rfl⟩
        rw [dite_eq_left hex]
        have heq : hex.choose = i := e.injective hex.choose_spec
        rw [heq]
    by_cases hcond : (∀ j, (¬∃ i : Fin k, e i = j) → y j = x j) ∧
        y ∘ e = applyBinMat M.val (x ∘ e)
    · rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left (hiff.mp hcond)]
    · rw [ite_eq_right (fun hy => hcond (hiff.mpr hy))]
      by_cases ha : ∀ j, (¬∃ i : Fin k, e i = j) → y j = x j
      · have hb : y ∘ e ≠ applyBinMat M.val (x ∘ e) := fun hb => hcond ⟨ha, hb⟩
        rw [ite_eq_left ha, ite_eq_right hb]
      · rw [ite_eq_right ha]
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Section 3.3 (`fig:P-final-step`): depth-16 circuit for `P_{2m}` (`m` odd). -/
noncomputable def prefixSumTwoOddCircuit (m : ℕ) (hm : Odd m) :
    LayeredCircuit cliffordGateSet (m + m) :=
  have hm_pos : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
  let c : Fin (m + m) := ⟨m - 1, by omega⟩
  let targets : List (Fin (m + m)) := (List.finRange m).map (Fin.natAdd m)
  have hc : ∀ t ∈ targets, c ≠ t := by
    intro t ht heq
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    have := congrArg Fin.val heq
    simp only [c, Fin.val_natAdd] at this
    omega
  (prefixSumDoubleCircuit m hm).append
    (LayeredCircuit.single (fanoutLayer c targets hc)
      ((isCommutingLayer_fanoutLayer c targets hc).mono cnotGateSet_subset_cliffordGateSet))

theorem depth_prefixSumTwoOddCircuit (m : ℕ) (hm : Odd m) :
    (prefixSumTwoOddCircuit m hm).depth = 16 := by
  simp [prefixSumTwoOddCircuit, depth_prefixSumDoubleCircuit]

theorem matrix_prefixSumTwoOddCircuit (m : ℕ) (hm : Odd m) :
    (prefixSumTwoOddCircuit m hm).matrix = prefixSumUnitary (m + m) := by
  have hm_pos : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
  let c : Fin (m + m) := ⟨m - 1, by omega⟩
  let targets : List (Fin (m + m)) := (List.finRange m).map (Fin.natAdd m)
  have hc : ∀ t ∈ targets, c ≠ t := by
    intro t ht heq
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    have := congrArg Fin.val heq
    simp only [c, Fin.val_natAdd] at this
    omega
  have hnd : targets.Nodup :=
    (List.nodup_finRange m).map (fun a b h => by
      apply Fin.ext; have := congrArg Fin.val h; simp at this; omega)
  apply unitary_eq_of_eval_ket
  intro x
  simp only [prefixSumTwoOddCircuit, LayeredCircuit.matrix_append, LayeredCircuit.matrix_single,
    matrix_prefixSumDoubleCircuit, unitaryEquiv_mul, linearPermUnitary_eval_ket,
    prefixSumUnitary_eval_ket]
  rw [fanoutLayer_eval_ket c targets hc hnd]
  congr 1
  funext i
  apply boolToZMod2.injective
  have hbd : ∀ j : Fin (m + m),
      boolToZMod2 (applyBinMat (blockDiagGL (prefixSumGL m) (prefixSumGL m)).val x j) =
        if h : j.val < m then
          ∑ k : Fin m, if k.val ≤ j.val then boolToZMod2 (x (Fin.castAdd m k)) else 0
        else
          ∑ k : Fin m, if k.val ≤ j.val - m then boolToZMod2 (x (Fin.natAdd m k)) else 0 := by
    intro j
    rw [applyBinMat_apply, blockDiagGL_val]
    simp only [mulVec, dotProduct, fromBlocksFin_apply, prefixSumGL_val, vecToZMod2_apply]
    cases hj : finSumFinEquiv.symm j with
    | inl a =>
      have hj_eq : j = Fin.castAdd m a := by
        rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
      have hlt : j.val < m := by rw [hj_eq]; exact a.isLt
      rw [dite_eq_left hlt, ← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        prefixSumMatrix_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hval : a.val = j.val := by rw [hj_eq]; rfl
      by_cases hka : k.val ≤ j.val
      · have hle : k ≤ a := by rw [Fin.le_iff_val_le_val, hval]; exact hka
        simp [hle, hka]
      · have hle : ¬(k ≤ a) := by rw [Fin.le_iff_val_le_val, hval]; exact hka
        simp [hle, hka]
    | inr a =>
      have hj_eq : j = Fin.natAdd m a := by
        rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
      have hge : ¬(j.val < m) := by rw [hj_eq]; simp
      rw [dite_eq_right hge, ← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        prefixSumMatrix_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hval : a.val = j.val - m := by rw [hj_eq]; simp
      by_cases hka : k.val ≤ j.val - m
      · have hle : k ≤ a := by rw [Fin.le_iff_val_le_val, hval]; exact hka
        simp [hle, hka]
      · have hle : ¬(k ≤ a) := by rw [Fin.le_iff_val_le_val, hval]; exact hka
        simp [hle, hka]
  rw [map_sum, Finset.sum_filter, Fin.sum_univ_add]
  by_cases hi : i.val < m
  · have hnot : i ∉ targets := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨k, _, hk⟩
      have := congrArg Fin.val hk; simp at this; omega
    rw [ite_eq_right hnot, hbd i, dite_eq_left hi]
    have hr : (∑ k : Fin m,
        if Fin.natAdd m k ≤ i then boolToZMod2 (x (Fin.natAdd m k)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hnotle : ¬(Fin.natAdd m k ≤ i) := by rw [Fin.le_iff_val_le_val]; simp; omega
      rw [ite_eq_right hnotle]
    rw [hr, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : Fin.castAdd m k ≤ i ↔ k.val ≤ i.val := by rw [Fin.le_iff_val_le_val]; rfl
    simp [hiff]
  · have hmem : i ∈ targets := by
      rw [List.mem_map]
      refine ⟨⟨i.val - m, by omega⟩, List.mem_finRange _, ?_⟩
      apply Fin.ext; simp; omega
    rw [ite_eq_left hmem, boolToZMod2_xor, hbd i, dite_eq_right hi, hbd c,
      dite_eq_left (show c.val < m by dsimp [c]; omega), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : k.val ≤ c.val := by have := k.isLt; dsimp [c]; omega
      have h2 : Fin.castAdd m k ≤ i := by rw [Fin.le_iff_val_le_val]; simp; omega
      simp [h1, h2]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : k.val ≤ i.val - m ↔ Fin.natAdd m k ≤ i := by
        rw [Fin.le_iff_val_le_val]; simp; omega
      simp [hiff]

/-- Embedding of `Fin (m + m)` into `Fin (m + m + 2)` skipping qubit `0` and qubit `2m + 1`. -/
def midEmb (m : ℕ) : Fin (m + m) ↪ Fin (m + m + 2) where
  toFun i := ⟨i.val + 1, by omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp] theorem midEmb_val (m : ℕ) (i : Fin (m + m)) : (midEmb m i).val = i.val + 1 := by rfl

/-- A CNOT gate on `(c, t)` commutes with any 1-qubit gate on a disjoint wire `q`. -/
theorem cnotPlaced_commute_placeOne {n : ℕ} (c t q : Fin n) (hct : c ≠ t) (hcq : c ≠ q)
    (htq : t ≠ q) (U : Gate 1) :
    Commute (cnotPlaced c t hct).matrix (placeOne U q).matrix := by
  let T : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x t (x t ^^ x c)
  have hT_invol : ∀ x, T (T x) = x := by
    intro x; funext i; dsimp [T]
    by_cases hit : i = t
    · subst hit; simp [Function.update_of_ne hct]
    · simp [Function.update_of_ne hit]
  have hT_q : ∀ x, T x q = x q := fun x => Function.update_of_ne htq.symm _ x
  have hT_c : ∀ x, T x c = x c := fun x => Function.update_of_ne hct _ x
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, cnotPlaced_matrix_apply, placeOne_matrix_apply]
  have hL : ∑ z, (if y = T z then (1 : ℂ) else 0) *
      (if ∀ j, j ≠ q → z j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z q) (fun _ => x q) else 0) =
      if ∀ j, j ≠ q → T y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => T y q) (fun _ => x q) else 0 := by
    rw [Finset.sum_eq_single (T y)]
    · rw [hT_invol y, ite_eq_left rfl, one_mul]
    · intro z _ hz
      have hne : y ≠ T z := fun h => hz (by rw [h, hT_invol])
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ z, (if ∀ j, j ≠ q → y j = z j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => z q) else 0) *
      (if z = T x then (1 : ℂ) else 0) =
      if ∀ j, j ≠ q → y j = T x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => T x q) else 0 := by
    rw [Finset.sum_eq_single (T x)]
    · rw [ite_eq_left rfl, mul_one]
    · intro z _ hz; rw [ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, hT_q y, hT_q x]
  have hcond : (∀ j, j ≠ q → T y j = x j) ↔ (∀ j, j ≠ q → y j = T x j) := by
    constructor
    · intro h j hj
      have hc : y c = x c := by simpa [hT_c] using h c hcq
      by_cases hjt : j = t
      · subst hjt
        have ht := h j hj
        dsimp [T] at ht ⊢
        simp only [Function.update_self] at ht ⊢
        rw [← hc, ← ht]; cases y j <;> cases y c <;> decide
      · simpa [T, Function.update_of_ne hjt] using h j hj
    · intro h j hj
      have hc : y c = x c := by simpa [hT_c] using h c hcq
      by_cases hjt : j = t
      · subst hjt
        have ht := h j hj
        dsimp [T] at ht ⊢
        simp only [Function.update_self] at ht ⊢
        rw [ht, hc]; cases x j <;> cases x c <;> decide
      · simpa [T, Function.update_of_ne hjt] using h j hj
  simp only [hcond]

private theorem matrix_flatten_map_embed {k n : ℕ} (e : Fin k ↪ Fin n) (Ls : List (Circuit k)) :
    Circuit.matrix (Ls.map (Circuit.embed e)).flatten = place e (Circuit.matrix Ls.flatten) := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.flatten_cons, Circuit.matrix_append, Circuit.matrix_embed, ih,
      map_mul]

/-- Appendix B (`fig:detail-left`): depth-16 circuit for `P_{2m+2}` (`m` odd, covering all `n = 4k`
with `k ≥ 1`). Layer 1 runs `CNOT(0 → 1)` in parallel with `I ⊕ H`; Layer 15 runs `H ⊕ I` in
parallel with `CNOT(2m → 2m+1)`; Layer 16 fans out qubit `m` to qubits `m+1 .. 2m+1`. -/
noncomputable def prefixSumFourMulLayers (m : ℕ) (hm : Odd m) : List (Circuit (m + m + 2)) :=
  have hm_pos : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
  let e := midEmb m
  let c0 : Fin (m + m + 2) := ⟨0, by omega⟩
  let t1 : Fin (m + m + 2) := ⟨1, by omega⟩
  let c2m : Fin (m + m + 2) := ⟨m + m, by omega⟩
  let tlast : Fin (m + m + 2) := ⟨m + m + 1, by omega⟩
  let cm : Fin (m + m + 2) := ⟨m, by omega⟩
  let fanTargets : List (Fin (m + m + 2)) :=
    (List.finRange (m + 1)).map fun j => ⟨m + 1 + j.val, by omega⟩
  have hfan : ∀ t ∈ fanTargets, cm ≠ t := by
    intro t ht heq
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    have := congrArg Fin.val heq; simp only [cm] at this; omega
  (cnotPlaced c0 t1 (by intro h; have := congrArg Fin.val h; simp only [c0, t1] at this; omega) ::
      Circuit.embed e (hadamardRightLayer m)) ::
    ((prefixSumDoubleMidLayers m hm).map (Circuit.embed e) ++
      [ Circuit.embed e (hadamardLeftLayer m) ++
          [cnotPlaced c2m tlast
            (by intro h; have := congrArg Fin.val h; simp only [c2m, tlast] at this; omega)],
        fanoutLayer cm fanTargets hfan ])

/-- Appendix B: depth-16 layered circuit for `P_{m + m + 2}` (`m` odd). -/
noncomputable def prefixSumFourMulCircuit (m : ℕ) (hm : Odd m) :
    LayeredCircuit cliffordGateSet (m + m + 2) where
  layers := prefixSumFourMulLayers m hm
  isCommuting L hL := by
    have hm_pos : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
    simp only [prefixSumFourMulLayers, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hL
    rcases hL with rfl | ⟨L₀, hL₀, rfl⟩ | rfl | rfl
    · -- Layer 1: CNOT(0 → 1) commutes with `H` on wires `m+1 .. 2m` (disjoint!)
      have hH := (isCommutingLayer_hadamardRightLayer m).embed (midEmb m)
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact cnotPlaced_mem_cliffordGateSet _ _ _
        · exact hH.isOver g hg
      · intro g₁ hg₁ g₂ hg₂
        have hdisj : ∀ g ∈ Circuit.embed (midEmb m) (hadamardRightLayer m),
            Commute (cnotPlaced ⟨0, by omega⟩ ⟨1, by omega⟩
              (by intro h; have := congrArg Fin.val h; simp at this)).matrix g.matrix := by
          intro g hg
          rcases (Circuit.mem_embed (midEmb m)).mp hg with ⟨g₀, hg₀, rfl⟩
          rcases mem_hadamardRightLayer.mp hg₀ with ⟨q, rfl⟩
          rw [PlacedGate.matrix_embed, PlacedGate.matrix_embed_placeOne,
            ← PlacedGate.matrix_embed, PlacedGate.matrix_embed_placeOne]
          apply cnotPlaced_commute_placeOne
          · intro h; have hv := congrArg Fin.val h
            simp only [midEmb_val, Fin.natAddEmb_apply, Fin.val_natAdd] at hv; omega
          · intro h; have hv := congrArg Fin.val h
            simp only [midEmb_val, Fin.natAddEmb_apply, Fin.val_natAdd] at hv; omega
        rcases List.mem_cons.mp hg₁ with rfl | h1 <;> rcases List.mem_cons.mp hg₂ with rfl | h2
        · exact Commute.refl _
        · exact hdisj g₂ h2
        · exact (hdisj g₁ h1).symm
        · exact hH.commute g₁ h1 g₂ h2
    · exact (isCommutingLayer_prefixSumDoubleMidLayers m hm hL₀).embed (midEmb m)
    · -- Layer 15: `H` on wires `1 .. m` commutes with CNOT(2m → 2m+1) (disjoint!)
      have hH := (isCommutingLayer_hadamardLeftLayer m).embed (midEmb m)
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hH.isOver g h1
        · rw [List.mem_singleton.mp h2]
          exact cnotPlaced_mem_cliffordGateSet _ _ _
      · intro g₁ hg₁ g₂ hg₂
        have hdisj : ∀ g ∈ Circuit.embed (midEmb m) (hadamardLeftLayer m),
            Commute g.matrix (cnotPlaced ⟨m + m, by omega⟩ ⟨m + m + 1, by omega⟩
              (by intro h; have := congrArg Fin.val h; simp at this)).matrix := by
          intro g hg
          rcases (Circuit.mem_embed (midEmb m)).mp hg with ⟨g₀, hg₀, rfl⟩
          rcases mem_hadamardLeftLayer.mp hg₀ with ⟨q, rfl⟩
          rw [PlacedGate.matrix_embed, PlacedGate.matrix_embed_placeOne,
            ← PlacedGate.matrix_embed, PlacedGate.matrix_embed_placeOne]
          exact (cnotPlaced_commute_placeOne _ _ _ _
            (by intro h; have hv := congrArg Fin.val h
                simp only [midEmb_val, Fin.castAddEmb_apply, Fin.val_castAdd] at hv; omega)
            (by intro h; have hv := congrArg Fin.val h
                simp only [midEmb_val, Fin.castAddEmb_apply, Fin.val_castAdd] at hv; omega)
            _).symm
        rcases List.mem_append.mp hg₁ with h1 | h1 <;> rcases List.mem_append.mp hg₂ with h2 | h2
        · exact hH.commute g₁ h1 g₂ h2
        · rw [List.mem_singleton.mp h2]; exact hdisj g₁ h1
        · rw [List.mem_singleton.mp h1]; exact (hdisj g₂ h2).symm
        · rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
    · exact (isCommutingLayer_fanoutLayer _ _ _).mono cnotGateSet_subset_cliffordGateSet

theorem depth_prefixSumFourMulCircuit (m : ℕ) (hm : Odd m) :
    (prefixSumFourMulCircuit m hm).depth = 16 := by
  rw [LayeredCircuit.depth_eq_layers_length]
  change (prefixSumFourMulLayers m hm).length = 16
  simp only [prefixSumFourMulLayers, List.length_cons, List.length_append, List.length_map,
    List.length_nil, length_prefixSumDoubleMidLayers]

theorem matrix_prefixSumFourMulCircuit (m : ℕ) (hm : Odd m) :
    (prefixSumFourMulCircuit m hm).matrix = prefixSumUnitary (m + m + 2) := by
  have hm_pos : 0 < m := by rcases hm with ⟨t, rfl⟩; omega
  let e := midEmb m
  let c0 : Fin (m + m + 2) := ⟨0, by omega⟩
  let t1 : Fin (m + m + 2) := ⟨1, by omega⟩
  let hc01 : c0 ≠ t1 := by intro h; have := congrArg Fin.val h; simp only [c0, t1] at this; omega
  let c2m : Fin (m + m + 2) := ⟨m + m, by omega⟩
  let tlast : Fin (m + m + 2) := ⟨m + m + 1, by omega⟩
  let hc2m : c2m ≠ tlast := by
    intro h; have := congrArg Fin.val h; simp only [c2m, tlast] at this; omega
  let cm : Fin (m + m + 2) := ⟨m, by omega⟩
  let fanTargets : List (Fin (m + m + 2)) :=
    (List.finRange (m + 1)).map fun j => ⟨m + 1 + j.val, by omega⟩
  have hfan : ∀ t ∈ fanTargets, cm ≠ t := by
    intro t ht heq
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    have := congrArg Fin.val heq; simp only [cm] at this; omega
  have hnd : fanTargets.Nodup :=
    (List.nodup_finRange (m + 1)).map (fun a b h => by
      apply Fin.ext; have := congrArg Fin.val h; simp at this; omega)
  have hflat_eq : (prefixSumFourMulCircuit m hm).matrix =
      (fanoutLayer cm fanTargets hfan).matrix *
      (cnotPlaced c2m tlast hc2m).matrix *
      place e (prefixSumDoubleCircuit m hm).matrix *
      (cnotPlaced c0 t1 hc01).matrix := by
    rw [LayeredCircuit.matrix_eq_flatten, LayeredCircuit.matrix_eq_flatten,
      prefixSumDoubleCircuit_layers, prefixSumDoubleLayers_eq_cons_append]
    change Circuit.matrix (prefixSumFourMulLayers m hm).flatten = _
    simp only [prefixSumFourMulLayers, List.flatten_cons, List.flatten_append, List.flatten_nil,
      List.append_nil, List.cons_append, Circuit.matrix_cons, Circuit.matrix_append,
      Circuit.matrix_nil, one_mul, Circuit.matrix_embed, matrix_flatten_map_embed, map_mul,
      mul_assoc]
    rfl
  rw [hflat_eq, matrix_prefixSumDoubleCircuit]
  apply unitary_eq_of_eval_ket
  intro x
  simp only [unitaryEquiv_mul, cnotPlaced_eq_linearPerm_transvection, linearPermUnitary_eval_ket,
    place_linearPermUnitary_eval_ket, prefixSumUnitary_eval_ket]
  -- Step 1: x1 = CNOT(0 → 1) x
  have hx1 : ∀ i : Fin (m + m + 2),
      applyBinMat (transvectionGL c0 t1 hc01).val x i =
        if i = t1 then (x t1 ^^ x c0) else x i := by
    intro i
    rw [applyBinMat_transvectionGL]
    by_cases hit : i = t1
    · subst hit; simp
    · simp [hit]
  -- Step 2: x2 = place e (P_m ⊕ P_m) x1
  let x1 := applyBinMat (transvectionGL c0 t1 hc01).val x
  let x2 : Fin (m + m + 2) → Bool := fun j =>
    if h : ∃ i : Fin (m + m), e i = j then
      applyBinMat (blockDiagGL (prefixSumGL m) (prefixSumGL m)).val (x1 ∘ e) h.choose
    else x1 j
  have hx2_val : ∀ j : Fin (m + m + 2),
      boolToZMod2 (x2 j) =
        if j.val = 0 then boolToZMod2 (x ⟨0, by omega⟩)
        else if j.val ≤ m then
          ∑ k : Fin (m + m + 2), if k.val ≤ j.val then boolToZMod2 (x k) else 0
        else if j.val ≤ m + m then
          ∑ k : Fin (m + m + 2),
            if m + 1 ≤ k.val ∧ k.val ≤ j.val then boolToZMod2 (x k) else 0
        else boolToZMod2 (x ⟨m + m + 1, by omega⟩) := by
    intro j
    by_cases hj0 : j.val = 0
    · have hno : ¬∃ i : Fin (m + m), e i = j := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        simp only [e, midEmb_val] at this; omega
      have hne : j ≠ t1 := by intro h; subst h; simp only [t1] at hj0; omega
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      dsimp only [x2]
      rw [dite_eq_right hno, ite_eq_left hj0]
      dsimp only [x1]
      rw [hx1, ite_eq_right hne, hj_eq]
    · by_cases hjlast : j.val = m + m + 1
      · have hno : ¬∃ i : Fin (m + m), e i = j := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi
          simp only [e, midEmb_val] at this; omega
        have hne : j ≠ t1 := by intro h; subst h; simp only [t1] at hjlast; omega
        have hj_eq : j = ⟨m + m + 1, by omega⟩ := Fin.ext hjlast
        have h1 : ¬(j.val ≤ m) := by omega
        have h2 : ¬(j.val ≤ m + m) := by omega
        dsimp only [x2]
        rw [dite_eq_right hno, ite_eq_right hj0, ite_eq_right h1, ite_eq_right h2]
        dsimp only [x1]
        rw [hx1, ite_eq_right hne, hj_eq]
      · have hex : ∃ i : Fin (m + m), e i = j :=
          ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp only [e, midEmb_val]; omega)⟩
        have hch : hex.choose = ⟨j.val - 1, by omega⟩ :=
          e.injective (hex.choose_spec.trans (Fin.ext (by simp only [e, midEmb_val]; omega)))
        dsimp only [x2]
        rw [dite_eq_left hex, hch, ite_eq_right hj0]
        rw [applyBinMat_apply, blockDiagGL_val]
        simp only [mulVec, dotProduct, fromBlocksFin_apply, prefixSumGL_val, vecToZMod2_apply]
        by_cases hjm : j.val ≤ m
        · rw [ite_eq_left hjm]
          have hsym : finSumFinEquiv.symm (⟨j.val - 1, by omega⟩ : Fin (m + m)) =
              Sum.inl ⟨j.val - 1, by omega⟩ := by
            apply finSumFinEquiv.injective
            rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
            apply Fin.ext; simp
          rw [hsym, ← finSumFinEquiv.sum_comp]
          simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            prefixSumMatrix_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
            Function.comp_apply]
          have hsplit : (∑ k : Fin m,
              (if k ≤ (⟨j.val - 1, by omega⟩ : Fin m) then (1 : ZMod 2) else 0) *
                boolToZMod2 (x1 (e (Fin.castAdd m k)))) =
              boolToZMod2 (x ⟨0, by omega⟩) +
                ∑ k : Fin m, if k.val + 1 ≤ j.val then
                  boolToZMod2 (x ⟨k.val + 1, by omega⟩) else 0 := by
            have hterm : ∀ k : Fin m,
                (if k ≤ (⟨j.val - 1, by omega⟩ : Fin m) then (1 : ZMod 2) else 0) *
                  boolToZMod2 (x1 (e (Fin.castAdd m k))) =
                (if k.val + 1 ≤ j.val then boolToZMod2 (x ⟨k.val + 1, by omega⟩) else 0) +
                (if k = ⟨0, hm_pos⟩ then boolToZMod2 (x ⟨0, by omega⟩) else 0) := by
              intro k
              have hiff : k ≤ (⟨j.val - 1, by omega⟩ : Fin m) ↔ k.val + 1 ≤ j.val := by
                rw [Fin.le_iff_val_le_val]; dsimp; omega
              by_cases hk0 : k = ⟨0, hm_pos⟩
              · subst hk0
                have ht1_eq : e (Fin.castAdd m ⟨0, hm_pos⟩) = t1 := by
                  apply Fin.ext; simp only [e, midEmb_val, Fin.val_castAdd, t1]
                have h1le : (0 : ℕ) + 1 ≤ j.val := by omega
                rw [ite_eq_left (hiff.mpr h1le), one_mul, ite_eq_left h1le, ite_eq_left rfl]
                simp only [x1, ht1_eq, hx1, ↓reduceIte, boolToZMod2_xor]
                rfl
              · have hne : e (Fin.castAdd m k) ≠ t1 := by
                  intro h; apply hk0; apply Fin.ext
                  have := congrArg Fin.val h
                  simp only [e, midEmb_val, Fin.val_castAdd, t1] at this
                  change k.val = 0; omega
                have heq : e (Fin.castAdd m k) = ⟨k.val + 1, by omega⟩ := by
                  apply Fin.ext; simp only [e, midEmb_val, Fin.val_castAdd]
                rw [ite_eq_right hk0, add_zero]
                by_cases hle : k.val + 1 ≤ j.val
                · rw [ite_eq_left (hiff.mpr hle), one_mul, ite_eq_left hle]
                  dsimp only [x1]; rw [hx1, ite_eq_right hne, heq]
                · rw [ite_eq_right (fun h => hle (hiff.mp h)), zero_mul, ite_eq_right hle]
            simp_rw [hterm, Finset.sum_add_distrib]
            rw [Finset.sum_ite_eq' Finset.univ (⟨0, hm_pos⟩ : Fin m),
              ite_eq_left (Finset.mem_univ _), add_comm]
          rw [hsplit]
          symm
          rw [Fin.sum_univ_succ]
          have h0le : (0 : Fin (m + m + 2)).val ≤ j.val := Nat.zero_le _
          rw [ite_eq_left h0le]
          congr 1
          let f : Fin m ↪ Fin (m + m + 1) :=
            ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by
              have := congrArg Fin.val h; simp at this; omega)⟩
          have hfeq : (∑ k : Fin m,
              if k.val + 1 ≤ j.val then boolToZMod2 (x ⟨k.val + 1, by omega⟩) else 0) =
              ∑ k : Fin m, if (f k).succ.val ≤ j.val then boolToZMod2 (x (f k).succ) else 0 :=
            Finset.sum_congr rfl fun k _ => rfl
          rw [hfeq, ← Finset.sum_map Finset.univ f
            (fun i => if i.succ.val ≤ j.val then boolToZMod2 (x i.succ) else 0)]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro k _ hk
          by_cases hkm : k.val < m
          · exfalso; apply hk; rw [Finset.mem_map]
            exact ⟨⟨k.val, hkm⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · have hnot : ¬(k.succ.val ≤ j.val) := by simp; omega
            rw [ite_eq_right hnot]
        · have hj2m : j.val ≤ m + m := by omega
          rw [ite_eq_right hjm, ite_eq_left hj2m]
          have hsym : finSumFinEquiv.symm (⟨j.val - 1, by omega⟩ : Fin (m + m)) =
              Sum.inr ⟨j.val - 1 - m, by omega⟩ := by
            apply finSumFinEquiv.injective
            rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
            apply Fin.ext; simp; omega
          rw [hsym, ← finSumFinEquiv.sum_comp]
          simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            prefixSumMatrix_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
            Function.comp_apply]
          let f : Fin m ↪ Fin (m + m + 2) :=
            ⟨fun k => ⟨m + 1 + k.val, by omega⟩, fun a b h => Fin.ext (by
              have := congrArg Fin.val h; simp at this; omega)⟩
          have hf_val : ∀ k : Fin m, (f k).val = m + 1 + k.val := fun _ => rfl
          have hterm : ∀ k : Fin m,
              (if k ≤ (⟨j.val - 1 - m, by omega⟩ : Fin m) then (1 : ZMod 2) else 0) *
                boolToZMod2 (x1 (e (Fin.natAdd m k))) =
              if m + 1 ≤ (f k).val ∧ (f k).val ≤ j.val then boolToZMod2 (x (f k)) else 0 := by
            intro k
            have hne : e (Fin.natAdd m k) ≠ t1 := by
              intro h; have := congrArg Fin.val h
              simp only [e, midEmb_val, Fin.val_natAdd, t1] at this; omega
            have heq : e (Fin.natAdd m k) = f k := by
              apply Fin.ext
              simp only [e, midEmb_val, Fin.val_natAdd, hf_val]; omega
            have hiff : k ≤ (⟨j.val - 1 - m, by omega⟩ : Fin m) ↔
                m + 1 ≤ (f k).val ∧ (f k).val ≤ j.val := by
              rw [Fin.le_iff_val_le_val, hf_val]; dsimp; omega
            by_cases hk : m + 1 ≤ (f k).val ∧ (f k).val ≤ j.val
            · rw [ite_eq_left (hiff.mpr hk), one_mul, ite_eq_left hk]
              dsimp only [x1]; rw [hx1, ite_eq_right hne, heq]
            · rw [ite_eq_right (fun h => hk (hiff.mp h)), zero_mul, ite_eq_right hk]
          simp_rw [hterm]
          rw [← Finset.sum_map Finset.univ f
            (fun k => if m + 1 ≤ k.val ∧ k.val ≤ j.val then boolToZMod2 (x k) else 0)]
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro k _ hk
          by_cases hkr : m + 1 ≤ k.val ∧ k.val ≤ m + m
          · exfalso; apply hk; rw [Finset.mem_map]
            refine ⟨⟨k.val - (m + 1), by omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext; rw [hf_val]; dsimp; omega
          · have hnot : ¬(m + 1 ≤ k.val ∧ k.val ≤ j.val) := by omega
            rw [ite_eq_right hnot]
  -- Step 3: x3 = CNOT(2m → 2m+1) x2
  let x3 := applyBinMat (transvectionGL c2m tlast hc2m).val x2
  have hx3 : ∀ i : Fin (m + m + 2),
      x3 i = if i = tlast then (x2 tlast ^^ x2 c2m) else x2 i := by
    intro i
    dsimp only [x3]
    rw [applyBinMat_transvectionGL]
    by_cases hit : i = tlast
    · subst hit; simp
    · simp [hit]
  -- Step 4: fanout from `cm` to `fanTargets`!
  rw [fanoutLayer_eval_ket cm fanTargets hfan hnd]
  congr 1
  funext i
  apply boolToZMod2.injective
  change boolToZMod2 (if i ∈ fanTargets then x3 i ^^ x3 cm else x3 i) = _
  rw [map_sum, Finset.sum_filter]
  have hcm_val : boolToZMod2 (x3 cm) =
      ∑ k : Fin (m + m + 2), if k.val ≤ m then boolToZMod2 (x k) else 0 := by
    have hne : cm ≠ tlast := by
      intro h; have := congrArg Fin.val h; simp only [cm, tlast] at this; omega
    rw [hx3 cm, ite_eq_right hne, hx2_val cm]
    have h0 : cm.val ≠ 0 := by simp only [cm]; omega
    have hle : cm.val ≤ m := by simp only [cm]; omega
    rw [ite_eq_right h0, ite_eq_left hle]
  by_cases hi0 : i.val = 0
  · have hnot : i ∉ fanTargets := by
      intro hm'; rcases List.mem_map.mp hm' with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; simp at this; omega
    have hne : i ≠ tlast := by intro h; subst h; simp only [tlast] at hi0; omega
    rw [ite_eq_right hnot, hx3 i, ite_eq_right hne, hx2_val i, ite_eq_left hi0]
    symm
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (m + m + 2))]
    · have hle : (⟨0, by omega⟩ : Fin (m + m + 2)) ≤ i := by
        rw [Fin.le_iff_val_le_val]; simp
      rw [ite_eq_left hle]
    · intro k _ hk
      have hnotle : ¬(k ≤ i) := by
        rw [Fin.le_iff_val_le_val]; intro hle
        exact hk (Fin.ext (by change k.val = 0; omega))
      rw [ite_eq_right hnotle]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases him : i.val ≤ m
    · have hnot : i ∉ fanTargets := by
        intro hm'; rcases List.mem_map.mp hm' with ⟨j, _, hj⟩
        have := congrArg Fin.val hj; simp at this; omega
      have hne : i ≠ tlast := by intro h; subst h; simp only [tlast] at him; omega
      rw [ite_eq_right hnot, hx3 i, ite_eq_right hne, hx2_val i, ite_eq_right hi0, ite_eq_left him]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k ≤ i
      · rw [ite_eq_left hki, ite_eq_left (Fin.le_iff_val_le_val.mp hki)]
      · rw [ite_eq_right hki, ite_eq_right (fun h => hki (Fin.le_iff_val_le_val.mpr h))]
    · have hmem : i ∈ fanTargets := by
        rw [List.mem_map]
        refine ⟨⟨i.val - (m + 1), by omega⟩, List.mem_finRange _, ?_⟩
        apply Fin.ext; simp; omega
      rw [ite_eq_left hmem, boolToZMod2_xor, hcm_val]
      by_cases hi2m : i.val ≤ m + m
      · have hne : i ≠ tlast := by intro h; subst h; simp only [tlast] at hi2m; omega
        rw [hx3 i, ite_eq_right hne, hx2_val i, ite_eq_right hi0, ite_eq_right him,
          ite_eq_left hi2m, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hiff : k ≤ i ↔ k.val ≤ i.val := Fin.le_iff_val_le_val
        by_cases hk1 : k.val ≤ m
        · have hk2 : ¬(m + 1 ≤ k.val ∧ k.val ≤ i.val) := by omega
          have hk3 : k.val ≤ i.val := by omega
          rw [ite_eq_right hk2, ite_eq_left hk1, ite_eq_left (hiff.mpr hk3), zero_add]
        · by_cases hk3 : k.val ≤ i.val
          · have hk2 : m + 1 ≤ k.val ∧ k.val ≤ i.val := by omega
            rw [ite_eq_left hk2, ite_eq_right hk1, ite_eq_left (hiff.mpr hk3), add_zero]
          · have hk2 : ¬(m + 1 ≤ k.val ∧ k.val ≤ i.val) := by omega
            rw [ite_eq_right hk2, ite_eq_right hk1, ite_eq_right (fun h => hk3 (hiff.mp h)),
              add_zero]
      · have hilast : i = tlast := Fin.ext (by simp only [tlast]; omega)
        subst hilast
        rw [hx3 tlast, ite_eq_left rfl, boolToZMod2_xor, hx2_val tlast, hx2_val c2m]
        have ht0 : tlast.val ≠ 0 := by simp only [tlast]; omega
        have htm : ¬(tlast.val ≤ m) := by simp only [tlast]; omega
        have ht2m : ¬(tlast.val ≤ m + m) := by simp only [tlast]; omega
        have hc0' : c2m.val ≠ 0 := by simp only [c2m]; omega
        have hcm' : ¬(c2m.val ≤ m) := by simp only [c2m]; omega
        have hc2m' : c2m.val ≤ m + m := by simp only [c2m]; omega
        simp only [ite_eq_right ht0, ite_eq_right htm, ite_eq_right ht2m, ite_eq_right hc0',
          ite_eq_right hcm', ite_eq_left hc2m']
        rw [add_assoc, ← Finset.sum_add_distrib]
        have hcomb : (∑ k : Fin (m + m + 2),
            ((if m + 1 ≤ k.val ∧ k.val ≤ c2m.val then boolToZMod2 (x k) else 0) +
             (if k.val ≤ m then boolToZMod2 (x k) else 0))) =
            ∑ k : Fin (m + m + 2), if k.val ≤ m + m then boolToZMod2 (x k) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hc2mv : c2m.val = m + m := rfl
          rw [hc2mv]
          by_cases hk1 : k.val ≤ m
          · have hk2 : ¬(m + 1 ≤ k.val ∧ k.val ≤ m + m) := by omega
            have hk3 : k.val ≤ m + m := by omega
            rw [ite_eq_right hk2, ite_eq_left hk1, ite_eq_left hk3, zero_add]
          · by_cases hk3 : k.val ≤ m + m
            · have hk2 : m + 1 ≤ k.val ∧ k.val ≤ m + m := by omega
              rw [ite_eq_left hk2, ite_eq_right hk1, ite_eq_left hk3, add_zero]
            · have hk2 : ¬(m + 1 ≤ k.val ∧ k.val ≤ m + m) := by omega
              rw [ite_eq_right hk2, ite_eq_right hk1, ite_eq_right hk3, add_zero]
        rw [hcomb]
        have hlast_sum : (∑ k : Fin (m + m + 2),
            if k ≤ tlast then boolToZMod2 (x k) else 0) =
            boolToZMod2 (x ⟨m + m + 1, by omega⟩) +
              ∑ k : Fin (m + m + 2), if k.val ≤ m + m then boolToZMod2 (x k) else 0 := by
          have hall : ∀ k : Fin (m + m + 2),
              (if k ≤ tlast then boolToZMod2 (x k) else 0) =
                (if k = tlast then boolToZMod2 (x ⟨m + m + 1, by omega⟩) else 0) +
                (if k.val ≤ m + m then boolToZMod2 (x k) else 0) := by
            intro k
            have hle : k ≤ tlast := by rw [Fin.le_iff_val_le_val]; simp only [tlast]; omega
            rw [ite_eq_left hle]
            by_cases hkt : k = tlast
            · subst hkt; simp [tlast]
            · have hkm : k.val ≤ m + m := by
                have hne : k.val ≠ m + m + 1 := fun h => hkt (Fin.ext h)
                omega
              simp [hkt, hkm]
          simp_rw [hall, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq' Finset.univ tlast, ite_eq_left (Finset.mem_univ _)]
        rw [hlast_sum]

/-- Helper for `prefixSumFourMulCircuit` size bounds. -/
theorem size_prefixSumFourMulCircuit (m : ℕ) (hm : Odd m) :
    (prefixSumFourMulCircuit m hm).size =
      (prefixSumDoubleCircuit m hm).size + (m + 3) := by
  rw [LayeredCircuit.size_eq_layers_sum, LayeredCircuit.size_eq_layers_sum,
    prefixSumDoubleCircuit_layers, prefixSumDoubleLayers_eq_cons_append]
  change ((prefixSumFourMulLayers m hm).map List.length).sum = _
  simp only [prefixSumFourMulLayers, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil,
    List.length_cons, List.length_append, List.length_nil, Circuit.length_embed,
    length_fanoutLayer, List.length_map, List.length_finRange]
  have heta : (List.map (fun x : Circuit (m + m) => x.length)
      (prefixSumDoubleMidLayers m hm)).sum =
      (List.map List.length (prefixSumDoubleMidLayers m hm)).sum := rfl
  rw [heta]; omega

/-- Cast a layered circuit along an equality of qubit counts. -/
def LayeredCircuit.cast {B : Set (Σ k, Gate k)} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : LayeredCircuit B n₁) : LayeredCircuit B n₂ :=
  h ▸ C

theorem LayeredCircuit.depth_cast {B : Set (Σ k, Gate k)} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : LayeredCircuit B n₁) : (C.cast h).depth = C.depth := by
  subst h; rfl

theorem LayeredCircuit.size_cast {B : Set (Σ k, Gate k)} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : LayeredCircuit B n₁) : (C.cast h).size = C.size := by
  subst h; rfl

theorem LayeredCircuit.matrix_cast {B : Set (Σ k, Gate k)} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : LayeredCircuit B n₁) (U₁ : unitaryGroup (Fin n₁ → Bool) ℂ)
    (U₂ : unitaryGroup (Fin n₂ → Bool) ℂ)
    (hC : C.matrix = U₁) (hU : h ▸ U₁ = U₂) :
    (C.cast h).matrix = U₂ := by
  subst h; simpa [LayeredCircuit.cast] using hC.trans hU

private theorem prefixSumUnitary_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    h ▸ prefixSumUnitary n₁ = prefixSumUnitary n₂ := by
  subst h; rfl

/-- Theorem 1 (`thm:prefix-sum`) — Even `n`: for every even `n`, there is a commuting-layer
Clifford circuit of commutative depth 16 implementing `P_n` with size `O(n log n)` and, for all
`n ≥ 16`, size `Ω(n log n)` (`Θ(n log n)`). -/
theorem thm_prefix_sum_even (n : ℕ) (hn : Even n) :
    ∃ C : LayeredCircuit cliffordGateSet n,
      C.depth = 16 ∧
      C.matrix = prefixSumUnitary n ∧
      C.size ≤ 4 * n * (Nat.log 2 n + 1) + 12 * n ∧
      (16 ≤ n → n * Nat.log 2 n ≤ 128 * C.size) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨(LayeredCircuit.empty cliffordGateSet 0).padEmpty 16, by simp, ?_, by simp, by omega⟩
    simp only [LayeredCircuit.matrix_padEmpty, LayeredCircuit.matrix_empty]
    apply unitary_eq_of_eval_ket; intro x
    rw [prefixSumUnitary_eval_ket, unitaryEquiv_one]
    congr 1; funext i; exact Fin.elim0 i
  · rcases hn with ⟨r, rfl⟩
    have hr_pos : 0 < r := by omega
    by_cases hrodd : Odd r
    · refine ⟨prefixSumTwoOddCircuit r hrodd, depth_prefixSumTwoOddCircuit r hrodd,
        matrix_prefixSumTwoOddCircuit r hrodd, ?_, ?_⟩
      · have hsz : (prefixSumTwoOddCircuit r hrodd).size =
            (prefixSumDoubleCircuit r hrodd).size + r := by
          simp [prefixSumTwoOddCircuit, length_fanoutLayer]
        have hle := size_prefixSumDoubleCircuit_le r hrodd
        have hlog : Nat.log 2 r ≤ Nat.log 2 (r + r) := Nat.log_mono_right (by omega)
        have hmul : 8 * r * (Nat.log 2 r + 1) ≤ 4 * (r + r) * (Nat.log 2 (r + r) + 1) := by
          have : 8 * r = 4 * (r + r) := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
      · intro h16
        have hr8 : 8 ≤ r := by omega
        have hsz_ge : 6 * matrixWeight (prunedL r hrodd) ≤
            (prefixSumTwoOddCircuit r hrodd).size := by
          have hsz : (prefixSumTwoOddCircuit r hrodd).size =
              (prefixSumDoubleCircuit r hrodd).size + r := by
            simp [prefixSumTwoOddCircuit, length_fanoutLayer]
          have := size_prefixSumDoubleCircuit_ge r hrodd
          omega
        have hwt := matrixWeight_prunedL_ge hrodd (by omega)
        set k := Nat.log 2 r with hk_def
        have hk3 : 3 ≤ k := by
          rw [hk_def, Nat.le_log_iff_pow_le (by norm_num) (by omega)]; omega
        have hr_lt : r < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
        have hlog2 : Nat.log 2 (r + r) = k + 1 := by
          have h2r : r + r = r * 2 := by ring
          rw [h2r, Nat.log_mul_base (by norm_num) (by omega), hk_def]
        have hpow : 2 ^ (k + 1) = 8 * 2 ^ (k - 2) := by
          have hk_eq : k + 1 = (k - 2) + 3 := by omega
          rw [hk_eq, pow_add]; ring
        have h1 : k + 1 ≤ 2 * (k - 1) := by omega
        calc (r + r) * Nat.log 2 (r + r)
            = (r + r) * (k + 1) := by rw [hlog2]
          _ ≤ (2 * 2 ^ (k + 1)) * (2 * (k - 1)) := by
              apply Nat.mul_le_mul <;> omega
          _ = 32 * ((k - 1) * 2 ^ (k - 2)) := by rw [hpow]; ring
          _ ≤ 128 * (6 * matrixWeight (prunedL r hrodd)) := by
              have : (k - 1) * 2 ^ (k - 2) ≤ matrixWeight (prunedL r hrodd) := hwt
              omega
          _ ≤ 128 * (prefixSumTwoOddCircuit r hrodd).size := Nat.mul_le_mul_left 128 hsz_ge
    · -- `r` is even and positive, so `m = r - 1` is odd and `m + m + 2 = r + r`!
      have hreven : Even r := Nat.not_odd_iff_even.mp hrodd
      let m := r - 1
      have hm_odd : Odd m := by
        rcases hreven with ⟨u, hu⟩
        refine ⟨u - 1, ?_⟩; dsimp [m]; omega
      have hdim : m + m + 2 = r + r := by dsimp [m]; omega
      let C := (prefixSumFourMulCircuit m hm_odd).cast hdim
      refine ⟨C, ?_, ?_, ?_, ?_⟩
      · rw [LayeredCircuit.depth_cast, depth_prefixSumFourMulCircuit]
      · exact LayeredCircuit.matrix_cast hdim _ _ _
          (matrix_prefixSumFourMulCircuit m hm_odd) (prefixSumUnitary_cast hdim)
      · rw [LayeredCircuit.size_cast, size_prefixSumFourMulCircuit]
        have hle := size_prefixSumDoubleCircuit_le m hm_odd
        have hlog : Nat.log 2 m ≤ Nat.log 2 (r + r) := Nat.log_mono_right (by omega)
        have hmul : 8 * m * (Nat.log 2 m + 1) ≤ 4 * (r + r) * (Nat.log 2 (r + r) + 1) := by
          apply Nat.mul_le_mul <;> omega
        omega
      · intro h16
        have hm7 : 7 ≤ m := by dsimp [m]; omega
        rw [LayeredCircuit.size_cast, size_prefixSumFourMulCircuit]
        have hsz_ge : 6 * matrixWeight (prunedL m hm_odd) ≤
            (prefixSumDoubleCircuit m hm_odd).size + (m + 3) := by
          have := size_prefixSumDoubleCircuit_ge m hm_odd; omega
        have hwt := matrixWeight_prunedL_ge hm_odd (by omega)
        set k := Nat.log 2 m with hk_def
        have hk2 : 2 ≤ k := by
          rw [hk_def, Nat.le_log_iff_pow_le (by norm_num) (by omega)]; omega
        have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
        have hrr_le : r + r ≤ 2 ^ (k + 2) := by
          have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
          omega
        have hlog2 : Nat.log 2 (r + r) ≤ k + 2 := by
          have hlt : r + r < 2 ^ (k + 3) := by
            have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
            omega
          have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega)).mpr hlt
          omega
        have hpow : 2 ^ (k + 2) = 16 * 2 ^ (k - 2) := by
          have hk_eq : k + 2 = (k - 2) + 4 := by omega
          rw [hk_eq, pow_add]; ring
        have h1 : k + 2 ≤ 4 * (k - 1) := by omega
        calc (r + r) * Nat.log 2 (r + r)
            ≤ 2 ^ (k + 2) * (k + 2) := Nat.mul_le_mul hrr_le hlog2
          _ ≤ 2 ^ (k + 2) * (4 * (k - 1)) := Nat.mul_le_mul_left _ h1
          _ = 64 * ((k - 1) * 2 ^ (k - 2)) := by rw [hpow]; ring
          _ ≤ 128 * (6 * matrixWeight (prunedL m hm_odd)) := by
              have : (k - 1) * 2 ^ (k - 2) ≤ matrixWeight (prunedL m hm_odd) := hwt
              omega
          _ ≤ 128 * ((prefixSumDoubleCircuit m hm_odd).size + (m + 3)) :=
              Nat.mul_le_mul_left 128 hsz_ge

/-- Theorem 1 (`thm:prefix-sum`) — Odd `n`: for every odd `n`, there is a commuting-layer
Clifford circuit of commutative depth 17 implementing `P_n` with size `Θ(n log n)`. -/
theorem thm_prefix_sum_odd (n : ℕ) (hn : Odd n) :
    ∃ C : LayeredCircuit cliffordGateSet n,
      C.depth = 17 ∧
      C.matrix = prefixSumUnitary n ∧
      C.size ≤ 4 * n * (Nat.log 2 n + 1) + 12 * n + 1 ∧
      (17 ≤ n → n * Nat.log 2 n ≤ 256 * C.size) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨(LayeredCircuit.empty cliffordGateSet 1).padEmpty 17, by simp, ?_, by simp, by omega⟩
    simp only [LayeredCircuit.matrix_padEmpty, LayeredCircuit.matrix_empty]
    apply unitary_eq_of_eval_ket; intro x
    rw [prefixSumUnitary_eval_ket, unitaryEquiv_one]
    congr 1; funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi; simp
  · rcases hn with ⟨r, rfl⟩
    have hr_pos : 0 < r := by omega
    have h2r_even : Even (2 * r) := ⟨r, by ring⟩
    rcases thm_prefix_sum_even (2 * r) h2r_even with ⟨C0, hd0, hmat0, hle0, hge0⟩
    let emb : Fin (2 * r) ↪ Fin (2 * r + 1) := Fin.castSuccEmb
    let cprev : Fin (2 * r + 1) := ⟨2 * r - 1, by omega⟩
    let clast : Fin (2 * r + 1) := ⟨2 * r, by omega⟩
    have hne : cprev ≠ clast := by
      intro h; have := congrArg Fin.val h; dsimp [cprev, clast] at this; omega
    let lastLayer : LayeredCircuit cliffordGateSet (2 * r + 1) :=
      LayeredCircuit.single [cnotPlaced cprev clast hne]
        ⟨fun g hg => by rw [List.mem_singleton.mp hg]; exact cnotPlaced_mem_cliffordGateSet _ _ _,
         fun g₁ h1 g₂ h2 => by
          rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]⟩
    let C := (C0.embed emb).append lastLayer
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · simp [C, lastLayer, hd0]
    · apply unitary_eq_of_eval_ket
      intro x
      simp only [C, lastLayer, LayeredCircuit.matrix_append, LayeredCircuit.matrix_single,
        LayeredCircuit.matrix_embed, hmat0, prefixSumUnitary_eq_linearPerm, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul, unitaryEquiv_mul, cnotPlaced_eq_linearPerm_transvection,
        place_linearPermUnitary_eval_ket, linearPermUnitary_eval_ket]
      have hlast : ∀ (y : Fin (2 * r + 1) → Bool) (i : Fin (2 * r + 1)),
          applyBinMat (transvectionGL cprev clast hne).val y i =
            if i = clast then (y clast ^^ y cprev) else y i := by
        intro y i
        rw [applyBinMat_transvectionGL]
        by_cases hit : i = clast
        · subst hit; simp
        · simp [hit]
      congr 1
      funext i
      rw [hlast]
      apply boolToZMod2.injective
      have hmid : ∀ j : Fin (2 * r + 1), j ≠ clast →
          boolToZMod2 ((fun j =>
            if h : ∃ k : Fin (2 * r), emb k = j then
              applyBinMat (prefixSumGL (2 * r)).val (x ∘ emb) h.choose
            else x j) j) =
          ∑ k : Fin (2 * r + 1), if k ≤ j then boolToZMod2 (x k) else 0 := by
        intro j hj
        have hjlt : j.val < 2 * r := by
          have : j.val ≠ 2 * r := fun h => hj (Fin.ext h)
          omega
        have hex : ∃ k : Fin (2 * r), emb k = j := ⟨⟨j.val, hjlt⟩, Fin.ext rfl⟩
        have hch : hex.choose = ⟨j.val, hjlt⟩ := emb.injective hex.choose_spec
        dsimp only
        rw [dite_eq_left hex, hch, applyBinMat_apply, prefixSumGL_val]
        simp only [mulVec, dotProduct, prefixSumMatrix_apply, vecToZMod2_apply]
        symm
        rw [Fin.sum_univ_castSucc]
        have hnot : ¬(Fin.last (2 * r) ≤ j) := by rw [Fin.le_iff_val_le_val]; simp; omega
        rw [ite_eq_right hnot, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hiff : k.castSucc ≤ j ↔ k ≤ ⟨j.val, hjlt⟩ := by
          rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; rfl
        by_cases hk : k ≤ ⟨j.val, hjlt⟩
        · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk, one_mul]; rfl
        · rw [ite_eq_right (fun h => hk (hiff.mp h)), ite_eq_right hk, zero_mul]
      rw [applyBinMat_apply, prefixSumGL_val (2 * r + 1)]
      simp only [mulVec, dotProduct, prefixSumMatrix_apply, vecToZMod2_apply]
      have hrhs : (∑ k : Fin (2 * r + 1),
          (if k ≤ i then (1 : ZMod 2) else 0) * boolToZMod2 (x k)) =
          ∑ k : Fin (2 * r + 1), if k ≤ i then boolToZMod2 (x k) else 0 := by
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hrhs]
      by_cases hi : i = clast
      · subst hi
        rw [ite_eq_left rfl, boolToZMod2_xor, hmid cprev hne]
        have hno : ¬∃ k : Fin (2 * r), emb k = clast := by
          rintro ⟨k, hk⟩; have := congrArg Fin.val hk
          have h1 : (emb k).val = k.val := rfl
          have h2 : clast.val = 2 * r := rfl
          omega
        rw [dite_eq_right hno]
        symm
        rw [Fin.sum_univ_castSucc, add_comm]
        have hlast_le : Fin.last (2 * r) ≤ clast := le_rfl
        have hlast_eq : Fin.last (2 * r) = clast := rfl
        rw [ite_eq_left hlast_le, hlast_eq]
        congr 1
        rw [Fin.sum_univ_castSucc]
        have hnot : ¬(Fin.last (2 * r) ≤ cprev) := by
          rw [Fin.le_iff_val_le_val]
          have h1 : (Fin.last (2 * r)).val = 2 * r := rfl
          have h2 : cprev.val = 2 * r - 1 := rfl
          omega
        rw [ite_eq_right hnot, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : k.castSucc ≤ clast := by
          rw [Fin.le_iff_val_le_val]
          have ha : k.castSucc.val = k.val := rfl
          have hb : clast.val = 2 * r := rfl
          omega
        have h2 : k.castSucc ≤ cprev := by
          rw [Fin.le_iff_val_le_val]
          have ha : k.castSucc.val = k.val := rfl
          have hb : cprev.val = 2 * r - 1 := rfl
          omega
        simp [h1, h2]
      · rw [ite_eq_right hi, hmid i hi]
    · simp only [C, lastLayer, LayeredCircuit.size_append, LayeredCircuit.size_embed,
        LayeredCircuit.size_single, List.length_singleton]
      have hlog : Nat.log 2 (2 * r) ≤ Nat.log 2 (2 * r + 1) := Nat.log_mono_right (by omega)
      have hmul : 4 * (2 * r) * (Nat.log 2 (2 * r) + 1) ≤
          4 * (2 * r + 1) * (Nat.log 2 (2 * r + 1) + 1) := by
        apply Nat.mul_le_mul <;> omega
      omega
    · intro h17
      simp only [C, lastLayer, LayeredCircuit.size_append, LayeredCircuit.size_embed,
        LayeredCircuit.size_single, List.length_singleton]
      have hge := hge0 (by omega)
      have hlog : Nat.log 2 (2 * r + 1) ≤ Nat.log 2 (2 * r) + 1 := by
        have hlt : 2 * r + 1 < 2 ^ (Nat.log 2 (2 * r) + 2) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * r)
          have hpow : 2 ^ (Nat.log 2 (2 * r) + 2) = 2 * 2 ^ (Nat.log 2 (2 * r) + 1) := by ring
          omega
        have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega)).mpr hlt
        omega
      have hlog_pos : 4 ≤ Nat.log 2 (2 * r) := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; omega
      have hstep : (2 * r + 1) * Nat.log 2 (2 * r + 1) ≤ 2 * (2 * r * Nat.log 2 (2 * r)) := by
        have h1 : (2 * r + 1) * (Nat.log 2 (2 * r) + 1) ≤ 2 * (2 * r * Nat.log 2 (2 * r)) := by
          nlinarith
        exact le_trans (Nat.mul_le_mul_left _ hlog) h1
      omega

/-- Theorem 1 (`thm:prefix-sum`): combined statement for all `n ∈ ℕ`.
For even `n`, Prefix Sum has commutative depth `16`; for odd `n`, commutative depth `17`;
and in both cases the circuit size is `Θ(n log n)`. -/
theorem thm_prefix_sum (n : ℕ) :
    ∃ C : LayeredCircuit cliffordGateSet n,
      C.depth = (if Even n then 16 else 17) ∧
      C.matrix = prefixSumUnitary n ∧
      C.size ≤ 4 * n * (Nat.log 2 n + 1) + 12 * n + 1 ∧
      (17 ≤ n → n * Nat.log 2 n ≤ 256 * C.size) := by
  by_cases hn : Even n
  · rcases thm_prefix_sum_even n hn with ⟨C, hd, hmat, hle, hge⟩
    exact ⟨C, by simp [hn, hd], hmat, by omega, fun h17 => by have := hge (by omega); omega⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rcases thm_prefix_sum_odd n hodd with ⟨C, hd, hmat, hle, hge⟩
    exact ⟨C, by simp [hn, hd], hmat, hle, hge⟩

end Papers.arxiv_2510_04921

