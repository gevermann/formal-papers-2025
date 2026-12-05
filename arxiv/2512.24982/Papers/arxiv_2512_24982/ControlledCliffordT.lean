module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.ControlledTLayer

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Controlled Clifford+T Circuits with Constant `T`-Depth Overhead (Theorem 6)

This module proves **Theorem 6 (`thm:cliffordt`)** of `arXiv:2512.24982`: any `n`-qubit (`n ≥ 4`)
Clifford+T circuit `C` of `T`-depth `D` and `T`-count `k` can be controlled over `cliffordTGateSet`
without ancillas with `T`-depth `≤ 336 * D + 67` and `T`-count `≤ 106 * k + 37 * n`.

## Main results

- `controlled_cliffordT_constant_overhead` (**Theorem 6**, `thm:cliffordt`).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Theorem 6 (`thm:cliffordt`): Controlling any Clifford+T circuit with constant overhead -/

private lemma exists_clifford_inv_circ {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) :
    ∃ Cinv : Circuit n, Circuit.IsOver cliffordGateSet Cinv ∧ Cinv.matrix = C.matrix⁻¹ := by
  induction C with
  | nil => exact ⟨[], isOver_nil _, by simp⟩
  | cons g C ih =>
    obtain ⟨Cinv, hCinv_over, hCinv_mat⟩ := ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg'))
    have hg := hC g List.mem_cons_self
    have hg_inv : ∃ Cg : Circuit n, Circuit.IsOver cliffordGateSet Cg ∧
        Cg.matrix = g.matrix⁻¹ := by
      rcases eq_placedClifford_of_mem_clifford hg with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, t, hct, rfl⟩
      · refine ⟨[placedH q], isOver_cons (placedH_mem_clifford q) (isOver_nil _), ?_⟩
        rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedH_matrix]
        apply eq_inv_of_mul_eq_one_left
        have hH2 : Gate.hadamard * Gate.hadamard = 1 := by
          apply Subtype.ext; ext y w
          have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
            rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ u : Fin 1 → Bool, f u =
              f (fun _ ↦ false) + f (fun _ ↦ true) := by
            intro f
            let e : Bool ≃ (Fin 1 → Bool) :=
              { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0,
                left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
            rw [← Fintype.sum_equiv e (fun b ↦ f (e b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
            rfl
          rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply, hsum1]
          simp only [Gate.hadamard_apply]
          have hyw : y = w ↔ y 0 = w 0 :=
            ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
          rw [if_congr hyw rfl rfl]
          cases y 0 <;> cases w 0 <;> simp <;> ring_nf <;> rw [hsq] <;> ring
        rw [← map_mul, hH2, map_one]
      · refine ⟨circuitSdg q, circuitSdg_isOver _, ?_⟩
        rw [circuitSdg_matrix, placedS_matrix]
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, phaseSdg_mul_phaseS, map_one]
      · refine ⟨[placedCNOT c t hct],
          isOver_cons (placedCNOT_mem_clifford c t hct) (isOver_nil _), ?_⟩
        rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedCNOT_matrix]
        apply eq_inv_of_mul_eq_one_left
        have hC2 : Gate.cnot * Gate.cnot = 1 := by
          apply Subtype.ext; ext y w
          rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
            Finset.sum_eq_single (Function.update w 1 (w 1 ^^ w 0))]
          · simp only [Gate.cnot_apply, ↓reduceIte, mul_one, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            have hinv : Function.update (Function.update w 1 (w 1 ^^ w 0)) 1
                ((w 1 ^^ w 0) ^^ w 0) = w := by
              funext i; fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
            rw [hinv]
          · intro u _ hu; rw [Gate.cnot_apply u w, ite_eq_right hu, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [← map_mul, hC2, map_one]
    obtain ⟨Cg, hCg_over, hCg_mat⟩ := hg_inv
    exact ⟨Cinv ++ Cg, isOver_append hCinv_over hCg_over, by
      rw [Circuit.matrix_append, hCg_mat, hCinv_mat, Circuit.matrix_cons, _root_.mul_inv_rev]⟩

/-- Block-diagonal `(n + 1)`-qubit unitary: acts as `U₀` when control wire `0` is `false`, and
as `U₁` when control wire `0` is `true`. -/
private lemma blockCtrl_mul_apply {n : ℕ}
    (U₀ U₁ : unitaryGroup (Fin n → Bool) ℂ) (W : unitaryGroup (Fin (n + 1) → Bool) ℂ)
    (hW : ∀ y x : Fin (n + 1) → Bool, (W : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 then U₁.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else U₀.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
      else 0)
    (V : unitaryGroup (Fin n → Bool) ℂ) :
    place (wire1 (0 : Fin (n + 1))) Gate.not * controlledUnitary V *
        place (wire1 (0 : Fin (n + 1))) Gate.not * W =
      if V = U₀⁻¹ then controlledUnitary U₁ else
        place (wire1 (0 : Fin (n + 1))) Gate.not * controlledUnitary V *
          place (wire1 (0 : Fin (n + 1))) Gate.not * W := by
  split_ifs with hV
  · subst hV
    have hX0 : ∀ a b : Fin (n + 1) → Bool,
        (place (wire1 (0 : Fin (n + 1))) Gate.not : Matrix _ _ ℂ) a b =
          if a = Function.update b 0 (!b 0) then 1 else 0 := fun a b ↦ by
      rw [place_apply, Gate.not_apply]
      have hiff : ((∀ j : Fin (n + 1), (¬∃ i : Fin 1, wire1 (0 : Fin (n + 1)) i = j) → a j = b j) ∧
          a ∘ wire1 (0 : Fin (n + 1)) = fun _ ↦ !(b ∘ wire1 (0 : Fin (n + 1))) 0) ↔
          a = Function.update b 0 (!b 0) := by
        constructor
        · rintro ⟨hoff, hon⟩; funext j
          refine Fin.cases ?_ (fun j' ↦ ?_) j
          · have h0 := congrFun hon 0; simpa [Function.comp_apply, wire1_apply] using h0
          · rw [Function.update_of_ne (Fin.succ_ne_zero j')]
            exact hoff j'.succ (by
              rintro ⟨i, hi⟩
              rw [Fin.eq_zero i, wire1_apply] at hi
              exact Fin.succ_ne_zero j' hi.symm)
        · intro h; subst h
          refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
          · have hj0 : j ≠ 0 := fun h0 ↦ hj ⟨0, h0.symm⟩
            simp [Function.update_of_ne hj0]
          · simp [Fin.eq_zero i, wire1_apply, Function.comp_apply, Function.update_self]
      rw [← ite_and, if_congr hiff rfl rfl]
    have hanti : ∀ a b : Fin (n + 1) → Bool,
        ((place (wire1 (0 : Fin (n + 1))) Gate.not * controlledUnitary U₀⁻¹ *
          place (wire1 (0 : Fin (n + 1))) Gate.not : unitaryGroup _ ℂ) : Matrix _ _ ℂ) a b =
        if a 0 = b 0 then
          if b 0 then (if a ∘ Fin.succ = b ∘ Fin.succ then 1 else 0)
          else (U₀⁻¹).1 (a ∘ Fin.succ) (b ∘ Fin.succ)
        else 0 := fun a b ↦ by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
        Finset.sum_eq_single (Function.update b 0 (!b 0))]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update a 0 (!a 0))]
        · rw [hX0, hX0, controlledUnitary_apply]
          have ha_inv : a = Function.update (Function.update a 0 (!a 0)) 0
              (!(Function.update a 0 (!a 0) 0)) := by
            funext j; refine Fin.cases (by simp) (fun j' ↦ by simp) j
          rw [ite_eq_left ha_inv, ite_eq_left rfl, one_mul, mul_one]
          have h0_iff :
              Function.update a 0 (!a 0) 0 = Function.update b 0 (!b 0) 0 ↔ a 0 = b 0 := by
            simp
          have hsucc_a : Function.update a 0 (!a 0) ∘ Fin.succ = a ∘ Fin.succ := by
            funext j; simp [Function.comp_apply]
          have hsucc_b : Function.update b 0 (!b 0) ∘ Fin.succ = b ∘ Fin.succ := by
            funext j; simp [Function.comp_apply]
          rw [if_congr h0_iff rfl rfl, hsucc_a, hsucc_b, Function.update_self]
          by_cases h0 : a 0 = b 0
          · rw [ite_eq_left h0, ite_eq_left h0]; cases b 0 <;> simp
          · rw [ite_eq_right h0, ite_eq_right h0]
        · intro z _ hz
          have hne : a ≠ Function.update z 0 (!z 0) := fun h ↦ hz (by
            funext j; refine Fin.cases ?_ (fun j' ↦ ?_) j
            · have := congrFun h 0; simp at this; cases a 0 <;> cases z 0 <;> simp_all
            · have := congrFun h j'.succ; simpa using this.symm)
          rw [hX0, ite_eq_right hne, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hz; rw [hX0, ite_eq_right hz, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, controlledUnitary_apply]
    simp_rw [hanti, hW]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0]
      let lift : (Fin n → Bool) → Fin (n + 1) → Bool := fun v ↦ Fin.cases (x 0) v
      have hlift_inj : Function.Injective lift := fun v₁ v₂ h ↦ funext fun j ↦ by
        simpa [lift] using congrFun h j.succ
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
        cases hx0 : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsum_eq :
              (∑ v : Fin n → Bool,
                (if y 0 = lift v 0 then
                  if lift v 0 = true then if y ∘ Fin.succ = lift v ∘ Fin.succ then 1 else 0
                  else (U₀⁻¹).1 (y ∘ Fin.succ) (lift v ∘ Fin.succ)
                else 0) *
                (if lift v 0 = false then U₀.1 (lift v ∘ Fin.succ) (x ∘ Fin.succ) else 0)) =
              ∑ v : Fin n → Bool, (U₀⁻¹).1 (y ∘ Fin.succ) v * U₀.1 v (x ∘ Fin.succ) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hs : lift v ∘ Fin.succ = v := funext fun _ ↦ rfl
            have h0v : lift v 0 = false := hx0
            simp [hs, h0v, h0, hx0]
          rw [hsum_eq, ← Matrix.mul_apply, ← Submonoid.coe_mul, inv_mul_cancel,
            OneMemClass.coe_one, Matrix.one_apply]
        · simp only [↓reduceIte]
          have hsum_eq :
              (∑ v : Fin n → Bool,
                (if y 0 = lift v 0 then
                  if lift v 0 = true then if y ∘ Fin.succ = lift v ∘ Fin.succ then 1 else 0
                  else (U₀⁻¹).1 (y ∘ Fin.succ) (lift v ∘ Fin.succ)
                else 0) *
                (if lift v 0 = true then U₁.1 (lift v ∘ Fin.succ) (x ∘ Fin.succ) else 0)) =
              ∑ v : Fin n → Bool, if y ∘ Fin.succ = v then U₁.1 v (x ∘ Fin.succ) else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hs : lift v ∘ Fin.succ = v := funext fun _ ↦ rfl
            have h0v : lift v 0 = true := hx0
            simp [hs, h0v, h0, hx0]
          rw [hsum_eq, Finset.sum_eq_single (y ∘ Fin.succ)]
          · simp
          · intro v _ hv; simp [Ne.symm hv]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hz
        have hz0 : z 0 ≠ x 0 := by
          intro hzx; apply hz; rw [Finset.mem_image]
          refine ⟨z ∘ Fin.succ, Finset.mem_univ _, ?_⟩
          funext j; exact Fin.cases hzx.symm (fun _ ↦ rfl) j
        rw [ite_eq_right hz0, mul_zero]
    · rw [ite_eq_right h0]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzx : z 0 = x 0
      · have hyz : y 0 ≠ z 0 := fun h ↦ h0 (h.trans hzx)
        rw [ite_eq_right hyz, zero_mul]
      · rw [ite_eq_right hzx, mul_zero]
  · rfl

/-- **Theorem 6 (`thm:cliffordt`)**: Given any `n`-qubit (`n ≥ 4`) Clifford+T circuit `C`, its
controlled version `c(C)` can be implemented over `cliffordTGateSet` without ancillas with
`T`-depth `≤ 336 * tDepth C + 67` and `T`-count `≤ 106 * tCount C + 37 * n` (i.e., `O(D)`
`T`-depth and `O(C + n)` `T`-count). -/
theorem controlled_cliffordT_constant_overhead {n : ℕ} (hn : 4 ≤ n) {C : Circuit n}
    (hC : Circuit.IsOver cliffordTGateSet C) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordTGateSet W ∧
      Circuit.matrix W = controlledUnitary C.matrix ∧
      tDepth W ≤ 336 * tDepth C + 67 ∧
      tCount W ≤ 106 * tCount C + 37 * n := by
  let D : ℕ := tDepth C
  obtain ⟨cliff, tLayers, hcliff_over, hsum_cards, hC_mat⟩ := exists_cliffordT_layered_decomp hC
  -- Build ancilla-free controlled `T`-layer circuits `WT i` for each `i : Fin D`.
  have hWT_ex (i : Fin D) := controlled_phaseT_subset_no_ancilla hn (tLayers i)
  choose WT hWT_over hWT_mat hWT_dep hWT_cnt using hWT_ex
  -- Build the interleaved body `W_body = C_0, c(T_0), C_1, c(T_1), ..., c(T_{D-1}), C_D`.
  let W_body : Circuit (n + 1) :=
    (cliff 0).mapWires (targetEmb n) ++
      ((List.finRange D).map fun i ↦ WT i ++ (cliff i.succ).mapWires (targetEmb n)).flatten
  -- Uncontrolled Clifford product `V = C_D * ... * C_0` (what `W_body` executes when control = 0).
  let V_circ : Circuit n :=
    cliff 0 ++ ((List.finRange D).map fun i ↦ cliff i.succ).flatten
  have hV_over : Circuit.IsOver cliffordGateSet V_circ := by
    refine isOver_append (hcliff_over 0) ?_
    intro g hg
    obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
    exact hcliff_over i.succ g hgL
  obtain ⟨Vinv_circ, hVinv_over, hVinv_mat⟩ := exists_clifford_inv_circ hV_over
  obtain ⟨W_Vinv, hWVinv_over, hWVinv_mat, hWVinv_dep, hWVinv_cnt⟩ :=
    controlled_clifford_constant_depth_tight (by omega : 1 ≤ n) hVinv_over
  -- Full circuit: `W_body ++ circuitX 0 ++ W_Vinv ++ circuitX 0`.
  let W : Circuit (n + 1) :=
    W_body ++ circuitX (0 : Fin (n + 1)) ++ W_Vinv ++ circuitX (0 : Fin (n + 1))
  have hcl_to_ct : ∀ {E : Circuit n}, Circuit.IsOver cliffordGateSet E →
      Circuit.IsOver cliffordTGateSet (E.mapWires (targetEmb n)) := fun hE ↦
    isOver_mapWires _ (isOver_mono cliffordGateSet_subset_cliffordT hE)
  have hcl_dep0 : ∀ {E : Circuit n}, Circuit.IsOver cliffordGateSet E →
      gateDepth tOnlySet (E.mapWires (targetEmb n)) = 0 := fun hE ↦ by
    rw [gateDepth_mapWires]; exact gateDepth_eq_zero_of_disjoint hE disjoint_clifford_tOnly
  have hcl_cnt0 : ∀ {E : Circuit n}, Circuit.IsOver cliffordGateSet E →
      gateCount tOnlySet (E.mapWires (targetEmb n)) = 0 := fun hE ↦ by
    rw [gateCount_mapWires]; exact gateCount_eq_zero_of_disjoint hE disjoint_clifford_tOnly
  have hW_body_over : Circuit.IsOver cliffordTGateSet W_body := by
    refine isOver_append (hcl_to_ct (hcliff_over 0)) ?_
    intro g hg
    obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
    exact isOver_append (hWT_over i) (hcl_to_ct (hcliff_over i.succ)) g hgL
  have hX0_over : Circuit.IsOver cliffordTGateSet (circuitX (0 : Fin (n + 1))) :=
    isOver_mono cliffordGateSet_subset_cliffordT (circuitX_isOver _)
  have hW_over : Circuit.IsOver cliffordTGateSet W :=
    isOver_append (isOver_append (isOver_append hW_body_over hX0_over) hWVinv_over) hX0_over
  -- Show `W_body.matrix` is block-diagonal: `V_circ.matrix` on `|0⟩`, `C.matrix` on `|1⟩`!
  have hblock_mul : ∀ {U₀ U₁ U₀' U₁' : unitaryGroup (Fin n → Bool) ℂ}
      {M M' : unitaryGroup (Fin (n + 1) → Bool) ℂ},
      (∀ y x, (M : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          if x 0 then U₁.1 (y ∘ Fin.succ) (x ∘ Fin.succ) else U₀.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else 0) →
      (∀ y x, (M' : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          if x 0 then U₁'.1 (y ∘ Fin.succ) (x ∘ Fin.succ) else U₀'.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else 0) →
      ∀ y x, ((M * M' : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          if x 0 then (U₁ * U₁').1 (y ∘ Fin.succ) (x ∘ Fin.succ)
          else (U₀ * U₀').1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else 0 := by
    intro U₀ U₁ U₀' U₁' M M' hM hM' y x
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [hM, hM']
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0]
      let lift : (Fin n → Bool) → Fin (n + 1) → Bool := fun v ↦ Fin.cases (x 0) v
      have hlift_inj : Function.Injective lift := fun v₁ v₂ h ↦ funext fun j ↦ by
        simpa [lift] using congrFun h j.succ
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
        cases hx0 : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hs : lift v ∘ Fin.succ = v := funext fun _ ↦ rfl
          have h0v : lift v 0 = false := hx0
          simp [hs, h0v, h0, hx0]
        · simp only [↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hs : lift v ∘ Fin.succ = v := funext fun _ ↦ rfl
          have h0v : lift v 0 = true := hx0
          simp [hs, h0v, h0, hx0]
      · intro z _ hz
        have hz0 : z 0 ≠ x 0 := by
          intro hzx; apply hz; rw [Finset.mem_image]
          refine ⟨z ∘ Fin.succ, Finset.mem_univ _, ?_⟩
          funext j; exact Fin.cases hzx.symm (fun _ ↦ rfl) j
        rw [ite_eq_right hz0, mul_zero]
    · rw [ite_eq_right h0]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzx : z 0 = x 0
      · have hyz : y 0 ≠ z 0 := fun h ↦ h0 (h.trans hzx)
        rw [ite_eq_right hyz, zero_mul]
      · rw [ite_eq_right hzx, mul_zero]
  have hplace_block : ∀ (U : unitaryGroup (Fin n → Bool) ℂ) (y x : Fin (n + 1) → Bool),
      (place (targetEmb n) U : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          if x 0 then U.1 (y ∘ Fin.succ) (x ∘ Fin.succ) else U.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else 0 := fun U y x ↦ by
    rw [place_apply]
    have hiff : (∀ j : Fin (n + 1), (¬∃ i : Fin n, targetEmb n i = j) → y j = x j) ↔ y 0 = x 0 := by
      constructor
      · intro h; exact h 0 (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
      · intro h0 j hj
        cases j using Fin.cases with
        | zero => exact h0
        | succ j' => exact absurd ⟨j', rfl⟩ hj
    rw [if_congr hiff rfl rfl]
    by_cases h0 : y 0 = x 0
    · rw [ite_eq_left h0, ite_eq_left h0]; cases x 0 <;> rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
  have hctrl_block : ∀ (U : unitaryGroup (Fin n → Bool) ℂ) (y x : Fin (n + 1) → Bool),
      (controlledUnitary U : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          if x 0 then U.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
          else (1 : unitaryGroup (Fin n → Bool) ℂ).1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else 0 := fun U y x ↦ by
    rw [controlledUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hstep_block : ∀ (L : List (Fin D)) (U₀ U₁ : unitaryGroup (Fin n → Bool) ℂ)
      (B : Circuit (n + 1)),
      (∀ y x : Fin (n + 1) → Bool, (B.matrix : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          if x 0 then U₁.1 (y ∘ Fin.succ) (x ∘ Fin.succ) else U₀.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else 0) →
      ∀ y x : Fin (n + 1) → Bool,
        ((Circuit.matrix (B ++
          (L.map fun i ↦ WT i ++ (cliff i.succ).mapWires (targetEmb n)).flatten)) :
            Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          if x 0 then
            (L.foldl (fun U (i : Fin D) ↦ (cliff i.succ).matrix *
              Circuit.matrix ((tLayers i).toList.map placedT) * U) U₁).1
                (y ∘ Fin.succ) (x ∘ Fin.succ)
          else
            (L.foldl (fun U (i : Fin D) ↦ (cliff i.succ).matrix * U) U₀).1
              (y ∘ Fin.succ) (x ∘ Fin.succ)
        else 0 := by
    intro L; induction L with
    | nil => intro U₀ U₁ B hB y x; simpa using hB y x
    | cons i L ih =>
      intro U₀ U₁ B hB y x
      have hreassoc : B ++ ((i :: L).map fun j ↦
          WT j ++ (cliff j.succ).mapWires (targetEmb n)).flatten =
          (B ++ WT i ++ (cliff i.succ).mapWires (targetEmb n)) ++
            (L.map fun j ↦ WT j ++ (cliff j.succ).mapWires (targetEmb n)).flatten := by
        simp [List.append_assoc]
      rw [hreassoc]
      have hB1 : ∀ y' x' : Fin (n + 1) → Bool,
          ((Circuit.matrix (B ++ WT i)) : Matrix _ _ ℂ) y' x' =
          if y' 0 = x' 0 then
            if x' 0 then
              (Circuit.matrix ((tLayers i).toList.map placedT) * U₁).1
                (y' ∘ Fin.succ) (x' ∘ Fin.succ)
            else U₀.1 (y' ∘ Fin.succ) (x' ∘ Fin.succ)
          else 0 := fun y' x' ↦ by
        rw [Circuit.matrix_append, hWT_mat i]
        simpa [one_mul] using hblock_mul (hctrl_block _) hB y' x'
      have hB2 : ∀ y' x' : Fin (n + 1) → Bool,
          ((Circuit.matrix (B ++ WT i ++ (cliff i.succ).mapWires (targetEmb n))) :
            Matrix _ _ ℂ) y' x' =
          if y' 0 = x' 0 then
            if x' 0 then
              ((cliff i.succ).matrix *
                Circuit.matrix ((tLayers i).toList.map placedT) * U₁).1
                  (y' ∘ Fin.succ) (x' ∘ Fin.succ)
            else ((cliff i.succ).matrix * U₀).1 (y' ∘ Fin.succ) (x' ∘ Fin.succ)
          else 0 := fun y' x' ↦ by
        rw [Circuit.matrix_append, circuit_matrix_mapWires_eq_place]
        simpa [mul_assoc] using hblock_mul (hplace_block (cliff i.succ).matrix) hB1 y' x'
      simpa only [List.foldl_cons] using
        ih ((cliff i.succ).matrix * U₀)
          ((cliff i.succ).matrix * Circuit.matrix ((tLayers i).toList.map placedT) * U₁)
          (B ++ WT i ++ (cliff i.succ).mapWires (targetEmb n)) hB2 y x
  have hV_fold : V_circ.matrix =
      (List.finRange D).foldl (fun U i ↦ (cliff i.succ).matrix * U) (cliff 0).matrix := by
    have haux : ∀ (L : List (Fin D)) (C0 : Circuit n),
        Circuit.matrix (C0 ++ (L.map fun i ↦ cliff i.succ).flatten) =
          L.foldl (fun U i ↦ (cliff i.succ).matrix * U) C0.matrix := by
      intro L; induction L with
      | nil => intro C0; simp
      | cons i L ih =>
        intro C0
        have hre : C0 ++ ((i :: L).map fun j ↦ cliff j.succ).flatten =
            (C0 ++ cliff i.succ) ++ (L.map fun j ↦ cliff j.succ).flatten := by
          simp [List.append_assoc]
        rw [hre, ih (C0 ++ cliff i.succ), Circuit.matrix_append, List.foldl_cons]
    exact haux (List.finRange D) (cliff 0)
  have hW_body_block : ∀ y x : Fin (n + 1) → Bool, (W_body.matrix : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 then C.matrix.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
        else V_circ.matrix.1 (y ∘ Fin.succ) (x ∘ Fin.succ)
      else 0 := by
    intro y x
    have h0 := hstep_block (List.finRange D) (cliff 0).matrix (cliff 0).matrix
      ((cliff 0).mapWires (targetEmb n)) (fun y' x' ↦ by
        rw [circuit_matrix_mapWires_eq_place]; exact hplace_block _ y' x') y x
    rw [← hV_fold, ← hC_mat] at h0
    exact h0
  have hW_mat : W.matrix = controlledUnitary C.matrix := by
    have h :=
      blockCtrl_mul_apply V_circ.matrix C.matrix W_body.matrix hW_body_block V_circ.matrix⁻¹
    simp only [↓reduceIte] at h
    rw [← h]
    simp only [W, Circuit.matrix_append, circuitX_matrix, hWVinv_mat, hVinv_mat, mul_assoc]
  -- Bound `tDepth W ≤ 336 * D + 67` and `tCount W ≤ 106 * tCount C + 37 * n`!
  have hX0_dep0 : gateDepth tOnlySet (circuitX (0 : Fin (n + 1))) = 0 :=
    gateDepth_eq_zero_of_disjoint (circuitX_isOver _) disjoint_clifford_tOnly
  have hX0_cnt0 : gateCount tOnlySet (circuitX (0 : Fin (n + 1))) = 0 :=
    gateCount_eq_zero_of_disjoint (circuitX_isOver _) disjoint_clifford_tOnly
  have hbody_dep : gateDepth tOnlySet W_body ≤ 336 * D := by
    have hflat_dep : ∀ L : List (Fin D),
        gateDepth tOnlySet ((L.map fun i ↦ WT i ++ (cliff i.succ).mapWires (targetEmb n)).flatten) ≤
          336 * L.length := by
      intro L; induction L with
      | nil => simp
      | cons i L ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_cons]
        have a1 := gateDepth_append_le tOnlySet
          (WT i ++ (cliff i.succ).mapWires (targetEmb n))
          ((L.map fun j ↦ WT j ++ (cliff j.succ).mapWires (targetEmb n)).flatten)
        have a2 := gateDepth_append_le tOnlySet (WT i) ((cliff i.succ).mapWires (targetEmb n))
        have hd1 : gateDepth tOnlySet (WT i) ≤ 336 := hWT_dep i
        have hd2 := hcl_dep0 (hcliff_over i.succ)
        omega
    have a0 := gateDepth_append_le tOnlySet ((cliff 0).mapWires (targetEmb n))
      (((List.finRange D).map fun i ↦ WT i ++ (cliff i.succ).mapWires (targetEmb n)).flatten)
    have hd0 := hcl_dep0 (hcliff_over 0)
    have hfl := hflat_dep (List.finRange D)
    simp only [List.length_finRange] at hfl
    dsimp only [W_body]; omega
  have hbody_cnt : gateCount tOnlySet W_body ≤ 106 * tCount C := by
    have hflat_cnt : ∀ L : List (Fin D),
        gateCount tOnlySet ((L.map fun i ↦ WT i ++ (cliff i.succ).mapWires (targetEmb n)).flatten) ≤
          106 * (L.map fun i ↦ (tLayers i).card).sum := by
      intro L; induction L with
      | nil => simp
      | cons i L ih =>
        simp only [List.map_cons, List.flatten_cons, List.sum_cons, gateCount_append]
        have hc1 : gateCount tOnlySet (WT i) ≤ 106 * (tLayers i).card := hWT_cnt i
        have hc2 := hcl_cnt0 (hcliff_over i.succ)
        omega
    have hfl := hflat_cnt (List.finRange D)
    have hsum : ((List.finRange D).map fun i ↦ (tLayers i).card).sum = tCount C := by
      rw [← Fin.sum_univ_def]; exact hsum_cards
    rw [hsum] at hfl
    simp only [W_body, gateCount_append, hcl_cnt0 (hcliff_over 0), zero_add]
    exact hfl
  have hW_dep : tDepth W ≤ 336 * tDepth C + 67 := by
    have a1 := gateDepth_append_le tOnlySet
      (W_body ++ circuitX (0 : Fin (n + 1)) ++ W_Vinv) (circuitX (0 : Fin (n + 1)))
    have a2 := gateDepth_append_le tOnlySet (W_body ++ circuitX (0 : Fin (n + 1))) W_Vinv
    have a3 := gateDepth_append_le tOnlySet W_body (circuitX (0 : Fin (n + 1)))
    change gateDepth tOnlySet W ≤ 336 * D + 67
    change gateDepth tOnlySet W_Vinv ≤ 67 at hWVinv_dep
    dsimp only [W]; omega
  have hW_cnt : tCount W ≤ 106 * tCount C + 37 * n := by
    change gateCount tOnlySet W ≤ 106 * tCount C + 37 * n
    change gateCount tOnlySet W_Vinv ≤ 37 * n at hWVinv_cnt
    simp only [W, gateCount_append, hX0_cnt0]
    omega
  exact ⟨W, hW_over, hW_mat, hW_dep, hW_cnt⟩

end Papers.arxiv_2512_24982
