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

public import Papers.arxiv_2506_16964.UnaryToBinary
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General QSP Building Blocks (Uniformly Controlled Rotations & Unary Tree Prep)

This module provides the zero-ancilla building blocks for `GeneralQSP.lean`:

1. `ucRy`, `ucRz`, `ctrlUcDiag`: zero-ancilla recursive uniformly controlled `R_y`, `R_z`, and
   controlled diagonal phase circuits of size `O(2^k)`.
2. `ctrlQspZeroAncilla`: single-controlled `q`-qubit arbitrary state preparation in `≤ 12 * 2^q`
   elementary gates and zero ancillas.
3. `unaryTreePrep`: zero-ancilla binary-tree unary state preparation of `∑_u β_u |e_u⟩` in
   `≤ 5 * (L - 1)` elementary gates and depth `≤ 5 * ⌈log₂ L⌉`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

/-! ### Angle helper and `cnot` conjugation on single-qubit gates -/

private noncomputable def splitAngle (a b : ℝ) : ℝ :=
  if a ^ 2 + b ^ 2 = 0 then 0 else 2 * Real.arccos (a / Real.sqrt (a ^ 2 + b ^ 2))

private theorem splitAngle_cos_sin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (splitAngle a b / 2) = a ∧
    Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (splitAngle a b / 2) = b := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [splitAngle, ha0, hb0]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    have hle1 : a / r ≤ 1 := by
      rw [div_le_one hr_pos]
      have : a ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b]
      nlinarith [sq_nonneg (r - a)]
    have hge0 : 0 ≤ a / r := div_nonneg ha hr_pos.le
    have hge_neg1 : -1 ≤ a / r := by linarith
    have hdiv : splitAngle a b / 2 = Real.arccos (a / r) := by
      simp only [splitAngle, h0, ↓reduceIte]; ring
    rw [hdiv, Real.cos_arccos hge_neg1 hle1, Real.sin_arccos]
    refine ⟨mul_div_cancel₀ a hr_pos.ne', ?_⟩
    have hsub : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by
      field_simp [hr_pos.ne']
      linarith [hr_sq]
    rw [hsub, Real.sqrt_sq (div_nonneg hb hr_pos.le)]
    exact mul_div_cancel₀ b hr_pos.ne'

private theorem eval_singleGate_not_ket {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    Circuit.eval [singleGate Gate.not t] (ket x) = ket (Function.update x t (!x t)) := by
  rw [eval_singleGate_ket]
  have h1 : ∀ b c : Bool, Gate.not.1 (fun _ => b) (fun _ => c) = if b = !c then 1 else 0 := by
    intro b c
    change (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) = _
    rw [Gate.not_apply]
    have hiff : ((fun _ : Fin 1 => b) = fun _ => !c) ↔ b = !c :=
      ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    simp [hiff]
  rw [h1, h1]
  cases x t <;> simp

private theorem eval_cnot_singleGate_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (U : Gate 1)
    (x : Fin N → Bool) :
    Circuit.eval [cnotGate c t h] (Circuit.eval [singleGate U t] (ket x)) =
      if x c then Circuit.eval [singleGate (Gate.not * U) t] (ket x)
      else Circuit.eval [singleGate U t] (ket x) := by
  rw [eval_singleGate_ket, map_add, map_smul, map_smul,
    actsClassically_apply (actsClassically_cnotGate c t h),
    actsClassically_apply (actsClassically_cnotGate c t h),
    Function.update_of_ne h, Function.update_of_ne h]
  cases hxc : x c
  · simp [Function.update_idem]
  · simp only [↓reduceIte, Function.update_self, Bool.false_xor, Bool.true_xor,
      Function.update_idem]
    have hmerge := eval_singleGate_two U Gate.not t (ket x)
    have hsplit : [singleGate U t, singleGate Gate.not t] =
        [singleGate U t] ++ [singleGate Gate.not t] := rfl
    rw [hsplit, Circuit.eval_append, eval_singleGate_ket, map_add, map_smul, map_smul,
      eval_singleGate_not_ket, eval_singleGate_not_ket] at hmerge
    simpa [Function.update_idem] using hmerge

/-! ### Uniformly controlled `R_y`, `R_z`, and controlled diagonal phases -/

private theorem nodup_tail_cons {α : Type*} {t c : α} {cs : List α}
    (hnd : (t :: c :: cs).Nodup) : (t :: cs).Nodup := by
  rw [List.nodup_cons] at hnd ⊢
  exact ⟨fun hm => hnd.1 (List.mem_cons_of_mem c hm), (List.nodup_cons.mp hnd.2).2⟩

private theorem ne_of_nodup_cons_cons {α : Type*} {t c : α} {cs : List α}
    (hnd : (t :: c :: cs).Nodup) : c ≠ t := fun h =>
  (List.nodup_cons.mp hnd).1 (by simp [h])

/-- Zero-ancilla uniformly controlled `R_y` on controls `cs` and target `t`
(size `3 * 2^|cs| - 2`). -/
private noncomputable def ucRy {N : ℕ} :
    (cs : List (Fin N)) → (t : Fin N) → (t :: cs).Nodup → ((Fin N → Bool) → ℝ) → Circuit N
  | [], t, _, θ => [singleGate (gateRy (θ (fun _ => false))) t]
  | c :: cs', t, hnd, θ =>
    let θp : (Fin N → Bool) → ℝ := fun x =>
      (θ (Function.update x c false) + θ (Function.update x c true)) / 2
    let θm : (Fin N → Bool) → ℝ := fun x =>
      (θ (Function.update x c false) - θ (Function.update x c true)) / 2
    ucRy cs' t (nodup_tail_cons hnd) θp ++ [cnotGate c t (ne_of_nodup_cons_cons hnd)] ++
      ucRy cs' t (nodup_tail_cons hnd) θm ++ [cnotGate c t (ne_of_nodup_cons_cons hnd)]

private theorem ucRy_props {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : (Fin N → Bool) → ℝ) :
    IsElementary (ucRy cs t hnd θ) ∧
    (∀ w, CircuitTouches (ucRy cs t hnd θ) w → w ∈ t :: cs) ∧
    circuitSize (ucRy cs t hnd θ) + 2 = 3 * 2 ^ cs.length ∧
    ((∀ x y, (∀ c ∈ cs, x c = y c) → θ x = θ y) →
      ∀ x, Circuit.eval (ucRy cs t hnd θ) (ket x) =
        Circuit.eval [singleGate (gateRy (θ x)) t] (ket x)) := by
  induction cs generalizing θ with
  | nil =>
    refine ⟨isElementary_singleGate _ _, ?_, by simp [ucRy], ?_⟩
    · intro w hw; rw [ucRy, circuitTouches_singleGate_iff] at hw; simp [hw]
    · intro hθ x
      simp only [ucRy]
      rw [hθ (fun _ => false) x (fun _ hc => absurd hc (List.not_mem_nil))]
  | cons c cs' ih =>
    have hct : c ≠ t := ne_of_nodup_cons_cons hnd
    have hnd' : (t :: cs').Nodup := nodup_tail_cons hnd
    have hc_not : c ∉ cs' := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have ht_not : t ∉ cs' := (List.nodup_cons.mp hnd').1
    set θp : (Fin N → Bool) → ℝ := fun x =>
      (θ (Function.update x c false) + θ (Function.update x c true)) / 2
    set θm : (Fin N → Bool) → ℝ := fun x =>
      (θ (Function.update x c false) - θ (Function.update x c true)) / 2
    have hp := ih hnd' θp
    have hm := ih hnd' θm
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
        ⟨hp.1, isElementary_cnotGate c t hct⟩, hm.1⟩, isElementary_cnotGate c t hct⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with h13 | h4
      · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
        · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
          · rcases List.mem_cons.mp (hp.2.1 w h1) with rfl | hcs
            · simp
            · exact List.mem_cons_of_mem t (List.mem_cons_of_mem c hcs)
          · rcases (circuitTouches_cnotGate_iff c t hct w).mp h2 with rfl | rfl <;> simp
        · rcases List.mem_cons.mp (hm.2.1 w h3) with rfl | hcs
          · simp
          · exact List.mem_cons_of_mem t (List.mem_cons_of_mem c hcs)
      · rcases (circuitTouches_cnotGate_iff c t hct w).mp h4 with rfl | rfl <;> simp
    · simp only [ucRy, circuitSize_append, circuitSize_cons, circuitSize_nil, List.length_cons,
        pow_succ']
      have h1 : circuitSize (ucRy cs' t hnd' θp) + 2 = 3 * 2 ^ cs'.length := hp.2.2.1
      have h2 : circuitSize (ucRy cs' t hnd' θm) + 2 = 3 * 2 ^ cs'.length := hm.2.2.1
      dsimp only [θp, θm] at h1 h2
      omega
    · intro hθ x
      have hθp : ∀ y z, (∀ a ∈ cs', y a = z a) → θp y = θp z := fun y z hyz => by
        dsimp only [θp]
        have hEq : ∀ b : Bool, θ (Function.update y c b) = θ (Function.update z c b) := fun b =>
          hθ _ _ fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp
            · have hac : a ≠ c := fun h => by rw [h] at ha'; exact hc_not ha'
              simp [Function.update_of_ne hac, hyz a ha']
        rw [hEq false, hEq true]
      have hθm : ∀ y z, (∀ a ∈ cs', y a = z a) → θm y = θm z := fun y z hyz => by
        dsimp only [θm]
        have hEq : ∀ b : Bool, θ (Function.update y c b) = θ (Function.update z c b) := fun b =>
          hθ _ _ fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp
            · have hac : a ≠ c := fun h => by rw [h] at ha'; exact hc_not ha'
              simp [Function.update_of_ne hac, hyz a ha']
        rw [hEq false, hEq true]
      have hm_on_G : ∀ G : Gate 1,
          Circuit.eval (ucRy cs' t hnd' θm) (Circuit.eval [singleGate G t] (ket x)) =
            Circuit.eval [singleGate (gateRy (θm x) * G) t] (ket x) := fun G => by
        rw [eval_singleGate_ket, map_add, map_smul, map_smul, hm.2.2.2 hθm, hm.2.2.2 hθm]
        have hmf : θm (Function.update x t false) = θm x :=
          hθm _ _ fun a ha => Function.update_of_ne (fun h => by rw [h] at ha; exact ht_not ha) _ _
        have hmt : θm (Function.update x t true) = θm x :=
          hθm _ _ fun a ha => Function.update_of_ne (fun h => by rw [h] at ha; exact ht_not ha) _ _
        rw [hmf, hmt, ← map_smul, ← map_smul, ← map_add, ← eval_singleGate_ket]
        simpa [Circuit.eval_append] using (eval_singleGate_two G (gateRy (θm x)) t (ket x))
      simp only [ucRy, Circuit.eval_append]
      rw [hp.2.2.2 hθp x, eval_cnot_singleGate_ket]
      cases hxc : x c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hm_on_G, eval_cnot_singleGate_ket, hxc]
        simp only [Bool.false_eq_true, ↓reduceIte, gateRy_add]
        have hupd : Function.update x c false = x := by
          funext w; by_cases hw : w = c
          · subst hw; simp [hxc]
          · simp [Function.update_of_ne hw]
        have hsum : θm x + θp x = θ x := by dsimp only [θm, θp]; rw [hupd]; ring
        rw [hsum]
      · simp only [↓reduceIte]
        rw [hm_on_G, eval_cnot_singleGate_ket, hxc]
        simp only [↓reduceIte]
        have hupd : Function.update x c true = x := by
          funext w; by_cases hw : w = c
          · subst hw; simp [hxc]
          · simp [Function.update_of_ne hw]
        have hprod : Gate.not * (gateRy (θm x) * (Gate.not * gateRy (θp x))) = gateRy (θ x) := by
          calc Gate.not * (gateRy (θm x) * (Gate.not * gateRy (θp x)))
              = (Gate.not * gateRy (θm x) * Gate.not) * gateRy (θp x) := by simp [mul_assoc]
            _ = gateRy (-θm x) * gateRy (θp x) := by rw [not_mul_gateRy_mul_not]
            _ = gateRy (-θm x + θp x) := gateRy_add _ _
            _ = gateRy (θ x) := by congr 1; dsimp only [θm, θp]; rw [hupd]; ring
        rw [hprod]

/-- Zero-ancilla uniformly controlled `R_z` on controls `cs` and target `t`
(size `3 * 2^|cs| - 2`). -/
private noncomputable def ucRz {N : ℕ} :
    (cs : List (Fin N)) → (t : Fin N) → (t :: cs).Nodup → ((Fin N → Bool) → ℝ) → Circuit N
  | [], t, _, φ => [singleGate (gateRz (φ (fun _ => false))) t]
  | c :: cs', t, hnd, φ =>
    let φp : (Fin N → Bool) → ℝ := fun x =>
      (φ (Function.update x c false) + φ (Function.update x c true)) / 2
    let φm : (Fin N → Bool) → ℝ := fun x =>
      (φ (Function.update x c false) - φ (Function.update x c true)) / 2
    ucRz cs' t (nodup_tail_cons hnd) φp ++ [cnotGate c t (ne_of_nodup_cons_cons hnd)] ++
      ucRz cs' t (nodup_tail_cons hnd) φm ++ [cnotGate c t (ne_of_nodup_cons_cons hnd)]

private theorem ucRz_props {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (φ : (Fin N → Bool) → ℝ) :
    IsElementary (ucRz cs t hnd φ) ∧
    (∀ w, CircuitTouches (ucRz cs t hnd φ) w → w ∈ t :: cs) ∧
    circuitSize (ucRz cs t hnd φ) + 2 = 3 * 2 ^ cs.length ∧
    ((∀ x y, (∀ c ∈ cs, x c = y c) → φ x = φ y) →
      ActsDiagonally (ucRz cs t hnd φ)
        (fun x => if x t then Complex.exp (Complex.I * ↑(φ x / 2))
          else Complex.exp (Complex.I * ↑(-(φ x / 2))))) := by
  induction cs generalizing φ with
  | nil =>
    refine ⟨isElementary_singleGate _ _, ?_, by simp [ucRz], ?_⟩
    · intro w hw; rw [ucRz, circuitTouches_singleGate_iff] at hw; simp [hw]
    · intro hφ
      rw [actsDiagonally_iff]; intro x
      rw [ucRz, actsDiagonally_apply (actsDiagonally_gateRz _ t),
        hφ (fun _ => false) x (fun _ hc => absurd hc (List.not_mem_nil))]
  | cons c cs' ih =>
    have hct : c ≠ t := ne_of_nodup_cons_cons hnd
    have hnd' : (t :: cs').Nodup := nodup_tail_cons hnd
    have hc_not : c ∉ cs' := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have ht_not : t ∉ cs' := (List.nodup_cons.mp hnd').1
    set φp : (Fin N → Bool) → ℝ := fun x =>
      (φ (Function.update x c false) + φ (Function.update x c true)) / 2
    set φm : (Fin N → Bool) → ℝ := fun x =>
      (φ (Function.update x c false) - φ (Function.update x c true)) / 2
    have hp := ih hnd' φp
    have hm := ih hnd' φm
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
        ⟨hp.1, isElementary_cnotGate c t hct⟩, hm.1⟩, isElementary_cnotGate c t hct⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with h13 | h4
      · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
        · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
          · rcases List.mem_cons.mp (hp.2.1 w h1) with rfl | hcs
            · simp
            · exact List.mem_cons_of_mem t (List.mem_cons_of_mem c hcs)
          · rcases (circuitTouches_cnotGate_iff c t hct w).mp h2 with rfl | rfl <;> simp
        · rcases List.mem_cons.mp (hm.2.1 w h3) with rfl | hcs
          · simp
          · exact List.mem_cons_of_mem t (List.mem_cons_of_mem c hcs)
      · rcases (circuitTouches_cnotGate_iff c t hct w).mp h4 with rfl | rfl <;> simp
    · simp only [ucRz, circuitSize_append, circuitSize_cons, circuitSize_nil, List.length_cons,
        pow_succ']
      have h1 : circuitSize (ucRz cs' t hnd' φp) + 2 = 3 * 2 ^ cs'.length := hp.2.2.1
      have h2 : circuitSize (ucRz cs' t hnd' φm) + 2 = 3 * 2 ^ cs'.length := hm.2.2.1
      dsimp only [φp, φm] at h1 h2
      omega
    · intro hφ
      have hφp : ∀ y z, (∀ a ∈ cs', y a = z a) → φp y = φp z := fun y z hyz => by
        dsimp only [φp]
        have hEq : ∀ b : Bool, φ (Function.update y c b) = φ (Function.update z c b) := fun b =>
          hφ _ _ fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp
            · have hac : a ≠ c := fun h => by rw [h] at ha'; exact hc_not ha'
              simp [Function.update_of_ne hac, hyz a ha']
        rw [hEq false, hEq true]
      have hφm : ∀ y z, (∀ a ∈ cs', y a = z a) → φm y = φm z := fun y z hyz => by
        dsimp only [φm]
        have hEq : ∀ b : Bool, φ (Function.update y c b) = φ (Function.update z c b) := fun b =>
          hφ _ _ fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp
            · have hac : a ≠ c := fun h => by rw [h] at ha'; exact hc_not ha'
              simp [Function.update_of_ne hac, hyz a ha']
        rw [hEq false, hEq true]
      rw [actsDiagonally_iff]; intro x
      simp only [ucRz, Circuit.eval_append]
      rw [actsDiagonally_apply (hp.2.2.2 hφp) x, map_smul, map_smul, map_smul,
        actsClassically_apply (actsClassically_cnotGate c t hct),
        actsDiagonally_apply (hm.2.2.2 hφm), map_smul,
        actsClassically_apply (actsClassically_cnotGate c t hct), smul_smul]
      have hback : Function.update (Function.update x t (x t ^^ x c)) t
          ((Function.update x t (x t ^^ x c)) t ^^ (Function.update x t (x t ^^ x c)) c) = x := by
        funext w
        by_cases hwt : w = t
        · subst hwt; simp [Function.update_of_ne hct]
        · simp [Function.update_of_ne hwt]
      have hφm_upd : φm (Function.update x t (x t ^^ x c)) = φm x :=
        hφm _ _ fun a ha => Function.update_of_ne (fun h => by rw [h] at ha; exact ht_not ha) _ _
      rw [hback, hφm_upd, Function.update_self]
      congr 1
      cases hxc : x c
      · have hupd : Function.update x c false = x := by
          funext w; by_cases hw : w = c
          · subst hw; simp [hxc]
          · simp [Function.update_of_ne hw]
        cases hxt : x t
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
          congr 1; dsimp only [φm, φp]; rw [hupd]; push_cast; ring
        · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, ← Complex.exp_add]
          congr 1; dsimp only [φm, φp]; rw [hupd]; push_cast; ring
      · have hupd : Function.update x c true = x := by
          funext w; by_cases hw : w = c
          · subst hw; simp [hxc]
          · simp [Function.update_of_ne hw]
        cases hxt : x t
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
          congr 1; dsimp only [φm, φp]; rw [hupd]; push_cast; ring
        · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ← Complex.exp_add]
          congr 1; dsimp only [φm, φp]; rw [hupd]; push_cast; ring

private theorem nodup_swap_head {α : Type*} {a b : α} {l : List α}
    (hnd : (a :: b :: l).Nodup) : (b :: a :: l).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
  exact ⟨⟨Ne.symm hnd.1.1, hnd.2.1⟩, hnd.1.2, hnd.2.2⟩

/-- Controlled diagonal phase gate on `ctrl :: R`: multiplies `|x⟩` by `exp(i φ(x))` when
`x ctrl = true`, and by `1` when `x ctrl = false` (size `≤ 6 * 2^|R|`). -/
private noncomputable def ctrlUcDiag {N : ℕ} (ctrl : Fin N) :
    (R : List (Fin N)) → (ctrl :: R).Nodup → ((Fin N → Bool) → ℝ) → Circuit N
  | [], _, φ => [singleGate (gatePhase (φ (fun _ => false))) ctrl]
  | r :: R', hnd, φ =>
    let α : (Fin N → Bool) → ℝ := fun x =>
      if x ctrl then φ (Function.update x r true) - φ (Function.update x r false) else 0
    let β : (Fin N → Bool) → ℝ := fun x =>
      (φ (Function.update x r false) + φ (Function.update x r true)) / 2
    ucRz (ctrl :: R') r (nodup_swap_head hnd) α ++
      ctrlUcDiag ctrl R' (nodup_tail_cons hnd) β

private theorem ctrlUcDiag_props {N : ℕ} (ctrl : Fin N) (R : List (Fin N))
    (hnd : (ctrl :: R).Nodup) (φ : (Fin N → Bool) → ℝ) :
    IsElementary (ctrlUcDiag ctrl R hnd φ) ∧
    (∀ w, CircuitTouches (ctrlUcDiag ctrl R hnd φ) w → w ∈ ctrl :: R) ∧
    circuitSize (ctrlUcDiag ctrl R hnd φ) ≤ 6 * 2 ^ R.length ∧
    ((∀ x y, (∀ w ∈ R, x w = y w) → φ x = φ y) →
      ActsDiagonally (ctrlUcDiag ctrl R hnd φ)
        (fun x => if x ctrl then Complex.exp (Complex.I * ↑(φ x)) else 1)) := by
  induction R generalizing φ with
  | nil =>
    refine ⟨isElementary_singleGate _ _, ?_, by simp [ctrlUcDiag], ?_⟩
    · intro w hw; rw [ctrlUcDiag, circuitTouches_singleGate_iff] at hw; simp [hw]
    · intro hφ
      rw [actsDiagonally_iff]; intro x
      rw [ctrlUcDiag, actsDiagonally_apply (actsDiagonally_gatePhase _ ctrl),
        hφ (fun _ => false) x (fun _ hw => absurd hw (List.not_mem_nil))]
  | cons r R' ih =>
    have hnd_rz : (r :: ctrl :: R').Nodup := nodup_swap_head hnd
    have hnd_rec : (ctrl :: R').Nodup := nodup_tail_cons hnd
    have hr_not : r ∉ R' := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    set α : (Fin N → Bool) → ℝ := fun x =>
      if x ctrl then φ (Function.update x r true) - φ (Function.update x r false) else 0
    set β : (Fin N → Bool) → ℝ := fun x =>
      (φ (Function.update x r false) + φ (Function.update x r true)) / 2
    have hRz := ucRz_props (ctrl :: R') r hnd_rz α
    have hRec := ih hnd_rec β
    refine ⟨isElementary_append.mpr ⟨hRz.1, hRec.1⟩, ?_, ?_, ?_⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
      · have hm := hRz.2.1 w h1
        simp only [List.mem_cons] at hm ⊢
        rcases hm with rfl | rfl | hR'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hR')
      · rcases List.mem_cons.mp (hRec.2.1 w h2) with rfl | hR'
        · simp
        · exact List.mem_cons_of_mem ctrl (List.mem_cons_of_mem r hR')
    · simp only [ctrlUcDiag, circuitSize_append, List.length_cons, pow_succ']
      have h1 : circuitSize (ucRz (ctrl :: R') r hnd_rz α) + 2 = 3 * (2 * 2 ^ R'.length) := by
        simpa [List.length_cons, pow_succ'] using hRz.2.2.1
      have h2 : circuitSize (ctrlUcDiag ctrl R' hnd_rec β) ≤ 6 * 2 ^ R'.length := hRec.2.2.1
      dsimp only [α, β] at h1 h2
      omega
    · intro hφ
      have hα : ∀ x y, (∀ w ∈ ctrl :: R', x w = y w) → α x = α y := fun x y hxy => by
        dsimp only [α]
        rw [hxy ctrl (by simp)]
        split_ifs
        · have hEq : ∀ b : Bool, φ (Function.update x r b) = φ (Function.update y r b) := fun b =>
            hφ _ _ fun a ha => by
              rcases List.mem_cons.mp ha with rfl | ha'
              · simp
              · have har : a ≠ r := fun h => by rw [h] at ha'; exact hr_not ha'
                simp [Function.update_of_ne har, hxy a (List.mem_cons_of_mem ctrl ha')]
          rw [hEq true, hEq false]
        · rfl
      have hβ : ∀ x y, (∀ w ∈ R', x w = y w) → β x = β y := fun x y hxy => by
        dsimp only [β]
        have hEq : ∀ b : Bool, φ (Function.update x r b) = φ (Function.update y r b) := fun b =>
          hφ _ _ fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp
            · have har : a ≠ r := fun h => by rw [h] at ha'; exact hr_not ha'
              simp [Function.update_of_ne har, hxy a ha']
        rw [hEq false, hEq true]
      rw [actsDiagonally_iff]; intro x
      rw [ctrlUcDiag, Circuit.eval_append, actsDiagonally_apply (hRz.2.2.2 hα) x, map_smul,
        actsDiagonally_apply (hRec.2.2.2 hβ) x, smul_smul]
      congr 1
      cases hxc : x ctrl
      · simp only [Bool.false_eq_true, ↓reduceIte, α, hxc]
        cases x r <;> simp
      · simp only [↓reduceIte]
        cases hxr : x r
        · have hupd : Function.update x r false = x := by
            funext w; by_cases hw : w = r
            · subst hw; simp [hxr]
            · simp [Function.update_of_ne hw]
          simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
          congr 1; dsimp only [α, β]; simp only [hxc, ↓reduceIte]; rw [hupd]; push_cast; ring
        · have hupd : Function.update x r true = x := by
            funext w; by_cases hw : w = r
            · subst hw; simp [hxr]
            · simp [Function.update_of_ne hw]
          simp only [↓reduceIte, ← Complex.exp_add]
          congr 1; dsimp only [α, β]; simp only [hxc, ↓reduceIte]; rw [hupd]; push_cast; ring

/-! ### Controlled zero-ancilla `q`-qubit state preparation (`ctrlQspZeroAncilla`) -/

/-- Overwrite the first `k` wires of `R` in `x` with bitstring `p : Fin k → Bool`. -/
noncomputable def writePrefix {N : ℕ} (x : Fin N → Bool) (R : List (Fin N))
    (k : ℕ) (hk : k ≤ R.length) (p : Fin k → Bool) : Fin N → Bool :=
  fun w => if h : ∃ i : Fin k, (R[i.val]'(by omega)) = w then p (Classical.choose h) else x w

theorem writePrefix_getElem {N : ℕ} {R : List (Fin N)} (hnd : R.Nodup)
    (x : Fin N → Bool) {k : ℕ} (hk : k ≤ R.length) (p : Fin k → Bool) (j : Fin k) :
    writePrefix x R k hk p (R[j.val]'(by omega)) = p j := by
  dsimp only [writePrefix]
  have hex : ∃ i : Fin k, (R[i.val]'(by omega)) = (R[j.val]'(by omega)) := ⟨j, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Classical.choose_spec hex))

theorem writePrefix_other {N : ℕ} (x : Fin N → Bool) (R : List (Fin N))
    {k : ℕ} (hk : k ≤ R.length) (p : Fin k → Bool) {w : Fin N}
    (hw : ∀ i : Fin k, (R[i.val]'(by omega)) ≠ w) :
    writePrefix x R k hk p w = x w := by
  dsimp only [writePrefix]
  have hno : ¬∃ i : Fin k, (R[i.val]'(by omega)) = w := fun ⟨i, hi⟩ => hw i hi
  simp [hno]

private theorem writePrefix_zero {N : ℕ} (x : Fin N → Bool) (R : List (Fin N))
    (p : Fin 0 → Bool) : writePrefix x R 0 (Nat.zero_le _) p = x := by
  funext w; exact writePrefix_other x R _ p fun i => Fin.elim0 i

private def snocBits {k : ℕ} (p : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then p ⟨i.val, h⟩ else b

private theorem writePrefix_snoc {N : ℕ} {R : List (Fin N)} (hnd : R.Nodup)
    (x : Fin N → Bool) {k : ℕ} (hk : k < R.length) (p : Fin k → Bool) (b : Bool) :
    Function.update (writePrefix x R k (by omega) p) (R[k]'hk) b =
      writePrefix x R (k + 1) (by omega) (snocBits p b) := by
  funext w
  by_cases hwk : w = R[k]'hk
  · subst hwk
    rw [Function.update_self, writePrefix_getElem hnd x (by omega) (snocBits p b) ⟨k, by omega⟩]
    simp [snocBits]
  · rw [Function.update_of_ne hwk]
    by_cases hex : ∃ i : Fin k, (R[i.val]'(by omega)) = w
    · obtain ⟨i, rfl⟩ := hex
      rw [writePrefix_getElem hnd x (by omega) p i,
        writePrefix_getElem hnd x (by omega) (snocBits p b) ⟨i.val, by omega⟩]
      simp [snocBits, i.isLt]
    · push Not at hex
      rw [writePrefix_other x R _ p hex, writePrefix_other x R _ (snocBits p b)]
      intro i
      by_cases hi : i.val < k
      · exact hex ⟨i.val, hi⟩
      · have hik : i.val = k := by omega
        simpa [hik] using Ne.symm hwk

private noncomputable def subNormSq {q : ℕ} (c : (Fin q → Bool) → ℂ)
    (k : ℕ) (hk : k ≤ q) (p : Fin k → Bool) : ℝ :=
  ∑ y : Fin q → Bool, if (∀ i : Fin k, y ⟨i.val, by omega⟩ = p i) then ‖c y‖ ^ 2 else 0

private noncomputable def subMag {q : ℕ} (c : (Fin q → Bool) → ℂ)
    (k : ℕ) (hk : k ≤ q) (p : Fin k → Bool) : ℝ :=
  Real.sqrt (subNormSq c k hk p)

private theorem subNormSq_nonneg {q : ℕ} (c : (Fin q → Bool) → ℂ) (k : ℕ) (hk : k ≤ q)
    (p : Fin k → Bool) : 0 ≤ subNormSq c k hk p :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> positivity

private theorem subNormSq_split {q : ℕ} (c : (Fin q → Bool) → ℂ) (k : ℕ) (hk : k < q)
    (p : Fin k → Bool) :
    subNormSq c k (by omega) p =
      subNormSq c (k + 1) (by omega) (snocBits p false) +
        subNormSq c (k + 1) (by omega) (snocBits p true) := by
  simp only [subNormSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff : ∀ b : Bool,
      (∀ i : Fin (k + 1), y ⟨i.val, by omega⟩ = snocBits p b i) ↔
        ((∀ i : Fin k, y ⟨i.val, by omega⟩ = p i) ∧ y ⟨k, hk⟩ = b) := fun b => by
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · have := h ⟨i.val, by omega⟩; simpa [snocBits, i.isLt] using this
      · have := h ⟨k, by omega⟩; simpa [snocBits] using this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i.val < k
      · simpa [snocBits, hi] using h1 ⟨i.val, hi⟩
      · have hik : i.val = k := by omega
        have heq : (⟨i.val, by omega⟩ : Fin q) = ⟨k, hk⟩ := Fin.ext hik
        simp [snocBits, hi, heq, h2]
  simp only [hiff false, hiff true]
  cases y ⟨k, hk⟩ <;> by_cases hp : ∀ i : Fin k, y ⟨i.val, by omega⟩ = p i <;> simp [hp]

private theorem subMag_sq_add {q : ℕ} (c : (Fin q → Bool) → ℂ) (k : ℕ) (hk : k < q)
    (p : Fin k → Bool) :
    subMag c (k + 1) (by omega) (snocBits p false) ^ 2 +
      subMag c (k + 1) (by omega) (snocBits p true) ^ 2 =
      subNormSq c k (by omega) p := by
  simp only [subMag, Real.sq_sqrt (subNormSq_nonneg c _ _ _)]
  exact (subNormSq_split c k hk p).symm

private theorem subMag_zero {q : ℕ} {c : (Fin q → Bool) → ℂ} (hc : ∑ y, ‖c y‖ ^ 2 = 1)
    (p : Fin 0 → Bool) : subMag c 0 (Nat.zero_le q) p = 1 := by
  simp [subMag, subNormSq, hc]

private theorem subMag_full {q : ℕ} (c : (Fin q → Bool) → ℂ) (p : Fin q → Bool) :
    subMag c q le_rfl p = ‖c p‖ := by
  have hsum : subNormSq c q le_rfl p = ‖c p‖ ^ 2 := by
    simp only [subNormSq]
    rw [Finset.sum_eq_single p]
    · simp
    · intro y _ hne
      have hnot : ¬∀ i : Fin q, y i = p i := fun h => hne (funext h)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [subMag, hsum, Real.sqrt_sq (norm_nonneg _)]

private theorem nodup_ctrl_take {α : Type*} {ctrl : α} {R : List α}
    (hnd : (ctrl :: R).Nodup) {j : ℕ} (hj : j < R.length) :
    (R[j]'hj :: ctrl :: R.take j).Nodup := by
  have h1 := List.nodup_cons.mp hnd
  have hR_nd : R.Nodup := h1.2
  have htake_nd : (R.take j).Nodup := hR_nd.sublist (List.take_sublist j R)
  have hctrl_not_take : ctrl ∉ R.take j := fun hm => h1.1 (List.mem_of_mem_take hm)
  have hRj_ne_ctrl : R[j]'hj ≠ ctrl := fun h => h1.1 (h ▸ List.getElem_mem hj)
  have hRj_not_take : R[j]'hj ∉ R.take j := by
    intro hm
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    rw [List.getElem_take] at heq
    have hi_lt : i < j := by have := List.length_take (i := j) (l := R); omega
    have := (List.Nodup.getElem_inj_iff hR_nd).mp heq
    omega
  exact List.nodup_cons.mpr ⟨by simp [hRj_ne_ctrl, hRj_not_take],
    List.nodup_cons.mpr ⟨hctrl_not_take, htake_nd⟩⟩

/-- Prefix magnitude-preparation circuit for the first `k ≤ R.length` qubits of `R` controlled
by `ctrl`. -/
private noncomputable def ctrlMagPrepPrefix {N : ℕ} (ctrl : Fin N) (R : List (Fin N))
    (hnd : (ctrl :: R).Nodup) (c : (Fin R.length → Bool) → ℂ) :
    (k : ℕ) → k ≤ R.length → Circuit N
  | 0, _ => []
  | k + 1, hk =>
    let θk : (Fin N → Bool) → ℝ := fun x =>
      if x ctrl then
        let p : Fin k → Bool := fun i => x (R[i.val]'(by omega))
        splitAngle (subMag c (k + 1) hk (snocBits p false))
          (subMag c (k + 1) hk (snocBits p true))
      else 0
    ctrlMagPrepPrefix ctrl R hnd c k (by omega) ++
      ucRy (ctrl :: R.take k) (R[k]'(by omega)) (nodup_ctrl_take hnd (by omega)) θk

private theorem ctrlMagPrepPrefix_props {N : ℕ} (ctrl : Fin N) (R : List (Fin N))
    (hnd : (ctrl :: R).Nodup) (c : (Fin R.length → Bool) → ℂ)
    (hc : ∑ y, ‖c y‖ ^ 2 = 1) (k : ℕ) (hk : k ≤ R.length) :
    IsElementary (ctrlMagPrepPrefix ctrl R hnd c k hk) ∧
    (∀ w, CircuitTouches (ctrlMagPrepPrefix ctrl R hnd c k hk) w → w ∈ ctrl :: R) ∧
    circuitSize (ctrlMagPrepPrefix ctrl R hnd c k hk) + 6 ≤ 6 * 2 ^ k ∧
    (∀ x : Fin N → Bool, x ctrl = false →
      Circuit.eval (ctrlMagPrepPrefix ctrl R hnd c k hk) (ket x) = ket x) ∧
    (∀ x : Fin N → Bool, x ctrl = true → (∀ w ∈ R, x w = false) →
      Circuit.eval (ctrlMagPrepPrefix ctrl R hnd c k hk) (ket x) =
        ∑ p : Fin k → Bool, (subMag c k hk p : ℂ) • ket (writePrefix x R k hk p)) := by
  have hR_nd : R.Nodup := (List.nodup_cons.mp hnd).2
  have hctrl_not : ctrl ∉ R := (List.nodup_cons.mp hnd).1
  induction k with
  | zero =>
    refine ⟨isElementary_nil, fun w hw => absurd hw (circuitTouches_nil w),
      by simp [ctrlMagPrepPrefix], fun x _ => by simp [ctrlMagPrepPrefix], fun x _ _ => ?_⟩
    simp only [ctrlMagPrepPrefix, Circuit.eval_nil]
    rw [Fintype.sum_unique]
    simp [subMag_zero hc, writePrefix_zero]
  | succ k ih =>
    have hprev := ih (by omega)
    set θk : (Fin N → Bool) → ℝ := fun x =>
      if x ctrl then
        let p : Fin k → Bool := fun i => x (R[i.val]'(by omega))
        splitAngle (subMag c (k + 1) hk (snocBits p false))
          (subMag c (k + 1) hk (snocBits p true))
      else 0
    have hUc := ucRy_props (ctrl :: R.take k) (R[k]'(by omega)) (nodup_ctrl_take hnd (by omega)) θk
    have hθk_dep : ∀ y z, (∀ w ∈ ctrl :: R.take k, y w = z w) → θk y = θk z := fun y z hyz => by
      dsimp only [θk]
      rw [hyz ctrl (by simp)]
      split_ifs
      · have hp : (fun i : Fin k => y (R[i.val]'(by omega))) =
            (fun i : Fin k => z (R[i.val]'(by omega))) := by
          funext i
          refine hyz _ (List.mem_cons_of_mem ctrl ?_)
          have hlen : i.val < (R.take k).length := by simp; omega
          have hm := List.getElem_mem hlen
          simpa [List.getElem_take] using hm
        rw [hp]
      · rfl
    refine ⟨isElementary_append.mpr ⟨hprev.1, hUc.1⟩, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
      · exact hprev.2.1 w h1
      · rcases List.mem_cons.mp (hUc.2.1 w h2) with rfl | h2'
        · exact List.mem_cons_of_mem ctrl (List.getElem_mem _)
        · rcases List.mem_cons.mp h2' with rfl | htk
          · simp
          · exact List.mem_cons_of_mem ctrl (List.mem_of_mem_take htk)
    · simp only [ctrlMagPrepPrefix, circuitSize_append, pow_succ']
      have hUc_sz := hUc.2.2.1
      have hlen : (ctrl :: R.take k).length = k + 1 := by simp; omega
      rw [hlen, pow_succ'] at hUc_sz
      dsimp only [θk] at hUc_sz
      have h1 := hprev.2.2.1
      omega
    · intro x hxc
      rw [ctrlMagPrepPrefix, Circuit.eval_append, hprev.2.2.2.1 x hxc, hUc.2.2.2 hθk_dep x]
      simp only [θk, hxc, Bool.false_eq_true, ↓reduceIte, gateRy_zero]
      exact eval_singleGate_one _ _
    · intro x hxc hxR
      rw [ctrlMagPrepPrefix, Circuit.eval_append, hprev.2.2.2.2 x hxc hxR, map_sum]
      have hsplit_sum :
          ∑ p : Fin (k + 1) → Bool,
            (subMag c (k + 1) hk p : ℂ) • ket (writePrefix x R (k + 1) hk p) =
          ∑ p : Fin k → Bool,
            ((subMag c (k + 1) hk (snocBits p false) : ℂ) •
                ket (writePrefix x R (k + 1) hk (snocBits p false)) +
             (subMag c (k + 1) hk (snocBits p true) : ℂ) •
                ket (writePrefix x R (k + 1) hk (snocBits p true))) := by
        let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
          { toFun := fun f => (fun i => f ⟨i.val, by omega⟩, f ⟨k, by omega⟩)
            invFun := fun ⟨p, b⟩ => snocBits p b
            left_inv := fun f => by
              funext i; dsimp only [snocBits]
              by_cases hi : i.val < k
              · simp [hi]
              · have hik : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
                simp [hik]
            right_inv := fun ⟨p, b⟩ => by
              ext i
              · simp [snocBits, i.isLt]
              · simp [snocBits] }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [e, add_comm]
      rw [hsplit_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, hUc.2.2.2 hθk_dep (writePrefix x R k (by omega) p)]
      have hwp_ctrl : writePrefix x R k (by omega) p ctrl = true := by
        rw [writePrefix_other x R _ p (fun i h => by
          have hm : R[i.val]'(by omega) ∈ R := List.getElem_mem _
          rw [h] at hm; exact hctrl_not hm), hxc]
      have hwp_Rk : writePrefix x R k (by omega) p (R[k]'(by omega)) = false := by
        rw [writePrefix_other x R _ p (fun i h => by
          have := (List.Nodup.getElem_inj_iff hR_nd).mp h; omega)]
        exact hxR _ (List.getElem_mem _)
      have hwp_p : (fun i : Fin k => writePrefix x R k (by omega) p (R[i.val]'(by omega))) = p := by
        funext i; exact writePrefix_getElem hR_nd x (by omega) p i
      rw [eval_singleGate_gateRy_false _ _ _ hwp_Rk, smul_add, smul_smul, smul_smul]
      have hθval : θk (writePrefix x R k (by omega) p) =
          splitAngle (subMag c (k + 1) hk (snocBits p false))
            (subMag c (k + 1) hk (snocBits p true)) := by
        simp [θk, hwp_ctrl, hwp_p]
      rw [hθval]
      have hcs := splitAngle_cos_sin (a := subMag c (k + 1) hk (snocBits p false))
        (b := subMag c (k + 1) hk (snocBits p true)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hrad : Real.sqrt (subMag c (k + 1) hk (snocBits p false) ^ 2 +
          subMag c (k + 1) hk (snocBits p true) ^ 2) = subMag c k (by omega) p := by
        rw [subMag_sq_add c k (by omega) p]; rfl
      rw [hrad] at hcs
      have hupd_f : writePrefix x R k (by omega) p =
          writePrefix x R (k + 1) hk (snocBits p false) := by
        rw [← writePrefix_snoc hR_nd x (by omega) p false]
        funext w; by_cases hw : w = R[k]'(by omega)
        · subst hw; simp [hwp_Rk]
        · simp [Function.update_of_ne hw]
      have hupd_t : Function.update (writePrefix x R k (by omega) p) (R[k]'(by omega)) true =
          writePrefix x R (k + 1) hk (snocBits p true) :=
        writePrefix_snoc hR_nd x (by omega) p true
      rw [hupd_t, hupd_f]
      have hc1 : (subMag c k (by omega) p : ℂ) *
          (Real.cos (splitAngle (subMag c (k + 1) hk (snocBits p false))
            (subMag c (k + 1) hk (snocBits p true)) / 2) : ℂ) =
          (subMag c (k + 1) hk (snocBits p false) : ℂ) := by
        exact_mod_cast hcs.1
      have hc2 : (subMag c k (by omega) p : ℂ) *
          (Real.sin (splitAngle (subMag c (k + 1) hk (snocBits p false))
            (subMag c (k + 1) hk (snocBits p true)) / 2) : ℂ) =
          (subMag c (k + 1) hk (snocBits p true) : ℂ) := by
        exact_mod_cast hcs.2
      rw [hc1, hc2]

/-- Single-controlled zero-ancilla arbitrary state preparation on `R` controlled by `ctrl`,
using `≤ 12 * 2^|R|` elementary gates. -/
noncomputable def ctrlQspZeroAncilla {N : ℕ} (ctrl : Fin N) (R : List (Fin N))
    (hnd : (ctrl :: R).Nodup) (c : (Fin R.length → Bool) → ℂ) : Circuit N :=
  ctrlMagPrepPrefix ctrl R hnd c R.length le_rfl ++
    ctrlUcDiag ctrl R hnd (fun x => Complex.arg (c (fun i => x (R[i.val]'i.isLt))))

theorem ctrlQspZeroAncilla_props {N : ℕ} (ctrl : Fin N) (R : List (Fin N))
    (hnd : (ctrl :: R).Nodup) (c : (Fin R.length → Bool) → ℂ) (hc : ∑ y, ‖c y‖ ^ 2 = 1) :
    IsElementary (ctrlQspZeroAncilla ctrl R hnd c) ∧
    (∀ w, CircuitTouches (ctrlQspZeroAncilla ctrl R hnd c) w → w ∈ ctrl :: R) ∧
    circuitSize (ctrlQspZeroAncilla ctrl R hnd c) ≤ 12 * 2 ^ R.length ∧
    (∀ x : Fin N → Bool, x ctrl = false →
      Circuit.eval (ctrlQspZeroAncilla ctrl R hnd c) (ket x) = ket x) ∧
    (∀ x : Fin N → Bool, x ctrl = true → (∀ w ∈ R, x w = false) →
      Circuit.eval (ctrlQspZeroAncilla ctrl R hnd c) (ket x) =
        ∑ y : Fin R.length → Bool, c y • ket (writePrefix x R R.length le_rfl y)) := by
  have hR_nd : R.Nodup := (List.nodup_cons.mp hnd).2
  have hctrl_not : ctrl ∉ R := (List.nodup_cons.mp hnd).1
  have hM := ctrlMagPrepPrefix_props ctrl R hnd c hc R.length le_rfl
  set φ : (Fin N → Bool) → ℝ := fun x => Complex.arg (c (fun i => x (R[i.val]'i.isLt)))
  have hD := ctrlUcDiag_props ctrl R hnd φ
  have hφ_dep : ∀ x y, (∀ w ∈ R, x w = y w) → φ x = φ y := fun x y hxy => by
    dsimp only [φ]
    congr 2; funext i; exact hxy _ (List.getElem_mem i.isLt)
  refine ⟨isElementary_append.mpr ⟨hM.1, hD.1⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
    · exact hM.2.1 w h1
    · exact hD.2.1 w h2
  · rw [ctrlQspZeroAncilla, circuitSize_append]
    have h1 := hM.2.2.1
    have h2 := hD.2.2.1
    dsimp only [φ] at h2
    omega
  · intro x hxc
    rw [ctrlQspZeroAncilla, Circuit.eval_append, hM.2.2.2.1 x hxc,
      actsDiagonally_apply (hD.2.2.2 hφ_dep) x]
    simp [hxc]
  · intro x hxc hxR
    rw [ctrlQspZeroAncilla, Circuit.eval_append, hM.2.2.2.2 x hxc hxR, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, actsDiagonally_apply (hD.2.2.2 hφ_dep), smul_smul, subMag_full]
    have hwp_ctrl : writePrefix x R R.length le_rfl y ctrl = true := by
      rw [writePrefix_other x R _ y (fun i h => by
        have hm : R[i.val]'(by omega) ∈ R := List.getElem_mem _
        rw [h] at hm; exact hctrl_not hm), hxc]
    have hwp_y : (fun i : Fin R.length =>
        writePrefix x R R.length le_rfl y (R[i.val]'i.isLt)) = y := by
      funext i; exact writePrefix_getElem hR_nd x le_rfl y i
    simp only [hwp_ctrl, ↓reduceIte, φ, hwp_y]
    congr 1
    rw [mul_comm Complex.I (Complex.arg (c y) : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I (c y)

/-! ### Zero-ancilla binary-tree unary state preparation (`unaryTreePrep`) -/

private theorem half_pos_of_two_le {n : ℕ} (h : 2 ≤ n) : 0 < n / 2 :=
  Nat.div_pos h (by decide)

private theorem sub_half_pos_of_two_le {n : ℕ} (h : 2 ≤ n) : 0 < n - n / 2 :=
  Nat.sub_pos_of_lt (Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) h) (by decide))

private theorem half_lt_of_two_le {n : ℕ} (h : 2 ≤ n) : n / 2 < n :=
  Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) h) (by decide)

private theorem sub_half_lt_of_two_le {n : ℕ} (h : 2 ≤ n) : n - n / 2 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h) (half_pos_of_two_le h)

/-- Zero-ancilla binary-tree unary state preparation on `ws` (`|ws| ≥ 1`), mapping
`|1, 0, ..., 0⟩_ws ↦ ∑ i, β i |e_i⟩_ws` in `≤ 5 * (|ws| - 1)` elementary gates and depth
`≤ 5 * ⌈log₂ |ws|⌉`. -/
noncomputable def unaryTreePrep {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup)
    (_hpos : 1 ≤ ws.length) (β : Fin ws.length → ℝ) : Circuit N :=
  if h2 : 2 ≤ ws.length then
    let m := ws.length / 2
    let L := ws.take m
    let R := ws.drop m
    have hm_le : m ≤ ws.length := Nat.le_of_lt (half_lt_of_two_le h2)
    have hLlen : L.length = m := List.length_take_of_le hm_le
    have hRlen : R.length = ws.length - m := List.length_drop
    have hLpos : 0 < L.length := hLlen ▸ half_pos_of_two_le h2
    have hRpos : 0 < R.length := hRlen ▸ sub_half_pos_of_two_le h2
    have hne : L[0]'hLpos ≠ R[0]'hRpos := by
      have hLR : L ++ R = ws := List.take_append_drop m ws
      have hnd_LR := List.nodup_append.mp (hLR.symm ▸ hnd)
      exact hnd_LR.2.2 _ (List.getElem_mem hLpos) _ (List.getElem_mem hRpos)
    let a := Real.sqrt (∑ i : Fin L.length, β ⟨i.val,
      Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ ^ 2)
    let b := Real.sqrt (∑ j : Fin R.length,
      β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ ^ 2)
    let βL : Fin L.length → ℝ := fun i =>
      if a = 0 then (if i.val = 0 then 1 else 0)
      else β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ / a
    let βR : Fin R.length → ℝ := fun j =>
      if b = 0 then (if j.val = 0 then 1 else 0)
      else β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ / b
    cRy (L[0]'hLpos) (R[0]'hRpos) hne (splitAngle a b) ++
      [cnotGate (R[0]'hRpos) (L[0]'hLpos) hne.symm] ++
      unaryTreePrep L (hnd.sublist (List.take_sublist m ws)) hLpos βL ++
      unaryTreePrep R (hnd.sublist (List.drop_sublist m ws)) hRpos βR
  else []
termination_by ws.length
decreasing_by
  · exact hLlen ▸ half_lt_of_two_le h2
  · exact hRlen ▸ sub_half_lt_of_two_le h2

theorem unaryTreePrep_props {N : ℕ} (ws : List (Fin N)) (hnd : ws.Nodup)
    (hpos : 1 ≤ ws.length) (β : Fin ws.length → ℝ)
    (hnn : ∀ i, 0 ≤ β i) (hunit : ∑ i, β i ^ 2 = 1) :
    IsElementary (unaryTreePrep ws hnd hpos β) ∧
    (∀ w, CircuitTouches (unaryTreePrep ws hnd hpos β) w → w ∈ ws) ∧
    circuitSize (unaryTreePrep ws hnd hpos β) ≤ 5 * (ws.length - 1) ∧
    circuitDepth (unaryTreePrep ws hnd hpos β) ≤ 5 * Nat.clog 2 ws.length ∧
    (∀ x : Fin N → Bool, (∀ w ∈ ws, x w = false) →
      Circuit.eval (unaryTreePrep ws hnd hpos β) (ket x) = ket x) ∧
    (∀ x : Fin N → Bool, x (ws[0]'(by omega)) = true →
      (∀ j : Fin ws.length, 0 < j.val → x (ws[j.val]'j.isLt) = false) →
      Circuit.eval (unaryTreePrep ws hnd hpos β) (ket x) =
        ∑ i : Fin ws.length, (β i : ℂ) •
          ket (fun w => if w ∈ ws then decide (w = ws[i.val]'i.isLt) else x w)) := by
  suffices hmain : ∀ k (ws : List (Fin N)) (hnd : ws.Nodup) (hpos : 1 ≤ ws.length)
      (β : Fin ws.length → ℝ), ws.length = k → (∀ i, 0 ≤ β i) → ∑ i, β i ^ 2 = 1 →
      IsElementary (unaryTreePrep ws hnd hpos β) ∧
      (∀ w, CircuitTouches (unaryTreePrep ws hnd hpos β) w → w ∈ ws) ∧
      circuitSize (unaryTreePrep ws hnd hpos β) ≤ 5 * (ws.length - 1) ∧
      circuitDepth (unaryTreePrep ws hnd hpos β) ≤ 5 * Nat.clog 2 ws.length ∧
      (∀ x : Fin N → Bool, (∀ w ∈ ws, x w = false) →
        Circuit.eval (unaryTreePrep ws hnd hpos β) (ket x) = ket x) ∧
      (∀ x : Fin N → Bool, x (ws[0]'(by omega)) = true →
        (∀ j : Fin ws.length, 0 < j.val → x (ws[j.val]'j.isLt) = false) →
        Circuit.eval (unaryTreePrep ws hnd hpos β) (ket x) =
          ∑ i : Fin ws.length, (β i : ℂ) •
            ket (fun w => if w ∈ ws then decide (w = ws[i.val]'i.isLt) else x w)) from
    hmain ws.length ws hnd hpos β rfl hnn hunit
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ws hnd hpos β hlen hnn hunit
    by_cases h2 : 2 ≤ ws.length
    · set m := ws.length / 2
      set L := ws.take m
      set R := ws.drop m
      have hm_le : m ≤ ws.length := Nat.le_of_lt (half_lt_of_two_le h2)
      have hLlen : L.length = m := List.length_take_of_le hm_le
      have hRlen : R.length = ws.length - m := List.length_drop
      have hLpos : 0 < L.length := hLlen ▸ half_pos_of_two_le h2
      have hRpos : 0 < R.length := hRlen ▸ sub_half_pos_of_two_le h2
      have hLR : L ++ R = ws := List.take_append_drop m ws
      have hnd_LR := List.nodup_append.mp (hLR.symm ▸ hnd)
      have hne : L[0]'hLpos ≠ R[0]'hRpos :=
        hnd_LR.2.2 _ (List.getElem_mem hLpos) _ (List.getElem_mem hRpos)
      set a := Real.sqrt (∑ i : Fin L.length,
        β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ ^ 2)
      set b := Real.sqrt (∑ j : Fin R.length,
        β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ ^ 2)
      set βL : Fin L.length → ℝ := fun i =>
        if a = 0 then (if i.val = 0 then 1 else 0)
        else β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ / a
      set βR : Fin R.length → ℝ := fun j =>
        if b = 0 then (if j.val = 0 then 1 else 0)
        else β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ / b
      have hdef : unaryTreePrep ws hnd hpos β =
          cRy (L[0]'hLpos) (R[0]'hRpos) hne (splitAngle a b) ++
            [cnotGate (R[0]'hRpos) (L[0]'hLpos) hne.symm] ++
            unaryTreePrep L (hnd.sublist (List.take_sublist m ws)) hLpos βL ++
            unaryTreePrep R (hnd.sublist (List.drop_sublist m ws)) hRpos βR := by
        rw [unaryTreePrep]; simp only [h2, ↓reduceDIte]; rfl
      have hsum_split : ∀ {α : Type} [AddCommMonoid α] (f : Fin ws.length → α),
          ∑ i : Fin ws.length, f i =
            (∑ i : Fin L.length, f ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩) +
            (∑ j : Fin R.length, f ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩) := by
        intro α _ f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin ws.length => i.val < m)]
        congr 1
        · refine (Finset.sum_nbij
            (fun i : Fin L.length => (⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ :
              Fin ws.length))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => by
              have him : i.val < m := (Finset.mem_filter.mp hi).2
              exact ⟨⟨i.val, hLlen.symm ▸ him⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        · refine (Finset.sum_nbij
            (fun j : Fin R.length => (⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ :
              Fin ws.length))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j1 _ j2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => by
              have hge : m ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
              exact ⟨⟨i.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun _ _ => rfl)).symm
      have hab_sq : a ^ 2 + b ^ 2 = 1 := by
        have ha_sq : a ^ 2 = ∑ i : Fin L.length,
            β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hb_sq : b ^ 2 = ∑ j : Fin R.length,
            β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [ha_sq, hb_sq, ← hsum_split (fun i => β i ^ 2), hunit]
      have hβL_nn : ∀ i, 0 ≤ βL i := fun i => by
        dsimp only [βL]; split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (hnn _) (Real.sqrt_nonneg _)
      have hβR_nn : ∀ j, 0 ≤ βR j := fun j => by
        dsimp only [βR]; split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (hnn _) (Real.sqrt_nonneg _)
      have hβL_unit : ∑ i : Fin L.length, βL i ^ 2 = 1 := by
        by_cases ha0 : a = 0
        · simp only [βL, ha0, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨0, hLpos⟩]
          · simp
          · intro i _ hne'; have hi0 : i.val ≠ 0 := fun h => hne' (Fin.ext h); simp [hi0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [βL, ha0, ↓reduceIte, div_pow, ← Finset.sum_div]
          have ha_sq : a ^ 2 = ∑ i : Fin L.length,
              β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [← ha_sq, div_self (pow_ne_zero 2 ha0)]
      have hβR_unit : ∑ j : Fin R.length, βR j ^ 2 = 1 := by
        by_cases hb0 : b = 0
        · simp only [βR, hb0, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨0, hRpos⟩]
          · simp
          · intro j _ hne'; have hj0 : j.val ≠ 0 := fun h => hne' (Fin.ext h); simp [hj0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [βR, hb0, ↓reduceIte, div_pow, ← Finset.sum_div]
          have hb_sq : b ^ 2 = ∑ j : Fin R.length,
              β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [← hb_sq, div_self (pow_ne_zero 2 hb0)]
      have hL_ih := ih L.length (by omega) L (hnd.sublist (List.take_sublist m ws))
        hLpos βL rfl hβL_nn hβL_unit
      have hR_ih := ih R.length (by omega) R (hnd.sublist (List.drop_sublist m ws))
        hRpos βR rfl hβR_nn hβR_unit
      have hL0_ws : L[0]'hLpos = ws[0]'(by omega) := List.getElem_take
      have hR0_ws : R[0]'hRpos = ws[m]'(by omega) := by simp [R]
      rw [hdef]
      set CL := unaryTreePrep L (hnd.sublist (List.take_sublist m ws)) hLpos βL
      set CR := unaryTreePrep R (hnd.sublist (List.drop_sublist m ws)) hRpos βR
      have hdisj : DisjointWires CL CR := by
        rw [disjointWires_iff]; intro w ⟨h1, h2⟩
        exact hnd_LR.2.2 w (hL_ih.2.1 w h1) w (hR_ih.2.1 w h2) rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
          ⟨isElementary_cRy _ _ _ _, isElementary_cnotGate _ _ _⟩, hL_ih.1⟩, hR_ih.1⟩
      · intro w hw
        rcases (circuitTouches_append _ _ w).mp hw with h13 | h4
        · rcases (circuitTouches_append _ _ w).mp h13 with h12 | h3
          · rcases (circuitTouches_append _ _ w).mp h12 with h1 | h2
            · rcases circuitTouches_cRy _ _ _ _ w h1 with rfl | rfl
              · exact List.mem_of_mem_take (List.getElem_mem _)
              · exact List.mem_of_mem_drop (List.getElem_mem _)
            · rcases (circuitTouches_cnotGate_iff _ _ _ w).mp h2 with rfl | rfl
              · exact List.mem_of_mem_drop (List.getElem_mem _)
              · exact List.mem_of_mem_take (List.getElem_mem _)
          · exact List.mem_of_mem_take (hL_ih.2.1 w h3)
        · exact List.mem_of_mem_drop (hR_ih.2.1 w h4)
      · simp only [circuitSize_append, circuitSize_cRy, circuitSize_cons, circuitSize_nil]
        have h1 : circuitSize CL ≤ 5 * (L.length - 1) := hL_ih.2.2.1
        have h2 : circuitSize CR ≤ 5 * (R.length - 1) := hR_ih.2.2.1
        omega
      · have hclog_pos : 1 ≤ Nat.clog 2 ws.length := by
          by_contra h
          have h0 : Nat.clog 2 ws.length = 0 := by omega
          have := Nat.le_pow_clog (by omega : 1 < 2) ws.length
          rw [h0] at this; omega
        have hclog_sub : Nat.clog 2 L.length ≤ Nat.clog 2 ws.length - 1 ∧
            Nat.clog 2 R.length ≤ Nat.clog 2 ws.length - 1 := by
          have hpow := Nat.le_pow_clog (by omega : 1 < 2) ws.length
          have hmul : 2 * 2 ^ (Nat.clog 2 ws.length - 1) = 2 ^ Nat.clog 2 ws.length := by
            rw [← pow_succ', Nat.sub_add_cancel hclog_pos]
          constructor
          · exact (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
          · exact (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
        have hpar : circuitDepth (CL ++ CR) ≤ max (circuitDepth CL) (circuitDepth CR) :=
          circuitDepth_append_of_disjointWires hdisj
        have hassoc : cRy (L[0]'hLpos) (R[0]'hRpos) hne (splitAngle a b) ++
            [cnotGate (R[0]'hRpos) (L[0]'hLpos) hne.symm] ++ CL ++ CR =
            (cRy (L[0]'hLpos) (R[0]'hRpos) hne (splitAngle a b) ++
              [cnotGate (R[0]'hRpos) (L[0]'hLpos) hne.symm]) ++ (CL ++ CR) := by
          simp [List.append_assoc]
        rw [hassoc]
        have hd1 := circuitDepth_append_le
          (cRy (L[0]'hLpos) (R[0]'hRpos) hne (splitAngle a b) ++
            [cnotGate (R[0]'hRpos) (L[0]'hLpos) hne.symm]) (CL ++ CR)
        have hd0 : circuitDepth
            (cRy (L[0]'hLpos) (R[0]'hRpos) hne (splitAngle a b) ++
              [cnotGate (R[0]'hRpos) (L[0]'hLpos) hne.symm]) ≤ 5 :=
          le_trans (circuitDepth_le_circuitSize _) (by simp)
        have hLd : circuitDepth CL ≤ 5 * Nat.clog 2 L.length := hL_ih.2.2.2.1
        have hRd : circuitDepth CR ≤ 5 * Nat.clog 2 R.length := hR_ih.2.2.2.1
        omega
      · intro x hx0
        have hxL : ∀ w ∈ L, x w = false := fun w hw => hx0 w (List.mem_of_mem_take hw)
        have hxR : ∀ w ∈ R, x w = false := fun w hw => hx0 w (List.mem_of_mem_drop hw)
        simp only [Circuit.eval_append]
        rw [eval_cRy_ket, hxL _ (List.getElem_mem _)]
        simp only [Bool.false_eq_true, ↓reduceIte,
          actsClassically_apply (actsClassically_cnotGate _ _ _), hxR _ (List.getElem_mem _),
          Bool.xor_false]
        have hup : Function.update x (L[0]'hLpos) (x (L[0]'hLpos)) = x := by
          funext w; by_cases hw : w = L[0]'hLpos
          · subst hw; simp
          · simp [Function.update_of_ne hw]
        rw [hup, hL_ih.2.2.2.2.1 x hxL, hR_ih.2.2.2.2.1 x hxR]
      · intro x hx0 hxrest
        have hxL0 : x (L[0]'hLpos) = true := by rw [hL0_ws]; exact hx0
        have hxR0 : x (R[0]'hRpos) = false := by
          rw [hR0_ws]; exact hxrest ⟨m, by omega⟩ (by simp [m]; omega)
        have hcs := splitAngle_cos_sin (a := a) (b := b) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [hab_sq, Real.sqrt_one, one_mul, one_mul] at hcs
        simp only [Circuit.eval_append]
        rw [eval_cRy_ket, hxL0]
        simp only [↓reduceIte]
        rw [eval_singleGate_gateRy_false _ _ _ hxR0, hcs.1, hcs.2,
          map_add, map_smul, map_smul,
          actsClassically_apply (actsClassically_cnotGate _ _ _),
          actsClassically_apply (actsClassically_cnotGate _ _ _),
          hxR0, Function.update_self, Bool.xor_false, Bool.xor_true,
          Function.update_of_ne hne, hxL0, Bool.not_true]
        have hup1 : Function.update x (L[0]'hLpos) true = x := by
          funext w; by_cases hw : w = L[0]'hLpos
          · subst hw; simp [hxL0]
          · simp [Function.update_of_ne hw]
        rw [hup1]
        set xR := Function.update (Function.update x (R[0]'hRpos) true) (L[0]'hLpos) false
        have hx_R0 : ∀ w ∈ R, x w = false := fun w hw => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
          have hget : R[j] = ws[m + j]'(by omega) := List.getElem_drop
          rw [hget]; exact hxrest ⟨m + j, by omega⟩ (by simp [m]; omega)
        have hx_Lrest : ∀ j : Fin L.length, 0 < j.val → x (L[j.val]'j.isLt) = false :=
          fun j hj => by
          have hget : L[j.val]'j.isLt = ws[j.val]'(by omega) := List.getElem_take
          rw [hget]; exact hxrest ⟨j.val, by omega⟩ hj
        have hxR_L0 : ∀ w ∈ L, xR w = false := fun w hw => by
          by_cases hw0 : w = L[0]'hLpos
          · subst hw0; simp [xR]
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
            have hjpos : 0 < j := by
              by_contra h0; have hj0 : j = 0 := by omega
              subst hj0; exact hw0 rfl
            have hwR0 : L[j] ≠ R[0]'hRpos := hnd_LR.2.2 _ hw _ (List.getElem_mem _)
            simp [xR, Function.update_of_ne hw0, Function.update_of_ne hwR0, hx_Lrest ⟨j, hj⟩ hjpos]
        have hxR_R0 : xR (R[0]'hRpos) = true := by
          simp [xR, Function.update_of_ne hne.symm]
        have hxR_Rrest : ∀ j : Fin R.length, 0 < j.val → xR (R[j.val]'j.isLt) = false :=
          fun j hj => by
          have hneL : R[j.val]'j.isLt ≠ L[0]'hLpos :=
            (hnd_LR.2.2 _ (List.getElem_mem _) _ (List.getElem_mem j.isLt)).symm
          have hneR0 : R[j.val]'j.isLt ≠ R[0]'hRpos := fun heq => by
            have := (List.Nodup.getElem_inj_iff hnd_LR.2.1).mp heq; omega
          simp [xR, Function.update_of_ne hneL, Function.update_of_ne hneR0,
            hx_R0 _ (List.getElem_mem j.isLt)]
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
          hL_ih.2.2.2.2.2 x hxL0 hx_Lrest, hL_ih.2.2.2.2.1 xR hxR_L0,
          map_sum, hR_ih.2.2.2.2.2 xR hxR_R0 hxR_Rrest]
        have hCR_on_L : ∀ i : Fin L.length,
            Circuit.eval CR (ket (fun w => if w ∈ L then decide (w = L[i.val]'i.isLt) else x w)) =
              ket (fun w => if w ∈ L then decide (w = L[i.val]'i.isLt) else x w) := fun i =>
          hR_ih.2.2.2.2.1 _ fun w hw => by
            have hwL : w ∉ L := fun hm => hnd_LR.2.2 w hm w hw rfl
            simp [hwL, hx_R0 w hw]
        simp_rw [map_smul, hCR_on_L]
        rw [Finset.smul_sum, Finset.smul_sum,
          hsum_split (fun i => (β i : ℂ) •
            ket (fun w => if w ∈ ws then decide (w = ws[i.val]'i.isLt) else x w))]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
          have hcoeff : (a : ℂ) * (βL i : ℂ) =
              (β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ : ℂ) := by
            by_cases ha0 : a = 0
            · have hsum0 : ∑ i' : Fin L.length,
                  β ⟨i'.val, Nat.lt_of_lt_of_le (hLlen ▸ i'.isLt) hm_le⟩ ^ 2 = 0 := by
                have ha_sq : a ^ 2 = ∑ i' : Fin L.length,
                    β ⟨i'.val, Nat.lt_of_lt_of_le (hLlen ▸ i'.isLt) hm_le⟩ ^ 2 :=
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                rw [ha0] at ha_sq; linarith
              have hi0 : β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ ^ 2 = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 i
                  (Finset.mem_univ i)
              have hbi0 : β ⟨i.val, Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le⟩ = 0 :=
                sq_eq_zero_iff.mp hi0
              simp [ha0, hbi0]
            · simp only [βL, ha0, ↓reduceIte]
              exact_mod_cast mul_div_cancel₀ _ ha0
          rw [hcoeff]
          congr 2; funext w
          have hget : L[i.val]'i.isLt = ws[i.val]'(Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le) :=
            List.getElem_take
          rw [hget]
          by_cases hwL : w ∈ L
          · simp [hwL, List.mem_of_mem_take hwL]
          · by_cases hwR : w ∈ R
            · have hne' : w ≠ ws[i.val]'(Nat.lt_of_lt_of_le (hLlen ▸ i.isLt) hm_le) := by
                rw [← hget]; exact (hnd_LR.2.2 _ (List.getElem_mem i.isLt) w hwR).symm
              simp [hwL, List.mem_of_mem_drop hwR, hne', hx_R0 w hwR]
            · have hw_not : w ∉ ws := by rw [← hLR, List.mem_append]; simp [hwL, hwR]
              simp [hwL, hw_not]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul]
          have hcoeff : (b : ℂ) * (βR j : ℂ) =
              (β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ : ℂ) := by
            by_cases hb0 : b = 0
            · have hsum0 : ∑ j' : Fin R.length,
                  β ⟨m + j'.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j'.isLt)⟩ ^ 2 = 0 := by
                have hb_sq : b ^ 2 = ∑ j' : Fin R.length,
                    β ⟨m + j'.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j'.isLt)⟩ ^ 2 :=
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                rw [hb0] at hb_sq; linarith
              have hj0 : β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ ^ 2 = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 j
                  (Finset.mem_univ j)
              have hbj0 : β ⟨m + j.val, Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)⟩ = 0 :=
                sq_eq_zero_iff.mp hj0
              simp [hb0, hbj0]
            · simp only [βR, hb0, ↓reduceIte]
              exact_mod_cast mul_div_cancel₀ _ hb0
          rw [hcoeff]
          congr 2; funext w
          have hget : R[j.val]'j.isLt = ws[m + j.val]'(Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)) :=
            List.getElem_drop
          rw [hget]
          by_cases hwR : w ∈ R
          · simp [hwR, List.mem_of_mem_drop hwR]
          · by_cases hwL : w ∈ L
            · have hne' : w ≠ ws[m + j.val]'(Nat.add_lt_of_lt_sub' (hRlen ▸ j.isLt)) := by
                rw [← hget]; exact hnd_LR.2.2 w hwL _ (List.getElem_mem j.isLt)
              simp [hwR, List.mem_of_mem_take hwL, hne', hxR_L0 w hwL]
            · have hw_not : w ∉ ws := by rw [← hLR, List.mem_append]; simp [hwL, hwR]
              have hneL0 : w ≠ L[0]'hLpos := fun h => hwL (h ▸ List.getElem_mem _)
              have hneR0 : w ≠ R[0]'hRpos := fun h => hwR (h ▸ List.getElem_mem _)
              simp [hwR, hw_not, xR, Function.update_of_ne hneL0, Function.update_of_ne hneR0]
    · have hlen1 : ws.length = 1 := by omega
      have hdef : unaryTreePrep ws hnd hpos β = [] := by rw [unaryTreePrep]; simp [h2]
      rw [hdef]
      refine ⟨isElementary_nil, fun w hw => absurd hw (circuitTouches_nil w),
        by simp, by simp, fun x _ => by simp, fun x hx0 _ => ?_⟩
      simp only [Circuit.eval_nil]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · have hβ0_sq : β ⟨0, by omega⟩ ^ 2 = 1 := by
          rw [← hunit, Finset.sum_eq_single ⟨0, by omega⟩]
          · intro i _ hne; exact absurd (Fin.ext (by omega)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have hβ0 : β ⟨0, by omega⟩ = 1 := by
          nlinarith [hnn ⟨0, by omega⟩, sq_nonneg (β ⟨0, by omega⟩ - 1)]
        rw [hβ0, Complex.ofReal_one, one_smul]
        congr 1; funext w
        by_cases hww : w ∈ ws
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hww
          have hi0 : i = 0 := by omega
          subst hi0; simp [hww, hx0]
        · simp [hww]
      · intro i _ hne; exact absurd (Fin.ext (by omega)) hne
      · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_2506_16964
