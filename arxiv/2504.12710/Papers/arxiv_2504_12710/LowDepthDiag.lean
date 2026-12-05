module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_12710.LowDepthDiagCase3Aux

import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Depth Diagonal Unitary Synthesis — Case 3 and Unified Main Theorem

This module completes the low-depth diagonal unitary synthesis algorithm of Section 3.4 of
arXiv:2504.12710 by proving Case 3 (`2 ≤ n`, `20 * n ≤ m < 4 * d^(n - 1)`) via the `k₀`-level
prefix tree combined with `q`-way parallel striding and parallel cyclic-shift Gray sweeps, and then
unifying Cases 0, 1, 2, and 3 into the unconditional synthesis theorem for all prime `d`, `1 ≤ n`,
and `m : ℕ`.

## Main results

* `lowDepth_diagUnitary_case3` — intermediate-ancilla regime (`2 ≤ n`, `20 * n ≤ m < 4 * d^(n-1)`),
  depth `≤ 560 * (d^(n - 1) / (n + m) + n * max 1 (Nat.clog 2 d))`, size `≤ 80 * d^(n - 1)`.
* `lowDepth_diagUnitary_synthesis` — unified clean-ancilla synthesis for all prime `d`, `1 ≤ n`,
  and `m : ℕ` in depth `≤ 74000 * (d^(n - 1) / (n + m) + n * max 1 (Nat.clog 2 d))` and size
  `≤ 1130 * d^(n - 1)`.
* `lowDepth_diagUnitary_synthesis_real` — real-valued asymptotic form
  `depth ≤ 148000 * (d^(n - 1) / (n + m) + n * log₂ d)`.
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Factored Subcase 3b for Case 3 -/

private theorem case3_subcaseB_body {d n m k₀ s q P : ℕ} [NeZero d] (hd : 1 < d)
    (hn : 2 ≤ n) (hks_eq : k₀ + 1 + s = n - 1)
    (tgtWire : ((Fin k₀ → ZMod d) × Fin q) → Fin (n + m))
    (ctrlMap : ((Fin k₀ → ZMod d) × Fin q) → Fin s → Fin (n + m))
    (LaddLast : QuditLayer d (n + m)) (hLaddLast_size : QuditCircuit.size [LaddLast] = P)
    (stAt stPlus : Fin (n + m) → Fin n → ZMod d) (t : ℕ)
    (hadd : Tracks [LaddLast] stAt stPlus 0)
    (hstAt_tgt : ∀ p : (Fin k₀ → ZMod d) × Fin q, stAt (tgtWire p) =
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 ((t * q + p.2.1 : ℕ) : ZMod d)))
    (hstPlus_tgt : ∀ p : (Fin k₀ → ZMod d) × Fin q, stPlus (tgtWire p) =
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 ((t * q + p.2.1 : ℕ) : ZMod d)) +
        Pi.single ⟨n - 1, by omega⟩ 1)
    (hstAt_ctrl : ∀ p i, stAt (ctrlMap p i) = Pi.single ⟨k₀ + 1 + i.1, by omega⟩ 1)
    (hstPlus_ctrl : ∀ p i, stPlus (ctrlMap p i) = Pi.single ⟨k₀ + 1 + i.1, by omega⟩ 1)
    (hpar_sweep : ∀ (st : Fin (n + m) → Fin n → ZMod d)
      (ang : ((Fin k₀ → ZMod d) × Fin q) → (Fin s → ZMod d) → ZMod d → ℝ),
      ∃ Csw : QuditCircuit d (n + m),
        QuditCircuit.depth Csw ≤ 2 * d ^ s ∧
        QuditCircuit.size Csw = 2 * P * d ^ s ∧
        Tracks Csw st st (fun x ↦ ∑ p : (Fin k₀ → ZMod d) × Fin q, ∑ u : Fin s → ZMod d,
          ang p u (dotProduct (st (tgtWire p) + ∑ i : Fin s, u i • st (ctrlMap p i)) x)))
    (θ' : (Fin n → ZMod d) → ZMod d → ℝ) :
    ∃ Cb : QuditCircuit d (n + m),
      QuditCircuit.depth Cb ≤ 4 * d ^ s + 4 ∧
      QuditCircuit.size Cb ≤ 4 * P * d ^ s + 4 * P ∧
      Tracks Cb stAt stAt (fun x ↦
        (∑ p : (Fin k₀ → ZMod d) × Fin q, if t * q + p.2.1 = 1 then
          θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1))
            (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) x) else 0) +
        (∑ p : (Fin k₀ → ZMod d) × Fin q, if t * q + p.2.1 < d then
          ∑ u ∈ projReps d s,
            let v := case3VecMid hks_eq hn p.1 ((t * q + p.2.1 : ℕ) : ZMod d) u
            θ' v (dotProduct v x) else 0) +
        (∑ p : (Fin k₀ → ZMod d) × Fin q, if t * q + p.2.1 < d then
          ∑ u : Fin s → ZMod d,
            let v := case3VecHi hks_eq hn p.1 ((t * q + p.2.1 : ℕ) : ZMod d) u
            θ' v (dotProduct v x) else 0)) := by
  classical
  let ang1 : ((Fin k₀ → ZMod d) × Fin q) → (Fin s → ZMod d) → ZMod d → ℝ := fun p u z ↦
    if u = 0 then
      if t * q + p.2.1 = 1 then
        θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) z
      else 0
    else if u ∈ projReps d s then
      if t * q + p.2.1 < d then
        θ' (case3VecMid hks_eq hn p.1 ((t * q + p.2.1 : ℕ) : ZMod d) u) z
      else 0
    else 0
  rcases hpar_sweep stAt ang1 with ⟨Csw1, hD1, hZ1, hT1⟩
  let ang2 : ((Fin k₀ → ZMod d) × Fin q) → (Fin s → ZMod d) → ZMod d → ℝ := fun p u z ↦
    if t * q + p.2.1 < d then
      θ' (case3VecHi hks_eq hn p.1 ((t * q + p.2.1 : ℕ) : ZMod d) u) z
    else 0
  rcases hpar_sweep stPlus ang2 with ⟨Csw2, hD2, hZ2, hT2⟩
  have hsub := tracks_adjoint hadd
  let Cb := Csw1 ++ [LaddLast] ++ Csw2 ++ QuditCircuit.adjoint [LaddLast]
  refine ⟨Cb, ?_, ?_, ?_⟩
  · have hda := QuditCircuit.depth_adjoint [LaddLast]
    simp only [Cb, QuditCircuit.depth_append, QuditCircuit.depth_cons,
      QuditCircuit.depth_nil] at hda ⊢
    omega
  · have hza := QuditCircuit.size_adjoint_le [LaddLast]
    have h2P : 2 * P * d ^ s + 2 * P * d ^ s = 4 * P * d ^ s := by ring
    simp only [Cb, QuditCircuit.size_append, hLaddLast_size] at hza ⊢
    omega
  · refine tracks_congr (tracks_append (tracks_append (tracks_append hT1 hadd) hT2) hsub)
      rfl ?_
    ext x
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hvec_u : ∀ u : Fin s → ZMod d,
          stAt (tgtWire p) + ∑ i : Fin s, u i • stAt (ctrlMap p i) =
            case3VecMid hks_eq hn p.1 ((t * q + p.2.1 : ℕ) : ZMod d) u := fun u ↦ by
        rw [hstAt_tgt p, Finset.sum_congr rfl (fun i _ ↦ by rw [hstAt_ctrl p i]), case3VecMid_eq]
      simp_rw [hvec_u]
      have h0_not_proj : (0 : Fin s → ZMod d) ∉ projReps d s := by
        rw [mem_projReps, isProjRep_iff]; rintro ⟨i, hi, _⟩
        have : Fact (1 < d) := ⟨hd⟩
        have hv := congrArg ZMod.val (show (0 : ZMod d) = 1 from hi)
        rw [ZMod.val_zero, ZMod.val_one] at hv
        exact Nat.zero_ne_one hv
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s → ZMod d))]
      have hterm0 : ang1 p 0
          (dotProduct (case3VecMid hks_eq hn p.1 ((t * q + p.2.1 : ℕ) : ZMod d) 0) x) =
          if t * q + p.2.1 = 1 then
            θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1))
              (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) x)
          else 0 := by
        simp only [ang1, ↓reduceIte, case3VecMid_eq, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero, add_zero]
        split_ifs with h1e
        · simp only [h1e, Nat.cast_one]
        · rfl
      rw [hterm0]
      congr 1
      have hsub_pr : projReps d s ⊆ (Finset.univ : Finset (Fin s → ZMod d)).erase 0 :=
        fun u hu ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ h0_not_proj (h0 ▸ hu), Finset.mem_univ u⟩
      rw [← Finset.sum_subset hsub_pr]
      · split_ifs with hlt
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu0 : u ≠ 0 := fun h0 ↦ h0_not_proj (h0 ▸ hu)
          simp only [ang1, hu0, ↓reduceIte, hu, hlt]
        · exact Finset.sum_eq_zero fun u hu ↦ by
            have hu0 : u ≠ 0 := fun h0 ↦ h0_not_proj (h0 ▸ hu)
            simp only [ang1, hu0, ↓reduceIte, hu, hlt]
      · intro u hu hnot
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        simp only [ang1, hu0, ↓reduceIte, hnot]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hvec_hi : ∀ u : Fin s → ZMod d,
          stPlus (tgtWire p) + ∑ i : Fin s, u i • stPlus (ctrlMap p i) =
            case3VecHi hks_eq hn p.1 ((t * q + p.2.1 : ℕ) : ZMod d) u := fun u ↦ by
        rw [hstPlus_tgt p, Finset.sum_congr rfl (fun i _ ↦ by rw [hstPlus_ctrl p i]),
          case3VecHi_eq, case3VecMid_eq]; abel
      simp_rw [hvec_hi, ang2]
      split_ifs with hlt
      · rfl
      · simp

private theorem case3_subcaseB_phaseSum {d n k₀ s q R : ℕ} [NeZero d] (hd : 1 < d)
    (hn : 2 ≤ n) (hks_eq : k₀ + 1 + s = n - 1) (hq1 : 1 ≤ q) (hd_le_Rq : d ≤ R * q)
    (θ' : (Fin n → ZMod d) → ZMod d → ℝ) (x : Fin n → ZMod d) :
    (∑ t : Fin R,
      ((∑ p : (Fin k₀ → ZMod d) × Fin q, if t.1 * q + p.2.1 = 1 then
          θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1))
            (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) x) else 0) +
       (∑ p : (Fin k₀ → ZMod d) × Fin q, if t.1 * q + p.2.1 < d then
          ∑ u ∈ projReps d s,
            let v := case3VecMid hks_eq hn p.1 ((t.1 * q + p.2.1 : ℕ) : ZMod d) u
            θ' v (dotProduct v x) else 0) +
       (∑ p : (Fin k₀ → ZMod d) × Fin q, if t.1 * q + p.2.1 < d then
          ∑ u : Fin s → ZMod d,
            let v := case3VecHi hks_eq hn p.1 ((t.1 * q + p.2.1 : ℕ) : ZMod d) u
            θ' v (dotProduct v x) else 0))) =
    ∑ r : Fin (n - k₀), ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩, θ' v (dotProduct v x) := by
  classical
  simp only [Finset.sum_add_distrib]
  have hsplit_rhs : ∑ r : Fin (n - k₀), ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩,
      θ' v (dotProduct v x) =
      (∑ v ∈ projRepsAt d n ⟨k₀, by omega⟩, θ' v (dotProduct v x)) +
      (∑ r : Fin s, ∑ v ∈ projRepsAt d n ⟨k₀ + 1 + r.1, by omega⟩, θ' v (dotProduct v x)) +
      (∑ v ∈ projRepsAt d n ⟨n - 1, by omega⟩, θ' v (dotProduct v x)) := by
    have h1 : n - k₀ = (s + 1) + 1 := by omega
    have heq1 := Fintype.sum_equiv (finCongr h1)
      (fun r : Fin (n - k₀) ↦ ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩,
        θ' v (dotProduct v x))
      (fun r : Fin ((s + 1) + 1) ↦ ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩,
        θ' v (dotProduct v x)) (fun r ↦ by simp)
    rw [heq1, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : (⟨k₀ + ((0 : Fin (s + 1)).castSucc).1, by omega⟩ : Fin n) = ⟨k₀, by omega⟩ :=
      Fin.ext (by simp)
    have hlast : (⟨k₀ + (Fin.last (s + 1)).1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    have hmid : ∀ r : Fin s,
        (⟨k₀ + (r.succ.castSucc).1, by omega⟩ : Fin n) = ⟨k₀ + 1 + r.1, by omega⟩ :=
      fun r ↦ Fin.ext (by simp; omega)
    simp_rw [hmid]
    rw [h0, hlast]
  rw [hsplit_rhs]
  congr 1
  · congr 1
    · simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have hc_eq : ∀ c : Fin k₀ → ZMod d,
          (∑ t : Fin R, ∑ j : Fin q, if t.1 * q + j.1 = 1 then
            θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1))
              (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1)) x) else 0) =
          θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1))
            (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc c 1)) x) := fun c ↦
        sum_tj_eq_one hq1 (by omega) _
      simp_rw [hc_eq]
      let eb : (Fin k₀ → ZMod d) ≃ {v // v ∈ projRepsAt d n ⟨k₀, by omega⟩} :=
        Equiv.ofBijective _ (padPrefix_snoc_one_bijective (d := d) ⟨k₀, by omega⟩)
      rw [← Finset.sum_attach (projRepsAt d n ⟨k₀, by omega⟩)]
      exact Equiv.sum_comp eb fun v ↦ θ' v.1 (dotProduct v.1 x)
    · simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have hc_eq : ∀ c : Fin k₀ → ZMod d,
          (∑ t : Fin R, ∑ j : Fin q, if t.1 * q + j.1 < d then
            ∑ u ∈ projReps d s,
              let v := case3VecMid hks_eq hn c ((t.1 * q + j.1 : ℕ) : ZMod d) u
              θ' v (dotProduct v x) else 0) =
          ∑ a : ZMod d, ∑ u ∈ projReps d s,
            let v := case3VecMid hks_eq hn c a u
            θ' v (dotProduct v x) := fun c ↦
        sum_tj_lt_eq hq1 hd_le_Rq (fun a : ZMod d ↦ ∑ u ∈ projReps d s,
          let v := case3VecMid hks_eq hn c a u
          θ' v (dotProduct v x))
      simp_rw [hc_eq]
      exact sum_case3VecMid_projReps hd hks_eq hn fun v ↦ θ' v (dotProduct v x)
  · simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    have hc_eq : ∀ c : Fin k₀ → ZMod d,
        (∑ t : Fin R, ∑ j : Fin q, if t.1 * q + j.1 < d then
          ∑ u : Fin s → ZMod d,
            let v := case3VecHi hks_eq hn c ((t.1 * q + j.1 : ℕ) : ZMod d) u
            θ' v (dotProduct v x) else 0) =
        ∑ a : ZMod d, ∑ u : Fin s → ZMod d,
          let v := case3VecHi hks_eq hn c a u
          θ' v (dotProduct v x) := fun c ↦
      sum_tj_lt_eq hq1 hd_le_Rq (fun a : ZMod d ↦ ∑ u : Fin s → ZMod d,
        let v := case3VecHi hks_eq hn c a u
        θ' v (dotProduct v x))
    simp_rw [hc_eq]
    exact sum_case3VecHi_all hks_eq hn fun v ↦ θ' v (dotProduct v x)

private theorem case3_subcaseB_parSweep {d n m s P B : ℕ} {Idx : Type*} [Fintype Idx] [NeZero d]
    (hd : 1 < d) (hs1 : 1 ≤ s) (hP_le_Bs : P ≤ B * s)
    (eIdx : Idx ≃ Fin P) (tgtWire : Idx → Fin (n + m)) (ctrlWire : Fin B → Fin s → Fin (n + m))
    (htgt_inj : Function.Injective tgtWire)
    (hctrl_inj_pair : Function.Injective (fun p : Fin B × Fin s ↦ ctrlWire p.1 p.2))
    (hdisj_ct : ∀ b i p, ctrlWire b i ≠ tgtWire p) :
    ∃ blkOf : Idx → Fin B,
      ∀ (st : Fin (n + m) → Fin n → ZMod d) (ang : Idx → (Fin s → ZMod d) → ZMod d → ℝ),
        ∃ Csw : QuditCircuit d (n + m),
          QuditCircuit.depth Csw ≤ 2 * d ^ s ∧
          QuditCircuit.size Csw = 2 * P * d ^ s ∧
          Tracks Csw st st (fun x ↦ ∑ p : Idx, ∑ u : Fin s → ZMod d,
            ang p u (dotProduct (st (tgtWire p) + ∑ i : Fin s,
              u i • st (ctrlWire (blkOf p) i)) x)) := by
  classical
  let kb : Fin B → ℕ := fun b ↦ min s (P - b.1 * s)
  have hkb_le : ∀ b : Fin B, kb b ≤ s := fun _ ↦ min_le_left _ _
  have hflatIdx : ∀ p : Σ b : Fin B, Fin (kb b), p.1.1 * s + p.2.1 < P := fun ⟨b, a⟩ ↦ by
    dsimp only
    have ha : a.1 < P - b.1 * s := lt_of_lt_of_le a.2 (min_le_right _ _)
    have hbl : b.1 * s < P := by
      by_contra hge; push Not at hge
      have h0 : P - b.1 * s = 0 := Nat.sub_eq_zero_of_le hge
      omega
    omega
  have hsig_eq : ∀ x y : Σ b : Fin B, Fin (kb b), x.1.1 = y.1.1 → x.2.1 = y.2.1 → x = y := by
    rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h1 h2
    obtain rfl : b₁ = b₂ := Fin.ext h1
    exact congrArg (Sigma.mk b₁) (Fin.ext h2)
  let blkEquiv : (Σ b : Fin B, Fin (kb b)) ≃ Fin P :=
    { toFun := fun p ↦ ⟨p.1.1 * s + p.2.1, hflatIdx p⟩
      invFun := fun r ↦
        have hqb : r.1 / s < B := by
          by_contra hge; push Not at hge
          have h1 : B * s ≤ (r.1 / s) * s := Nat.mul_le_mul_right s hge
          have h2 : (r.1 / s) * s ≤ r.1 := Nat.div_mul_le_self _ _
          omega
        have hrm : r.1 % s < kb ⟨r.1 / s, hqb⟩ := by
          simp only [kb, lt_min_iff]
          have hdm := Nat.div_add_mod r.1 s
          have hlt := Nat.mod_lt r.1 (by omega : 0 < s)
          rw [mul_comm] at hdm; exact ⟨hlt, by omega⟩
        ⟨⟨r.1 / s, hqb⟩, ⟨r.1 % s, hrm⟩⟩
      left_inv := fun ⟨b, a⟩ ↦ by
        have ha : a.1 < s := lt_of_lt_of_le a.2 (min_le_left _ _)
        have hq : (b.1 * s + a.1) / s = b.1 := by
          rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt ha, zero_add]
        have hr : (b.1 * s + a.1) % s = a.1 := by
          rw [Nat.add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        exact hsig_eq _ _ hq hr
      right_inv := fun r ↦ Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
  let blkIdx : (b : Fin B) → Fin (kb b) → Idx := fun b a ↦ eIdx.symm (blkEquiv ⟨b, a⟩)
  let blkTgt : (b : Fin B) → Fin (kb b) → Fin (n + m) := fun b a ↦ tgtWire (blkIdx b a)
  have hblkTgt_inj : ∀ b : Fin B, Function.Injective (blkTgt b) := fun b a₁ a₂ h ↦
    eq_of_heq (Sigma.mk.inj (blkEquiv.injective (eIdx.symm.injective (htgt_inj h)))).2
  have hblkCtrl_inj : ∀ b : Fin B, Function.Injective (ctrlWire b) := fun b i₁ i₂ h ↦
    congr_arg Prod.snd (hctrl_inj_pair (a₁ := (b, i₁)) (a₂ := (b, i₂)) h)
  have hblk_disj_ct : ∀ b : Fin B, ∀ i j, ctrlWire b i ≠ blkTgt b j := fun b i j ↦
    hdisj_ct b i (blkIdx b j)
  let Sblk : Fin B → Finset (Fin (n + m)) := fun b ↦
    Finset.univ.image (ctrlWire b) ∪ Finset.univ.image (blkTgt b)
  have hSblk_pw : (List.finRange B).Pairwise fun b₁ b₂ ↦ Disjoint (Sblk b₁) (Sblk b₂) := by
    refine (List.nodup_finRange B).imp fun {b₁ b₂} hne ↦ ?_
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Sblk, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw1 hw2
    rcases hw1 with ⟨i₁, rfl⟩ | ⟨a₁, rfl⟩ <;> rcases hw2 with ⟨i₂, h2⟩ | ⟨a₂, h2⟩
    · exact hne (congr_arg Prod.fst
        (hctrl_inj_pair (a₁ := (b₂, i₂)) (a₂ := (b₁, i₁)) h2)).symm
    · exact hdisj_ct b₁ i₁ (blkIdx b₂ a₂) h2.symm
    · exact hdisj_ct b₂ i₂ (blkIdx b₁ a₁) h2
    · exact hne (Sigma.mk.inj (blkEquiv.injective (eIdx.symm.injective (htgt_inj h2.symm)))).1
  refine ⟨fun p ↦ (blkEquiv.symm (eIdx p)).1, fun st ang ↦ ?_⟩
  let Cfun : Fin B → QuditCircuit d (n + m) := fun b ↦
    parallelGraySweep hd hs1 (hkb_le b) (ctrlWire b) (blkTgt b)
      (hblkCtrl_inj b) (hblkTgt_inj b) (hblk_disj_ct b) (fun a ↦ ang (blkIdx b a))
  have hsupp : ∀ b ∈ List.finRange B, SupportIn (Sblk b) (Cfun b) := fun b _ ↦
    supportIn_of_allGates (allGates_parallelGraySweep ..)
  let Csw := (parallelCombineWithSupp (List.finRange B) Sblk Cfun hsupp hSblk_pw).1
  refine ⟨Csw, ?_, ?_, ?_⟩
  · exact depth_parallelCombineWithSupp_le _ _ _ _ _ (2 * d ^ s) fun b _ ↦ by
      rw [depth_parallelGraySweep]
  · rw [size_parallelCombineWithSupp]
    have hmap : (List.finRange B).map (fun b ↦ QuditCircuit.size (Cfun b)) =
        (List.finRange B).map (fun b ↦ 2 * kb b * d ^ s) :=
      List.map_congr_left fun b _ ↦ size_parallelGraySweep ..
    rw [hmap, ← List.sum_toFinset _ (List.nodup_finRange B)]
    have hto : (List.finRange B).toFinset = Finset.univ := by ext b; simp
    rw [hto]
    have hsum_kb : ∑ b : Fin B, kb b = P := by
      have hc := Fintype.card_congr blkEquiv
      simpa only [Fintype.card_sigma, Fintype.card_fin] using hc
    calc ∑ b : Fin B, 2 * kb b * d ^ s
        = 2 * (∑ b : Fin B, kb b) * d ^ s := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = 2 * P * d ^ s := by rw [hsum_kb]
  · have hflat : ∀ (l : List (Fin B)),
        Tracks (l.flatMap Cfun) st st (fun x ↦ (l.map fun b ↦ ∑ a : Fin (kb b),
          ∑ u : Fin s → ZMod d, ang (blkIdx b a) u
            (dotProduct (st (blkTgt b a) + ∑ i : Fin s, u i • st (ctrlWire b i)) x)).sum) := by
      intro l; induction l with
      | nil => exact tracks_congr (tracks_nil _) rfl (by ext x; simp only [List.map_nil,
          List.sum_nil, Pi.zero_apply])
      | cons b bs ihb =>
        rw [List.flatMap_cons]
        refine tracks_congr (tracks_append (tracks_parallelGraySweep ..) ihb) rfl ?_
        ext x; simp only [Pi.add_apply, List.map_cons, List.sum_cons]
    have htr := tracks_of_eval_eq
      (eval_parallelCombineWithSupp_eq_flatMap (List.finRange B) Sblk Cfun hsupp hSblk_pw).symm
      (hflat (List.finRange B))
    refine tracks_congr htr rfl ?_
    ext x
    have hto : (List.finRange B).toFinset = Finset.univ := by ext b; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange B), hto]
    have hsig : ∑ b : Fin B, ∑ a : Fin (kb b), ∑ u : Fin s → ZMod d,
          ang (blkIdx b a) u
            (dotProduct (st (blkTgt b a) + ∑ i : Fin s, u i • st (ctrlWire b i)) x) =
        ∑ q' : Σ b : Fin B, Fin (kb b), ∑ u : Fin s → ZMod d,
          ang (blkIdx q'.1 q'.2) u
            (dotProduct (st (blkTgt q'.1 q'.2) +
              ∑ i : Fin s, u i • st (ctrlWire q'.1 i)) x) :=
      (Fintype.sum_sigma (f := fun q' : Σ b : Fin B, Fin (kb b) ↦ ∑ u : Fin s → ZMod d,
        ang (blkIdx q'.1 q'.2) u
          (dotProduct (st (blkTgt q'.1 q'.2) +
            ∑ i : Fin s, u i • st (ctrlWire q'.1 i)) x))).symm
    rw [hsig]
    have hcomp := Equiv.sum_comp (blkEquiv.trans eIdx.symm) (fun p : Idx ↦
      ∑ u : Fin s → ZMod d, ang p u (dotProduct (st (tgtWire p) + ∑ i : Fin s,
        u i • st (ctrlWire (blkEquiv.symm (eIdx p)).1 i)) x))
    refine (Finset.sum_congr rfl fun q' _ ↦ ?_).trans hcomp
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply, blkIdx, blkTgt]

private theorem case3_subcaseB {d n m k₀ q P R : ℕ} [Fact (Nat.Prime d)]
    (hn : 2 ≤ n) (hk_le : k₀ + 3 ≤ n) (hq1 : 1 ≤ q)
    (h10P_le_m : 10 * P ≤ m) (hn_le_P : n ≤ P)
    (hnm_le_28P : n + m ≤ 28 * P) (hP_lt_dn1 : P < d ^ (n - 1))
    (hd_le_Rq : d ≤ R * q) (hRP_le : R * P ≤ 2 * d ^ (k₀ + 1))
    (hclogP : Nat.clog 2 (P + 1) ≤ n * Nat.clog 2 d + 1)
    (eIdx : ((Fin k₀ → ZMod d) × Fin q) ≃ Fin P)
    (copyK0 tgtWire copyLast : ((Fin k₀ → ZMod d) × Fin q) → Fin (n + m))
    (hcopyK0_inj : Function.Injective copyK0)
    (htgt_inj : Function.Injective tgtWire)
    (hcopyLast_inj : Function.Injective copyLast)
    (hcopyK0_rng : ∀ p, n + 3 * P ≤ (copyK0 p).1 ∧ (copyK0 p).1 < n + 4 * P)
    (htgt_rng : ∀ p, n + 4 * P ≤ (tgtWire p).1 ∧ (tgtWire p).1 < n + 5 * P)
    (hcopyLast_rng : ∀ p, n + 7 * P ≤ (copyLast p).1 ∧ (copyLast p).1 < n + 8 * P)
    (stTree stBase0 : Fin (n + m) → Fin n → ZMod d)
    (Csetup0 : QuditCircuit d (n + m))
    (hDsetup0 : QuditCircuit.depth Csetup0 ≤ 3 * n * max 1 (Nat.clog 2 d) + 6)
    (hZsetup0 : QuditCircuit.size Csetup0 ≤ 7 * P)
    (hTsetup0 : Tracks Csetup0 stTree stBase0 0)
    (hB_data : ∀ i : Fin n, stBase0 ⟨i.1, by omega⟩ = Pi.single i 1)
    (hB_ctrlZero : ∀ w : Fin (n + m), n + 5 * P ≤ w.1 → w.1 < n + 7 * P → stBase0 w = 0)
    (hB_tgt : ∀ p, stBase0 (tgtWire p) =
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 (p.2.1 : ZMod d)))
    (hB_k0 : ∀ p, stBase0 (copyK0 p) = (q : ZMod d) • Pi.single ⟨k₀, by omega⟩ 1)
    (hB_last : ∀ p, stBase0 (copyLast p) = Pi.single ⟨n - 1, by omega⟩ 1)
    (θ' : (Fin n → ZMod d) → ZMod d → ℝ) :
    ∃ Ctail : QuditCircuit d (n + m),
      QuditCircuit.depth Ctail ≤
        520 * (d ^ (n - 1) / (n + m) + n * max 1 (Nat.clog 2 d)) ∧
      QuditCircuit.size Ctail ≤ 60 * d ^ (n - 1) ∧
      Tracks Ctail stTree stTree
        (fun x ↦ ∑ r : Fin (n - k₀),
          ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩, θ' v (dotProduct v x)) := by
  classical
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  let Idx := (Fin k₀ → ZMod d) × Fin q
  have hcardIdx : Fintype.card Idx = P := by rw [Fintype.card_congr eIdx, Fintype.card_fin]
  let idxList : List Idx := (Finset.univ : Finset Idx).toList
  have hidx_nd : idxList.Nodup := Finset.nodup_toList _
  have hlen_idx : idxList.length = P := by
    rw [Finset.length_toList, Finset.card_univ, hcardIdx]
  have hdisj_kt : ∀ p₁ p₂, copyK0 p₁ ≠ tgtWire p₂ := fun p₁ p₂ h ↦ by
    have h1 := hcopyK0_rng p₁; have h2 := htgt_rng p₂; have hv := congr_arg Fin.val h; omega
  have hdisj_lt : ∀ p₁ p₂, copyLast p₁ ≠ tgtWire p₂ := fun p₁ p₂ h ↦ by
    have h1 := hcopyLast_rng p₁; have h2 := htgt_rng p₂; have hv := congr_arg Fin.val h; omega
  let lastPairs : List (Fin (n + m) × Fin (n + m)) := idxList.map fun p ↦ (copyLast p, tgtWire p)
  have hlast_ne : ∀ pq ∈ lastPairs, pq.1 ≠ pq.2 := fun pq hpq ↦ by
    rcases List.mem_map.mp hpq with ⟨p, _, rfl⟩; exact hdisj_lt p p
  have hlast_disj : lastPairs.Pairwise fun p₁ p₂ ↦
      Disjoint ({p₁.1, p₁.2} : Finset (Fin (n + m))) {p₂.1, p₂.2} := by
    rw [List.pairwise_map]
    refine hidx_nd.imp fun {p₁ p₂} hne ↦ ?_
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    intro w hw1 hw2
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · exact hne (hcopyLast_inj (h1.symm.trans h2))
    · exact hdisj_lt p₁ p₂ (h1.symm.trans h2)
    · exact hdisj_lt p₂ p₁ (h2.symm.trans h1)
    · exact hne (htgt_inj (h1.symm.trans h2))
  let LaddLast := sumLayerPairs (d := d) lastPairs hlast_ne hlast_disj
  have hLaddLast_size : QuditCircuit.size [LaddLast] = P := by
    rw [size_sumLayerPairs]; simp [lastPairs, hlen_idx]
  let s : ℕ := n - 2 - k₀
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hks_eq : k₀ + 1 + s = n - 1 := by dsimp [s]; omega
  have hs_lt_P : s < P := by dsimp [s]; omega
  let B : ℕ := (P + s - 1) / s
  have hB1 : 1 ≤ B := Nat.div_pos (by omega) (by omega)
  have hB_le_P : B ≤ P := by
    dsimp [B]
    have hP1 : 1 ≤ P := by omega
    have hle_mul : P + s ≤ P * s + 1 := by nlinarith
    have h1 : (P + s - 1) / s ≤ (P * s) / s := Nat.div_le_div_right (by omega)
    rwa [Nat.mul_div_cancel P (by omega)] at h1
  have hBs_le : B * s ≤ 2 * P := by
    have h1 : B * s ≤ P + s - 1 := by
      change (P + s - 1) / s * s ≤ P + s - 1
      rw [mul_comm]; exact Nat.mul_div_le _ _
    omega
  have hP_le_Bs : P ≤ B * s := by
    have hdm := Nat.div_add_mod (P + s - 1) s
    have hmod := Nat.mod_lt (P + s - 1) (by omega : 0 < s)
    change P ≤ (P + s - 1) / s * s
    rw [mul_comm]; omega
  let ctrlWire : Fin B → Fin s → Fin (n + m) := fun b i ↦
    ⟨n + 5 * P + (b.1 * s + i.1), by
      have hb : b.1 * s + i.1 < B * s := by
        have hle : (b.1 + 1) * s ≤ B * s := Nat.mul_le_mul_right s b.2
        have : (b.1 + 1) * s = b.1 * s + s := by ring
        omega
      omega⟩
  have hctrl_rng : ∀ b i, n + 5 * P ≤ (ctrlWire b i).1 ∧ (ctrlWire b i).1 < n + 7 * P :=
      fun b i ↦ by
    dsimp [ctrlWire]
    have hb : b.1 * s + i.1 < B * s := by
      have hle : (b.1 + 1) * s ≤ B * s := Nat.mul_le_mul_right s b.2
      have : (b.1 + 1) * s = b.1 * s + s := by ring
      omega
    omega
  have hctrl_inj_pair : Function.Injective (fun p : Fin B × Fin s ↦ ctrlWire p.1 p.2) := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
    have hv := congr_arg Fin.val h; dsimp [ctrlWire] at hv
    have heq : b₁.1 * s + i₁.1 = b₂.1 * s + i₂.1 := by omega
    have hb : b₁.1 = b₂.1 := by
      have d1 : (b₁.1 * s + i₁.1) / s = b₁.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt i₁.2, zero_add]
      have d2 : (b₂.1 * s + i₂.1) / s = b₂.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt i₂.2, zero_add]
      rw [← d1, heq, d2]
    exact Prod.ext (Fin.ext hb) (Fin.ext (by nlinarith))
  have hfanCtrl := exists_parallel_fanout (d := d) (n := n) (m := m) (ι := Fin s)
    (src := fun i ↦ ⟨k₀ + 1 + i.1, by omega⟩)
    (dsts := fun i ↦ (List.finRange B).map fun b ↦ ctrlWire b i)
    (hsrc := fun i h ↦ by
      rcases List.mem_map.mp h with ⟨b, _, heq⟩
      have hr := hctrl_rng b i; have hv := congr_arg Fin.val heq; dsimp only at hv; omega)
    (hnd := fun i ↦ (List.nodup_finRange B).map fun b₁ b₂ h ↦
      congr_arg Prod.fst (hctrl_inj_pair (a₁ := (b₁, i)) (a₂ := (b₂, i)) h))
    (hdisj := fun i₁ i₂ hne ↦ by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_finRange,
        true_and] at hw1 hw2
      rcases hw1 with rfl | ⟨b₁, rfl⟩ <;> rcases hw2 with h2 | ⟨b₂, h2⟩
      · exact hne (Fin.ext (by have hv := congr_arg Fin.val h2; dsimp only at hv; omega))
      · have hr := hctrl_rng b₂ i₂; have hv := congr_arg Fin.val h2; dsimp only at hv; omega
      · have hr := hctrl_rng b₁ i₁; have hv := congr_arg Fin.val h2; dsimp only at hv; omega
      · exact hne (congr_arg Prod.snd
          (hctrl_inj_pair (a₁ := (b₂, i₂)) (a₂ := (b₁, i₁)) h2)).symm)
    (D := n * Nat.clog 2 d + 1)
    (hD := fun _ ↦ by
      rw [List.length_map, List.length_finRange]
      exact le_trans (Nat.clog_mono_right 2 (Nat.add_le_add_right hB_le_P 1)) hclogP)
  rcases hfanCtrl with ⟨CfanCtrl, hCfanCtrl_depth, hCfanCtrl_size_sum, hCfanCtrl_tracks⟩
  have hCfanCtrl_size : QuditCircuit.size CfanCtrl ≤ 2 * P := by
    rw [hCfanCtrl_size_sum]
    simp only [List.length_map, List.length_finRange, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [mul_comm]; exact hBs_le
  let stBase1 : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if h : ∃ p : Fin B × Fin s, ctrlWire p.1 p.2 = w then
      Pi.single ⟨k₀ + 1 + h.choose.2.1, by omega⟩ 1
    else stBase0 w
  have hCfanCtrl_tr : Tracks CfanCtrl stBase0 stBase1 0 := by
    refine tracks_congr (hCfanCtrl_tracks stBase0 fun i w hw ↦ ?_) ?_ rfl
    · rcases List.mem_map.mp hw with ⟨b, _, rfl⟩
      exact hB_ctrlZero (ctrlWire b i) (hctrl_rng b i).1 (hctrl_rng b i).2
    · ext w j
      have heq_ex : (∃ i : Fin s, w ∈ (List.finRange B).map fun b ↦ ctrlWire b i) ↔
          (∃ p : Fin B × Fin s, ctrlWire p.1 p.2 = w) := by
        constructor
        · rintro ⟨i, hi⟩; rcases List.mem_map.mp hi with ⟨b, _, rfl⟩; exact ⟨(b, i), rfl⟩
        · rintro ⟨⟨b, i⟩, rfl⟩; exact ⟨i, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
      by_cases h1 : ∃ i : Fin s, w ∈ (List.finRange B).map fun b ↦ ctrlWire b i
      · have h2 := heq_ex.mp h1
        have hch : h1.choose = h2.choose.2 := by
          rcases List.mem_map.mp h1.choose_spec with ⟨b, _, hb⟩
          exact congr_arg Prod.snd (hctrl_inj_pair (a₁ := (b, h1.choose)) (a₂ := h2.choose)
            (hb.trans h2.choose_spec.symm))
        simp only [stBase1, h1, h2, ↓reduceDIte, hch]
        rw [hB_data ⟨k₀ + 1 + h2.choose.2.1, by omega⟩]
      · have h2 : ¬ ∃ p : Fin B × Fin s, ctrlWire p.1 p.2 = w := fun h ↦ h1 (heq_ex.mpr h)
        simp only [stBase1, h1, h2, ↓reduceDIte]
  rcases case3_subcaseB_parSweep hd hs1 hP_le_Bs eIdx tgtWire ctrlWire htgt_inj hctrl_inj_pair
      (fun b i p h ↦ by
        have h1 := hctrl_rng b i; have h2 := htgt_rng p; have hv := congr_arg Fin.val h; omega)
      with ⟨blkOf, hpar_sweep⟩
  have hB1_tgt : ∀ p : Idx, stBase1 (tgtWire p) =
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 (p.2.1 : ZMod d)) := fun p ↦ by
    have hnc : ¬ ∃ q' : Fin B × Fin s, ctrlWire q'.1 q'.2 = tgtWire p := by
      rintro ⟨⟨b, i⟩, heq⟩; dsimp only at heq
      have h1 := hctrl_rng b i; have h2 := htgt_rng p; have hv := congr_arg Fin.val heq; omega
    simp only [stBase1, hnc, ↓reduceDIte, hB_tgt]
  have hB1_k0 : ∀ p : Idx, stBase1 (copyK0 p) = (q : ZMod d) • Pi.single ⟨k₀, by omega⟩ 1 :=
      fun p ↦ by
    have hnc : ¬ ∃ q' : Fin B × Fin s, ctrlWire q'.1 q'.2 = copyK0 p := by
      rintro ⟨⟨b, i⟩, heq⟩; dsimp only at heq
      have h1 := hctrl_rng b i; have h2 := hcopyK0_rng p; have hv := congr_arg Fin.val heq; omega
    simp only [stBase1, hnc, ↓reduceDIte, hB_k0]
  let stAt : ℕ → Fin (n + m) → Fin n → ZMod d := fun t w ↦
    if h : ∃ p : Idx, tgtWire p = w then
      padPrefix (by omega : k₀ + 1 ≤ n)
        (Fin.snoc h.choose.1 ((t * q + h.choose.2.1 : ℕ) : ZMod d))
    else stBase1 w
  have hstAt_ctrl : ∀ (t : ℕ) (b : Fin B) (i : Fin s),
      stAt t (ctrlWire b i) = Pi.single ⟨k₀ + 1 + i.1, by omega⟩ 1 := fun t b i ↦ by
    have hnt : ¬ ∃ p : Idx, tgtWire p = ctrlWire b i := by
      rintro ⟨p, heq⟩
      have h1 := hctrl_rng b i; have h2 := htgt_rng p; have hv := congr_arg Fin.val heq; omega
    have hex : ∃ q' : Fin B × Fin s, ctrlWire q'.1 q'.2 = ctrlWire b i := ⟨(b, i), rfl⟩
    have hch : hex.choose = (b, i) := hctrl_inj_pair hex.choose_spec
    simp only [stAt, hnt, ↓reduceDIte, stBase1, hex, hch]
  have hbody_ex : ∀ t : Fin R,
      ∃ Cb : QuditCircuit d (n + m),
        QuditCircuit.depth Cb ≤ 4 * d ^ s + 4 ∧
        QuditCircuit.size Cb ≤ 4 * P * d ^ s + 4 * P ∧
        Tracks Cb (stAt t.1) (stAt t.1) (fun x ↦
          (∑ p : Idx, if t.1 * q + p.2.1 = 1 then
            θ' (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1))
              (dotProduct (padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 1)) x) else 0) +
          (∑ p : Idx, if t.1 * q + p.2.1 < d then
            ∑ u ∈ projReps d s,
              let v := case3VecMid hks_eq hn p.1 ((t.1 * q + p.2.1 : ℕ) : ZMod d) u
              θ' v (dotProduct v x) else 0) +
          (∑ p : Idx, if t.1 * q + p.2.1 < d then
            ∑ u : Fin s → ZMod d,
              let v := case3VecHi hks_eq hn p.1 ((t.1 * q + p.2.1 : ℕ) : ZMod d) u
              θ' v (dotProduct v x) else 0)) := by
    intro t
    let stPlus : Fin (n + m) → Fin n → ZMod d := fun w ↦
      if h : ∃ p : Idx, tgtWire p = w then
        padPrefix (by omega : k₀ + 1 ≤ n)
          (Fin.snoc h.choose.1 ((t.1 * q + h.choose.2.1 : ℕ) : ZMod d)) +
          Pi.single ⟨n - 1, by omega⟩ 1
      else stBase1 w
    have hadd : Tracks [LaddLast] (stAt t.1) stPlus 0 := by
      refine tracks_congr (tracks_sumLayerPairs (stAt t.1) lastPairs hlast_ne hlast_disj) ?_ rfl
      ext w j
      by_cases h : ∃ p : Idx, tgtWire p = w
      · rcases h with ⟨p, rfl⟩
        have htg : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
        have htg_ch : htg.choose = p := htgt_inj htg.choose_spec
        have hp_ex : ∃ pq ∈ lastPairs, pq.2 = tgtWire p :=
          ⟨(copyLast p, tgtWire p), List.mem_map.mpr ⟨p,
            Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
        have hp_ch : hp_ex.choose = (copyLast p, tgtWire p) := by
          rcases List.mem_map.mp hp_ex.choose_spec.1 with ⟨p', _, hp'_eq⟩
          have hpeq : p' = p := htgt_inj (by
            have h2 := congr_arg Prod.snd hp'_eq; exact h2.trans hp_ex.choose_spec.2)
          rw [← hp'_eq, hpeq]
        have hcl_nt : ¬ ∃ p' : Idx, tgtWire p' = copyLast p := by
          rintro ⟨p', heq⟩; exact hdisj_lt p p' heq.symm
        have hcl_nc : ¬ ∃ q' : Fin B × Fin s, ctrlWire q'.1 q'.2 = copyLast p := by
          rintro ⟨⟨b, i⟩, heq⟩; dsimp only at heq
          have h1 := hctrl_rng b i; have h2 := hcopyLast_rng p
          have hv := congr_arg Fin.val heq; omega
        simp only [hp_ex, ↓reduceDIte, hp_ch, stAt, stPlus, htg, htg_ch, hcl_nt, stBase1, hcl_nc,
          hB_last]
      · have hnot_p : ¬ ∃ pq ∈ lastPairs, pq.2 = w := by
          rintro ⟨pq, hpq, h2eq⟩; rcases List.mem_map.mp hpq with ⟨p', _, rfl⟩; exact h ⟨p', h2eq⟩
        simp only [hnot_p, ↓reduceDIte, stAt, stPlus, h]
    exact case3_subcaseB_body hd hn hks_eq tgtWire
      (fun p i ↦ ctrlWire (blkOf p) i) LaddLast hLaddLast_size
      (stAt t.1) stPlus t.1 hadd
      (fun p ↦ by
        have htg : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
        have htg_ch : htg.choose = p := htgt_inj htg.choose_spec
        simp only [stAt, htg, ↓reduceDIte, htg_ch])
      (fun p ↦ by
        have htg : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
        have htg_ch : htg.choose = p := htgt_inj htg.choose_spec
        simp only [stPlus, htg, ↓reduceDIte, htg_ch])
      (fun p i ↦ hstAt_ctrl t.1 (blkOf p) i)
      (fun p i ↦ by
        let b := blkOf p
        have hnt : ¬ ∃ p' : Idx, tgtWire p' = ctrlWire b i := by
          rintro ⟨p', heq⟩
          have h1 := hctrl_rng b i; have h2 := htgt_rng p'
          have hv := congr_arg Fin.val heq; omega
        have hex : ∃ q' : Fin B × Fin s, ctrlWire q'.1 q'.2 = ctrlWire b i := ⟨(b, i), rfl⟩
        have hch : hex.choose = (b, i) := hctrl_inj_pair hex.choose_spec
        change stPlus (ctrlWire b i) = _
        simp only [stPlus, hnt, ↓reduceDIte, stBase1, hex, hch])
      hpar_sweep θ'
  choose Cbody hDb hZb hTb using hbody_ex
  rcases exists_case3_stride_loop (by omega) eIdx copyK0 tgtWire hcopyK0_inj htgt_inj hdisj_kt
      stBase1 hB1_tgt hB1_k0 (4 * d ^ s + 4) (4 * P * d ^ s + 4 * P) Cbody _
      hDb hZb hTb with ⟨Cloop, hDloop, hZloop, hTloop⟩
  let Csetup1 := Csetup0 ++ CfanCtrl
  let Ctail := Csetup1 ++ Cloop ++ Csetup1.adjoint
  have hTsetup1 : Tracks Csetup1 stTree stBase1 0 :=
    tracks_congr (tracks_append hTsetup0 hCfanCtrl_tr) rfl (by simp)
  refine ⟨Ctail, ?_, ?_, ?_⟩
  · have hRPds_le : R * P * d ^ s ≤ 2 * d ^ (n - 1) := by
      calc R * P * d ^ s ≤ (2 * d ^ (k₀ + 1)) * d ^ s := Nat.mul_le_mul_right _ hRP_le
        _ = 2 * (d ^ (k₀ + 1) * d ^ s) := by ring
        _ = 2 * d ^ (n - 1) := by rw [← pow_add, hks_eq]
    have hRds_div : R * d ^ s ≤ 56 * (d ^ (n - 1) / (n + m) + 1) := by
      have hmul : (n + m) * (R * d ^ s) ≤ 56 * d ^ (n - 1) := by
        calc (n + m) * (R * d ^ s) ≤ (28 * P) * (R * d ^ s) := Nat.mul_le_mul_right _ hnm_le_28P
          _ = 28 * (R * P * d ^ s) := by ring
          _ ≤ 28 * (2 * d ^ (n - 1)) := Nat.mul_le_mul_left 28 hRPds_le
          _ = 56 * d ^ (n - 1) := by ring
      have hdm := Nat.div_add_mod (d ^ (n - 1)) (n + m)
      have hmod := Nat.mod_lt (d ^ (n - 1)) (by omega : 0 < n + m)
      have hlt : d ^ (n - 1) < (n + m) * (d ^ (n - 1) / (n + m) + 1) := by
        rw [mul_add, mul_one]; omega
      have hmlt : (n + m) * (R * d ^ s) < (n + m) * (56 * (d ^ (n - 1) / (n + m) + 1)) := by
        calc (n + m) * (R * d ^ s) ≤ 56 * d ^ (n - 1) := hmul
          _ < 56 * ((n + m) * (d ^ (n - 1) / (n + m) + 1)) :=
                Nat.mul_lt_mul_of_pos_left hlt (by omega)
          _ = (n + m) * (56 * (d ^ (n - 1) / (n + m) + 1)) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmlt)
    have hds1 : 1 ≤ d ^ s := Nat.one_le_pow s d (by omega)
    have hRloop : R * (4 * d ^ s + 4 + 1) ≤ 9 * (R * d ^ s) := by
      calc R * (4 * d ^ s + 4 + 1) ≤ R * (9 * d ^ s) := Nat.mul_le_mul_left R (by omega)
        _ = 9 * (R * d ^ s) := by ring
    have h1log : Nat.clog 2 d ≤ max 1 (Nat.clog 2 d) := le_max_right _ _
    have h3log : n * Nat.clog 2 d ≤ n * max 1 (Nat.clog 2 d) := Nat.mul_le_mul_left n h1log
    have h3n : 3 * n * max 1 (Nat.clog 2 d) = 3 * (n * max 1 (Nat.clog 2 d)) := by ring
    have h4n : 4 * n * max 1 (Nat.clog 2 d) = 4 * (n * max 1 (Nat.clog 2 d)) := by ring
    have hDs1 : QuditCircuit.depth Csetup1 ≤ 4 * n * max 1 (Nat.clog 2 d) + 7 := by
      simp only [Csetup1, QuditCircuit.depth_append]; omega
    have hda := QuditCircuit.depth_adjoint Csetup1
    have hnlog : 2 ≤ n * max 1 (Nat.clog 2 d) :=
      le_trans hn (Nat.le_mul_of_pos_right n (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
    have hdiv0 : 0 ≤ d ^ (n - 1) / (n + m) := Nat.zero_le _
    simp only [Ctail, QuditCircuit.depth_append]
    omega
  · have hRPds_le : R * P * d ^ s ≤ 2 * d ^ (n - 1) := by
      calc R * P * d ^ s ≤ (2 * d ^ (k₀ + 1)) * d ^ s := Nat.mul_le_mul_right _ hRP_le
        _ = 2 * (d ^ (k₀ + 1) * d ^ s) := by ring
        _ = 2 * d ^ (n - 1) := by rw [← pow_add, hks_eq]
    have hds1 : 1 ≤ d ^ s := Nat.one_le_pow s d (by omega)
    have hZs1 : QuditCircuit.size Csetup1 ≤ 9 * P := by
      simp only [Csetup1, QuditCircuit.size_append]; omega
    have hza := QuditCircuit.size_adjoint_le Csetup1
    have hZlp : R * (4 * P * d ^ s + 4 * P + P) ≤ 9 * (R * P * d ^ s) := by
      have hPds : P ≤ P * d ^ s := Nat.le_mul_of_pos_right P hds1
      have h4P : 4 * P * d ^ s = 4 * (P * d ^ s) := by ring
      calc R * (4 * P * d ^ s + 4 * P + P) ≤ R * (9 * (P * d ^ s)) :=
            Nat.mul_le_mul_left R (by omega)
        _ = 9 * (R * P * d ^ s) := by ring
    simp only [Ctail, QuditCircuit.size_append]
    omega
  · refine tracks_congr (tracks_append (tracks_append hTsetup1 hTloop)
      (tracks_adjoint hTsetup1)) rfl ?_
    ext x
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero]
    exact case3_subcaseB_phaseSum hd hn hks_eq hq1 hd_le_Rq θ' x

/-! ### 2. Case 3: Intermediate-ancilla regime (`2 ≤ n`, `20 * n ≤ m < 4 * d^(n - 1)`) -/

/-- **Low-depth diagonal unitary synthesis — Case 3 (intermediate ancilla regime, Section 3.4)**:
For prime `d`, `2 ≤ n`, and `20 * n ≤ m < 4 * d^(n - 1)`, any `n`-qudit diagonal unitary `U` is
implemented with clean ancillas in depth `≤ 560 * (d^(n - 1) / (n + m) + n * max 1 (Nat.clog 2 d))`
and size `≤ 80 * d^(n - 1)`. -/
theorem lowDepth_diagUnitary_case3 {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 2 ≤ n) (hm_lo : 20 * n ≤ m) (hm_hi : m < 4 * d ^ (n - 1))
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C U ∧
      QuditCircuit.depth C ≤
        560 * (d ^ (n - 1) / (n + m) + n * max 1 (Nat.clog 2 d)) ∧
      QuditCircuit.size C ≤ 80 * d ^ (n - 1) := by
  classical
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  rcases exists_diagUnitary_of_isDiagonal U hU with ⟨φ, rfl⟩
  rcases exists_projRep_phase_decomp φ with ⟨θ, _, hdecomp⟩
  let θ' : (Fin n → ZMod d) → ZMod d → ℝ := fun v z ↦
    if v = Pi.single ⟨0, by omega⟩ 1 then θ v z + φ 0 else θ v z
  let M : ℕ := m / 10
  have hM_lo : 2 * n ≤ M := by dsimp [M]; omega
  have hM_hi : M < d ^ (n - 1) := by dsimp [M]; omega
  let k₀ : ℕ := Nat.log d M
  have hdk_le : d ^ k₀ ≤ M := Nat.pow_log_le_self d (by omega)
  have hM_lt_succ : M < d ^ (k₀ + 1) := Nat.lt_pow_succ_log_self hd M
  have hk₀_le : k₀ ≤ n - 2 := by
    by_contra hgt; push Not at hgt
    have h1 : d ^ (n - 1) ≤ d ^ k₀ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let q : ℕ := M / d ^ k₀
  have hdk_pos : 0 < d ^ k₀ := pow_pos (by omega) k₀
  have hq1 : 1 ≤ q := Nat.div_pos hdk_le hdk_pos
  have hq_lt : q < d := by
    dsimp [q]
    exact Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  let P : ℕ := q * d ^ k₀
  have hP_le_M : P ≤ M := by
    dsimp [P, q]; rw [mul_comm]; exact Nat.mul_div_le M (d ^ k₀)
  have hM_lt_2P : M < 2 * P := by
    have hdm : P + M % d ^ k₀ = M := by
      have h := Nat.div_add_mod M (d ^ k₀)
      have hqP : d ^ k₀ * (M / d ^ k₀) = P := by dsimp [P, q]; ring
      rwa [hqP] at h
    have hmod := Nat.mod_lt M hdk_pos
    have hdk_le_P : d ^ k₀ ≤ P := Nat.le_mul_of_pos_left _ hq1
    omega
  have h10P_le_m : 10 * P ≤ m := by dsimp [M] at hP_le_M; omega
  have hn_le_P : n ≤ P := by omega
  have hnm_le_28P : n + m ≤ 28 * P := by dsimp [M] at hM_lt_2P hM_lo; omega
  have hdk_le_P : d ^ k₀ ≤ P := Nat.le_mul_of_pos_left _ hq1
  have hP_lt_dn1 : P < d ^ (n - 1) := lt_of_le_of_lt hP_le_M hM_hi
  let R : ℕ := (d + q - 1) / q
  have hR1 : 1 ≤ R := Nat.div_pos (by omega) (by omega)
  have hd_le_Rq : d ≤ R * q := by
    have hdm := Nat.div_add_mod (d + q - 1) q
    have hmod := Nat.mod_lt (d + q - 1) (by omega : 0 < q)
    change d ≤ (d + q - 1) / q * q
    rw [mul_comm]; omega
  have hRq_le_2d : R * q ≤ 2 * d := by
    have h1 : R * q ≤ d + q - 1 := by
      change (d + q - 1) / q * q ≤ d + q - 1
      rw [mul_comm]; exact Nat.mul_div_le _ _
    omega
  have hRP_le : R * P ≤ 2 * d ^ (k₀ + 1) := by
    calc R * P = (R * q) * d ^ k₀ := by dsimp [P]; ring
      _ ≤ (2 * d) * d ^ k₀ := Nat.mul_le_mul_right _ hRq_le_2d
      _ = 2 * d ^ (k₀ + 1) := by rw [pow_succ']; ring
  -- Phase 1: `k₀`-level prefix tree + `Lpref` (`r < k₀`).
  rcases exists_prefixTree_circuit (d := d) (n := n) (m := m) (k := k₀)
      (by omega) (by omega) with
    ⟨nodeWire, Ctree, stTree, hnode_inj, hnode_rng, _, hDtree, hZtree, hTtree,
      hdataTree, hfreeTree, hnodeVal⟩
  let PrefIdx := Σ r : Fin k₀, Fin r.1 → ZMod d
  let prefWire : PrefIdx → Fin (n + m) := fun ⟨r, c⟩ ↦
    nodeWire ⟨r.1 + 1, by omega⟩ (Fin.snoc c 1)
  have hpref_inj : Function.Injective prefWire := fun ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h ↦ by
    have hs := hnode_inj (a₁ := ⟨⟨r₁.1 + 1, by omega⟩, Fin.snoc c₁ 1⟩)
      (a₂ := ⟨⟨r₂.1 + 1, by omega⟩, Fin.snoc c₂ 1⟩) h
    have hr : r₁ = r₂ := Fin.ext (by
      have hv := congr_arg Fin.val (Sigma.mk.inj hs).1; dsimp only at hv; omega)
    subst hr
    have hs' := hnode_inj (a₁ := ⟨⟨r₁.1 + 1, by omega⟩, Fin.snoc c₁ 1⟩)
      (a₂ := ⟨⟨r₁.1 + 1, by omega⟩, Fin.snoc c₂ 1⟩) h
    have hsn : Fin.snoc c₁ 1 = Fin.snoc c₂ 1 :=
      eq_of_heq (α := Fin (r₁.1 + 1) → ZMod d) (Sigma.mk.inj hs').2
    have hc : c₁ = c₂ := funext fun i ↦ by simpa using congr_fun hsn i.castSucc
    subst hc; rfl
  let prefList : List PrefIdx := (Finset.univ : Finset PrefIdx).toList
  let prefWires : List (Fin (n + m)) := prefList.map prefWire
  have hpref_nd : prefWires.Nodup := (Finset.nodup_toList _).map hpref_inj
  let prefVec : PrefIdx → Fin n → ZMod d := fun ⟨r, c⟩ ↦
    padPrefix (by omega : r.1 + 1 ≤ n) (Fin.snoc c 1)
  let prefAngle : Fin (n + m) → ZMod d → ℝ := fun w z ↦
    if h : ∃ p : PrefIdx, prefWire p = w then θ' (prefVec h.choose) z else 0
  let Lpref : QuditLayer d (n + m) :=
    ⟨prefWires.map fun w ↦ QuditGate.single w (phaseGate (prefAngle w)), by
      rw [List.pairwise_map]; exact hpref_nd.imp fun h ↦ by simp [h]⟩
  have hLpref_size : QuditCircuit.size [Lpref] ≤ P := by
    have hsz : QuditCircuit.size [Lpref] ≤ d ^ k₀ := by
      simp only [QuditCircuit.size_cons, QuditCircuit.size_nil, add_zero, Lpref, List.length_map,
        prefWires, prefList, Finset.length_toList, Finset.card_univ, PrefIdx, Fintype.card_sigma]
      have ht : ∀ r : Fin k₀, Fintype.card (Fin r.1 → ZMod d) = d ^ r.1 := fun r ↦ by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simp_rw [ht, Fin.sum_univ_eq_sum_range (fun r ↦ d ^ r) k₀]
      have hmul := mul_geom_sum_pow_eq d hd k₀
      have hle : ∑ i ∈ Finset.range k₀, d ^ i ≤ ∑ i ∈ Finset.range k₀, d ^ i * (d - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hLpref_tracks : Tracks [Lpref] stTree stTree
      (fun x ↦ ∑ r : Fin k₀, ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩,
        θ' v (dotProduct v x)) := by
    refine tracks_congr (tracks_phaseLayer stTree prefWires hpref_nd prefAngle) rfl ?_
    ext x
    have hmap : prefWires.map (fun w ↦ prefAngle w (dotProduct (stTree w) x)) =
        prefList.map (fun p ↦ θ' (prefVec p) (dotProduct (prefVec p) x)) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      have hex : ∃ q : PrefIdx, prefWire q = prefWire p := ⟨p, rfl⟩
      have hch : hex.choose = p := hpref_inj hex.choose_spec
      simp only [Function.comp_apply, prefAngle, hex, ↓reduceDIte, hch]
      rw [show stTree (prefWire p) = prefVec p from hnodeVal ⟨p.1.1 + 1, by omega⟩ (Fin.snoc p.2 1)]
    rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList _)]
    have hto : prefList.toFinset = Finset.univ := by ext p; simp [prefList]
    rw [hto, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let eb : (Fin r.1 → ZMod d) ≃ {v // v ∈ projRepsAt d n ⟨r.1, by omega⟩} :=
      Equiv.ofBijective (fun c ↦ ⟨padPrefix (n := n) (by omega : r.1 + 1 ≤ n) (Fin.snoc c 1),
        padPrefix_snoc_one_mem (n := n) ⟨r.1, by omega⟩ c⟩)
        (padPrefix_snoc_one_bijective (n := n) ⟨r.1, by omega⟩)
    rw [← Finset.sum_attach (projRepsAt d n ⟨r.1, by omega⟩)]
    exact Equiv.sum_comp eb fun v ↦ θ' v.1 (dotProduct v.1 x)
  -- Phase 2: Shared ancilla layout (`copyK0`, `tgtWire`, `copyLast`) + `Csetup0`.
  let Idx := (Fin k₀ → ZMod d) × Fin q
  have hcardIdx : Fintype.card Idx = P := by
    dsimp [Idx, P]
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  let eIdx : Idx ≃ Fin P := Fintype.equivFinOfCardEq hcardIdx
  let idxList : List Idx := (Finset.univ : Finset Idx).toList
  have hidx_nd : idxList.Nodup := Finset.nodup_toList _
  have hlen_idx : idxList.length = P := by
    rw [Finset.length_toList, Finset.card_univ, hcardIdx]
  let copyK0 : Idx → Fin (n + m) := fun p ↦ ⟨n + 3 * P + (eIdx p).1, by have := (eIdx p).2; omega⟩
  let tgtWire : Idx → Fin (n + m) := fun p ↦ ⟨n + 4 * P + (eIdx p).1, by have := (eIdx p).2; omega⟩
  let copyLast : Idx → Fin (n + m) := fun p ↦
    ⟨n + 7 * P + (eIdx p).1, by have := (eIdx p).2; omega⟩
  have hcopyK0_inj : Function.Injective copyK0 := fun p₁ p₂ h ↦ eIdx.injective (Fin.ext (by
    have hv := congr_arg Fin.val h; dsimp [copyK0] at hv; omega))
  have htgt_inj : Function.Injective tgtWire := fun p₁ p₂ h ↦ eIdx.injective (Fin.ext (by
    have hv := congr_arg Fin.val h; dsimp [tgtWire] at hv; omega))
  have hcopyLast_inj : Function.Injective copyLast := fun p₁ p₂ h ↦ eIdx.injective (Fin.ext (by
    have hv := congr_arg Fin.val h; dsimp [copyLast] at hv; omega))
  have hdisj_kt : ∀ p₁ p₂, copyK0 p₁ ≠ tgtWire p₂ := fun p₁ p₂ h ↦ by
    have hv := congr_arg Fin.val h; dsimp [copyK0, tgtWire] at hv; omega
  have hdisj_lt : ∀ p₁ p₂, copyLast p₁ ≠ tgtWire p₂ := fun p₁ p₂ h ↦ by
    have hv := congr_arg Fin.val h; dsimp [copyLast, tgtWire] at hv; omega
  have hclogP : Nat.clog 2 (P + 1) ≤ n * Nat.clog 2 d + 1 := by
    have hP_le_dn : P ≤ d ^ n :=
      le_trans (le_of_lt hP_lt_dn1) (Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans (Nat.clog_mono_right 2 (Nat.add_le_add_right hP_le_dn 1))
      (le_trans (clog_add_one_le (Nat.one_le_pow n d (by omega)))
        (Nat.add_le_add_right (clog_pow_le n) 1))
  let copyK0Wires : List (Fin (n + m)) := idxList.map copyK0
  have hcopyK0_nd : copyK0Wires.Nodup := hidx_nd.map hcopyK0_inj
  have hcopyK0_src : (⟨k₀, by omega⟩ : Fin (n + m)) ∉ copyK0Wires := fun h ↦ by
    rcases List.mem_map.mp h with ⟨p, _, heq⟩
    have hv := congr_arg Fin.val heq; dsimp [copyK0] at hv; omega
  let CfanK0 := fanoutTree (d := d) ⟨k₀, by omega⟩ copyK0Wires hcopyK0_src hcopyK0_nd
  have hCfanK0_depth : QuditCircuit.depth CfanK0 ≤ n * Nat.clog 2 d + 1 := by
    refine le_trans (depth_fanoutTree_le _ _ _ _) ?_
    have hlen : copyK0Wires.length = P := by simp [copyK0Wires, hlen_idx]
    rw [hlen]; exact hclogP
  have hCfanK0_size : QuditCircuit.size CfanK0 = P := by
    rw [size_fanoutTree]; simp [copyK0Wires, hlen_idx]
  let st1 : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if w ∈ copyK0Wires then Pi.single ⟨k₀, by omega⟩ 1 else stTree w
  have hCfanK0_tracks : Tracks CfanK0 stTree st1 0 := by
    refine tracks_congr (tracks_fanoutTree _ _ _ _ stTree fun w hw ↦ ?_) ?_ rfl
    · rcases List.mem_map.mp hw with ⟨p, _, rfl⟩
      exact hfreeTree (copyK0 p) (by dsimp [copyK0]; omega)
    · ext w j; simp [st1, hdataTree ⟨k₀, by omega⟩]
  have hfanTgt := exists_parallel_fanout (d := d) (n := n) (m := m)
    (ι := Fin k₀ → ZMod d)
    (src := fun c ↦ nodeWire ⟨k₀, by omega⟩ c)
    (dsts := fun c ↦ (List.finRange q).map fun j ↦ tgtWire (c, j))
    (hsrc := fun c h ↦ by
      rcases List.mem_map.mp h with ⟨j, _, heq⟩
      have hr := hnode_rng ⟨k₀, by omega⟩ c
      have hv := congr_arg Fin.val heq; dsimp [tgtWire] at hv; omega)
    (hnd := fun c ↦ (List.nodup_finRange q).map fun j₁ j₂ h ↦ congr_arg Prod.snd (htgt_inj h))
    (hdisj := fun c₁ c₂ hne ↦ by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_finRange,
        true_and] at hw1 hw2
      rcases hw1 with rfl | ⟨j₁, rfl⟩ <;> rcases hw2 with h2 | ⟨j₂, h2⟩
      · exact hne (eq_of_heq (Sigma.mk.inj (hnode_inj (a₁ := ⟨⟨k₀, by omega⟩, c₁⟩)
          (a₂ := ⟨⟨k₀, by omega⟩, c₂⟩) h2)).2)
      · have hr := hnode_rng ⟨k₀, by omega⟩ c₁
        have hv := congr_arg Fin.val h2; dsimp [tgtWire] at hv; omega
      · have hr := hnode_rng ⟨k₀, by omega⟩ c₂
        have hv := congr_arg Fin.val h2; dsimp [tgtWire] at hv; omega
      · exact hne (congr_arg Prod.fst (htgt_inj h2.symm)))
    (D := Nat.clog 2 d)
    (hD := fun _ ↦ by
      rw [List.length_map, List.length_finRange]; exact Nat.clog_mono_right 2 (by omega))
  rcases hfanTgt with ⟨CfanTgt, hCfanTgt_depth, hCfanTgt_size_sum, hCfanTgt_tracks⟩
  have hCfanTgt_size : QuditCircuit.size CfanTgt = P := by
    rw [hCfanTgt_size_sum]
    simp [List.length_map, List.length_finRange, ZMod.card, P, mul_comm]
  let st2 : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if h : ∃ p : Idx, tgtWire p = w then padPrefix (by omega : k₀ ≤ n) h.choose.1 else st1 w
  have hCfanTgt_tr : Tracks CfanTgt st1 st2 0 := by
    refine tracks_congr (hCfanTgt_tracks st1 fun c w hw ↦ ?_) ?_ rfl
    · rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
      have hnot_k0 : tgtWire (c, j) ∉ copyK0Wires := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨p, _, heq⟩; exact hdisj_kt p (c, j) heq
      simp only [st1, hnot_k0, ↓reduceIte]
      exact hfreeTree (tgtWire (c, j)) (by dsimp [tgtWire]; omega)
    · ext w j
      have heq_ex : (∃ c : Fin k₀ → ZMod d, w ∈ (List.finRange q).map fun j ↦ tgtWire (c, j)) ↔
          (∃ p : Idx, tgtWire p = w) := by
        constructor
        · rintro ⟨c, hc⟩; rcases List.mem_map.mp hc with ⟨j', _, rfl⟩; exact ⟨(c, j'), rfl⟩
        · rintro ⟨⟨c, j'⟩, rfl⟩; exact ⟨c, List.mem_map.mpr ⟨j', List.mem_finRange j', rfl⟩⟩
      by_cases h1 : ∃ c : Fin k₀ → ZMod d, w ∈ (List.finRange q).map fun j ↦ tgtWire (c, j)
      · have h2 := heq_ex.mp h1
        have hch : h1.choose = h2.choose.1 := by
          rcases List.mem_map.mp h1.choose_spec with ⟨j', _, hj'⟩
          exact congr_arg Prod.fst (htgt_inj (hj'.trans h2.choose_spec.symm))
        have hnot_k0 : nodeWire ⟨k₀, by omega⟩ h1.choose ∉ copyK0Wires := fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨p, _, heq⟩
          have hr := hnode_rng ⟨k₀, by omega⟩ h1.choose
          have hv := congr_arg Fin.val heq; dsimp [copyK0] at hv; omega
        simp only [st2, h1, h2, ↓reduceDIte, st1, hnot_k0, ↓reduceIte, hnodeVal]
        rw [hch]
      · have h2 : ¬ ∃ p : Idx, tgtWire p = w := fun h ↦ h1 (heq_ex.mpr h)
        simp only [st2, h1, h2, ↓reduceDIte]
  let nzList : List Idx := idxList.filter fun p ↦ decide (p.2.1 ≠ 0)
  have hnz_nd : nzList.Nodup := hidx_nd.filter _
  let nzK0Wires : List (Fin (n + m)) := nzList.map copyK0
  have hnzK0_nd : nzK0Wires.Nodup := hnz_nd.map hcopyK0_inj
  let scaleJUnit : Fin (n + m) → (ZMod d)ˣ := fun w ↦
    if h : ∃ p : Idx, copyK0 p = w ∧ p.2.1 ≠ 0 then
      Units.mk0 (h.choose.2.1 : ZMod d)
        (zmod_natCast_ne_zero (by have := h.choose_spec.2; omega) (lt_trans h.choose.2.2 hq_lt))
    else 1
  let LscaleJ := mulLayerWires nzK0Wires hnzK0_nd scaleJUnit
  let LunscaleJ := mulLayerWires nzK0Wires hnzK0_nd fun w ↦ (scaleJUnit w)⁻¹
  let nzPairs : List (Fin (n + m) × Fin (n + m)) := nzList.map fun p ↦ (copyK0 p, tgtWire p)
  have hnz_ne : ∀ pq ∈ nzPairs, pq.1 ≠ pq.2 := fun pq hpq ↦ by
    rcases List.mem_map.mp hpq with ⟨p, _, rfl⟩; exact hdisj_kt p p
  have hnz_disj : nzPairs.Pairwise fun p₁ p₂ ↦
      Disjoint ({p₁.1, p₁.2} : Finset (Fin (n + m))) {p₂.1, p₂.2} := by
    rw [List.pairwise_map]
    refine hnz_nd.imp fun {p₁ p₂} hne ↦ ?_
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    intro w hw1 hw2
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · exact hne (hcopyK0_inj (h1.symm.trans h2))
    · exact hdisj_kt p₁ p₂ (h1.symm.trans h2)
    · exact hdisj_kt p₂ p₁ (h2.symm.trans h1)
    · exact hne (htgt_inj (h1.symm.trans h2))
  let LaddJ := sumLayerPairs (d := d) nzPairs hnz_ne hnz_disj
  let uq : (ZMod d)ˣ := Units.mk0 (q : ZMod d) (zmod_natCast_ne_zero hq1 hq_lt)
  let LscaleQ := mulLayerWires copyK0Wires hcopyK0_nd fun _ ↦ uq
  let st3 : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if h : ∃ p : Idx, tgtWire p = w then
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc h.choose.1 (h.choose.2.1 : ZMod d))
    else if w ∈ copyK0Wires then (q : ZMod d) • Pi.single ⟨k₀, by omega⟩ 1
    else stTree w
  have hscale_tracks : Tracks [LscaleJ, LaddJ, LunscaleJ, LscaleQ] st2 st3 0 := by
    have h1 := tracks_mulLayerWires st2 nzK0Wires hnzK0_nd scaleJUnit
    let st2a := fun w ↦ if w ∈ nzK0Wires then (scaleJUnit w : ZMod d) • st2 w else st2 w
    have h2 := tracks_sumLayerPairs st2a nzPairs hnz_ne hnz_disj
    let st2b := fun w ↦ if h : ∃ pq ∈ nzPairs, pq.2 = w then st2a w + st2a h.choose.1 else st2a w
    have h3 := tracks_mulLayerWires st2b nzK0Wires hnzK0_nd fun w ↦ (scaleJUnit w)⁻¹
    let st2c := fun w ↦
      if w ∈ nzK0Wires then (((scaleJUnit w)⁻¹ : (ZMod d)ˣ) : ZMod d) • st2b w else st2b w
    have h4 := tracks_mulLayerWires st2c copyK0Wires hcopyK0_nd fun _ ↦ uq
    refine tracks_congr (tracks_append (tracks_append (tracks_append h1 h2) h3) h4) ?_ (by simp)
    ext w j
    have hmem_nz : ∀ p : Idx, copyK0 p ∈ nzK0Wires ↔ p.2.1 ≠ 0 := fun p ↦ by
      simp only [nzK0Wires, List.mem_map, nzList, List.mem_filter, idxList, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨p', hp', heq⟩ ↦ hcopyK0_inj heq ▸ hp', fun hp ↦ ⟨p, hp, rfl⟩⟩
    by_cases htg : ∃ p : Idx, tgtWire p = w
    · rcases htg with ⟨p, rfl⟩
      have htg_ex : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
      have htg_ch : htg_ex.choose = p := htgt_inj htg_ex.choose_spec
      have hnot_k0 : tgtWire p ∉ copyK0Wires := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨p', _, heq⟩; exact hdisj_kt p' p heq
      have hnot_nzk0 : tgtWire p ∉ nzK0Wires := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨p', _, heq⟩; exact hdisj_kt p' p heq
      simp only [hnot_k0, ↓reduceIte, st2c, hnot_nzk0, st2b, st2a, st2, htg_ex, ↓reduceDIte,
        htg_ch, st3, padPrefix_snoc]
      by_cases hp0 : p.2.1 = 0
      · have hnot_pair : ¬ ∃ pq ∈ nzPairs, pq.2 = tgtWire p := by
          rintro ⟨pq, hpq, h2eq⟩
          rcases List.mem_map.mp hpq with ⟨p', hp', rfl⟩
          have hp'_mem : p' ∈ idxList ∧ p'.2.1 ≠ 0 := by simpa [nzList] using hp'
          exact hp'_mem.2 (htgt_inj h2eq ▸ hp0)
        simp [hnot_pair, hp0]
      · have hpair_ex : ∃ pq ∈ nzPairs, pq.2 = tgtWire p :=
          ⟨(copyK0 p, tgtWire p), List.mem_map.mpr ⟨p, by simp [nzList, idxList, hp0], rfl⟩, rfl⟩
        have hpair_ch : hpair_ex.choose = (copyK0 p, tgtWire p) := by
          rcases List.mem_map.mp hpair_ex.choose_spec.1 with ⟨p', _, hp'_eq⟩
          have hpeq : p' = p := htgt_inj (by
            have h2 := congr_arg Prod.snd hp'_eq; exact h2.trans hpair_ex.choose_spec.2)
          rw [← hp'_eq, hpeq]
        have hcp_nz : copyK0 p ∈ nzK0Wires := (hmem_nz p).mpr hp0
        have hcp_k0 : copyK0 p ∈ copyK0Wires :=
          List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        have hcp_not_tg : ¬ ∃ p' : Idx, tgtWire p' = copyK0 p := by
          rintro ⟨p', heq⟩; exact hdisj_kt p p' heq.symm
        have hsc_ex : ∃ p' : Idx, copyK0 p' = copyK0 p ∧ p'.2.1 ≠ 0 := ⟨p, rfl, hp0⟩
        have hsc_ch : hsc_ex.choose = p := hcopyK0_inj hsc_ex.choose_spec.1
        simp only [hpair_ex, ↓reduceDIte, hpair_ch, hcp_nz, ↓reduceIte, hcp_not_tg, st1, hcp_k0,
          scaleJUnit, hsc_ex, hsc_ch, Units.val_mk0]
    · by_cases hk0 : w ∈ copyK0Wires
      · rcases List.mem_map.mp hk0 with ⟨p, _, rfl⟩
        have hnot_pair : ¬ ∃ pq ∈ nzPairs, pq.2 = copyK0 p := by
          rintro ⟨pq, hpq, h2eq⟩
          rcases List.mem_map.mp hpq with ⟨p', _, rfl⟩; exact hdisj_kt p p' h2eq.symm
        have hk0_m : copyK0 p ∈ copyK0Wires :=
          List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        simp only [hk0_m, ↓reduceIte, st3, htg, ↓reduceDIte, st2c, st2b, hnot_pair, st2a, st2, st1]
        by_cases hnz : copyK0 p ∈ nzK0Wires
        · simp only [hnz, ↓reduceIte, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            mul_one, uq, Units.val_mk0]
        · simp only [hnz, ↓reduceIte, uq, Units.val_mk0]
      · have hnot_nzk0 : w ∉ nzK0Wires := fun hm ↦ hk0 (by
          rcases List.mem_map.mp hm with ⟨p, _, rfl⟩
          exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
        have hnot_pair : ¬ ∃ pq ∈ nzPairs, pq.2 = w := by
          rintro ⟨pq, hpq, h2eq⟩
          rcases List.mem_map.mp hpq with ⟨p', _, rfl⟩; exact htg ⟨p', h2eq⟩
        simp only [hk0, ↓reduceIte, st3, htg, ↓reduceDIte, st2c, hnot_nzk0, st2b, hnot_pair,
          st2a, st2, st1]
  let copyLastWires : List (Fin (n + m)) := idxList.map copyLast
  have hcopyLast_nd : copyLastWires.Nodup := hidx_nd.map hcopyLast_inj
  have hcopyLast_src : (⟨n - 1, by omega⟩ : Fin (n + m)) ∉ copyLastWires := fun h ↦ by
    rcases List.mem_map.mp h with ⟨p, _, heq⟩
    have hv := congr_arg Fin.val heq; dsimp [copyLast] at hv; omega
  let CfanLast := fanoutTree (d := d) ⟨n - 1, by omega⟩ copyLastWires hcopyLast_src hcopyLast_nd
  have hCfanLast_depth : QuditCircuit.depth CfanLast ≤ n * Nat.clog 2 d + 1 := by
    refine le_trans (depth_fanoutTree_le _ _ _ _) ?_
    have hlen : copyLastWires.length = P := by simp [copyLastWires, hlen_idx]
    rw [hlen]; exact hclogP
  have hCfanLast_size : QuditCircuit.size CfanLast = P := by
    rw [size_fanoutTree]; simp [copyLastWires, hlen_idx]
  let stBase0 : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if w ∈ copyLastWires then Pi.single ⟨n - 1, by omega⟩ 1 else st3 w
  have hCfanLast_tracks : Tracks CfanLast st3 stBase0 0 := by
    refine tracks_congr (tracks_fanoutTree _ _ _ _ st3 fun w hw ↦ ?_) ?_ rfl
    · rcases List.mem_map.mp hw with ⟨p, _, rfl⟩
      have hnt : ¬ ∃ p' : Idx, tgtWire p' = copyLast p := by
        rintro ⟨p', heq⟩; exact hdisj_lt p p' heq.symm
      have hnk : copyLast p ∉ copyK0Wires := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨p', _, heq⟩
        have hv := congr_arg Fin.val heq; dsimp [copyK0, copyLast] at hv; omega
      simp only [st3, hnt, ↓reduceDIte, hnk, ↓reduceIte]
      exact hfreeTree (copyLast p) (by dsimp [copyLast]; omega)
    · ext w j
      have hnt : ¬ ∃ p' : Idx, tgtWire p' = ⟨n - 1, by omega⟩ := by
        rintro ⟨p', heq⟩; have hv := congr_arg Fin.val heq; dsimp [tgtWire] at hv; omega
      have hnk : (⟨n - 1, by omega⟩ : Fin (n + m)) ∉ copyK0Wires := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨p', _, heq⟩
        have hv := congr_arg Fin.val heq; dsimp [copyK0] at hv; omega
      simp only [stBase0, st3, hnt, ↓reduceDIte, hnk, ↓reduceIte, hdataTree ⟨n - 1, by omega⟩]
  let Csetup0 : QuditCircuit d (n + m) :=
    CfanK0 ++ CfanTgt ++ [LscaleJ, LaddJ, LunscaleJ, LscaleQ] ++ CfanLast
  have hCsetup0_depth : QuditCircuit.depth Csetup0 ≤ 3 * n * max 1 (Nat.clog 2 d) + 6 := by
    have h1 : Nat.clog 2 d ≤ max 1 (Nat.clog 2 d) := le_max_right _ _
    have h2 : Nat.clog 2 d ≤ n * max 1 (Nat.clog 2 d) :=
      le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : n * Nat.clog 2 d ≤ n * max 1 (Nat.clog 2 d) := Nat.mul_le_mul_left n h1
    have h3n : 3 * n * max 1 (Nat.clog 2 d) = 3 * (n * max 1 (Nat.clog 2 d)) := by ring
    simp only [Csetup0, QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
    omega
  have hCsetup0_size : QuditCircuit.size Csetup0 ≤ 7 * P := by
    have hnz_le : nzList.length ≤ P := by
      calc nzList.length ≤ idxList.length := List.length_filter_le _ _
        _ = P := hlen_idx
    have h1z : QuditCircuit.size [LscaleJ] = nzList.length := by
      rw [size_mulLayerWires]; simp [nzK0Wires]
    have h2z : QuditCircuit.size [LaddJ] = nzList.length := by
      rw [size_sumLayerPairs]; simp [nzPairs]
    have h3z : QuditCircuit.size [LunscaleJ] = nzList.length := by
      rw [size_mulLayerWires]; simp [nzK0Wires]
    have h4z : QuditCircuit.size [LscaleQ] = P := by
      rw [size_mulLayerWires]; simp [copyK0Wires, hlen_idx]
    have hsz4 : QuditCircuit.size [LscaleJ, LaddJ, LunscaleJ, LscaleQ] =
        QuditCircuit.size [LscaleJ] + QuditCircuit.size [LaddJ] +
        QuditCircuit.size [LunscaleJ] + QuditCircuit.size [LscaleQ] := by
      simp [QuditCircuit.size_cons, QuditCircuit.size_nil, add_assoc]
    simp only [Csetup0, QuditCircuit.size_append, hCfanK0_size, hCfanTgt_size, hCfanLast_size]
    omega
  have hCsetup0_tracks : Tracks Csetup0 stTree stBase0 0 :=
    tracks_congr (tracks_append (tracks_append (tracks_append hCfanK0_tracks hCfanTgt_tr)
      hscale_tracks) hCfanLast_tracks) rfl (by simp)
  have hB_tgt : ∀ p : Idx, stBase0 (tgtWire p) =
      padPrefix (by omega : k₀ + 1 ≤ n) (Fin.snoc p.1 (p.2.1 : ZMod d)) := fun p ↦ by
    have hnl : tgtWire p ∉ copyLastWires := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨p', _, heq⟩; exact hdisj_lt p' p heq
    have hex : ∃ p' : Idx, tgtWire p' = tgtWire p := ⟨p, rfl⟩
    have hch : hex.choose = p := htgt_inj hex.choose_spec
    simp only [stBase0, hnl, ↓reduceIte, st3, hex, ↓reduceDIte, hch]
  have hB_k0 : ∀ p : Idx, stBase0 (copyK0 p) = (q : ZMod d) • Pi.single ⟨k₀, by omega⟩ 1 :=
      fun p ↦ by
    have hnl : copyK0 p ∉ copyLastWires := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨p', _, heq⟩
      have hv := congr_arg Fin.val heq; dsimp [copyK0, copyLast] at hv; omega
    have hnt : ¬ ∃ p' : Idx, tgtWire p' = copyK0 p := fun ⟨p', heq⟩ ↦ hdisj_kt p p' heq.symm
    have hk0m : copyK0 p ∈ copyK0Wires :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    simp only [stBase0, hnl, ↓reduceIte, st3, hnt, ↓reduceDIte, hk0m]
  have hB_last : ∀ p : Idx, stBase0 (copyLast p) = Pi.single ⟨n - 1, by omega⟩ 1 := fun p ↦ by
    have hlm : copyLast p ∈ copyLastWires :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    simp only [stBase0, hlm, ↓reduceIte]
  -- Dispatch to Subcase 3a (`k₀ = n - 2`) or Subcase 3b (`k₀ ≤ n - 3`).
  have htail : ∃ Ctail : QuditCircuit d (n + m),
      QuditCircuit.depth Ctail ≤
        520 * (d ^ (n - 1) / (n + m) + n * max 1 (Nat.clog 2 d)) ∧
      QuditCircuit.size Ctail ≤ 60 * d ^ (n - 1) ∧
      Tracks Ctail stTree stTree
        (fun x ↦ ∑ r : Fin (n - k₀),
          ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩, θ' v (dotProduct v x)) := by
    by_cases hk_eq : k₀ = n - 2
    · exact case3_subcaseA hn hk_eq hq1 hnm_le_28P hP_lt_dn1 hd_le_Rq hRP_le eIdx copyK0 tgtWire
        copyLast hcopyK0_inj htgt_inj hcopyLast_inj hdisj_kt hdisj_lt stTree stBase0 Csetup0
        hCsetup0_depth hCsetup0_size hCsetup0_tracks hB_tgt hB_k0 hB_last θ'
    · have hB_data : ∀ i : Fin n, stBase0 ⟨i.1, by omega⟩ = Pi.single i 1 := fun i ↦ by
        have hnl : (⟨i.1, by omega⟩ : Fin (n + m)) ∉ copyLastWires := fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨p, _, heq⟩
          have hv := congr_arg Fin.val heq; dsimp [copyLast] at hv; omega
        have hnt : ¬ ∃ p : Idx, tgtWire p = ⟨i.1, by omega⟩ := by
          rintro ⟨p, heq⟩; have hv := congr_arg Fin.val heq; dsimp [tgtWire] at hv; omega
        have hnk : (⟨i.1, by omega⟩ : Fin (n + m)) ∉ copyK0Wires := fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨p, _, heq⟩
          have hv := congr_arg Fin.val heq; dsimp [copyK0] at hv; omega
        simp only [stBase0, hnl, ↓reduceIte, st3, hnt, ↓reduceDIte, hnk, hdataTree i]
      have hB_ctrlZero : ∀ w : Fin (n + m), n + 5 * P ≤ w.1 → w.1 < n + 7 * P → stBase0 w = 0 :=
          fun w hlo hhi ↦ by
        have hnl : w ∉ copyLastWires := fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨p, _, heq⟩
          have hv := congr_arg Fin.val heq; dsimp [copyLast] at hv; omega
        have hnt : ¬ ∃ p : Idx, tgtWire p = w := by
          rintro ⟨p, heq⟩; have hv := congr_arg Fin.val heq; dsimp [tgtWire] at hv; omega
        have hnk : w ∉ copyK0Wires := fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨p, _, heq⟩
          have hv := congr_arg Fin.val heq; dsimp [copyK0] at hv; omega
        simp only [stBase0, hnl, ↓reduceIte, st3, hnt, ↓reduceDIte, hnk]
        exact hfreeTree w (by omega)
      exact case3_subcaseB hn (by omega) hq1 h10P_le_m hn_le_P hnm_le_28P hP_lt_dn1 hd_le_Rq
        hRP_le hclogP eIdx copyK0 tgtWire copyLast hcopyK0_inj htgt_inj hcopyLast_inj
        (fun p ↦ by dsimp [copyK0]; have := (eIdx p).2; omega)
        (fun p ↦ by dsimp [tgtWire]; have := (eIdx p).2; omega)
        (fun p ↦ by dsimp [copyLast]; have := (eIdx p).2; omega)
        stTree stBase0 Csetup0 hCsetup0_depth hCsetup0_size hCsetup0_tracks hB_data hB_ctrlZero
        hB_tgt hB_k0 hB_last θ'
  rcases htail with ⟨Ctail, hDtail, hZtail, hTtail⟩
  let Cfull := Ctree ++ [Lpref] ++ Ctail ++ Ctree.adjoint
  refine ⟨Cfull, ?_, ?_, ?_⟩
  · apply tracks_of_implementsDiag
    have h1 := tracks_append hTtree hLpref_tracks
    have h2 := tracks_append h1 hTtail
    have h3 := tracks_append h2 (tracks_adjoint hTtree)
    refine tracks_congr h3 rfl ?_
    ext x
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero]
    have hpart : (∑ r : Fin k₀, ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩, θ' v (dotProduct v x)) +
        (∑ r : Fin (n - k₀), ∑ v ∈ projRepsAt d n ⟨k₀ + r.1, by omega⟩, θ' v (dotProduct v x)) =
        ∑ r : Fin n, ∑ v ∈ projRepsAt d n r, θ' v (dotProduct v x) := by
      have heq : ∑ r : Fin n, ∑ v ∈ projRepsAt d n r, θ' v (dotProduct v x) =
          ∑ r : Fin (k₀ + (n - k₀)), ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩,
            θ' v (dotProduct v x) :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun r ↦ by simp
      rw [heq, Fin.sum_univ_add]
      rfl
    rw [hpart, ← Finset.sum_biUnion (projRepsAt_pairwiseDisjoint d n hd),
      ← projReps_eq_biUnion_projRepsAt d n]
    have h0mem : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ZMod d) ∈ projReps d n := by
      rw [projReps_eq_biUnion_projRepsAt, Finset.mem_biUnion]
      refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [mem_projRepsAt]
      exact ⟨by simp, fun j hj ↦ Pi.single_eq_of_ne (ne_of_gt hj) _⟩
    have hθ'_sum : ∑ v ∈ projReps d n, θ' v (dotProduct v x) =
        φ 0 + ∑ v ∈ projReps d n, θ v (dotProduct v x) := by
      rw [← Finset.add_sum_erase _ _ h0mem,
        ← Finset.add_sum_erase _ (fun v ↦ θ v (dotProduct v x)) h0mem]
      have hrest : ∑ v ∈ (projReps d n).erase (Pi.single ⟨0, by omega⟩ 1), θ' v (dotProduct v x) =
          ∑ v ∈ (projReps d n).erase (Pi.single ⟨0, by omega⟩ 1), θ v (dotProduct v x) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [θ', (Finset.mem_erase.mp hv).1]
      rw [hrest]; simp [θ']; ring
    rw [hθ'_sum, ← hdecomp x]
  · have hda := QuditCircuit.depth_adjoint Ctree
    have hk_le_n : 4 * k₀ * max 1 (Nat.clog 2 d) ≤ 4 * (n * max 1 (Nat.clog 2 d)) := by
      calc 4 * k₀ * max 1 (Nat.clog 2 d) ≤ 4 * n * max 1 (Nat.clog 2 d) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by omega))
        _ = 4 * (n * max 1 (Nat.clog 2 d)) := by ring
    have hnlog : 1 ≤ n * max 1 (Nat.clog 2 d) := Nat.mul_pos (by omega) (by omega)
    have hdiv0 : 0 ≤ d ^ (n - 1) / (n + m) := Nat.zero_le _
    simp only [Cfull, QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
    omega
  · have hza := QuditCircuit.size_adjoint_le Ctree
    have hdk_lt : d ^ k₀ ≤ d ^ (n - 1) := le_trans hdk_le_P (le_of_lt hP_lt_dn1)
    simp only [Cfull, QuditCircuit.size_append]
    omega

/-! ### 3. Unified Low-Depth Diagonal Unitary Synthesis (Section 3.4 Main Theorem) -/

/-- **Low-depth diagonal unitary synthesis (Section 3.4 of arXiv:2504.12710)**:
For every prime qudit dimension `d`, every `n ≥ 1`, and every number of clean ancillary qudits
`m : ℕ`, any `n`-qudit diagonal unitary `U` can be implemented on the data register (restoring all
`m` ancillas cleanly to `|0⟩`) by a circuit of `SUM_d` and single-qudit gates with
* depth `≤ 74000 * (d^(n - 1) / (n + m) + n * max 1 (Nat.clog 2 d))`, and
* size `≤ 1130 * d^(n - 1)`. -/
theorem lowDepth_diagUnitary_synthesis {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C U ∧
      QuditCircuit.depth C ≤
        74000 * (d ^ (n - 1) / (n + m) + n * max 1 (Nat.clog 2 d)) ∧
      QuditCircuit.size C ≤ 1130 * d ^ (n - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    rcases lowDepth_diagUnitary_case0 U hU with ⟨C, hImpl, hD, hZ⟩
    have hlog : 1 ≤ max 1 (Nat.clog 2 d) := le_max_left _ _
    have hdiv0 : 0 ≤ d ^ (1 - 1) / (1 + m) := Nat.zero_le _
    refine ⟨C, hImpl, ?_, by simp [hZ]⟩
    simp only [hD, one_mul]; omega
  · have hn2 : 2 ≤ n := by omega
    by_cases hm1 : m < 20 * n
    · exact lowDepth_diagUnitary_case1 hn2 hm1 U hU
    · by_cases hm2 : 4 * d ^ (n - 1) ≤ m
      · rcases lowDepth_diagUnitary_case2 hn2 hm2 U hU with ⟨C, hImpl, hD, hZ⟩
        have h34 : 34 * n * max 1 (Nat.clog 2 d) = 34 * (n * max 1 (Nat.clog 2 d)) := by ring
        have hdiv0 : 0 ≤ d ^ (n - 1) / (n + m) := Nat.zero_le _
        exact ⟨C, hImpl, by omega, by omega⟩
      · rcases lowDepth_diagUnitary_case3 (m := m) hn2 (by omega) (by omega) U hU with
          ⟨C, hImpl, hD, hZ⟩
        exact ⟨C, hImpl, by omega, by omega⟩

/-- Elementary bound `max 1 (Nat.clog 2 d) ≤ 2 * Real.logb 2 d` for `2 ≤ d`. -/
theorem max_one_clog_le_two_mul_logb {d : ℕ} (hd : 2 ≤ d) :
    (max 1 (Nat.clog 2 d) : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_logb : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hclog_pos : 1 ≤ Nat.clog 2 d := by
    by_contra h0
    have hz : Nat.clog 2 d = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) d
    rw [hz, pow_zero] at hle
    omega
  have hpow_lt : 2 ^ (Nat.clog 2 d - 1) < d := by
    by_contra hge; push Not at hge
    have hle : Nat.clog 2 d ≤ Nat.clog 2 d - 1 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hge
    omega
  have hpow_lt_r : (2 : ℝ) ^ (Nat.clog 2 d - 1) < (d : ℝ) := by exact_mod_cast hpow_lt
  have hlog_lt : ((Nat.clog 2 d - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (d : ℝ) := by
    have h := Real.log_lt_log (by positivity) hpow_lt_r
    rwa [Real.log_pow] at h
  have hlt_logb : ((Nat.clog 2 d - 1 : ℕ) : ℝ) < Real.logb 2 (d : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    exact hlog_lt
  have hcast : ((Nat.clog 2 d - 1 : ℕ) : ℝ) = (Nat.clog 2 d : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_pos, Nat.cast_one]
  rw [hcast] at hlt_logb
  have hmax : (max 1 (Nat.clog 2 d) : ℝ) = (Nat.clog 2 d : ℝ) := by
    exact_mod_cast max_eq_right hclog_pos
  rw [hmax]
  linarith

/-- **Real-valued asymptotic form of low-depth diagonal unitary synthesis (Section 3.4)**:
For every prime `d`, `1 ≤ n`, and `m : ℕ`, any `n`-qudit diagonal unitary `U` is implemented with
`m` clean ancillas in depth `≤ 148000 * (d^(n - 1) / (n + m) + n * log₂ d)` and size
`≤ 1130 * d^(n - 1)`. -/
theorem lowDepth_diagUnitary_synthesis_real {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C U ∧
      (QuditCircuit.depth C : ℝ) ≤
        148000 * ((d : ℝ) ^ (n - 1) / (n + m : ℝ) + (n : ℝ) * Real.logb 2 (d : ℝ)) ∧
      QuditCircuit.size C ≤ 1130 * d ^ (n - 1) := by
  rcases lowDepth_diagUnitary_synthesis (m := m) hn U hU with ⟨C, hImpl, hD, hZ⟩
  refine ⟨C, hImpl, ?_, hZ⟩
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hDr : (QuditCircuit.depth C : ℝ) ≤
      74000 * ((d ^ (n - 1) / (n + m) : ℕ) + (n : ℝ) * (max 1 (Nat.clog 2 d) : ℝ)) := by
    exact_mod_cast hD
  have hdiv : ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) ≤ (d : ℝ) ^ (n - 1) / (n + m : ℝ) := by
    have hnm_pos : (0 : ℝ) < (n + m : ℝ) := by positivity
    rw [le_div_iff₀ hnm_pos]
    have hnat : d ^ (n - 1) / (n + m) * (n + m) ≤ d ^ (n - 1) := Nat.div_mul_le_self _ _
    have hnat_r : ((d ^ (n - 1) / (n + m) * (n + m) : ℕ) : ℝ) ≤ ((d ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hnat_r
  have hlog := max_one_clog_le_two_mul_logb hd2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (n : ℝ) * (max 1 (Nat.clog 2 d) : ℝ) ≤ (n : ℝ) * (2 * Real.logb 2 (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog hn0
  have hdiv0 : 0 ≤ (d : ℝ) ^ (n - 1) / (n + m : ℝ) := by positivity
  linarith

end

end Papers.arxiv_2504_12710
