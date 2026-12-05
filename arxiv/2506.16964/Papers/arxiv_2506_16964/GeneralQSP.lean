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

public import Papers.arxiv_2506_16964.GeneralQSPCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Quantum State Preparation with Ancillas (Step 1 of Theorem 1)

This module proves `generalQSP_exists`, implementing Step 1 of the workflow (`main.tex:271-272`):
preparing an arbitrary normalized `ℓ`-qubit quantum state `∑ z, α z |z⟩` using `m ≥ 3 ℓ + 2` clean
ancillary qubits in `≤ 220 * 2^ℓ` elementary gates and depth
`≤ (72 ℓ + 48) * 2^ℓ / m + 120 ℓ + 130`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem blockEmb_val_qsp {k N : ℕ} (offset : ℕ) (h : offset + k ≤ N) (i : Fin k) :
    (blockEmb offset h i).val = i.val + offset :=
  rfl

private theorem fin_mul_add_lt {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val * b + j.val < a * b := by
  have hi : i.val + 1 ≤ a := i.isLt
  have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul, one_mul] at h1
  omega

private theorem circuitSize_flatten_map_le {N : ℕ} {α : Type*} (L : List α)
    (f : α → Circuit N) (B : ℕ) (hB : ∀ a ∈ L, circuitSize (f a) ≤ B) :
    circuitSize (L.map f).flatten ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, circuitSize_append, List.length_cons,
      Nat.add_mul, one_mul]
    have := hB a (by simp)
    have := ih fun x hx => hB x (by simp [hx])
    omega

/-- General `ℓ`-qubit quantum state preparation (`main.tex:271-272`): any normalized `ℓ`-qubit
state `∑ z, α z |z⟩` (`ℓ ≥ 1`) can be prepared using `m ≥ 3 ℓ + 2` clean ancillary qubits in
`≤ 220 * 2^ℓ` elementary gates and depth `≤ (72 ℓ + 48) * 2^ℓ / m + 120 ℓ + 130`. -/
theorem generalQSP_exists {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 3 * ℓ + 2 ≤ m)
    (α : (Fin ℓ → Bool) → ℂ) (hα : ∑ z, ‖α z‖ ^ 2 = 1) :
    ∃ C : Circuit (ℓ + m),
      IsElementary C ∧
      circuitSize C ≤ 220 * 2 ^ ℓ ∧
      (circuitDepth C : ℝ) ≤
        (72 * (ℓ : ℝ) + 48) * (2 ^ ℓ : ℝ) / (m : ℝ) + 120 * (ℓ : ℝ) + 130 ∧
      Circuit.eval C (ket (fun _ : Fin (ℓ + m) => false)) =
        ∑ z : Fin ℓ → Bool, α z • ket (padZeros (m := m) z) := by
  -- Choose largest `s ≤ ℓ` with `(3 * ℓ + 2) * 2 ^ s ≤ m`
  have hex_s : ∃ s ≤ ℓ, (3 * ℓ + 2) * 2 ^ s ≤ m ∧
      (s = ℓ ∨ m < (3 * ℓ + 2) * 2 ^ (s + 1)) := by
    let S := (Finset.range (ℓ + 1)).filter fun s => (3 * ℓ + 2) * 2 ^ s ≤ m
    have h0 : 0 ∈ S := by simp [S, hm]
    let s := S.max' ⟨0, h0⟩
    have hs_mem : s ∈ S := Finset.max'_mem S ⟨0, h0⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hs_mem
    refine ⟨s, by omega, hs_mem.2, ?_⟩
    by_cases hsl : s = ℓ
    · exact Or.inl hsl
    · right
      by_contra hle
      push Not at hle
      have hs1_mem : s + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hle⟩
      have := Finset.le_max' S (s + 1) hs1_mem
      omega
  obtain ⟨s, hsℓ, hs_anc, hs_max⟩ := hex_s
  set q := ℓ - s
  have hsq : s + q = ℓ := by omega
  set N := ℓ + m
  have hanc_bound : (3 * q + 2) * 2 ^ s ≤ m := by
    have : 3 * q + 2 ≤ 3 * ℓ + 2 := by omega
    exact le_trans (Nat.mul_le_mul_right _ this) hs_anc
  have hanc_exp : 2 * 2 ^ s + 3 * (2 ^ s * q) ≤ m := by
    have heq : 2 * 2 ^ s + 3 * (2 ^ s * q) = (3 * q + 2) * 2 ^ s := by ring
    omega
  -- Wire layout inside `Fin (ℓ + m)`
  let outTop : Fin s ↪ Fin N := blockEmb 0 (by omega)
  let outBot : Fin q ↪ Fin N := blockEmb s (by omega)
  let U : Fin (2 ^ s) ↪ Fin N := blockEmb ℓ (by omega)
  let A : Fin (2 ^ s) ↪ Fin N := blockEmb (ℓ + 2 ^ s) (by omega)
  let Rw (u : Fin (2 ^ s)) (b : Fin q) : Fin N :=
    ⟨ℓ + 2 * 2 ^ s + u.val * q + b.val, by
      have h1 : u.val * q + b.val < 2 ^ s * q := by
        have hlt : (u.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q u.isLt
        rw [Nat.add_mul, one_mul] at hlt; omega
      omega⟩
  let Cw (u : Fin (2 ^ s)) (b : Fin q) : Fin N :=
    ⟨ℓ + 2 * 2 ^ s + 2 ^ s * q + u.val * q + b.val, by
      have h1 : u.val * q + b.val < 2 ^ s * q := by
        have hlt : (u.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q u.isLt
        rw [Nat.add_mul, one_mul] at hlt; omega
      omega⟩
  let Vw (u : Fin (2 ^ s)) (b : Fin q) : Fin N :=
    ⟨ℓ + 2 * 2 ^ s + 2 * (2 ^ s * q) + u.val * q + b.val, by
      have h1 : u.val * q + b.val < 2 ^ s * q := by
        have hlt : (u.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q u.isLt
        rw [Nat.add_mul, one_mul] at hlt; omega
      omega⟩
  let joinBits (u : Fin (2 ^ s)) (y : Fin q → Bool) : Fin ℓ → Bool :=
    fun i => if h : i.val < s then natToBitString s u.val ⟨i.val, h⟩
      else y ⟨i.val - s, by omega⟩
  let hjoin_equiv : (Fin (2 ^ s) × (Fin q → Bool)) ≃ (Fin ℓ → Bool) :=
    { toFun := fun ⟨u, y⟩ => joinBits u y
      invFun := fun z =>
        (⟨bitStringToNat (fun i : Fin s => z ⟨i.val, by omega⟩),
          bitStringToNat_lt _⟩, fun j : Fin q => z ⟨s + j.val, by omega⟩)
      left_inv := fun ⟨u, y⟩ => by
        apply Prod.ext
        · apply Fin.ext
          change bitStringToNat (fun i : Fin s => joinBits u y ⟨i.val, by omega⟩) = u.val
          have htop : (fun i : Fin s => joinBits u y ⟨i.val, by omega⟩) =
              natToBitString s u.val := by
            funext i; simp [joinBits, i.isLt]
          rw [htop, bitStringToNat_natToBitString u.isLt]
        · funext j
          have hge : ¬(s + j.val < s) := by omega
          simp [joinBits, hge]
      right_inv := fun z => by
        funext i
        by_cases hi : i.val < s
        · simp only [joinBits, hi, ↓reduceDIte]
          have hnat := natToBitString_bitStringToNat (fun j : Fin s => z ⟨j.val, by omega⟩)
          exact congrFun hnat ⟨i.val, hi⟩
        · simp only [joinBits, hi, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega) }
  let β : Fin (2 ^ s) → ℝ := fun u =>
    Real.sqrt (∑ y : Fin q → Bool, ‖α (joinBits u y)‖ ^ 2)
  have hβ_nn : ∀ u, 0 ≤ β u := fun _ => Real.sqrt_nonneg _
  have hβ_unit : ∑ u : Fin (2 ^ s), β u ^ 2 = 1 := by
    have hsq : ∀ u, β u ^ 2 = ∑ y : Fin q → Bool, ‖α (joinBits u y)‖ ^ 2 := fun u =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq]
    rw [← Fintype.sum_prod_type', ← hα]
    exact Equiv.sum_comp hjoin_equiv (fun z => ‖α z‖ ^ 2)
  let cBranch (u : Fin (2 ^ s)) : (Fin q → Bool) → ℂ := fun y =>
    if β u = 0 then (if ∀ b, y b = false then 1 else 0) else α (joinBits u y) / (β u : ℂ)
  have hcBranch_unit : ∀ u, ∑ y : Fin q → Bool, ‖cBranch u y‖ ^ 2 = 1 := fun u => by
    by_cases h0 : β u = 0
    · simp only [cBranch, h0, ↓reduceIte]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp
      · intro y _ hne
        have hnot : ¬∀ b, y b = false := fun h => hne (funext h)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [cBranch, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hβ_nn u), div_pow, ← Finset.sum_div]
      have hsq : β u ^ 2 = ∑ y : Fin q → Bool, ‖α (joinBits u y)‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← hsq, div_self (pow_ne_zero 2 h0)]
  -- Step 1: prepare unary state `∑_u β_u |e_u⟩_U`
  let Ulist : List (Fin N) := (List.finRange (2 ^ s)).map U
  have hUlist_len : Ulist.length = 2 ^ s := by simp [Ulist]
  have hUlist_nd : Ulist.Nodup := (List.nodup_finRange _).map U.injective
  have hUlist_pos : 1 ≤ Ulist.length := by rw [hUlist_len]; exact Nat.one_le_pow _ _ (by omega)
  let βlist : Fin Ulist.length → ℝ := fun i => β ⟨i.val, by omega⟩
  have hU0 : Ulist[0]'(by omega) = U ⟨0, by positivity⟩ := by simp [Ulist]
  let step1 : Circuit N := [notGate (U ⟨0, by positivity⟩)] ++
    unaryTreePrep Ulist hUlist_nd hUlist_pos βlist
  -- Step 2: parallel `ctrlQspZeroAncilla (U u) (Rlist u) (cBranch u)`
  let Rlist (u : Fin (2 ^ s)) : List (Fin N) := (List.finRange q).map (Rw u)
  have hRlist_len : ∀ u, (Rlist u).length = q := fun u => by simp [Rlist]
  have hRw_inj : ∀ u1 b1 u2 b2, Rw u1 b1 = Rw u2 b2 → u1 = u2 ∧ b1 = b2 := by
    intro u1 b1 u2 b2 heq
    have hv := congrArg Fin.val heq
    dsimp only [Rw] at hv
    have hu : u1.val = u2.val := by
      have hqpos : 0 < q := by omega
      have h1 : (u1.val * q + b1.val) / q = u1.val := by
        rw [mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt b1.isLt, add_zero]
      have h2 : (u2.val * q + b2.val) / q = u2.val := by
        rw [mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt b2.isLt, add_zero]
      have hsum : u1.val * q + b1.val = u2.val * q + b2.val := by omega
      rw [← h1, hsum, h2]
    rw [hu] at hv
    exact ⟨Fin.ext hu, Fin.ext (by omega)⟩
  have hCw_inj : ∀ u1 b1 u2 b2, Cw u1 b1 = Cw u2 b2 → u1 = u2 ∧ b1 = b2 := by
    intro u1 b1 u2 b2 heq
    have hv := congrArg Fin.val heq
    dsimp only [Cw] at hv
    have hu : u1.val = u2.val := by
      have hqpos : 0 < q := by omega
      have h1 : (u1.val * q + b1.val) / q = u1.val := by
        rw [mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt b1.isLt, add_zero]
      have h2 : (u2.val * q + b2.val) / q = u2.val := by
        rw [mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt b2.isLt, add_zero]
      have hsum : u1.val * q + b1.val = u2.val * q + b2.val := by omega
      rw [← h1, hsum, h2]
    rw [hu] at hv
    exact ⟨Fin.ext hu, Fin.ext (by omega)⟩
  have hVw_inj : ∀ u1 b1 u2 b2, Vw u1 b1 = Vw u2 b2 → u1 = u2 ∧ b1 = b2 := by
    intro u1 b1 u2 b2 heq
    have hv := congrArg Fin.val heq
    dsimp only [Vw] at hv
    have hu : u1.val = u2.val := by
      have hqpos : 0 < q := by omega
      have h1 : (u1.val * q + b1.val) / q = u1.val := by
        rw [mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt b1.isLt, add_zero]
      have h2 : (u2.val * q + b2.val) / q = u2.val := by
        rw [mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt b2.isLt, add_zero]
      have hsum : u1.val * q + b1.val = u2.val * q + b2.val := by omega
      rw [← h1, hsum, h2]
    rw [hu] at hv
    exact ⟨Fin.ext hu, Fin.ext (by omega)⟩
  have hUR_nd : ∀ u, (U u :: Rlist u).Nodup := fun u => by
    refine List.nodup_cons.mpr ⟨?_,
      (List.nodup_finRange q).map fun b1 b2 h => (hRw_inj u b1 u b2 h).2⟩
    intro hm
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hm
    have hv := congrArg Fin.val hb
    have hUv : (U u).val = u.val + ℓ := blockEmb_val_qsp ℓ _ u
    dsimp only [Rw] at hv; omega
  let step2Branch (u : Fin (2 ^ s)) : Circuit N :=
    ctrlQspZeroAncilla (U u) (Rlist u) (hUR_nd u)
      (fun y => cBranch u (fun b => y ⟨b.val, by simp [Rlist]⟩))
  let step2 : Circuit N := ((List.finRange (2 ^ s)).map step2Branch).flatten
  -- Step 3a: parallel `parallelCnotCircuit (Rcol b) (outBot b)`
  let Rcol (b : Fin q) : List (Fin N) := (List.finRange (2 ^ s)).map (fun u => Rw u b)
  have hRcol_nd : ∀ b, (outBot b :: Rcol b).Nodup := fun b => by
    refine List.nodup_cons.mpr ⟨?_,
      (List.nodup_finRange _).map fun u1 u2 h => (hRw_inj u1 b u2 b h).1⟩
    intro hm; obtain ⟨u, _, hu⟩ := List.mem_map.mp hm
    have hv := congrArg Fin.val hu
    have hbv : (outBot b).val = b.val + s := blockEmb_val_qsp s _ b
    dsimp only [Rw] at hv; omega
  let step3a : Circuit N :=
    ((List.finRange q).map fun b => parallelCnotCircuit (Rcol b) (outBot b) (hRcol_nd b)).flatten
  -- Step 3b: fanout `outBot -> C`, fanout `U -> V`, parallel `CCX`, uncompute
  let Ccol (b : Fin q) : List (Fin N) := (List.finRange (2 ^ s)).map (fun u => Cw u b)
  have hCcol_nd : ∀ b, (outBot b :: Ccol b).Nodup := fun b => by
    refine List.nodup_cons.mpr ⟨?_,
      (List.nodup_finRange _).map fun u1 u2 h => (hCw_inj u1 b u2 b h).1⟩
    intro hm; obtain ⟨u, _, hu⟩ := List.mem_map.mp hm
    have hv := congrArg Fin.val hu
    have hbv : (outBot b).val = b.val + s := blockEmb_val_qsp s _ b
    dsimp only [Cw] at hv; omega
  let Vrow (u : Fin (2 ^ s)) : List (Fin N) := (List.finRange q).map (fun b => Vw u b)
  have hVrow_nd : ∀ u, (U u :: Vrow u).Nodup := fun u => by
    refine List.nodup_cons.mpr ⟨?_,
      (List.nodup_finRange _).map fun b1 b2 h => (hVw_inj u b1 u b2 h).2⟩
    intro hm; obtain ⟨b, _, hb⟩ := List.mem_map.mp hm
    have hv := congrArg Fin.val hb
    have hUv : (U u).val = u.val + ℓ := blockEmb_val_qsp ℓ _ u
    dsimp only [Vw] at hv; omega
  let fanC : Circuit N :=
    ((List.finRange q).map fun b => fanoutCircuit (outBot b) (Ccol b) (hCcol_nd b)).flatten
  let fanV : Circuit N :=
    ((List.finRange (2 ^ s)).map fun u => fanoutCircuit (U u) (Vrow u) (hVrow_nd u)).flatten
  let pairs : List (Fin (2 ^ s) × Fin q) :=
    (List.finRange (2 ^ s)).flatMap fun u => (List.finRange q).map fun b => (u, b)
  have hccx_nd : ∀ u b, [Rw u b, Vw u b, Cw u b].Nodup := fun u b => by
    have hlt1 : u.val * q + b.val < 2 ^ s * q := by
      have hlt : (u.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q u.isLt
      rw [Nat.add_mul, one_mul] at hlt; omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_, not_false⟩ <;> intro h <;>
      (have := congrArg Fin.val h; dsimp only [Rw, Cw, Vw] at this; omega)
  let ccxLayer : Circuit N :=
    (pairs.map fun p => ccxCircuit (Vw p.1 p.2) (Cw p.1 p.2) (Rw p.1 p.2) (hccx_nd p.1 p.2)).flatten
  let step3b : Circuit N := fanC ++ fanV ++ ccxLayer ++ dagger fanV ++ dagger fanC
  -- Step 4: `unaryToBinaryOn U outTop A`
  have hUA : ∀ i j, U i ≠ A j := fun i j h => by
    have hv := congrArg Fin.val h
    rw [blockEmb_val_qsp, blockEmb_val_qsp] at hv; omega
  have hTA : ∀ i j, outTop i ≠ A j := fun i j h => by
    have hv := congrArg Fin.val h
    rw [blockEmb_val_qsp, blockEmb_val_qsp] at hv; omega
  have hUT : ∀ i j, U i ≠ outTop j := fun i j h => by
    have hv := congrArg Fin.val h
    rw [blockEmb_val_qsp, blockEmb_val_qsp] at hv; omega
  let step4 : Circuit N := unaryToBinaryOn U outTop A hUA hTA
  let C : Circuit N := step1 ++ step2 ++ step3a ++ step3b ++ step4
  have h1_tree := unaryTreePrep_props Ulist hUlist_nd hUlist_pos βlist
    (fun i => hβ_nn _) (by
      rw [← hβ_unit]
      refine Finset.sum_nbij (fun i : Fin Ulist.length => (⟨i.val, by omega⟩ : Fin (2 ^ s)))
        (fun _ _ => Finset.mem_univ _)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl))
  have h2_branch : ∀ u,
      IsElementary (step2Branch u) ∧
      (∀ w, CircuitTouches (step2Branch u) w → w ∈ U u :: Rlist u) ∧
      circuitSize (step2Branch u) ≤ 12 * 2 ^ q ∧
      (∀ x : Fin N → Bool, x (U u) = false → Circuit.eval (step2Branch u) (ket x) = ket x) ∧
      (∀ x : Fin N → Bool, x (U u) = true → (∀ w ∈ Rlist u, x w = false) →
        Circuit.eval (step2Branch u) (ket x) =
          ∑ y : Fin (Rlist u).length → Bool,
            cBranch u (fun b => y ⟨b.val, by simp [Rlist]⟩) •
              ket (writePrefix x (Rlist u) (Rlist u).length le_rfl y)) := fun u => by
    have h := ctrlQspZeroAncilla_props (U u) (Rlist u) (hUR_nd u)
      (fun y => cBranch u (fun b => y ⟨b.val, by simp [Rlist]⟩)) (by
        rw [← hcBranch_unit u]
        let eFin : (Fin (Rlist u).length → Bool) ≃ (Fin q → Bool) :=
          Equiv.arrowCongr (finCongr (hRlist_len u)) (Equiv.refl Bool)
        exact Equiv.sum_comp eFin (fun y => ‖cBranch u y‖ ^ 2))
    simpa [hRlist_len u] using h
  have h2_disj : ∀ u1 u2 : Fin (2 ^ s), u1 ≠ u2 →
      DisjointWires (step2Branch u1) (step2Branch u2) := fun u1 u2 hne => by
    rw [disjointWires_iff]; intro w ⟨h1, h2⟩
    rcases List.mem_cons.mp ((h2_branch u1).2.1 w h1) with hU1 | hR1 <;>
      rcases List.mem_cons.mp ((h2_branch u2).2.1 w h2) with hU2 | hR2
    · exact hne (U.injective (hU1.symm.trans hU2))
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp hR2
      rw [hU1] at hb
      have hv := congrArg Fin.val hb; rw [blockEmb_val_qsp] at hv; dsimp only [Rw] at hv; omega
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp hR1
      rw [hU2] at hb
      have hv := congrArg Fin.val hb; rw [blockEmb_val_qsp] at hv; dsimp only [Rw] at hv; omega
    · obtain ⟨b1, _, hb1⟩ := List.mem_map.mp hR1
      obtain ⟨b2, _, hb2⟩ := List.mem_map.mp hR2
      exact hne (hRw_inj u1 b1 u2 b2 (hb1.trans hb2.symm)).1
  have h3a_disj : ∀ b1 b2 : Fin q, b1 ≠ b2 →
      DisjointWires (parallelCnotCircuit (Rcol b1) (outBot b1) (hRcol_nd b1))
        (parallelCnotCircuit (Rcol b2) (outBot b2) (hRcol_nd b2)) := fun b1 b2 hne => by
    rw [disjointWires_iff]; intro w ⟨h1, h2⟩
    rcases List.mem_cons.mp (circuitTouches_parallelCnotCircuit _ _ _ w h1) with hb1 | hR1 <;>
      rcases List.mem_cons.mp (circuitTouches_parallelCnotCircuit _ _ _ w h2) with hb2 | hR2
    · exact hne (outBot.injective (hb1.symm.trans hb2))
    · obtain ⟨u, _, hu⟩ := List.mem_map.mp hR2
      rw [hb1] at hu
      have hv := congrArg Fin.val hu; rw [blockEmb_val_qsp] at hv; dsimp only [Rw] at hv; omega
    · obtain ⟨u, _, hu⟩ := List.mem_map.mp hR1
      rw [hb2] at hu
      have hv := congrArg Fin.val hu; rw [blockEmb_val_qsp] at hv; dsimp only [Rw] at hv; omega
    · obtain ⟨u1, _, hu1⟩ := List.mem_map.mp hR1
      obtain ⟨u2, _, hu2⟩ := List.mem_map.mp hR2
      exact hne (hRw_inj u1 b1 u2 b2 (hu1.trans hu2.symm)).2
  have hfanC_disj : ∀ b1 b2 : Fin q, b1 ≠ b2 →
      DisjointWires (fanoutCircuit (outBot b1) (Ccol b1) (hCcol_nd b1))
        (fanoutCircuit (outBot b2) (Ccol b2) (hCcol_nd b2)) := fun b1 b2 hne => by
    rw [disjointWires_iff]; intro w ⟨h1, h2⟩
    rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w h1) with hb1 | hC1 <;>
      rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w h2) with hb2 | hC2
    · exact hne (outBot.injective (hb1.symm.trans hb2))
    · obtain ⟨u, _, hu⟩ := List.mem_map.mp hC2
      rw [hb1] at hu
      have hv := congrArg Fin.val hu; rw [blockEmb_val_qsp] at hv; dsimp only [Cw] at hv; omega
    · obtain ⟨u, _, hu⟩ := List.mem_map.mp hC1
      rw [hb2] at hu
      have hv := congrArg Fin.val hu; rw [blockEmb_val_qsp] at hv; dsimp only [Cw] at hv; omega
    · obtain ⟨u1, _, hu1⟩ := List.mem_map.mp hC1
      obtain ⟨u2, _, hu2⟩ := List.mem_map.mp hC2
      exact hne (hCw_inj u1 b1 u2 b2 (hu1.trans hu2.symm)).2
  have hfanV_disj : ∀ u1 u2 : Fin (2 ^ s), u1 ≠ u2 →
      DisjointWires (fanoutCircuit (U u1) (Vrow u1) (hVrow_nd u1))
        (fanoutCircuit (U u2) (Vrow u2) (hVrow_nd u2)) := fun u1 u2 hne => by
    rw [disjointWires_iff]; intro w ⟨h1, h2⟩
    rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w h1) with hu1 | hV1 <;>
      rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w h2) with hu2 | hV2
    · exact hne (U.injective (hu1.symm.trans hu2))
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp hV2
      rw [hu1] at hb
      have hv := congrArg Fin.val hb; rw [blockEmb_val_qsp] at hv; dsimp only [Vw] at hv; omega
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp hV1
      rw [hu2] at hb
      have hv := congrArg Fin.val hb; rw [blockEmb_val_qsp] at hv; dsimp only [Vw] at hv; omega
    · obtain ⟨b1, _, hb1⟩ := List.mem_map.mp hV1
      obtain ⟨b2, _, hb2⟩ := List.mem_map.mp hV2
      exact hne (hVw_inj u1 b1 u2 b2 (hb1.trans hb2.symm)).1
  have hpairs_nd : pairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ => (List.nodup_finRange q).map (fun _ _ h => by
      simpa using h), ?_⟩
    refine List.Pairwise.imp (fun {u1 u2} hne => ?_) (List.nodup_finRange (2 ^ s))
    intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
    exact hne (by simpa using congrArg Prod.fst h2.symm)
  have hpairs_len : pairs.length = 2 ^ s * q := by
    simp [pairs, List.length_flatMap]
  have hccx_disj : ∀ p1 p2 : Fin (2 ^ s) × Fin q, p1 ≠ p2 →
      DisjointWires (ccxCircuit (Vw p1.1 p1.2) (Cw p1.1 p1.2) (Rw p1.1 p1.2) (hccx_nd p1.1 p1.2))
        (ccxCircuit (Vw p2.1 p2.2) (Cw p2.1 p2.2) (Rw p2.1 p2.2) (hccx_nd p2.1 p2.2)) := by
    intro ⟨u1, b1⟩ ⟨u2, b2⟩ hne
    rw [disjointWires_iff]; intro w ⟨h1, h2⟩
    have hlt1 : u1.val * q + b1.val < 2 ^ s * q := by
      have hlt : (u1.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q u1.isLt
      rw [Nat.add_mul, one_mul] at hlt; omega
    have hlt2 : u2.val * q + b2.val < 2 ^ s * q := by
      have hlt : (u2.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q u2.isLt
      rw [Nat.add_mul, one_mul] at hlt; omega
    rcases circuitTouches_ccxCircuit _ _ _ _ w h1 with hw1 | hw1 | hw1 <;>
      rcases circuitTouches_ccxCircuit _ _ _ _ w h2 with hw2 | hw2 | hw2
    · have h := hw1.symm.trans hw2
      exact hne (Prod.ext (hRw_inj _ _ _ _ h).1 (hRw_inj _ _ _ _ h).2)
    · have := congrArg Fin.val (hw1.symm.trans hw2); dsimp only [Rw, Vw] at this; omega
    · have := congrArg Fin.val (hw1.symm.trans hw2); dsimp only [Rw, Cw] at this; omega
    · have := congrArg Fin.val (hw1.symm.trans hw2); dsimp only [Rw, Vw] at this; omega
    · have h := hw1.symm.trans hw2
      exact hne (Prod.ext (hVw_inj _ _ _ _ h).1 (hVw_inj _ _ _ _ h).2)
    · have := congrArg Fin.val (hw1.symm.trans hw2); dsimp only [Cw, Vw] at this; omega
    · have := congrArg Fin.val (hw1.symm.trans hw2); dsimp only [Rw, Cw] at this; omega
    · have := congrArg Fin.val (hw1.symm.trans hw2); dsimp only [Cw, Vw] at this; omega
    · have h := hw1.symm.trans hw2
      exact hne (Prod.ext (hCw_inj _ _ _ _ h).1 (hCw_inj _ _ _ _ h).2)
  have h4_props := unaryToBinaryOn_props U outTop A hUA hTA
  have hpow_mul : 2 ^ s * 2 ^ q = 2 ^ ℓ := by rw [← pow_add, hsq]
  have hq_le_pow : q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_s_le : 2 ^ s ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hsℓ
  have hq2s_le : q * 2 ^ s ≤ 2 ^ ℓ := by
    calc q * 2 ^ s ≤ 2 ^ q * 2 ^ s := Nat.mul_le_mul_right _ hq_le_pow
      _ = 2 ^ ℓ := by rw [mul_comm, hpow_mul]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · -- Elementary
    have h2_el : IsElementary step2 := isElementary_flatten.mpr fun B hB => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hB; exact (h2_branch u).1
    have h3a_el : IsElementary step3a := isElementary_flatten.mpr fun B hB => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB; exact isElementary_parallelCnotCircuit _ _ _
    have hfanC_el : IsElementary fanC := isElementary_flatten.mpr fun B hB => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB; exact isElementary_fanoutCircuit _ _ _
    have hfanV_el : IsElementary fanV := isElementary_flatten.mpr fun B hB => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hB; exact isElementary_fanoutCircuit _ _ _
    have hccx_el : IsElementary ccxLayer := isElementary_flatten.mpr fun B hB => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hB; exact isElementary_ccxCircuit _ _ _ _
    have h1_el : IsElementary step1 :=
      isElementary_append.mpr ⟨isElementary_notGate _, h1_tree.1⟩
    have h3b_el : IsElementary step3b :=
      isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
        ⟨isElementary_append.mpr ⟨hfanC_el, hfanV_el⟩, hccx_el⟩, isElementary_dagger hfanV_el⟩,
        isElementary_dagger hfanC_el⟩
    exact isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_append.mpr
      ⟨isElementary_append.mpr ⟨h1_el, h2_el⟩, h3a_el⟩, h3b_el⟩, h4_props.1⟩
  · -- Size `≤ 220 * 2^ℓ`
    have h1_sz : circuitSize step1 ≤ 5 * 2 ^ s := by
      simp only [step1, circuitSize_append, circuitSize_cons, circuitSize_nil]
      have hpos_s : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by omega)
      have hsz_t := h1_tree.2.2.1
      omega
    have h2_sz : circuitSize step2 ≤ 12 * 2 ^ ℓ := by
      have h := circuitSize_flatten_map_le (List.finRange (2 ^ s)) step2Branch (12 * 2 ^ q)
        (fun u _ => (h2_branch u).2.2.1)
      simp only [List.length_finRange] at h
      calc circuitSize step2 ≤ 2 ^ s * (12 * 2 ^ q) := h
        _ = 12 * (2 ^ s * 2 ^ q) := by ring
        _ = 12 * 2 ^ ℓ := by rw [hpow_mul]
    have h3a_sz : circuitSize step3a ≤ 2 * 2 ^ ℓ := by
      have h := circuitSize_flatten_map_le (List.finRange q)
        (fun b => parallelCnotCircuit (Rcol b) (outBot b) (hRcol_nd b)) (2 * 2 ^ s)
        (fun b _ => by
          simpa [Rcol] using circuitSize_parallelCnotCircuit_le (Rcol b) (outBot b) (hRcol_nd b))
      simp only [List.length_finRange] at h
      calc circuitSize step3a ≤ q * (2 * 2 ^ s) := h
        _ = 2 * (q * 2 ^ s) := by ring
        _ ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_left 2 hq2s_le
    have hfanC_sz : circuitSize fanC ≤ 2 * 2 ^ ℓ := by
      have h := circuitSize_flatten_map_le (List.finRange q)
        (fun b => fanoutCircuit (outBot b) (Ccol b) (hCcol_nd b)) (2 * 2 ^ s)
        (fun b _ => by
          simpa [Ccol] using circuitSize_fanoutCircuit_le (outBot b) (Ccol b) (hCcol_nd b))
      simp only [List.length_finRange] at h
      calc circuitSize fanC ≤ q * (2 * 2 ^ s) := h
        _ = 2 * (q * 2 ^ s) := by ring
        _ ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_left 2 hq2s_le
    have hfanV_sz : circuitSize fanV ≤ 2 * 2 ^ ℓ := by
      have h := circuitSize_flatten_map_le (List.finRange (2 ^ s))
        (fun u => fanoutCircuit (U u) (Vrow u) (hVrow_nd u)) (2 * q)
        (fun u _ => by
          simpa [Vrow] using circuitSize_fanoutCircuit_le (U u) (Vrow u) (hVrow_nd u))
      simp only [List.length_finRange] at h
      calc circuitSize fanV ≤ 2 ^ s * (2 * q) := h
        _ = 2 * (q * 2 ^ s) := by ring
        _ ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_left 2 hq2s_le
    have hccx_sz : circuitSize ccxLayer ≤ 90 * 2 ^ ℓ := by
      have h := circuitSize_flatten_map_le pairs
        (fun p => ccxCircuit (Vw p.1 p.2) (Cw p.1 p.2) (Rw p.1 p.2) (hccx_nd p.1 p.2)) 90
        (fun p _ => circuitSize_ccxCircuit_le _ _ _ _)
      rw [hpairs_len] at h
      calc circuitSize ccxLayer ≤ 2 ^ s * q * 90 := h
        _ = 90 * (q * 2 ^ s) := by ring
        _ ≤ 90 * 2 ^ ℓ := Nat.mul_le_mul_left 90 hq2s_le
    have h4_sz : circuitSize step4 ≤ 100 * 2 ^ s := h4_props.2.2.1
    simp only [C, step3b, circuitSize_append, circuitSize_dagger]
    omega
  · -- Depth bound
    have hclog_2s : Nat.clog 2 (2 ^ s) = s := Nat.clog_pow 2 s (by omega)
    have h1_dp : circuitDepth step1 ≤ 5 * s + 1 := by
      have hd : circuitDepth step1 ≤ circuitDepth [notGate (U ⟨0, by positivity⟩)] +
          circuitDepth (unaryTreePrep Ulist hUlist_nd hUlist_pos βlist) :=
        circuitDepth_append_le _ _
      have hn := circuitDepth_singleton_le (notGate (U ⟨0, by positivity⟩))
      have ht := h1_tree.2.2.2.1
      rw [hUlist_len, hclog_2s] at ht
      omega
    have h2_dp : circuitDepth step2 ≤ 12 * 2 ^ q := by
      refine circuitDepth_flatten_le_of_pairwise _ (12 * 2 ^ q) ?_ ?_
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {u1 u2} hne => h2_disj u1 u2 hne) (List.nodup_finRange _)
      · intro B hB; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hB
        exact le_trans (circuitDepth_le_circuitSize _) (h2_branch u).2.2.1
    have h3a_dp : circuitDepth step3a ≤ 2 * s + 1 := by
      refine circuitDepth_flatten_le_of_pairwise _ (2 * s + 1) ?_ ?_
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {b1 b2} hne => h3a_disj b1 b2 hne) (List.nodup_finRange _)
      · intro B hB; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB
        have h := circuitDepth_parallelCnotCircuit_le (Rcol b) (outBot b) (hRcol_nd b)
        have hlen : (Rcol b).length = 2 ^ s := by simp [Rcol]
        rw [hlen, hclog_2s] at h; exact h
    have hfanC_dp : circuitDepth fanC ≤ 2 * s + 1 := by
      refine circuitDepth_flatten_le_of_pairwise _ (2 * s + 1) ?_ ?_
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {b1 b2} hne => hfanC_disj b1 b2 hne) (List.nodup_finRange _)
      · intro B hB; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB
        have h := circuitDepth_fanoutCircuit_le (outBot b) (Ccol b) (hCcol_nd b)
        have hlen : (Ccol b).length = 2 ^ s := by simp [Ccol]
        rw [hlen, hclog_2s] at h; exact h
    have hfanV_dp : circuitDepth fanV ≤ 2 * q + 1 := by
      refine circuitDepth_flatten_le_of_pairwise _ (2 * q + 1) ?_ ?_
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {u1 u2} hne => hfanV_disj u1 u2 hne) (List.nodup_finRange _)
      · intro B hB; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hB
        have h := circuitDepth_fanoutCircuit_le (U u) (Vrow u) (hVrow_nd u)
        have hlen : (Vrow u).length = q := by simp [Vrow]
        have hclog_q : Nat.clog 2 q ≤ q :=
          (Nat.clog_le_iff_le_pow (by omega)).mpr hq_le_pow
        rw [hlen] at h; omega
    have hccx_dp : circuitDepth ccxLayer ≤ 90 := by
      refine circuitDepth_flatten_le_of_pairwise _ 90 ?_ ?_
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {p1 p2} hne => hccx_disj p1 p2 hne) hpairs_nd
      · intro B hB; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hB
        exact le_trans (circuitDepth_le_circuitSize _) (circuitSize_ccxCircuit_le _ _ _ _)
    have h3b_dp : circuitDepth step3b ≤ 4 * s + 4 * q + 94 := by
      have d1 : circuitDepth step3b ≤
          circuitDepth (fanC ++ fanV ++ ccxLayer ++ dagger fanV) + circuitDepth (dagger fanC) :=
        circuitDepth_append_le _ _
      have d2 := circuitDepth_append_le (fanC ++ fanV ++ ccxLayer) (dagger fanV)
      have d3 := circuitDepth_append_le (fanC ++ fanV) ccxLayer
      have d4 := circuitDepth_append_le fanC fanV
      rw [circuitDepth_dagger] at d1 d2
      omega
    have h4_dp : circuitDepth step4 ≤ 100 * s + 4 := h4_props.2.2.2
    have hC_dp_nat : circuitDepth C ≤ 12 * 2 ^ q + 120 * ℓ + 100 := by
      have d1 : circuitDepth C ≤
          circuitDepth (step1 ++ step2 ++ step3a ++ step3b) + circuitDepth step4 :=
        circuitDepth_append_le _ _
      have d2 := circuitDepth_append_le (step1 ++ step2 ++ step3a) step3b
      have d3 := circuitDepth_append_le (step1 ++ step2) step3a
      have d4 := circuitDepth_append_le step1 step2
      omega
    have hC_dp_R : (circuitDepth C : ℝ) ≤ 12 * (2 ^ q : ℝ) + 120 * (ℓ : ℝ) + 100 := by
      exact_mod_cast hC_dp_nat
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases hs_max with hs_eq | hlt
    · have hq0 : q = 0 := by omega
      have hterm_nn : 0 ≤ (72 * (ℓ : ℝ) + 48) * (2 ^ ℓ : ℝ) / (m : ℝ) := by positivity
      simp only [hq0, pow_zero] at hC_dp_R
      linarith
    · have hmul_lt : (m : ℝ) * (2 ^ q : ℝ) ≤ (6 * (ℓ : ℝ) + 4) * (2 ^ ℓ : ℝ) := by
        have hnat : m * 2 ^ q ≤ (6 * ℓ + 4) * 2 ^ ℓ := by
          have h1 : m ≤ (3 * ℓ + 2) * (2 * 2 ^ s) := by
            have := Nat.le_of_lt hlt; rwa [pow_succ'] at this
          calc m * 2 ^ q ≤ (3 * ℓ + 2) * (2 * 2 ^ s) * 2 ^ q := Nat.mul_le_mul_right _ h1
            _ = (6 * ℓ + 4) * (2 ^ s * 2 ^ q) := by ring
            _ = (6 * ℓ + 4) * 2 ^ ℓ := by rw [hpow_mul]
        exact_mod_cast hnat
      have h2q_le : (2 ^ q : ℝ) ≤ (6 * (ℓ : ℝ) + 4) * (2 ^ ℓ : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; linarith
      have h12 : 12 * ((6 * (ℓ : ℝ) + 4) * (2 ^ ℓ : ℝ) / (m : ℝ)) =
          (72 * (ℓ : ℝ) + 48) * (2 ^ ℓ : ℝ) / (m : ℝ) := by ring
      linarith
  · -- Exact state evaluation on `|0^(ℓ+m)⟩`
    simp only [C, Circuit.eval_append]
    let eU (u : Fin (2 ^ s)) : Fin N → Bool := fun w => decide (w = U u)
    have heval1 : Circuit.eval step1 (ket (fun _ : Fin N => false)) =
        ∑ u : Fin (2 ^ s), (β u : ℂ) • ket (eU u) := by
      dsimp only [step1]
      rw [Circuit.eval_append, actsClassically_apply (actsClassically_notGate _)]
      rw [h1_tree.2.2.2.2.2 _ (by rw [hU0]; simp) (fun j hj => by
        have hne : Ulist[j.val]'j.isLt ≠ U 0 := by
          simp only [Ulist, List.getElem_map, List.getElem_finRange]
          intro heq; have := congrArg Fin.val (U.injective heq); dsimp at this; omega
        simp [Function.update_of_ne hne])]
      refine Finset.sum_nbij (fun i : Fin Ulist.length => (⟨i.val, by omega⟩ : Fin (2 ^ s)))
        (fun _ _ => Finset.mem_univ _)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      congr 2; funext w
      have hget : Ulist[i.val]'i.isLt = U ⟨i.val, by omega⟩ := by simp [Ulist]
      rw [hget]
      by_cases hwU : w ∈ Ulist
      · simp [hwU, eU]
      · have hne0 : w ≠ U 0 := fun h =>
          hwU (h ▸ List.mem_map.mpr ⟨0, by simp, rfl⟩)
        have hnei : w ≠ U ⟨i.val, by omega⟩ := fun h =>
          hwU (h ▸ List.mem_map.mpr ⟨⟨i.val, by omega⟩, by simp, rfl⟩)
        simp [hwU, eU, Function.update_of_ne hne0, hnei]
    rw [heval1, map_sum]
    let eUR (u : Fin (2 ^ s)) (y : Fin q → Bool) : Fin N → Bool := fun w =>
      if w = U u then true
      else if h : ∃ b : Fin q, Rw u b = w then y (Classical.choose h)
      else false
    have heval2 : ∀ u : Fin (2 ^ s),
        Circuit.eval step2 (ket (eU u)) =
          ∑ y : Fin q → Bool, cBranch u y • ket (eUR u y) := fun u => by
      have hstep2_gen : ∀ (us : List (Fin (2 ^ s))), us.Nodup →
          Circuit.eval (us.map step2Branch).flatten (ket (eU u)) =
            if u ∈ us then ∑ y : Fin q → Bool, cBranch u y • ket (eUR u y)
            else ket (eU u) := by
        intro us hnd_us
        induction us using List.reverseRecOn with
        | nil => simp
        | append_singleton us v ih =>
          have hnd' : us.Nodup := (List.nodup_append.mp hnd_us).1
          have hv_not : v ∉ us := fun hm =>
            (List.nodup_append.mp hnd_us).2.2 v hm v (by simp) rfl
          rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
            Circuit.eval_append, ih hnd']
          by_cases huv : u = v
          · subst huv
            simp only [hv_not, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
            rw [(h2_branch u).2.2.2.2 (eU u) (by simp [eU]) (fun w hw => by
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
              have hne : Rw u b ≠ U u := fun h => by
                have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this
                dsimp only [Rw] at this; omega
              simp [eU, hne])]
            let eFin : (Fin (Rlist u).length → Bool) ≃ (Fin q → Bool) :=
              Equiv.arrowCongr (finCongr (hRlist_len u)) (Equiv.refl Bool)
            refine (Equiv.sum_comp eFin.symm _).symm.trans ?_
            refine Finset.sum_congr rfl fun y _ => ?_
            have harg : (fun b : Fin q => eFin.symm y ⟨b.val, by simp [Rlist]⟩) = y := by
              funext b; rfl
            rw [harg]
            congr 2; funext w
            by_cases hwu : w = U u
            · subst hwu
              rw [writePrefix_other _ _ _ _ (fun i h => by
                have hi_q : i.val < q := by simpa [hRlist_len] using i.isLt
                have : (Rlist u)[i.val] = Rw u ⟨i.val, hi_q⟩ := by simp [Rlist]
                rw [this] at h
                have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this
                dsimp only [Rw] at this; omega)]
              simp [eU, eUR]
            · by_cases hRb : ∃ b : Fin q, Rw u b = w
              · obtain ⟨b, rfl⟩ := hRb
                have hget : (Rlist u)[b.val]'(by simp [Rlist]) = Rw u b := by simp [Rlist]
                have hwp := writePrefix_getElem (List.nodup_cons.mp (hUR_nd u)).2 (eU u) le_rfl
                  (eFin.symm y) ⟨b.val, by simp [Rlist]⟩
                rw [hget] at hwp
                rw [hwp]
                have hneU : Rw u b ≠ U u := fun h => hwu h
                have hex : ∃ b' : Fin q, Rw u b' = Rw u b := ⟨b, rfl⟩
                have hch : Classical.choose hex = b :=
                  (hRw_inj u _ u b (Classical.choose_spec hex)).2
                simp only [eUR, hneU, ↓reduceIte, hex, ↓reduceDIte, hch]
                rfl
              · push Not at hRb
                rw [writePrefix_other _ _ _ _ (fun i => by
                  have hi_q : i.val < q := by simpa [hRlist_len] using i.isLt
                  have : (Rlist u)[i.val] = Rw u ⟨i.val, hi_q⟩ := by simp [Rlist]
                  rw [this]; exact hRb ⟨i.val, hi_q⟩)]
                have hno : ¬∃ b : Fin q, Rw u b = w := fun ⟨b, hb⟩ => hRb b hb
                simp [eU, eUR, hwu, hno]
          · by_cases hus : u ∈ us
            · simp only [hus, ↓reduceIte, List.mem_append, true_or, map_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [map_smul, (h2_branch v).2.2.2.1 (eUR u y)]
              have hneU : U v ≠ U u := fun h => huv (U.injective h).symm
              have hnoR : ¬∃ b : Fin q, Rw u b = U v := fun ⟨b, hb⟩ => by
                have := congrArg Fin.val hb; rw [blockEmb_val_qsp] at this
                dsimp only [Rw] at this; omega
              simp [eUR, hneU, hnoR]
            · simp only [hus, List.mem_append, List.mem_singleton, huv, or_self, ↓reduceIte]
              rw [(h2_branch v).2.2.2.1 (eU u)]
              have hneU : U v ≠ U u := fun h => huv (U.injective h).symm
              simp [eU, hneU]
      simpa [step2] using hstep2_gen (List.finRange (2 ^ s)) (List.nodup_finRange _)
    simp_rw [map_smul, heval2, Finset.smul_sum, map_sum, map_smul, smul_smul]
    let eUOut (u : Fin (2 ^ s)) (y : Fin q → Bool) : Fin N → Bool := fun w =>
      if w = U u then true
      else if h : ∃ b : Fin q, outBot b = w then y (Classical.choose h)
      else false
    have heval3 : ∀ u y,
        Circuit.eval step3b (Circuit.eval step3a (ket (eUR u y))) = ket (eUOut u y) := by
      intro u y
      let eUR_O : Fin N → Bool := fun w =>
        if w = U u then true
        else if h : ∃ b : Fin q, Rw u b = w then y (Classical.choose h)
        else if h : ∃ b : Fin q, outBot b = w then y (Classical.choose h)
        else false
      have h3a_eq : Circuit.eval step3a (ket (eUR u y)) = ket eUR_O := by
        have hgen : ∀ (bs : List (Fin q)), bs.Nodup →
            Circuit.eval (bs.map fun b =>
                parallelCnotCircuit (Rcol b) (outBot b) (hRcol_nd b)).flatten
              (ket (eUR u y)) =
              ket (fun w =>
                if h : ∃ b ∈ bs, outBot b = w then y (Classical.choose h) else eUR u y w) := by
          intro bs hnd_bs
          induction bs using List.reverseRecOn with
          | nil => simp
          | append_singleton bs b ih =>
            have hnd' := (List.nodup_append.mp hnd_bs).1
            have hb_not : b ∉ bs := fun hm =>
              (List.nodup_append.mp hnd_bs).2.2 b hm b (by simp) rfl
            rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
              Circuit.eval_append, ih hnd',
              actsClassically_apply
                (actsClassically_parallelCnotCircuit (Rcol b) (outBot b) (hRcol_nd b))]
            congr 1; funext w
            by_cases hwb : w = outBot b
            · subst hwb
              have hno_bs : ¬∃ b' ∈ bs, outBot b' = outBot b := fun ⟨b', hb', h⟩ =>
                hb_not (outBot.injective h ▸ hb')
              have hneU : outBot b ≠ U u := fun h => by
                have := congrArg Fin.val h; rw [blockEmb_val_qsp, blockEmb_val_qsp] at this; omega
              have hnoR : ¬∃ b' : Fin q, Rw u b' = outBot b := fun ⟨b', hb'⟩ => by
                have := congrArg Fin.val hb'; rw [blockEmb_val_qsp] at this
                dsimp only [Rw] at this; omega
              have hex_all : ∃ b' ∈ bs ++ [b], outBot b' = outBot b := ⟨b, by simp, rfl⟩
              have hch : Classical.choose hex_all = b :=
                outBot.injective (Classical.choose_spec hex_all).2
              simp only [Function.update_self, hno_bs, ↓reduceDIte, hex_all, hch]
              have hzero : eUR u y (outBot b) = false := by
                simp only [eUR, hneU, ↓reduceIte, hnoR, ↓reduceDIte]
              rw [hzero, Bool.false_xor]
              have hxor : ∀ (us : List (Fin (2 ^ s))), us.Nodup →
                  listXor (us.map fun u' => Rw u' b) (fun w =>
                    if h : ∃ b' ∈ bs, outBot b' = w then y (Classical.choose h) else eUR u y w) =
                    if u ∈ us then y b else false := by
                intro us hnd_us
                induction us with
                | nil => simp [listXor_nil]
                | cons v vs ihv =>
                  rw [List.map_cons, listXor_cons, ihv (List.nodup_cons.mp hnd_us).2]
                  have hv_no_out : ¬∃ b' ∈ bs, outBot b' = Rw v b := fun ⟨b', _, h⟩ => by
                    have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this
                    dsimp only [Rw] at this; omega
                  have hv_neU : Rw v b ≠ U u := fun h => by
                    have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this
                    dsimp only [Rw] at this; omega
                  simp only [hv_no_out, ↓reduceDIte, eUR, hv_neU, ↓reduceIte]
                  by_cases huv : u = v
                  · subst huv
                    have hu_not_vs : u ∉ vs := (List.nodup_cons.mp hnd_us).1
                    have hexR : ∃ b' : Fin q, Rw u b' = Rw u b := ⟨b, rfl⟩
                    have hchR : Classical.choose hexR = b :=
                      (hRw_inj u _ u b (Classical.choose_spec hexR)).2
                    simp [hexR, hchR, hu_not_vs]
                  · have hnoR' : ¬∃ b' : Fin q, Rw u b' = Rw v b := fun ⟨b', hb'⟩ =>
                      huv (hRw_inj u b' v b hb').1
                    simp [hnoR', huv]
              simpa [Rcol] using hxor (List.finRange (2 ^ s)) (List.nodup_finRange _)
            · rw [Function.update_of_ne hwb]
              have hiff : (∃ b' ∈ bs, outBot b' = w) ↔ (∃ b' ∈ bs ++ [b], outBot b' = w) := by
                constructor
                · rintro ⟨b', hb', h⟩; exact ⟨b', List.mem_append_left _ hb', h⟩
                · rintro ⟨b', hb', h⟩
                  rcases List.mem_append.mp hb' with h1 | h2
                  · exact ⟨b', h1, h⟩
                  · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwb
              by_cases h1 : ∃ b' ∈ bs, outBot b' = w
              · have h2 := hiff.mp h1
                simp only [h1, h2, ↓reduceDIte]
                congr 1; exact outBot.injective
                  ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
              · have h2 : ¬∃ b' ∈ bs ++ [b], outBot b' = w := fun h => h1 (hiff.mpr h)
                simp only [h1, h2, ↓reduceDIte]
        rw [hgen (List.finRange q) (List.nodup_finRange _)]
        congr 1; funext w
        by_cases hwb : ∃ b : Fin q, outBot b = w
        · obtain ⟨b, rfl⟩ := hwb
          have h1 : ∃ b' ∈ List.finRange q, outBot b' = outBot b := ⟨b, by simp, rfl⟩
          have h2 : ∃ b' : Fin q, outBot b' = outBot b := ⟨b, rfl⟩
          have hneU : outBot b ≠ U u := fun h => by
            have := congrArg Fin.val h; rw [blockEmb_val_qsp, blockEmb_val_qsp] at this; omega
          have hnoR : ¬∃ b' : Fin q, Rw u b' = outBot b := fun ⟨b', hb'⟩ => by
            have := congrArg Fin.val hb'; rw [blockEmb_val_qsp] at this
            dsimp only [Rw] at this; omega
          simp only [h1, ↓reduceDIte, eUR_O, hneU, ↓reduceIte, hnoR, h2]
          congr 1; exact outBot.injective
            ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).symm)
        · have h1 : ¬∃ b' ∈ List.finRange q, outBot b' = w := fun ⟨b', _, h⟩ => hwb ⟨b', h⟩
          simp only [h1, ↓reduceDIte, eUR_O, eUR, hwb]
      have hfanC_cl : ActsClassically fanC (fun x w =>
          if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Cw u' b = w then
            x w ^^ x (outBot (Classical.choose (Classical.choose_spec h)))
          else x w) := by
        rw [actsClassically_iff]; intro x
        have hgen : ∀ (bs : List (Fin q)), bs.Nodup →
            Circuit.eval (bs.map fun b => fanoutCircuit (outBot b) (Ccol b) (hCcol_nd b)).flatten
              (ket x) =
              ket (fun w =>
                if h : ∃ b ∈ bs, ∃ u' : Fin (2 ^ s), Cw u' b = w then
                  x w ^^ x (outBot (Classical.choose h))
                else x w) := by
          intro bs hnd_bs
          induction bs using List.reverseRecOn with
          | nil => simp
          | append_singleton bs b ih =>
            have hnd' := (List.nodup_append.mp hnd_bs).1
            have hb_not : b ∉ bs := fun hm =>
              (List.nodup_append.mp hnd_bs).2.2 b hm b (by simp) rfl
            rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
              Circuit.eval_append, ih hnd',
              actsClassically_apply
                (actsClassically_fanoutCircuit (outBot b) (Ccol b) (hCcol_nd b))]
            congr 1; funext w
            have hno_ob : ¬∃ b' ∈ bs, ∃ u' : Fin (2 ^ s), Cw u' b' = outBot b :=
              fun ⟨b', _, u', h⟩ => by
                have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this
                dsimp only [Cw] at this; omega
            by_cases hwC : w ∈ Ccol b
            · obtain ⟨u', _, rfl⟩ := List.mem_map.mp hwC
              have hno_bs : ¬∃ b' ∈ bs, ∃ u'' : Fin (2 ^ s), Cw u'' b' = Cw u' b :=
                fun ⟨b', hb', u'', h⟩ => hb_not ((hCw_inj u'' b' u' b h).2 ▸ hb')
              have hex_all : ∃ b' ∈ bs ++ [b], ∃ u'' : Fin (2 ^ s), Cw u'' b' = Cw u' b :=
                ⟨b, by simp, u', rfl⟩
              have hch : Classical.choose hex_all = b := by
                obtain ⟨_, u'', h⟩ := Classical.choose_spec hex_all
                exact (hCw_inj u'' _ u' b h).2
              simp only [hwC, ↓reduceIte, hno_bs, hno_ob, ↓reduceDIte, hex_all, hch]
            · simp only [hwC, ↓reduceIte]
              have hiff : (∃ b' ∈ bs, ∃ u' : Fin (2 ^ s), Cw u' b' = w) ↔
                  (∃ b' ∈ bs ++ [b], ∃ u' : Fin (2 ^ s), Cw u' b' = w) := by
                constructor
                · rintro ⟨b', hb', u', h⟩; exact ⟨b', List.mem_append_left _ hb', u', h⟩
                · rintro ⟨b', hb', u', h⟩
                  rcases List.mem_append.mp hb' with h1 | h2
                  · exact ⟨b', h1, u', h⟩
                  · rw [List.mem_singleton] at h2; subst h2
                    exact absurd (List.mem_map.mpr ⟨u', by simp, h⟩) hwC
              by_cases h1 : ∃ b' ∈ bs, ∃ u' : Fin (2 ^ s), Cw u' b' = w
              · have h2 := hiff.mp h1
                simp only [h1, h2, ↓reduceDIte]
                obtain ⟨_, u1, hu1⟩ := Classical.choose_spec h1
                obtain ⟨_, u2, hu2⟩ := Classical.choose_spec h2
                rw [(hCw_inj u1 _ u2 _ (hu1.trans hu2.symm)).2]
              · have h2 : ¬∃ b' ∈ bs ++ [b], ∃ u' : Fin (2 ^ s), Cw u' b' = w :=
                  fun h => h1 (hiff.mpr h)
                simp only [h1, h2, ↓reduceDIte]
        rw [hgen (List.finRange q) (List.nodup_finRange _)]
        congr 1; funext w
        by_cases h1 : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Cw u' b = w
        · obtain ⟨u', b, rfl⟩ := h1
          have ha : ∃ b' ∈ List.finRange q, ∃ u'' : Fin (2 ^ s), Cw u'' b' = Cw u' b :=
            ⟨b, by simp, u', rfl⟩
          have hb : ∃ u'' : Fin (2 ^ s), ∃ b' : Fin q, Cw u'' b' = Cw u' b := ⟨u', b, rfl⟩
          simp only [ha, hb, ↓reduceDIte]
          have hch1 : Classical.choose ha = b := by
            obtain ⟨_, u'', h⟩ := Classical.choose_spec ha; exact (hCw_inj u'' _ u' b h).2
          have hch2 : Classical.choose (Classical.choose_spec hb) = b :=
            (hCw_inj _ _ u' b (Classical.choose_spec (Classical.choose_spec hb))).2
          rw [hch1, hch2]
        · have ha : ¬∃ b' ∈ List.finRange q, ∃ u'' : Fin (2 ^ s), Cw u'' b' = w :=
            fun ⟨b', _, u'', h⟩ => h1 ⟨u'', b', h⟩
          simp only [ha, h1, ↓reduceDIte]
      have hfanV_cl : ActsClassically fanV (fun x w =>
          if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Vw u' b = w then
            x w ^^ x (U (Classical.choose h))
          else x w) := by
        rw [actsClassically_iff]; intro x
        have hgen : ∀ (us : List (Fin (2 ^ s))), us.Nodup →
            Circuit.eval (us.map fun u' => fanoutCircuit (U u') (Vrow u') (hVrow_nd u')).flatten
              (ket x) =
              ket (fun w =>
                if h : ∃ u' ∈ us, ∃ b : Fin q, Vw u' b = w then
                  x w ^^ x (U (Classical.choose h))
                else x w) := by
          intro us hnd_us
          induction us using List.reverseRecOn with
          | nil => simp
          | append_singleton us v ih =>
            have hnd' := (List.nodup_append.mp hnd_us).1
            have hv_not : v ∉ us := fun hm =>
              (List.nodup_append.mp hnd_us).2.2 v hm v (by simp) rfl
            rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
              Circuit.eval_append, ih hnd',
              actsClassically_apply (actsClassically_fanoutCircuit (U v) (Vrow v) (hVrow_nd v))]
            congr 1; funext w
            have hno_Uv : ¬∃ u' ∈ us, ∃ b : Fin q, Vw u' b = U v := fun ⟨u', _, b, h⟩ => by
              have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this
              dsimp only [Vw] at this; omega
            by_cases hwV : w ∈ Vrow v
            · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hwV
              have hno_us : ¬∃ u' ∈ us, ∃ b' : Fin q, Vw u' b' = Vw v b :=
                fun ⟨u', hu', b', h⟩ => hv_not ((hVw_inj u' b' v b h).1 ▸ hu')
              have hex_all : ∃ u' ∈ us ++ [v], ∃ b' : Fin q, Vw u' b' = Vw v b :=
                ⟨v, by simp, b, rfl⟩
              have hch : Classical.choose hex_all = v := by
                obtain ⟨_, b', h⟩ := Classical.choose_spec hex_all
                exact (hVw_inj _ b' v b h).1
              simp only [hwV, ↓reduceIte, hno_us, hno_Uv, ↓reduceDIte, hex_all, hch]
            · simp only [hwV, ↓reduceIte]
              have hiff : (∃ u' ∈ us, ∃ b : Fin q, Vw u' b = w) ↔
                  (∃ u' ∈ us ++ [v], ∃ b : Fin q, Vw u' b = w) := by
                constructor
                · rintro ⟨u', hu', b, h⟩; exact ⟨u', List.mem_append_left _ hu', b, h⟩
                · rintro ⟨u', hu', b, h⟩
                  rcases List.mem_append.mp hu' with h1 | h2
                  · exact ⟨u', h1, b, h⟩
                  · rw [List.mem_singleton] at h2; subst h2
                    exact absurd (List.mem_map.mpr ⟨b, by simp, h⟩) hwV
              by_cases h1 : ∃ u' ∈ us, ∃ b : Fin q, Vw u' b = w
              · have h2 := hiff.mp h1
                simp only [h1, h2, ↓reduceDIte]
                obtain ⟨_, b1, hb1⟩ := Classical.choose_spec h1
                obtain ⟨_, b2, hb2⟩ := Classical.choose_spec h2
                rw [(hVw_inj _ b1 _ b2 (hb1.trans hb2.symm)).1]
              · have h2 : ¬∃ u' ∈ us ++ [v], ∃ b : Fin q, Vw u' b = w :=
                  fun h => h1 (hiff.mpr h)
                simp only [h1, h2, ↓reduceDIte]
        rw [hgen (List.finRange (2 ^ s)) (List.nodup_finRange _)]
        congr 1; funext w
        by_cases h1 : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Vw u' b = w
        · obtain ⟨u', b, rfl⟩ := h1
          have ha : ∃ u'' ∈ List.finRange (2 ^ s), ∃ b' : Fin q, Vw u'' b' = Vw u' b :=
            ⟨u', by simp, b, rfl⟩
          have hb : ∃ u'' : Fin (2 ^ s), ∃ b' : Fin q, Vw u'' b' = Vw u' b := ⟨u', b, rfl⟩
          simp only [ha, hb, ↓reduceDIte]
          have hch1 : Classical.choose ha = u' := by
            obtain ⟨_, b', h⟩ := Classical.choose_spec ha; exact (hVw_inj _ b' u' b h).1
          have hch2 : Classical.choose hb = u' := by
            obtain ⟨b', h⟩ := Classical.choose_spec hb; exact (hVw_inj _ b' u' b h).1
          rw [hch1, hch2]
        · have ha : ¬∃ u'' ∈ List.finRange (2 ^ s), ∃ b' : Fin q, Vw u'' b' = w :=
            fun ⟨u'', _, b', h⟩ => h1 ⟨u'', b', h⟩
          simp only [ha, h1, ↓reduceDIte]
      have hccx_cl : ActsClassically ccxLayer (fun x w =>
          if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Rw u' b = w then
            let u' := Classical.choose h
            let b := Classical.choose (Classical.choose_spec h)
            x w ^^ (x (Vw u' b) && x (Cw u' b))
          else x w) := by
        rw [actsClassically_iff]; intro x
        have hgen : ∀ (ps : List (Fin (2 ^ s) × Fin q)), ps.Nodup →
            Circuit.eval (ps.map fun p =>
                ccxCircuit (Vw p.1 p.2) (Cw p.1 p.2) (Rw p.1 p.2) (hccx_nd p.1 p.2)).flatten
              (ket x) =
              ket (fun w =>
                if h : ∃ p ∈ ps, Rw p.1 p.2 = w then
                  x w ^^ (x (Vw (Classical.choose h).1 (Classical.choose h).2) &&
                    x (Cw (Classical.choose h).1 (Classical.choose h).2))
                else x w) := by
          intro ps hnd_ps
          induction ps using List.reverseRecOn with
          | nil => simp
          | append_singleton ps p ih =>
            have hnd' := (List.nodup_append.mp hnd_ps).1
            have hp_not : p ∉ ps := fun hm =>
              (List.nodup_append.mp hnd_ps).2.2 p hm p (by simp) rfl
            rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
              Circuit.eval_append, ih hnd',
              actsClassically_apply (actsClassically_ccxCircuit _ _ _ _)]
            congr 1; funext w
            have hnoV : ¬∃ p' ∈ ps, Rw p'.1 p'.2 = Vw p.1 p.2 := fun ⟨p', _, h⟩ => by
              have hlt1 : p'.1.val * q + p'.2.val < 2 ^ s * q := by
                have hlt : (p'.1.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q p'.1.isLt
                rw [Nat.add_mul, one_mul] at hlt; omega
              have := congrArg Fin.val h; dsimp only [Rw, Vw] at this; omega
            have hnoC : ¬∃ p' ∈ ps, Rw p'.1 p'.2 = Cw p.1 p.2 := fun ⟨p', _, h⟩ => by
              have hlt1 : p'.1.val * q + p'.2.val < 2 ^ s * q := by
                have hlt : (p'.1.val + 1) * q ≤ 2 ^ s * q := Nat.mul_le_mul_right q p'.1.isLt
                rw [Nat.add_mul, one_mul] at hlt; omega
              have := congrArg Fin.val h; dsimp only [Rw, Cw] at this; omega
            by_cases hwp : w = Rw p.1 p.2
            · subst hwp
              have hno_ps : ¬∃ p' ∈ ps, Rw p'.1 p'.2 = Rw p.1 p.2 := fun ⟨p', hp', h⟩ => by
                have := hRw_inj p'.1 p'.2 p.1 p.2 h
                exact hp_not (Prod.ext this.1 this.2 ▸ hp')
              have hex_all : ∃ p' ∈ ps ++ [p], Rw p'.1 p'.2 = Rw p.1 p.2 := ⟨p, by simp, rfl⟩
              have hch : Classical.choose hex_all = p := by
                have := hRw_inj _ _ p.1 p.2 (Classical.choose_spec hex_all).2
                exact Prod.ext this.1 this.2
              simp only [Function.update_self, hno_ps, hnoV, hnoC, ↓reduceDIte, hex_all, hch]
            · rw [Function.update_of_ne hwp]
              have hiff : (∃ p' ∈ ps, Rw p'.1 p'.2 = w) ↔
                  (∃ p' ∈ ps ++ [p], Rw p'.1 p'.2 = w) := by
                constructor
                · rintro ⟨p', hp', h⟩; exact ⟨p', List.mem_append_left _ hp', h⟩
                · rintro ⟨p', hp', h⟩
                  rcases List.mem_append.mp hp' with h1 | h2
                  · exact ⟨p', h1, h⟩
                  · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwp
              by_cases h1 : ∃ p' ∈ ps, Rw p'.1 p'.2 = w
              · have h2 := hiff.mp h1
                simp only [h1, h2, ↓reduceDIte]
                have heq : Classical.choose h1 = Classical.choose h2 := by
                  have := hRw_inj _ _ _ _
                    ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
                  exact Prod.ext this.1 this.2
                rw [heq]
              · have h2 : ¬∃ p' ∈ ps ++ [p], Rw p'.1 p'.2 = w := fun h => h1 (hiff.mpr h)
                simp only [h1, h2, ↓reduceDIte]
        rw [hgen pairs hpairs_nd]
        congr 1; funext w
        by_cases h1 : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Rw u' b = w
        · obtain ⟨u', b, rfl⟩ := h1
          have ha : ∃ p ∈ pairs, Rw p.1 p.2 = Rw u' b :=
            ⟨(u', b), List.mem_flatMap.mpr ⟨u', by simp, List.mem_map.mpr ⟨b, by simp, rfl⟩⟩, rfl⟩
          have hb : ∃ u'' : Fin (2 ^ s), ∃ b' : Fin q, Rw u'' b' = Rw u' b := ⟨u', b, rfl⟩
          simp only [ha, hb, ↓reduceDIte]
          have hch1 : Classical.choose ha = (u', b) := by
            have := hRw_inj _ _ u' b (Classical.choose_spec ha).2
            exact Prod.ext this.1 this.2
          have hch2 := hRw_inj _ _ u' b (Classical.choose_spec (Classical.choose_spec hb))
          have h1p : (Classical.choose ha).1 = u' := congrArg Prod.fst hch1
          have h2p : (Classical.choose ha).2 = b := congrArg Prod.snd hch1
          have h1b : Classical.choose hb = u' := hch2.1
          have h2b : Classical.choose (Classical.choose_spec hb) = b := hch2.2
          rw [h1p, h2p, h2b, h1b]
        · have ha : ¬∃ p ∈ pairs, Rw p.1 p.2 = w := fun ⟨p, _, h⟩ => h1 ⟨p.1, p.2, h⟩
          simp only [ha, h1, ↓reduceDIte]
      have hfanC_inv : Function.Involutive (fun x w =>
          if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Cw u' b = w then
            x w ^^ x (outBot (Classical.choose (Classical.choose_spec h)))
          else x w) := fun x => by
        funext w
        by_cases h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Cw u' b = w
        · have hno : ∀ b : Fin q, ¬∃ u' : Fin (2 ^ s), ∃ b' : Fin q, Cw u' b' = outBot b :=
            fun b ⟨u', b', heq⟩ => by
              have := congrArg Fin.val heq; rw [blockEmb_val_qsp] at this
              dsimp only [Cw] at this; omega
          simp [h, hno]
        · simp [h]
      have hfanV_inv : Function.Involutive (fun x w =>
          if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Vw u' b = w then
            x w ^^ x (U (Classical.choose h))
          else x w) := fun x => by
        funext w
        by_cases h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Vw u' b = w
        · have hno : ∀ u' : Fin (2 ^ s), ¬∃ u'' : Fin (2 ^ s), ∃ b' : Fin q, Vw u'' b' = U u' :=
            fun u' ⟨u'', b', heq⟩ => by
              have := congrArg Fin.val heq; rw [blockEmb_val_qsp] at this
              dsimp only [Vw] at this; omega
          simp [h, hno]
        · simp [h]
      have hfanC_dag := actsClassically_dagger_of_involutive hfanC_cl hfanC_inv
      have hfanV_dag := actsClassically_dagger_of_involutive hfanV_cl hfanV_inv
      dsimp only [step3b]
      rw [h3a_eq, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
        Circuit.eval_append, actsClassically_apply hfanC_cl, actsClassically_apply hfanV_cl,
        actsClassically_apply hccx_cl, actsClassically_apply hfanV_dag,
        actsClassically_apply hfanC_dag]
      congr 1; funext w
      have hno_C_U : ∀ u', ¬∃ u'' b', Cw u'' b' = U u' := fun u' ⟨u'', b', h⟩ => by
        have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this; dsimp only [Cw] at this; omega
      have hno_V_U : ∀ u', ¬∃ u'' b', Vw u'' b' = U u' := fun u' ⟨u'', b', h⟩ => by
        have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this; dsimp only [Vw] at this; omega
      have hno_R_U : ∀ u', ¬∃ u'' b', Rw u'' b' = U u' := fun u' ⟨u'', b', h⟩ => by
        have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this; dsimp only [Rw] at this; omega
      have hno_C_O : ∀ b, ¬∃ u'' b', Cw u'' b' = outBot b := fun b ⟨u'', b', h⟩ => by
        have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this; dsimp only [Cw] at this; omega
      have hno_V_O : ∀ b, ¬∃ u'' b', Vw u'' b' = outBot b := fun b ⟨u'', b', h⟩ => by
        have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this; dsimp only [Vw] at this; omega
      have hno_R_O : ∀ b, ¬∃ u'' b', Rw u'' b' = outBot b := fun b ⟨u'', b', h⟩ => by
        have := congrArg Fin.val h; rw [blockEmb_val_qsp] at this; dsimp only [Rw] at this; omega
      have hno_C_R : ∀ u' b, ¬∃ u'' b', Cw u'' b' = Rw u' b := fun u' b ⟨u'', b', h⟩ => by
        have hlt := fin_mul_add_lt u' b
        have := congrArg Fin.val h; dsimp only [Cw, Rw] at this; omega
      have hno_V_R : ∀ u' b, ¬∃ u'' b', Vw u'' b' = Rw u' b := fun u' b ⟨u'', b', h⟩ => by
        have hlt := fin_mul_add_lt u' b
        have := congrArg Fin.val h; dsimp only [Vw, Rw] at this; omega
      have hno_R_C : ∀ u' b, ¬∃ u'' b', Rw u'' b' = Cw u' b := fun u' b ⟨u'', b', h⟩ => by
        have hlt := fin_mul_add_lt u'' b'
        have := congrArg Fin.val h; dsimp only [Cw, Rw] at this; omega
      have hno_V_C : ∀ u' b, ¬∃ u'' b', Vw u'' b' = Cw u' b := fun u' b ⟨u'', b', h⟩ => by
        have hlt := fin_mul_add_lt u' b
        have := congrArg Fin.val h; dsimp only [Vw, Cw] at this; omega
      have hno_R_V : ∀ u' b, ¬∃ u'' b', Rw u'' b' = Vw u' b := fun u' b ⟨u'', b', h⟩ => by
        have hlt := fin_mul_add_lt u'' b'
        have := congrArg Fin.val h; dsimp only [Vw, Rw] at this; omega
      have hno_C_V : ∀ u' b, ¬∃ u'' b', Cw u'' b' = Vw u' b := fun u' b ⟨u'', b', h⟩ => by
        have hlt := fin_mul_add_lt u'' b'
        have := congrArg Fin.val h; dsimp only [Vw, Cw] at this; omega
      let x1 : Fin N → Bool := fun w =>
        if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Cw u' b = w then
          eUR_O w ^^ eUR_O (outBot (Classical.choose (Classical.choose_spec h)))
        else eUR_O w
      let x2 : Fin N → Bool := fun w =>
        if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Vw u' b = w then
          x1 w ^^ x1 (U (Classical.choose h))
        else x1 w
      let x3 : Fin N → Bool := fun w =>
        if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Rw u' b = w then
          let u' := Classical.choose h
          let b := Classical.choose (Classical.choose_spec h)
          x2 w ^^ (x2 (Vw u' b) && x2 (Cw u' b))
        else x2 w
      let x4 : Fin N → Bool := fun w =>
        if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Vw u' b = w then
          x3 w ^^ x3 (U (Classical.choose h))
        else x3 w
      let x5 : Fin N → Bool := fun w =>
        if h : ∃ u' : Fin (2 ^ s), ∃ b : Fin q, Cw u' b = w then
          x4 w ^^ x4 (outBot (Classical.choose (Classical.choose_spec h)))
        else x4 w
      change x5 w = eUOut u y w
      have heUR_O_U : ∀ u', eUR_O (U u') = decide (u' = u) := fun u' => by
        have hnoR : ¬∃ b', Rw u b' = U u' := fun ⟨b', h⟩ => hno_R_U u' ⟨u, b', h⟩
        have hnoO : ¬∃ b', outBot b' = U u' := fun ⟨b', h⟩ => by
          have := congrArg Fin.val h; rw [blockEmb_val_qsp, blockEmb_val_qsp] at this; omega
        by_cases h : u' = u
        · subst h; simp [eUR_O]
        · have hne : U u' ≠ U u := fun heq => h (U.injective heq)
          simp [eUR_O, hne, hnoR, hnoO, h]
      have heUR_O_O : ∀ b, eUR_O (outBot b) = y b := fun b => by
        have hneU : outBot b ≠ U u := fun h => by
          have := congrArg Fin.val h; rw [blockEmb_val_qsp, blockEmb_val_qsp] at this; omega
        have hnoR : ¬∃ b', Rw u b' = outBot b := fun ⟨b', h⟩ => hno_R_O b ⟨u, b', h⟩
        have hexO : ∃ b', outBot b' = outBot b := ⟨b, rfl⟩
        have hchO : Classical.choose hexO = b := outBot.injective (Classical.choose_spec hexO)
        simp only [eUR_O, hneU, ↓reduceIte, hnoR, ↓reduceDIte, hexO, hchO]
      have heUR_O_C : ∀ u' b, eUR_O (Cw u' b) = false := fun u' b => by
        have hneU : Cw u' b ≠ U u := fun h => hno_C_U u ⟨u', b, h⟩
        have hnoR : ¬∃ b', Rw u b' = Cw u' b := fun ⟨b', h⟩ => hno_R_C u' b ⟨u, b', h⟩
        have hnoO : ¬∃ b', outBot b' = Cw u' b := fun ⟨b', h⟩ => hno_C_O b' ⟨u', b, h.symm⟩
        simp [eUR_O, hneU, hnoR, hnoO]
      have heUR_O_V : ∀ u' b, eUR_O (Vw u' b) = false := fun u' b => by
        have hneU : Vw u' b ≠ U u := fun h => hno_V_U u ⟨u', b, h⟩
        have hnoR : ¬∃ b', Rw u b' = Vw u' b := fun ⟨b', h⟩ => hno_R_V u' b ⟨u, b', h⟩
        have hnoO : ¬∃ b', outBot b' = Vw u' b := fun ⟨b', h⟩ => hno_V_O b' ⟨u', b, h.symm⟩
        simp [eUR_O, hneU, hnoR, hnoO]
      have heUR_O_R : ∀ u' b, eUR_O (Rw u' b) = (decide (u' = u) && y b) := fun u' b => by
        have hneU : Rw u' b ≠ U u := fun h => hno_R_U u ⟨u', b, h⟩
        have hnoO : ¬∃ b', outBot b' = Rw u' b := fun ⟨b', h⟩ => hno_R_O b' ⟨u', b, h.symm⟩
        by_cases hu' : u' = u
        · rw [hu']
          have hneU' : Rw u b ≠ U u := fun h => hno_R_U u ⟨u, b, h⟩
          have hexR : ∃ b', Rw u b' = Rw u b := ⟨b, rfl⟩
          have hchR : Classical.choose hexR = b := (hRw_inj u _ u b (Classical.choose_spec hexR)).2
          simp only [eUR_O, hneU', ↓reduceIte, hexR, ↓reduceDIte, hchR, decide_true, Bool.true_and]
        · have hnoR : ¬∃ b', Rw u b' = Rw u' b := fun ⟨b', h⟩ =>
            hu' (hRw_inj u b' u' b h).1.symm
          simp [eUR_O, hneU, hnoR, hnoO, hu']
      have hx1_C : ∀ u' b, x1 (Cw u' b) = y b := fun u' b => by
        have hex : ∃ u'' b', Cw u'' b' = Cw u' b := ⟨u', b, rfl⟩
        have hch : Classical.choose (Classical.choose_spec hex) = b :=
          (hCw_inj _ _ u' b (Classical.choose_spec (Classical.choose_spec hex))).2
        dsimp only [x1]; simp only [hex, ↓reduceDIte, hch, heUR_O_C, heUR_O_O, Bool.false_xor]
      have hx1_V : ∀ u' b, x1 (Vw u' b) = false := fun u' b => by
        dsimp only [x1]; simp [hno_C_V, heUR_O_V]
      have hx1_U : ∀ u', x1 (U u') = decide (u' = u) := fun u' => by
        dsimp only [x1]; simp [hno_C_U, heUR_O_U]
      have hx1_O : ∀ b, x1 (outBot b) = y b := fun b => by
        dsimp only [x1]; simp [hno_C_O, heUR_O_O]
      have hx1_R : ∀ u' b, x1 (Rw u' b) = (decide (u' = u) && y b) := fun u' b => by
        dsimp only [x1]; simp [hno_C_R, heUR_O_R]
      have hx2_V : ∀ u' b, x2 (Vw u' b) = decide (u' = u) := fun u' b => by
        have hex : ∃ u'' b', Vw u'' b' = Vw u' b := ⟨u', b, rfl⟩
        have hch : Classical.choose hex = u' := by
          obtain ⟨b', hb'⟩ := Classical.choose_spec hex; exact (hVw_inj _ b' u' b hb').1
        dsimp only [x2]; simp only [hex, ↓reduceDIte, hch, hx1_V, hx1_U, Bool.false_xor]
      have hx2_C : ∀ u' b, x2 (Cw u' b) = y b := fun u' b => by
        dsimp only [x2]; simp [hno_V_C, hx1_C]
      have hx2_U : ∀ u', x2 (U u') = decide (u' = u) := fun u' => by
        dsimp only [x2]; simp [hno_V_U, hx1_U]
      have hx2_O : ∀ b, x2 (outBot b) = y b := fun b => by
        dsimp only [x2]; simp [hno_V_O, hx1_O]
      have hx2_R : ∀ u' b, x2 (Rw u' b) = (decide (u' = u) && y b) := fun u' b => by
        dsimp only [x2]; simp [hno_V_R, hx1_R]
      have hx3_R : ∀ u' b, x3 (Rw u' b) = false := fun u' b => by
        have hex : ∃ u'' b', Rw u'' b' = Rw u' b := ⟨u', b, rfl⟩
        have hch := hRw_inj _ _ u' b (Classical.choose_spec (Classical.choose_spec hex))
        have h1 : Classical.choose hex = u' := hch.1
        have h2 : Classical.choose (Classical.choose_spec hex) = b := hch.2
        dsimp only [x3]; simp only [hex, ↓reduceDIte]; rw [h2, h1, hx2_R, hx2_V, hx2_C]; simp
      have hx3_V : ∀ u' b, x3 (Vw u' b) = decide (u' = u) := fun u' b => by
        dsimp only [x3]; simp [hno_R_V, hx2_V]
      have hx3_C : ∀ u' b, x3 (Cw u' b) = y b := fun u' b => by
        dsimp only [x3]; simp [hno_R_C, hx2_C]
      have hx3_U : ∀ u', x3 (U u') = decide (u' = u) := fun u' => by
        dsimp only [x3]; simp [hno_R_U, hx2_U]
      have hx3_O : ∀ b, x3 (outBot b) = y b := fun b => by
        dsimp only [x3]; simp [hno_R_O, hx2_O]
      have hx4_V : ∀ u' b, x4 (Vw u' b) = false := fun u' b => by
        have hex : ∃ u'' b', Vw u'' b' = Vw u' b := ⟨u', b, rfl⟩
        have hch : Classical.choose hex = u' := by
          obtain ⟨b', hb'⟩ := Classical.choose_spec hex; exact (hVw_inj _ b' u' b hb').1
        dsimp only [x4]; simp only [hex, ↓reduceDIte, hch, hx3_V, hx3_U, Bool.xor_self]
      have hx4_C : ∀ u' b, x4 (Cw u' b) = y b := fun u' b => by
        dsimp only [x4]; simp [hno_V_C, hx3_C]
      have hx4_O : ∀ b, x4 (outBot b) = y b := fun b => by
        dsimp only [x4]; simp [hno_V_O, hx3_O]
      by_cases hwC : ∃ u' b, Cw u' b = w
      · obtain ⟨u', b, rfl⟩ := hwC
        have hex : ∃ u'' b', Cw u'' b' = Cw u' b := ⟨u', b, rfl⟩
        have hch : Classical.choose (Classical.choose_spec hex) = b :=
          (hCw_inj _ _ u' b (Classical.choose_spec (Classical.choose_spec hex))).2
        have hneU : Cw u' b ≠ U u := fun h => hno_C_U u ⟨u', b, h⟩
        have hneO : ¬∃ b', outBot b' = Cw u' b := fun ⟨b', h⟩ => hno_C_O b' ⟨u', b, h.symm⟩
        dsimp only [x5]; simp only [hex, ↓reduceDIte, hch, hx4_C, hx4_O, Bool.xor_self,
          eUOut, hneU, ↓reduceIte, hneO]
      · by_cases hwV : ∃ u' b, Vw u' b = w
        · obtain ⟨u', b, rfl⟩ := hwV
          have hneU : Vw u' b ≠ U u := fun h => hno_V_U u ⟨u', b, h⟩
          have hneO : ¬∃ b', outBot b' = Vw u' b := fun ⟨b', h⟩ => hno_V_O b' ⟨u', b, h.symm⟩
          dsimp only [x5]; simp only [hno_C_V, ↓reduceDIte, hx4_V, eUOut, hneU, ↓reduceIte, hneO]
        · by_cases hwR : ∃ u' b, Rw u' b = w
          · obtain ⟨u', b, rfl⟩ := hwR
            have hneU : Rw u' b ≠ U u := fun h => hno_R_U u ⟨u', b, h⟩
            have hneO : ¬∃ b', outBot b' = Rw u' b := fun ⟨b', h⟩ => hno_R_O b' ⟨u', b, h.symm⟩
            dsimp only [x5, x4]
            simp only [hno_C_R, hno_V_R, ↓reduceDIte, hx3_R, eUOut, hneU, ↓reduceIte, hneO]
          · dsimp only [x5, x4, x3, x2, x1]
            simp only [hwC, hwV, hwR, ↓reduceDIte]
            by_cases hwu : w = U u
            · subst hwu; simp [eUR_O, eUOut]
            · have hnoRu : ¬∃ b', Rw u b' = w := fun ⟨b', h⟩ => hwR ⟨u, b', h⟩
              simp [eUR_O, eUOut, hwu, hnoRu]
    simp_rw [heval3]
    have heval4 : ∀ u y, Circuit.eval step4 (ket (eUOut u y)) =
        ket (padZeros (m := m) (joinBits u y)) := fun u y => by
      dsimp only [step4]
      rw [eval_unaryToBinaryOn U outTop A hUT hUA hTA (eUOut u y) u.val u.isLt]
      · congr 1; funext w
        by_cases hw_top : w.val < s
        · have hex : ∃ i : Fin s, outTop i = w :=
            ⟨⟨w.val, hw_top⟩, Fin.ext (by rw [blockEmb_val_qsp]; simp)⟩
          have hch : Classical.choose hex = ⟨w.val, hw_top⟩ := Fin.ext (by
            have := congrArg Fin.val (Classical.choose_spec hex)
            rw [blockEmb_val_qsp] at this; simpa using this)
          simp only [hex, ↓reduceDIte, hch, padZeros_lt _ (by omega : w.val < ℓ), joinBits, hw_top]
        · have hno_top : ¬∃ i : Fin s, outTop i = w := fun ⟨i, hi⟩ => by
            have := congrArg Fin.val hi; rw [blockEmb_val_qsp] at this; omega
          simp only [hno_top, ↓reduceDIte]
          by_cases hw_bot : w.val < ℓ
          · have hno_U : ¬∃ k : Fin (2 ^ s), U k = w := fun ⟨k, hk⟩ => by
              have := congrArg Fin.val hk; rw [blockEmb_val_qsp] at this; omega
            have hneU : w ≠ U u := fun h => hno_U ⟨u, h.symm⟩
            have hex_b : ∃ b : Fin q, outBot b = w :=
              ⟨⟨w.val - s, by omega⟩, Fin.ext (by rw [blockEmb_val_qsp]; dsimp; omega)⟩
            have hch_b : Classical.choose hex_b = ⟨w.val - s, by omega⟩ := Fin.ext (by
              have := congrArg Fin.val (Classical.choose_spec hex_b)
              rw [blockEmb_val_qsp] at this; dsimp at this ⊢; omega)
            simp only [hno_U, ↓reduceIte, eUOut, hneU, hex_b, ↓reduceDIte, hch_b,
              padZeros_lt _ hw_bot, joinBits, hw_top]
          · rw [padZeros_ge _ (by omega : ℓ ≤ w.val)]
            by_cases hw_U : ∃ k : Fin (2 ^ s), U k = w
            · simp [hw_U]
            · have hneU : w ≠ U u := fun h => hw_U ⟨u, h.symm⟩
              have hno_b : ¬∃ b : Fin q, outBot b = w := fun ⟨b, hb⟩ => by
                have := congrArg Fin.val hb; rw [blockEmb_val_qsp] at this; omega
              simp [hw_U, eUOut, hneU, hno_b]
      · intro k
        have hno_b : ¬∃ b : Fin q, outBot b = U k := fun ⟨b, hb⟩ => by
          have := congrArg Fin.val hb; rw [blockEmb_val_qsp, blockEmb_val_qsp] at this; omega
        dsimp only [eUOut]
        by_cases hku : k = u
        · subst hku; simp
        · have hne : U k ≠ U u := fun h => hku (U.injective h)
          have hval : k.val ≠ u.val := fun h => hku (Fin.ext h)
          simp [hne, hno_b, hval]
      · intro i
        have hneU : outTop i ≠ U u := (hUT u i).symm
        have hno_b : ¬∃ b : Fin q, outBot b = outTop i := fun ⟨b, hb⟩ => by
          have := congrArg Fin.val hb; rw [blockEmb_val_qsp, blockEmb_val_qsp] at this; omega
        simp [eUOut, hneU, hno_b]
      · intro k
        have hneU : A k ≠ U u := (hUA u k).symm
        have hno_b : ¬∃ b : Fin q, outBot b = A k := fun ⟨b, hb⟩ => by
          have := congrArg Fin.val hb; rw [blockEmb_val_qsp, blockEmb_val_qsp] at this; omega
        simp [eUOut, hneU, hno_b]
    simp_rw [heval4]
    have hcoeff : ∀ u y, (β u : ℂ) * cBranch u y = α (joinBits u y) := fun u y => by
      by_cases h0 : β u = 0
      · have hsum0 : ∑ y' : Fin q → Bool, ‖α (joinBits u y')‖ ^ 2 = 0 := by
          have hsq : β u ^ 2 = ∑ y' : Fin q → Bool, ‖α (joinBits u y')‖ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [h0] at hsq; linarith
        have hy0 : ‖α (joinBits u y)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 y (Finset.mem_univ y)
        have hα0 : α (joinBits u y) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
        simp [h0, hα0]
      · simp only [cBranch, h0, ↓reduceIte]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0)
    simp_rw [hcoeff]
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp hjoin_equiv (fun z => α z • ket (padZeros (m := m) z))

end Papers.arxiv_2506_16964
