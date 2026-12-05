module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.CircuitBuilder
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth Reduction for Polynomial Arithmetic Circuits (Valiant–Skyum–Berkowitz–Rackoff)

This module formalizes Theorem 1 (`thm:depth-redux`, `main.tex:197–203`, Valiant–Skyum–Berkowitz–
Rackoff [SICOMP 1983, Theorem 2]) of `arXiv:2504.17020`, unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `exists_vsbr_depthProg`: recursive-doubling synthesis on any `HomogDAG` of size `S` and
  maximum formal degree `d`, yielding a `DepthProg` of size `≤ 1 + 6 S³ + 6 S²` and depth
  `O(log S * log d)` with explicit constant tracking (`H.vsbrConsts`).
* `vsbr_depth_reduction_with_consts`: constant-tracked VSBR depth reduction on any
  `Circuit (arithSignature ℚ) m 1`, preserving integrality and explicit magnitude bounds on
  constants (used in `ValueCircuits.lean` to recover `SignConst`-only circuits of Theorems 5 & 7).
* `thm_depth_redux`: Theorem 1 (`thm:depth-redux`), size `O(((c.size + 1) * (d + 1)²)³)` and
  depth `O(log((c.size + 1) * (d + 1)) * log(d + 2))`.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Cslib.Circuits HomogDAG

/-! ### VSBR Recursive Doubling on `HomogDAG` -/

/-- Round-`k` VSBR invariant: `P` computes `val u` for all `fdeg u ≤ 2^k` and `rel u v` for all
`fdeg u < 2 * fdeg v` with `fdeg u - fdeg v ≤ 2^k`, all within depth `D`. -/
private def RoundInv {m : ℕ} (H : HomogDAG m) (P : DepthProg m) (k D : ℕ) : Prop :=
  P.ConstsIn H.vsbrConsts ∧
  P.HasWire 0 1 ∧
  (∀ u : Fin H.size, H.fdeg u ≤ 2 ^ k → P.HasWire (H.val u) D) ∧
  (∀ u v : Fin H.size, H.fdeg u < 2 * H.fdeg v → H.fdeg u - H.fdeg v ≤ 2 ^ k →
    P.HasWire (H.rel u v) D)

/-- Helper: synthesize a sum of triple products `∑ a ∈ L, f a * g a * h a` in depth
`D + 2 + clog₂ (max L.length 1)` using `≤ 3 * L.length` gates. -/
private theorem exists_tripleProdSum {m : ℕ} {α : Type*} (P : DepthProg m) (L : List α)
    (f g h : α → MvPolynomial (Fin m) ℚ) (D : ℕ) {S : Set ℚ}
    (hP : P.ConstsIn S) (h0 : P.HasWire 0 1) (hD1 : 1 ≤ D)
    (hf : ∀ a ∈ L, P.HasWire (f a) D) (hg : ∀ a ∈ L, P.HasWire (g a) D)
    (hh : ∀ a ∈ L, P.HasWire (h a) D) :
    ∃ P' : DepthProg m, P'.size ≤ P.size + 3 * L.length ∧ P.Extends P' ∧ P'.ConstsIn S ∧
      P'.HasWire (L.map fun a => f a * g a * h a).sum (D + 2 + Nat.clog 2 (max L.length 1)) := by
  obtain ⟨P₁, hs₁, he₁, hc₁, hw₁⟩ := DepthProg.exists_batch P L
    (fun a => f a * g a * h a) (D + 2) 2 hP fun Q hPQ hQS a ha => by
      obtain ⟨Q₁, hsQ₁, heQ₁, hcQ₁, hfg⟩ := DepthProg.exists_push_mul Q hQS
        (hPQ _ _ (hf a ha)) (hPQ _ _ (hg a ha))
      obtain ⟨Q₂, hsQ₂, heQ₂, hcQ₂, hfgh⟩ := DepthProg.exists_push_mul Q₁ hcQ₁ hfg
        ((hPQ.trans heQ₁) _ _ (hh a ha))
      refine ⟨Q₂, by omega, heQ₁.trans heQ₂, hcQ₂, hfgh.mono ?_⟩
      omega
  let prodList := L.map fun a => f a * g a * h a
  obtain ⟨P₂, hs₂, he₂, hc₂, hw₂⟩ := DepthProg.exists_balancedSum P₁ prodList (D + 2) hc₁
    ((he₁ _ _ h0).mono (by omega)) (fun p hp => by
      rw [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      exact hw₁ a ha)
  refine ⟨P₂, ?_, he₁.trans he₂, hc₂, ?_⟩
  · have hlen : prodList.length = L.length := List.length_map _
    omega
  · simpa [prodList] using hw₂

private theorem list_filter_finRange_sum {n : ℕ} {β : Type*} [AddCommMonoid β]
    (p : Fin n → Bool) (g : Fin n → β) :
    (((List.finRange n).filter p).map g).sum =
      ∑ w ∈ Finset.univ.filter (fun w => p w = true), g w := by
  rw [Finset.sum_filter, Fin.sum_univ_def]
  induction List.finRange n with
  | nil => simp
  | cons x xs ih =>
    by_cases hpx : p x = true
    · simp [hpx, ih]
    · simp [hpx, ih]

/-- Base round (`k = 0`, `2^0 = 1`): synthesize `0`, all `relConst u v`, all `val u` of degree `1`,
and all `rel u v` with `fdeg u - fdeg v ≤ 1` and `fdeg u < 2 * fdeg v`. -/
private theorem exists_round_zero {m : ℕ} (H : HomogDAG m) :
    let stepD := Nat.clog 2 (max H.size 1) + 4
    ∃ P : DepthProg m,
      P.size ≤ 1 + H.size ^ 2 + 2 * H.size ^ 2 + 3 * H.size ^ 3 ∧
      RoundInv H P 0 (2 * stepD) := by
  classical
  intro stepD
  let S := H.vsbrConsts
  have h0S : (0 : ℚ) ∈ S := Or.inl (Set.mem_insert 0 {1})
  obtain ⟨P₀, hs₀, -, hc₀, hzero₀⟩ :=
    DepthProg.exists_push_const (DepthProg.empty m) 0 (DepthProg.constsIn_empty S) h0S
  have hzero₀' : P₀.HasWire 0 1 := by simpa using hzero₀
  let allPairs : List (Fin H.size × Fin H.size) :=
    (List.finRange H.size).flatMap fun u => (List.finRange H.size).map fun v => (u, v)
  have hallPairs_len : allPairs.length = H.size * H.size := by
    simp [allPairs, List.length_flatMap]
  have hallPairs_mem : ∀ u v : Fin H.size, (u, v) ∈ allPairs := fun u v => by simp [allPairs]
  obtain ⟨P₁, hs₁, he₁, hc₁, hrelC₁⟩ := DepthProg.exists_batch P₀ allPairs
    (fun p => C (H.relConst p.1 p.2)) 1 1 hc₀ fun Q _ hQS p _ => by
      obtain ⟨Q', hsQ, heQ, hcQ, hwQ⟩ := DepthProg.exists_push_const Q (H.relConst p.1 p.2) hQS
        (Or.inr ⟨p, rfl⟩)
      exact ⟨Q', by omega, heQ, hcQ, hwQ⟩
  let deg1Nodes : List (Fin H.size) :=
    (List.finRange H.size).filter fun u => decide (H.fdeg u = 1)
  have hdeg1_len : deg1Nodes.length ≤ H.size := (List.length_filter_le _ _).trans (by simp)
  obtain ⟨P₂, hs₂, he₂, hc₂, hval1⟩ := DepthProg.exists_batch P₁ deg1Nodes H.val stepD
    (2 * H.size) hc₁ fun Q hP₁Q hQS u hu => by
      have hu1 : H.fdeg u = 1 := by
        have := (List.mem_filter.mp hu).2; simpa using this
      let terms : List (Fin H.size) := List.finRange H.size
      let termPoly : Fin H.size → MvPolynomial (Fin m) ℚ := fun v =>
        match H.op v with | .var i => C (H.relConst u v) * X i | _ => 0
      obtain ⟨Q₁, hsQ₁, heQ₁, hcQ₁, hterms⟩ := DepthProg.exists_batch Q terms termPoly 2 1 hQS
        fun R hQR hRS v _ => by
          cases hv : H.op v with
          | var i =>
            have hrc : R.HasWire (C (H.relConst u v)) 1 :=
              (hP₁Q.trans hQR) _ _ (hrelC₁ (u, v) (hallPairs_mem u v))
            obtain ⟨R', hsR', heR', hcR', hmul⟩ :=
              DepthProg.exists_push_mul R hRS hrc (DepthProg.hasWire_input R i)
            exact ⟨R', by omega, heR', hcR', by simpa [termPoly, hv] using hmul.mono (by omega)⟩
          | _ =>
            have h0R : R.HasWire 0 2 :=
              (((he₁.trans hP₁Q).trans hQR) _ _ hzero₀').mono (by omega)
            exact ⟨R, by omega, DepthProg.Extends.refl R, hRS, by simpa [termPoly, hv] using h0R⟩
      obtain ⟨Q₂, hsQ₂, heQ₂, hcQ₂, hsum⟩ := DepthProg.exists_balancedSum Q₁
        (terms.map termPoly) 2 hcQ₁ ((((he₁.trans hP₁Q).trans heQ₁) _ _ hzero₀').mono (by omega))
        fun p hp => by
          rw [List.mem_map] at hp; obtain ⟨v, hv, rfl⟩ := hp; exact hterms v hv
      have hval_eq : (terms.map termPoly).sum = H.val u := by
        rw [H.val_eq_sum_var_of_fdeg_one u hu1, Fin.sum_univ_def]; rfl
      rw [hval_eq] at hsum
      refine ⟨Q₂, ?_, heQ₁.trans heQ₂, hcQ₂, hsum.mono ?_⟩
      · have : terms.length = H.size := List.length_finRange
        have : (terms.map termPoly).length = H.size := by simp [terms]
        omega
      · have : (terms.map termPoly).length = H.size := by simp [terms]
        rw [this]; dsimp only [stepD]; omega
  let diff1Pairs : List (Fin H.size × Fin H.size) :=
    allPairs.filter fun p => decide (H.fdeg p.1 = H.fdeg p.2 + 1 ∧ H.fdeg p.1 < 2 * H.fdeg p.2)
  have hdiff1_len : diff1Pairs.length ≤ H.size * H.size :=
    (List.length_filter_le _ _).trans (le_of_eq hallPairs_len)
  obtain ⟨P₃, hs₃, he₃, hc₃, hrel1⟩ := DepthProg.exists_batch P₂ diff1Pairs
    (fun p => H.rel p.1 p.2) (2 * stepD) (3 * H.size) hc₂ fun Q hP₂Q hQS p hp => by
      obtain ⟨u, v⟩ := p
      have hp' := (List.mem_filter.mp hp).2
      simp only [decide_eq_true_eq] at hp'
      obtain ⟨hdiff, h2v⟩ := hp'
      let fw : List (Fin H.size) := (List.finRange H.size).filter fun w =>
        H.isFrontier (H.fdeg v) w && decide (H.fdeg w ≤ H.fdeg u)
      have hfw_len : fw.length ≤ H.size := (List.length_filter_le _ _).trans (by simp)
      let f1 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w => C (H.relConst u w)
      let f2 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w =>
        match H.op w with | .mul a _ => C (H.relConst (liftIdx a) v) | _ => 0
      let f3 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w =>
        match H.op w with
        | .mul a b => if H.fdeg (liftIdx a) = H.fdeg v then H.val (liftIdx b) else 0
        | _ => 0
      have h0Q : Q.HasWire 0 1 := ((he₁.trans he₂).trans hP₂Q) _ _ hzero₀'
      have hf1 : ∀ w ∈ fw, Q.HasWire (f1 w) stepD := fun w _ =>
        ((he₂.trans hP₂Q) _ _ (hrelC₁ (u, w) (hallPairs_mem u w))).mono
          (by dsimp only [stepD]; omega)
      have hf2 : ∀ w ∈ fw, Q.HasWire (f2 w) stepD := fun w _ => by
        cases hop : H.op w with
        | mul a b =>
          simpa [f2, hop] using
            ((he₂.trans hP₂Q) _ _ (hrelC₁ (liftIdx a, v) (hallPairs_mem _ _))).mono
              (by dsimp only [stepD]; omega)
        | _ => simpa [f2, hop] using h0Q.mono (by dsimp only [stepD]; omega)
      have hf3 : ∀ w ∈ fw, Q.HasWire (f3 w) stepD := fun w hw => by
        have hw' := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨a, b, hop, hgt, _⟩ := (H.isFrontier_true_iff (H.fdeg v) w).mp hw'.1
        have hdeg := H.op_deg w; rw [hop] at hdeg; dsimp only at hdeg
        have hsum : H.fdeg ⟨a.val, lt_trans a.isLt w.isLt⟩ +
            H.fdeg ⟨b.val, lt_trans b.isLt w.isLt⟩ = H.fdeg w := hdeg.2
        have hwle : H.fdeg w ≤ H.fdeg u := hw'.2
        by_cases hav : H.fdeg (liftIdx a) = H.fdeg v
        · have hb1 : H.fdeg (liftIdx b) = 1 := by
            change H.fdeg ⟨b.val, lt_trans b.isLt w.isLt⟩ = 1
            change H.fdeg ⟨a.val, lt_trans a.isLt w.isLt⟩ = H.fdeg v at hav
            omega
          have hb_mem : liftIdx b ∈ deg1Nodes :=
            List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hb1⟩
          simpa [f3, hop, hav] using hP₂Q _ _ (hval1 (liftIdx b) hb_mem)
        · simpa [f3, hop, hav] using h0Q.mono (by dsimp only [stepD]; omega)
      obtain ⟨Q', hsQ', heQ', hcQ', hsumQ⟩ := exists_tripleProdSum Q fw f1 f2 f3 stepD hQS h0Q
        (by dsimp only [stepD]; omega) hf1 hf2 hf3
      have hrel_eq : (fw.map fun w => f1 w * f2 w * f3 w).sum = H.rel u v := by
        rw [H.rel_eq_sum_frontier (H.fdeg v) u v le_rfl (by omega) h2v, list_filter_finRange_sum]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun w =>
              (H.isFrontier (H.fdeg v) w && decide (H.fdeg w ≤ H.fdeg u)) = true))
            (s₂ := Finset.univ.filter (fun w => H.isFrontier (H.fdeg v) w = true))]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hw' := (Finset.mem_filter.mp hw).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
          obtain ⟨a, b, hop, hgt, hfa⟩ := (H.isFrontier_true_iff (H.fdeg v) w).mp hw'.1
          have hwle : H.fdeg w ≤ H.fdeg u := hw'.2
          have hwu_deg : H.fdeg w = H.fdeg u := by omega
          have hwv_ne : w ≠ v := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
          rw [H.rel_eq_C_relConst u w hwu_deg.symm, H.rel_mul hop hwv_ne]
          by_cases hav : H.fdeg (liftIdx a) = H.fdeg v
          · rw [H.rel_eq_C_relConst (liftIdx a) v hav]
            simp only [f1, f2, f3, hop, hav, ite_true]; ring
          · have halt : H.fdeg (liftIdx a) < H.fdeg v := lt_of_le_of_ne hfa hav
            simp only [f1, f2, f3, hop, hav, ite_false, H.rel_of_fdeg_lt halt, zero_mul, mul_zero]
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hw ⊢
          exact hw.1
        · intro w hw hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            decide_eq_true_eq, not_and, not_le] at hw hnot
          rw [H.rel_of_fdeg_lt (hnot hw), zero_mul]
      rw [hrel_eq] at hsumQ
      refine ⟨Q', by omega, heQ', hcQ', hsumQ.mono ?_⟩
      have hclog := Nat.clog_mono_right 2 (max_le_max_right 1 hfw_len)
      dsimp only [stepD]; omega
  refine ⟨P₃, ?_, hc₃, (he₁.trans (he₂.trans he₃)) _ _ hzero₀', ?_, ?_⟩
  · have hsz0 : P₀.size = 1 := by rw [hs₀, DepthProg.size_empty]
    nlinarith
  · intro u hu
    have hu1 : H.fdeg u = 1 := by have := H.fdeg_pos u; omega
    have humem : u ∈ deg1Nodes := List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hu1⟩
    exact (he₃ _ _ (hval1 u humem)).mono (by omega)
  · intro u v h2v hdiff
    by_cases hlt : H.fdeg u < H.fdeg v
    · rw [H.rel_of_fdeg_lt hlt]
      exact ((he₁.trans (he₂.trans he₃)) _ _ hzero₀').mono (by dsimp only [stepD]; omega)
    · by_cases heq : H.fdeg u = H.fdeg v
      · rw [H.rel_eq_C_relConst u v heq]
        exact ((he₂.trans he₃) _ _ (hrelC₁ (u, v) (hallPairs_mem u v))).mono
          (by dsimp only [stepD]; omega)
      · have h1 : H.fdeg u = H.fdeg v + 1 := by omega
        have hmem : (u, v) ∈ diff1Pairs :=
          List.mem_filter.mpr ⟨hallPairs_mem u v, by simp only [decide_eq_true_eq]; exact ⟨h1, h2v⟩⟩
        exact hrel1 (u, v) hmem

/-- One VSBR doubling round (`k → k + 1`): advances the degree bound from `2^k` to `2^(k+1)`,
adding depth `≤ 2 * (clog₂ (max S 1) + 4)` and gates only for newly entered degree bands. -/
private theorem exists_round_step {m : ℕ} (H : HomogDAG m) (P : DepthProg m) (k D : ℕ)
    (hD1 : 1 ≤ D) (hinv : RoundInv H P k D) :
    let stepD := Nat.clog 2 (max H.size 1) + 4
    let newNodes := ((List.finRange H.size).filter fun u =>
      decide (2 ^ k < H.fdeg u ∧ H.fdeg u ≤ 2 ^ (k + 1))).length
    let newPairs := (((List.finRange H.size).flatMap fun u =>
      (List.finRange H.size).map fun v => (u, v)).filter fun p =>
      decide (2 ^ k < H.fdeg p.1 - H.fdeg p.2 ∧ H.fdeg p.1 - H.fdeg p.2 ≤ 2 ^ (k + 1) ∧
        H.fdeg p.1 < 2 * H.fdeg p.2)).length
    ∃ P' : DepthProg m,
      P'.size ≤ P.size + newNodes * (3 * H.size) + newPairs * (3 * H.size) ∧
      P.Extends P' ∧
      RoundInv H P' (k + 1) (D + 2 * stepD) := by
  classical
  intro stepD newNodes newPairs
  obtain ⟨hPconst, hP0, hPval, hPrel⟩ := hinv
  have h2m : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, mul_comm]
  -- Phase A: Compute `val u` for all `2^k < fdeg u ≤ 2^(k+1)` in depth `D + stepD`.
  let phaseANodes := (List.finRange H.size).filter fun u =>
    decide (2 ^ k < H.fdeg u ∧ H.fdeg u ≤ 2 ^ (k + 1))
  obtain ⟨P₁, hs₁, he₁, hc₁, hvalA⟩ := DepthProg.exists_batch P phaseANodes H.val (D + stepD)
    (3 * H.size) hPconst fun Q hPQ hQS u hu => by
      have hu' := (List.mem_filter.mp hu).2
      simp only [decide_eq_true_eq] at hu'
      obtain ⟨hlo, hhi⟩ := hu'
      let fw := (List.finRange H.size).filter fun w =>
        H.isFrontier (2 ^ k) w && decide (H.fdeg w ≤ H.fdeg u)
      have hfw_len : fw.length ≤ H.size := (List.length_filter_le _ _).trans (by simp)
      let f1 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w => H.rel u w
      let f2 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w =>
        match H.op w with | .mul a _ => H.val (liftIdx a) | _ => 0
      let f3 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w =>
        match H.op w with | .mul _ b => H.val (liftIdx b) | _ => 0
      have h0Q : Q.HasWire 0 1 := hPQ _ _ hP0
      have hf1 : ∀ w ∈ fw, Q.HasWire (f1 w) D := fun w hw => by
        have hw' := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨_, _, _, hgt, _⟩ := (H.isFrontier_true_iff (2 ^ k) w).mp hw'.1
        exact hPQ _ _ (hPrel u w (by omega) (by omega))
      have hf2 : ∀ w ∈ fw, Q.HasWire (f2 w) D := fun w hw => by
        have hw' := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨a, b, hop, _, hfa⟩ := (H.isFrontier_true_iff (2 ^ k) w).mp hw'.1
        simpa [f2, hop] using hPQ _ _ (hPval (liftIdx a) hfa)
      have hf3 : ∀ w ∈ fw, Q.HasWire (f3 w) D := fun w hw => by
        have hw' := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨a, b, hop, _, hfa⟩ := (H.isFrontier_true_iff (2 ^ k) w).mp hw'.1
        have hdeg := H.op_deg w; rw [hop] at hdeg; dsimp only at hdeg
        have hfb : H.fdeg (liftIdx b) ≤ 2 ^ k := hdeg.1.trans hfa
        simpa [f3, hop] using hPQ _ _ (hPval (liftIdx b) hfb)
      obtain ⟨Q', hsQ', heQ', hcQ', hsumQ⟩ :=
        exists_tripleProdSum Q fw f1 f2 f3 D hQS h0Q hD1 hf1 hf2 hf3
      have hval_eq : (fw.map fun w => f1 w * f2 w * f3 w).sum = H.val u := by
        rw [H.val_eq_sum_frontier (2 ^ k) u hlo (by omega), list_filter_finRange_sum]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun w =>
              (H.isFrontier (2 ^ k) w && decide (H.fdeg w ≤ H.fdeg u)) = true))
            (s₂ := Finset.univ.filter (fun w => H.isFrontier (2 ^ k) w = true))]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hw' := (Finset.mem_filter.mp hw).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
          obtain ⟨a, b, hop, _, _⟩ := (H.isFrontier_true_iff (2 ^ k) w).mp hw'.1
          rw [HomogDAG.val_eq]; simp only [f1, f2, f3, hop]; ring
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hw ⊢
          exact hw.1
        · intro w hw hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            decide_eq_true_eq, not_and, not_le] at hw hnot
          rw [H.rel_of_fdeg_lt (hnot hw), zero_mul]
      rw [hval_eq] at hsumQ
      refine ⟨Q', by omega, heQ', hcQ', hsumQ.mono ?_⟩
      have hclog := Nat.clog_mono_right 2 (max_le_max_right 1 hfw_len)
      dsimp only [stepD]; omega
  have hP₁val : ∀ u : Fin H.size, H.fdeg u ≤ 2 ^ (k + 1) → P₁.HasWire (H.val u) (D + stepD) := by
    intro u hu
    by_cases hle : H.fdeg u ≤ 2 ^ k
    · exact (he₁ _ _ (hPval u hle)).mono (by omega)
    · have hmem : u ∈ phaseANodes :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp; omega⟩
      exact hvalA u hmem
  -- Phase B: Compute `rel u v` for all `2^k < fdeg u - fdeg v ≤ 2^(k+1)` and `fdeg u < 2 * fdeg v`.
  let phaseBPairs := ((List.finRange H.size).flatMap fun u =>
    (List.finRange H.size).map fun v => (u, v)).filter fun p =>
    decide (2 ^ k < H.fdeg p.1 - H.fdeg p.2 ∧ H.fdeg p.1 - H.fdeg p.2 ≤ 2 ^ (k + 1) ∧
      H.fdeg p.1 < 2 * H.fdeg p.2)
  obtain ⟨P₂, hs₂, he₂, hc₂, hrelB⟩ := DepthProg.exists_batch P₁ phaseBPairs
    (fun p => H.rel p.1 p.2) (D + 2 * stepD) (3 * H.size) hc₁ fun Q hP₁Q hQS p hp => by
      obtain ⟨u, v⟩ := p
      have hp' := (List.mem_filter.mp hp).2
      simp only [decide_eq_true_eq] at hp'
      obtain ⟨hlo, hhi, h2v⟩ := hp'
      let t := H.fdeg v + 2 ^ k
      let fw := (List.finRange H.size).filter fun w =>
        H.isFrontier t w && decide (H.fdeg w ≤ H.fdeg u)
      have hfw_len : fw.length ≤ H.size := (List.length_filter_le _ _).trans (by simp)
      let f1 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w => H.rel u w
      let f2 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w =>
        match H.op w with | .mul a _ => H.rel (liftIdx a) v | _ => 0
      let f3 : Fin H.size → MvPolynomial (Fin m) ℚ := fun w =>
        match H.op w with
        | .mul a b => if H.fdeg v ≤ H.fdeg (liftIdx a) then H.val (liftIdx b) else 0
        | _ => 0
      have h0Q : Q.HasWire 0 1 := (he₁.trans hP₁Q) _ _ hP0
      have hf1 : ∀ w ∈ fw, Q.HasWire (f1 w) (D + stepD) := fun w hw => by
        have hw' := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨_, _, _, hgt, _⟩ := (H.isFrontier_true_iff t w).mp hw'.1
        exact ((he₁.trans hP₁Q) _ _ (hPrel u w (by omega) (by omega))).mono (by omega)
      have hf2 : ∀ w ∈ fw, Q.HasWire (f2 w) (D + stepD) := fun w hw => by
        have hw' := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨a, b, hop, _, hfa⟩ := (H.isFrontier_true_iff t w).mp hw'.1
        have hdeg := H.op_deg w; rw [hop] at hdeg; dsimp only at hdeg
        have hbp := H.fdeg_pos (liftIdx b)
        change 1 ≤ H.fdeg ⟨b.val, lt_trans b.isLt w.isLt⟩ at hbp
        have ha_2v : H.fdeg (liftIdx a) < 2 * H.fdeg v := by
          change H.fdeg ⟨a.val, lt_trans a.isLt w.isLt⟩ < 2 * H.fdeg v; omega
        have ha_diff : H.fdeg (liftIdx a) - H.fdeg v ≤ 2 ^ k := by omega
        simpa [f2, hop] using ((he₁.trans hP₁Q) _ _ (hPrel (liftIdx a) v ha_2v ha_diff)).mono
          (by omega)
      have hf3 : ∀ w ∈ fw, Q.HasWire (f3 w) (D + stepD) := fun w hw => by
        have hw' := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
        obtain ⟨a, b, hop, _, _⟩ := (H.isFrontier_true_iff t w).mp hw'.1
        have hdeg := H.op_deg w; rw [hop] at hdeg; dsimp only at hdeg
        by_cases hav : H.fdeg v ≤ H.fdeg (liftIdx a)
        · have hfb : H.fdeg (liftIdx b) ≤ 2 ^ (k + 1) := by
            change H.fdeg ⟨b.val, lt_trans b.isLt w.isLt⟩ ≤ 2 ^ (k + 1)
            change H.fdeg v ≤ H.fdeg ⟨a.val, lt_trans a.isLt w.isLt⟩ at hav
            omega
          simpa [f3, hop, hav] using hP₁Q _ _ (hP₁val (liftIdx b) hfb)
        · simpa [f3, hop, hav] using h0Q.mono (by omega)
      obtain ⟨Q', hsQ', heQ', hcQ', hsumQ⟩ := exists_tripleProdSum Q fw f1 f2 f3 (D + stepD) hQS
        h0Q (by omega) hf1 hf2 hf3
      have hrel_eq : (fw.map fun w => f1 w * f2 w * f3 w).sum = H.rel u v := by
        rw [H.rel_eq_sum_frontier t u v (by omega) (by omega) h2v, list_filter_finRange_sum]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun w =>
              (H.isFrontier t w && decide (H.fdeg w ≤ H.fdeg u)) = true))
            (s₂ := Finset.univ.filter (fun w => H.isFrontier t w = true))]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hw' := (Finset.mem_filter.mp hw).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
          obtain ⟨a, b, hop, hgt, _⟩ := (H.isFrontier_true_iff t w).mp hw'.1
          have hwv : w ≠ v := fun h => by rw [h] at hgt; omega
          rw [H.rel_mul hop hwv]
          by_cases hav : H.fdeg v ≤ H.fdeg (liftIdx a)
          · simp only [f1, f2, f3, hop, hav, ite_true]; ring
          · have hlt : H.fdeg (liftIdx a) < H.fdeg v := Nat.lt_of_not_le hav
            simp only [f1, f2, f3, hop, hav, ite_false, H.rel_of_fdeg_lt hlt, zero_mul, mul_zero]
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hw ⊢
          exact hw.1
        · intro w hw hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            decide_eq_true_eq, not_and, not_le] at hw hnot
          rw [H.rel_of_fdeg_lt (hnot hw), zero_mul]
      rw [hrel_eq] at hsumQ
      refine ⟨Q', by omega, heQ', hcQ', hsumQ.mono ?_⟩
      have hclog := Nat.clog_mono_right 2 (max_le_max_right 1 hfw_len)
      dsimp only [stepD]; omega
  refine ⟨P₂, ?_, he₁.trans he₂, hc₂, (he₁.trans he₂) _ _ hP0, ?_, ?_⟩
  · dsimp only [phaseANodes, phaseBPairs, newNodes, newPairs] at hs₁ hs₂ ⊢
    omega
  · intro u hu
    exact (he₂ _ _ (hP₁val u hu)).mono (by omega)
  · intro u v h2v hdiff
    by_cases hle : H.fdeg u - H.fdeg v ≤ 2 ^ k
    · exact ((he₁.trans he₂) _ _ (hPrel u v h2v hle)).mono (by omega)
    · have hmem : (u, v) ∈ phaseBPairs := by
        refine List.mem_filter.mpr ⟨?_, by simp; omega⟩
        simp
      exact hrelB (u, v) hmem

private theorem sum_filter_pow_bands {α : Type*} (L : List α) (g : α → ℕ) (R : ℕ) :
    ∑ k ∈ Finset.range R,
      (L.filter fun x => decide (2 ^ k < g x ∧ g x ≤ 2 ^ (k + 1))).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hpt : ∀ k, ((x :: xs).filter fun y => decide (2 ^ k < g y ∧ g y ≤ 2 ^ (k + 1))).length =
        (if 2 ^ k < g x ∧ g x ≤ 2 ^ (k + 1) then 1 else 0) +
        (xs.filter fun y => decide (2 ^ k < g y ∧ g y ≤ 2 ^ (k + 1))).length := fun k => by
      by_cases h : 2 ^ k < g x ∧ g x ≤ 2 ^ (k + 1)
      · simp [h, Nat.add_comm]
      · simp [h]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, List.length_cons]
    have hdisj : ∑ k ∈ Finset.range R, (if 2 ^ k < g x ∧ g x ≤ 2 ^ (k + 1) then 1 else 0) ≤ 1 := by
      by_cases hex : ∃ k ∈ Finset.range R, 2 ^ k < g x ∧ g x ≤ 2 ^ (k + 1)
      · obtain ⟨k₀, hk₀, hlo₀, hhi₀⟩ := hex
        rw [Finset.sum_eq_single k₀]
        · simp [hlo₀, hhi₀]
        · intro k _ hkne
          rw [ite_eq_right_iff]
          rintro ⟨hlo, hhi⟩
          exfalso
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have : 2 ^ (k + 1) ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by decide) hlt
            omega
          · have : 2 ^ (k₀ + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgt
            omega
        · intro h; exact absurd hk₀ h
      · push Not at hex
        have : ∑ k ∈ Finset.range R,
            (if 2 ^ k < g x ∧ g x ≤ 2 ^ (k + 1) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            rw [ite_eq_right_iff]
            rintro ⟨h1, h2⟩
            exact absurd h2 (hex k hk h1).not_ge
        omega
    omega

/-- Full VSBR depth reduction on any `HomogDAG` `H` of size `S` and maximum formal degree `≤ d`:
produces a `DepthProg` of size `≤ 1 + 6 * S^3 + 6 * S^2` and depth
`≤ (Nat.clog 2 (max d 1) + 1) * (2 * (Nat.clog 2 (max S 1) + 4))` computing `val u` for every
node `u` of `H`, using only constants in `H.vsbrConsts`. -/
theorem exists_vsbr_depthProg {m : ℕ} (H : HomogDAG m) (d : ℕ)
    (hd : ∀ u : Fin H.size, H.fdeg u ≤ d) :
    let stepD := Nat.clog 2 (max H.size 1) + 4
    let R := Nat.clog 2 (max d 1)
    ∃ P : DepthProg m,
      P.size ≤ 1 + 6 * H.size ^ 3 + 6 * H.size ^ 2 ∧
      P.ConstsIn H.vsbrConsts ∧
      P.HasWire 0 1 ∧
      ∀ u : Fin H.size, P.HasWire (H.val u) ((R + 1) * (2 * stepD)) := by
  classical
  intro stepD R
  have hloop : ∀ r : ℕ, ∃ P : DepthProg m,
      P.size ≤ (1 + H.size ^ 2 + 2 * H.size ^ 2 + 3 * H.size ^ 3) +
        (∑ k ∈ Finset.range r,
          ((List.finRange H.size).filter fun u =>
            decide (2 ^ k < H.fdeg u ∧ H.fdeg u ≤ 2 ^ (k + 1))).length) * (3 * H.size) +
        (∑ k ∈ Finset.range r,
          (((List.finRange H.size).flatMap fun u =>
            (List.finRange H.size).map fun v => (u, v)).filter fun p =>
            decide (2 ^ k < H.fdeg p.1 - H.fdeg p.2 ∧ H.fdeg p.1 - H.fdeg p.2 ≤ 2 ^ (k + 1) ∧
              H.fdeg p.1 < 2 * H.fdeg p.2)).length) * (3 * H.size) ∧
      RoundInv H P r ((r + 1) * (2 * stepD)) := by
    intro r
    induction r with
    | zero =>
      obtain ⟨P₀, hs₀, hinv₀⟩ := exists_round_zero H
      refine ⟨P₀, ?_, by simpa using hinv₀⟩
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
      exact hs₀
    | succ r ih =>
      obtain ⟨P, hs, hinv⟩ := ih
      have hD1 : 1 ≤ (r + 1) * (2 * stepD) := by
        have : 1 ≤ stepD := by dsimp only [stepD]; omega
        nlinarith
      obtain ⟨P', hs', -, hinv'⟩ := exists_round_step H P r ((r + 1) * (2 * stepD)) hD1 hinv
      refine ⟨P', ?_, ?_⟩
      · simp only [Finset.sum_range_succ, Nat.add_mul]
        omega
      · have hdeq : (r + 1) * (2 * stepD) + 2 * stepD = (r + 1 + 1) * (2 * stepD) := by ring
        rwa [hdeq] at hinv'
  obtain ⟨P, hs, hinv⟩ := hloop R
  have hsumN : ∑ k ∈ Finset.range R,
      ((List.finRange H.size).filter fun u =>
        decide (2 ^ k < H.fdeg u ∧ H.fdeg u ≤ 2 ^ (k + 1))).length ≤ H.size := by
    simpa using sum_filter_pow_bands (List.finRange H.size) H.fdeg R
  have hsumP : ∑ k ∈ Finset.range R,
      (((List.finRange H.size).flatMap fun u =>
        (List.finRange H.size).map fun v => (u, v)).filter fun p =>
        decide (2 ^ k < H.fdeg p.1 - H.fdeg p.2 ∧ H.fdeg p.1 - H.fdeg p.2 ≤ 2 ^ (k + 1) ∧
          H.fdeg p.1 < 2 * H.fdeg p.2)).length ≤ H.size * H.size := by
    let allP := (List.finRange H.size).flatMap fun u =>
      (List.finRange H.size).map fun v => (u, v)
    have hle_filt : ∀ (L : List (Fin H.size × Fin H.size)) (p q : Fin H.size × Fin H.size → Bool),
        (∀ x, p x = true → q x = true) → (L.filter p).length ≤ (L.filter q).length := by
      intro L p q hpq
      induction L with
      | nil => simp
      | cons x xs ih =>
        cases hpx : p x with
        | false =>
          simp only [List.filter_cons, hpx, Bool.false_eq_true, ite_false]
          cases hqx : q x <;> simp <;> omega
        | true =>
          have hqx : q x = true := hpq x hpx
          simp only [List.filter_cons, hpx, hqx, ite_true, List.length_cons]
          omega
    calc ∑ k ∈ Finset.range R,
          (allP.filter fun p =>
            decide (2 ^ k < H.fdeg p.1 - H.fdeg p.2 ∧ H.fdeg p.1 - H.fdeg p.2 ≤ 2 ^ (k + 1) ∧
              H.fdeg p.1 < 2 * H.fdeg p.2)).length
        ≤ ∑ k ∈ Finset.range R,
          (allP.filter fun p =>
            decide (2 ^ k < H.fdeg p.1 - H.fdeg p.2 ∧
              H.fdeg p.1 - H.fdeg p.2 ≤ 2 ^ (k + 1))).length :=
          Finset.sum_le_sum fun k _ => hle_filt allP _ _ fun x hx => by
            simp only [decide_eq_true_eq] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      _ ≤ allP.length := sum_filter_pow_bands allP (fun p => H.fdeg p.1 - H.fdeg p.2) R
      _ = H.size * H.size := by simp [allP, List.length_flatMap]
  refine ⟨P, ?_, hinv.1, hinv.2.1, fun u => hinv.2.2.1 u ?_⟩
  · have h1 := Nat.mul_le_mul_right (3 * H.size) hsumN
    have h2 := Nat.mul_le_mul_right (3 * H.size) hsumP
    nlinarith
  · have hle_max : d ≤ max d 1 := le_max_left d 1
    have hpow : max d 1 ≤ 2 ^ R := Nat.le_pow_clog (by decide) (max d 1)
    exact (hd u).trans (hle_max.trans hpow)

/-! ### Main Theorem: Theorem 1 (`thm:depth-redux`, VSBR 1983) -/

/-- Constant-tracked VSBR depth reduction: given a `ℚ`-constant arithmetic circuit `c` computing a
polynomial of total degree `d`, produces an equivalent circuit `c'` of size `O(((s+1)(d+1)²)³)`
and depth `O(log((s+1)(d+1)) * log(d+2))`, with explicit constant tracking (every constant of `c'`
is an integer bounded by `(max 2 K) ^ S` whenever every wire of `c` evaluates at `0` to an integer
bounded by `K`). -/
theorem vsbr_depth_reduction_with_consts {m : ℕ} (c : Circuit (arithSignature ℚ) m 1) :
    let s := c.size
    let d := (c.polynomial 0).totalDegree
    let S := (s + 1) * (2 * (max d 1) ^ 2 + 4 * (max d 1) + 2) + (max d 1)
    let stepD := Nat.clog 2 (max S 1) + 4
    let R := Nat.clog 2 (max d 1)
    ∃ c' : Circuit (arithSignature ℚ) m 1,
      c'.polynomial 0 = c.polynomial 0 ∧
      c'.size ≤ 3 + 6 * S ^ 3 + 6 * S ^ 2 + d ∧
      c'.depth ≤ (R + 1) * (2 * stepD) + Nat.clog 2 (max (d + 1) 1) + 1 ∧
      (∀ (K : ℕ),
        (∀ w : Wire m c.size, ∃ z : ℤ,
          MvPolynomial.eval 0 (c.program.trace (arithInterpretationWith ℚ C) X w) = z ∧
            z.natAbs ≤ K) →
        ∀ j : Fin c'.size, ∀ q : ℚ, (c'.program.lines j).op = .const q →
          ∃ z : ℤ, q = z ∧ z.natAbs ≤ (max 2 K) ^ S) := by
  classical
  intro s d S stepD R
  by_cases hd0 : d = 0
  · let q0 := MvPolynomial.eval 0 (c.polynomial 0)
    have hpoly : c.polynomial 0 = C q0 := by
      have hsum := (c.polynomial 0).sum_homogeneousComponent
      change (c.polynomial 0).totalDegree = 0 at hd0
      rw [hd0, Finset.sum_range_one, homogeneousComponent_zero_eq_eval_zero] at hsum
      exact hsum.symm
    let line : Line (arithSignature ℚ) m 0 := ⟨.const q0, Fin.elim0⟩
    refine ⟨⟨Program.empty.gate line, fun _ => .gate (Fin.last 0)⟩, ?_, ?_, ?_, ?_⟩
    · rw [hpoly]
      change (Program.empty.gate line).trace (arithInterpretationWith ℚ C) X (.gate (Fin.last 0)) =
        C q0
      rw [DepthProg.program_trace_gate_last]
      rfl
    · change 1 ≤ 3 + 6 * S ^ 3 + 6 * S ^ 2 + d
      have : 1 ≤ S := by dsimp only [S]; nlinarith [le_max_right d 1]
      nlinarith
    · have hdep : (⟨Program.empty.gate line, fun _ => .gate (Fin.last 0)⟩ :
          Circuit (arithSignature ℚ) m 1).depth ≤ 1 := by
        rw [Circuit.depth_le_iff]
        intro _
        change (Program.empty.gate line).depths (Fin.last 0) ≤ 1
        rw [Program.depths_gate_last]
        exact (Line.depth_le_add_one_iff line _).mpr fun j => j.elim0
      have hsd : 1 ≤ stepD := by dsimp only [stepD]; omega
      nlinarith
    · intro K hK j q hq
      have hj0 : j = Fin.last 0 := Fin.ext (by have hjlt : j.val < 1 := j.isLt; simp)
      subst hj0
      rw [Program.lines_gate_last] at hq
      cases hq
      obtain ⟨z, hz, hzle⟩ := hK (c.outputs 0)
      refine ⟨z, hz, hzle.trans ?_⟩
      have h1 : 1 ≤ S := by dsimp only [S]; nlinarith [le_max_right d 1]
      calc K ≤ max 2 K := le_max_right 2 K
        _ = (max 2 K) ^ 1 := (pow_one _).symm
        _ ≤ (max 2 K) ^ S := Nat.pow_le_pow_right (by omega) h1
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hmaxd : max d 1 = d := Nat.max_eq_left hd1
    obtain ⟨B0, hB0size, hB0scales, hB0has⟩ := homogenize_program hd1 c.program
    let S0 : Set ℚ := Set.range fun w : Wire m c.size =>
      MvPolynomial.eval 0 (c.program.trace (arithInterpretationWith ℚ C) X w)
    have hensure : ∃ B : HomogBuilder m d,
        B.dag.size ≤ S ∧ B.ScalesIn S0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ d → B.HasNode (homogeneousComponent k (c.polynomial 0)) k := by
      cases hout : c.outputs 0 with
      | gate j =>
        refine ⟨B0, ?_, hB0scales, fun k hk1 hkd => ?_⟩
        · dsimp only [S, s]; rw [hmaxd]; omega
        · have := hB0has (.gate j) k hk1 hkd (fun _ h => by cases h)
          simpa [Circuit.polynomial, Circuit.eval, hout] using this
      | input i =>
        have hstep : ∀ r : ℕ, r ≤ d → ∃ B₁ : HomogBuilder m d,
            B₁.dag.size ≤ B0.dag.size + r ∧ B₁.ScalesIn S0 ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ r → B₁.HasNode (homogeneousComponent k (X i)) k := by
          intro r hr
          induction r with
          | zero => exact ⟨B0, by simp, hB0scales, fun k h1 h2 => by omega⟩
          | succ r ihr =>
            obtain ⟨B₁, hs₁, hS₁, hw₁⟩ := ihr (by omega)
            by_cases hr0 : r = 0
            · subst hr0
              obtain ⟨B₂, hs₂, _, hS₂, hvar⟩ := B₁.exists_push_var hd1 i hS₁
              refine ⟨B₂, by omega, hS₂, fun k h1 h2 => ?_⟩
              have : k = 1 := by omega
              subst this; simpa [homogeneousComponent_X] using hvar
            · obtain ⟨B₂, hs₂, he₂, hS₂, hz⟩ :=
                B₁.exists_push_zero (k := r + 1) (by omega) hr hS₁
              refine ⟨B₂, by omega, hS₂, fun k h1 h2 => ?_⟩
              by_cases hle : k ≤ r
              · exact he₂ _ _ (hw₁ k h1 hle)
              · have : k = r + 1 := by omega
                subst this; simpa [homogeneousComponent_X, hr0] using hz
        obtain ⟨B₁, hs₁, hS₁, hw₁⟩ := hstep d le_rfl
        refine ⟨B₁, ?_, hS₁, fun k hk1 hkd => ?_⟩
        · dsimp only [S, s]; rw [hmaxd]; omega
        · simpa [Circuit.polynomial, Circuit.eval, hout] using hw₁ k hk1 hkd
    obtain ⟨B, hBsize, hBscales, hBout⟩ := hensure
    obtain ⟨P, hPsize, hPconsts, hP0, hPval⟩ := exists_vsbr_depthProg B.dag d B.fdeg_le
    let q0 := MvPolynomial.eval 0 (c.polynomial 0)
    let Sconsts : Set ℚ := B.dag.vsbrConsts ∪ {q0}
    have hPconsts' : P.ConstsIn Sconsts := fun j q hq => Or.inl (hPconsts j q hq)
    obtain ⟨P₁, hs₁, he₁, hc₁, hq0w⟩ := DepthProg.exists_push_const P q0 hPconsts' (Or.inr rfl)
    let comps : List (MvPolynomial (Fin m) ℚ) :=
      (List.range (d + 1)).map fun k => homogeneousComponent k (c.polynomial 0)
    have hcomps_len : comps.length = d + 1 := by simp [comps]
    have hcomps_sum : comps.sum = c.polynomial 0 := by
      have hsum := (c.polynomial 0).sum_homogeneousComponent
      rw [← hsum]
      have hlist : ∀ n (g : ℕ → MvPolynomial (Fin m) ℚ),
          ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
        intro n g
        induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append,
            Finset.sum_range_succ, ih, List.map_singleton, List.sum_singleton]
      exact hlist (d + 1) _
    let Dbase := (R + 1) * (2 * stepD)
    have hDbase1 : 1 ≤ Dbase := by
      have : 1 ≤ stepD := by dsimp only [stepD]; omega
      dsimp only [Dbase]; nlinarith
    have hcomps_has : ∀ p ∈ comps, P₁.HasWire p Dbase := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      rw [List.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [homogeneousComponent_zero_eq_eval_zero]
        exact hq0w.mono hDbase1
      · obtain ⟨u, _, huval⟩ := hBout k (by omega) (by omega)
        have hstep_mono : Nat.clog 2 (max B.dag.size 1) + 4 ≤ stepD := by
          dsimp only [stepD]
          have := Nat.clog_mono_right 2 (max_le_max_right 1 hBsize)
          omega
        have hdu : (R + 1) * (2 * (Nat.clog 2 (max B.dag.size 1) + 4)) ≤ Dbase := by
          dsimp only [Dbase]; nlinarith
        have hwu := (he₁ _ _ (hPval u)).mono hdu
        rwa [huval] at hwu
    obtain ⟨P₂, hs₂, he₂, hc₂, hfinal⟩ := DepthProg.exists_balancedSum P₁ comps Dbase hc₁
      ((he₁ _ _ hP0).mono hDbase1) hcomps_has
    rw [hcomps_sum] at hfinal
    obtain ⟨c', hc'sz, hc'dep, hc'poly, hc'consts⟩ := hfinal.toCircuit
    refine ⟨c', hc'poly, ?_, ?_, ?_⟩
    · have hS2 : B.dag.size ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hBsize 2
      have hS3 : B.dag.size ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left hBsize 3
      omega
    · rw [hcomps_len] at hc'dep
      exact hc'dep.trans (by dsimp only [Dbase]; omega)
    · intro K hK j q hq
      obtain ⟨j', hj'⟩ := hc'consts j q hq
      have hqS := hc₂ j' q hj'
      rcases hqS with (h01 | ⟨⟨u, v⟩, rfl⟩) | rfl
      · rcases h01 with rfl | rfl
        · exact ⟨0, by simp, Nat.zero_le _⟩
        · exact ⟨1, by simp, Nat.one_le_pow _ _ (by omega)⟩
      · have hscaleK : ∀ u' : Fin B.dag.size, ∀ q' : ℚ, ∀ a : Fin u'.val,
            B.dag.op u' = .scale q' a → ∃ z : ℤ, q' = z ∧ z.natAbs ≤ K := by
          intro u' q' a hop'
          obtain ⟨w, hw⟩ := hBscales u' q' a hop'
          rw [← hw]
          exact hK w
        obtain ⟨z, hz, hzle⟩ := B.dag.relConst_int_bound K hscaleK u v
        refine ⟨z, hz, hzle.trans
          (Nat.pow_le_pow_right (by omega) (lt_of_lt_of_le u.isLt hBsize).le)⟩
      · obtain ⟨z, hz, hzle⟩ := hK (c.outputs 0)
        refine ⟨z, hz, hzle.trans ?_⟩
        have h1 : 1 ≤ S := by dsimp only [S]; nlinarith [le_max_right d 1]
        calc K ≤ max 2 K := le_max_right 2 K
          _ = (max 2 K) ^ 1 := (pow_one _).symm
          _ ≤ (max 2 K) ^ S := Nat.pow_le_pow_right (by omega) h1

/-- **Theorem 1 (`thm:depth-redux`, `main.tex:197–203`, Valiant–Skyum–Berkowitz–Rackoff 1983,
Theorem 2)**: For any arithmetic circuit `c` over `ℚ[x₁, …, xₘ]` computing a polynomial of total
degree `d = deg(⟦c⟧)`, there exists an equivalent arithmetic circuit `c'` of size
`O(((c.size + 1) * (d + 1)²)³)` and depth `O(log((c.size + 1) * (d + 1)) * log(d + 2))`. -/
theorem thm_depth_redux {m : ℕ} (c : Circuit (arithSignature ℚ) m 1) :
    let s := c.size
    let d := (c.polynomial 0).totalDegree
    ∃ c' : Circuit (arithSignature ℚ) m 1,
      c'.polynomial 0 = c.polynomial 0 ∧
      c'.size ≤ 15 * ((s + 1) * (9 * (d + 1) ^ 2)) ^ 3 + 10 ∧
      c'.depth ≤ 16 * (Nat.clog 2 ((s + 1) * (d + 1) + 2) + 4) * (Nat.clog 2 (d + 2) + 1) := by
  intro s d
  obtain ⟨c', hpoly, hsize, hdep, -⟩ := vsbr_depth_reduction_with_consts c
  set S := (s + 1) * (2 * (max d 1) ^ 2 + 4 * (max d 1) + 2) + max d 1
  have hS_bound : S ≤ (s + 1) * (9 * (d + 1) ^ 2) := by
    have hmd : max d 1 ≤ d + 1 := max_le (Nat.le_succ d) (Nat.succ_pos d)
    have hmd2 : (max d 1) ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left hmd 2
    have hquad : 2 * (max d 1) ^ 2 + 4 * (max d 1) + 2 + max d 1 ≤ 9 * (d + 1) ^ 2 := by
      nlinarith
    calc S = (s + 1) * (2 * (max d 1) ^ 2 + 4 * (max d 1) + 2) + max d 1 := rfl
      _ ≤ (s + 1) * (2 * (max d 1) ^ 2 + 4 * (max d 1) + 2) + (s + 1) * max d 1 :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left (max d 1) (Nat.succ_pos s)) _
      _ = (s + 1) * (2 * (max d 1) ^ 2 + 4 * (max d 1) + 2 + max d 1) := (Nat.mul_add _ _ _).symm
      _ ≤ (s + 1) * (9 * (d + 1) ^ 2) := Nat.mul_le_mul_left (s + 1) hquad
  refine ⟨c', hpoly, ?_, ?_⟩
  · set B := (s + 1) * (9 * (d + 1) ^ 2)
    have hS1 : 1 ≤ S := by dsimp only [S]; nlinarith [le_max_right d 1]
    have hS2 : S ^ 2 ≤ S ^ 3 := by nlinarith
    have hdS : d ≤ S ^ 3 := by
      have : d ≤ S := by dsimp only [S]; nlinarith [le_max_left d 1]
      nlinarith
    have hSB3 : S ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hS_bound 3
    nlinarith
  · have hS_le : max S 1 ≤ ((s + 1) * (d + 1) + 2) ^ 4 := by
      set X := (s + 1) * (d + 1) + 2
      have hX3 : 3 ≤ X := by dsimp only [X]; nlinarith
      have hXsq : (s + 1) * (d + 1) ^ 2 ≤ X ^ 2 := by
        dsimp only [X]; nlinarith
      have h9X2 : 9 ≤ X ^ 2 := by nlinarith
      have h1 : S ≤ X ^ 4 := by
        calc S ≤ 9 * ((s + 1) * (d + 1) ^ 2) := by linarith
          _ ≤ 9 * X ^ 2 := Nat.mul_le_mul_left 9 hXsq
          _ ≤ X ^ 2 * X ^ 2 := Nat.mul_le_mul_right (X ^ 2) h9X2
          _ = X ^ 4 := by ring
      exact max_le h1 (Nat.one_le_pow 4 X (by omega))
    have hclogS : Nat.clog 2 (max S 1) ≤ 4 * Nat.clog 2 ((s + 1) * (d + 1) + 2) := by
      have hpow : ((s + 1) * (d + 1) + 2) ^ 4 ≤
          2 ^ (4 * Nat.clog 2 ((s + 1) * (d + 1) + 2)) := by
        rw [Nat.pow_mul']
        exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 4
      exact Nat.clog_le_of_le_pow (hS_le.trans hpow)
    have hclogD : Nat.clog 2 (max d 1) ≤ Nat.clog 2 (d + 2) :=
      Nat.clog_mono_right 2 (max_le (by omega) (by omega))
    have hclogD1 : Nat.clog 2 (max (d + 1) 1) ≤ Nat.clog 2 (d + 2) :=
      Nat.clog_mono_right 2 (max_le (by omega) (by omega))
    nlinarith

end Papers.arxiv_2504_17020
