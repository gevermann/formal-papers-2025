module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Agerskov, K. Splittorff, "Quantum
   Determinant Estimation", arXiv:2504.07497, https://arxiv.org/abs/2504.07497. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07497.Contractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled Contraction Circuit (`Fig:QDE3`) and Amplitude-Balanced Repair

This module analyzes the multi-qubit controlled contraction circuit of Figure 3 (`Fig:QDE3`,
`main.tex:305–330,346–352`) in *Quantum Determinant Estimation* (`arXiv:2504.07497`), proves its
exact ancilla-zero post-selection probability and Register-1 amplitudes, constructs the
amplitude-balanced controlled repair that recovers exact probability $|\det(A)|^{2(2^t-1)}$ and
exact $t$-bit QPE on the phase of $\det(A)$, and provides a compiling counterexample witness for
`README.md ## Formalization Notes`.

## Main definitions

* `Papers.arxiv_2504_07497.controlledBranchUnitary`: general branch-controlled unitary acting on
  Register 2 and ancilla $m$ of Register 3 conditioned on bit $m$ of Register 1.
* `Papers.arxiv_2504_07497.fig3ControlledStep`, `fig3StateBeforeQFTInv`, `fig3FinalState`:
  the literal controlled circuit of Figure 3 (`Fig:QDE3`).
* `Papers.arxiv_2504_07497.balancedFig3Step`, `balancedFig3StateBeforeQFTInv`,
  `balancedFig3FinalState`: the amplitude-balanced controlled contraction circuit.

## Main results

* `Papers.arxiv_2504_07497.fig3StateBeforeQFTInv_allZero_apply`, `fig3FinalState_allZero_apply`,
  `fig3_prob_all_zero`: exact post-selected state and ancilla-zero probability of Figure 3.
* `Papers.arxiv_2504_07497.balancedFig3StateBeforeQFTInv_allZero_apply`,
  `balancedFig3_prob_and_postSelect`: exact probability $|\det(A)|^{2(2^t-1)}$ and exact $t$-bit
  QPE phase recovery for the balanced circuit.
* `Papers.arxiv_2504_07497.counterexample_fig3_prob_and_phase`: compiling witness at
  $A = \mathrm{diag}(-1/2, 1/2)$, $t = 1$.
-/

public section

namespace Papers.arxiv_2504_07497

open Matrix Finset
open scoped BigOperators Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### Exact analysis of Figure 3 (`Fig:QDE3`) and the amplitude-balanced repair -/

/-- Branch-controlled unitary on bit `m` of Register 1, acting on Register 2 and ancilla `m` of
Register 3: applies `U1` when bit `m` of `j` is `true` and `U0` when bit `m` of `j` is `false`. -/
noncomputable def controlledBranchUnitary {N : ℕ} (t : ℕ) (m : Fin t)
    (U0 U1 : Matrix.unitaryGroup ((Fin N → Fin N) × Bool) ℂ) :
    Matrix.unitaryGroup (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1 = q.1 ∧ (∀ r : Fin t, r ≠ m → p.2.2 r = q.2.2 r) then
        if p.1.val.testBit (m : ℕ) then
          (U1 : Matrix _ _ ℂ) (p.2.1, p.2.2 m) (q.2.1, q.2.2 m)
        else
          (U0 : Matrix _ _ ℂ) (p.2.1, p.2.2 m) (q.2.1, q.2.2 m)
      else 0, by
    classical
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨j, u, a⟩ ⟨j', w, c⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hjj : j = j'
    · subst hjj
      rw [Finset.sum_eq_single j]
      · by_cases hoff : ∀ r : Fin t, r ≠ m → a r = c r
        · let U : Matrix.unitaryGroup ((Fin N → Fin N) × Bool) ℂ :=
            if j.val.testBit (m : ℕ) then U1 else U0
          have hsel : ∀ (p₁ p₂ : (Fin N → Fin N) × Bool),
              (if j.val.testBit (m : ℕ) then (U1 : Matrix _ _ ℂ) p₁ p₂
                else (U0 : Matrix _ _ ℂ) p₁ p₂) = (U : Matrix _ _ ℂ) p₁ p₂ := fun p₁ p₂ ↦ by
            dsimp only [U]
            cases j.val.testBit (m : ℕ) <;> rfl
          have hsub : (∑ z : Fin N → Fin N, ∑ d : Fin t → Bool,
              (if j = j ∧ (∀ r, r ≠ m → a r = d r) then
                if j.val.testBit (m : ℕ) then (U1 : Matrix _ _ ℂ) (u, a m) (z, d m)
                else (U0 : Matrix _ _ ℂ) (u, a m) (z, d m) else 0) *
              star (if j = j ∧ (∀ r, r ≠ m → c r = d r) then
                if j.val.testBit (m : ℕ) then (U1 : Matrix _ _ ℂ) (w, c m) (z, d m)
                else (U0 : Matrix _ _ ℂ) (w, c m) (z, d m) else 0)) =
              ∑ z : Fin N → Fin N, ∑ b : Bool,
                (U : Matrix _ _ ℂ) (u, a m) (z, b) * star ((U : Matrix _ _ ℂ) (w, c m) (z, b)) := by
            refine sum_congr rfl fun z _ ↦ ?_
            have hfilt : (∑ d : Fin t → Bool,
                (if j = j ∧ (∀ r, r ≠ m → a r = d r) then
                  if j.val.testBit (m : ℕ) then (U1 : Matrix _ _ ℂ) (u, a m) (z, d m)
                  else (U0 : Matrix _ _ ℂ) (u, a m) (z, d m) else 0) *
                star (if j = j ∧ (∀ r, r ≠ m → c r = d r) then
                  if j.val.testBit (m : ℕ) then (U1 : Matrix _ _ ℂ) (w, c m) (z, d m)
                  else (U0 : Matrix _ _ ℂ) (w, c m) (z, d m) else 0)) =
                ∑ d ∈ Finset.univ.filter (fun d : Fin t → Bool ↦ ∀ r, r ≠ m → a r = d r),
                  (U : Matrix _ _ ℂ) (u, a m) (z, d m) *
                    star ((U : Matrix _ _ ℂ) (w, c m) (z, d m)) := by
              rw [Finset.sum_filter]
              refine sum_congr rfl fun d _ ↦ ?_
              by_cases hd : ∀ r, r ≠ m → a r = d r
              · have hdc : ∀ r, r ≠ m → c r = d r := fun r hr ↦ (hoff r hr).symm.trans (hd r hr)
                simp only [true_and, hsel]
                rw [ite_eq_left_iff.mpr (fun h ↦ (h hd).elim),
                  ite_eq_left_iff.mpr (fun h ↦ (h hdc).elim),
                  ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)]
              · simp only [true_and, hd, ↓reduceIte, zero_mul]
            rw [hfilt]
            refine Finset.sum_bij (fun d _ ↦ d m)
              (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
            · intro d₁ hd₁ d₂ hd₂ hdm
              funext r
              by_cases hrm : r = m
              · subst hrm; exact hdm
              · exact ((Finset.mem_filter.mp hd₁).2 r hrm).symm.trans
                  ((Finset.mem_filter.mp hd₂).2 r hrm)
            · intro b _
              refine ⟨Function.update a m b,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun r hr ↦ by simp [Function.update_of_ne hr]⟩,
                by simp⟩
          rw [hsub]
          have hpair_iff : ((j, u, a) = (j, w, c)) ↔ (u, a m) = (w, c m) := by
            simp only [Prod.mk.injEq, true_and]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 m⟩
            · intro ⟨h1, h2⟩
              refine ⟨h1, funext fun r ↦ ?_⟩
              by_cases hrm : r = m
              · subst hrm; exact h2
              · exact hoff r hrm
          rw [if_congr hpair_iff rfl rfl]
          have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) (u, a m)) (w, c m)
          simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
            Fintype.sum_prod_type] using hunit
        · have hne : (j, u, a) ≠ (j, w, c) := fun h ↦
            hoff fun r _ ↦ congrFun (congrArg (fun x ↦ x.2.2) h) r
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
          by_cases hd : ∀ r, r ≠ m → a r = d r
          · have hdc : ¬ ∀ r, r ≠ m → c r = d r := fun h ↦
              hoff fun r hr ↦ (hd r hr).trans (h r hr).symm
            simp only [true_and, hdc, ↓reduceIte, star_zero, mul_zero]
          · simp only [true_and, hd, ↓reduceIte, zero_mul]
      · intro l _ hl
        refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        simp [Ne.symm hl]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hne : (j, u, a) ≠ (j', w, c) := fun h ↦ hjj (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦
        Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hjl : j = l
      · subst hjl
        simp [Ne.symm hjj]
      · simp [hjl]⟩

/-- Action of `controlledBranchUnitary t m U0 U1` on `|j⟩ ⊗ |ASYM⟩ ⊗ |a⟩` when `a m = false` and
`U0`, `U1` preserve `|ASYM⟩` while rotating the ancilla from `|0⟩` to `α |0⟩ + β |1⟩`. -/
private theorem controlledBranchUnitary_apply_asym {N : ℕ} (t : ℕ) (m : Fin t)
    (U0 U1 : Matrix.unitaryGroup ((Fin N → Fin N) × Bool) ℂ)
    (α0 β0 α1 β1 : ℂ)
    (hU0 : Cslib.Quantum.unitaryEquiv U0
        (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false)) =
      α0 • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false) +
      β0 • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket true))
    (hU1 : Cslib.Quantum.unitaryEquiv U1
        (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false)) =
      α1 • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false) +
      β1 • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket true))
    (j : ZMod (2 ^ t)) (a : Fin t → Bool) (ham : a m = false) :
    Cslib.Quantum.unitaryEquiv (controlledBranchUnitary t m U0 U1)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket j)
          (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket a))) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket j)
        (Cslib.Quantum.prodState (asymState N)
          ((if j.val.testBit (m : ℕ) then α1 else α0) • Cslib.Quantum.ket a +
            (if j.val.testBit (m : ℕ) then β1 else β0) •
              Cslib.Quantum.ket (Function.update a m true))) := by
  ext ⟨j', u, c⟩
  rw [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type]
    simp only [controlledBranchUnitary, Matrix.of_apply, Cslib.Quantum.prodState_apply,
      Cslib.Quantum.ket_apply, ↓reduceIte, one_mul]
    have hsum_a : ∀ f : (Fin N → Fin N) → (Fin t → Bool) → ℂ,
        (∑ z : Fin N → Fin N, ∑ d : Fin t → Bool,
          f z d * ((asymState N).ofLp z * (if d = a then 1 else 0))) =
        ∑ z : Fin N → Fin N, f z a * (asymState N).ofLp z := fun f ↦ by
      refine sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro d _ hd; simp [hd]
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    rw [hsum_a]
    by_cases hjj : j' = j
    · subst hjj
      by_cases hoff : ∀ r : Fin t, r ≠ m → c r = a r
      · have hiff0 : (c m = false) ↔ c = a := by
          constructor
          · intro hcm
            funext r
            by_cases hrm : r = m
            · subst hrm; rw [hcm, ham]
            · exact hoff r hrm
          · intro hca; rw [hca, ham]
        have hiff1 : (c m = true) ↔ c = Function.update a m true := by
          constructor
          · intro hcm
            funext r
            by_cases hrm : r = m
            · subst hrm; simp [hcm]
            · simp [Function.update_of_ne hrm, hoff r hrm]
          · intro hca; simpa using congrFun hca m
        have hact : ∀ (U : Matrix.unitaryGroup ((Fin N → Fin N) × Bool) ℂ) (α β : ℂ),
            Cslib.Quantum.unitaryEquiv U
                (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false)) =
              α • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false) +
              β • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket true) →
            (∑ z : Fin N → Fin N, (U : Matrix _ _ ℂ) (u, c m) (z, false) * (asymState N).ofLp z) =
              (asymState N).ofLp u *
                (α * (if c = a then 1 else 0) + β * (if c =
                  Function.update a m true then 1 else 0)) := by
          intro U α β hU
          have h := congrFun (congrArg WithLp.ofLp hU) (u, c m)
          rw [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type_right,
            Fintype.sum_bool] at h
          simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Bool.true_eq_false,
            ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, mul_one, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
          rw [h, if_congr hiff0 rfl rfl, if_congr hiff1 rfl rfl]
          ring
        cases hbit : j'.val.testBit (m : ℕ)
        · simp only [Bool.false_eq_true, ↓reduceIte, true_and, ham, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply,
            one_mul]
          simp_rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim)]
          exact hact U0 α0 β0 hU0
        · simp only [↓reduceIte, true_and, ham, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply,
            one_mul]
          simp_rw [ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim)]
          exact hact U1 α1 β1 hU1
      · have hne_a : c ≠ a := fun h ↦ hoff fun r _ ↦ congrFun h r
        have hne_upd : c ≠ Function.update a m true := fun h ↦
          hoff fun r hr ↦ by simpa [Function.update_of_ne hr] using congrFun h r
        cases j'.val.testBit (m : ℕ) <;> simp [hoff, hne_a, hne_upd]
    · simp [hjj]
  · intro l _ hl
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, hl]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- Exact evolution of `|j⟩ ⊗ |ASYM⟩ ⊗ |0, ..., 0⟩` under a sequence of `t` branch-controlled
unitaries acting on ancillas `m = 0, ..., t - 1`. -/
private theorem controlledBranchSeq_apply_ket_asym {N : ℕ} (t : ℕ)
    (U0 U1 : Fin t → Matrix.unitaryGroup ((Fin N → Fin N) × Bool) ℂ)
    (α0 β0 α1 β1 : Fin t → ℂ)
    (hU0 : ∀ m : Fin t, Cslib.Quantum.unitaryEquiv (U0 m)
        (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false)) =
      α0 m • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false) +
      β0 m • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket true))
    (hU1 : ∀ m : Fin t, Cslib.Quantum.unitaryEquiv (U1 m)
        (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false)) =
      α1 m • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false) +
      β1 m • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket true))
    (j : ZMod (2 ^ t)) :
    Cslib.Quantum.unitaryEquiv
        (((List.finRange t).map fun m ↦ controlledBranchUnitary t m (U0 m) (U1 m)).reverse.prod)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket j)
          (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false)))) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket j)
        (Cslib.Quantum.prodState (asymState N)
          (WithLp.toLp 2 fun c : Fin t → Bool ↦
            ∏ m : Fin t,
              if j.val.testBit (m : ℕ) then (if c m then β1 m else α1 m)
              else (if c m then β0 m else α0 m))) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ t),
      Cslib.Quantum.unitaryEquiv
          ((((List.finRange t).take k).map fun m ↦
            controlledBranchUnitary t m (U0 m) (U1 m)).reverse.prod)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket j)
            (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false)))) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket j)
          (Cslib.Quantum.prodState (asymState N)
            (WithLp.toLp 2 fun c : Fin t → Bool ↦
              if ∀ r : Fin t, k ≤ r.val → c r = false then
                ∏ m ∈ Finset.univ.filter (fun m : Fin t ↦ m.val < k),
                  if j.val.testBit (m : ℕ) then (if c m then β1 m else α1 m)
                  else (if c m then β0 m else α0 m)
              else 0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.map_nil, List.reverse_nil, List.prod_nil,
        Cslib.Quantum.unitaryEquiv_one]
      congr 2
      ext c
      simp only [Cslib.Quantum.ket_apply, Nat.zero_le, forall_true_left, Nat.not_lt_zero,
        Finset.filter_false, Finset.prod_empty]
      have hiff : (c = fun _ ↦ false) ↔ ∀ r : Fin t, c r = false := funext_iff
      exact if_congr hiff rfl rfl
    | succ k ih =>
      intro hk
      let m₀ : Fin t := ⟨k, hk⟩
      have htake : (List.finRange t).take (k + 1) = (List.finRange t).take k ++ [m₀] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [m₀]
      rw [htake, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, Cslib.Quantum.unitaryEquiv_mul,
        ih (Nat.le_of_lt hk)]
      set φ_k : EuclideanSpace ℂ (Fin t → Bool) := WithLp.toLp 2 fun c : Fin t → Bool ↦
        if ∀ r : Fin t, k ≤ r.val → c r = false then
          ∏ m ∈ Finset.univ.filter (fun m : Fin t ↦ m.val < k),
            if j.val.testBit (m : ℕ) then (if c m then β1 m else α1 m)
            else (if c m then β0 m else α0 m)
        else 0
      have hdecomp : Cslib.Quantum.prodState (Cslib.Quantum.ket j)
            (Cslib.Quantum.prodState (asymState N) φ_k) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin t → Bool ↦ ∀ r : Fin t, k ≤ r.val → a r = false),
            φ_k.ofLp a • Cslib.Quantum.prodState (Cslib.Quantum.ket j)
              (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket a)) := by
        ext ⟨j', u, c⟩
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
        by_cases hc : ∀ r : Fin t, k ≤ r.val → c r = false
        · rw [Finset.sum_eq_single c]
          · simp [mul_comm]
          · intro a _ hac; simp [Ne.symm hac]
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)).elim
        · have hφ0 : φ_k.ofLp c = 0 := by simp [φ_k, hc]
          rw [hφ0, mul_zero, mul_zero]
          symm
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hne : c ≠ a := fun h ↦ hc (h ▸ (Finset.mem_filter.mp ha).2)
          simp [hne]
      rw [hdecomp, map_sum]
      have hterm : ∀ a ∈ Finset.univ.filter
          (fun a : Fin t → Bool ↦ ∀ r : Fin t, k ≤ r.val → a r = false),
          Cslib.Quantum.unitaryEquiv (controlledBranchUnitary t m₀ (U0 m₀) (U1 m₀))
            (φ_k.ofLp a • Cslib.Quantum.prodState (Cslib.Quantum.ket j)
              (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket a))) =
          φ_k.ofLp a • Cslib.Quantum.prodState (Cslib.Quantum.ket j)
            (Cslib.Quantum.prodState (asymState N)
              ((if j.val.testBit (m₀ : ℕ) then α1 m₀ else α0 m₀) • Cslib.Quantum.ket a +
                (if j.val.testBit (m₀ : ℕ) then β1 m₀ else β0 m₀) •
                  Cslib.Quantum.ket (Function.update a m₀ true))) := by
        intro a ha
        rw [map_smul]
        congr 1
        exact controlledBranchUnitary_apply_asym t m₀ (U0 m₀) (U1 m₀) (α0 m₀) (β0 m₀)
          (α1 m₀) (β1 m₀) (hU0 m₀) (hU1 m₀) j a ((Finset.mem_filter.mp ha).2 m₀ (le_refl k))
      rw [Finset.sum_congr rfl hterm]
      ext ⟨j', u, c⟩
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cslib.Quantum.prodState_apply,
        Cslib.Quantum.ket_apply]
      by_cases htail : ∀ r : Fin t, k + 1 ≤ r.val → c r = false
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h htail).elim)]
        let a₀ : Fin t → Bool := Function.update c m₀ false
        have ha₀_mem : a₀ ∈ Finset.univ.filter
            (fun a : Fin t → Bool ↦ ∀ r : Fin t, k ≤ r.val → a r = false) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_⟩
          by_cases hrm : r = m₀
          · subst hrm; simp [a₀]
          · have hr' : k + 1 ≤ r.val := by
              have : r.val ≠ k := fun h ↦ hrm (Fin.ext h)
              omega
            simp [a₀, Function.update_of_ne hrm, htail r hr']
        rw [Finset.sum_eq_single a₀]
        · have hfilt : Finset.univ.filter (fun m : Fin t ↦ m.val < k + 1) =
              insert m₀ (Finset.univ.filter (fun m : Fin t ↦ m.val < k)) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, m₀]
            omega
          have hm₀_not : m₀ ∉ Finset.univ.filter (fun m : Fin t ↦ m.val < k) := by
            simp [m₀]
          have hφ_a₀ : φ_k.ofLp a₀ =
              ∏ m ∈ Finset.univ.filter (fun m : Fin t ↦ m.val < k),
                if j.val.testBit (m : ℕ) then (if c m then β1 m else α1 m)
                else (if c m then β0 m else α0 m) := by
            dsimp only [φ_k]
            rw [ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_filter.mp ha₀_mem).2).elim)]
            refine Finset.prod_congr rfl fun m hm ↦ ?_
            have hne : m ≠ m₀ := fun h ↦ hm₀_not (h ▸ hm)
            simp [a₀, Function.update_of_ne hne]
          rw [hφ_a₀, hfilt, Finset.prod_insert hm₀_not]
          by_cases hcm : c m₀ = true
          · have hne_a : c ≠ a₀ := fun h ↦ by
              have := congrFun h m₀
              simp [a₀, hcm] at this
            have hcu : c = Function.update a₀ m₀ true := by
              funext r
              by_cases hrm : r = m₀
              · subst hrm; simp [hcm]
              · simp [a₀, Function.update_of_ne hrm]
            rw [ite_eq_right_iff.mpr (fun h ↦ (hne_a h).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hcu).elim)]
            simp only [hcm, ↓reduceIte]
            ring
          · have hcm' : c m₀ = false := Bool.eq_false_iff.mpr hcm
            have hca : c = a₀ := by
              funext r
              by_cases hrm : r = m₀
              · subst hrm; simp [a₀, hcm']
              · simp [a₀, Function.update_of_ne hrm]
            have hne_upd : c ≠ Function.update a₀ m₀ true := fun h ↦ by
              have := congrFun h m₀
              simp [hcm'] at this
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hca).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hne_upd h).elim)]
            simp only [hcm', Bool.false_eq_true, ↓reduceIte]
            ring
        · intro a ha hne
          have h1 : c ≠ a := by
            intro hca
            apply hne
            funext r
            by_cases hrm : r = m₀
            · subst hrm
              simp [a₀, (Finset.mem_filter.mp ha).2 m₀ (le_refl k)]
            · simp [a₀, Function.update_of_ne hrm, hca]
          have h2 : c ≠ Function.update a m₀ true := by
            intro hcu
            apply hne
            funext r
            by_cases hrm : r = m₀
            · subst hrm
              simp [a₀, (Finset.mem_filter.mp ha).2 m₀ (le_refl k)]
            · simp [a₀, Function.update_of_ne hrm, hcu]
          simp [h1, h2]
        · intro hnot
          exact (hnot ha₀_mem).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (htail h).elim), mul_zero, mul_zero]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have h1 : c ≠ a := fun h ↦ htail fun r hr ↦ by
          rw [h]
          exact (Finset.mem_filter.mp ha).2 r (by omega)
        have h2 : c ≠ Function.update a m₀ true := fun h ↦ htail fun r hr ↦ by
          have hne : r ≠ m₀ := fun hm ↦ by
            have : r.val = k := congrArg Fin.val hm
            omega
          rw [h, Function.update_of_ne hne]
          exact (Finset.mem_filter.mp ha).2 r (by omega)
        simp [h1, h2]
  have hfull := hprefix t (le_refl t)
  have htake : (List.finRange t).take t = List.finRange t := List.take_of_length_le (by simp)
  rw [htake] at hfull
  rw [hfull]
  congr 2
  ext c
  dsimp only
  have hvac : ∀ r : Fin t, t ≤ r.val → c r = false := fun r hr ↦ (Nat.not_lt_of_ge hr r.isLt).elim
  have hall : Finset.univ.filter (fun m : Fin t ↦ m.val < t) = Finset.univ := by
    ext m; simp
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hvac).elim), hall]

/-- Controlled application of `halmosUnitary (tensorPowerMatrix (A ^ 2^m))` on bit `m` of
Register 1, acting on Register 2 and ancilla `m` of Register 3 (`Fig:QDE3`, `main.tex:314-326`). -/
noncomputable def fig3ControlledStep {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsContraction A)
    (t : ℕ) (m : Fin t) :
    Matrix.unitaryGroup (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) ℂ :=
  controlledBranchUnitary t m 1
    (halmosUnitary (tensorPowerMatrix (A ^ (2 ^ (m : ℕ)))) (hA.pow _).tensorPower)

/-- The state of the literal Figure 3 (`Fig:QDE3`, `main.tex:305-330`) circuit before `QFT⁻¹`. -/
noncomputable def fig3StateBeforeQFTInv {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  let init : EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) :=
    Cslib.Quantum.prodState
      (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0))
      (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false)))
  Cslib.Quantum.unitaryEquiv
    (((List.finRange t).map (fig3ControlledStep A hA t)).reverse.prod) init

/-- The final state of the literal Figure 3 (`Fig:QDE3`) circuit after `QFT⁻¹` on Register 1. -/
noncomputable def fig3FinalState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ t))⁻¹)
    (fig3StateBeforeQFTInv A hA t)

/-- Helper: product of `c ^ (2^m)` over set bits of `j : ZMod (2 ^ t)` equals `c ^ j.val`. -/
private theorem prod_pow_two_pow_testBit {R : Type*} [CommMonoid R] (c : R) (t : ℕ)
    (j : ZMod (2 ^ t)) :
    (∏ m : Fin t, if j.val.testBit (m : ℕ) then c ^ (2 ^ (m : ℕ)) else 1) = c ^ j.val := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have h1 : ∀ m : Fin t, (if j.val.testBit (m : ℕ) then c ^ (2 ^ (m : ℕ)) else 1) =
      c ^ (if j.val.testBit (m : ℕ) then 2 ^ (m : ℕ) else 0) := fun m ↦ by
    cases j.val.testBit (m : ℕ) <;> simp
  simp_rw [h1]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← bitStringToNat_eq_sum]
  exact bitStringToNat_testBit (ZMod.val_lt j)

/-- Exact amplitude of the literal Figure 3 state before `QFT⁻¹` when all `t` ancillas in
Register 3 are `0`: amplitude at `|j⟩ ⊗ |u⟩ ⊗ |0, ..., 0⟩` is
`2^{-t/2} · (det A)^j · |ASYM⟩_u`. -/
theorem fig3StateBeforeQFTInv_allZero_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) (j : ZMod (2 ^ t)) (u : Fin N → Fin N) :
    (fig3StateBeforeQFTInv A hA t).ofLp (j, u, fun _ ↦ false) =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) * A.det ^ j.val * (asymState N).ofLp u := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [fig3StateBeforeQFTInv]
  have hinit : Cslib.Quantum.prodState
        (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0))
        (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false))) =
      ∑ l : ZMod (2 ^ t), (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
        Cslib.Quantum.prodState (Cslib.Quantum.ket l)
          (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false))) := by
    ext ⟨l', w, c⟩
    simp only [Cslib.Quantum.prodState_apply, qft_ket_zero_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
    rw [Finset.sum_eq_single l']
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hinit, map_sum]
  have hterm : ∀ l : ZMod (2 ^ t),
      Cslib.Quantum.unitaryEquiv (((List.finRange t).map (fig3ControlledStep A hA t)).reverse.prod)
        ((((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
          Cslib.Quantum.prodState (Cslib.Quantum.ket l)
            (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false)))) =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
        Cslib.Quantum.prodState (Cslib.Quantum.ket l)
          (Cslib.Quantum.prodState (asymState N)
            (WithLp.toLp 2 fun c : Fin t → Bool ↦
              ∏ m : Fin t,
                if l.val.testBit (m : ℕ) then
                  if c m then ((Real.sqrt (1 - ‖(A ^ (2 ^ (m : ℕ))).det‖ ^ 2) : ℝ) : ℂ)
                  else (A ^ (2 ^ (m : ℕ))).det
                else if c m then 0 else 1)) := by
    intro l
    rw [map_smul]
    congr 1
    exact controlledBranchSeq_apply_ket_asym t
      (fun _ ↦ 1)
      (fun m ↦ halmosUnitary (tensorPowerMatrix (A ^ (2 ^ (m : ℕ)))) (hA.pow _).tensorPower)
      (fun _ ↦ 1) (fun _ ↦ 0)
      (fun m ↦ (A ^ (2 ^ (m : ℕ))).det)
      (fun m ↦ ((Real.sqrt (1 - ‖(A ^ (2 ^ (m : ℕ))).det‖ ^ 2) : ℝ) : ℂ))
      (fun _ ↦ by simp)
      (fun m ↦ halmosUnitary_tensorPower_asymState (A ^ (2 ^ (m : ℕ))) (hA.pow _)) l
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_mul, Bool.false_eq_true, Matrix.det_pow]
    rw [prod_pow_two_pow_testBit A.det t j]
    ring
  · intro l _ hl
    simp [Ne.symm hl]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- Exact amplitude of the literal Figure 3 final state (after `QFT⁻¹` on Register 1) when all `t`
ancillas in Register 3 are `0`. -/
theorem fig3FinalState_allZero_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) (k : ZMod (2 ^ t)) (u : Fin N → Fin N) :
    (fig3FinalState A hA t).ofLp (k, u, fun _ ↦ false) =
      ((1 / (2 ^ t : ℂ)) *
        ∑ j : ZMod (2 ^ t),
          Complex.exp (-(2 * π * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ t : ℕ))) *
            A.det ^ j.val) * (asymState N).ofLp u := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [fig3FinalState, Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  have hsum : (∑ j : ZMod (2 ^ t), ∑ p : (Fin N → Fin N) × (Fin t → Bool),
      (Cslib.Quantum.onFirst (κ := (Fin N → Fin N) × (Fin t → Bool))
          ((Cslib.Quantum.qft (2 ^ t))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ t)) ℂ)).1
        (k, u, fun _ ↦ false) (j, p) * (fig3StateBeforeQFTInv A hA t).ofLp (j, p)) =
      ∑ j : ZMod (2 ^ t),
        (((Cslib.Quantum.qft (2 ^ t))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ t)) ℂ) :
          Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ) k j *
          (fig3StateBeforeQFTInv A hA t).ofLp (j, u, fun _ ↦ false) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (u, fun _ ↦ false)]
    · simp [Cslib.Quantum.onFirst_apply]
    · intro p _ hp
      simp [Cslib.Quantum.onFirst_apply, Ne.symm hp]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [qft_inv_apply, fig3StateBeforeQFTInv_allZero_apply]
  have hsqrt : (Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) =
      1 / (2 ^ t : ℂ) := by
    have h1 : (Real.sqrt (2 ^ t : ℕ) : ℝ) = Real.sqrt (2 ^ t) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity), one_div]
    push_cast
    rfl
  rw [div_eq_mul_inv]
  calc Complex.exp (-(2 * ↑π * Complex.I * ↑k.val * ↑j.val / ((2 ^ t : ℕ) : ℂ))) *
        (Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ *
        ((((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) * A.det ^ j.val * (asymState N).ofLp u)
      = ((Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-(2 * ↑π * Complex.I * ↑k.val * ↑j.val / ((2 ^ t : ℕ) : ℂ))) *
            A.det ^ j.val) * (asymState N).ofLp u := by ring
    _ = _ := by rw [hsqrt]

/-- Applying `onFirst V` preserves the squared norm of any fixed second-register slice. -/
private theorem sum_norm_sq_onFirst_slice {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : Matrix.unitaryGroup ι ℂ) (Ψ : EuclideanSpace ℂ (ι × κ))
    (k₀ : κ) :
    ∑ i : ι, ‖(Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst V) Ψ).ofLp (i, k₀)‖ ^ 2 =
      ∑ i : ι, ‖Ψ.ofLp (i, k₀)‖ ^ 2 := by
  let φ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ Ψ.ofLp (i, k₀)
  have hslice : ∀ i : ι,
      (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst V) Ψ).ofLp (i, k₀) =
        (Cslib.Quantum.unitaryEquiv V φ).ofLp i := fun i ↦ by
    rw [Cslib.Quantum.unitaryEquiv_apply, Cslib.Quantum.unitaryEquiv_apply,
      Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply]
  simp_rw [hslice]
  rw [← EuclideanSpace.norm_sq_eq, (Cslib.Quantum.unitaryEquiv V).norm_map,
    EuclideanSpace.norm_sq_eq]

/-- Algebraic factorization `2^{-t} ∑_{j < 2^t} r^{2j} = ∏_{m < t} (1 + r^{2^{m+1}}) / 2`. -/
private theorem avg_geom_pow_eq_prod (r : ℝ) (t : ℕ) :
    (1 / (2 ^ t : ℝ)) * ∑ j : ZMod (2 ^ t), r ^ (2 * j.val) =
      ∏ m : Fin t, (1 + r ^ (2 ^ ((m : ℕ) + 1))) / 2 := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hbij : ∑ j : ZMod (2 ^ t), r ^ (2 * j.val) = ∑ n ∈ Finset.range (2 ^ t), r ^ (2 * n) := by
    refine Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
      (fun j₁ _ j₂ _ h ↦ ZMod.val_injective (2 ^ t) h) ?_ (fun _ _ ↦ rfl)
    intro n hn
    exact ⟨(n : ZMod (2 ^ t)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
  rw [hbij, Fin.prod_univ_eq_prod_range (fun m ↦ (1 + r ^ (2 ^ (m + 1))) / 2) t]
  have haux : ∀ k : ℕ, (1 / (2 ^ k : ℝ)) * ∑ n ∈ Finset.range (2 ^ k), r ^ (2 * n) =
      ∏ m ∈ Finset.range k, (1 + r ^ (2 ^ (m + 1))) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      have hsplit : ∑ n ∈ Finset.range (2 ^ (k + 1)), r ^ (2 * n) =
          (∑ n ∈ Finset.range (2 ^ k), r ^ (2 * n)) +
            (∑ n ∈ Finset.range (2 ^ k), r ^ (2 * (n + 2 ^ k))) := by
        rw [pow_succ, mul_two, Finset.sum_range_add]
        congr 1
        refine sum_congr rfl fun n _ ↦ by rw [add_comm]
      have hshift : ∑ n ∈ Finset.range (2 ^ k), r ^ (2 * (n + 2 ^ k)) =
          r ^ (2 ^ (k + 1)) * ∑ n ∈ Finset.range (2 ^ k), r ^ (2 * n) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [← pow_add]
        congr 1
        rw [pow_succ']
        ring
      rw [hsplit, hshift]
      have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
      rw [hpow]
      ring
  exact haux t

/-- **Section 7, exact Figure 3 ancilla-zero probability**:
In the literal controlled circuit of Figure 3 (`Fig:QDE3`, `main.tex:305-330`), the probability of
measuring `0, ..., 0` across all `t` ancillas in Register 3 is
`2^{-t} ∑_{j = 0}^{2^t - 1} |det(A)|^{2j} = ∏_{m = 0}^{t - 1} (1 + |det(A)|^{2^{m+1}}) / 2`
(and is always at least `2^{-t}`, even when `det(A) = 0`). -/
theorem fig3_prob_all_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsContraction A) (t : ℕ) :
    Cslib.Quantum.measureProb (fig3FinalState A hA t)
        (Finset.univ.filter fun p : ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool) ↦
          p.2.2 = fun _ ↦ false) =
      (1 / (2 ^ t : ℝ)) * ∑ j : ZMod (2 ^ t), ‖A.det‖ ^ (2 * j.val) ∧
    (1 / (2 ^ t : ℝ)) * ∑ j : ZMod (2 ^ t), ‖A.det‖ ^ (2 * j.val) =
      ∏ m : Fin t, (1 + ‖A.det‖ ^ (2 ^ ((m : ℕ) + 1))) / 2 := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  refine ⟨?_, avg_geom_pow_eq_prod ‖A.det‖ t⟩
  rw [Cslib.Quantum.measureProb, Finset.sum_filter, Fintype.sum_prod_type]
  have hreidx : (∑ k : ZMod (2 ^ t), ∑ p : (Fin N → Fin N) × (Fin t → Bool),
      if p.2 = fun _ ↦ false then ‖(fig3FinalState A hA t).ofLp (k, p)‖ ^ 2 else 0) =
      ∑ u : Fin N → Fin N, ∑ k : ZMod (2 ^ t),
        ‖(fig3FinalState A hA t).ofLp (k, u, fun _ ↦ false)‖ ^ 2 := by
    have h1 : ∀ k : ZMod (2 ^ t),
        (∑ p : (Fin N → Fin N) × (Fin t → Bool),
          if p.2 = fun _ ↦ false then ‖(fig3FinalState A hA t).ofLp (k, p)‖ ^ 2 else 0) =
        ∑ u : Fin N → Fin N, ‖(fig3FinalState A hA t).ofLp (k, u, fun _ ↦ false)‖ ^ 2 := by
      intro k
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single (fun _ : Fin t ↦ false)]
      · simp
      · intro c _ hc; simp [hc]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hreidx]
  have hisom : ∀ u : Fin N → Fin N,
      ∑ k : ZMod (2 ^ t), ‖(fig3FinalState A hA t).ofLp (k, u, fun _ ↦ false)‖ ^ 2 =
        ∑ j : ZMod (2 ^ t), ‖(fig3StateBeforeQFTInv A hA t).ofLp (j, u, fun _ ↦ false)‖ ^ 2 := by
    intro u
    exact sum_norm_sq_onFirst_slice (Cslib.Quantum.qft (2 ^ t))⁻¹
      (fig3StateBeforeQFTInv A hA t) (u, fun _ ↦ false)
  simp_rw [hisom, fig3StateBeforeQFTInv_allZero_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j : ZMod (2 ^ t),
      ∑ u : Fin N → Fin N,
        ‖(((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) * A.det ^ j.val * (asymState N).ofLp u‖ ^ 2 =
      (1 / (2 ^ t : ℝ)) * ‖A.det‖ ^ (2 * j.val) := by
    intro j
    have hsqrt_sq : ‖(((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / (2 ^ t : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
        one_div]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, hsqrt_sq, norm_pow]
    rw [← EuclideanSpace.norm_sq_eq, norm_asymState, one_pow, mul_one, ← pow_mul, mul_comm j.val 2]
  simp_rw [hterm, ← Finset.mul_sum]

/-! ### Amplitude-balanced controlled contraction QDE (repaired Figure 3) -/

/-- Balanced controlled step on bit `m` of Register 1, Register 2, and ancilla `m` of Register 3:
applies `U(|A^{2^m}|^{⊗ N})` when bit `m` is `0` and `U((A^{2^m})^{⊗ N})` when bit `m` is `1`. -/
noncomputable def balancedFig3Step {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsContraction A)
    (t : ℕ) (m : Fin t) :
    Matrix.unitaryGroup (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) ℂ :=
  let Am := A ^ (2 ^ (m : ℕ))
  let hAm : IsContraction Am := hA.pow _
  controlledBranchUnitary t m
    (halmosUnitary (tensorPowerMatrix (CFC.sqrt (Amᴴ * Am)))
      hAm.abs_isContraction_and_det.1.tensorPower)
    (halmosUnitary (tensorPowerMatrix Am) hAm.tensorPower)

/-- State before `QFT⁻¹` in the amplitude-balanced controlled contraction circuit. -/
noncomputable def balancedFig3StateBeforeQFTInv {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  let init : EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) :=
    Cslib.Quantum.prodState
      (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0))
      (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false)))
  Cslib.Quantum.unitaryEquiv
    (((List.finRange t).map (balancedFig3Step A hA t)).reverse.prod) init

/-- Final state (after `QFT⁻¹` on Register 1) of the amplitude-balanced controlled contraction
circuit. -/
noncomputable def balancedFig3FinalState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool)) :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ t))⁻¹)
    (balancedFig3StateBeforeQFTInv A hA t)

/-- Exact amplitude of the balanced contraction QDE circuit before `QFT⁻¹` when all `t` ancillas
in Register 3 are `0`: if `det(A) = ‖det(A)‖ · exp(i φ)`, then every basis state `|j⟩` receives
equal magnitude `‖det(A)‖^{2^t - 1}` and exact phase `exp(i φ j)`. -/
theorem balancedFig3StateBeforeQFTInv_allZero_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) (φ : ℝ)
    (hpolar : A.det = (‖A.det‖ : ℂ) * Complex.exp (Complex.I * φ))
    (j : ZMod (2 ^ t)) (u : Fin N → Fin N) :
    (balancedFig3StateBeforeQFTInv A hA t).ofLp (j, u, fun _ ↦ false) =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) * ((‖A.det‖ : ℂ) ^ (2 ^ t - 1)) *
        Complex.exp (Complex.I * (φ : ℂ) * (j.val : ℂ)) * (asymState N).ofLp u := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [balancedFig3StateBeforeQFTInv]
  have hinit : Cslib.Quantum.prodState
        (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0))
        (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false))) =
      ∑ l : ZMod (2 ^ t), (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
        Cslib.Quantum.prodState (Cslib.Quantum.ket l)
          (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false))) := by
    ext ⟨l', w, c⟩
    simp only [Cslib.Quantum.prodState_apply, qft_ket_zero_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
    rw [Finset.sum_eq_single l']
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hinit, map_sum]
  have hterm : ∀ l : ZMod (2 ^ t),
      Cslib.Quantum.unitaryEquiv (((List.finRange t).map (balancedFig3Step A hA t)).reverse.prod)
        ((((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
          Cslib.Quantum.prodState (Cslib.Quantum.ket l)
            (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket (fun _ : Fin t ↦ false)))) =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
        Cslib.Quantum.prodState (Cslib.Quantum.ket l)
          (Cslib.Quantum.prodState (asymState N)
            (WithLp.toLp 2 fun c : Fin t → Bool ↦
              ∏ m : Fin t,
                if l.val.testBit (m : ℕ) then
                  if c m then ((Real.sqrt (1 - ‖(A ^ (2 ^ (m : ℕ))).det‖ ^ 2) : ℝ) : ℂ)
                  else (A ^ (2 ^ (m : ℕ))).det
                else
                  if c m then
                    ((Real.sqrt (1 - ‖(CFC.sqrt ((A ^ (2 ^ (m : ℕ)))ᴴ *
                      (A ^ (2 ^ (m : ℕ))))).det‖ ^ 2) : ℝ) : ℂ)
                  else (CFC.sqrt ((A ^ (2 ^ (m : ℕ)))ᴴ * (A ^ (2 ^ (m : ℕ))))).det)) := by
    intro l
    rw [map_smul]
    congr 1
    exact controlledBranchSeq_apply_ket_asym t
      (fun m ↦ halmosUnitary (tensorPowerMatrix (CFC.sqrt ((A ^ (2 ^ (m : ℕ)))ᴴ *
        (A ^ (2 ^ (m : ℕ)))))) (hA.pow _).abs_isContraction_and_det.1.tensorPower)
      (fun m ↦ halmosUnitary (tensorPowerMatrix (A ^ (2 ^ (m : ℕ)))) (hA.pow _).tensorPower)
      (fun m ↦ (CFC.sqrt ((A ^ (2 ^ (m : ℕ)))ᴴ * (A ^ (2 ^ (m : ℕ))))).det)
      (fun m ↦ ((Real.sqrt (1 - ‖(CFC.sqrt ((A ^ (2 ^ (m : ℕ)))ᴴ *
        (A ^ (2 ^ (m : ℕ))))).det‖ ^ 2) : ℝ) : ℂ))
      (fun m ↦ (A ^ (2 ^ (m : ℕ))).det)
      (fun m ↦ ((Real.sqrt (1 - ‖(A ^ (2 ^ (m : ℕ))).det‖ ^ 2) : ℝ) : ℂ))
      (fun m ↦ halmosUnitary_tensorPower_asymState _ (hA.pow _).abs_isContraction_and_det.1)
      (fun m ↦ halmosUnitary_tensorPower_asymState _ (hA.pow _)) l
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_mul, Bool.false_eq_true]
    have hfactor : ∀ m : Fin t,
        (if j.val.testBit (m : ℕ) then (A ^ (2 ^ (m : ℕ))).det
          else (CFC.sqrt ((A ^ (2 ^ (m : ℕ)))ᴴ * (A ^ (2 ^ (m : ℕ))))).det) =
        ((‖A.det‖ : ℂ) ^ (2 ^ (m : ℕ))) *
          (if j.val.testBit (m : ℕ) then Complex.exp (Complex.I * φ) ^ (2 ^ (m : ℕ)) else 1) := by
      intro m
      have hdet_abs := (hA.pow (2 ^ (m : ℕ))).abs_isContraction_and_det.2
      rw [Matrix.det_pow, norm_pow, Complex.ofReal_pow] at hdet_abs
      rw [hdet_abs, Matrix.det_pow, hpolar, mul_pow]
      cases j.val.testBit (m : ℕ) <;> simp
    simp_rw [hfactor, Finset.prod_mul_distrib]
    have hgeom : ∏ m : Fin t, (‖A.det‖ : ℂ) ^ (2 ^ (m : ℕ)) = (‖A.det‖ : ℂ) ^ (2 ^ t - 1) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum_pow : ∀ k : ℕ, ∑ m : Fin k, 2 ^ (m : ℕ) = 2 ^ k - 1 := by
        intro k
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ 2 ^ m) k]
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
      exact hsum_pow t
    rw [hgeom, prod_pow_two_pow_testBit, ← Complex.exp_nat_mul]
    have hcomm : (j.val : ℂ) * (Complex.I * (φ : ℂ)) = Complex.I * (φ : ℂ) * (j.val : ℂ) := by ring
    rw [hcomm]
    ring
  · intro l _ hl
    simp [Ne.symm hl]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- **Repaired Figure 3 Theorem (exact Eq. `main.tex:347-351` and exact `t`-bit QPE phase
recovery)**:
In the amplitude-balanced controlled contraction circuit `balancedFig3FinalState A hA t`:
1. The probability of measuring `0, ..., 0` across all `t` ancillas in Register 3 is literally
   `|det(A)|^{2(2^t - 1)}`.
2. Whenever `det(A) = |det(A)| · exp(i φ)`, the unnormalized all-zero-ancilla slice equals
   `|det(A)|^{2^t - 1} · (qpeRegisterState t φ ⊗ |ASYM⟩)`, so for `det(A) ≠ 0` the normalized
   post-selected Register-1 state is literally `qpeRegisterState t φ`. -/
theorem balancedFig3_prob_and_postSelect {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (t : ℕ) (φ : ℝ)
    (hpolar : A.det = (‖A.det‖ : ℂ) * Complex.exp (Complex.I * φ)) :
    (∀ k u, (balancedFig3FinalState A hA t).ofLp (k, u, fun _ ↦ false) =
      ((‖A.det‖ : ℂ) ^ (2 ^ t - 1)) *
        (Cslib.Quantum.prodState (qpeRegisterState t φ) (asymState N)).ofLp (k, u)) ∧
    Cslib.Quantum.measureProb (balancedFig3FinalState A hA t)
        (Finset.univ.filter fun p : ZMod (2 ^ t) × (Fin N → Fin N) × (Fin t → Bool) ↦
          p.2.2 = fun _ ↦ false) =
      ‖A.det‖ ^ (2 * (2 ^ t - 1)) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hslice : ∀ k u, (balancedFig3FinalState A hA t).ofLp (k, u, fun _ ↦ false) =
      ((‖A.det‖ : ℂ) ^ (2 ^ t - 1)) *
        (Cslib.Quantum.prodState (qpeRegisterState t φ) (asymState N)).ofLp (k, u) := by
    intro k u
    rw [balancedFig3FinalState, Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct,
      Fintype.sum_prod_type]
    have hsum : (∑ j : ZMod (2 ^ t), ∑ p : (Fin N → Fin N) × (Fin t → Bool),
        (Cslib.Quantum.onFirst (κ := (Fin N → Fin N) × (Fin t → Bool))
            ((Cslib.Quantum.qft (2 ^ t))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ t)) ℂ)).1
          (k, u, fun _ ↦ false) (j, p) *
          (balancedFig3StateBeforeQFTInv A hA t).ofLp (j, p)) =
        ∑ j : ZMod (2 ^ t),
          (((Cslib.Quantum.qft (2 ^ t))⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ t)) ℂ) :
            Matrix (ZMod (2 ^ t)) (ZMod (2 ^ t)) ℂ) k j *
            (balancedFig3StateBeforeQFTInv A hA t).ofLp (j, u, fun _ ↦ false) := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (u, fun _ ↦ false)]
      · simp [Cslib.Quantum.onFirst_apply]
      · intro p _ hp; simp [Cslib.Quantum.onFirst_apply, Ne.symm hp]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum, Cslib.Quantum.prodState_apply, qpeRegisterState_apply]
    dsimp only
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [qft_inv_apply, balancedFig3StateBeforeQFTInv_allZero_apply A hA t φ hpolar]
    have hsqrt : (Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) =
        1 / (2 ^ t : ℂ) := by
      have h1 : (Real.sqrt (2 ^ t : ℕ) : ℝ) = Real.sqrt (2 ^ t) := by push_cast; rfl
      rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by positivity), one_div]
      push_cast
      rfl
    rw [div_eq_mul_inv]
    calc Complex.exp (-(2 * ↑π * Complex.I * ↑k.val * ↑j.val / ((2 ^ t : ℕ) : ℂ))) *
          (Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ *
          ((((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) * (‖A.det‖ : ℂ) ^ (2 ^ t - 1) *
            Complex.exp (Complex.I * ↑φ * ↑j.val) * (asymState N).ofLp u)
        = (‖A.det‖ : ℂ) ^ (2 ^ t - 1) *
            (((Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ↑φ * ↑j.val) *
                Complex.exp (-(2 * ↑π * Complex.I * ↑k.val * ↑j.val / ((2 ^ t : ℕ) : ℂ))))) *
            (asymState N).ofLp u := by ring
      _ = _ := by
          rw [hsqrt, ← Complex.exp_add]
          have harg : Complex.I * (φ : ℂ) * (j.val : ℂ) +
              -(2 * (π : ℂ) * Complex.I * (k.val : ℂ) * (j.val : ℂ) / ((2 ^ t : ℕ) : ℂ)) =
              Complex.I * ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (j.val : ℂ) := by
            push_cast
            ring
          rw [harg]
          ring
  refine ⟨hslice, ?_⟩
  rw [Cslib.Quantum.measureProb, Finset.sum_filter, Fintype.sum_prod_type]
  have hreidx : (∑ k : ZMod (2 ^ t), ∑ p : (Fin N → Fin N) × (Fin t → Bool),
      if p.2 = fun _ ↦ false then ‖(balancedFig3FinalState A hA t).ofLp (k, p)‖ ^ 2 else 0) =
      ∑ u : Fin N → Fin N, ∑ k : ZMod (2 ^ t),
        ‖(balancedFig3FinalState A hA t).ofLp (k, u, fun _ ↦ false)‖ ^ 2 := by
    have h1 : ∀ k : ZMod (2 ^ t),
        (∑ p : (Fin N → Fin N) × (Fin t → Bool),
          if p.2 = fun _ ↦ false then ‖(balancedFig3FinalState A hA t).ofLp (k, p)‖ ^ 2 else 0) =
        ∑ u : Fin N → Fin N, ‖(balancedFig3FinalState A hA t).ofLp (k, u, fun _ ↦ false)‖ ^ 2 := by
      intro k
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single (fun _ : Fin t ↦ false)]
      · simp
      · intro c _ hc; simp [hc]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hreidx]
  have hisom : ∀ u : Fin N → Fin N,
      ∑ k : ZMod (2 ^ t), ‖(balancedFig3FinalState A hA t).ofLp (k, u, fun _ ↦ false)‖ ^ 2 =
        ∑ j : ZMod (2 ^ t),
          ‖(balancedFig3StateBeforeQFTInv A hA t).ofLp (j, u, fun _ ↦ false)‖ ^ 2 := by
    intro u
    exact sum_norm_sq_onFirst_slice (Cslib.Quantum.qft (2 ^ t))⁻¹
      (balancedFig3StateBeforeQFTInv A hA t) (u, fun _ ↦ false)
  simp_rw [hisom, balancedFig3StateBeforeQFTInv_allZero_apply A hA t φ hpolar]
  rw [Finset.sum_comm]
  have hterm : ∀ j : ZMod (2 ^ t),
      ∑ u : Fin N → Fin N,
        ‖(((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) * (‖A.det‖ : ℂ) ^ (2 ^ t - 1) *
          Complex.exp (Complex.I * ↑φ * ↑j.val) * (asymState N).ofLp u‖ ^ 2 =
      (1 / (2 ^ t : ℝ)) * ‖A.det‖ ^ (2 * (2 ^ t - 1)) := by
    intro j
    have hsqrt_sq : ‖(((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / (2 ^ t : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
        one_div]
    have hexp_norm : ‖Complex.exp (Complex.I * (φ : ℂ) * (j.val : ℂ))‖ = 1 := by
      have : Complex.I * (φ : ℂ) * (j.val : ℂ) = ((φ * (j.val : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hdet_norm : ‖(‖A.det‖ : ℂ) ^ (2 ^ t - 1)‖ ^ 2 = ‖A.det‖ ^ (2 * (2 ^ t - 1)) := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        ← pow_mul, mul_comm]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, hsqrt_sq, hexp_norm, hdet_norm, mul_one]
    rw [← EuclideanSpace.norm_sq_eq, norm_asymState, one_pow, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  have h2t : (2 ^ t : ℝ) ≠ 0 := by positivity
  field_simp [h2t]

/-! ### Compiling witness for Formalization Note 2 -/

/-- **Formalization Note 2 Counterexample (`main.tex:305-330,346-352`, Figure 3 & Eq. `347-351`)**:
For the `2 × 2` invertible contraction `A = diag(-1/2, 1/2)` with `t = 1`:
* `A` is a contraction with `det(A) = -1/4 ≠ 0` and exact `1`-bit phase `φ = π`
  (`det A = |det A| e^{iπ}`);
* in the literal controlled circuit of Figure 3 (`fig3FinalState A hA 1`), the ancilla-zero
  probability is `17 / 32 ≠ 1 / 16 = |det(A)|^{2(2^1 - 1)}`, and conditional on ancilla `0`,
  Register 1 assigns nonzero probability (`9 / 34`) to the wrong bit `k = 0`;
* in the amplitude-balanced circuit `balancedFig3FinalState A hA 1`, the ancilla-zero probability
  is literally `1 / 16 = |det(A)|^{2(2^1 - 1)}` and the wrong-bit amplitude at `k = 0` is `0`. -/
theorem counterexample_fig3_prob_and_phase :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsContraction A),
      A.det = -(1 / 4 : ℂ) ∧
      A.det = (‖A.det‖ : ℂ) * Complex.exp (Complex.I * π) ∧
      Cslib.Quantum.measureProb (fig3FinalState A hA 1)
          (Finset.univ.filter fun p : ZMod 2 × (Fin 2 → Fin 2) × (Fin 1 → Bool) ↦
            p.2.2 = fun _ ↦ false) = 17 / 32 ∧
      ‖A.det‖ ^ (2 * (2 ^ 1 - 1)) = 1 / 16 ∧
      (∑ u : Fin 2 → Fin 2, ‖(fig3FinalState A hA 1).ofLp (0, u, fun _ ↦ false)‖ ^ 2) = 9 / 64 ∧
      Cslib.Quantum.measureProb (balancedFig3FinalState A hA 1)
          (Finset.univ.filter fun p : ZMod 2 × (Fin 2 → Fin 2) × (Fin 1 → Bool) ↦
            p.2.2 = fun _ ↦ false) = 1 / 16 ∧
      ∀ u : Fin 2 → Fin 2, (balancedFig3FinalState A hA 1).ofLp (0, u, fun _ ↦ false) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦
    if i = 0 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)
  have hA : IsContraction A := by
    rw [isContraction_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hdetA : A.det = -(1 / 4 : ℂ) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hnormA : ‖A.det‖ = 1 / 4 := by
    rw [hdetA]
    norm_num
  have hpolar : A.det = (‖A.det‖ : ℂ) * Complex.exp (Complex.I * π) := by
    rw [hnormA, hdetA, mul_comm Complex.I (π : ℂ), Complex.exp_pi_mul_I]
    norm_num
  have hsum2R : ∀ f : ZMod (2 ^ 1) → ℝ, ∑ j : ZMod (2 ^ 1), f j = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod (2 ^ 1)) ≠ 1)]
  have hsum2C : ∀ f : ZMod (2 ^ 1) → ℂ, ∑ j : ZMod (2 ^ 1), f j = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod (2 ^ 1)) ≠ 1)]
  have hv0 : (0 : ZMod (2 ^ 1)).val = 0 := rfl
  have hv1 : (1 : ZMod (2 ^ 1)).val = 1 := rfl
  refine ⟨A, hA, hdetA, hpolar, ?_, ?_, ?_, ?_, ?_⟩
  · have hprob := (fig3_prob_all_zero A hA 1).1
    change Cslib.Quantum.measureProb (fig3FinalState A hA 1)
        (Finset.univ.filter fun p : ZMod (2 ^ 1) × (Fin 2 → Fin 2) × (Fin 1 → Bool) ↦
          p.2.2 = fun _ ↦ false) = 17 / 32
    rw [hprob, hsum2R, hv0, hv1, hnormA]
    norm_num
  · rw [hnormA]
    norm_num
  · have hterm : ∀ u : Fin 2 → Fin 2,
        (fig3FinalState A hA 1).ofLp (0, u, fun _ ↦ false) =
          (3 / 8 : ℂ) * (asymState 2).ofLp u := by
      intro u
      rw [fig3FinalState_allZero_apply A hA 1 0 u, hsum2C, hv0, hv1, hdetA]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero,
        Complex.exp_zero, pow_zero, one_mul, pow_one]
      norm_num
    simp_rw [hterm, norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq,
      norm_asymState, one_pow, mul_one]
    norm_num
  · have hbal := (balancedFig3_prob_and_postSelect A hA 1 π hpolar).2
    change Cslib.Quantum.measureProb (balancedFig3FinalState A hA 1)
        (Finset.univ.filter fun p : ZMod (2 ^ 1) × (Fin 2 → Fin 2) × (Fin 1 → Bool) ↦
          p.2.2 = fun _ ↦ false) = 1 / 16
    rw [hbal, hnormA]
    norm_num
  · intro u
    have hbal := (balancedFig3_prob_and_postSelect A hA 1 π hpolar).1 0 u
    rw [hbal, Cslib.Quantum.prodState_apply]
    have hreg0 : (qpeRegisterState 1 π).ofLp 0 = 0 := by
      rw [qpeRegisterState_apply, hsum2C, hv0, hv1]
      simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero,
        Complex.exp_zero, Nat.cast_one, mul_one, mul_comm Complex.I (π : ℂ),
        Complex.exp_pi_mul_I]
      norm_num
    simp [hreg0]

end Papers.arxiv_2504_07497
