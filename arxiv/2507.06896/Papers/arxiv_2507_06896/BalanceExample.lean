module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Balance Counterexample and Asymptotic Counting Inequality

This module formalizes Example 2 and Lemma 2 from Section 4 (Balance) of
`samplepaper.tex` (`arXiv:2507.06896`, lines 383–463) strictly under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_06896.example_surjective_not_balanced`: explicit binary radius-`1` NUCA
  that is surjective yet fails to be balanced (`6 ≠ 4` preimages on `D = {0}`).
* `Papers.arxiv_2507_06896.ineq2`, `Papers.arxiv_2507_06896.ineq2_nat`: asymptotic counting
  inequality `((s ^ n - 1) ^ m) * s ^ (k - n * m) < s ^ (k - 2 * r)` in integer and natural-number
  exponents.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 4,
Example 2 and Lemma `ineq2`).
-/

public section

namespace Papers.arxiv_2507_06896

/-! ### Example 2: A surjective non-balanced NUCA -/

section Example2

private def ex2PosAux (c : ℤ → ZMod 2) : ℕ → ZMod 2 × ZMod 2
  | 0 => (c 0, 0)
  | k + 1 =>
    let p := ex2PosAux c k
    (p.2, c ((k + 1 : ℕ) : ℤ) + p.2 + p.1)

private def ex2Pos (c : ℤ → ZMod 2) (n : ℕ) : ZMod 2 :=
  (ex2PosAux c n).1

private lemma ex2Pos_zero (c : ℤ → ZMod 2) : ex2Pos c 0 = c 0 := rfl

private lemma ex2Pos_one (c : ℤ → ZMod 2) : ex2Pos c 1 = 0 := rfl

private lemma ex2Pos_succ_succ (c : ℤ → ZMod 2) (n : ℕ) :
    ex2Pos c (n + 2) = c ((n + 1 : ℕ) : ℤ) + ex2Pos c (n + 1) + ex2Pos c n := rfl

private def ex2NegAux (c : ℤ → ZMod 2) : ℕ → ZMod 2 × ZMod 2
  | 0 => (0, c (-1) + 0 + c 0)
  | k + 1 =>
    let p := ex2NegAux c k
    (p.2, c (Int.negSucc (k + 1)) + p.2 + p.1)

private def ex2Neg (c : ℤ → ZMod 2) (n : ℕ) : ZMod 2 :=
  (ex2NegAux c n).1

private lemma ex2Neg_zero (c : ℤ → ZMod 2) : ex2Neg c 0 = 0 := rfl

private lemma ex2Neg_one (c : ℤ → ZMod 2) : ex2Neg c 1 = c (-1) + 0 + c 0 := rfl

private lemma ex2Neg_succ_succ (c : ℤ → ZMod 2) (n : ℕ) :
    ex2Neg c (n + 2) = c (Int.negSucc (n + 1)) + ex2Neg c (n + 1) + ex2Neg c n := rfl

private def ex2Preimage (c : ℤ → ZMod 2) : ℤ → ZMod 2
  | Int.ofNat n => ex2Pos c n
  | Int.negSucc n => ex2Neg c n

private lemma zmod2_xor_cancel (a b w : ZMod 2) : a + b + (w + b + a) = w := by
  calc a + b + (w + b + a) = w + ((2 : ℕ) : ZMod 2) * (a + b) := by ring
  _ = w := by rw [ZMod.natCast_self, zero_mul, add_zero]

private lemma zmod2_xor_cancel' (w a b : ZMod 2) : (w + b + a) + b + a = w := by
  calc (w + b + a) + b + a = w + ((2 : ℕ) : ZMod 2) * (a + b) := by ring
  _ = w := by rw [ZMod.natCast_self, zero_mul, add_zero]

private def fin3IccEquiv : Fin 3 ≃ Finset.Icc (-1 : ℤ) 1 where
  toFun k := ⟨-1 + (k.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun y := ⟨(y.1 + 1).toNat, by
    have hy := Finset.mem_Icc.mp y.2
    omega⟩
  left_inv k := by
    ext
    dsimp
    omega
  right_inv y := by
    ext
    have hy := Finset.mem_Icc.mp y.2
    dsimp
    omega

/-- There exists a binary radius-`1` NUCA over `ZMod 2` that is surjective yet not balanced:
with `f(a,b,c) = a + b + c`, `g(a,b,c) = max(b, c)`, `θ(0) = g`, and `θ(x) = f` for `x ≠ 0`,
`H_θ` is surjective, whereas for `D = {0}` and `p'(0) = 1` there are `6 ≠ 4 = 2 ^ (3 - 1)`
preimage patterns on `N_θ({0})`. -/
theorem example_surjective_not_balanced :
    let f : GradedLocalRule (ZMod 2) :=
      { radius := 1, rule := fun w ↦ w 0 + w 1 + w 2 }
    let g : GradedLocalRule (ZMod 2) :=
      { radius := 1, rule := fun w ↦ if w 1 = 1 ∨ w 2 = 1 then 1 else 0 }
    let θ : ℤ → GradedLocalRule (ZMod 2) := fun x ↦ if x = 0 then g else f
    (∃ ℛ : RuleSet (ZMod 2), (∀ r, r ∈ ℛ ↔ r = f ∨ r = g) ∧ ∀ x : ℤ, θ x ∈ ℛ) ∧
      Function.Surjective (globalTransition θ) ∧
      (∃ (D : Finset ℤ) (p' : D → ZMod 2),
        Nat.card {q : domainNeighborhood θ D → ZMod 2 // localTransition θ D q = p'} ≠
          Fintype.card (ZMod 2) ^ ((domainNeighborhood θ D).card - D.card)) ∧
      ¬ IsBalanced θ := by
  intro f g θ
  have hmem : ∃ ℛ : RuleSet (ZMod 2), (∀ r, r ∈ ℛ ↔ r = f ∨ r = g) ∧ ∀ x : ℤ, θ x ∈ ℛ := by
    have hfg : f ∉ ({g} : RuleSet (ZMod 2)) := by
      rw [Finset.mem_singleton]
      intro h
      have h0 : f.rule (fun i ↦ if i = 0 then 1 else 0) =
          g.rule (fun i ↦ if i = 0 then 1 else 0) :=
        congrArg (fun r ↦ r.rule (fun i ↦ if i = 0 then 1 else 0)) h
      dsimp only [f, g] at h0
      simp only [Fin.isValue] at h0
      simp at h0
    refine ⟨Finset.cons f {g} hfg, ?_, ?_⟩
    · intro r
      simp [Finset.mem_cons, Finset.mem_singleton]
    · intro x
      by_cases hx : x = 0 <;> simp [θ, hx]
  have hsurj : Function.Surjective (globalTransition θ) := by
    intro c
    refine ⟨ex2Preimage c, funext fun y ↦ ?_⟩
    cases y with
    | ofNat k =>
      cases k with
      | zero =>
        change globalTransition θ (ex2Preimage c) 0 = c 0
        have hθ0 : θ 0 = g := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [globalTransition_apply, hθ0]
        have h0 : ex2Preimage c 0 = c 0 := rfl
        have h1 : ex2Preimage c 1 = 0 := rfl
        dsimp only [g]
        simp only [Dynamics.twoSidedWindow_apply]
        have hz0 : (0 : ℤ) - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = 0 := by norm_num
        have hz1 : (0 : ℤ) - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = 1 := by norm_num
        simp only [hz0, hz1, h0, h1]
        have hc01 : c 0 = 0 ∨ c 0 = 1 := by
          have hcast : ((c 0).val : ZMod 2) = c 0 := ZMod.natCast_zmod_val (c 0)
          have hlt : (c 0).val < 2 := ZMod.val_lt (c 0)
          by_cases hcz : (c 0).val = 0
          · left
            rw [← hcast, hcz]
            simp
          · right
            have hco : (c 0).val = 1 := by omega
            rw [← hcast, hco]
            simp
        rcases hc01 with hc | hc <;> simp [hc]
      | succ k =>
        have hy : Int.ofNat (k + 1) ≠ 0 := Int.ofNat_ne_zero.2 (Nat.succ_ne_zero k)
        have hθy : θ (Int.ofNat (k + 1)) = f := ite_eq_right_iff.mpr fun h ↦ absurd h hy
        rw [globalTransition_apply, hθy]
        have hw0 : Dynamics.twoSidedWindow 1 (ex2Preimage c) (Int.ofNat (k + 1)) 0 =
            ex2Pos c k := by
          have idx : Int.ofNat (k + 1) - (1 : ℕ) + ((0 : Fin 3).1 : ℤ) = Int.ofNat k := by
            change ((k + 1 : ℕ) : ℤ) - 1 + 0 = (k : ℤ); omega
          simp only [Dynamics.twoSidedWindow_apply, idx, ex2Preimage]
        have hw1 : Dynamics.twoSidedWindow 1 (ex2Preimage c) (Int.ofNat (k + 1)) 1 =
            ex2Pos c (k + 1) := by
          have idx : Int.ofNat (k + 1) - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) =
              Int.ofNat (k + 1) := by
            change ((k + 1 : ℕ) : ℤ) - 1 + 1 = ((k + 1 : ℕ) : ℤ); omega
          simp only [Dynamics.twoSidedWindow_apply, idx, ex2Preimage]
        have hw2 : Dynamics.twoSidedWindow 1 (ex2Preimage c) (Int.ofNat (k + 1)) 2 =
            ex2Pos c (k + 2) := by
          have idx : Int.ofNat (k + 1) - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) =
              Int.ofNat (k + 2) := by
            change ((k + 1 : ℕ) : ℤ) - 1 + 2 = ((k + 2 : ℕ) : ℤ); omega
          simp only [Dynamics.twoSidedWindow_apply, idx, ex2Preimage]
        dsimp only [f]
        rw [hw0, hw1, hw2, ex2Pos_succ_succ]
        exact zmod2_xor_cancel _ _ _
    | negSucc k =>
      have hy : Int.negSucc k ≠ 0 := by omega
      have hθy : θ (Int.negSucc k) = f := ite_eq_right_iff.mpr fun h ↦ absurd h hy
      cases k with
      | zero =>
        have hstep : globalTransition θ (ex2Preimage c) (Int.negSucc 0) =
            ex2Preimage c (Int.negSucc 1) + ex2Preimage c (Int.negSucc 0) +
              ex2Preimage c (Int.ofNat 0) := by
          have idx0 :
              Int.negSucc 0 - (1 : ℕ) + ((0 : Fin 3).1 : ℤ) = Int.negSucc 1 := by
            simp only [Int.negSucc_eq]; norm_num
          have idx1 :
              Int.negSucc 0 - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = Int.negSucc 0 := by
            simp only [Int.negSucc_eq]; norm_num
          have idx2 :
              Int.negSucc 0 - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = Int.ofNat 0 := by
            simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; norm_num
          rw [globalTransition_apply, hθy]
          dsimp only [f]
          simp only [Dynamics.twoSidedWindow_apply, idx0, idx1, idx2]
        rw [hstep]
        change ex2Neg c 1 + ex2Neg c 0 + ex2Pos c 0 = c (-1)
        rw [ex2Neg_one, ex2Neg_zero, ex2Pos_zero]
        exact zmod2_xor_cancel' _ _ _
      | succ k =>
        have hstep : globalTransition θ (ex2Preimage c) (Int.negSucc (k + 1)) =
            ex2Preimage c (Int.negSucc (k + 2)) + ex2Preimage c (Int.negSucc (k + 1)) +
              ex2Preimage c (Int.negSucc k) := by
          have idx0 :
              Int.negSucc (k + 1) - (1 : ℕ) + ((0 : Fin 3).1 : ℤ) = Int.negSucc (k + 2) := by
            simp only [Int.negSucc_eq]; omega
          have idx1 :
              Int.negSucc (k + 1) - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = Int.negSucc (k + 1) := by
            simp only [Int.negSucc_eq]; omega
          have idx2 :
              Int.negSucc (k + 1) - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = Int.negSucc k := by
            simp only [Int.negSucc_eq]; omega
          rw [globalTransition_apply, hθy]
          dsimp only [f]
          simp only [Dynamics.twoSidedWindow_apply, idx0, idx1, idx2]
        rw [hstep]
        change ex2Neg c (k + 2) + ex2Neg c (k + 1) + ex2Neg c k = c (Int.negSucc (k + 1))
        rw [ex2Neg_succ_succ]
        exact zmod2_xor_cancel' _ _ _
  have hwitness : ∃ (D : Finset ℤ) (p' : D → ZMod 2),
      Nat.card {q : domainNeighborhood θ D → ZMod 2 // localTransition θ D q = p'} ≠
        Fintype.card (ZMod 2) ^ ((domainNeighborhood θ D).card - D.card) := by
    let D : Finset ℤ := {0}
    let p' : D → ZMod 2 := fun _ ↦ 1
    refine ⟨D, p', ?_⟩
    have hθ0 : θ 0 = g := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hND : domainNeighborhood θ D = Finset.Icc (-1 : ℤ) 1 := by
      ext z
      simp only [D, mem_domainNeighborhood_iff, mem_cellNeighborhood_iff, Finset.mem_singleton,
        Finset.mem_Icc, exists_eq_left, hθ0]
      dsimp only [g]
      omega
    have hcardND : (domainNeighborhood θ D).card = 3 := by
      rw [hND]
      decide
    have hcardD : D.card = 1 := Finset.card_singleton 0
    have hrhs : Fintype.card (ZMod 2) ^ ((domainNeighborhood θ D).card - D.card) = 4 := by
      rw [hcardND, hcardD, ZMod.card]
      decide
    let eIcc : domainNeighborhood θ D ≃ Finset.Icc (-1 : ℤ) 1 :=
      Equiv.subtypeEquivRight fun x ↦ Finset.ext_iff.mp hND x
    let eDom : (domainNeighborhood θ D → ZMod 2) ≃ (Fin 3 → ZMod 2) :=
      Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (eIcc.trans fin3IccEquiv.symm)
    have hpred : ∀ q : domainNeighborhood θ D → ZMod 2,
        localTransition θ D q = p' ↔
          (if eDom q 1 = 1 ∨ eDom q 2 = 1 then (1 : ZMod 2) else 0) = 1 := by
      intro q
      let cq : ℤ → ZMod 2 := fun y ↦ if hy : y ∈ domainNeighborhood θ D then q ⟨y, hy⟩ else 0
      have hres : localTransition θ D (fun y ↦ cq y.1) = localTransition θ D q := by
        congr 1
        funext y
        exact dite_eq_left y.2
      have hloc0 : localTransition θ D q ⟨0, Finset.mem_singleton_self 0⟩ =
          globalTransition θ cq 0 := by
        rw [← hres, localTransition_restrict θ D cq]
      have hm0 : (0 : ℤ) ∈ domainNeighborhood θ D := by
        rw [hND]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm1 : (1 : ℤ) ∈ domainNeighborhood θ D := by
        rw [hND]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 : eDom q 1 = q ⟨0, hm0⟩ := by
        dsimp [eDom, Equiv.piCongrLeft', eIcc, fin3IccEquiv]
        congr 1
      have h2 : eDom q 2 = q ⟨1, hm1⟩ := by
        dsimp [eDom, Equiv.piCongrLeft', eIcc, fin3IccEquiv]
        congr 1
      have hval : globalTransition θ cq 0 =
          (if eDom q 1 = 1 ∨ eDom q 2 = 1 then (1 : ZMod 2) else 0) := by
        rw [globalTransition_apply, hθ0]
        dsimp only [g]
        have hw1 : Dynamics.twoSidedWindow 1 cq 0 1 = q ⟨0, hm0⟩ := by
          have idx : (0 : ℤ) - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = 0 := by norm_num
          simp only [Dynamics.twoSidedWindow_apply, idx, cq]
          exact dite_eq_left hm0
        have hw2 : Dynamics.twoSidedWindow 1 cq 0 2 = q ⟨1, hm1⟩ := by
          have idx : (0 : ℤ) - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = 1 := by norm_num
          simp only [Dynamics.twoSidedWindow_apply, idx, cq]
          exact dite_eq_left hm1
        simp only [hw1, hw2, h1, h2]
      constructor
      · intro hq
        have h0 := congrFun hq ⟨0, Finset.mem_singleton_self 0⟩
        rw [hloc0, hval] at h0
        exact h0
      · intro hg
        funext x
        have hx : x = ⟨0, Finset.mem_singleton_self 0⟩ :=
          Subtype.ext (Finset.mem_singleton.mp x.2)
        rw [hx, hloc0, hval]
        exact hg
    have hlhs :
        Nat.card {q : domainNeighborhood θ D → ZMod 2 // localTransition θ D q = p'} = 6 := by
      let eSub := Equiv.subtypeEquiv eDom
        (p := fun q ↦ localTransition θ D q = p')
        (q := fun w : Fin 3 → ZMod 2 ↦ (if w 1 = 1 ∨ w 2 = 1 then (1 : ZMod 2) else 0) = 1)
        hpred
      rw [Nat.card_congr eSub, Nat.card_eq_fintype_card]
      decide
    rw [hlhs, hrhs]
    decide
  refine ⟨hmem, hsurj, hwitness, ?_⟩
  obtain ⟨D, p', hne⟩ := hwitness
  intro hbal
  exact hne (hbal D p')

end Example2

/-! ### Lemma 2: Asymptotic counting inequality -/

section Ineq2

/-- For a positive integer `s` and any `n, r : ℕ`, for all sufficiently large `m : ℕ` and all
`k : ℤ`, `((s : ℝ) ^ n - 1) ^ m * (s : ℝ) ^ (k - (n * m : ℤ)) < (s : ℝ) ^ (k - (2 * r : ℤ))`. -/
theorem ineq2 {s n r : ℕ} (hs : 0 < s) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ k : ℤ,
      ((s : ℝ) ^ n - 1) ^ m * (s : ℝ) ^ (k - (n * m : ℤ)) < (s : ℝ) ^ (k - (2 * r : ℤ)) := by
  by_cases hs1 : s = 1
  · subst hs1
    refine ⟨1, fun m hm k ↦ ?_⟩
    have hbase : ((1 : ℕ) : ℝ) ^ n - 1 = 0 := by simp
    rw [hbase, zero_pow (by omega : m ≠ 0), zero_mul]
    exact zpow_pos (by norm_num) _
  · have hs2 : 1 < s := by omega
    let sr : ℝ := (s : ℝ)
    have hsr : 1 < sr := Nat.one_lt_cast.mpr hs2
    have hsr_pos : 0 < sr := lt_trans zero_lt_one hsr
    have hsr_ne : sr ≠ 0 := ne_of_gt hsr_pos
    let q : ℝ := 1 - sr⁻¹ ^ n
    have hinv_pos : 0 < sr⁻¹ := inv_pos.mpr hsr_pos
    have hinv_lt : sr⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsr
    have hq_nonneg : 0 ≤ q := by
      have hpow_le : sr⁻¹ ^ n ≤ 1 := pow_le_one₀ (le_of_lt hinv_pos) (le_of_lt hinv_lt)
      dsimp [q]
      linarith
    have hq_lt : q < 1 := by
      have hpow_pos : 0 < sr⁻¹ ^ n := pow_pos hinv_pos n
      dsimp [q]
      linarith
    have htend : Filter.Tendsto (fun m : ℕ ↦ q ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt
    have heps : 0 < sr ^ (-(2 * r : ℤ)) := zpow_pos hsr_pos _
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.1 htend).2 (sr ^ (-(2 * r : ℤ))) heps)
    refine ⟨M₀, fun m hm k ↦ ?_⟩
    have hqm : q ^ m < sr ^ (-(2 * r : ℤ)) := hM₀ m hm
    have hfactor : sr ^ n - 1 = q * sr ^ n := by
      dsimp [q]
      rw [sub_mul, one_mul, ← mul_pow, inv_mul_cancel₀ hsr_ne, one_pow]
    have hlhs : ((s : ℝ) ^ n - 1) ^ m * (s : ℝ) ^ (k - (n * m : ℤ)) = q ^ m * sr ^ k := by
      change (sr ^ n - 1) ^ m * sr ^ (k - (n * m : ℤ)) = q ^ m * sr ^ k
      rw [hfactor, mul_pow, mul_assoc, ← pow_mul, ← zpow_natCast sr (n * m), ← zpow_add₀ hsr_ne]
      congr 2
      push_cast
      ring
    have hrhs : (s : ℝ) ^ (k - (2 * r : ℤ)) = sr ^ (-(2 * r : ℤ)) * sr ^ k := by
      change sr ^ (k - (2 * r : ℤ)) = sr ^ (-(2 * r : ℤ)) * sr ^ k
      rw [← zpow_add₀ hsr_ne]
      congr 1
      ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_right hqm (zpow_pos hsr_pos k)

/-- Natural-number exponent corollary of `ineq2` for `k ≥ n * m` and `k ≥ 2 * r`. -/
theorem ineq2_nat {s n r : ℕ} (hs : 0 < s) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ k : ℕ, n * m ≤ k → 2 * r ≤ k →
      (s ^ n - 1) ^ m * s ^ (k - n * m) < s ^ (k - 2 * r) := by
  obtain ⟨M, hM⟩ := ineq2 (n := n) (r := r) hs
  refine ⟨M, fun m hm k hnm h2r ↦ ?_⟩
  have hreal := hM m hm (k : ℤ)
  have h1 : (1 : ℕ) ≤ s ^ n := Nat.one_le_pow n s hs
  have hcast :
      (((s ^ n - 1) ^ m * s ^ (k - n * m) : ℕ) : ℝ) < ((s ^ (k - 2 * r) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub h1, Nat.cast_sub hnm, Nat.cast_sub h2r]
    rw [← zpow_natCast (s : ℝ) (k - n * m), ← zpow_natCast (s : ℝ) (k - 2 * r)]
    rw [Nat.cast_sub hnm, Nat.cast_sub h2r, Nat.cast_mul]
    exact hreal
  exact_mod_cast hcast

end Ineq2

end Papers.arxiv_2507_06896
