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

public import Papers.arxiv_2512_24982.CliffordTCompile

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Selinger (2013) `T`-Depth-1 Toffoli Construction

This module formalizes Selinger's `T`-depth-1 Clifford+T implementation of the Toffoli gate using
`4` clean ancillas (`T`-depth `= 1`, `T`-count `= 7`), invoked in Sections 4 and 5 of
`arXiv:2512.24982` to convert Toffoli-depth-1 circuits (Theorem 4, Section 5.1 catalysis,
Section 5.2 permutation test) to `T`-depth-1 Clifford+T circuits.

## Main definitions and results
- `circuitSelingerToffoli`: 7-qubit Clifford+T circuit implementing `Gate.toffoli` on `mainEmb 3 4`
  with `4` clean ancillas.
- `selinger_toffoli_tDepth_one`: exact Clifford+T membership, clean-ancilla implementation of
  `Gate.toffoli`, `tDepth = 1`, and `tCount = 7`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Selinger (2013) `T`-depth-1 Toffoli with 4 clean ancillas -/

private noncomputable def selingerPreCNOT : Circuit (3 + 4) :=
  [ placedCNOT (mainEmb 3 4 0) (ancEmb 3 4 0) (mainEmb_ne_ancEmb _ _ _ _),
    placedCNOT (mainEmb 3 4 1) (ancEmb 3 4 0) (mainEmb_ne_ancEmb _ _ _ _),
    placedCNOT (mainEmb 3 4 0) (ancEmb 3 4 1) (mainEmb_ne_ancEmb _ _ _ _),
    placedCNOT (mainEmb 3 4 2) (ancEmb 3 4 1) (mainEmb_ne_ancEmb _ _ _ _),
    placedCNOT (mainEmb 3 4 1) (ancEmb 3 4 2) (mainEmb_ne_ancEmb _ _ _ _),
    placedCNOT (mainEmb 3 4 2) (ancEmb 3 4 2) (mainEmb_ne_ancEmb _ _ _ _),
    placedCNOT (mainEmb 3 4 2) (ancEmb 3 4 3) (mainEmb_ne_ancEmb _ _ _ _),
    placedCNOT (ancEmb 3 4 0) (ancEmb 3 4 3) (by decide) ]

private noncomputable def selingerTLayer : Circuit (3 + 4) :=
  [placedT (mainEmb 3 4 0), placedT (mainEmb 3 4 1), placedT (mainEmb 3 4 2)] ++
    circuitTdg (ancEmb 3 4 0) ++ circuitTdg (ancEmb 3 4 1) ++
    circuitTdg (ancEmb 3 4 2) ++ [placedT (ancEmb 3 4 3)]

/-- Selinger (2013) 7-qubit Clifford+T circuit implementing `Toffoli` on `mainEmb 3 4` using `4`
clean ancillas (`ancEmb 3 4`) with `T`-depth `= 1` and `T`-count `= 7`. -/
noncomputable def circuitSelingerToffoli : Circuit (3 + 4) :=
  [placedH (mainEmb 3 4 2)] ++ selingerPreCNOT ++ selingerTLayer ++
    selingerPreCNOT.reverse ++ [placedH (mainEmb 3 4 2)]

/-- **Selinger (2013) `T`-depth-1 Toffoli**: `circuitSelingerToffoli` is over `cliffordTGateSet`,
implements `Gate.toffoli` with `4` clean ancillas, and has exact `T`-depth `1` and `T`-count `7`. -/
theorem selinger_toffoli_tDepth_one :
    Circuit.IsOver cliffordTGateSet circuitSelingerToffoli ∧
    ImplementsWithCleanAncillas circuitSelingerToffoli.matrix Gate.toffoli ∧
    tDepth circuitSelingerToffoli = 1 ∧
    tCount circuitSelingerToffoli = 7 := by
  have hPre_cl : Circuit.IsOver cliffordGateSet selingerPreCNOT := by
    intro g hg
    simp only [selingerPreCNOT, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact placedCNOT_mem_clifford _ _ _
  have hPreRev_cl : Circuit.IsOver cliffordGateSet selingerPreCNOT.reverse := fun g hg ↦
    hPre_cl g (List.mem_reverse.mp hg)
  have hH_cl : Circuit.IsOver cliffordGateSet [placedH (mainEmb 3 4 2)] :=
    isOver_cons (placedH_mem_clifford _) (isOver_nil _)
  have hTL_over : Circuit.IsOver cliffordTGateSet selingerTLayer := by
    have h1 : Circuit.IsOver cliffordTGateSet
        [placedT (mainEmb 3 4 0), placedT (mainEmb 3 4 1), placedT (mainEmb 3 4 2)] :=
      isOver_cons (placedT_mem_cliffordT _)
        (isOver_cons (placedT_mem_cliffordT _)
          (isOver_cons (placedT_mem_cliffordT _) (isOver_nil _)))
    have h2 : Circuit.IsOver cliffordTGateSet [placedT (ancEmb 3 4 3)] :=
      isOver_cons (placedT_mem_cliffordT _) (isOver_nil _)
    exact isOver_append (isOver_append (isOver_append (isOver_append h1 (circuitTdg_isOver _))
      (circuitTdg_isOver _)) (circuitTdg_isOver _)) h2
  have hW_over : Circuit.IsOver cliffordTGateSet circuitSelingerToffoli :=
    isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_mono cliffordGateSet_subset_cliffordT hH_cl)
      (isOver_mono cliffordGateSet_subset_cliffordT hPre_cl)) hTL_over)
      (isOver_mono cliffordGateSet_subset_cliffordT hPreRev_cl))
      (isOver_mono cliffordGateSet_subset_cliffordT hH_cl)
  -- Helper: compute `selingerPreCNOT.matrix` on basis states `x` with clean ancillas `a_j = false`.
  let fPre : (Fin (3 + 4) → Bool) → Fin (3 + 4) → Bool := fun x k ↦
    match k.1 with
    | 0 => x 0
    | 1 => x 1
    | 2 => x 2
    | 3 => x 3 ^^ (x 0 ^^ x 1)
    | 4 => x 4 ^^ (x 0 ^^ x 2)
    | 5 => x 5 ^^ (x 1 ^^ x 2)
    | _ => x 6 ^^ (x 2 ^^ (x 3 ^^ (x 0 ^^ x 1)))
  have hPre_mat : ∀ y x : Fin (3 + 4) → Bool,
      (selingerPreCNOT.matrix : Matrix _ _ ℂ) y x = if y = fPre x then 1 else 0 := by
    let pA : Circuit (3 + 4) :=
      [ placedCNOT (mainEmb 3 4 0) (ancEmb 3 4 0) (mainEmb_ne_ancEmb _ _ _ _),
        placedCNOT (mainEmb 3 4 1) (ancEmb 3 4 0) (mainEmb_ne_ancEmb _ _ _ _),
        placedCNOT (mainEmb 3 4 0) (ancEmb 3 4 1) (mainEmb_ne_ancEmb _ _ _ _),
        placedCNOT (mainEmb 3 4 2) (ancEmb 3 4 1) (mainEmb_ne_ancEmb _ _ _ _) ]
    let pB : Circuit (3 + 4) :=
      [ placedCNOT (mainEmb 3 4 1) (ancEmb 3 4 2) (mainEmb_ne_ancEmb _ _ _ _),
        placedCNOT (mainEmb 3 4 2) (ancEmb 3 4 2) (mainEmb_ne_ancEmb _ _ _ _),
        placedCNOT (mainEmb 3 4 2) (ancEmb 3 4 3) (mainEmb_ne_ancEmb _ _ _ _),
        placedCNOT (ancEmb 3 4 0) (ancEmb 3 4 3) (by decide) ]
    have hpAB : selingerPreCNOT = pA ++ pB := rfl
    let fA : (Fin (3 + 4) → Bool) → Fin (3 + 4) → Bool := fun x k ↦
      match k.1 with
      | 3 => x 3 ^^ (x 0 ^^ x 1) | 4 => x 4 ^^ (x 0 ^^ x 2) | _ => x k
    let fB : (Fin (3 + 4) → Bool) → Fin (3 + 4) → Bool := fun x k ↦
      match k.1 with
      | 5 => x 5 ^^ (x 1 ^^ x 2) | 6 => x 6 ^^ (x 2 ^^ x 3) | _ => x k
    have hm0 : mainEmb 3 4 0 = (0 : Fin (3 + 4)) := rfl; have hm1 : mainEmb 3 4 1 = 1 := rfl
    have hm2 : mainEmb 3 4 2 = (2 : Fin (3 + 4)) := rfl; have ha0 : ancEmb 3 4 0 = 3 := rfl
    have ha1 : ancEmb 3 4 1 = (4 : Fin (3 + 4)) := rfl; have ha2 : ancEmb 3 4 2 = 5 := rfl
    have ha3 : ancEmb 3 4 3 = (6 : Fin (3 + 4)) := rfl
    have hA : ∀ y x : Fin (3 + 4) → Bool,
        (pA.matrix : Matrix _ _ ℂ) y x = if y = fA x then 1 else 0 := fun y x ↦ by
      simp only [pA, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
      rw [perm_mul_perm _ _ _ _
        (perm_mul_perm _ _ _ _
          (perm_mul_perm _ _ _ _ (placedCNOT_matrix_apply _ _ _) (placedCNOT_matrix_apply _ _ _))
          (placedCNOT_matrix_apply _ _ _))
        (placedCNOT_matrix_apply _ _ _)]
      simp only [hm0, hm1, hm2, ha0, ha1]
      congr 2; funext k
      fin_cases k <;> simp [fA, Function.update_self, Function.update_of_ne]
    have hB : ∀ y x : Fin (3 + 4) → Bool,
        (pB.matrix : Matrix _ _ ℂ) y x = if y = fB x then 1 else 0 := fun y x ↦ by
      simp only [pB, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
      rw [perm_mul_perm _ _ _ _
        (perm_mul_perm _ _ _ _
          (perm_mul_perm _ _ _ _ (placedCNOT_matrix_apply _ _ _) (placedCNOT_matrix_apply _ _ _))
          (placedCNOT_matrix_apply _ _ _))
        (placedCNOT_matrix_apply _ _ _)]
      simp only [hm1, hm2, ha0, ha2, ha3]
      congr 2; funext k
      fin_cases k <;> simp [fB, Function.update_self, Function.update_of_ne]
    intro y x
    rw [hpAB, Circuit.matrix_append, Submonoid.coe_mul, perm_mul_perm _ _ _ _ hB hA]
    refine if_congr (iff_of_eq (congrArg (y = ·) (funext fun k ↦ by fin_cases k <;> rfl))) rfl rfl
  have hRev_mat : Circuit.matrix selingerPreCNOT.reverse = selingerPreCNOT.matrix⁻¹ := by
    have haux : ∀ (L : Circuit (3 + 4)),
        (∀ g ∈ L, g.matrix * g.matrix = 1) → Circuit.matrix L.reverse * Circuit.matrix L = 1 := by
      intro L; induction L with
      | nil => intro _; simp
      | cons g L ih =>
        intro h
        rw [List.reverse_cons, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_cons,
          Circuit.matrix_nil, one_mul]
        calc (g.matrix * Circuit.matrix L.reverse) * (Circuit.matrix L * g.matrix)
            = g.matrix * (Circuit.matrix L.reverse * Circuit.matrix L) * g.matrix := by
                simp only [mul_assoc]
          _ = 1 := by rw [ih (fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')), mul_one,
              h g List.mem_cons_self]
    apply eq_inv_of_mul_eq_one_left
    refine haux selingerPreCNOT fun g hg ↦ ?_
    simp only [selingerPreCNOT, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hcn2 : ∀ (c t : Fin (3 + 4)) (hct : c ≠ t),
        (placedCNOT c t hct).matrix * (placedCNOT c t hct).matrix = 1 := fun c t hct ↦ by
      apply Subtype.ext; ext y x
      rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.one_apply,
        perm_mul_perm _ _ _ _ (placedCNOT_matrix_apply c t hct) (placedCNOT_matrix_apply c t hct)]
      congr 2; funext q; by_cases hq : q = t
      · subst hq; simp [Function.update_self, Function.update_of_ne hct]
      · simp [Function.update_of_ne hq]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcn2 _ _ _
  -- Exact diagonal matrix of `selingerTLayer`:
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  let ωi : ℂ := Complex.exp (-(Complex.I * Real.pi / 4))
  have hω_inv : ω * ωi = 1 := by
    simp only [ω, ωi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hω4 : ω * (ω * (ω * ω)) = -1 := by
    have h2 : ω ^ 2 = Complex.I := by
      change Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I
      rw [← Complex.exp_nat_mul]
      have h : (2 : ℕ) * (Complex.I * (Real.pi : ℂ) / 4) = (Real.pi : ℂ) / 2 * Complex.I := by
        push_cast; ring
      rw [h, Complex.exp_pi_div_two_mul_I]
    have : ω * (ω * (ω * ω)) = (ω ^ 2) ^ 2 := by ring
    rw [this, h2, Complex.I_sq]
  have hTL_mat : ∀ y x : Fin (3 + 4) → Bool,
      (selingerTLayer.matrix : Matrix _ _ ℂ) y x =
        if y = x then
          (if x 6 then ω else 1) * ((if x 5 then ωi else 1) * ((if x 4 then ωi else 1) *
            ((if x 3 then ωi else 1) * ((if x 2 then ω else 1) *
              ((if x 1 then ω else 1) * (if x 0 then ω else 1)))))) else 0 := by
    have h012 : ∀ y x : Fin (3 + 4) → Bool,
        ((Circuit.matrix [placedT (mainEmb 3 4 0), placedT (mainEmb 3 4 1),
          placedT (mainEmb 3 4 2)]) : Matrix _ _ ℂ) y x =
          if y = x then (if x 2 then ω else 1) *
            ((if x 1 then ω else 1) * (if x 0 then ω else 1)) else 0 := fun y x ↦ by
      simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
      rw [diag_mul_diag _ _ _ _
        (diag_mul_diag _ _ _ _ (placedT_matrix_apply _) (placedT_matrix_apply _))
        (placedT_matrix_apply _)]
      have hm0 : mainEmb 3 4 0 = (0 : Fin (3 + 4)) := rfl
      have hm1 : mainEmb 3 4 1 = (1 : Fin (3 + 4)) := rfl
      have hm2 : mainEmb 3 4 2 = (2 : Fin (3 + 4)) := rfl
      by_cases hyx : y = x <;> simp [hyx, hm0, hm1, hm2, ω, mul_assoc]
    have h3456 : ∀ y x : Fin (3 + 4) → Bool,
        ((Circuit.matrix (circuitTdg (ancEmb 3 4 0) ++ circuitTdg (ancEmb 3 4 1) ++
          circuitTdg (ancEmb 3 4 2) ++ [placedT (ancEmb 3 4 3)])) : Matrix _ _ ℂ) y x =
          if y = x then (if x 6 then ω else 1) * ((if x 5 then ωi else 1) *
            ((if x 4 then ωi else 1) * (if x 3 then ωi else 1))) else 0 := fun y x ↦ by
      simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
        Submonoid.coe_mul]
      rw [diag_mul_diag _ _ _ _ (placedT_matrix_apply _)
        (diag_mul_diag _ _ _ _ (circuitTdg_matrix_apply _)
          (diag_mul_diag _ _ _ _ (circuitTdg_matrix_apply _) (circuitTdg_matrix_apply _)))]
      rfl
    have hsplit : selingerTLayer =
        [placedT (mainEmb 3 4 0), placedT (mainEmb 3 4 1), placedT (mainEmb 3 4 2)] ++
        (circuitTdg (ancEmb 3 4 0) ++ circuitTdg (ancEmb 3 4 1) ++
          circuitTdg (ancEmb 3 4 2) ++ [placedT (ancEmb 3 4 3)]) := by
      simp [selingerTLayer, List.append_assoc]
    intro y x
    rw [hsplit, Circuit.matrix_append, Submonoid.coe_mul, diag_mul_diag _ _ _ _ h3456 h012]
    by_cases hyx : y = x <;> simp [hyx, mul_assoc]
  -- Hence `selingerPreCNOT ++ selingerTLayer ++ selingerPreCNOT.reverse` is `CCZ` on ancillas.
  let midCCZ : Circuit (3 + 4) := selingerPreCNOT ++ selingerTLayer ++ selingerPreCNOT.reverse
  have hmid_mat : ∀ y x : Fin (3 + 4) → Bool,
      (∀ j : Fin 4, x (ancEmb 3 4 j) = false) →
      (midCCZ.matrix : Matrix _ _ ℂ) y x =
        if y = x then (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) else 0 := by
    intro y x hxanc
    have hPre_inv : ∀ u v : Fin (3 + 4) → Bool,
        (Circuit.matrix selingerPreCNOT.reverse : Matrix _ _ ℂ) u v =
          if v = fPre u then 1 else 0 := fun u v ↦ by
      rw [hRev_mat]
      have hct : (selingerPreCNOT.matrix⁻¹).1 u v = star (selingerPreCNOT.matrix.1 v u) := rfl
      rw [hct, hPre_mat v u]
      by_cases h : v = fPre u <;> simp [h]
    dsimp only [midCCZ]
    rw [Circuit.matrix_append, Circuit.matrix_append, Submonoid.coe_mul, Submonoid.coe_mul,
      Matrix.mul_apply, Finset.sum_eq_single (fPre x)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (fPre x)]
      · rw [hPre_inv, hTL_mat, hPre_mat, ite_eq_left rfl, ite_eq_left rfl, mul_one]
        have hf_inj : Function.Injective fPre := by
          intro u v h
          have h1 := congrFun (congrFun selingerPreCNOT.matrix.2.1 u) v
          rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (fPre u)] at h1
          · simp only [hPre_mat, h, ↓reduceIte, mul_one] at h1
            by_contra hne
            simp only [hne, ↓reduceIte] at h1
            rw [Matrix.star_apply, star_eq_zero, ← h, hPre_mat, ite_eq_left rfl] at h1
            exact one_ne_zero h1
          · intro z _ hz; simp [hPre_mat z u, ite_eq_right hz]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hiff : fPre x = fPre y ↔ y = x := ⟨fun h ↦ (hf_inj h).symm, fun h ↦ by rw [h]⟩
        rw [if_congr hiff rfl rfl]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte, one_mul]
          rw [show fPre y 0 = y 0 from rfl, show fPre y 1 = y 1 from rfl,
            show fPre y 2 = y 2 from rfl, show fPre y 3 = (y 3 ^^ (y 0 ^^ y 1)) from rfl,
            show fPre y 4 = (y 4 ^^ (y 0 ^^ y 2)) from rfl,
            show fPre y 5 = (y 5 ^^ (y 1 ^^ y 2)) from rfl,
            show fPre y 6 = (y 6 ^^ (y 2 ^^ (y 3 ^^ (y 0 ^^ y 1)))) from rfl]
          have h3 : y 3 = false := hxanc 0; have h4 : y 4 = false := hxanc 1
          have h5 : y 5 = false := hxanc 2; have h6 : y 6 = false := hxanc 3
          rw [h3, h4, h5, h6]
          cases y 0 <;> cases y 1 <;> cases y 2 <;>
            simp [hω_inv, hω4, mul_comm, mul_assoc]
        · simp [hyx]
      · intro w _ hw; rw [hPre_mat, ite_eq_right hw, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro w _ hw
      rw [Matrix.mul_apply, Finset.sum_eq_single (fPre x)]
      · rw [hTL_mat, ite_eq_right hw, zero_mul, mul_zero]
      · intro z _ hz; rw [hPre_mat, ite_eq_right hz, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Conjugate wire `mainEmb 3 4 2` by `H` to obtain `Gate.toffoli` on clean ancillas!
  have himpl : ImplementsWithCleanAncillas circuitSelingerToffoli.matrix Gate.toffoli := by
    have hH2 : ∀ y x : Fin (3 + 4) → Bool,
        ((placedH (mainEmb 3 4 2)).matrix : Matrix _ _ ℂ) y x =
          if ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = x q then
            (Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && x 2 then -1 else 1)
          else 0 := fun y x ↦ by
      rw [placedH_matrix, place_apply, Gate.hadamard_apply]
      have hiff : (∀ j : Fin (3 + 4), (¬∃ i : Fin 1, wire1 (mainEmb 3 4 2) i = j) → y j = x j) ↔
          ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = x q := by
        constructor
        · intro h q hq
          exact h q (by rintro ⟨i, hi⟩; rw [Fin.eq_zero i, wire1_apply] at hi; exact hq hi.symm)
        · intro h q hq; exact h q (fun hEq ↦ hq ⟨0, hEq.symm⟩)
      rw [if_congr hiff rfl rfl]
      by_cases hoff : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = x q
      · rw [ite_eq_left hoff, ite_eq_left hoff,
          show (y ∘ wire1 (mainEmb 3 4 2)) 0 = y 2 from rfl,
          show (x ∘ wire1 (mainEmb 3 4 2)) 0 = x 2 from rfl, Complex.ofReal_inv, mul_comm]
      · rw [ite_eq_right hoff, ite_eq_right hoff]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    intro y x hxanc
    have hreassoc : circuitSelingerToffoli =
        [placedH (mainEmb 3 4 2)] ++ midCCZ ++ [placedH (mainEmb 3 4 2)] := by
      simp [circuitSelingerToffoli, midCCZ, List.append_assoc]
    rw [hreassoc, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
    let fB : Bool → Fin (3 + 4) → Bool := fun b ↦ Function.update x (mainEmb 3 4 2) b
    have hfB_anc (b : Bool) (j : Fin 4) : fB b (ancEmb 3 4 j) = false := by
      simp [fB, Function.update_of_ne (mainEmb_ne_ancEmb 3 4 2 j).symm, hxanc j]
    have hmid_col (u : Fin (3 + 4) → Bool) :
        ((midCCZ.matrix * (placedH (mainEmb 3 4 2)).matrix : unitaryGroup _ ℂ) : Matrix _ _ ℂ) u x =
        if ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → u q = x q then
          (if u 0 && u 1 && u 2 then (-1 : ℂ) else 1) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (if u 2 && x 2 then -1 else 1))
        else 0 := by
      rw [Submonoid.coe_mul, Matrix.mul_apply]
      by_cases hoff : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → u q = x q
      · rw [ite_eq_left hoff]
        have huanc : ∀ j : Fin 4, u (ancEmb 3 4 j) = false := fun j ↦
          (hoff _ (mainEmb_ne_ancEmb 3 4 2 j).symm).trans (hxanc j)
        rw [Finset.sum_eq_single u]
        · rw [hmid_mat u u huanc, ite_eq_left rfl, hH2 u x, ite_eq_left hoff]
        · intro v _ hv
          by_cases hvoff : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → v q = x q
          · have hvanc : ∀ j : Fin 4, v (ancEmb 3 4 j) = false := fun j ↦
              (hvoff _ (mainEmb_ne_ancEmb 3 4 2 j).symm).trans (hxanc j)
            rw [hmid_mat u v hvanc, ite_eq_right hv.symm, zero_mul]
          · rw [hH2 v x, ite_eq_right hvoff, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hoff]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hvoff : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → v q = x q
        · have hvanc : ∀ j : Fin 4, v (ancEmb 3 4 j) = false := fun j ↦
            (hvoff _ (mainEmb_ne_ancEmb 3 4 2 j).symm).trans (hxanc j)
          have huv : u ≠ v := fun h ↦ hoff (h ▸ hvoff)
          rw [hmid_mat u v hvanc, ite_eq_right huv, zero_mul]
        · rw [hH2 v x, ite_eq_right hvoff, mul_zero]
    have hsum_eq : ∑ u : Fin (3 + 4) → Bool,
        ((placedH (mainEmb 3 4 2)).matrix : Matrix _ _ ℂ) y u *
          ((midCCZ.matrix * (placedH (mainEmb 3 4 2)).matrix :
            unitaryGroup _ ℂ) : Matrix _ _ ℂ) u x =
        if ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = x q then
          ∑ b : Bool,
            ((Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && b then -1 else 1)) *
            ((if x 0 && x 1 && b then (-1 : ℂ) else 1) *
              ((Real.sqrt 2 : ℂ)⁻¹ * (if b && x 2 then -1 else 1)))
        else 0 := by
      by_cases hoff : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = x q
      · rw [ite_eq_left hoff]
        have hsub : Finset.univ.image fB ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ by simpa [fB] using congrFun h (mainEmb 3 4 2))]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hfb_off : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → fB b q = x q := fun q hq ↦
            Function.update_of_ne hq _ _
          have hyfb : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = fB b q := fun q hq ↦
            (hoff q hq).trans (hfb_off q hq).symm
          rw [hH2 y (fB b), ite_eq_left hyfb, hmid_col (fB b), ite_eq_left hfb_off]
          have hf0 : fB b 0 = x 0 := Function.update_of_ne (by decide) _ _
          have hf1 : fB b 1 = x 1 := Function.update_of_ne (by decide) _ _
          have hf2 : fB b 2 = b := Function.update_self _ _ _
          simp [hf0, hf1, hf2]
        · intro u _ hu
          have hne : ¬∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → u q = x q := by
            intro hall; apply hu; rw [Finset.mem_image]
            refine ⟨u (mainEmb 3 4 2), Finset.mem_univ _, funext fun q ↦ ?_⟩
            by_cases hq : q = mainEmb 3 4 2
            · subst hq; simp [fB]
            · simp [fB, Function.update_of_ne hq, hall q hq]
          rw [hmid_col u, ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hoff]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        by_cases huoff : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → u q = x q
        · have hyu : ¬∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = u q := fun h ↦
            hoff (fun q hq ↦ (h q hq).trans (huoff q hq))
          rw [hH2 y u, ite_eq_right hyu, zero_mul]
        · rw [hmid_col u, ite_eq_right huoff, mul_zero]
    conv_lhs => arg 2; ext u; rw [← Submonoid.coe_mul]
    have htof0 : (Gate.toffoli : Matrix _ _ ℂ) (y ∘ mainEmb 3 4) (x ∘ mainEmb 3 4) =
        if y ∘ mainEmb 3 4 = Function.update (x ∘ mainEmb 3 4) 2
          ((x ∘ mainEmb 3 4) 2 ^^ ((x ∘ mainEmb 3 4) 0 && (x ∘ mainEmb 3 4) 1))
        then 1 else 0 := Gate.ofPerm_apply _ _ _
    rw [hsum_eq, htof0]
    have hiff_all :
        (∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = x q) ∧
          (y 2 = (x 2 ^^ (x 0 && x 1))) ↔
        (∀ j : Fin 4, y (ancEmb 3 4 j) = false) ∧
          (y ∘ mainEmb 3 4 = Function.update (x ∘ mainEmb 3 4) 2
            ((x ∘ mainEmb 3 4) 2 ^^ ((x ∘ mainEmb 3 4) 0 && (x ∘ mainEmb 3 4) 1))) := by
      have hm0 : mainEmb 3 4 0 = (0 : Fin (3 + 4)) := rfl
      have hm1 : mainEmb 3 4 1 = (1 : Fin (3 + 4)) := rfl
      have hm2 : mainEmb 3 4 2 = (2 : Fin (3 + 4)) := rfl
      constructor
      · rintro ⟨hoff, h2⟩
        refine ⟨fun j ↦ (hoff _ (mainEmb_ne_ancEmb 3 4 2 j).symm).trans (hxanc j),
          funext fun i ↦ ?_⟩
        fin_cases i
        · simpa [Function.comp_apply, hm0, Function.update_of_ne] using hoff 0 (by decide)
        · simpa [Function.comp_apply, hm1, Function.update_of_ne] using hoff 1 (by decide)
        · simpa [Function.comp_apply, hm0, hm1, hm2, Function.update_self] using h2
      · rintro ⟨hyanc, hmain⟩
        refine ⟨fun q hq ↦ ?_, ?_⟩
        · fin_cases q
          · simpa [Function.comp_apply, hm0, Function.update_of_ne] using congrFun hmain 0
          · simpa [Function.comp_apply, hm1, Function.update_of_ne] using congrFun hmain 1
          · exact absurd rfl hq
          · exact (hyanc 0).trans (hxanc 0).symm
          · exact (hyanc 1).trans (hxanc 1).symm
          · exact (hyanc 2).trans (hxanc 2).symm
          · exact (hyanc 3).trans (hxanc 3).symm
        · simpa [Function.comp_apply, hm0, hm1, hm2, Function.update_self] using congrFun hmain 2
    by_cases hoff : ∀ q : Fin (3 + 4), q ≠ mainEmb 3 4 2 → y q = x q
    · rw [ite_eq_left hoff, Fintype.sum_bool]
      have hval : ((Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && true then -1 else 1)) *
            ((if x 0 && x 1 && true then (-1 : ℂ) else 1) *
              ((Real.sqrt 2 : ℂ)⁻¹ * (if true && x 2 then -1 else 1))) +
          ((Real.sqrt 2 : ℂ)⁻¹ * (if y 2 && false then -1 else 1)) *
            ((if x 0 && x 1 && false then (-1 : ℂ) else 1) *
              ((Real.sqrt 2 : ℂ)⁻¹ * (if false && x 2 then -1 else 1))) =
          if y 2 = (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
        have hfact : ∀ a b c : ℂ,
            ((Real.sqrt 2 : ℂ)⁻¹ * a) * (b * ((Real.sqrt 2 : ℂ)⁻¹ * c)) +
              ((Real.sqrt 2 : ℂ)⁻¹ * 1) * (1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)) =
            (1 / 2 : ℂ) * (a * b * c + 1) := fun a b c ↦ by
          calc _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * (a * b * c + 1) := by ring
            _ = (1 / 2 : ℂ) * (a * b * c + 1) := by rw [hsq]
        simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        rw [hfact]
        cases y 2 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
      rw [hval]
      by_cases h2 : y 2 = (x 2 ^^ (x 0 && x 1))
      · obtain ⟨hyanc, hmain⟩ := hiff_all.mp ⟨hoff, h2⟩
        rw [ite_eq_left h2, ite_eq_left hyanc, ite_eq_left hmain]
      · rw [ite_eq_right h2]
        by_cases hyanc : ∀ j : Fin 4, y (ancEmb 3 4 j) = false
        · have hne : y ∘ mainEmb 3 4 ≠ Function.update (x ∘ mainEmb 3 4) 2
              ((x ∘ mainEmb 3 4) 2 ^^ ((x ∘ mainEmb 3 4) 0 && (x ∘ mainEmb 3 4) 1)) := fun hm ↦
            h2 (hiff_all.mpr ⟨hyanc, hm⟩).2
          rw [ite_eq_left hyanc, ite_eq_right hne]
        · rw [ite_eq_right hyanc]
    · rw [ite_eq_right hoff]
      by_cases hyanc : ∀ j : Fin 4, y (ancEmb 3 4 j) = false
      · have hne : y ∘ mainEmb 3 4 ≠ Function.update (x ∘ mainEmb 3 4) 2
            ((x ∘ mainEmb 3 4) 2 ^^ ((x ∘ mainEmb 3 4) 0 && (x ∘ mainEmb 3 4) 1)) := fun hm ↦
          hoff (hiff_all.mpr ⟨hyanc, hm⟩).1
        rw [ite_eq_left hyanc, ite_eq_right hne]
      · rw [ite_eq_right hyanc]
  -- Exact `tDepth = 1` and `tCount = 7`!
  have hTL_dep : gateDepth tOnlySet selingerTLayer = 1 := by
    let mkPart : Fin (3 + 4) → Circuit (3 + 4) := fun q ↦
      if q.1 = 3 ∨ q.1 = 4 ∨ q.1 = 5 then circuitTdg q else [placedT q]
    let parts : List (Circuit (3 + 4)) := (List.finRange (3 + 4)).map mkPart
    have hflat : parts.flatten = selingerTLayer := by
      have hfr : List.finRange (3 + 4) = [0, 1, 2, 3, 4, 5, 6] := by decide
      rw [show parts = [0, 1, 2, 3, 4, 5, 6].map mkPart from congrArg (List.map mkPart) hfr]
      simp only [mkPart, selingerTLayer, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]
      rfl
    have hle1 : gateDepth tOnlySet selingerTLayer ≤ 1 := by
      rw [← hflat]
      refine gateDepth_flatten_disjoint tOnlySet parts ?_ (d := 1) ?_
      · have h1w : ∀ (q : Fin (3 + 4)) (g : PlacedGate (3 + 4)),
            g ∈ mkPart q → ∀ i, g.wires i = q := fun q g hg i ↦ by
          dsimp only [mkPart] at hg
          split_ifs at hg
          · exact circuitTdg_wires_eq q hg i
          · simp only [List.mem_singleton] at hg; subst hg
            exact placedT_wires_eq q i
        exact List.pairwise_map.mpr ((List.nodup_finRange (3 + 4)).imp
          fun hne g₁ hg₁ g₂ hg₂ i₁ i₂ h ↦
            hne ((h1w _ g₁ hg₁ i₁).symm.trans (h.trans (h1w _ g₂ hg₂ i₂))))
      · intro C hC
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hC
        dsimp only [mkPart]
        split_ifs
        · exact circuitTdg_tDepth_le q
        · exact gateDepth_singleton_le _ _
    have hge1 : 1 ≤ gateDepth tOnlySet selingerTLayer := by
      have hmem : placedT (mainEmb 3 4 0) ∈ selingerTLayer := by simp [selingerTLayer]
      exact one_le_tDepth_of_mem hmem (placedT_mem_tOnly _) (exists_wire_placedT _)
    exact le_antisymm hle1 hge1
  have hW_dep : tDepth circuitSelingerToffoli = 1 := by
    have dH := gateDepth_eq_zero_of_disjoint hH_cl disjoint_clifford_tOnly
    have dP := gateDepth_eq_zero_of_disjoint hPre_cl disjoint_clifford_tOnly
    have dR := gateDepth_eq_zero_of_disjoint hPreRev_cl disjoint_clifford_tOnly
    have hle1 : gateDepth tOnlySet circuitSelingerToffoli ≤ 1 := by
      have a1 := gateDepth_append_le tOnlySet
        ([placedH (mainEmb 3 4 2)] ++ selingerPreCNOT ++ selingerTLayer ++ selingerPreCNOT.reverse)
        [placedH (mainEmb 3 4 2)]
      have a2 := gateDepth_append_le tOnlySet
        ([placedH (mainEmb 3 4 2)] ++ selingerPreCNOT ++ selingerTLayer) selingerPreCNOT.reverse
      have a3 := gateDepth_append_le tOnlySet
        ([placedH (mainEmb 3 4 2)] ++ selingerPreCNOT) selingerTLayer
      have a4 := gateDepth_append_le tOnlySet [placedH (mainEmb 3 4 2)] selingerPreCNOT
      dsimp only [circuitSelingerToffoli]; omega
    have hge1 : 1 ≤ gateDepth tOnlySet circuitSelingerToffoli := by
      have hmem : placedT (mainEmb 3 4 0) ∈ circuitSelingerToffoli := by
        simp [circuitSelingerToffoli, selingerTLayer]
      exact one_le_tDepth_of_mem hmem (placedT_mem_tOnly _) (exists_wire_placedT _)
    exact le_antisymm hle1 hge1
  have hW_cnt : tCount circuitSelingerToffoli = 7 := by
    have cH := gateCount_eq_zero_of_disjoint hH_cl disjoint_clifford_tOnly
    have cP := gateCount_eq_zero_of_disjoint hPre_cl disjoint_clifford_tOnly
    have cR := gateCount_eq_zero_of_disjoint hPreRev_cl disjoint_clifford_tOnly
    have cT : ∀ q : Fin (3 + 4), gateCount tOnlySet [placedT q] = 1 := fun q ↦
      tCount_singleton_of_mem (placedT_mem_tOnly q)
    have cTdg : ∀ q : Fin (3 + 4), gateCount tOnlySet (circuitTdg q) = 1 := circuitTdg_tCount
    have c3 : gateCount tOnlySet
        [placedT (mainEmb 3 4 0), placedT (mainEmb 3 4 1), placedT (mainEmb 3 4 2)] = 3 := by
      change gateCount tOnlySet
        ([placedT (mainEmb 3 4 0)] ++ [placedT (mainEmb 3 4 1)] ++ [placedT (mainEmb 3 4 2)]) = 3
      simp only [gateCount_append, cT]
    change gateCount tOnlySet circuitSelingerToffoli = 7
    simp only [circuitSelingerToffoli, selingerTLayer, gateCount_append, cH, cP, cR, c3, cT, cTdg]
  exact ⟨hW_over, himpl, hW_dep, hW_cnt⟩

end Papers.arxiv_2512_24982
