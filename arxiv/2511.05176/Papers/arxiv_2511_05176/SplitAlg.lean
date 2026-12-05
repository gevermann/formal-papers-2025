module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05176.SplitSysProg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Deterministic Local-Splitting Algorithm (`Split`) and Complexity Bounds

Formalizes `Combine-Splits` (`combineSplitsProg`), the deterministic primitive splitting recursion
(`splitPrimProg`), and the full bivariate `Split` algorithm (`splitProg`), establishing exact
correctness, strict `Y`-degree drop on unstable inputs, monic unit-equivalence, and
polynomial elementary-operation and bit-complexity bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.combineSplitsProg`, `Papers.arxiv_2511_05176.eval_combineSplitsProg`,
  `Papers.arxiv_2511_05176.cost_combineSplitsProg`: deterministic split combination.
* `Papers.arxiv_2511_05176.linearSubPowProg`, `Papers.arxiv_2511_05176.eval_linearSubPowProg`,
  `Papers.arxiv_2511_05176.cost_linearSubPowProg`: deterministic `(X - C β) ^ m` in `FieldProg`.
* `Papers.arxiv_2511_05176.splitPrimProg`, `Papers.arxiv_2511_05176.splitPrimProg_spec`:
  recursive primitive splitting routine and polynomial cost bound.
* `Papers.arxiv_2511_05176.splitProg`, `Papers.arxiv_2511_05176.splitProg_spec`,
  `Papers.arxiv_2511_05176.splitProg_unstable_deg_lt`,
  `Papers.arxiv_2511_05176.splitProg_monic_spec`, `Papers.arxiv_2511_05176.cost_splitProg`,
  `Papers.arxiv_2511_05176.bitCost_splitProg`: complete `Split` algorithm and complexity bounds.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 6.2, `\label{algo:split}`: `combineSplitsProg`,
    `linearSubPowProg`, `splitPrimProg`, `splitProg`.
  - Section 5.1 & 6.2, `\label{cor:split-on-unstable-inputs}`:
    `splitProg_spec`, `splitProg_unstable_deg_lt`.
  - Section 2.2, `\label{thm:intro-split}`: `splitProg_monic_spec`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

/-! ### 1. Combine-Splits and Linear Power Construction -/

section CombineAndLinearPower

/-- Deterministic `Combine-Splits`: multiplies two split pairs
`(g₁, g₂)` and `(g₁', g₂')` into `(g₁ * g₁', g₂ * g₂')` using `bivarMulProg`. -/
noncomputable def combineSplitsProg {F : Type u} [Field F] (g₁ g₂ g₁' g₂' : F[X][Y])
    (dX dY : ℕ) : FieldProg F (F[X][Y] × F[X][Y]) :=
  (bivarMulProg g₁ g₁' dX dY dX dY).bind fun p₁ ↦
    (bivarMulProg g₂ g₂' dX dY dX dY).map fun p₂ ↦ (p₁, p₂)

/-- Correctness of `combineSplitsProg` when all four inputs satisfy `(dX, dY)` degree bounds. -/
theorem eval_combineSplitsProg {F : Type u} [Field F] [DecidableEq F] (g₁ g₂ g₁' g₂' : F[X][Y])
    (dX dY : ℕ) (hg₁X : degX g₁ ≤ dX) (hg₁Y : g₁.natDegree ≤ dY) (hg₂X : degX g₂ ≤ dX)
    (hg₂Y : g₂.natDegree ≤ dY) (hg₁'X : degX g₁' ≤ dX) (hg₁'Y : g₁'.natDegree ≤ dY)
    (hg₂'X : degX g₂' ≤ dX) (hg₂'Y : g₂'.natDegree ≤ dY) :
    (combineSplitsProg g₁ g₂ g₁' g₂' dX dY).eval = (g₁ * g₁', g₂ * g₂') := by
  simp only [combineSplitsProg, FieldProg.eval_bind, FieldProg.eval_map,
    eval_bivarMulProg g₁ g₁' dX dY dX dY hg₁X hg₁Y hg₁'X hg₁'Y,
    eval_bivarMulProg g₂ g₂' dX dY dX dY hg₂X hg₂Y hg₂'X hg₂'Y]

/-- `combineSplitsProg` executes at most `6 * (2 * dX + 1) ^ 2 * (2 * dY + 1) ^ 2` field ops. -/
theorem cost_combineSplitsProg {F : Type u} [Field F] [DecidableEq F] (g₁ g₂ g₁' g₂' : F[X][Y])
    (dX dY : ℕ) :
    (combineSplitsProg g₁ g₂ g₁' g₂' dX dY).cost ≤ 6 * (2 * dX + 1) ^ 2 * (2 * dY + 1) ^ 2 := by
  rw [combineSplitsProg, FieldProg.cost_bind, FieldProg.cost_map]
  have h1 := cost_bivarMulProg g₁ g₁' dX dY dX dY; have h2 := cost_bivarMulProg g₂ g₂' dX dY dX dY
  rw [show dX + dX = 2 * dX by omega, show dY + dY = 2 * dY by omega] at h1 h2; linarith

/-- Deterministic construction of `(X - C β) ^ m ∈ F[X]` inside `FieldProg F`. -/
noncomputable def linearSubPowProg {F : Type u} [Field F] (β : F) (m : ℕ) : FieldProg F F[X] :=
  (FieldProg.negOp β).bind fun negBeta ↦
    FieldProg.rangeFoldProg m (fun k acc ↦ polyMulProg acc (polyOfList [negBeta, 1]) k 1) 1

/-- Correctness of `linearSubPowProg`: evaluates to `(X - C β) ^ m`. -/
theorem eval_linearSubPowProg {F : Type u} [Field F] [DecidableEq F] (β : F) (m : ℕ) :
    (linearSubPowProg β m).eval = (Polynomial.X - Polynomial.C β) ^ m := by
  set lin := Polynomial.X - Polynomial.C β
  suffices ∀ k ≤ m,
      (FieldProg.rangeFoldProg k (fun j acc ↦ polyMulProg acc lin j 1) 1).eval = lin ^ k by
    simp only [linearSubPowProg, FieldProg.eval_bind, FieldProg.eval_negOp,
      polyOfList_neg_one_eq_X_sub_C]; exact this m le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ j ih =>
    have hdeg : (lin ^ j).natDegree ≤ j := by
      rw [(Polynomial.monic_X_sub_C β).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp only [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind, ih (Nat.le_of_succ_le hk),
      eval_polyMulProg (lin ^ j) lin j 1 hdeg (Polynomial.natDegree_X_sub_C β).le, pow_succ]

/-- `linearSubPowProg β m` executes at most `4 * m ^ 2 + 1` elementary field operations. -/
theorem cost_linearSubPowProg {F : Type u} [Field F] [DecidableEq F] (β : F) (m : ℕ) :
    (linearSubPowProg β m).cost ≤ 4 * m ^ 2 + 1 := by
  set lin := Polynomial.X - Polynomial.C β
  suffices ∀ k ≤ m,
      (FieldProg.rangeFoldProg k (fun j acc ↦ polyMulProg acc lin j 1) 1).cost ≤ 4 * k * m by
    simp only [linearSubPowProg, FieldProg.cost_bind, FieldProg.cost_negOp, FieldProg.eval_negOp,
      polyOfList_neg_one_eq_X_sub_C]; have hc := this m le_rfl; nlinarith
  intro k hk; induction k with
  | zero => simp
  | succ j ih =>
    simp only [FieldProg.rangeFoldProg_succ, FieldProg.cost_bind]
    have hm := cost_polyMulProg
      (FieldProg.rangeFoldProg j (fun j acc ↦ polyMulProg acc lin j 1) 1).eval lin j 1
    have hih := ih (Nat.le_of_succ_le hk); nlinarith

end CombineAndLinearPower

/-! ### 2. Recursive Primitive Splitting Routine (`splitPrimProg`) -/

section SplitPrimitiveProgram

private lemma nat_le_pow_ten {a k m : ℕ} (ha : a ≤ 10 ^ k) (hkm : k ≤ m) : a ≤ 10 ^ m :=
  ha.trans (Nat.pow_le_pow_right (by decide) hkm)

private lemma ten_pow_add (a b c : ℕ) (h : a + b = c := by omega) : 10 ^ a * 10 ^ b = 10 ^ c := by
  subst h; exact (pow_add 10 a b).symm

private lemma ten_pow_succ (n : ℕ) : 10 * 10 ^ n = 10 ^ (n + 1) := (pow_succ' 10 n).symm

private lemma add_coeff_mul {a b d k x : ℕ} (h : a + b = d := by decide) :
    a * k * x + b * k * x = d * k * x := by subst h; rw [← add_mul, ← add_mul]

private lemma mul_pow_le_79 (a b S : ℕ) (hS1 : 1 ≤ S) (ha : a ≤ 10 ^ 4) (hb : b ≤ 79) :
    a * S ^ b ≤ 10 ^ 42 * S ^ 79 :=
  Nat.mul_le_mul (nat_le_pow_ten ha (by decide)) (Nat.pow_le_pow_right hS1 hb)

private lemma c_ten_pow_le (c m b S : ℕ) (hS1 : 1 ≤ S) (hc : c ≤ 10 ^ 3) (hm : 3 + m ≤ 42)
    (hb : b ≤ 79) : c * 10 ^ m * S ^ b ≤ 10 ^ 42 * S ^ 79 :=
  Nat.mul_le_mul ((Nat.mul_le_mul_right _ hc).trans ((ten_pow_add 3 m (3 + m) rfl).le.trans
    (Nat.pow_le_pow_right (by decide) hm))) (Nat.pow_le_pow_right hS1 hb)

private inductive SplitStepOut (R : Type*) : Type _ | leaf (p : R × R) | split (A B : R)

private inductive BaseSplitAct (R₁ R₂ : Type*)
  | done (out : R₂ × R₂) | uselessZero | needHensel (m : ℕ) (pHat : R₁)

private def SplitStepSpec {F : Type*} [Field F] (P : F[X][Y]) (α β : F) :
    SplitStepOut F[X][Y] → Prop
  | .leaf (P₁, P₂) => IsSplitOutput P α β P₁ P₂ ∧ P₁ ≠ 0 ∧ P₂ ≠ 0 ∧ P₁ ∣ P ∧ P₂ ∣ P ∧
      (IsStableTypeA P α β → (P₁, P₂) = (P, 1)) ∧ (IsStableTypeB P α β → (P₁, P₂) = (1, P))
  | .split A B => A.IsPrimitive ∧ B.IsPrimitive ∧ A * B = P ∧ 1 ≤ A.natDegree ∧
      A.natDegree < P.natDegree ∧ 1 ≤ B.natDegree ∧ B.natDegree < P.natDegree ∧
      degX A ≤ degX P ∧ degX B ≤ degX P ∧ ¬ IsStableTypeA P α β ∧ ¬ IsStableTypeB P α β

private noncomputable def splitGcdDivProg {F : Type u} [Field F] (P V : F[X][Y])
    (dX_orig dY_orig : ℕ) : FieldProg F (SplitStepOut F[X][Y]) :=
  (bivarPrimGcdProg P V dX_orig dY_orig).bind fun ρ ↦
    (bivarExactDivProg P ρ dX_orig dY_orig).map fun σ ↦ .split ρ σ

private lemma splitGcdDivProg_spec_cost {F : Type u} [Field F] [DecidableEq F] {P V : F[X][Y]}
    {α β : F} {dX_orig dY_orig : ℕ} (hP_prim : P.IsPrimitive) (hdXP : degX P ≤ dX_orig)
    (hdYP : P.natDegree ≤ dY_orig) (hV0 : V ≠ 0) (hdXV : degX V ≤ dX_orig)
    (hdYV : V.natDegree ≤ dY_orig) (h1 : 1 ≤ (gcd V P).natDegree)
    (hlt : (gcd V P).natDegree < P.natDegree)
    (hnot : ¬ IsStableTypeA P α β ∧ ¬ IsStableTypeB P α β) :
    (splitGcdDivProg P V dX_orig dY_orig).cost ≤ 2810 * (dX_orig + dY_orig + 1) ^ 8 ∧
      SplitStepSpec P α β (splitGcdDivProg P V dX_orig dY_orig).eval := by
  obtain ⟨hρ_prim, hρ_dvd, _, _, _, hρ_deg, hρ_degX⟩ :=
    bivarPrimGcdProg_spec P V dX_orig dY_orig hP_prim hV0 hdXP hdYP hdXV hdYV
  set ρ := (bivarPrimGcdProg P V dX_orig dY_orig).eval
  have hρ_deg1 : 1 ≤ ρ.natDegree := by rw [hρ_deg, gcd_comm]; exact h1
  have hρ_lt : ρ.natDegree < P.natDegree := by rw [hρ_deg, gcd_comm]; exact hlt
  obtain ⟨hmul1, _, _, hσ_degX⟩ := eval_bivarExactDivProg P ρ dX_orig dY_orig hdXP hdYP
    (hρ_degX.trans hdXP) (hρ_lt.le.trans hdYP) hρ_prim.ne_zero hρ_dvd
  set σ := (bivarExactDivProg P ρ dX_orig dY_orig).eval
  have hσ_prim : σ.IsPrimitive := isPrimitive_of_dvd hP_prim ⟨ρ, by rw [mul_comm, hmul1]⟩
  have hdeg_add : ρ.natDegree + σ.natDegree = P.natDegree := by
    rw [← Polynomial.natDegree_mul hρ_prim.ne_zero hσ_prim.ne_zero, hmul1]
  set S := dX_orig + dY_orig + 1; have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hXS : dX_orig + 1 ≤ S := by dsimp [S]; omega
  have hYS : dY_orig + 1 ≤ S := by dsimp [S]; omega
  have hc_div := (cost_bivarExactDivProg P ρ dX_orig dY_orig (hρ_degX.trans hdXP)
    (hρ_lt.le.trans hdYP)).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 10
      (Nat.pow_le_pow_left hXS 2)) (Nat.pow_le_pow_left hYS 2)).trans_eq
        (by ring : 10 * S ^ 2 * S ^ 2 = 10 * S ^ 4))
  rw [splitGcdDivProg, FieldProg.cost_bind, FieldProg.cost_map, FieldProg.eval_bind,
    FieldProg.eval_map]
  exact ⟨(Nat.add_le_add (cost_bivarPrimGcdProg P V dX_orig dY_orig hdXV) (hc_div.trans
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hS1 (by decide : 4 ≤ 8))))).trans_eq
      (by rw [← add_mul]), ⟨hρ_prim, hσ_prim, hmul1, hρ_deg1, hρ_lt,
        by linarith only [hdeg_add, hρ_lt], by linarith only [hdeg_add, hρ_deg1],
        hρ_degX, hσ_degX, hnot.1, hnot.2⟩⟩

private lemma not_isStable_of_eval_roots {F : Type*} [Field F] {P : F[X][Y]} {α β : F}
    (hPα : evalBivarXRingHom α P ≠ 0) (hm : 1 ≤ localRootMult P α β)
    (hpHat : 1 ≤ (localRootCofactor P α β).natDegree) :
    ¬ IsStableTypeA P α β ∧ ¬ IsStableTypeB P α β := by
  have hadd := natDegree_evalBivarXRingHom_eq_add hPα β
  exact ⟨fun hA ↦ by
      have := (isClassA_iff_localRoot hPα).mp (isStableTypeA_iff_isClassA.mp hA); omega,
    fun hB ↦ by
      have := (isClassB_iff_localRoot hPα).mp (isStableTypeB_iff_isClassB.mp hB); omega⟩

private lemma evalBivarXRingHom_eq_zero_of_mem_bivarXIdeal {F : Type*} [CommRing F]
    {α : F} {Q : F[X][Y]} (hQ : Q ∈ bivarXIdeal α 1) : evalBivarXRingHom α Q = 0 := by
  obtain ⟨R, rfl⟩ := mem_bivarXIdeal_iff.mp hQ; simp [map_mul, evalBivarXRingHom_C]

private def degInfoStep (acc : ℕ × ℕ × ℕ) (p : ℕ × Option ℕ) : ℕ × ℕ × ℕ :=
  match p.2 with
  | none => acc
  | some dx => (max acc.1 p.1, max acc.2.1 dx, max acc.2.2 (dx + p.1))

private noncomputable def bivarDegInfoProg {F : Type u} [Field F] (P : F[X][Y]) (dX dY : ℕ) :
    FieldProg F (ℕ × ℕ × ℕ) :=
  (FieldProg.listMapProg (fun j ↦ polyFindDegProg (P.coeff j) dX)
    (List.range (dY + 1))).map fun opts ↦
    ((List.range (dY + 1)).zip opts).foldl degInfoStep (0, 0, 0)

private lemma bivarDegInfoProg_spec {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y])
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (bivarDegInfoProg P dX dY).eval = (P.natDegree, degX P, totDeg P) ∧
      (bivarDegInfoProg P dX dY).cost ≤ (dY + 1) * (dX + 1) := by
  have hcost : (bivarDegInfoProg P dX dY).cost ≤ (dY + 1) * (dX + 1) := by
    have h := FieldProg.cost_listMapProg_le (fun j ↦ polyFindDegProg (P.coeff j) dX)
      (List.range (dY + 1)) (dX + 1) (fun j _ ↦ cost_polyFindDegProg (P.coeff j) dX)
    rw [List.length_range] at h
    rw [bivarDegInfoProg, FieldProg.cost_map]
    exact h
  refine ⟨?_, hcost⟩
  let f : ℕ → Option ℕ := fun j ↦ if P.coeff j = 0 then none else some (P.coeff j).natDegree
  have hmap : ((List.range (dY + 1)).map fun j ↦ (polyFindDegProg (P.coeff j) dX).eval) =
      (List.range (dY + 1)).map f :=
    List.map_congr_left fun j _ ↦
      eval_polyFindDegProg (P.coeff j) dX ((coeff_natDegree_le_degX P j).trans hdX)
  have hfold : ∀ (js : List ℕ) (init : ℕ × ℕ × ℕ),
      let res := (js.zip (js.map f)).foldl degInfoStep init
      init.1 ≤ res.1 ∧ init.2.1 ≤ res.2.1 ∧ init.2.2 ≤ res.2.2 ∧
        (init.1 ≤ P.natDegree → init.2.1 ≤ degX P → init.2.2 ≤ totDeg P →
          res.1 ≤ P.natDegree ∧ res.2.1 ≤ degX P ∧ res.2.2 ≤ totDeg P) ∧
        (∀ j ∈ js, P.coeff j ≠ 0 →
          j ≤ res.1 ∧ (P.coeff j).natDegree ≤ res.2.1 ∧
            (P.coeff j).natDegree + j ≤ res.2.2) := by
    intro js
    induction js with
    | nil =>
      intro init
      dsimp only
      rw [List.map_nil, List.zip_nil_left, List.foldl_nil]
      exact ⟨le_rfl, le_rfl, le_rfl, fun h1 h2 h3 ↦ ⟨h1, h2, h3⟩, fun _ hj ↦ by simp at hj⟩
    | cons k ks ih =>
      intro init
      dsimp only
      rw [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      set init' := degInfoStep init (k, f k)
      obtain ⟨hm1, hm2, hm3, hup, hmem⟩ := ih init'
      have hstep_le : init.1 ≤ init'.1 ∧ init.2.1 ≤ init'.2.1 ∧ init.2.2 ≤ init'.2.2 := by
        by_cases hck : P.coeff k = 0
        · have hf : f k = none := ite_eq_left_iff.mpr fun h ↦ absurd hck h
          dsimp only [init']; rw [hf]; exact ⟨le_rfl, le_rfl, le_rfl⟩
        · have hf : f k = some (P.coeff k).natDegree :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hck
          dsimp only [init']; rw [hf]; exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
      refine ⟨hstep_le.1.trans hm1, hstep_le.2.1.trans hm2, hstep_le.2.2.trans hm3, ?_, ?_⟩
      · intro h1 h2 h3
        have hinit' : init'.1 ≤ P.natDegree ∧ init'.2.1 ≤ degX P ∧ init'.2.2 ≤ totDeg P := by
          by_cases hck : P.coeff k = 0
          · have hf : f k = none := ite_eq_left_iff.mpr fun h ↦ absurd hck h
            dsimp only [init']; rw [hf]; exact ⟨h1, h2, h3⟩
          · have hf : f k = some (P.coeff k).natDegree :=
              ite_eq_right_iff.mpr fun h ↦ absurd h hck
            dsimp only [init']; rw [hf]
            exact ⟨max_le h1 (Polynomial.le_natDegree_of_ne_zero hck),
              max_le h2 (coeff_natDegree_le_degX P k),
              max_le h3 (totDeg_le_iff.mp le_rfl k (Polynomial.mem_support_iff.mpr hck))⟩
        exact hup hinit'.1 hinit'.2.1 hinit'.2.2
      · intro j hj hcj
        rcases List.mem_cons.mp hj with rfl | hjks
        · have hf : f j = some (P.coeff j).natDegree :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hcj
          have hk_le : j ≤ init'.1 ∧ (P.coeff j).natDegree ≤ init'.2.1 ∧
              (P.coeff j).natDegree + j ≤ init'.2.2 := by
            dsimp only [init']; rw [hf]
            exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
          exact ⟨hk_le.1.trans hm1, hk_le.2.1.trans hm2, hk_le.2.2.trans hm3⟩
        · exact hmem j hjks hcj
  rw [bivarDegInfoProg, FieldProg.eval_map, FieldProg.eval_listMapProg, hmap]
  set res := ((List.range (dY + 1)).zip ((List.range (dY + 1)).map f)).foldl degInfoStep (0, 0, 0)
  obtain ⟨_, _, _, hup, hmem⟩ := hfold (List.range (dY + 1)) (0, 0, 0)
  obtain ⟨hu1, hu2, hu3⟩ := hup (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hl1 : P.natDegree ≤ res.1 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · exact (hmem P.natDegree (List.mem_range.mpr (by omega))
        (Polynomial.leadingCoeff_ne_zero.mpr hP0)).1
  have hl2 : degX P ≤ res.2.1 := degX_le_iff.mpr fun j ↦ by
    by_cases hcj : P.coeff j = 0
    · simp [hcj]
    · have hj_le : j ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hcj
      exact (hmem j (List.mem_range.mpr (by omega)) hcj).2.1
  have hl3 : totDeg P ≤ res.2.2 := totDeg_le_iff.mpr fun j hj ↦ by
    have hcj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hj_le : j ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
    exact (hmem j (List.mem_range.mpr (by omega)) hcj).2.2
  exact Prod.ext (le_antisymm hu1 hl1) (Prod.ext (le_antisymm hu2 hl2) (le_antisymm hu3 hl3))

private noncomputable def splitStepTailProg {F : Type u} [Field F] (P ht₁ ht₂ : F[X][Y])
    (α : F) (dYP dXP dtot dX_orig dY_orig : ℕ) : FieldProg F (SplitStepOut F[X][Y]) :=
  let t := max 1 (Nat.clog 2 (2 * dYP * dXP + 2))
  let M := 2 ^ t; let D_U := 7 * (dtot + 1) * 50 ^ t; let dq := dtot * 5 ^ t
  (splitConSolProg ht₂ α M D_U dYP dXP dq).bind fun
    | some (_, V) => splitGcdDivProg P V dX_orig dY_orig
    | none => (splitConSolProg ht₁ α M D_U dYP dXP dq).bind fun
        | some (_, Fp) => splitGcdDivProg P Fp dX_orig dY_orig
        | none => .pure (.leaf (1, 1))

private noncomputable def splitStepHenselProg {F : Type u} [Field F] (P : F[X][Y]) (α β : F)
    (m : ℕ) (pHat : F[X]) (dX_orig dY_orig : ℕ) : FieldProg F (SplitStepOut F[X][Y]) :=
  (bivarDegInfoProg P dX_orig dY_orig).bind fun degInfo ↦
    let dYP := degInfo.1; let dXP := degInfo.2.1; let dtot := degInfo.2.2
    let t := max 1 (Nat.clog 2 (2 * dYP * dXP + 2))
    (linearSubPowProg β m).bind fun g₀_uni ↦
      (henselSeedProg g₀_uni pHat dtot).bind fun seed ↦
        (henselQuadIterProg P seed.1 seed.2.1 seed.2.2.1 seed.2.2.2 dtot t).bind fun ht ↦
          splitStepTailProg P ht.1 ht.2.1 α dYP dXP dtot dX_orig dY_orig

private lemma splitStepTailProg_spec_cost {F : Type u} [Field F] [DecidableEq F]
    {P ht₁ ht₂ : F[X][Y]} {α β : F} {dX_orig dY_orig S : ℕ} (hP_prim : P.IsPrimitive)
    (hdXP : degX P ≤ dX_orig) (hdYP : P.natDegree ≤ dY_orig) (hdXY_S : dX_orig + dY_orig + 1 ≤ S)
    (hPα : evalBivarXRingHom α P ≠ 0) (hm1 : 1 ≤ localRootMult P α β)
    (hpHat1 : 1 ≤ (localRootCofactor P α β).natDegree)
    (hP_lift : P - ht₁ * ht₂ ∈ bivarXIdeal α (2 ^ splitRounds P))
    (h1_deg : totDeg ht₁ ≤ totDeg P * 5 ^ splitRounds P)
    (h2_deg : totDeg ht₂ ≤ totDeg P * 5 ^ splitRounds P)
    (h1_ev0 : evalBivarXRingHom α ht₁ ≠ 0) (h2_ev0 : evalBivarXRingHom α ht₂ ≠ 0)
    (h1_deg1 : 1 ≤ (evalBivarXRingHom α ht₁).natDegree)
    (h2_deg1 : 1 ≤ (evalBivarXRingHom α ht₂).natDegree)
    (hS_sys : 2 ^ splitRounds P + splitDegBound P + P.natDegree + degX P +
      totDeg P * 5 ^ splitRounds P + 1 ≤ 2 * 10 ^ 6 * S ^ 13)
    (hnone : ¬ (∃ U V : F[X][Y], IsSplitSysUSol P α ht₂ U V) →
      ¬ (∃ E Fp : F[X][Y], IsSplitSysESol P α ht₁ E Fp) → IsSplitOutput P α β 1 1) :
    (splitStepTailProg P ht₁ ht₂ α P.natDegree (degX P) (totDeg P) dX_orig dY_orig).cost ≤
        128 * 10 ^ 39 * S ^ 78 + 2810 * S ^ 8 ∧
      SplitStepSpec P α β
        (splitStepTailProg P ht₁ ht₂ α P.natDegree (degX P) (totDeg P) dX_orig dY_orig).eval := by
  set M := 2 ^ splitRounds P; set D_U := splitDegBound P; set dq := totDeg P * 5 ^ splitRounds P
  have ht_eq : max 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2)) = splitRounds P := by
    rw [splitRounds_def]
  have hDU_eq : 7 * (totDeg P + 1) * 50 ^ splitRounds P = splitDegBound P := by
    rw [splitDegBound_def]
  have htail_eq :
      splitStepTailProg P ht₁ ht₂ α P.natDegree (degX P) (totDeg P) dX_orig dY_orig =
        (splitConSolProg ht₂ α M D_U P.natDegree (degX P) dq).bind fun
          | some (_, V) => splitGcdDivProg P V dX_orig dY_orig
          | none => (splitConSolProg ht₁ α M D_U P.natDegree (degX P) dq).bind fun
              | some (_, Fp) => splitGcdDivProg P Fp dX_orig dY_orig
              | none => .pure (.leaf (1, 1)) := by
    rw [splitStepTailProg, ht_eq, hDU_eq]
  have hP_pos : 1 ≤ P.natDegree := by
    have := natDegree_evalBivarXRingHom_eq_add hPα β
    have : (evalBivarXRingHom α P).natDegree ≤ P.natDegree :=
      (evalBivarXRingHom_apply α P).symm ▸ Polynomial.natDegree_map_le
    omega
  have hM1 : 1 ≤ M := Nat.one_le_pow _ 2 (by decide)
  have hdXP_lt : degX P < M := degX_lt_two_pow_splitRounds hP_pos
  have hnot := not_isStable_of_eval_roots hPα hm1 hpHat1
  have hc_sys : ∀ q_t : F[X][Y],
      (splitConSolProg q_t α M D_U P.natDegree (degX P) dq).cost ≤ 64 * 10 ^ 39 * S ^ 78 :=
    fun q_t ↦ (cost_splitConSolProg q_t α M D_U P.natDegree (degX P) dq).trans (by
      have hp := Nat.pow_le_pow_left hS_sys 6
      rw [mul_pow, mul_pow, show (2 : ℕ) ^ 6 = 64 by decide, ← pow_mul, ← pow_mul] at hp
      refine (Nat.mul_le_mul (by decide : 1000 ≤ 10 ^ 3) hp).trans_eq ?_
      rw [← mul_assoc, mul_left_comm (10 ^ 3) 64, ten_pow_add 3 (6 * 6) 39,
        show 13 * 6 = 78 by decide])
  have hspecU := splitConSolProg_spec ht₂ α M D_U P.natDegree (degX P) dq hM1 hdXP_lt h2_ev0
    ((degX_le_totDeg _).trans h2_deg) ((natDegree_le_totDeg _).trans h2_deg)
  rw [htail_eq, FieldProg.cost_bind, FieldProg.eval_bind]; have hcU := hc_sys ht₂
  cases hevU : (splitConSolProg ht₂ α M D_U P.natDegree (degX P) dq).eval with
  | some pUV =>
    rcases pUV with ⟨U, V⟩; rw [hevU] at hspecU; dsimp only
    have hsolU := (isSplitConSol_splitParams_iff_U P α ht₂ U V).mp hspecU
    rcases isSplitSysUSol_iff.mp hsolU with ⟨hV0, _, _, hVY, _, hVX⟩
    obtain ⟨h1, hlt⟩ := clm_nontrivial_gcd_U hP_pos hP_lift h2_deg1 hsolU
    obtain ⟨hgd_c, hgd_sp⟩ := splitGcdDivProg_spec_cost hP_prim hdXP hdYP hV0
      (hVX.trans hdXP) (hVY.trans (by omega)) h1 hlt hnot
    exact ⟨Nat.add_le_add (hcU.trans (Nat.mul_le_mul_right (S ^ 78)
      (Nat.mul_le_mul_right (10 ^ 39) (by decide : 64 ≤ 128))))
      (hgd_c.trans (Nat.mul_le_mul_left 2810 (Nat.pow_le_pow_left hdXY_S 8))), hgd_sp⟩
  | none =>
    rw [hevU] at hspecU; dsimp only; rw [FieldProg.cost_bind, FieldProg.eval_bind]
    have hspecE := splitConSolProg_spec ht₁ α M D_U P.natDegree (degX P) dq hM1 hdXP_lt h1_ev0
      ((degX_le_totDeg _).trans h1_deg) ((natDegree_le_totDeg _).trans h1_deg)
    have hcUE : (splitConSolProg ht₂ α M D_U P.natDegree (degX P) dq).cost +
        (splitConSolProg ht₁ α M D_U P.natDegree (degX P) dq).cost ≤ 128 * 10 ^ 39 * S ^ 78 :=
      (Nat.add_le_add hcU (hc_sys ht₁)).trans_eq add_coeff_mul
    cases hevE : (splitConSolProg ht₁ α M D_U P.natDegree (degX P) dq).eval with
    | some pEF =>
      rcases pEF with ⟨E, Fp⟩; rw [hevE] at hspecE; dsimp only
      have hsolE := (isSplitConSol_splitParams_iff_E P α ht₁ E Fp).mp hspecE
      rcases isSplitSysESol_iff.mp hsolE with ⟨hF0, _, _, hFY, _, hFX⟩
      obtain ⟨h1, hlt⟩ := clm_nontrivial_gcd_E hP_pos hP_lift h1_deg1 hsolE
      obtain ⟨hgd_c, hgd_sp⟩ := splitGcdDivProg_spec_cost hP_prim hdXP hdYP hF0
        (hFX.trans hdXP) (hFY.trans (by omega)) h1 hlt hnot
      rw [← add_assoc]; exact ⟨Nat.add_le_add hcUE (hgd_c.trans
        (Nat.mul_le_mul_left 2810 (Nat.pow_le_pow_left hdXY_S 8))), hgd_sp⟩
    | none =>
      rw [hevE] at hspecE; simp only [FieldProg.cost_pure, FieldProg.eval_pure, add_zero]
      exact ⟨hcUE.trans (Nat.le_add_right _ _), hnone
        (fun ⟨U, V, h⟩ ↦ hspecU ⟨U, V, (isSplitConSol_splitParams_iff_U P α ht₂ U V).mpr h⟩)
        (fun ⟨E, Fp, h⟩ ↦ hspecE ⟨E, Fp, (isSplitConSol_splitParams_iff_E P α ht₁ E Fp).mpr h⟩),
        one_ne_zero, one_ne_zero, one_dvd P, one_dvd P, fun hA ↦ absurd hA hnot.1,
        fun hB ↦ absurd hB hnot.2⟩

private lemma splitHensel_coeff_sum {S : ℕ} (hS1 : 1 ≤ S) :
    5 * S ^ 2 + (480 * S ^ 3 + (8 * 10 ^ 16 * S ^ 30 +
      (128 * 10 ^ 39 * S ^ 78 + 2810 * S ^ 8))) ≤ 10 ^ 43 * S ^ 79 := by
  have h5X : ∀ X : ℕ, X + (X + (X + (X + X))) ≤ 10 * X := fun X ↦ by omega
  refine (Nat.add_le_add (mul_pow_le_79 5 2 S hS1 (by decide) (by decide)) (Nat.add_le_add
    (mul_pow_le_79 480 3 S hS1 (by decide) (by decide)) (Nat.add_le_add
      (c_ten_pow_le 8 16 30 S hS1 (by decide) (by decide) (by decide))
      (Nat.add_le_add (c_ten_pow_le 128 39 78 S hS1 (by decide) (by decide) (by decide))
        (mul_pow_le_79 2810 8 S hS1 (by decide) (by decide)))))).trans ((h5X _).trans_eq ?_)
  rw [← mul_assoc, ten_pow_succ 42]

private lemma splitHensel_arith_bounds (t D_U dX dY d dX_orig dY_orig m : ℕ)
    (hdX : dX ≤ dX_orig) (hdY : dY ≤ dY_orig) (hdtot : d ≤ dX + dY) (hm : m ≤ d)
    (hM : 2 ^ t ≤ 8 * (d + 1) ^ 2) (h5 : 5 ^ t ≤ 512 * (d + 1) ^ 6)
    (hDU : D_U ≤ 1835008 * (d + 1) ^ 13) :
    let S := dX_orig + dY_orig + 1
    1 ≤ S ∧ 2 ^ t + D_U + dY + dX + d * 5 ^ t + 1 ≤ 2 * 10 ^ 6 * S ^ 13 ∧
      (dY_orig + 1) * (dX_orig + 1) + (4 * m ^ 2 + 1) ≤ 5 * S ^ 2 ∧
      60 * (2 * d + 1) ^ 3 ≤ 480 * S ^ 3 ∧
      14000 * (t + 1) * (d * 5 ^ t + 1) ^ 4 ≤ 8 * 10 ^ 16 * S ^ 30 ∧
      5 * S ^ 2 + (480 * S ^ 3 + (8 * 10 ^ 16 * S ^ 30 +
        (128 * 10 ^ 39 * S ^ 78 + 2810 * S ^ 8))) ≤ 10 ^ 43 * S ^ 79 := by
  set S := dX_orig + dY_orig + 1; have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hpow : ∀ {a b : ℕ}, a ≤ b → S ^ a ≤ S ^ b := fun h ↦ Nat.pow_le_pow_right hS1 h
  have hd_S : d + 1 ≤ S := by dsimp [S]; omega
  have hM_le := hM.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hd_S 2))
  have ht_le : t + 1 ≤ 8 * S ^ 2 := (Nat.lt_pow_self (by decide : 1 < 2)).trans_le hM_le
  have h5t_le := h5.trans (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hd_S 6))
  have hDU_le := hDU.trans (Nat.mul_le_mul_left 1835008 (Nat.pow_le_pow_left hd_S 13))
  have hdq_le : d * 5 ^ t ≤ 512 * S ^ 7 :=
    (Nat.mul_le_mul (by omega : d ≤ S) h5t_le).trans_eq (by rw [mul_left_comm S 512, ← pow_succ'])
  have hsys : 2 ^ t + D_U + dY + dX + d * 5 ^ t + 1 ≤ 2 * 10 ^ 6 * S ^ 13 := by
    have hM13 := hM_le.trans (Nat.mul_le_mul_left 8 (hpow (by decide : 2 ≤ 13)))
    have hdq13 := hdq_le.trans (Nat.mul_le_mul_left 512 (hpow (by decide : 7 ≤ 13)))
    have hdeg13 : dY + dX + 1 ≤ 1 * S ^ 13 :=
      (by dsimp [S]; omega : dY + dX + 1 ≤ S).trans (by simpa using hpow (by decide : 1 ≤ 13))
    calc 2 ^ t + D_U + dY + dX + d * 5 ^ t + 1
        = 2 ^ t + (D_U + ((dY + dX + 1) + d * 5 ^ t)) := by omega
      _ ≤ 8 * S ^ 13 + (1835008 * S ^ 13 + (1 * S ^ 13 + 512 * S ^ 13)) :=
          Nat.add_le_add hM13 (Nat.add_le_add hDU_le (Nat.add_le_add hdeg13 hdq13))
      _ = (8 + (1835008 + (1 + 512))) * S ^ 13 := by simp only [add_mul]
      _ ≤ 2 * 10 ^ 6 * S ^ 13 := Nat.mul_le_mul_right _ (by decide)
  have hlin : (dY_orig + 1) * (dX_orig + 1) + (4 * m ^ 2 + 1) ≤ 5 * S ^ 2 := by
    have hdeg_b : (dY_orig + 1) * (dX_orig + 1) ≤ S ^ 2 :=
      (Nat.mul_le_mul (by dsimp [S]; omega) (by dsimp [S]; omega)).trans_eq (sq S).symm
    have hm4 : 4 * m ^ 2 + 1 ≤ 4 * S ^ 2 :=
      (by nlinarith : 4 * m ^ 2 + 1 ≤ 4 * (m + 1) ^ 2).trans
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : m + 1 ≤ S) 2))
    linarith only [hdeg_b, hm4]
  have hseed : 60 * (2 * d + 1) ^ 3 ≤ 480 * S ^ 3 :=
    (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left (by omega : 2 * d + 1 ≤ 2 * S) 3)).trans_eq
      (by ring)
  have hiter : 14000 * (t + 1) * (d * 5 ^ t + 1) ^ 4 ≤ 8 * 10 ^ 16 * S ^ 30 := by
    have hd5 : d * 5 ^ t + 1 ≤ 6 * 10 ^ 2 * S ^ 7 := (Nat.add_le_add hdq_le
      (by simpa using hpow (by decide : 0 ≤ 7))).trans ((add_mul 512 1 _).symm.trans_le
        (Nat.mul_le_mul_right _ (by decide : 513 ≤ 6 * 10 ^ 2)))
    have hc1 : 14000 * (8 * 6 ^ 4) * (10 ^ 2) ^ 4 ≤ 8 * 10 ^ 16 := by
      refine (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 14000 ≤ 2 * 10 ^ 4)
        (by decide : 8 * 6 ^ 4 ≤ 2 * 10 ^ 4)) (pow_mul 10 2 4).symm.le).trans ?_
      rw [show 2 * 10 ^ 4 * (2 * 10 ^ 4) * 10 ^ 8 = 4 * (10 ^ 4 * 10 ^ 4) * 10 ^ 8 by ring,
        ten_pow_add 4 4 8, mul_assoc, ten_pow_add 8 8 16]; omega
    have hring : ∀ c : ℕ, 14000 * (8 * S ^ 2) * (6 * c * S ^ 7) ^ 4 =
        14000 * (8 * 6 ^ 4) * c ^ 4 * S ^ 30 := fun c ↦ by ring
    exact ((Nat.mul_le_mul (Nat.mul_le_mul_left 14000 ht_le)
      (Nat.pow_le_pow_left hd5 4)).trans_eq (hring (10 ^ 2))).trans (Nat.mul_le_mul_right _ hc1)
  exact ⟨hS1, hsys, hlin, hseed, hiter, splitHensel_coeff_sum hS1⟩

private lemma splitStepHenselProg_spec_cost {F : Type u} [Field F] [DecidableEq F] {P : F[X][Y]}
    {α β : F} {m dX_orig dY_orig : ℕ} {pHat : F[X]} (hP_prim : P.IsPrimitive)
    (hdXP : degX P ≤ dX_orig) (hdYP : P.natDegree ≤ dY_orig) (hPα : evalBivarXRingHom α P ≠ 0)
    (hm_eq : m = localRootMult P α β) (hpHat_eq : pHat = localRootCofactor P α β)
    (hm1 : 1 ≤ m) (hpHat1 : 1 ≤ pHat.natDegree) :
    (splitStepHenselProg P α β m pHat dX_orig dY_orig).cost ≤
        10 ^ 43 * (dX_orig + dY_orig + 1) ^ 79 ∧
      SplitStepSpec P α β (splitStepHenselProg P α β m pHat dX_orig dY_orig).eval := by
  subst hm_eq; subst hpHat_eq
  have hpHat0 : localRootCofactor P α β ≠ 0 :=
    fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hpHat1; omega
  have hadd := (natDegree_evalBivarXRingHom_eq_add hPα β).symm
  have htot := totDeg_evalBivarX_le α P
  set m := localRootMult P α β; set pHat := localRootCofactor P α β
  set d := totDeg P; set t := splitRounds P
  have hm_d : m ≤ d := (by omega); have hpHat_d : pHat.natDegree ≤ d := (by omega)
  have hdeg_lin : ((Polynomial.X - Polynomial.C β) ^ m).natDegree ≤ d := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hm_d
  obtain ⟨hs1, hs2, hP_base, hbez_base, _, _, hda0, hdb0⟩ := henselSeedProg_spec P α
    ((Polynomial.X - Polynomial.C β) ^ m) pHat d hdeg_lin hpHat_d
    (isCoprime_pow_localRootCofactor hPα β) (Or.inr hpHat0)
    (evalBivarXRingHom_eq_pow_mul_localRootCofactor P α β)
  set seed := (henselSeedProg ((Polynomial.X - Polynomial.C β) ^ m) pHat d).eval
  have hht_eq := eval_henselQuadIterProg P seed.1 seed.2.1 seed.2.2.1 seed.2.2.2 d t le_rfl
    (by rw [hs1, totDeg_embedY]; exact hdeg_lin) (by rw [hs2, totDeg_embedY]; exact hpHat_d)
    hda0 hdb0
  rw [hs1, hs2] at hP_base hbez_base
  have hht_sub := henselQuadIter_sub_zero_mem_bivarXIdeal hP_base hbez_base t
  obtain ⟨hP_lift, _⟩ := henselQuadIter_mem_bivarXIdeal hP_base hbez_base t
  obtain ⟨hgt_deg, hht_deg, _, _⟩ := totDeg_henselQuadIter_le le_rfl
    (by rw [totDeg_embedY]; exact hdeg_lin) (by rw [totDeg_embedY]; exact hpHat_d) hda0 hdb0 t
  set ht := henselQuadIter P (embedY ((Polynomial.X - Polynomial.C β) ^ m)) (embedY pHat)
    seed.2.2.1 seed.2.2.2 t
  have hg_ev : evalBivarXRingHom α ht.1 = (Polynomial.X - Polynomial.C β) ^ m := by
    have h0 := evalBivarXRingHom_eq_zero_of_mem_bivarXIdeal hht_sub.1
    rwa [map_sub, sub_eq_zero, evalBivarXRingHom_embedY] at h0
  have hh_ev : evalBivarXRingHom α ht.2.1 = pHat := by
    have h0 := evalBivarXRingHom_eq_zero_of_mem_bivarXIdeal hht_sub.2
    rwa [map_sub, sub_eq_zero, evalBivarXRingHom_embedY] at h0
  have hg_deg1 : 1 ≤ (evalBivarXRingHom α ht.1).natDegree := by
    rw [hg_ev, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hm1
  obtain ⟨_, hS_sys, hlin_b, hseed_b, hiter_b, hsum_b⟩ := splitHensel_arith_bounds t
    (splitDegBound P) (degX P) P.natDegree d dX_orig dY_orig m hdXP hdYP
    (totDeg_le_degX_add_natDegree P) hm_d (two_pow_splitRounds_le P)
    (five_pow_splitRounds_le P) (splitDegBound_le P)
  obtain ⟨hc_tail, hs_tail⟩ := splitStepTailProg_spec_cost hP_prim hdXP hdYP le_rfl hPα hm1 hpHat1
    hP_lift hgt_deg hht_deg (hg_ev ▸ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β))
    (hh_ev ▸ hpHat0) hg_deg1 (hh_ev ▸ hpHat1) hS_sys fun hnoU hnoE ↦
      (clm_linear_system_no_sol hP_prim hm1 hpHat1 hbez_base hda0 hdb0 hnoU hnoE).2.2.2
  have hht_s : (henselQuadIterProg P seed.1 seed.2.1 seed.2.2.1 seed.2.2.2 d t).eval = ht := by
    simpa [hs1, hs2, ht] using hht_eq
  obtain ⟨hdeg_ev, hdeg_c⟩ := bivarDegInfoProg_spec P dX_orig dY_orig hdXP hdYP
  have ht_eq : max 1 (Nat.clog 2 (2 * P.natDegree * degX P + 2)) = t := by
    rw [show t = splitRounds P from rfl, splitRounds_def]
  rw [splitStepHenselProg, FieldProg.cost_bind, FieldProg.eval_bind, hdeg_ev]
  dsimp only
  rw [ht_eq, FieldProg.cost_bind, FieldProg.eval_bind, eval_linearSubPowProg,
    FieldProg.cost_bind, FieldProg.eval_bind, FieldProg.cost_bind, FieldProg.eval_bind, hht_s,
    ← add_assoc]
  exact ⟨(Nat.add_le_add ((Nat.add_le_add hdeg_c (cost_linearSubPowProg β m)).trans hlin_b)
    (Nat.add_le_add
      ((cost_henselSeedProg ((Polynomial.X - Polynomial.C β) ^ m) pHat d hdeg_lin hpHat_d).trans
        hseed_b)
      (Nat.add_le_add
        ((cost_henselQuadIterProg P seed.1 seed.2.1 seed.2.2.1 seed.2.2.2 d t).trans hiter_b)
        hc_tail))).trans hsum_b, hs_tail⟩

private noncomputable def splitClassifyProg {F : Type u} [Field F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) : FieldProg F (BaseSplitAct F[X] F[X][Y]) :=
  (bivarEvalXProg P α dX dY).bind fun pα ↦
    (polyFindDegProg pα dY).bind fun optDP ↦
      if optDP.isNone then .pure .uselessZero
      else if optDP.getD 0 = 0 then .pure (.done (1, 1))
      else (polySplitRootPowerProg pα β dY).bind fun mp ↦
        (polyFindDegProg mp.2 dY).bind fun optDH ↦
          if optDH.isNone then .pure (.done (1, 1))
          else if optDH.getD 0 = 0 then .pure (.done (P, 1))
          else if mp.1 = 0 then .pure (.done (1, P)) else .pure (.needHensel mp.1 mp.2)

private lemma splitClassifyProg_spec {F : Type u} [Field F] [DecidableEq F] {P : F[X][Y]}
    (hP0 : P ≠ 0) (α β : F) {dX dY : ℕ} (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (splitClassifyProg P α β dX dY).cost ≤ 20 * (dX + dY + 1) ^ 4 ∧
      match (splitClassifyProg P α β dX dY).eval with
      | .uselessZero => evalBivarXRingHom α P = 0 ∧ ¬ IsStableTypeA P α β ∧ ¬ IsStableTypeB P α β
      | .done out => SplitStepSpec P α β (.leaf out)
      | .needHensel m pHat => evalBivarXRingHom α P ≠ 0 ∧ m = localRootMult P α β ∧
          pHat = localRootCofactor P α β ∧ 1 ≤ m ∧ 1 ≤ pHat.natDegree ∧
          ¬ IsStableTypeA P α β ∧ ¬ IsStableTypeB P α β := by
  set S := dX + dY + 1; have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS12 : S ≤ S ^ 2 := by nlinarith
  have hS24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide : 2 ≤ 4)
  have hc_evX : (bivarEvalXProg P α dX dY).cost ≤ 2 * S ^ 2 :=
    (cost_bivarEvalXProg P α dX dY).trans (by dsimp [S]; nlinarith)
  have hc_findP : (polyFindDegProg (evalBivarXRingHom α P) dY).cost ≤ S :=
    (cost_polyFindDegProg _ dY).trans (by dsimp [S]; omega)
  rw [splitClassifyProg, FieldProg.cost_bind, FieldProg.eval_bind,
    eval_bivarEvalXProg P α dX dY hdX hdY, FieldProg.cost_bind, FieldProg.eval_bind]
  by_cases hPα : evalBivarXRingHom α P = 0
  · rw [eval_polyFindDegProg _ dY (by simp [hPα]), ite_eq_left_iff.mpr fun h ↦ absurd hPα h]
    simp only [Option.isNone_none, ↓reduceIte, FieldProg.cost_pure, FieldProg.eval_pure, add_zero]
    exact ⟨by linarith only [hc_evX, hc_findP, hS12, hS24], hPα,
      fun hA ↦ absurd hPα (isStableTypeA_iff_isClassA.mp hA).evalBivarXRingHom_ne_zero,
      fun hB ↦ absurd hPα (isStableTypeB_iff_isClassB.mp hB).evalBivarXRingHom_ne_zero⟩
  · have hPα_deg : (evalBivarXRingHom α P).natDegree ≤ dY :=
      (evalBivarXRingHom_apply α P) ▸ Polynomial.natDegree_map_le.trans hdY
    rw [eval_polyFindDegProg _ dY hPα_deg, ite_eq_right_iff.mpr fun h ↦ absurd h hPα]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    by_cases hPα0 : (evalBivarXRingHom α P).natDegree = 0
    · simp only [hPα0, ↓reduceIte, FieldProg.cost_pure, FieldProg.eval_pure, add_zero,
        SplitStepSpec]
      exact ⟨by linarith only [hc_evX, hc_findP, hS12, hS24],
        isSplitOutput_one_one_of_natDegree_eq_zero hPα hPα0 β, one_ne_zero, one_ne_zero,
        one_dvd P, one_dvd P, fun hA ↦ by have := (isStableTypeA_iff.mp hA).1; omega,
        fun hB ↦ by have := (isStableTypeB_iff.mp hB).1; omega⟩
    · simp only [hPα0, ↓reduceIte, FieldProg.cost_bind, FieldProg.eval_bind]
      obtain ⟨hfacP, hpHat_ev, _⟩ :=
        polySplitRootPowerProg_spec (evalBivarXRingHom α P) β dY hPα hPα_deg
      set mp := (polySplitRootPowerProg (evalBivarXRingHom α P) β dY).eval
      obtain ⟨hm_eq, hpHat_eq⟩ := eq_localRootMult_and_cofactor hfacP hpHat_ev
      have hpHat0 : mp.2 ≠ 0 :=
        fun h0 ↦ hpHat_ev (by rw [h0, Polynomial.eval_zero])
      have hpHat_deg : mp.2.natDegree ≤ dY := by
        have hmul := congrArg Polynomial.natDegree hfacP
        rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero β)) hpHat0,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hmul; omega
      have hadd : mp.1 + mp.2.natDegree = (evalBivarXRingHom α P).natDegree := by
        rw [hm_eq, hpHat_eq]; exact (natDegree_evalBivarXRingHom_eq_add hPα β).symm
      have hc20 : (bivarEvalXProg P α dX dY).cost +
          ((polyFindDegProg (evalBivarXRingHom α P) dY).cost +
            ((polySplitRootPowerProg (evalBivarXRingHom α P) β dY).cost +
              (polyFindDegProg mp.2 dY).cost)) ≤ 20 * S ^ 4 := by
        have h1 : (polySplitRootPowerProg (evalBivarXRingHom α P) β dY).cost ≤ 16 * S ^ 2 :=
          (cost_polySplitRootPowerProg _ β dY).trans (by dsimp [S]; nlinarith)
        have h2 := (cost_polyFindDegProg mp.2 dY).trans (by dsimp [S]; omega : dY + 1 ≤ S)
        linarith only [hc_evX, hc_findP, h1, h2, hS12, hS24]
      rw [eval_polyFindDegProg mp.2 dY hpHat_deg, ite_eq_right_iff.mpr fun h ↦ absurd h hpHat0]
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      by_cases hpHat_deg0 : mp.2.natDegree = 0
      · simp only [hpHat_deg0, ↓reduceIte, FieldProg.cost_pure, FieldProg.eval_pure, add_zero,
          SplitStepSpec]
        have hA : IsStableTypeA P α β := isStableTypeA_iff_isClassA.mpr
          ((isClassA_iff_localRoot hPα).mpr ⟨by omega, by rwa [← hpHat_eq]⟩)
        exact ⟨hc20, isSplitOutput_self_one_of_isStableTypeA hA, hP0, one_ne_zero, dvd_rfl,
          one_dvd P, fun _ ↦ by simp, fun hB ↦ by
            have := (isClassB_iff_localRoot hPα).mp (isStableTypeB_iff_isClassB.mp hB); omega⟩
      · by_cases hm0 : mp.1 = 0
        · simp only [hpHat_deg0, hm0, ↓reduceIte, FieldProg.cost_pure, FieldProg.eval_pure,
            add_zero, SplitStepSpec]
          have hB : IsStableTypeB P α β := isStableTypeB_iff_isClassB.mpr
            ((isClassB_iff_localRoot hPα).mpr ⟨by rwa [← hm_eq], by rw [← hpHat_eq]; omega⟩)
          exact ⟨hc20, isSplitOutput_one_self_of_isStableTypeB hB, one_ne_zero, hP0, one_dvd P,
            dvd_rfl, fun hA ↦ by
              have := (isClassA_iff_localRoot hPα).mp (isStableTypeA_iff_isClassA.mp hA); omega,
            fun _ ↦ by simp⟩
        · simp only [hpHat_deg0, hm0, ↓reduceIte, FieldProg.cost_pure, FieldProg.eval_pure,
            add_zero]
          have hnot := not_isStable_of_eval_roots hPα (hm_eq ▸ Nat.pos_of_ne_zero hm0)
            (hpHat_eq ▸ Nat.pos_of_ne_zero hpHat_deg0)
          exact ⟨hc20, hPα, hm_eq, hpHat_eq, Nat.pos_of_ne_zero hm0,
            Nat.pos_of_ne_zero hpHat_deg0, hnot.1, hnot.2⟩

private noncomputable def splitStepProg {F : Type u} [Field F] (P : F[X][Y]) (α β : F)
    (dX_orig dY_orig : ℕ) : FieldProg F (SplitStepOut F[X][Y]) :=
  (splitClassifyProg P α β dX_orig dY_orig).bind fun
    | .done out => .pure (.leaf out)
    | .uselessZero => .pure (.leaf (1, 1))
    | .needHensel m pHat => splitStepHenselProg P α β m pHat dX_orig dY_orig

/-- Recursive primitive local-splitting program (Steps 1–4 of `\label{algo:split}`): given
primitive `P` with `P.natDegree ≤ fuel`, `degX P ≤ dX_orig`, `P.natDegree ≤ dY_orig`, recursively
splits `P` via quadratic Hensel lifting, Step-3 linear systems, swell-free bivariate GCD, and exact
division, combining sub-splits with `combineSplitsProg`. -/
noncomputable def splitPrimProg {F : Type u} [Field F] (α β : F) (dX_orig dY_orig : ℕ) :
    ℕ → F[X][Y] → FieldProg F (F[X][Y] × F[X][Y])
  | 0, _ => .pure (1, 1)
  | fuel + 1, P => (splitStepProg P α β dX_orig dY_orig).bind fun
      | .leaf out => .pure out
      | .split A B => (splitPrimProg α β dX_orig dY_orig fuel A).bind fun s₁ ↦
          (splitPrimProg α β dX_orig dY_orig fuel B).bind fun s₂ ↦
            combineSplitsProg s₁.1 s₁.2 s₂.1 s₂.2 dX_orig dY_orig

private lemma splitPrim_cost_alg (a b C : ℕ) :
    C + ((2 * a + 1) * C + (2 * b + 1) * C) = (2 * a + 1 + (2 * b + 1) + 1) * C := by ring

private lemma splitStepProg_spec_cost {F : Type u} [Field F] [DecidableEq F] {P : F[X][Y]}
    (hP_prim : P.IsPrimitive) (α β : F) {dX_orig dY_orig : ℕ}
    (hdXP : degX P ≤ dX_orig) (hdYP : P.natDegree ≤ dY_orig) :
    (splitStepProg P α β dX_orig dY_orig).cost ≤ 2 * 10 ^ 43 * (dX_orig + dY_orig + 1) ^ 79 ∧
      SplitStepSpec P α β (splitStepProg P α β dX_orig dY_orig).eval := by
  set S := dX_orig + dY_orig + 1; have hS1 : 1 ≤ S := by dsimp [S]; omega
  have h20_le := (mul_pow_le_79 20 4 S hS1 (by decide) (by decide)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 10) (by decide : 42 ≤ 43)))
  have h12 : 10 ^ 43 * S ^ 79 ≤ 2 * 10 ^ 43 * S ^ 79 :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hc_cls, hev_cls⟩ := splitClassifyProg_spec hP_prim.ne_zero α β hdXP hdYP
  rw [splitStepProg, FieldProg.cost_bind, FieldProg.eval_bind]
  cases hev : (splitClassifyProg P α β dX_orig dY_orig).eval with
  | uselessZero =>
    rw [hev] at hev_cls; exact absurd hev_cls.1 (evalBivarXRingHom_ne_zero_of_isPrimitive hP_prim α)
  | done out =>
    rw [hev] at hev_cls; simp only [FieldProg.cost_pure, FieldProg.eval_pure, add_zero]
    exact ⟨hc_cls.trans (h20_le.trans h12), hev_cls⟩
  | needHensel m pHat =>
    rw [hev] at hev_cls; obtain ⟨hPα, hm_eq, hpHat_eq, hm1, hpHat1, _, _⟩ := hev_cls
    obtain ⟨hc_hen, hs_hen⟩ := splitStepHenselProg_spec_cost hP_prim hdXP hdYP hPα hm_eq
      hpHat_eq hm1 hpHat1
    exact ⟨((Nat.add_le_add (hc_cls.trans h20_le) hc_hen).trans_eq (two_mul _).symm).trans_eq
      (mul_assoc 2 _ _).symm, hs_hen⟩

private lemma splitPrim_combine_cost_le {F : Type u} [Field F] [DecidableEq F]
    (g₁ g₂ g₁' g₂' : F[X][Y]) (dX dY : ℕ) :
    (combineSplitsProg g₁ g₂ g₁' g₂' dX dY).cost ≤ 2 * 10 ^ 43 * (dX + dY + 1) ^ 79 := by
  set S := dX + dY + 1; have hS1 : 1 ≤ S := by dsimp [S]; omega
  have h4 : (2 * dX + 1) ^ 2 * (2 * dY + 1) ^ 2 ≤ (2 * S) ^ 2 * (2 * S) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by dsimp [S]; omega) 2)
      (Nat.pow_le_pow_left (by dsimp [S]; omega) 2)
  have h96 : 96 ≤ 2 * 10 ^ 43 := (nat_le_pow_ten (by decide : 96 ≤ 10 ^ 2)
    (by decide : 2 ≤ 43)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have h6 : ∀ x : ℕ, 6 * ((2 * x) ^ 2 * (2 * x) ^ 2) = 96 * x ^ 4 := fun x ↦ by ring
  exact (cost_combineSplitsProg g₁ g₂ g₁' g₂' dX dY).trans (((mul_assoc 6 _ _).trans_le
    ((Nat.mul_le_mul_left 6 h4).trans_eq (h6 S))).trans ((Nat.mul_le_mul_left 96
      (Nat.pow_le_pow_right hS1 (by decide : 4 ≤ 79))).trans (Nat.mul_le_mul_right _ h96)))

/-- Correctness and polynomial operation-count bound for `splitPrimProg` whenever `P` is primitive,
`P.natDegree ≤ fuel`, `degX P ≤ dX_orig`, and `P.natDegree ≤ dY_orig`. -/
theorem splitPrimProg_spec {F : Type u} [Field F] [DecidableEq F] (α β : F)
    (dX_orig dY_orig : ℕ) :
    ∀ fuel (P : F[X][Y]),
      P.IsPrimitive → P.natDegree ≤ fuel → degX P ≤ dX_orig → P.natDegree ≤ dY_orig →
      let out := (splitPrimProg α β dX_orig dY_orig fuel P).eval
      IsSplitOutput P α β out.1 out.2 ∧ out.1 ≠ 0 ∧ out.2 ≠ 0 ∧ out.1 ∣ P ∧ out.2 ∣ P ∧
        (IsStableTypeA P α β → out = (P, 1)) ∧ (IsStableTypeB P α β → out = (1, P)) ∧
        (splitPrimProg α β dX_orig dY_orig fuel P).cost ≤
          (2 * (P.natDegree - 1) + 1) * (4 * 10 ^ 43 * (dX_orig + dY_orig + 1) ^ 79) := by
  set S := dX_orig + dY_orig + 1; set C := 4 * 10 ^ 43 * S ^ 79
  have hhalfC : 2 * 10 ^ 43 * S ^ 79 ≤ C :=
    Nat.mul_le_mul_right (S ^ 79) (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
  intro fuel; induction fuel with
  | zero =>
    intro P hP_prim hfuel _ _
    have hdeg0 : (evalBivarXRingHom α P).natDegree = 0 := Nat.eq_zero_of_le_zero (by
      rw [evalBivarXRingHom_apply]
      exact Polynomial.natDegree_map_le.trans (Nat.eq_zero_of_le_zero hfuel).le)
    simp only [splitPrimProg, FieldProg.eval_pure, FieldProg.cost_pure]
    exact ⟨isSplitOutput_one_one_of_natDegree_eq_zero
        (evalBivarXRingHom_ne_zero_of_isPrimitive hP_prim α) hdeg0 β,
      one_ne_zero, one_ne_zero, one_dvd P, one_dvd P,
      fun hA ↦ by have := (isStableTypeA_iff.mp hA).1; omega,
      fun hB ↦ by have := (isStableTypeB_iff.mp hB).1; omega, Nat.zero_le _⟩
  | succ fuel ih =>
    intro P hP_prim hfuel hdXP hdYP
    obtain ⟨hc_step, hstep⟩ := splitStepProg_spec_cost hP_prim α β hdXP hdYP
    rw [splitPrimProg, FieldProg.eval_bind, FieldProg.cost_bind]
    cases hev : (splitStepProg P α β dX_orig dY_orig).eval with
    | leaf out =>
      rcases out with ⟨P₁, P₂⟩; rw [hev] at hstep; dsimp only [SplitStepSpec] at hstep ⊢
      simp only [FieldProg.eval_pure, FieldProg.cost_pure, add_zero]
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2, (hc_step.trans hhalfC).trans (Nat.le_mul_of_pos_left C (by omega))⟩
    | split A B =>
      rw [hev] at hstep; dsimp only [SplitStepSpec] at hstep ⊢
      rcases hstep with ⟨hA_prim, hB_prim, hAB, hA1, hAlt, hB1, hBlt, hAX, hBX, hnotA, hnotB⟩
      have hdeg_add : A.natDegree + B.natDegree = P.natDegree := by
        rw [← hAB, Polynomial.natDegree_mul hA_prim.ne_zero hB_prim.ne_zero]
      obtain ⟨hspA, hA10, hA20, hA1d, hA2d, _, _, hcA⟩ :=
        ih A hA_prim (by omega) (hAX.trans hdXP) (hAlt.le.trans hdYP)
      obtain ⟨hspB, hB10, hB20, hB1d, hB2d, _, _, hcB⟩ :=
        ih B hB_prim (by omega) (hBX.trans hdXP) (hBlt.le.trans hdYP)
      set s₁ := (splitPrimProg α β dX_orig dY_orig fuel A).eval
      set s₂ := (splitPrimProg α β dX_orig dY_orig fuel B).eval
      have hdSub : ∀ {Q R : F[X][Y]}, R ≠ 0 → degX R ≤ degX P → R.natDegree < P.natDegree →
          Q ∣ R → degX Q ≤ dX_orig ∧ Q.natDegree ≤ dY_orig := fun h0 hX hY hQ ↦
        ⟨(degX_of_dvd hQ h0).trans (hX.trans hdXP),
          (Polynomial.natDegree_le_of_dvd hQ h0).trans (hY.le.trans hdYP)⟩
      rw [FieldProg.eval_bind, FieldProg.eval_bind,
        eval_combineSplitsProg s₁.1 s₁.2 s₂.1 s₂.2 dX_orig dY_orig
          (hdSub hA_prim.ne_zero hAX hAlt hA1d).1 (hdSub hA_prim.ne_zero hAX hAlt hA1d).2
          (hdSub hA_prim.ne_zero hAX hAlt hA2d).1 (hdSub hA_prim.ne_zero hAX hAlt hA2d).2
          (hdSub hB_prim.ne_zero hBX hBlt hB1d).1 (hdSub hB_prim.ne_zero hBX hBlt hB1d).2
          (hdSub hB_prim.ne_zero hBX hBlt hB2d).1 (hdSub hB_prim.ne_zero hBX hBlt hB2d).2]
      refine ⟨isSplitOutput_combine hP_prim.ne_zero hAB.symm hspA hspB, mul_ne_zero hA10 hB10,
        mul_ne_zero hA20 hB20, hAB ▸ mul_dvd_mul hA1d hB1d, hAB ▸ mul_dvd_mul hA2d hB2d,
        fun hA ↦ absurd hA hnotA, fun hB ↦ absurd hB hnotB, ?_⟩
      rw [FieldProg.cost_bind, FieldProg.cost_bind]
      have hsc := (Nat.add_le_add hc_step
        (splitPrim_combine_cost_le s₁.1 s₁.2 s₂.1 s₂.2 dX_orig dY_orig)).trans_eq
          (add_coeff_mul (a := 2) (b := 2) (d := 4))
      calc _ = ((splitStepProg P α β dX_orig dY_orig).cost +
              (combineSplitsProg s₁.1 s₁.2 s₂.1 s₂.2 dX_orig dY_orig).cost) +
              ((splitPrimProg α β dX_orig dY_orig fuel A).cost +
                (splitPrimProg α β dX_orig dY_orig fuel B).cost) := by ac_rfl
        _ ≤ (2 * (A.natDegree - 1) + 1 + (2 * (B.natDegree - 1) + 1) + 1) * C :=
            (Nat.add_le_add hsc (Nat.add_le_add hcA hcB)).trans_eq (splitPrim_cost_alg _ _ C)
        _ ≤ _ := Nat.mul_le_mul_right C (by omega)

end SplitPrimitiveProgram

/-! ### 3. Full `Split` Algorithm, Degree Drop, Monic Specialization, and Complexity -/

section FullSplitAlgorithm

/-- Complete deterministic `Split` algorithm: given `P ∈ F[X][Y]`, `(α, β)`,
and degree bounds `(dX, dY)`, handles `P = 0` (`(1, 1)`), stable base cases (`IsStableTypeA` →
`(P, 1)`, `IsStableTypeB` → `(1, P)`), and general inputs by stripping pure-`X` content via
`bivarPrimPartProg` and invoking `splitPrimProg`. -/
noncomputable def splitProg {F : Type u} [Field F] (P : F[X][Y]) (α β : F) (dX dY : ℕ) :
    FieldProg F (F[X][Y] × F[X][Y]) :=
  (bivarIsZeroProg P dX dY).bind fun isZ ↦
    if isZ then .pure (1, 1)
    else
      (bivarPrimPartProg P dX dY).bind fun cP' ↦
        (splitClassifyProg P α β dX dY).bind fun
          | .done out => .pure out
          | .uselessZero => splitPrimProg α β dX dY dY cP'.2
          | .needHensel _ _ => splitPrimProg α β dX dY dY cP'.2

private lemma isSplitOutput_of_C_mul {F : Type*} [Field F] {c : F[X]} {P' P Q₁ Q₂ : F[X][Y]}
    {α β : F} (hc0 : c ≠ 0) (hcP : C c * P' = P) (hP'0 : P' ≠ 0)
    (hsp : IsSplitOutput P' α β Q₁ Q₂) (h1 : Q₁ ∣ P') (h2 : Q₂ ∣ P') :
    IsSplitOutput P α β Q₁ Q₂ ∧ Q₁ ∣ P ∧ Q₂ ∣ P := by
  have hC0 : (C c : F[X][Y]) ≠ 0 := Polynomial.C_ne_zero.mpr hc0
  have hdvdP : P' ∣ P := ⟨C c, by rw [mul_comm, hcP]⟩
  rw [isSplitOutput_iff] at hsp ⊢; rcases hsp with ⟨R₁, R₂, hQ₁, hQ₂, hR⟩
  exact ⟨⟨R₁, R₂, by rw [← hcP, localPartA_mul hC0 hP'0, localPartA_C, one_mul]; exact hQ₁,
    by rw [← hcP, localPartB_mul hC0 hP'0, localPartB_C, one_mul]; exact hQ₂,
    hR.trans (by rw [← hcP, localPartD_mul hC0 hP'0]; exact dvd_mul_left _ _)⟩,
    h1.trans hdvdP, h2.trans hdvdP⟩

/-- Full correctness specification of `splitProg`: whenever `degX P ≤ dX` and
`P.natDegree ≤ dY`, `(P₁, P₂) := (splitProg P α β dX dY).eval` satisfies
`IsSplitOutput P α β P₁ P₂`, `P₁ ≠ 0`, `P₂ ≠ 0`, `(P ≠ 0 → P₁ ∣ P ∧ P₂ ∣ P)`, and exact
preservation `(P, 1)` on `IsStableTypeA` and `(1, P)` on `IsStableTypeB`. -/
theorem splitProg_spec {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    let out := (splitProg P α β dX dY).eval
    IsSplitOutput P α β out.1 out.2 ∧ out.1 ≠ 0 ∧ out.2 ≠ 0 ∧
      (P ≠ 0 → out.1 ∣ P ∧ out.2 ∣ P) ∧
      (IsStableTypeA P α β → out = (P, 1)) ∧ (IsStableTypeB P α β → out = (1, P)) := by
  rw [splitProg, FieldProg.eval_bind, eval_bivarIsZeroProg P dX dY hdX hdY]
  by_cases hP0 : P = 0
  · subst hP0; simp only [decide_true, ↓reduceIte, FieldProg.eval_pure]
    exact ⟨isSplitOutput_iff.mpr ⟨1, 1, by simp, by simp, by simp⟩, one_ne_zero, one_ne_zero,
      fun h ↦ absurd rfl h, fun hA ↦ by have := (isStableTypeA_iff.mp hA).1; simp at this,
      fun hB ↦ by have := (isStableTypeB_iff.mp hB).1; simp at this⟩
  · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte, FieldProg.eval_bind]
    have hPp := bivarPrimPartProg_spec P dX dY hdX hdY
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP0] at hPp
    obtain ⟨hc_mon, hcP, hP'_prim, _, hP'_degY, hP'_degX⟩ := hPp
    set P' := (bivarPrimPartProg P dX dY).eval.2
    have hps := splitPrimProg_spec α β dX dY dY P' hP'_prim (hP'_degY.le.trans hdY)
      (hP'_degX.trans hdX) (hP'_degY.le.trans hdY)
    have hfrom := isSplitOutput_of_C_mul hc_mon.ne_zero hcP hP'_prim.ne_zero
      hps.1 hps.2.2.2.1 hps.2.2.2.2.1
    obtain ⟨_, hev_cls⟩ := splitClassifyProg_spec hP0 α β hdX hdY
    cases hev : (splitClassifyProg P α β dX dY).eval with
    | done out =>
      rw [hev] at hev_cls; simp only [FieldProg.eval_pure, SplitStepSpec] at hev_cls ⊢
      exact ⟨hev_cls.1, hev_cls.2.1, hev_cls.2.2.1, fun _ ↦ ⟨hev_cls.2.2.2.1, hev_cls.2.2.2.2.1⟩,
        hev_cls.2.2.2.2.2.1, hev_cls.2.2.2.2.2.2⟩
    | uselessZero =>
      rw [hev] at hev_cls; exact ⟨hfrom.1, hps.2.1, hps.2.2.1, fun _ ↦ hfrom.2,
        fun hA ↦ absurd hA hev_cls.2.1, fun hB ↦ absurd hB hev_cls.2.2⟩
    | needHensel m pHat =>
      rw [hev] at hev_cls; exact ⟨hfrom.1, hps.2.1, hps.2.2.1, fun _ ↦ hfrom.2,
        fun hA ↦ absurd hA hev_cls.2.2.2.2.2.1, fun hB ↦ absurd hB hev_cls.2.2.2.2.2.2⟩

/-- Algorithmic unstable-input corollary: if
`1 ≤ deg P(α, Y)` and `¬ IsStableAt P α β`, then `(P₁, P₂) := (splitProg P α β dX dY).eval`
satisfies `P₁.natDegree < P.natDegree`, `P₂.natDegree < P.natDegree`, and
`P₁.natDegree + P₂.natDegree ≤ P.natDegree`. -/
theorem splitProg_unstable_deg_lt {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY)
    (hdeg : 1 ≤ (evalBivarXRingHom α P).natDegree) (hunst : ¬ IsStableAt P α β) :
    let out := (splitProg P α β dX dY).eval
    out.1.natDegree < P.natDegree ∧ out.2.natDegree < P.natDegree ∧
      out.1.natDegree + out.2.natDegree ≤ P.natDegree :=
  natDegree_lt_and_add_le_of_not_isStableAt hdeg hunst (splitProg_spec P α β dX dY hdX hdY).1

/-- Monic intro-splitting theorem: when `P` is monic in `Y`,
`localPartD P α β = 1` and `(P₁, P₂) := (splitProg P α β dX dY).eval` satisfies
`Associated P₁ (localPartA P α β) ∧ Associated P₂ (localPartB P α β)`. -/
theorem splitProg_monic_spec {F : Type u} [Field F] [DecidableEq F] {P : F[X][Y]}
    (hP_monic : P.Monic) (α β : F) (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    let out := (splitProg P α β dX dY).eval
    Associated out.1 (localPartA P α β) ∧ Associated out.2 (localPartB P α β) := by
  obtain ⟨R₁, R₂, h₁, h₂, hdvd⟩ := isSplitOutput_iff.mp (splitProg_spec P α β dX dY hdX hdY).1
  rw [localPartD_eq_one_of_monic hP_monic] at hdvd
  have hu₁ := isUnit_of_dvd_one (dvd_trans (dvd_mul_right R₁ R₂) hdvd)
  have hu₂ := isUnit_of_dvd_one (dvd_trans (dvd_mul_left R₂ R₁) hdvd)
  exact ⟨Associated.symm ⟨hu₁.unit, by rw [hu₁.unit_spec, h₁]⟩,
    Associated.symm ⟨hu₂.unit, by rw [hu₂.unit_spec, h₂]⟩⟩

private lemma cost_splitProg_arith (S : ℕ) (hS1 : 1 ≤ S) :
    S ^ 2 ≤ S ^ 80 ∧ S ^ 4 ≤ S ^ 80 ∧ (∀ K, 2 * S * (4 * K * S ^ 79) = 8 * K * S ^ 80) ∧
      (∀ x : ℕ, 490 * x * x ^ 3 = 490 * x ^ 4) ∧
      (∀ U : ℕ, U + (510 * U + 8 * 10 ^ 43 * U) ≤ 10 ^ 44 * U) := by
  refine ⟨Nat.pow_le_pow_right hS1 (by decide), Nat.pow_le_pow_right hS1 (by decide),
    fun K ↦ by ring, fun x ↦ by ring, fun U ↦ ?_⟩
  have hsum := (by omega : U + 510 * U = 511 * U).trans_le
    (Nat.mul_le_mul_right U (nat_le_pow_ten (by decide : 511 ≤ 10 ^ 3) (by omega : 3 ≤ 43)))
  have h10 : ∀ A B : ℕ, A ≤ B → A + 8 * B ≤ 10 * B := fun A B h ↦ by omega
  rw [← add_assoc, mul_assoc 8 (10 ^ 43) U]
  exact (h10 _ _ hsum).trans_eq (by rw [← mul_assoc, ten_pow_succ 43])

/-- Polynomial elementary-operation complexity bound for `splitProg`. -/
theorem cost_splitProg {F : Type u} [Field F] [DecidableEq F] (P : F[X][Y]) (α β : F)
    (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (splitProg P α β dX dY).cost ≤ 10 ^ 44 * (dX + dY + 1) ^ 80 := by
  set S := dX + dY + 1; have hS1 : 1 ≤ S := (by dsimp [S]; omega)
  obtain ⟨hS280, hS480, halg, h490, hU⟩ := cost_splitProg_arith S hS1
  have hXS : dX + 1 ≤ S := (by dsimp [S]; omega); have hYS : dY + 1 ≤ S := (by dsimp [S]; omega)
  have hc_isZ := ((cost_bivarIsZeroProg P dX dY).trans
    ((Nat.mul_le_mul hXS hYS).trans_eq (sq S).symm)).trans hS280
  rw [splitProg, FieldProg.cost_bind, eval_bivarIsZeroProg P dX dY hdX hdY]
  by_cases hP0 : P = 0
  · subst hP0; simp only [decide_true, ↓reduceIte, FieldProg.cost_pure]
    exact (Nat.add_le_add hc_isZ (Nat.zero_le _)).trans (hU (S ^ 80))
  · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte, FieldProg.cost_bind]
    have hPp := bivarPrimPartProg_spec P dX dY hdX hdY
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP0] at hPp
    obtain ⟨_, _, hP'_prim, _, hP'_degY, hP'_degX⟩ := hPp
    set P' := (bivarPrimPartProg P dX dY).eval.2
    have hc_pp := ((cost_bivarPrimPartProg P dX dY hdX).trans ((Nat.mul_le_mul
      (Nat.mul_le_mul_left 490 hYS) (Nat.pow_le_pow_left hXS 3)).trans_eq (h490 S))).trans
      (Nat.mul_le_mul_left 490 hS480)
    have hc_prim : (splitPrimProg α β dX dY dY P').cost ≤ 8 * 10 ^ 43 * S ^ 80 :=
      (((splitPrimProg_spec α β dX dY dY P' hP'_prim (hP'_degY.le.trans hdY) (hP'_degX.trans hdX)
        (hP'_degY.le.trans hdY)).2.2.2.2.2.2.2).trans
        (Nat.mul_le_mul_right _ (by dsimp [S]; omega))).trans_eq (halg (10 ^ 43))
    have hpb := (Nat.add_le_add hc_pp
      ((splitClassifyProg_spec hP0 α β hdX hdY).1.trans (Nat.mul_le_mul_left 20 hS480))).trans_eq
      (by rw [← add_mul] : 490 * S ^ 80 + 20 * S ^ 80 = 510 * S ^ 80)
    rw [← add_assoc (bivarPrimPartProg P dX dY).cost]
    cases (splitClassifyProg P α β dX dY).eval <;>
      simp only [FieldProg.cost_pure, add_zero] <;>
      exact (Nat.add_le_add hc_isZ (by first
        | exact hpb.trans (Nat.le_add_right _ _) | exact Nat.add_le_add hpb hc_prim)).trans
        (hU (S ^ 80))

/-- Finite-field bit-complexity bound for `splitProg`. -/
theorem bitCost_splitProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] (P : F[X][Y])
    (α β : F) (dX dY : ℕ) (hdX : degX P ≤ dX) (hdY : P.natDegree ≤ dY) :
    (splitProg P α β dX dY).bitCost ≤ (10 ^ 44 * (dX + dY + 1) ^ 80 + 1) * (fieldBitLen F) ^ 2 :=
  FieldProg.bitCost_le_of_cost_le _ (cost_splitProg P α β dX dY hdX hdY)

end FullSplitAlgorithm

end Papers.arxiv_2511_05176
