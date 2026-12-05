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

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2511_05176.FieldProgram

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Linear System Solvers and Univariate Subword Interpolation

Deterministic Gauss-Jordan row reduction in `FieldProg F` for homogeneous (`A x = 0`) and
inhomogeneous (`A x = b`) linear systems over an arbitrary field `F`, together with Vandermonde
interpolation over `Polynomial.degreeLT F k`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.solveInhomogProg`: deterministic solver for `Matrix.mulVec A x = b`
  in `O((m + n + 1) ^ 3)` field operations (`solveInhomogProg_spec`, `cost_solveInhomogProg`).
* `Papers.arxiv_2511_05176.solveHomogProg`: deterministic solver for `Matrix.mulVec A x = 0`
  finding a nonzero kernel vector when one exists and whenever `m < n` (`solveHomogProg_spec`,
  `solveHomogProg_isSome_of_lt`, `cost_solveHomogProg`).
* `Papers.arxiv_2511_05176.interpolateSubwordProg`: deterministic interpolation in
  `Polynomial.degreeLT F k` with uniqueness (`interpolateSubwordProg_spec`,
  `interpolateSubwordProg_eq_some_of_unique`, `cost_interpolateSubwordProg`).

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  Section 4, Section 5.2 (`\label{algo:det-gs-algo}`, Step 3), and
  Section 6.2 (`\label{algo:split}`, Step 3).
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial

universe u

/-! ### Vector Primitives and Gauss-Jordan Pivot Representation -/

private structure Pivot (F : Type u) (n : ℕ) where
  col : Fin n
  row : Fin n → F
  rhs : F

private lemma sq_le_cube (a : ℕ) : (a + 1) ^ 2 ≤ (a + 1) ^ 3 := by simp [pow_succ']

private lemma sum_sub_mul_dot {F : Type u} [Field F] {n : ℕ} (c : F) (v w x : Fin n → F) :
    ∑ j, (v j - c * w j) * x j = (∑ j, v j * x j) - c * ∑ j, w j * x j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def vecProg {F : Type u} [Zero F] {n : ℕ} (f : Fin n → FieldProg F F) :
    FieldProg F (Fin n → F) :=
  (FieldProg.listMapProg f (List.finRange n)).map fun xs j ↦ xs.getD j.val 0

private theorem eval_vecProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (f : Fin n → FieldProg F F) : (vecProg f).eval = fun j ↦ (f j).eval :=
  funext fun j ↦ by simp [vecProg, List.getD_eq_getElem?_getD, List.getElem_finRange]

private theorem cost_vecProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (f : Fin n → FieldProg F F) {B : ℕ} (hB : ∀ j, (f j).cost ≤ B) :
    (vecProg f).cost ≤ n * B := by
  simpa [vecProg] using FieldProg.cost_listMapProg_le f (List.finRange n) B (fun j _ ↦ hB j)

private def subMulVecProg {F : Type u} [Zero F] {n : ℕ} (c : F) (v w : Fin n → F) :
    FieldProg F (Fin n → F) :=
  vecProg fun j ↦ (FieldProg.mulOp c (w j)).bind (FieldProg.subOp (v j))

private theorem eval_subMulVecProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (c : F) (v w : Fin n → F) : (subMulVecProg c v w).eval = fun j ↦ v j - c * w j := by
  simp [subMulVecProg, eval_vecProg]

private theorem cost_subMulVecProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (c : F) (v w : Fin n → F) : (subMulVecProg c v w).cost ≤ 2 * n := by
  have h := cost_vecProg (fun j ↦ (FieldProg.mulOp c (w j)).bind (FieldProg.subOp (v j)))
    (B := 2) (fun _ ↦ by simp)
  rw [subMulVecProg]; linarith

private def scaleVecProg {F : Type u} [Zero F] {n : ℕ} (s : F) (v : Fin n → F) :
    FieldProg F (Fin n → F) := vecProg fun j ↦ FieldProg.mulOp s (v j)

private theorem eval_scaleVecProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (s : F) (v : Fin n → F) : (scaleVecProg s v).eval = fun j ↦ s * v j := by
  simp [scaleVecProg, eval_vecProg]

private theorem cost_scaleVecProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (s : F) (v : Fin n → F) : (scaleVecProg s v).cost ≤ n := by
  have h := cost_vecProg (fun j ↦ FieldProg.mulOp s (v j)) (B := 1) (fun _ ↦ by simp)
  rw [scaleVecProg]; linarith

private def findNonzeroColAux {F : Type u} {n : ℕ} (v : Fin n → F) :
    List (Fin n) → FieldProg F (Option (Fin n))
  | [] => .pure none
  | j :: js =>
      (FieldProg.isZeroOp (v j)).bind fun z ↦
        if z then findNonzeroColAux v js else .pure (some j)

private def findNonzeroColProg {F : Type u} {n : ℕ} (v : Fin n → F) :
    FieldProg F (Option (Fin n)) := findNonzeroColAux v (List.finRange n)

private theorem findNonzeroColProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (v : Fin n → F) :
    (findNonzeroColProg v).cost ≤ n ∧
      match (findNonzeroColProg v).eval with
      | none => ∀ j : Fin n, v j = 0
      | some c => v c ≠ 0 := by
  have haux : ∀ js : List (Fin n),
      (findNonzeroColAux v js).cost ≤ js.length ∧
        match (findNonzeroColAux v js).eval with
        | none => ∀ j ∈ js, v j = 0
        | some c => v c ≠ 0 := fun js ↦ by
    induction js with
    | nil => simp [findNonzeroColAux]
    | cons j js ih =>
      by_cases hj : v j = 0
      · simp only [findNonzeroColAux, FieldProg.cost_bind, FieldProg.cost_isZeroOp,
          FieldProg.eval_bind, FieldProg.eval_isZeroOp, decide_eq_true_eq.mpr hj, ↓reduceIte,
          List.length_cons]
        refine ⟨by omega, ?_⟩
        cases hres : (findNonzeroColAux v js).eval with
        | none =>
          rw [hres] at ih
          exact fun k hk ↦ (List.mem_cons.mp hk).elim (· ▸ hj) (ih.2 k)
        | some c => rw [hres] at ih; exact ih.2
      · simp [findNonzeroColAux, hj]
  obtain ⟨hc, hev⟩ := haux (List.finRange n)
  rw [findNonzeroColProg]
  refine ⟨by simpa using hc, ?_⟩
  cases hres : (findNonzeroColAux v (List.finRange n)).eval with
  | none => rw [hres] at hev; exact fun j ↦ hev j (List.mem_finRange j)
  | some c => rw [hres] at hev; exact hev

/-! ### Deterministic Gauss-Jordan Row Reduction -/

private def elimOneProg {F : Type u} [Zero F] {n : ℕ} (vr : (Fin n → F) × F) (p : Pivot F n) :
    FieldProg F ((Fin n → F) × F) :=
  let c := vr.1 p.col
  (subMulVecProg c vr.1 p.row).bind fun v' ↦
    ((FieldProg.mulOp c p.rhs).bind (FieldProg.subOp vr.2)).map (v', ·)

private theorem elimOneProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (v : Fin n → F) (r : F) (p : Pivot F n) :
    (elimOneProg (v, r) p).eval = (fun j ↦ v j - v p.col * p.row j, r - v p.col * p.rhs) ∧
      (elimOneProg (v, r) p).cost ≤ 2 * n + 2 := by
  refine ⟨by simp [elimOneProg, eval_subMulVecProg], ?_⟩
  rw [elimOneProg, FieldProg.cost_bind]
  have hsub := cost_subMulVecProg (v p.col) v p.row
  simp only [FieldProg.cost_map, FieldProg.cost_bind, FieldProg.cost_mulOp,
    FieldProg.eval_mulOp, FieldProg.cost_subOp]
  omega

private def reduceRowProg {F : Type u} [Zero F] {n : ℕ} (pivots : List (Pivot F n))
    (v₀ : Fin n → F) (r₀ : F) : FieldProg F ((Fin n → F) × F) :=
  FieldProg.listFoldlProg elimOneProg (v₀, r₀) pivots

private theorem reduceRowProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (ps : List (Pivot F n)) (hnodup : (ps.map Pivot.col).Nodup)
    (hortho : ∀ p ∈ ps, ∀ q ∈ ps, p.row q.col = if p.col = q.col then 1 else 0)
    (v₀ : Fin n → F) (r₀ : F) :
    let vr := (reduceRowProg ps v₀ r₀).eval
    (∀ p ∈ ps, vr.1 p.col = 0) ∧
      (∀ x : Fin n → F, (∀ p ∈ ps, ∑ j, p.row j * x j = p.rhs) →
        (∑ j, vr.1 j * x j = vr.2 ↔ ∑ j, v₀ j * x j = r₀)) ∧
      (reduceRowProg ps v₀ r₀).cost ≤ ps.length * (2 * n + 2) := by
  suffices ∀ (seen : List (Fin n)) (v : Fin n → F) (r : F),
      (∀ c ∈ seen, v c = 0) →
      (∀ p ∈ ps, ∀ c ∈ seen, p.row c = 0) →
      let vr := (reduceRowProg ps v r).eval
      ((∀ c ∈ seen, vr.1 c = 0) ∧ (∀ p ∈ ps, vr.1 p.col = 0)) ∧
        (∀ x : Fin n → F, (∀ p ∈ ps, ∑ j, p.row j * x j = p.rhs) →
          (∑ j, vr.1 j * x j = vr.2 ↔ ∑ j, v j * x j = r)) ∧
        (reduceRowProg ps v r).cost ≤ ps.length * (2 * n + 2) by
    obtain ⟨⟨_, hz⟩, heq, hc⟩ := this [] v₀ r₀ (by simp) (by simp)
    exact ⟨hz, heq, hc⟩
  induction ps with
  | nil => intro seen v r hsz _; simpa [reduceRowProg] using hsz
  | cons p ps' ih =>
    intro seen v r hsz hso
    obtain ⟨hp_notin, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hortho' : ∀ q₁ ∈ ps', ∀ q₂ ∈ ps', q₁.row q₂.col = if q₁.col = q₂.col then 1 else 0 :=
      fun q₁ h₁ q₂ h₂ ↦ hortho q₁ (List.mem_cons_of_mem p h₁) q₂ (List.mem_cons_of_mem p h₂)
    have hp_self : p.row p.col = 1 := by
      simpa using hortho p List.mem_cons_self p List.mem_cons_self
    set v₁ : Fin n → F := fun j ↦ v j - v p.col * p.row j
    set r₁ : F := r - v p.col * p.rhs
    obtain ⟨hev1, hc1⟩ := elimOneProg_spec v r p
    have hsz' : ∀ c ∈ p.col :: seen, v₁ c = 0 := fun c hc ↦
      (List.mem_cons.mp hc).elim (fun h ↦ by simp [h, v₁, hp_self])
        (fun hc' ↦ by simp [v₁, hsz c hc', hso p List.mem_cons_self c hc'])
    have hso' : ∀ q ∈ ps', ∀ c ∈ p.col :: seen, q.row c = 0 := fun q hq c hc ↦
      (List.mem_cons.mp hc).elim
        (fun h ↦ by
          have hne : q.col ≠ p.col := fun e ↦ hp_notin (e ▸ List.mem_map_of_mem hq)
          simpa [h, hne] using hortho q (List.mem_cons_of_mem p hq) p List.mem_cons_self)
        (hso q (List.mem_cons_of_mem p hq) c)
    obtain ⟨⟨hz_seen, hz_ps⟩, heq_ps, hc_ps⟩ := ih hnodup' hortho' (p.col :: seen) v₁ r₁ hsz' hso'
    have hev_cons : (reduceRowProg (p :: ps') v r).eval = (reduceRowProg ps' v₁ r₁).eval := by
      simp [reduceRowProg, hev1, v₁, r₁]
    refine ⟨?_, fun x hx ↦ ?_, ?_⟩
    · rw [hev_cons]
      refine ⟨fun c hc ↦ hz_seen c (List.mem_cons_of_mem p.col hc), fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with hqp | hq'
      · exact hqp ▸ hz_seen p.col List.mem_cons_self
      · exact hz_ps q hq'
    · rw [hev_cons, heq_ps x (fun q hq ↦ hx q (List.mem_cons_of_mem p hq)),
        show ∑ j, v₁ j * x j = (∑ j, v j * x j) - v p.col * p.rhs by
          rw [sum_sub_mul_dot, hx p List.mem_cons_self]]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [r₁, h]⟩
    · simp only [reduceRowProg, FieldProg.listFoldlProg_cons, FieldProg.cost_bind, hev1,
        List.length_cons]
      calc (elimOneProg (v, r) p).cost + (FieldProg.listFoldlProg elimOneProg (v₁, r₁) ps').cost
          ≤ (2 * n + 2) + ps'.length * (2 * n + 2) := Nat.add_le_add hc1 hc_ps
        _ = (ps'.length + 1) * (2 * n + 2) := by ring

private def backElimOneProg {F : Type u} [Zero F] {n : ℕ} (q p : Pivot F n) :
    FieldProg F (Pivot F n) :=
  (elimOneProg (p.row, p.rhs) q).map fun vr ↦ ⟨p.col, vr.1, vr.2⟩

private def gjPivotStepProg {F : Type u} [Field F] {n : ℕ} (pivots : List (Pivot F n))
    (vr : (Fin n → F) × F) : FieldProg F (Option (List (Pivot F n))) :=
  (findNonzeroColProg vr.1).bind fun optC ↦
    match optC with
    | none => (FieldProg.isZeroOp vr.2).map fun z ↦ if z then some pivots else none
    | some c_new =>
        (FieldProg.invOp (vr.1 c_new)).bind fun invVal ↦
          (scaleVecProg invVal vr.1).bind fun v_new ↦
            (FieldProg.mulOp invVal vr.2).bind fun rhs_new ↦
              (FieldProg.listMapProg (backElimOneProg ⟨c_new, v_new, rhs_new⟩) pivots).map
                fun upd ↦ some (⟨c_new, v_new, rhs_new⟩ :: upd)

private def gjRowStepProg {F : Type u} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) (r : ℕ) (state : Option (List (Pivot F n))) :
    FieldProg F (Option (List (Pivot F n))) :=
  if hr : r < m then
    match state with
    | none => .pure none
    | some pivots => (reduceRowProg pivots (A ⟨r, hr⟩) (b ⟨r, hr⟩)).bind (gjPivotStepProg pivots)
  else
    .pure state

private def GJInv {F : Type u} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) (r : ℕ) : Option (List (Pivot F n)) → Prop
  | none => ¬ ∃ x : Fin n → F, ∀ i : Fin m, i.val < r → ∑ j, A i j * x j = b i
  | some pivots =>
      (pivots.map Pivot.col).Nodup ∧
        (∀ p ∈ pivots, ∀ q ∈ pivots, p.row q.col = if p.col = q.col then 1 else 0) ∧
        (∀ x : Fin n → F,
          (∀ i : Fin m, i.val < r → ∑ j, A i j * x j = b i) ↔
            (∀ p ∈ pivots, ∑ j, p.row j * x j = p.rhs)) ∧
        pivots.length ≤ r

private theorem gjRowStepProg_spec {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) {r : ℕ} (hr : r < m)
    (state : Option (List (Pivot F n))) (hinv : GJInv A b r state) :
    GJInv A b (r + 1) (gjRowStepProg A b r state).eval ∧
      (gjRowStepProg A b r state).cost ≤ 4 * (m + n + 1) ^ 2 := by
  cases state with
  | none =>
    simp only [gjRowStepProg, hr, ↓reduceDIte, FieldProg.eval_pure, FieldProg.cost_pure, GJInv]
    exact ⟨fun ⟨x, hx⟩ ↦ hinv ⟨x, fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)⟩, Nat.zero_le _⟩
  | some pivots =>
    obtain ⟨hnodup, hortho, heq_sys, hlen⟩ := hinv
    set i₀ : Fin m := ⟨r, hr⟩
    obtain ⟨hz_piv, hred_iff, hred_cost⟩ := reduceRowProg_spec pivots hnodup hortho (A i₀) (b i₀)
    set vr := (reduceRowProg pivots (A i₀) (b i₀)).eval
    obtain ⟨hfind_cost, hfind_spec⟩ := findNonzeroColProg_spec vr.1
    simp only [gjRowStepProg, hr, ↓reduceDIte, FieldProg.eval_bind, FieldProg.cost_bind]
    cases hoptC : (findNonzeroColProg vr.1).eval with
    | none =>
      rw [hoptC] at hfind_spec
      have hvr_sum : ∀ x : Fin n → F, ∑ j, vr.1 j * x j = 0 := fun x ↦ by simp [hfind_spec]
      have hpiv_cost : (gjPivotStepProg pivots vr).cost ≤ n + 1 := by
        rw [gjPivotStepProg, FieldProg.cost_bind, hoptC]
        simp only [FieldProg.cost_map, FieldProg.cost_isZeroOp]; omega
      by_cases hrz : vr.2 = 0
      · have hev : (gjPivotStepProg pivots vr).eval = some pivots := by
          simp [gjPivotStepProg, hoptC, hrz]
        refine ⟨?_, by nlinarith⟩
        rw [hev]
        refine ⟨hnodup, hortho, fun x ↦ ?_, hlen.trans (Nat.le_succ r)⟩
        refine ⟨fun hx ↦ (heq_sys x).mp fun i hi ↦ hx i (Nat.lt_succ_of_lt hi), fun hpiv i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq_i
        · exact (heq_sys x).mpr hpiv i hlt
        · rw [(Fin.ext heq_i : i = i₀), ← hred_iff x hpiv, hvr_sum x, hrz]
      · have hev : (gjPivotStepProg pivots vr).eval = none := by simp [gjPivotStepProg, hoptC, hrz]
        refine ⟨?_, by nlinarith⟩
        rw [hev]
        rintro ⟨x, hx⟩
        have hpiv := (heq_sys x).mp fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
        have hrow := (hred_iff x hpiv).mpr (hx i₀ (Nat.lt_succ_self r))
        rw [hvr_sum x] at hrow
        exact hrz hrow.symm
    | some c_new =>
      rw [hoptC] at hfind_spec
      have hc_notin : c_new ∉ pivots.map Pivot.col := fun hc_mem ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc_mem
        exact hfind_spec (hz_piv p hp)
      set invVal := (vr.1 c_new)⁻¹
      have hinv_ne : invVal ≠ 0 := inv_ne_zero hfind_spec
      set v_new : Fin n → F := fun j ↦ invVal * vr.1 j
      set rhs_new : F := invVal * vr.2
      set q_new : Pivot F n := ⟨c_new, v_new, rhs_new⟩
      have hv_new_self : v_new c_new = 1 := inv_mul_cancel₀ hfind_spec
      have hv_new_piv : ∀ q ∈ pivots, v_new q.col = 0 := fun q hq ↦ by simp [v_new, hz_piv q hq]
      set updPiv : Pivot F n → Pivot F n := fun p ↦
        ⟨p.col, fun j ↦ p.row j - p.row c_new * v_new j, p.rhs - p.row c_new * rhs_new⟩
      have hback_ev :
          (FieldProg.listMapProg (backElimOneProg q_new) pivots).eval = pivots.map updPiv := by
        simp [backElimOneProg, (elimOneProg_spec _ _ q_new).1, q_new, updPiv]
      have hback_cost : ∀ q : Pivot F n,
          (FieldProg.listMapProg (backElimOneProg q) pivots).cost ≤
            pivots.length * (2 * n + 2) := fun q ↦
        FieldProg.cost_listMapProg_le _ pivots (2 * n + 2) fun p _ ↦ by
          simpa [backElimOneProg] using (elimOneProg_spec p.row p.rhs q).2
      set pivots' : List (Pivot F n) := q_new :: pivots.map updPiv
      have hev : (gjPivotStepProg pivots vr).eval = some pivots' := by
        rw [gjPivotStepProg, FieldProg.eval_bind, hoptC]
        dsimp only
        rw [FieldProg.eval_bind, FieldProg.eval_invOp,
          FieldProg.eval_bind, eval_scaleVecProg invVal vr.1,
          FieldProg.eval_bind, FieldProg.eval_mulOp, FieldProg.eval_map, hback_ev]
      have hpiv_cost :
          (gjPivotStepProg pivots vr).cost ≤
            n + (1 + (n + (1 + pivots.length * (2 * n + 2)))) := by
        rw [gjPivotStepProg, FieldProg.cost_bind, hoptC]
        dsimp only
        rw [FieldProg.cost_bind, FieldProg.cost_invOp, FieldProg.eval_invOp,
          FieldProg.cost_bind, eval_scaleVecProg invVal vr.1,
          FieldProg.cost_bind, FieldProg.cost_mulOp, FieldProg.eval_mulOp, FieldProg.cost_map]
        have hsc := cost_scaleVecProg invVal vr.1
        have hbc := hback_cost ⟨c_new, fun j ↦ invVal * vr.1 j, (vr.1 c_new)⁻¹ * vr.2⟩
        dsimp only [invVal] at hsc hbc ⊢
        omega
      refine ⟨?_, by nlinarith⟩
      rw [hev]
      refine ⟨?_, ?_, fun x ↦ ?_, by simp only [pivots', List.length_cons, List.length_map]; omega⟩
      · simp only [pivots', q_new, List.map_cons, List.map_map]
        exact List.nodup_cons.mpr ⟨hc_notin, hnodup⟩
      · intro p' hp' q' hq'
        rcases List.mem_cons.mp hp' with rfl | hp_map
        · rcases List.mem_cons.mp hq' with rfl | hq_map
          · simp [q_new, hv_new_self]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq_map
            have hne : c_new ≠ q.col := fun h ↦ hc_notin (h ▸ List.mem_map_of_mem hq)
            simp [q_new, updPiv, hne, hv_new_piv q hq]
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_map
          rcases List.mem_cons.mp hq' with rfl | hq_map
          · have hne : p.col ≠ c_new := fun h ↦ hc_notin (h ▸ List.mem_map_of_mem hp)
            simp [q_new, updPiv, hne, hv_new_self]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq_map
            simp [updPiv, hv_new_piv q hq, hortho p hp q hq]
      · have hnew_iff : ∑ j, v_new j * x j = rhs_new ↔ ∑ j, vr.1 j * x j = vr.2 := by
          have hsum_scale : ∑ j, v_new j * x j = invVal * ∑ j, vr.1 j * x j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [v_new, mul_assoc]
          rw [hsum_scale]
          exact ⟨fun h ↦ mul_left_cancel₀ hinv_ne h, fun h ↦ by simp [rhs_new, h]⟩
        have hpiv'_iff :
            (∀ p' ∈ pivots', ∑ j, p'.row j * x j = p'.rhs) ↔
              (∑ j, v_new j * x j = rhs_new ∧ ∀ p ∈ pivots, ∑ j, p.row j * x j = p.rhs) := by
          simp only [pivots', q_new, List.forall_mem_cons, List.forall_mem_map]
          refine and_congr_right fun hnew ↦ forall₂_congr fun p _ ↦ ?_
          have hsub : ∑ j, (updPiv p).row j * x j =
              (∑ j, p.row j * x j) - p.row c_new * rhs_new := by
            dsimp only [updPiv]; rw [sum_sub_mul_dot, hnew]
          rw [hsub]
          exact ⟨fun h ↦ by linear_combination h, fun h ↦ by simp [updPiv, h]⟩
        rw [hpiv'_iff, hnew_iff]
        refine ⟨fun hx ↦ ?_, fun ⟨hvr, hpiv⟩ i hi ↦ ?_⟩
        · have hpiv := (heq_sys x).mp fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
          exact ⟨(hred_iff x hpiv).mpr (hx i₀ (Nat.lt_succ_self r)), hpiv⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq_i
          · exact (heq_sys x).mpr hpiv i hlt
          · exact (Fin.ext heq_i : i = i₀) ▸ (hred_iff x hpiv).mp hvr

private def gaussJordanProg {F : Type u} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (b : Fin m → F) : FieldProg F (Option (List (Pivot F n))) :=
  FieldProg.rangeFoldProg m (gjRowStepProg A b) (some [])

private theorem gaussJordanProg_spec {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    GJInv A b m (gaussJordanProg A b).eval ∧
      (gaussJordanProg A b).cost ≤ 4 * (m + n + 1) ^ 3 := by
  suffices ∀ r ≤ m,
      GJInv A b r (FieldProg.rangeFoldProg r (gjRowStepProg A b) (some [])).eval ∧
        (FieldProg.rangeFoldProg r (gjRowStepProg A b) (some [])).cost ≤
          r * (4 * (m + n + 1) ^ 2) by
    obtain ⟨hinv, hc⟩ := this m le_rfl
    rw [gaussJordanProg]
    refine ⟨hinv, ?_⟩
    calc (FieldProg.rangeFoldProg m (gjRowStepProg A b) (some [])).cost
        ≤ m * (4 * (m + n + 1) ^ 2) := hc
      _ ≤ (m + n + 1) * (4 * (m + n + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (m + n + 1) ^ 3 := by ring
  intro r hr
  induction r with
  | zero =>
    simp only [FieldProg.rangeFoldProg_zero, FieldProg.eval_pure, FieldProg.cost_pure, GJInv,
      zero_mul]
    exact ⟨⟨List.nodup_nil, by simp, fun _ ↦ by simp, le_rfl⟩, le_rfl⟩
  | succ r ih =>
    obtain ⟨hinv_r, hc_r⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨hinv_next, hc_next⟩ := gjRowStepProg_spec A b hr _ hinv_r
    simp only [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind, FieldProg.cost_bind]
    refine ⟨hinv_next, ?_⟩
    calc (FieldProg.rangeFoldProg r (gjRowStepProg A b) (some [])).cost +
          (gjRowStepProg A b r (FieldProg.rangeFoldProg r (gjRowStepProg A b) (some [])).eval).cost
        ≤ r * (4 * (m + n + 1) ^ 2) + 4 * (m + n + 1) ^ 2 := Nat.add_le_add hc_r hc_next
      _ = (r + 1) * (4 * (m + n + 1) ^ 2) := by ring

private def pivotLookup {α : Type*} [DecidableEq α] {β : Type*} (d : β) :
    List (α × β) → α → β
  | [], _ => d
  | (k, v) :: rest, x => if x = k then v else pivotLookup d rest x

private theorem pivotLookup_eq_of_mem {α : Type*} [DecidableEq α] {β : Type*} (d : β)
    {kvs : List (α × β)} (hnd : (kvs.map Prod.fst).Nodup) {k : α} {v : β}
    (hmem : (k, v) ∈ kvs) : pivotLookup d kvs k = v := by
  induction kvs with
  | nil => simp at hmem
  | cons kv rest ih =>
    obtain ⟨hk_notin, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [pivotLookup]
    · have hne : k ≠ kv.1 := fun h ↦ hk_notin (h ▸ List.mem_map_of_mem hmem')
      simp [pivotLookup, hne, ih hnd' hmem']

private theorem pivotLookup_eq_of_not_mem {α : Type*} [DecidableEq α] {β : Type*} (d : β)
    (kvs : List (α × β)) {k : α} (hnot : k ∉ kvs.map Prod.fst) :
    pivotLookup d kvs k = d := by
  induction kvs with
  | nil => rfl
  | cons kv rest ih =>
    have hne : k ≠ kv.1 := fun h ↦ hnot (by simp [h])
    simp [pivotLookup, hne, ih fun h ↦ hnot (List.mem_cons_of_mem _ h)]

private lemma sum_pivot_mul_lookup {F : Type u} [Field F] {n : ℕ}
    {pivots : List (Pivot F n)} (hnodup : (pivots.map Pivot.col).Nodup)
    (hortho : ∀ p ∈ pivots, ∀ q ∈ pivots, p.row q.col = if p.col = q.col then 1 else 0)
    (val : Pivot F n → F) {p : Pivot F n} (hp : p ∈ pivots) :
    ∑ j : Fin n, p.row j * pivotLookup 0 (pivots.map fun q ↦ (q.col, val q)) j = val p := by
  set kvs := pivots.map fun q ↦ (q.col, val q)
  have hkvs_fst : kvs.map Prod.fst = pivots.map Pivot.col := by simp [kvs, List.map_map]
  have hkvs_nd : (kvs.map Prod.fst).Nodup := hkvs_fst ▸ hnodup
  have hterm : ∀ j : Fin n, p.row j * pivotLookup 0 kvs j = if j = p.col then val p else 0 := by
    intro j
    by_cases hj : j = p.col
    · subst hj
      simp [show p.row p.col = 1 by simpa using hortho p hp p hp,
        pivotLookup_eq_of_mem 0 hkvs_nd (List.mem_map_of_mem hp)]
    · simp only [hj, ↓reduceIte]
      by_cases hmem : j ∈ pivots.map Pivot.col
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
        simp [show p.row q.col = 0 by simpa [Ne.symm hj] using hortho p hp q hq]
      · simp [pivotLookup_eq_of_not_mem 0 kvs (hkvs_fst ▸ hmem)]
  simp [hterm]

private theorem mulVec_eq_iff {F : Type u} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (b : Fin m → F) :
    Matrix.mulVec A x = b ↔ ∀ i : Fin m, i.val < m → ∑ j, A i j * x j = b i := by
  rw [funext_iff]
  exact forall_congr' fun i ↦
    ⟨fun h _ ↦ by simpa [Matrix.mulVec, dotProduct] using h,
     fun h ↦ by simpa [Matrix.mulVec, dotProduct] using h i.isLt⟩

/-! ### Inhomogeneous Linear System Solver (`A x = b`) -/

/-- Deterministic Gauss-Jordan solver for the inhomogeneous linear system `Matrix.mulVec A x = b`
over `F`, returning `some x` when solvable and `none` when inconsistent. -/
noncomputable def solveInhomogProg {F : Type u} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) : FieldProg F (Option (Fin n → F)) :=
  (gaussJordanProg A b).map fun optPivs ↦
    optPivs.map fun pivots ↦ pivotLookup 0 (pivots.map fun p ↦ (p.col, p.rhs))

/-- Correctness of `solveInhomogProg`: outputs a valid solution `x` with `Matrix.mulVec A x = b`
when solvable, and `none` if and only if no solution exists. -/
theorem solveInhomogProg_spec {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    match (solveInhomogProg A b).eval with
    | some x => Matrix.mulVec A x = b
    | none => ¬ ∃ x : Fin n → F, Matrix.mulVec A x = b := by
  obtain ⟨hinv, _⟩ := gaussJordanProg_spec A b
  simp only [solveInhomogProg, FieldProg.eval_map]
  cases hgj : (gaussJordanProg A b).eval with
  | none =>
    rw [hgj] at hinv
    exact fun ⟨x, hx⟩ ↦ hinv ⟨x, (mulVec_eq_iff A x b).mp hx⟩
  | some pivots =>
    rw [hgj] at hinv
    obtain ⟨hnodup, hortho, heq_sys, _⟩ := hinv
    dsimp only [Option.map]
    exact (mulVec_eq_iff A _ b).mpr ((heq_sys _).mpr fun p hp ↦
      sum_pivot_mul_lookup hnodup hortho Pivot.rhs hp)

/-- Inhomogeneous linear solver `solveInhomogProg A b` executes at most `4 * (m + n + 1) ^ 3`
elementary field operations. -/
theorem cost_solveInhomogProg {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    (solveInhomogProg A b).cost ≤ 4 * (m + n + 1) ^ 3 := by
  simpa [solveInhomogProg] using (gaussJordanProg_spec A b).2

/-! ### Homogeneous Linear System Solver (`A x = 0`) -/

/-- Deterministic Gauss-Jordan solver for the homogeneous linear system `Matrix.mulVec A x = 0`
over `F`, returning `some x` with `x ≠ 0` when a nontrivial kernel vector exists and `none` when
the kernel is trivial. -/
noncomputable def solveHomogProg {F : Type u} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) : FieldProg F (Option (Fin n → F)) :=
  (gaussJordanProg A 0).bind fun optPivs ↦
    match optPivs with
    | none => .pure none
    | some pivots =>
        match (List.finRange n).filter (fun j ↦ decide (j ∉ pivots.map Pivot.col)) with
        | [] => .pure none
        | j₀ :: _ =>
            (FieldProg.listMapProg (fun p ↦ (FieldProg.negOp (p.row j₀)).map (p.col, ·))
              pivots).map fun negPairs ↦
                some fun j ↦ if j = j₀ then 1 else pivotLookup 0 negPairs j

private lemma gaussJordanProg_zero_some {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    ∃ pivots, (gaussJordanProg A 0).eval = some pivots ∧
      GJInv A 0 m (some pivots) ∧ (gaussJordanProg A 0).cost ≤ 4 * (m + n + 1) ^ 3 := by
  obtain ⟨hinv, hc⟩ := gaussJordanProg_spec A 0
  cases hgj : (gaussJordanProg A 0).eval with
  | none => rw [hgj] at hinv; exact absurd ⟨0, fun _ _ ↦ by simp⟩ hinv
  | some pivots => rw [hgj] at hinv; exact ⟨pivots, rfl, hinv, hc⟩

/-- Correctness of `solveHomogProg`: returns a nonzero vector `x` in the kernel of `A` if one
exists, and `none` if and only if every kernel vector is `0`. -/
theorem solveHomogProg_spec {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    match (solveHomogProg A).eval with
    | some x => x ≠ 0 ∧ Matrix.mulVec A x = 0
    | none => ∀ x : Fin n → F, Matrix.mulVec A x = 0 → x = 0 := by
  obtain ⟨pivots, hgj, ⟨hnodup, hortho, heq_sys, _⟩, _⟩ := gaussJordanProg_zero_some A
  have hp_rhs : ∀ p ∈ pivots, p.rhs = 0 := by
    have h0 := (heq_sys 0).mp fun _ _ ↦ by simp
    exact fun p hp ↦ (by simpa using h0 p hp : (0 : F) = p.rhs).symm
  simp only [solveHomogProg, FieldProg.eval_bind, hgj]
  cases hfree : (List.finRange n).filter (fun j ↦ decide (j ∉ pivots.map Pivot.col)) with
  | nil =>
    simp only [FieldProg.eval_pure]
    have hall_piv : ∀ j : Fin n, j ∈ pivots.map Pivot.col := fun j ↦ by
      simpa using List.filter_eq_nil_iff.mp hfree j (List.mem_finRange j)
    intro x hx
    have hpiv := (heq_sys x).mp ((mulVec_eq_iff A x 0).mp hx)
    funext j
    obtain ⟨p, hp, hpcol⟩ := List.mem_map.mp (hall_piv j)
    have hterm : ∀ k : Fin n, p.row k * x k = if j = k then x k else 0 := fun k ↦ by
      obtain ⟨q, hq, hqcol⟩ := List.mem_map.mp (hall_piv k)
      have hor := hortho p hp q hq
      rw [hpcol, hqcol] at hor
      by_cases hjk : j = k <;> simp [hor, hjk]
    simpa [hterm, hp_rhs p hp] using hpiv p hp
  | cons j₀ rest =>
    have hj₀_mem : j₀ ∈ (List.finRange n).filter (fun j ↦ decide (j ∉ pivots.map Pivot.col)) :=
      hfree ▸ List.mem_cons_self
    have hj₀_notin : j₀ ∉ pivots.map Pivot.col := by simpa using (List.mem_filter.mp hj₀_mem).2
    simp only [FieldProg.eval_map, FieldProg.eval_listMapProg, FieldProg.eval_negOp]
    set negPairs := pivots.map fun p ↦ (p.col, -p.row j₀)
    set x : Fin n → F := fun j ↦ if j = j₀ then 1 else pivotLookup 0 negPairs j
    have hnp_fst : negPairs.map Prod.fst = pivots.map Pivot.col := by simp [negPairs, List.map_map]
    refine ⟨fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [x] using congrFun h0 j₀), ?_⟩
    refine (mulVec_eq_iff A x 0).mpr ((heq_sys x).mpr fun p hp ↦ ?_)
    have hx_split : ∀ j : Fin n,
        x j = (if j = j₀ then 1 else 0) + pivotLookup 0 negPairs j := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp [x, pivotLookup_eq_of_not_mem 0 negPairs (hnp_fst ▸ hj₀_notin)]
      · simp [x, hj]
    calc ∑ j : Fin n, p.row j * x j
        = (∑ j : Fin n, p.row j * if j = j₀ then 1 else 0) +
            ∑ j : Fin n, p.row j * pivotLookup 0 negPairs j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hx_split j, mul_add]
      _ = p.row j₀ + (-p.row j₀) := by
            simp [negPairs, sum_pivot_mul_lookup hnodup hortho (fun q ↦ -q.row j₀) hp]
      _ = p.rhs := by rw [add_neg_cancel, hp_rhs p hp]

/-- Underdetermined homogeneous systems (`m < n`) always admit a deterministic nonzero solution. -/
theorem solveHomogProg_isSome_of_lt {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (hmn : m < n) :
    ∃ x : Fin n → F, (solveHomogProg A).eval = some x ∧ x ≠ 0 ∧ Matrix.mulVec A x = 0 := by
  have hspec := solveHomogProg_spec A
  cases hev : (solveHomogProg A).eval with
  | some x => rw [hev] at hspec; exact ⟨x, rfl, hspec.1, hspec.2⟩
  | none =>
    exfalso
    obtain ⟨pivots, hgj, ⟨_, _, _, hlen⟩, _⟩ := gaussJordanProg_zero_some A
    rw [solveHomogProg, FieldProg.eval_bind, hgj] at hev
    dsimp only at hev
    cases hfree : (List.finRange n).filter (fun j ↦ decide (j ∉ pivots.map Pivot.col)) with
    | cons j₀ rest => rw [hfree] at hev; simp at hev
    | nil =>
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ (pivots.map Pivot.col).toFinset := fun j _ ↦
        List.mem_toFinset.mpr (by
          simpa using List.filter_eq_nil_iff.mp hfree j (List.mem_finRange j))
      have h1 : n ≤ (pivots.map Pivot.col).toFinset.card := by simpa using Finset.card_le_card hsub
      have h2 : (pivots.map Pivot.col).toFinset.card ≤ pivots.length := by
        simpa using List.toFinset_card_le (pivots.map Pivot.col)
      omega

/-- Homogeneous linear solver `solveHomogProg A` executes at most `5 * (m + n + 1) ^ 3`
elementary field operations. -/
theorem cost_solveHomogProg {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (solveHomogProg A).cost ≤ 5 * (m + n + 1) ^ 3 := by
  obtain ⟨pivots, hgj, ⟨_, _, _, hlen⟩, hgj_cost⟩ := gaussJordanProg_zero_some A
  have hlin_sq : m + n + 1 ≤ (m + n + 1) ^ 2 := by nlinarith
  have hsq_cu := sq_le_cube (m + n)
  rw [solveHomogProg, FieldProg.cost_bind, hgj]
  dsimp only
  cases (List.finRange n).filter (fun j ↦ decide (j ∉ pivots.map Pivot.col)) with
  | nil => simp only [FieldProg.cost_pure]; linarith
  | cons j₀ rest =>
    simp only [FieldProg.cost_map]
    have hmap := FieldProg.cost_listMapProg_le
      (fun p : Pivot F n ↦ (FieldProg.negOp (p.row j₀)).map (p.col, ·)) pivots 1
      (fun _ _ ↦ by simp)
    linarith

/-! ### Deterministic Univariate Subword Interpolation (`deg < k`) -/

private def powRowAux {F : Type u} [Field F] (α : F) : ℕ → F → FieldProg F (List F)
  | 0, _ => .pure []
  | d + 1, cur =>
      (FieldProg.mulOp cur α).bind fun next ↦ (powRowAux α d next).map (cur :: ·)

private theorem powRowAux_spec {F : Type u} [Field F] [DecidableEq F] (α : F) (k : ℕ) (cur : F) :
    (powRowAux α k cur).eval = (List.range k).map (fun j ↦ cur * α ^ j) ∧
      (powRowAux α k cur).cost = k := by
  induction k generalizing cur with
  | zero => simp [powRowAux]
  | succ d ih =>
    obtain ⟨hev, hc⟩ := ih (cur * α)
    refine ⟨?_, ?_⟩
    · simp only [powRowAux, FieldProg.eval_bind, FieldProg.eval_mulOp, FieldProg.eval_map, hev,
        List.range_succ_eq_map, List.map_cons, pow_zero, mul_one, List.map_map]
      congr 1; ext j; simp [pow_succ', mul_assoc]
    · simp only [powRowAux, FieldProg.cost_bind, FieldProg.cost_mulOp, FieldProg.eval_mulOp,
        FieldProg.cost_map, hc]; omega

private def vandermondeMatrixProg {F : Type u} [Field F] (pts : List (F × F)) (k : ℕ) :
    FieldProg F (Matrix (Fin pts.length) (Fin k) F) :=
  (FieldProg.listMapProg (fun i : Fin pts.length ↦
    (powRowAux (pts[i.val]'i.isLt).1 k 1).map fun row (j : Fin k) ↦ row.getD j.val 0)
    (List.finRange pts.length)).map fun rows ↦
      Matrix.of fun (i : Fin pts.length) ↦ rows.getD i.val (fun _ ↦ 0)

private theorem vandermondeMatrixProg_spec {F : Type u} [Field F] [DecidableEq F]
    (pts : List (F × F)) (k : ℕ) :
    ((vandermondeMatrixProg pts k).eval =
      Matrix.of fun (i : Fin pts.length) (j : Fin k) ↦ (pts[i.val]'i.isLt).1 ^ j.val) ∧
      (vandermondeMatrixProg pts k).cost ≤ pts.length * k := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [vandermondeMatrixProg, FieldProg.eval_map, FieldProg.eval_listMapProg]
    simp [Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem_finRange,
      (powRowAux_spec (pts[i.val]'i.isLt).1 k 1).1, j.isLt]
  · rw [vandermondeMatrixProg, FieldProg.cost_map]
    simpa using FieldProg.cost_listMapProg_le
      (fun i : Fin pts.length ↦
        (powRowAux (pts[i.val]'i.isLt).1 k 1).map fun row (j : Fin k) ↦ row.getD j.val 0)
      (List.finRange pts.length) k
      (fun i _ ↦ by simp [(powRowAux_spec (pts[i.val]'i.isLt).1 k 1).2])

private theorem polyOfList_ofFn_mem_degreeLT {F : Type u} [Field F] {k : ℕ} (c : Fin k → F) :
    polyOfList (List.ofFn c) ∈ Polynomial.degreeLT F k := by
  by_cases hf0 : polyOfList (List.ofFn c) = 0
  · rw [hf0]; exact (Polynomial.degreeLT F k).zero_mem
  · by_cases hk : k = 0
    · subst hk; exact absurd (by simp) hf0
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf0, Nat.cast_lt]
      have hdeg := natDegree_polyOfList_le (List.ofFn c) (d := k - 1) (by simp; omega)
      omega

private theorem eval_polyOfList_ofFn {F : Type u} [Field F] {k : ℕ} (c : Fin k → F) (α : F) :
    (polyOfList (List.ofFn c)).eval α = ∑ j : Fin k, α ^ j.val * c j := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hdeg : (polyOfList (List.ofFn c)).natDegree < k := by
      have h := natDegree_polyOfList_le (List.ofFn c) (d := k - 1) (by simp; omega)
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_polyOfList, List.getD_eq_getElem?_getD]; simp [j.isLt, mul_comm]

/-- Deterministic univariate point-agreement interpolation: given `pts : List (F × F)` and degree
bound `k`, returns `some f` with `f ∈ Polynomial.degreeLT F k` satisfying `f.eval p.1 = p.2` for
all `p ∈ pts` if such a polynomial exists, and `none` otherwise. -/
noncomputable def interpolateSubwordProg {F : Type u} [Field F] (pts : List (F × F)) (k : ℕ) :
    FieldProg F (Option F[X]) :=
  let b : Fin pts.length → F := fun i ↦ (pts[i.val]'i.isLt).2
  (vandermondeMatrixProg pts k).bind fun A ↦
    (solveInhomogProg A b).map fun optC ↦ optC.map fun c ↦ polyOfList (List.ofFn c)

/-- Correctness of `interpolateSubwordProg` over `Polynomial.degreeLT F k`. -/
theorem interpolateSubwordProg_spec {F : Type u} [Field F] [DecidableEq F]
    (pts : List (F × F)) (k : ℕ) :
    match (interpolateSubwordProg pts k).eval with
    | some f => f ∈ Polynomial.degreeLT F k ∧ ∀ p ∈ pts, f.eval p.1 = p.2
    | none => ¬ ∃ f ∈ Polynomial.degreeLT F k, ∀ p ∈ pts, f.eval p.1 = p.2 := by
  set b : Fin pts.length → F := fun i ↦ (pts[i.val]'i.isLt).2
  obtain ⟨hA_ev, _⟩ := vandermondeMatrixProg_spec pts k
  set A := (vandermondeMatrixProg pts k).eval
  have hsol := solveInhomogProg_spec A b
  simp only [interpolateSubwordProg, FieldProg.eval_bind, FieldProg.eval_map]
  cases hres : (solveInhomogProg A b).eval with
  | some c =>
    rw [hres] at hsol; dsimp only [Option.map]
    refine ⟨polyOfList_ofFn_mem_degreeLT c, fun p hp ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hrow := congrFun hsol ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, A, hA_ev, Matrix.of_apply, b] at hrow
    rw [eval_polyOfList_ofFn, hrow]
  | none =>
    rw [hres] at hsol; dsimp only [Option.map]
    rintro ⟨f, hf_deg, hf_pts⟩
    apply hsol
    let c : Fin k → F := fun j ↦ f.coeff j.val
    have hpoly : polyOfList (List.ofFn c) = f := by
      ext m
      rw [coeff_polyOfList, List.getD_eq_getElem?_getD]
      by_cases hm : m < k
      · simp [hm, c]
      · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hf_deg)
            (Nat.cast_le.mpr (Nat.le_of_not_lt hm)))]
    refine ⟨c, funext fun i ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, A, hA_ev, Matrix.of_apply, b]
    rw [← eval_polyOfList_ofFn c, hpoly]
    exact hf_pts (pts[i.val]'i.isLt) (List.getElem_mem i.isLt)

/-- Uniqueness of deterministic subword interpolation: when a polynomial `f₀` of degree `< k`
agrees with `pts` and `pts` contains at least `k` distinct evaluation abscissae,
`interpolateSubwordProg pts k` evaluates to `some f₀`. -/
theorem interpolateSubwordProg_eq_some_of_unique {F : Type u} [Field F] [DecidableEq F]
    (pts : List (F × F)) (k : ℕ) (f₀ : F[X]) (hf₀ : f₀ ∈ Polynomial.degreeLT F k)
    (hagree : ∀ p ∈ pts, f₀.eval p.1 = p.2) (hcard : k ≤ (pts.map Prod.fst).toFinset.card) :
    (interpolateSubwordProg pts k).eval = some f₀ := by
  have hspec := interpolateSubwordProg_spec pts k
  cases hev : (interpolateSubwordProg pts k).eval with
  | none => rw [hev] at hspec; exact absurd ⟨f₀, hf₀, hagree⟩ hspec
  | some f =>
    rw [hev] at hspec; obtain ⟨hf_deg, hf_agree⟩ := hspec; congr 1
    by_contra hne
    have hsub_ne : f - f₀ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (f - f₀).natDegree < (pts.map Prod.fst).toFinset.card := by
      have hlt := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT F k).sub_mem hf_deg hf₀)
      rw [Polynomial.degree_eq_natDegree hsub_ne, Nat.cast_lt] at hlt; omega
    exact hsub_ne <| Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (f - f₀)
      (pts.map Prod.fst).toFinset
      (fun α hα ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hα)
        simp [hf_agree p hp, hagree p hp])
      hdeg_lt

/-- Subword interpolation `interpolateSubwordProg pts k` executes at most
`5 * (pts.length + k + 1) ^ 3` elementary field operations. -/
theorem cost_interpolateSubwordProg {F : Type u} [Field F] [DecidableEq F]
    (pts : List (F × F)) (k : ℕ) :
    (interpolateSubwordProg pts k).cost ≤ 5 * (pts.length + k + 1) ^ 3 := by
  obtain ⟨_, hvc⟩ := vandermondeMatrixProg_spec pts k
  have hsc := cost_solveInhomogProg (vandermondeMatrixProg pts k).eval
    (fun i : Fin pts.length ↦ (pts[i.val]'i.isLt).2)
  have hmul_sq : pts.length * k ≤ (pts.length + k + 1) ^ 2 := by nlinarith
  have hsq_cu := sq_le_cube (pts.length + k)
  rw [interpolateSubwordProg, FieldProg.cost_bind, FieldProg.cost_map]
  linarith

end Papers.arxiv_2511_05176
