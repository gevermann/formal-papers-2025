module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.Defs

import Mathlib.Tactic.Ring

/-!
# Arithmetic Formula Expression-Tree Compiler

Compiles binary arithmetic expression trees `ArithExpr F ι` with weighted edges into fan-in-2
arithmetic formulas (`ArithCircuit` with acyclic underlying graph) preserving bilinear structure.

## Main definitions

* `ArithExpr`: binary expression trees with variable leaves, constants, and weighted `+`/`*` nodes.
* `ArithExpr.size`, `ArithExpr.eval`, `ArithExpr.IsBilinear`, `ArithExpr.sumList`.

## Main results

* `isFormula_of_outdeg_le_one`: every DAG with out-degree `≤ 1` has an acyclic underlying graph.
* `ArithExpr.exists_formula`, `ArithExpr.formulaSize_le`, `ArithExpr.bilinearFormulaSize_le`.
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Finset

/-! ### 1. Formula Expression Trees and List-Based Fan-In-2 Circuit Builders -/

section Builders

/-- Binary expression tree with weighted edges, compiled into a fan-in-2 arithmetic formula. -/
inductive ArithExpr (F ι : Type*) where
  | var (x : ι)
  | const (c : F)
  | add (w₁ w₂ : F) (e₁ e₂ : ArithExpr F ι)
  | mul (w₁ w₂ : F) (e₁ e₂ : ArithExpr F ι)

/-- Number of gates in the formula compiled from an `ArithExpr`. -/
@[expose] def ArithExpr.size {F ι : Type*} : ArithExpr F ι → ℕ
  | .var _ => 1
  | .const _ => 1
  | .add _ _ e₁ e₂ => e₁.size + e₂.size + 1
  | .mul _ _ e₁ e₂ => e₁.size + e₂.size + 1

@[simp] lemma ArithExpr.size_var {F ι : Type*} (x : ι) :
    (ArithExpr.var (F := F) x).size = 1 := rfl

@[simp] lemma ArithExpr.size_const {F ι : Type*} (c : F) :
    (ArithExpr.const (ι := ι) c).size = 1 := rfl

@[simp] lemma ArithExpr.size_add {F ι : Type*} (w₁ w₂ : F) (e₁ e₂ : ArithExpr F ι) :
    (ArithExpr.add w₁ w₂ e₁ e₂).size = e₁.size + e₂.size + 1 := rfl

@[simp] lemma ArithExpr.size_mul {F ι : Type*} (w₁ w₂ : F) (e₁ e₂ : ArithExpr F ι) :
    (ArithExpr.mul w₁ w₂ e₁ e₂).size = e₁.size + e₂.size + 1 := rfl

lemma ArithExpr.size_pos {F ι : Type*} (e : ArithExpr F ι) : 0 < e.size := by
  cases e <;> simp

/-- Multivariate polynomial evaluated by an `ArithExpr`. -/
@[expose] noncomputable def ArithExpr.eval {F ι : Type*} [CommSemiring F] :
    ArithExpr F ι → MvPolynomial ι F
  | .var x => X x
  | .const c => C c
  | .add w₁ w₂ e₁ e₂ => C w₁ * e₁.eval + C w₂ * e₂.eval
  | .mul w₁ w₂ e₁ e₂ => (C w₁ * e₁.eval) * (C w₂ * e₂.eval)

@[simp] lemma ArithExpr.eval_var {F ι : Type*} [CommSemiring F] (x : ι) :
    (ArithExpr.var (F := F) x).eval = X x := rfl

@[simp] lemma ArithExpr.eval_const {F ι : Type*} [CommSemiring F] (c : F) :
    (ArithExpr.const (ι := ι) c).eval = C c := rfl

@[simp] lemma ArithExpr.eval_add {F ι : Type*} [CommSemiring F]
    (w₁ w₂ : F) (e₁ e₂ : ArithExpr F ι) :
    (ArithExpr.add w₁ w₂ e₁ e₂).eval = C w₁ * e₁.eval + C w₂ * e₂.eval := rfl

@[simp] lemma ArithExpr.eval_mul {F ι : Type*} [CommSemiring F]
    (w₁ w₂ : F) (e₁ e₂ : ArithExpr F ι) :
    (ArithExpr.mul w₁ w₂ e₁ e₂).eval = (C w₁ * e₁.eval) * (C w₂ * e₂.eval) := rfl

/-- Predicate stating that every multiplication node of an `ArithExpr` multiplies an `x`-linear
form by a `y`-linear form. -/
@[expose] def ArithExpr.IsBilinear {F : Type*} [CommRing F] {n : ℕ} :
    ArithExpr F (Fin n ⊕ Fin n) → Prop
  | .var _ => True
  | .const _ => True
  | .add _ _ e₁ e₂ => e₁.IsBilinear ∧ e₂.IsBilinear
  | .mul _ _ e₁ e₂ =>
      e₁.IsBilinear ∧ e₂.IsBilinear ∧ IsXLinearForm e₁.eval ∧ IsYLinearForm e₂.eval

/-- Any DAG whose vertices have out-degree `≤ 1` has an acyclic underlying graph (`IsFormula`). -/
lemma isFormula_of_outdeg_le_one {F ι : Type*} (Φ : ArithCircuit F ι)
    (hout : ∀ u v₁ v₂ : Fin Φ.size, u ∈ Φ.inEdges v₁ → u ∈ Φ.inEdges v₂ → v₁ = v₂) :
    Φ.IsFormula := by
  classical
  rw [Φ.isFormula_iff]
  intro v p hp
  have hsup_ne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image p.support.toFinset Fin.val hsup_ne
  have htwo : ∃ y₁ y₂ : Fin Φ.size, y₁ ∈ p.support ∧ y₂ ∈ p.support ∧
      y₁ ≠ y₂ ∧ Φ.underlyingGraph.Adj x y₁ ∧ Φ.underlyingGraph.Adj x y₂ := by
    let p' := p.rotate x (List.mem_toFinset.mp hx_mem)
    have hp' : p'.IsCycle := hp.rotate _
    have hsup_eq : ∀ z, z ∈ p'.support ↔ z ∈ p.support := fun z =>
      SimpleGraph.Walk.mem_support_rotate_iff p x _
    cases hq : p' with
    | nil => exact (hp'.ne_nil hq).elim
    | @cons _ y₁ _ hxy₁ q1 =>
      have hy₁_mem : y₁ ∈ p.support := (hsup_eq y₁).mp (by rw [hq]; simp)
      cases hpr : p'.reverse with
      | nil => exact (hp'.reverse.ne_nil hpr).elim
      | @cons _ y₂ _ hxy₂ qrev =>
        have hy₂_mem : y₂ ∈ p.support := (hsup_eq y₂).mp (by
          have : y₂ ∈ p'.reverse.support := by rw [hpr]; simp
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this)
        refine ⟨y₁, y₂, hy₁_mem, hy₂_mem, fun heq => ?_, hxy₁, hxy₂⟩
        have hlen3 : 3 ≤ p'.length := hp'.three_le_length
        have htail_nd : p'.support.tail.Nodup := hp'.support_nodup
        have hsup_len : p'.support.length = p'.length + 1 := p'.length_support
        have hy1_idx : p'.support[1]'(by omega) = y₁ := by
          have hsup : p'.support = x :: q1.support := by rw [hq]; rfl
          simp [hsup]
        have hy2_idx : p'.support[p'.length - 1]'(by omega) = y₂ := by
          have hrev1 : p'.support.reverse[1]'(by rw [List.length_reverse]; omega) = y₂ := by
            have h1 : p'.reverse.support = p'.support.reverse := p'.support_reverse
            have h2 : p'.reverse.support = x :: qrev.support := by rw [hpr]; rfl
            simp [← h1, h2]
          rw [List.getElem_reverse] at hrev1
          convert hrev1 using 2; omega
        have h0 : p'.support.tail[0]'(by rw [List.length_tail]; omega) = y₁ := by
          rw [List.getElem_tail]; exact hy1_idx
        have hlast : p'.support.tail[p'.length - 2]'(by rw [List.length_tail]; omega) = y₂ := by
          rw [List.getElem_tail]; convert hy2_idx using 2; omega
        have hinj := (List.Nodup.getElem_inj_iff htail_nd).mp (h0.trans (heq.trans hlast.symm))
        omega
  obtain ⟨y₁, y₂, hy1s, hy2s, hne', ha1, ha2⟩ := htwo
  have hle1 : x.val ≤ y₁.val := hx_min y₁ (List.mem_toFinset.mpr hy1s)
  have hle2 : x.val ≤ y₂.val := hx_min y₂ (List.mem_toFinset.mpr hy2s)
  have hin1 : x ∈ Φ.inEdges y₁ := by
    rw [Φ.underlyingGraph_adj_iff] at ha1
    rcases ha1 with h | h
    · exact h
    · exfalso; have := Fin.lt_def.mp (Φ.acyclic x y₁ h); omega
  have hin2 : x ∈ Φ.inEdges y₂ := by
    rw [Φ.underlyingGraph_adj_iff] at ha2
    rcases ha2 with h | h
    · exact h
    · exfalso; have := Fin.lt_def.mp (Φ.acyclic x y₂ h); omega
  exact hne' (hout x y₁ y₂ hin1 hin2)

lemma ArithExpr.exists_formula {F ι : Type*} [CommRing F] (e : ArithExpr F ι) :
    ∃ (Φ : ArithCircuit F ι) (hsz : Φ.size = e.size),
      Φ.IsFanInTwo ∧
      (∀ u v₁ v₂ : Fin Φ.size, u ∈ Φ.inEdges v₁ → u ∈ Φ.inEdges v₂ → v₁ = v₂) ∧
      (∀ v : Fin Φ.size, v.val + 1 = Φ.size → ∀ w : Fin Φ.size, v ∉ Φ.inEdges w) ∧
      Φ.gatePoly ⟨Φ.size - 1, by have := e.size_pos; omega⟩ = e.eval ∧
      (∀ v : Fin Φ.size, Φ.gate v = .mul →
        ∃ a b : Fin Φ.size, a ≠ b ∧ Φ.inEdges v = {a, b} ∧
          ∃ w₁ w₂ e₁ e₂, Φ.gatePoly a = e₁.eval ∧ Φ.gatePoly b = e₂.eval ∧
            (∀ (P : ArithExpr F ι → Prop),
              (∀ w₁ w₂ a b, P (.add w₁ w₂ a b) → P a ∧ P b) →
              (∀ w₁ w₂ a b, P (.mul w₁ w₂ a b) → P a ∧ P b) →
              P e → P (.mul w₁ w₂ e₁ e₂))) := by
  classical
  induction e with
  | var x =>
    let Φ : ArithCircuit F ι :=
      { size := 1
        gate := fun _ => .var x
        inEdges := fun _ => ∅
        wireWeight := fun _ _ => 1
        acyclic := fun _ _ h => (Finset.notMem_empty _ h).elim
        input_inEdges_empty := fun _ _ => rfl }
    refine ⟨Φ, rfl, (Φ.isFanInTwo_iff).mpr fun _ => by simp [Φ],
      fun _ _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ _ h => (Finset.notMem_empty _ h),
      Φ.gatePoly_var (v := ⟨0, Nat.zero_lt_one⟩) (x := x) rfl,
      fun _ h => by cases h⟩
  | const c =>
    let Φ : ArithCircuit F ι :=
      { size := 1
        gate := fun _ => .const c
        inEdges := fun _ => ∅
        wireWeight := fun _ _ => 1
        acyclic := fun _ _ h => (Finset.notMem_empty _ h).elim
        input_inEdges_empty := fun _ _ => rfl }
    refine ⟨Φ, rfl, (Φ.isFanInTwo_iff).mpr fun _ => by simp [Φ],
      fun _ _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ _ h => (Finset.notMem_empty _ h),
      Φ.gatePoly_const (v := ⟨0, Nat.zero_lt_one⟩) (c := c) rfl,
      fun _ h => by cases h⟩
  | add w₁ w₂ e₁ e₂ ih₁ ih₂ =>
    obtain ⟨Φ₁, hs1, hfi1, hout1, hroot1, hev1, hmul1⟩ := ih₁
    obtain ⟨Φ₂, hs2, hfi2, hout2, hroot2, hev2, hmul2⟩ := ih₂
    have hpos1 := e₁.size_pos; have hpos2 := e₂.size_pos
    let s1 := Φ₁.size; let s2 := Φ₂.size; let sz := s1 + s2 + 1
    let lift1 (u : Fin s1) : Fin sz := ⟨u.val, by omega⟩
    let lift2 (u : Fin s2) : Fin sz := ⟨s1 + u.val, by omega⟩
    let r1 : Fin sz := ⟨s1 - 1, by omega⟩
    let r2 : Fin sz := ⟨s1 + s2 - 1, by omega⟩
    let Φ : ArithCircuit F ι :=
      { size := sz
        gate := fun v =>
          if h1 : v.val < s1 then Φ₁.gate ⟨v.val, h1⟩
          else if h2 : v.val < s1 + s2 then Φ₂.gate ⟨v.val - s1, by omega⟩
          else .add
        inEdges := fun v =>
          if h1 : v.val < s1 then (Φ₁.inEdges ⟨v.val, h1⟩).image lift1
          else if h2 : v.val < s1 + s2 then (Φ₂.inEdges ⟨v.val - s1, by omega⟩).image lift2
          else {r1, r2}
        wireWeight := fun u v =>
          if h1 : v.val < s1 then
            if hu : u.val < s1 then Φ₁.wireWeight ⟨u.val, hu⟩ ⟨v.val, h1⟩ else 1
          else if h2 : v.val < s1 + s2 then
            if hu : s1 ≤ u.val ∧ u.val < s1 + s2 then
              Φ₂.wireWeight ⟨u.val - s1, by omega⟩ ⟨v.val - s1, by omega⟩
            else 1
          else if u = r1 then w₁ else if u = r2 then w₂ else 1
        acyclic := fun v u hu => by
          split_ifs at hu with h1 h2
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            exact Fin.lt_def.mpr (by dsimp [lift1]; exact Fin.lt_def.mp (Φ₁.acyclic _ _ ha))
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            have := Fin.lt_def.mp (Φ₂.acyclic _ _ ha)
            dsimp at this
            exact Fin.lt_def.mpr (by dsimp [lift2]; omega)
          · have hv : v.val = s1 + s2 := by have := v.isLt; dsimp [sz] at this; omega
            rcases Finset.mem_insert.mp hu with rfl | h'
            · exact Fin.lt_def.mpr (by dsimp [r1]; omega)
            · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp [r2]; omega)
        input_inEdges_empty := fun v hv => by
          split_ifs at hv ⊢ with h1 h2
          · rw [Φ₁.input_inEdges_empty ⟨v.val, h1⟩ hv, Finset.image_empty]
          · rw [Φ₂.input_inEdges_empty ⟨v.val - s1, by omega⟩ hv, Finset.image_empty]
          · rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
    have hpoly1 : ∀ k (u : Fin s1), u.val < k → Φ.gatePoly (lift1 u) = Φ₁.gatePoly u := by
      intro k; induction k with
      | zero => intro u hu; omega
      | succ k ih =>
        intro u hu
        have hlift1_inj : Function.Injective lift1 := fun a b h =>
          Fin.ext (by simpa [lift1] using congrArg Fin.val h)
        cases hgu : Φ₁.gate u with
        | var x =>
          rw [Φ₁.gatePoly_var hgu]
          exact Φ.gatePoly_var (by dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu)
        | const c =>
          rw [Φ₁.gatePoly_const hgu]
          exact Φ.gatePoly_const (by dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu)
        | add =>
          have hg : Φ.gate (lift1 u) = .add := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu
          have hin : Φ.inEdges (lift1 u) = (Φ₁.inEdges u).image lift1 := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]
          rw [Φ.gatePoly_add hg, Φ₁.gatePoly_add hgu, hin,
            Finset.sum_image (fun _ _ _ _ h => hlift1_inj h)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₁.acyclic u a ha); omega
          have hw : Φ.wireWeight (lift1 a) (lift1 u) = Φ₁.wireWeight a u := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt, ite_eq_left a.isLt]
          rw [hw, ih a hlt]
        | mul =>
          have hg : Φ.gate (lift1 u) = .mul := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu
          have hin : Φ.inEdges (lift1 u) = (Φ₁.inEdges u).image lift1 := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]
          rw [Φ.gatePoly_mul hg, Φ₁.gatePoly_mul hgu, hin,
            Finset.prod_image (fun _ _ _ _ h => hlift1_inj h)]
          refine Finset.prod_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₁.acyclic u a ha); omega
          have hw : Φ.wireWeight (lift1 a) (lift1 u) = Φ₁.wireWeight a u := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt, ite_eq_left a.isLt]
          rw [hw, ih a hlt]
    have hpoly2 : ∀ k (u : Fin s2), u.val < k → Φ.gatePoly (lift2 u) = Φ₂.gatePoly u := by
      intro k; induction k with
      | zero => intro u hu; omega
      | succ k ih =>
        intro u hu
        have hlift2_inj : Function.Injective lift2 := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [lift2] at this; omega)
        have hsub : (lift2 u).val - s1 = u.val := by dsimp [lift2]; omega
        have hmk : (⟨(lift2 u).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = u := Fin.ext hsub
        cases hgu : Φ₂.gate u with
        | var x =>
          rw [Φ₂.gatePoly_var hgu]
          exact Φ.gatePoly_var (by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu)
        | const c =>
          rw [Φ₂.gatePoly_const hgu]
          exact Φ.gatePoly_const (by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu)
        | add =>
          have hg : Φ.gate (lift2 u) = .add := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu
          have hin : Φ.inEdges (lift2 u) = (Φ₂.inEdges u).image lift2 := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]
          rw [Φ.gatePoly_add hg, Φ₂.gatePoly_add hgu, hin,
            Finset.sum_image (fun _ _ _ _ h => hlift2_inj h)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₂.acyclic u a ha); omega
          have hmka : (⟨(lift2 a).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = a :=
            Fin.ext (by dsimp [lift2]; omega)
          have hw : Φ.wireWeight (lift2 a) (lift2 u) = Φ₂.wireWeight a u := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk, hmka]
          rw [hw, ih a hlt]
        | mul =>
          have hg : Φ.gate (lift2 u) = .mul := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu
          have hin : Φ.inEdges (lift2 u) = (Φ₂.inEdges u).image lift2 := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]
          rw [Φ.gatePoly_mul hg, Φ₂.gatePoly_mul hgu, hin,
            Finset.prod_image (fun _ _ _ _ h => hlift2_inj h)]
          refine Finset.prod_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₂.acyclic u a ha); omega
          have hmka : (⟨(lift2 a).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = a :=
            Fin.ext (by dsimp [lift2]; omega)
          have hw : Φ.wireWeight (lift2 a) (lift2 u) = Φ₂.wireWeight a u := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk, hmka]
          rw [hw, ih a hlt]
    have hsz : Φ.size = (ArithExpr.add w₁ w₂ e₁ e₂).size := by
      dsimp [Φ, sz, s1, s2, ArithExpr.size]; omega
    have hfi : Φ.IsFanInTwo := (Φ.isFanInTwo_iff).mpr fun v => by
      dsimp only [Φ]
      split_ifs with h1 h2
      · exact Finset.card_image_le.trans ((Φ₁.isFanInTwo_iff).mp hfi1 _)
      · exact Finset.card_image_le.trans ((Φ₂.isFanInTwo_iff).mp hfi2 _)
      · exact Finset.card_le_two
    have hout : ∀ u v₁ v₂ : Fin Φ.size, u ∈ Φ.inEdges v₁ → u ∈ Φ.inEdges v₂ → v₁ = v₂ := by
      intro u v₁ v₂ h1 h2
      dsimp only [Φ] at h1 h2
      split_ifs at h1 with a1 b1 <;> split_ifs at h2 with a2 b2
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        have hxeq : x1 = x2 := Fin.ext (by
          have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1] at this; omega)
        subst hxeq
        exact Fin.ext (by simpa using congrArg Fin.val (hout1 x1 _ _ hx1 hx2))
      · obtain ⟨x1, _, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, _, he2⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1, lift2] at this; omega
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        rcases Finset.mem_insert.mp h2 with rfl | h'
        · exfalso; exact hroot1 x1 (by
          have := congrArg Fin.val he1; dsimp [lift1, r1] at this; omega) _ hx1
        · rw [Finset.mem_singleton.mp h'] at he1
          have := congrArg Fin.val he1; dsimp [lift1, r2] at this; omega
      · obtain ⟨x1, _, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, _, he2⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1, lift2] at this; omega
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        have hxeq : x1 = x2 := Fin.ext (by
          have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift2] at this; omega)
        subst hxeq
        have hv := congrArg Fin.val (hout2 x1 _ _ hx1 hx2)
        apply Fin.ext; dsimp at hv; omega
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        rcases Finset.mem_insert.mp h2 with rfl | h'
        · have := congrArg Fin.val he1; dsimp [lift2, r1] at this; omega
        · rw [Finset.mem_singleton.mp h'] at he1
          exfalso; exact hroot2 x1 (by
            have := congrArg Fin.val he1; dsimp [lift2, r2] at this; omega) _ hx1
      · obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_insert.mp h1 with rfl | h'
        · exfalso; exact hroot1 x2 (by
          have := congrArg Fin.val he2; dsimp [lift1, r1] at this; omega) _ hx2
        · rw [Finset.mem_singleton.mp h'] at he2
          have := congrArg Fin.val he2; dsimp [lift1, r2] at this; omega
      · obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_insert.mp h1 with rfl | h'
        · have := congrArg Fin.val he2; dsimp [lift2, r1] at this; omega
        · rw [Finset.mem_singleton.mp h'] at he2
          exfalso; exact hroot2 x2 (by
            have := congrArg Fin.val he2; dsimp [lift2, r2] at this; omega) _ hx2
      · have hv1 := v₁.isLt; have hv2 := v₂.isLt; dsimp [Φ, sz] at hv1 hv2; exact Fin.ext (by omega)
    have hroot : ∀ v : Fin Φ.size, v.val + 1 = Φ.size → ∀ w : Fin Φ.size, v ∉ Φ.inEdges w := by
      intro v hv w hw; have := Fin.lt_def.mp (Φ.acyclic w v hw); have := w.isLt; omega
    have hev : Φ.gatePoly ⟨Φ.size - 1, by dsimp [Φ, sz, s1, s2]; omega⟩ =
        (ArithExpr.add w₁ w₂ e₁ e₂).eval := by
      let rt : Fin Φ.size := ⟨Φ.size - 1, by dsimp [Φ, sz, s1, s2]; omega⟩
      have hrt_val : rt.val = s1 + s2 := by dsimp [rt, Φ, sz, s1, s2]
      have hg : Φ.gate rt = .add := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hin : Φ.inEdges rt = {r1, r2} := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hrne : r1 ≠ r2 := fun h => by have := congrArg Fin.val h; dsimp [r1, r2] at this; omega
      have hw1 : Φ.wireWeight r1 rt = w₁ := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl]
      have hw2 : Φ.wireWeight r2 rt = w₂ := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega),
          ite_eq_right hrne.symm, ite_eq_left rfl]
      have hr1_eq : r1 = lift1 ⟨Φ₁.size - 1, by omega⟩ := Fin.ext (by dsimp [r1, lift1, s1])
      have hr2_eq : r2 = lift2 ⟨Φ₂.size - 1, by omega⟩ :=
        Fin.ext (by dsimp [r2, lift2, s1, s2]; omega)
      rw [Φ.gatePoly_add hg, hin, Finset.sum_pair hrne, hw1, hw2, hr1_eq, hr2_eq,
        hpoly1 s1 _ (by omega), hpoly2 s2 _ (by omega), hev1, hev2]; rfl
    refine ⟨Φ, hsz, hfi, hout, hroot, hev, fun v hgv => ?_⟩
    dsimp only [Φ] at hgv
    split_ifs at hgv with h1 h2
    · obtain ⟨a, b, hab, hin, w₁', w₂', ea, eb, hea, heb, hP⟩ := hmul1 ⟨v.val, h1⟩ hgv
      refine ⟨lift1 a, lift1 b, fun h => hab (Fin.ext (by simpa [lift1] using congrArg Fin.val h)),
        by dsimp only [Φ]; rw [dite_eq_left h1, hin, Finset.image_insert, Finset.image_singleton],
        w₁', w₂', ea, eb, (hpoly1 s1 a a.isLt).trans hea, (hpoly1 s1 b b.isLt).trans heb,
        fun P hA hM hPe => hP P hA hM (hA w₁ w₂ e₁ e₂ hPe).1⟩
    · obtain ⟨a, b, hab, hin, w₁', w₂', ea, eb, hea, heb, hP⟩ := hmul2 ⟨v.val - s1, by omega⟩ hgv
      refine ⟨lift2 a, lift2 b,
        fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [lift2] at this; omega)),
        by
          dsimp only [Φ]
          rw [dite_eq_right h1, dite_eq_left h2, hin, Finset.image_insert, Finset.image_singleton],
        w₁', w₂', ea, eb, (hpoly2 s2 a a.isLt).trans hea, (hpoly2 s2 b b.isLt).trans heb,
        fun P hA hM hPe => hP P hA hM (hA w₁ w₂ e₁ e₂ hPe).2⟩
  | mul w₁ w₂ e₁ e₂ ih₁ ih₂ =>
    obtain ⟨Φ₁, hs1, hfi1, hout1, hroot1, hev1, hmul1⟩ := ih₁
    obtain ⟨Φ₂, hs2, hfi2, hout2, hroot2, hev2, hmul2⟩ := ih₂
    have hpos1 := e₁.size_pos; have hpos2 := e₂.size_pos
    let s1 := Φ₁.size; let s2 := Φ₂.size; let sz := s1 + s2 + 1
    let lift1 (u : Fin s1) : Fin sz := ⟨u.val, by omega⟩
    let lift2 (u : Fin s2) : Fin sz := ⟨s1 + u.val, by omega⟩
    let r1 : Fin sz := ⟨s1 - 1, by omega⟩
    let r2 : Fin sz := ⟨s1 + s2 - 1, by omega⟩
    let Φ : ArithCircuit F ι :=
      { size := sz
        gate := fun v =>
          if h1 : v.val < s1 then Φ₁.gate ⟨v.val, h1⟩
          else if h2 : v.val < s1 + s2 then Φ₂.gate ⟨v.val - s1, by omega⟩
          else .mul
        inEdges := fun v =>
          if h1 : v.val < s1 then (Φ₁.inEdges ⟨v.val, h1⟩).image lift1
          else if h2 : v.val < s1 + s2 then (Φ₂.inEdges ⟨v.val - s1, by omega⟩).image lift2
          else {r1, r2}
        wireWeight := fun u v =>
          if h1 : v.val < s1 then
            if hu : u.val < s1 then Φ₁.wireWeight ⟨u.val, hu⟩ ⟨v.val, h1⟩ else 1
          else if h2 : v.val < s1 + s2 then
            if hu : s1 ≤ u.val ∧ u.val < s1 + s2 then
              Φ₂.wireWeight ⟨u.val - s1, by omega⟩ ⟨v.val - s1, by omega⟩
            else 1
          else if u = r1 then w₁ else if u = r2 then w₂ else 1
        acyclic := fun v u hu => by
          split_ifs at hu with h1 h2
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            exact Fin.lt_def.mpr (by dsimp [lift1]; exact Fin.lt_def.mp (Φ₁.acyclic _ _ ha))
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            have := Fin.lt_def.mp (Φ₂.acyclic _ _ ha)
            dsimp at this
            exact Fin.lt_def.mpr (by dsimp [lift2]; omega)
          · have hv : v.val = s1 + s2 := by have := v.isLt; dsimp [sz] at this; omega
            rcases Finset.mem_insert.mp hu with rfl | h'
            · exact Fin.lt_def.mpr (by dsimp [r1]; omega)
            · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp [r2]; omega)
        input_inEdges_empty := fun v hv => by
          split_ifs at hv ⊢ with h1 h2
          · rw [Φ₁.input_inEdges_empty ⟨v.val, h1⟩ hv, Finset.image_empty]
          · rw [Φ₂.input_inEdges_empty ⟨v.val - s1, by omega⟩ hv, Finset.image_empty]
          · rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
    have hpoly1 : ∀ k (u : Fin s1), u.val < k → Φ.gatePoly (lift1 u) = Φ₁.gatePoly u := by
      intro k; induction k with
      | zero => intro u hu; omega
      | succ k ih =>
        intro u hu
        have hlift1_inj : Function.Injective lift1 := fun a b h =>
          Fin.ext (by simpa [lift1] using congrArg Fin.val h)
        cases hgu : Φ₁.gate u with
        | var x =>
          rw [Φ₁.gatePoly_var hgu]
          exact Φ.gatePoly_var (by dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu)
        | const c =>
          rw [Φ₁.gatePoly_const hgu]
          exact Φ.gatePoly_const (by dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu)
        | add =>
          have hg : Φ.gate (lift1 u) = .add := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu
          have hin : Φ.inEdges (lift1 u) = (Φ₁.inEdges u).image lift1 := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]
          rw [Φ.gatePoly_add hg, Φ₁.gatePoly_add hgu, hin,
            Finset.sum_image (fun _ _ _ _ h => hlift1_inj h)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₁.acyclic u a ha); omega
          have hw : Φ.wireWeight (lift1 a) (lift1 u) = Φ₁.wireWeight a u := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt, ite_eq_left a.isLt]
          rw [hw, ih a hlt]
        | mul =>
          have hg : Φ.gate (lift1 u) = .mul := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]; exact hgu
          have hin : Φ.inEdges (lift1 u) = (Φ₁.inEdges u).image lift1 := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt]
          rw [Φ.gatePoly_mul hg, Φ₁.gatePoly_mul hgu, hin,
            Finset.prod_image (fun _ _ _ _ h => hlift1_inj h)]
          refine Finset.prod_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₁.acyclic u a ha); omega
          have hw : Φ.wireWeight (lift1 a) (lift1 u) = Φ₁.wireWeight a u := by
            dsimp [Φ, lift1]; rw [dite_eq_left u.isLt, ite_eq_left a.isLt]
          rw [hw, ih a hlt]
    have hpoly2 : ∀ k (u : Fin s2), u.val < k → Φ.gatePoly (lift2 u) = Φ₂.gatePoly u := by
      intro k; induction k with
      | zero => intro u hu; omega
      | succ k ih =>
        intro u hu
        have hlift2_inj : Function.Injective lift2 := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp [lift2] at this; omega)
        have hsub : (lift2 u).val - s1 = u.val := by dsimp [lift2]; omega
        have hmk : (⟨(lift2 u).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = u := Fin.ext hsub
        cases hgu : Φ₂.gate u with
        | var x =>
          rw [Φ₂.gatePoly_var hgu]
          exact Φ.gatePoly_var (by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu)
        | const c =>
          rw [Φ₂.gatePoly_const hgu]
          exact Φ.gatePoly_const (by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu)
        | add =>
          have hg : Φ.gate (lift2 u) = .add := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu
          have hin : Φ.inEdges (lift2 u) = (Φ₂.inEdges u).image lift2 := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]
          rw [Φ.gatePoly_add hg, Φ₂.gatePoly_add hgu, hin,
            Finset.sum_image (fun _ _ _ _ h => hlift2_inj h)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₂.acyclic u a ha); omega
          have hmka : (⟨(lift2 a).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = a :=
            Fin.ext (by dsimp [lift2]; omega)
          have hw : Φ.wireWeight (lift2 a) (lift2 u) = Φ₂.wireWeight a u := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk, hmka]
          rw [hw, ih a hlt]
        | mul =>
          have hg : Φ.gate (lift2 u) = .mul := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]; exact hgu
          have hin : Φ.inEdges (lift2 u) = (Φ₂.inEdges u).image lift2 := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk]
          rw [Φ.gatePoly_mul hg, Φ₂.gatePoly_mul hgu, hin,
            Finset.prod_image (fun _ _ _ _ h => hlift2_inj h)]
          refine Finset.prod_congr rfl fun a ha => ?_
          have hlt : a.val < k := by have := Fin.lt_def.mp (Φ₂.acyclic u a ha); omega
          have hmka : (⟨(lift2 a).val - s1, by dsimp [lift2]; omega⟩ : Fin s2) = a :=
            Fin.ext (by dsimp [lift2]; omega)
          have hw : Φ.wireWeight (lift2 a) (lift2 u) = Φ₂.wireWeight a u := by
            dsimp [Φ]; rw [dite_eq_right (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega),
              dite_eq_left (by dsimp [lift2]; omega), hmk, hmka]
          rw [hw, ih a hlt]
    have hsz : Φ.size = (ArithExpr.mul w₁ w₂ e₁ e₂).size := by
      dsimp [Φ, sz, s1, s2, ArithExpr.size]; omega
    have hfi : Φ.IsFanInTwo := (Φ.isFanInTwo_iff).mpr fun v => by
      dsimp only [Φ]
      split_ifs with h1 h2
      · exact Finset.card_image_le.trans ((Φ₁.isFanInTwo_iff).mp hfi1 _)
      · exact Finset.card_image_le.trans ((Φ₂.isFanInTwo_iff).mp hfi2 _)
      · exact Finset.card_le_two
    have hout : ∀ u v₁ v₂ : Fin Φ.size, u ∈ Φ.inEdges v₁ → u ∈ Φ.inEdges v₂ → v₁ = v₂ := by
      intro u v₁ v₂ h1 h2
      dsimp only [Φ] at h1 h2
      split_ifs at h1 with a1 b1 <;> split_ifs at h2 with a2 b2
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        have hxeq : x1 = x2 := Fin.ext (by
          have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1] at this; omega)
        subst hxeq
        exact Fin.ext (by simpa using congrArg Fin.val (hout1 x1 _ _ hx1 hx2))
      · obtain ⟨x1, _, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, _, he2⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1, lift2] at this; omega
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        rcases Finset.mem_insert.mp h2 with rfl | h'
        · exfalso; exact hroot1 x1 (by
          have := congrArg Fin.val he1; dsimp [lift1, r1] at this; omega) _ hx1
        · rw [Finset.mem_singleton.mp h'] at he1
          have := congrArg Fin.val he1; dsimp [lift1, r2] at this; omega
      · obtain ⟨x1, _, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, _, he2⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift1, lift2] at this; omega
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        have hxeq : x1 = x2 := Fin.ext (by
          have := congrArg Fin.val (he1.trans he2.symm); dsimp [lift2] at this; omega)
        subst hxeq
        have hv := congrArg Fin.val (hout2 x1 _ _ hx1 hx2)
        apply Fin.ext; dsimp at hv; omega
      · obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
        rcases Finset.mem_insert.mp h2 with rfl | h'
        · have := congrArg Fin.val he1; dsimp [lift2, r1] at this; omega
        · rw [Finset.mem_singleton.mp h'] at he1
          exfalso; exact hroot2 x1 (by
            have := congrArg Fin.val he1; dsimp [lift2, r2] at this; omega) _ hx1
      · obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_insert.mp h1 with rfl | h'
        · exfalso; exact hroot1 x2 (by
          have := congrArg Fin.val he2; dsimp [lift1, r1] at this; omega) _ hx2
        · rw [Finset.mem_singleton.mp h'] at he2
          have := congrArg Fin.val he2; dsimp [lift1, r2] at this; omega
      · obtain ⟨x2, hx2, he2⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_insert.mp h1 with rfl | h'
        · have := congrArg Fin.val he2; dsimp [lift2, r1] at this; omega
        · rw [Finset.mem_singleton.mp h'] at he2
          exfalso; exact hroot2 x2 (by
            have := congrArg Fin.val he2; dsimp [lift2, r2] at this; omega) _ hx2
      · have hv1 := v₁.isLt; have hv2 := v₂.isLt; dsimp [Φ, sz] at hv1 hv2; exact Fin.ext (by omega)
    have hroot : ∀ v : Fin Φ.size, v.val + 1 = Φ.size → ∀ w : Fin Φ.size, v ∉ Φ.inEdges w := by
      intro v hv w hw; have := Fin.lt_def.mp (Φ.acyclic w v hw); have := w.isLt; omega
    have hrne : r1 ≠ r2 := fun h => by have := congrArg Fin.val h; dsimp [r1, r2] at this; omega
    have hr1_eq : r1 = lift1 ⟨Φ₁.size - 1, by omega⟩ := Fin.ext (by dsimp [r1, lift1, s1])
    have hr2_eq : r2 = lift2 ⟨Φ₂.size - 1, by omega⟩ :=
      Fin.ext (by dsimp [r2, lift2, s1, s2]; omega)
    have hev : Φ.gatePoly ⟨Φ.size - 1, by dsimp [Φ, sz, s1, s2]; omega⟩ =
        (ArithExpr.mul w₁ w₂ e₁ e₂).eval := by
      let rt : Fin Φ.size := ⟨Φ.size - 1, by dsimp [Φ, sz, s1, s2]; omega⟩
      have hrt_val : rt.val = s1 + s2 := by dsimp [rt, Φ, sz, s1, s2]
      have hg : Φ.gate rt = .mul := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hin : Φ.inEdges rt = {r1, r2} := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hw1 : Φ.wireWeight r1 rt = w₁ := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl]
      have hw2 : Φ.wireWeight r2 rt = w₂ := by
        dsimp [Φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega),
          ite_eq_right hrne.symm, ite_eq_left rfl]
      rw [Φ.gatePoly_mul hg, hin, Finset.prod_pair hrne, hw1, hw2, hr1_eq, hr2_eq,
        hpoly1 s1 _ (by omega), hpoly2 s2 _ (by omega), hev1, hev2]; rfl
    refine ⟨Φ, hsz, hfi, hout, hroot, hev, fun v hgv => ?_⟩
    dsimp only [Φ] at hgv
    split_ifs at hgv with h1 h2
    · obtain ⟨a, b, hab, hin, w₁', w₂', ea, eb, hea, heb, hP⟩ := hmul1 ⟨v.val, h1⟩ hgv
      refine ⟨lift1 a, lift1 b, fun h => hab (Fin.ext (by simpa [lift1] using congrArg Fin.val h)),
        by dsimp only [Φ]; rw [dite_eq_left h1, hin, Finset.image_insert, Finset.image_singleton],
        w₁', w₂', ea, eb, (hpoly1 s1 a a.isLt).trans hea, (hpoly1 s1 b b.isLt).trans heb,
        fun P hA hM hPe => hP P hA hM (hM w₁ w₂ e₁ e₂ hPe).1⟩
    · obtain ⟨a, b, hab, hin, w₁', w₂', ea, eb, hea, heb, hP⟩ := hmul2 ⟨v.val - s1, by omega⟩ hgv
      refine ⟨lift2 a, lift2 b,
        fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [lift2] at this; omega)),
        by
          dsimp only [Φ]
          rw [dite_eq_right h1, dite_eq_left h2, hin, Finset.image_insert, Finset.image_singleton],
        w₁', w₂', ea, eb, (hpoly2 s2 a a.isLt).trans hea, (hpoly2 s2 b b.isLt).trans heb,
        fun P hA hM hPe => hP P hA hM (hM w₁ w₂ e₁ e₂ hPe).2⟩
    · refine ⟨r1, r2, hrne, by dsimp only [Φ]; rw [dite_eq_right h1, dite_eq_right h2],
        w₁, w₂, e₁, e₂,
        by rw [hr1_eq, hpoly1 s1 _ (by omega), hev1],
        by rw [hr2_eq, hpoly2 s2 _ (by omega), hev2],
        fun _ _ _ hPe => hPe⟩

lemma ArithExpr.formulaSize_le {F ι : Type*} [CommRing F] (e : ArithExpr F ι) :
    formulaSize e.eval ≤ e.size := by
  obtain ⟨Φ, hsz, hfi, hout, _, hev, _⟩ := e.exists_formula
  have hF : Φ.IsFormula := isFormula_of_outdeg_le_one Φ hout
  have hcomp : Φ.Computes e.eval :=
    (Φ.computes_iff e.eval).mpr ⟨⟨Φ.size - 1, by have := e.size_pos; omega⟩, hev⟩
  have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F ι,
      Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsFormula ∧ Ψ.Computes e.eval} :=
    ⟨Φ, rfl, hfi, hF, hcomp⟩
  exact (Nat.sInf_le hmem).trans (by omega)

lemma ArithExpr.bilinearFormulaSize_le {F : Type*} [CommRing F] {n : ℕ}
    (e : ArithExpr F (Fin n ⊕ Fin n)) (hbil : e.IsBilinear) :
    bilinearFormulaSize e.eval ≤ e.size := by
  obtain ⟨Φ, hsz, hfi, hout, _, hev, hmul⟩ := e.exists_formula
  have hF : Φ.IsFormula := isFormula_of_outdeg_le_one Φ hout
  have hBC : Φ.IsBilinearCircuit := (Φ.isBilinearCircuit_iff).mpr fun v hv => by
    obtain ⟨a, b, hab, hin, w₁, w₂, e₁, e₂, ha, hb, hP⟩ := hmul v hv
    have hm := hP ArithExpr.IsBilinear (fun _ _ _ _ h => h) (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hbil
    exact ⟨a, b, hab, hin, ha ▸ hm.2.2.1, hb ▸ hm.2.2.2⟩
  have hcomp : Φ.Computes e.eval :=
    (Φ.computes_iff e.eval).mpr ⟨⟨Φ.size - 1, by have := e.size_pos; omega⟩, hev⟩
  have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin n ⊕ Fin n),
      Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsBilinearFormula ∧ Ψ.Computes e.eval} :=
    ⟨Φ, rfl, hfi, (Φ.isBilinearFormula_iff).mpr ⟨hF, hBC⟩, hcomp⟩
  exact (Nat.sInf_le hmem).trans (by omega)

/-- Right-associated weighted sum of a list of `(scalar, expression)` pairs. -/
@[expose] def ArithExpr.sumList {F ι : Type*} [Zero F] [One F] :
    List (F × ArithExpr F ι) → ArithExpr F ι
  | [] => .const 0
  | (c, e) :: rest => .add c 1 e (sumList rest)

lemma ArithExpr.eval_sumList {F ι : Type*} [CommRing F] (L : List (F × ArithExpr F ι)) :
    (ArithExpr.sumList L).eval = (L.map fun p => C p.1 * p.2.eval).sum := by
  induction L with
  | nil => simp [sumList]
  | cons p rest ih => simp [sumList, ih]

lemma ArithExpr.size_sumList {F ι : Type*} [Zero F] [One F] (L : List (F × ArithExpr F ι)) :
    (ArithExpr.sumList L).size = (L.map fun p => p.2.size + 1).sum + 1 := by
  induction L with
  | nil => rfl
  | cons p rest ih => simp [sumList, ih]; omega

lemma ArithExpr.isBilinear_sumList {F : Type*} [CommRing F] {n : ℕ}
    (L : List (F × ArithExpr F (Fin n ⊕ Fin n))) (h : ∀ p ∈ L, p.2.IsBilinear) :
    (ArithExpr.sumList L).IsBilinear := by
  induction L with
  | nil => trivial
  | cons p rest ih =>
    exact ⟨h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

end Builders

end Papers.arxiv_2509_11322
