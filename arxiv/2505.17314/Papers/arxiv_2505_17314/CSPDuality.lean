module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.Defs
public import Papers.arxiv_2505_17314.RegularizeHelpers

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `minCSP_k ↔ maxCSP_k` Word-RAM Duality

Formalizes the exact `O(1)`-overhead `minCSP_k ↔ maxCSP_k` Word-RAM duality for Section 4
(`article.tex:484`) under standard Lean axioms:

- `maxCSPAtRate_neg_iff_minCSPAtRate`, `maxCSPSetAtRate_neg_iff_minCSPSetAtRate`, and
  `maxCSPInLinearPlusRate_neg_iff_minCSPInLinearPlusRate` (plus symmetric forms via
  `negConstraintFamily_negConstraintFamily`).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Double-Negation and Inverse Duality on `CSPInstance` -/

/-- Double negation `negConstraintFamily (negConstraintFamily F)` recovers `F`. -/
@[simp] theorem negConstraintFamily_negConstraintFamily (F : ConstraintFamily) :
    negConstraintFamily (negConstraintFamily F) = F := by
  induction F with
  | nil => rfl
  | cons hd tl ih =>
    change hd.neg.neg :: negConstraintFamily (negConstraintFamily tl) = hd :: tl
    rw [ih]
    congr 1
    have hmk : ∀ (p q : ConstraintPred) (ha : p.arity = q.arity),
        (∀ x : Fin p.arity → Bool, p.pred x = q.pred (fun i ↦ x (i.cast ha.symm))) → p = q := by
      rintro ⟨a, f⟩ ⟨b, g⟩ ha hfg; dsimp only at ha; subst ha; congr 1; funext x; exact hfg x
    exact hmk hd.neg.neg hd rfl fun x ↦ Bool.not_not (hd.pred x)

/-- Inverse of `negCSPInstance`: maps an instance `Ψ` of `negConstraintFamily F` to an instance of
`F` with the exact same flat Word-RAM encoding. -/
@[expose] def unnegCSPInstance {F : ConstraintFamily}
    (Ψ : CSPInstance (negConstraintFamily F)) : CSPInstance F where
  n := Ψ.n
  constraints := Ψ.constraints.map fun c ↦
    { predIdx := c.predIdx.cast (length_negConstraintFamily F)
      vars := fun j ↦ c.vars (j.cast
        (arity_negConstraintFamily_eq F (c.predIdx.cast (length_negConstraintFamily F))).symm) }

private lemma eval_unnegConstraint_map {F : ConstraintFamily} {n : ℕ}
    (c : CSPConstraint (negConstraintFamily F) n) (a : Fin n → Bool) :
    let c' : CSPConstraint F n :=
      { predIdx := c.predIdx.cast (length_negConstraintFamily F)
        vars := fun j ↦ c.vars (j.cast
          (arity_negConstraintFamily_eq F (c.predIdx.cast (length_negConstraintFamily F))).symm) }
    ((F[c'.predIdx]).pred (a ∘ c'.vars)) =
      !(((negConstraintFamily F)[c.predIdx]).pred (a ∘ c.vars)) := by
  induction F with
  | nil => exact Fin.elim0 c.predIdx
  | cons hd tl ih =>
    rcases c with ⟨idx, vars⟩
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨idx', rfl⟩
    · change hd.pred (fun j ↦ a (vars j)) = !(hd.neg.pred (fun j ↦ a (vars j)))
      exact (Bool.not_not (hd.pred (fun j ↦ a (vars j)))).symm
    · exact ih ⟨idx', vars⟩

/-- `unnegCSPInstance Ψ` has the exact same flat Word-RAM encoding as `Ψ`. -/
@[simp] theorem encodeCSPInstance_unnegCSPInstance {F : ConstraintFamily}
    (Ψ : CSPInstance (negConstraintFamily F)) :
    encodeCSPInstance (unnegCSPInstance Ψ) = encodeCSPInstance Ψ := by
  simp only [encodeCSPInstance_eq, unnegCSPInstance, List.length_map, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun c _ ↦ ?_
  refine congrArg (c.predIdx.val :: ·)
    (List.ext_getElem
      (by rw [List.length_ofFn, List.length_ofFn]
          exact (arity_negConstraintFamily_eq F
            (c.predIdx.cast (length_negConstraintFamily F))).symm)
      fun i hi1 hi2 ↦ ?_)
  simp only [List.getElem_ofFn]
  exact congrArg (fun idx ↦ (c.vars idx).val) (Fin.ext rfl)

/-- `unnegCSPInstance Ψ` has the exact same `scale` as `Ψ`. -/
@[simp] theorem scale_unnegCSPInstance {F : ConstraintFamily}
    (Ψ : CSPInstance (negConstraintFamily F)) :
    (unnegCSPInstance Ψ).scale = Ψ.scale := by
  simp [CSPInstance.scale_eq, unnegCSPInstance, length_negConstraintFamily]

/-- Exact evaluation duality `Ψ.eval a + (unnegCSPInstance Ψ).eval a = Ψ.constraints.length`. -/
theorem eval_add_unnegCSPInstance {F : ConstraintFamily}
    (Ψ : CSPInstance (negConstraintFamily F)) (a : Fin Ψ.n → Bool) :
    Ψ.eval a + (unnegCSPInstance Ψ).eval a = Ψ.constraints.length := by
  rcases Ψ with ⟨n, cs⟩
  dsimp only [unnegCSPInstance] at a ⊢
  rw [CSPInstance.eval_eq_length_filter, CSPInstance.eval_eq_length_filter]
  dsimp only
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, List.length_cons,
      eval_unnegConstraint_map c a]
    cases ((negConstraintFamily F)[c.predIdx]).pred (a ∘ c.vars)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
      omega
    · simp only [↓reduceIte, List.length_cons, Bool.not_true, Bool.false_eq_true]
      omega

/-- For `k ≤ Ψ.n`, `maxCSPVal k Ψ = Ψ.constraints.length - minCSPVal k (unnegCSPInstance Ψ)`. -/
theorem maxCSPVal_eq_sub_minCSPVal_unneg {F : ConstraintFamily} {k : ℕ}
    (Ψ : CSPInstance (negConstraintFamily F)) (hkn : k ≤ Ψ.n) :
    maxCSPVal k Ψ = Ψ.constraints.length - minCSPVal k (unnegCSPInstance Ψ) := by
  obtain ⟨⟨aMax, haMax, hMaxEq⟩, _⟩ := exists_attains_maxCSPVal_and_minCSPVal Ψ hkn
  obtain ⟨_, ⟨bMin, hbMin, hMinEq⟩⟩ :=
    exists_attains_maxCSPVal_and_minCSPVal (unnegCSPInstance Ψ) hkn
  have h1 := eval_add_unnegCSPInstance Ψ aMax
  have h2 := eval_add_unnegCSPInstance Ψ bMin
  have hle1 := (minCSPVal_le_eval_and_eval_le_maxCSPVal (unnegCSPInstance Ψ) haMax).1
  have hle2 := (minCSPVal_le_eval_and_eval_le_maxCSPVal Ψ hbMin).2
  omega

/-- When `Φ.n < k`, both `maxCSPVal k Φ` and `minCSPVal k Φ` equal `0`. -/
theorem maxCSPVal_and_minCSPVal_eq_zero_of_lt {F : ConstraintFamily} {k : ℕ}
    (Φ : CSPInstance F) (hlt : Φ.n < k) :
    maxCSPVal k Φ = 0 ∧ minCSPVal k Φ = 0 := by
  have hemp : weightKAssignments Φ.n k = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun a ha ↦ ?_
    have hcard : #(Finset.univ.filter fun i : Fin Φ.n ↦ a i = true) = k :=
      mem_weightKAssignments.mp ha
    have hle : #(Finset.univ.filter fun i : Fin Φ.n ↦ a i = true) ≤ Φ.n :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  rw [maxCSPVal_eq_sup, minCSPVal_of_empty Φ hemp, hemp]; simp

/-- `negCSPInstance` preserves `Nodup` of constraints. -/
theorem nodup_negCSPInstance {F : ConstraintFamily} {Φ : CSPInstance F}
    (hnd : Φ.constraints.Nodup) : (negCSPInstance Φ).constraints.Nodup := by
  refine hnd.map fun c₁ c₂ hEq ↦ ?_
  rcases c₁ with ⟨p₁, v₁⟩
  rcases c₂ with ⟨p₂, v₂⟩
  have hp : p₁ = p₂ := Fin.ext (congrArg (fun c ↦ c.predIdx.val) hEq)
  subst hp
  have hAr := arity_negConstraintFamily_eq F p₁
  have hvEq : (fun (j : Fin ((negConstraintFamily F)[p₁.cast
        (length_negConstraintFamily F).symm]).arity) ↦ v₁ (j.cast hAr)) =
      (fun (j : Fin ((negConstraintFamily F)[p₁.cast
        (length_negConstraintFamily F).symm]).arity) ↦ v₂ (j.cast hAr)) :=
    eq_of_heq (CSPConstraint.mk.inj hEq).2
  congr 1
  funext j
  have hv := congrFun hvEq (j.cast hAr.symm)
  have hcast : ∀ (v : Fin (F[p₁]).arity → Fin Φ.n),
      v ((j.cast hAr.symm).cast hAr) = v j := fun v ↦ congrArg v (Fin.ext rfl)
  rwa [hcast v₁, hcast v₂] at hv

/-- `unnegCSPInstance` preserves `Nodup` of constraints. -/
theorem nodup_unnegCSPInstance {F : ConstraintFamily} {Ψ : CSPInstance (negConstraintFamily F)}
    (hnd : Ψ.constraints.Nodup) : (unnegCSPInstance Ψ).constraints.Nodup := by
  refine hnd.map fun c₁ c₂ hEq ↦ ?_
  rcases c₁ with ⟨p₁, v₁⟩
  rcases c₂ with ⟨p₂, v₂⟩
  have hp : p₁ = p₂ := Fin.ext (congrArg (fun c ↦ c.predIdx.val) hEq)
  subst hp
  have hAr := arity_negConstraintFamily_eq F (p₁.cast (length_negConstraintFamily F))
  have hvEq : (fun (j : Fin (F[p₁.cast (length_negConstraintFamily F)]).arity) ↦
        v₁ (j.cast hAr.symm)) =
      (fun (j : Fin (F[p₁.cast (length_negConstraintFamily F)]).arity) ↦
        v₂ (j.cast hAr.symm)) :=
    eq_of_heq (CSPConstraint.mk.inj hEq).2
  congr 1
  funext j
  have hv := congrFun hvEq (j.cast hAr)
  have hcast : ∀ (v : Fin ((negConstraintFamily F)[p₁]).arity → Fin Ψ.n),
      v ((j.cast hAr).cast hAr.symm) = v j := fun v ↦ congrArg v (Fin.ext rfl)
  rwa [hcast v₁, hcast v₂] at hv

/-! ### 2. `O(1)`-Overhead Header-Saving Duality Wrapper on `Cslib.WordRAM` -/

/-- `11`-instruction-overhead `Program .standard (r + 5)` wrapper that saves `mem[1]` (`n`) and
`mem[2]` (`m`) in registers `r` and `r + 1`, executes `sub : Program .standard r` from
`State.init inp` via `redirectHalts`, and outputs `0` if `n < k` else `m - subVal`. -/
def wrapDualityProg {r : ℕ} (k : ℕ) (sub : Program .standard r) : Program .standard (r + 5) :=
  let R := r + 5
  let hr : r ≤ R := Nat.le_add_right r 5
  let rN : Fin R := ⟨r, by omega⟩
  let rM : Fin R := ⟨r + 1, by omega⟩
  let rRes : Fin R := ⟨r + 2, by omega⟩
  let rTmp : Fin R := ⟨r + 3, by omega⟩
  let rAns : Fin R := ⟨r + 4, by omega⟩
  let exitPC := 5 + sub.length + 2 * r
  [.op (.const rTmp 1),
   .op (.load rN rTmp),
   .op (.const rTmp 2),
   .op (.load rM rTmp),
   .op (.const rTmp 0)] ++
  redirectHalts hr rRes 5 sub ++
  [.op (.const rTmp k),
   .branch (.lt rN rTmp) (exitPC + 4),
   .op (.bin .sub rAns rM rRes),
   .halt rAns,
   .op (.const rAns 0),
   .halt rAns]

/-- Step simulation for `redirectHalts` on top of an arbitrary background state `bg : Data R`,
preserving all high registers `q ≠ resReg` with `r ≤ q.val`. -/
theorem step_redirectHalts_bg {r R w base : ℕ} (hr : r ≤ R) (resReg : Fin R)
    (bg : Data R) {full : Program .standard R} {p : Program .standard r}
    (hcont : full.Contains base (redirectHalts hr resReg base p)) (s : State r) :
    (∀ t, step w p s = .next t →
      step w full ⟨base + s.pc, s.data.extend (Fin.castLE hr) bg⟩ =
        .next ⟨base + t.pc, t.data.extend (Fin.castLE hr) bg⟩) ∧
    (∀ v, step w p s = .halt v →
      ∃ z : Data R,
        Runs w full ⟨base + s.pc, s.data.extend (Fin.castLE hr) bg⟩
          ⟨base + p.length + 2 * r, z⟩ 3 ∧
        z.regs resReg = v ∧
        ∀ q : Fin R, q ≠ resReg → r ≤ q.val → z.regs q = bg.regs q) := by
  have hinj : Function.Injective (Fin.castLE hr) := Fin.castLE_injective hr
  let emb (d : Data r) : Data R := d.extend (Fin.castLE hr) bg
  have hcomap : (emb s.data).comap (Fin.castLE hr) = s.data := Data.comap_extend hinj s.data bg
  have hbody_cont := hcont.append_left
  constructor
  · intro t hstep
    unfold step at hstep
    cases hp : p[s.pc]? with
    | none => simp [hp] at hstep
    | some ins =>
      rw [hp] at hstep
      have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
      have hfull := hbody_cont.getElem? (by simpa using hlt)
      rw [List.getElem?_map, hp] at hfull
      dsimp only [Option.map] at hfull
      cases ins with
      | halt _ => simp at hstep
      | rand _ _ => simp at hstep
      | jump target =>
        cases hstep
        exact step_jump (w := w) (s := ⟨base + s.pc, emb s.data⟩) hfull
      | branch c target =>
        cases hstep
        have hc : (c.rename (Fin.castLE hr)).Holds (emb s.data) ↔ c.Holds s.data := by
          rw [Cond.holds_rename, hcomap]
        have hsb := step_branch (w := w) (s := ⟨base + s.pc, emb s.data⟩) hfull
        by_cases hch : c.Holds s.data
        · have hch' := hc.mpr hch; simpa [hch, hch'] using hsb
        · have hch' : ¬(c.rename (Fin.castLE hr)).Holds (emb s.data) := mt hc.mp hch
          simpa [hch, hch', Nat.add_assoc] using hsb
      | op o =>
        cases ho : o.eval w s.data with
        | none => simp [ho] at hstep
        | some y =>
          simp only [ho] at hstep
          cases hstep
          have hev : (o.rename (Fin.castLE hr)).eval w (emb s.data) = some (emb y) := by
            rw [Op.eval_rename hinj, hcomap, ho]
            simp [emb, Data.extend_extend hinj]
          exact step_op (s := ⟨base + s.pc, emb s.data⟩) hfull hev
  · intro v hhalt
    unfold step at hhalt
    cases hp : p[s.pc]? with
    | none => simp [hp] at hhalt
    | some ins =>
      rw [hp] at hhalt
      have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
      have hfull := hbody_cont.getElem? (by simpa using hlt)
      rw [List.getElem?_map, hp] at hfull
      dsimp only [Option.map] at hfull
      cases ins with
      | op o =>
        dsimp only at hhalt
        cases ho : o.eval w s.data <;> simp_all
      | jump _ => simp at hhalt
      | branch _ _ => simp at hhalt
      | rand _ _ => simp at hhalt
      | halt i =>
        cases hhalt
        have hstub_cont := hcont.append_right
        simp only [List.length_map] at hstub_cont
        let stubs : Program .standard R := (List.finRange r).flatMap fun j : Fin r ↦
          [.op (.copy resReg (Fin.castLE hr j)), .jump (base + p.length + 2 * r)]
        have hstubs_idx : stubs[2 * i.val]? = some (.op (.copy resReg (Fin.castLE hr i))) ∧
            stubs[2 * i.val + 1]? = some (.jump (base + p.length + 2 * r)) := by
          have hsplit : List.finRange r =
              (List.finRange r).take i.val ++ i :: (List.finRange r).drop (i.val + 1) := by
            have hi_get : (List.finRange r)[i.val]'(by simp) = i := by simp
            conv_lhs => rw [← List.take_append_drop i.val (List.finRange r)]
            rw [List.drop_eq_getElem_cons (by simp), hi_get]
          have htake_len : (((List.finRange r).take i.val).flatMap fun j : Fin r ↦
              ([Instr.op (.copy resReg (Fin.castLE hr j)),
                .jump (base + p.length + 2 * r)] : Program .standard R)).length = 2 * i.val := by
            rw [List.length_flatMap]; simp [Nat.mul_comm]
          dsimp only [stubs]
          rw [hsplit, List.flatMap_append, List.flatMap_cons]
          exact ⟨by rw [List.getElem?_append_right (by omega), htake_len, Nat.sub_self]; rfl,
            by rw [List.getElem?_append_right (by omega), htake_len,
              show 2 * i.val + 1 - 2 * i.val = 1 from by omega]; rfl⟩
        have hstubs_len : 2 * i.val + 1 < stubs.length := by
          dsimp only [stubs]; rw [List.length_flatMap]; simp [Nat.mul_comm]; omega
        have hs0 : full[base + p.length + 2 * i.val]? =
            some (.op (.copy resReg (Fin.castLE hr i))) := by
          rw [show base + p.length + 2 * i.val = (base + p.length) + 2 * i.val from by omega,
            hstub_cont.getElem? (by omega : 2 * i.val < stubs.length)]
          exact hstubs_idx.1
        have hs1 : full[base + p.length + 2 * i.val + 1]? =
            some (.jump (base + p.length + 2 * r)) := by
          rw [show base + p.length + 2 * i.val + 1 =
              (base + p.length) + (2 * i.val + 1) from by omega,
            hstub_cont.getElem? hstubs_len]
          exact hstubs_idx.2
        dsimp only at hfull
        have hstep1 : Next w full ⟨base + s.pc, emb s.data⟩
            ⟨base + p.length + 2 * i.val, emb s.data⟩ :=
          step_jump (w := w) (s := ⟨base + s.pc, emb s.data⟩) hfull
        let z := (emb s.data).set resReg ((emb s.data).regs (Fin.castLE hr i))
        have hreg_i : (emb s.data).regs (Fin.castLE hr i) = s.data.regs i :=
          congrFun (congrArg Data.regs hcomap) i
        have hstep2 : Next w full ⟨base + p.length + 2 * i.val, emb s.data⟩
            ⟨base + p.length + 2 * i.val + 1, z⟩ :=
          step_op (w := w) (s := ⟨base + p.length + 2 * i.val, emb s.data⟩) hs0 rfl
        have hstep3 : Next w full ⟨base + p.length + 2 * i.val + 1, z⟩
            ⟨base + p.length + 2 * r, z⟩ :=
          step_jump (w := w) (s := ⟨base + p.length + 2 * i.val + 1, z⟩) hs1
        refine ⟨z, .head _ _ _ 2 hstep1 (.head _ _ _ 1 hstep2 (.single hstep3)),
          by simp [z, hreg_i], fun q hq hge ↦ ?_⟩
        simp only [z, Data.set_regs, Function.update_of_ne hq, emb, Data.extend]
        have hnot : ¬∃ a : Fin r, Fin.castLE hr a = q := by
          rintro ⟨a, rfl⟩
          exact Nat.not_lt_of_ge hge a.isLt
        exact Function.extend_apply' _ _ _ hnot

/-- Execution theorem for `wrapDualityProg`: given `sub` halting with `subVal` on
`nVal :: mVal :: tail` in `n_sub` steps, `wrapDualityProg k sub` halts with
`if nVal < k then 0 else mVal - subVal` in at most `n_sub + 13` steps. -/
theorem executes_wrapDualityProg {r w k nVal mVal subVal n_sub : ℕ} (tail : List ℕ)
    (sub : Program .standard r)
    (hf2 : Fits w 2) (hfk : Fits w k) (hfm : Fits w mVal)
    (hsub : Executes w sub (.init (nVal :: mVal :: tail)) subVal n_sub) :
    ∃ totalSteps,
      Executes w (wrapDualityProg k sub) (.init (nVal :: mVal :: tail))
        (if nVal < k then 0 else mVal - subVal) totalSteps ∧
      totalSteps ≤ n_sub + 13 := by
  let inp := nVal :: mVal :: tail
  let R := r + 5
  let hr : r ≤ R := Nat.le_add_right r 5
  let rN : Fin R := ⟨r, by omega⟩
  let rM : Fin R := ⟨r + 1, by omega⟩
  let rRes : Fin R := ⟨r + 2, by omega⟩
  let rTmp : Fin R := ⟨r + 3, by omega⟩
  let rAns : Fin R := ⟨r + 4, by omega⟩
  let full := wrapDualityProg k sub
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := hf2.of_le (by decide)
  -- Execute the 5-instruction header-saving prefix:
  let d0 : Data R := .init inp
  let d1 := d0.set rTmp 1
  let d2 := d1.set rN nVal
  let d3 := d2.set rTmp 2
  let d4 := d3.set rM mVal
  let bg := d4.set rTmp 0
  have hpre_cont : full.Contains 0
      [.op (.const rTmp 1), .op (.load rN rTmp), .op (.const rTmp 2),
       .op (.load rM rTmp), .op (.const rTmp 0)] :=
    (Program.Contains.self full).append_left.append_left
  have hm1 : d0.mem 1 = nVal := by simp [d0, inp]
  have hm2 : d0.mem 2 = mVal := by simp [d0, inp]
  have hs0 : step w full ⟨0, d0⟩ = .next ⟨1, d1⟩ :=
    step_op (hpre_cont.getElem? (by decide : 0 < 5)) (Data.put_of_fits hf1)
  have hs1 : step w full ⟨1, d1⟩ = .next ⟨2, d2⟩ :=
    step_op (hpre_cont.getElem? (by decide : 1 < 5)) (by simp [Op.eval_load, d1, d2, hm1])
  have hs2 : step w full ⟨2, d2⟩ = .next ⟨3, d3⟩ :=
    step_op (hpre_cont.getElem? (by decide : 2 < 5)) (Data.put_of_fits hf2)
  have hs3 : step w full ⟨3, d3⟩ = .next ⟨4, d4⟩ :=
    step_op (hpre_cont.getElem? (by decide : 3 < 5)) (by simp [Op.eval_load, d3, d2, d1, d4, hm2])
  have hs4 : step w full ⟨4, d4⟩ = .next ⟨5, bg⟩ :=
    step_op (hpre_cont.getElem? (by decide : 4 < 5)) (Data.put_of_fits hf0)
  have hruns_pre : Runs w full (.init inp) ⟨5, bg⟩ 5 :=
    .head _ _ _ 4 hs0 (.head _ _ _ 3 hs1 (.head _ _ _ 2 hs2 (.head _ _ _ 1 hs3 (.single hs4))))
  have hbg_eq : (Data.init inp : Data r).extend (Fin.castLE hr) bg = bg := by
    have hbg_mem : bg.mem = (Data.init inp : Data r).mem := rfl
    cases hbg_def : bg with | mk bregs bmem =>
    rw [hbg_def] at hbg_mem
    dsimp only at hbg_mem
    subst hbg_mem
    dsimp only [Data.extend]
    congr 1
    funext q
    by_cases hlt : q.val < r
    · have hq : Fin.castLE hr ⟨q.val, hlt⟩ = q := Fin.ext rfl
      rw [← hq, (Fin.castLE_injective hr).extend_apply]
      have hzero : bg.regs (Fin.castLE hr ⟨q.val, hlt⟩) = 0 := by
        have hne_q : ∀ (a : ℕ) (ha : a < R), r ≤ a → (Fin.castLE hr ⟨q.val, hlt⟩) ≠ ⟨a, ha⟩ :=
          fun _ _ _ e ↦ by have := congrArg Fin.val e; dsimp at this; omega
        dsimp only [bg, d4, d3, d2, d1, d0, Data.set, rTmp, rM, rN]
        rw [Function.update_of_ne (hne_q _ _ (by omega)),
          Function.update_of_ne (hne_q _ _ (by omega)),
          Function.update_of_ne (hne_q _ _ (by omega)),
          Function.update_of_ne (hne_q _ _ (by omega)),
          Function.update_of_ne (hne_q _ _ (by omega))]
        rfl
      rw [hbg_def] at hzero
      dsimp only at hzero
      rw [hzero]; rfl
    · have hnot : ¬∃ a : Fin r, Fin.castLE hr a = q := by
        rintro ⟨a, rfl⟩; exact hlt a.isLt
      exact Function.extend_apply' _ _ _ hnot
  have hcont_mid : full.Contains 5 (redirectHalts hr rRes 5 sub) :=
    (Program.Contains.self full).append_left.append_right
  obtain ⟨t_s, m_s, hsub_runs, hsub_halt, rfl⟩ := hsub
  have hmid_runs : Runs w full ⟨5, bg⟩
      ⟨5 + t_s.pc, t_s.data.extend (Fin.castLE hr) bg⟩ m_s := by
    have h : ∀ {s t : State r} {j : ℕ}, Runs w sub s t j →
        Runs w full ⟨5 + s.pc, s.data.extend (Fin.castLE hr) bg⟩
          ⟨5 + t.pc, t.data.extend (Fin.castLE hr) bg⟩ j := by
      intro s t j hrj
      induction hrj with
      | refl => exact .refl _
      | tail u t j' _ hst ih =>
        exact ih.tail _ _ _ j' ((step_redirectHalts_bg hr rRes bg hcont_mid u).1 t hst)
    dsimp only [inp] at hbg_eq
    simpa [State.init, Nat.add_zero, hbg_eq] using h hsub_runs
  obtain ⟨z, hz_runs, hz_res, hz_keep⟩ :=
    (step_redirectHalts_bg hr rRes bg hcont_mid t_s).2 subVal hsub_halt
  have hz_N : z.regs rN = nVal := by
    rw [hz_keep rN (by intro h; have := congrArg Fin.val h; dsimp [rN, rRes] at this; omega)
      (by dsimp [rN]; omega)]
    have hne1 : rN ≠ rTmp := fun h ↦ by have := congrArg Fin.val h; dsimp [rN, rTmp] at this; omega
    have hne2 : rN ≠ rM := fun h ↦ by have := congrArg Fin.val h; dsimp [rN, rM] at this; omega
    simp [bg, d4, d3, d2, Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hz_M : z.regs rM = mVal := by
    rw [hz_keep rM (by intro h; have := congrArg Fin.val h; dsimp [rM, rRes] at this; omega)
      (by dsimp [rM]; omega)]
    have hne1 : rM ≠ rTmp := fun h ↦ by have := congrArg Fin.val h; dsimp [rM, rTmp] at this; omega
    simp [bg, d4, Function.update_of_ne hne1]
  let exitPC := 5 + sub.length + 2 * r
  have hcont_post : full.Contains exitPC
      [.op (.const rTmp k),
       .branch (.lt rN rTmp) (exitPC + 4),
       .op (.bin .sub rAns rM rRes),
       .halt rAns,
       .op (.const rAns 0),
       .halt rAns] := by
    have h : full.Contains (0 + ([Instr.op (.const rTmp 1), .op (.load rN rTmp),
        .op (.const rTmp 2), .op (.load rM rTmp), .op (.const rTmp 0)] ++
        redirectHalts hr rRes 5 sub).length)
      [.op (.const rTmp k), .branch (.lt rN rTmp) (exitPC + 4),
       .op (.bin .sub rAns rM rRes), .halt rAns, .op (.const rAns 0), .halt rAns] :=
      (Program.Contains.self full).append_right
    have hlen : ([Instr.op (.const rTmp 1), .op (.load rN rTmp), .op (.const rTmp 2),
        .op (.load rM rTmp), .op (.const rTmp 0)] ++
        redirectHalts hr rRes 5 sub).length = exitPC := by
      rw [List.length_append, length_redirectHalts]; dsimp [exitPC]; omega
    rw [Nat.zero_add, hlen] at h
    exact h
  let z1 := z.set rTmp k
  have hp0 : step w full ⟨exitPC, z⟩ = .next ⟨exitPC + 1, z1⟩ :=
    step_op (s := ⟨exitPC, z⟩) hcont_post.head (Data.put_of_fits hfk)
  have hne_nt : rN ≠ rTmp := fun h ↦ by
    have := congrArg Fin.val h; dsimp [rN, rTmp] at this; omega
  have hne_mt : rM ≠ rTmp := fun h ↦ by
    have := congrArg Fin.val h; dsimp [rM, rTmp] at this; omega
  have hne_rt : rRes ≠ rTmp := fun h ↦ by
    have := congrArg Fin.val h; dsimp [rRes, rTmp] at this; omega
  by_cases hlt : nVal < k
  · have hc_pos : (Cond.lt rN rTmp).Holds z1 := by
      simp only [Cond.holds_lt, z1, Data.set_regs, Function.update_self,
        Function.update_of_ne hne_nt, hz_N]
      exact hlt
    have hp1 : step w full ⟨exitPC + 1, z1⟩ = .next ⟨exitPC + 4, z1⟩ := by
      have hb := step_branch (w := w) (s := ⟨exitPC + 1, z1⟩)
        ((hcont_post.getElem? (by decide : 1 < 6)).trans rfl)
      simpa [hc_pos] using hb
    let z2 := z1.set rAns 0
    have hp4_at : full[exitPC + 4]? = some (.op (.const rAns 0)) :=
      (hcont_post.getElem? (by decide : 4 < 6)).trans rfl
    have hp4 : step w full ⟨exitPC + 4, z1⟩ = .next ⟨exitPC + 5, z2⟩ :=
      step_op (s := ⟨exitPC + 4, z1⟩) hp4_at (Data.put_of_fits hf0)
    have hp5 : step w full ⟨exitPC + 5, z2⟩ = .halt 0 := by
      have hh := step_halt (w := w) (s := ⟨exitPC + 5, z2⟩)
        ((hcont_post.getElem? (by decide : 5 < 6)).trans rfl)
      simpa [z2] using hh
    have hruns_post : Runs w full ⟨exitPC, z⟩ ⟨exitPC + 5, z2⟩ 3 :=
      .head _ _ _ 2 hp0 (.head _ _ _ 1 hp1 (.single hp4))
    have hall := ((hruns_pre.trans hmid_runs).trans hz_runs).trans hruns_post
    rw [ite_eq_left hlt]
    exact ⟨5 + m_s + 3 + 3 + 1, Executes.of_runs hall (Executes.halt hp5), by omega⟩
  · have hc_neg : ¬(Cond.lt rN rTmp).Holds z1 := by
      simp only [Cond.holds_lt, z1, Data.set_regs, Function.update_self,
        Function.update_of_ne hne_nt, hz_N]
      exact hlt
    have hp1 : step w full ⟨exitPC + 1, z1⟩ = .next ⟨exitPC + 2, z1⟩ := by
      have hb := step_branch (w := w) (s := ⟨exitPC + 1, z1⟩)
        ((hcont_post.getElem? (by decide : 1 < 6)).trans rfl)
      simpa [hc_neg, Nat.add_assoc] using hb
    let z2 := z1.set rAns (mVal - subVal)
    have hf_sub : Fits w (mVal - subVal) := hfm.of_le (Nat.sub_le _ _)
    have hz1_M : z1.regs rM = mVal := by
      simp only [z1, Data.set_regs, Function.update_of_ne hne_mt, hz_M]
    have hz1_Res : z1.regs rRes = subVal := by
      simp only [z1, Data.set_regs, Function.update_of_ne hne_rt, hz_res]
    have he_p2 : Exec w (.op (.bin .sub rAns rM rRes)) z1 z2 1 := by
      have hev : BinOp.sub.eval (z1.regs rM) (z1.regs rRes) = mVal - subVal := by
        simp [BinOp.eval, hz1_M, hz1_Res]
      simpa only [z2, hev] using
        (Exec.bin (hev.symm ▸ hf_sub) : Exec w (.op (.bin .sub rAns rM rRes)) z1 _ 1)
    have hcont_p2 : full.Contains (exitPC + 2)
        ((Code.op (.bin .sub rAns rM rRes)).assemble (exitPC + 2)) := by
      have h2 := hcont_post.cons_tail.cons_tail
      change full.Contains ((exitPC + 1) + 1)
        ([.op (.bin .sub rAns rM rRes)] ++ [.halt rAns, .op (.const rAns 0), .halt rAns]) at h2
      simpa [Nat.add_assoc, Code.assemble] using h2.append_left
    have hr_p2 : Runs w full ⟨exitPC + 2, z1⟩ ⟨exitPC + 3, z2⟩ 1 :=
      by simpa [Code.size, Nat.add_assoc] using he_p2.runs hcont_p2
    have hp3 : step w full ⟨exitPC + 3, z2⟩ = .halt (mVal - subVal) := by
      have hh := step_halt (w := w) (s := ⟨exitPC + 3, z2⟩)
        ((hcont_post.getElem? (by decide : 3 < 6)).trans rfl)
      simpa [z2] using hh
    have hruns_post : Runs w full ⟨exitPC, z⟩ ⟨exitPC + 3, z2⟩ 3 :=
      .head _ _ _ 2 hp0 (.head _ _ _ 1 hp1 hr_p2)
    have hall := ((hruns_pre.trans hmid_runs).trans hz_runs).trans hruns_post
    rw [ite_eq_right hlt]
    exact ⟨5 + m_s + 3 + 3 + 1, Executes.of_runs hall (Executes.halt hp3), by omega⟩

private lemma fits_two_and_k_and_m_of_scale {F : ConstraintFamily} (k kW w : ℕ)
    (Φ : CSPInstance F) (hw : logWidth (max (max kW 3) (k + 2)) Φ.scale ≤ w) :
    Fits w 2 ∧ Fits w k ∧ Fits w Φ.constraints.length := by
  have hw3 : logWidth 3 Φ.scale ≤ w :=
    le_trans (logWidth_mono (le_trans (le_max_right kW 3) (le_max_left _ _)) le_rfl) hw
  have hwk : logWidth (k + 2) Φ.scale ≤ w :=
    le_trans (logWidth_mono (le_max_right _ _) le_rfl) hw
  have hs_ge3 : 3 ≤ Φ.scale := Φ.three_le_scale
  have hf2 : Fits w 2 := by
    refine (fits_of_lt_pow (k := 3) (n := Φ.scale) ?_).mono hw3
    calc 2 < 4 ^ 3 := by decide
      _ ≤ (Φ.scale + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hfk : Fits w k := by
    refine (fits_of_lt_pow (k := k + 2) (n := Φ.scale) ?_).mono hwk
    have h2pow : ∀ m : ℕ, m < 2 ^ (m + 2) := fun m ↦ by
      induction m with
      | zero => decide
      | succ m' ih =>
        have hpos : 1 ≤ 2 ^ (m' + 2) := Nat.one_le_pow _ 2 (by decide)
        rw [show m' + 1 + 2 = (m' + 2) + 1 from by omega, pow_succ]
        linarith
    calc k < 2 ^ (k + 2) := h2pow k
      _ ≤ (Φ.scale + 1) ^ (k + 2) := Nat.pow_le_pow_left (by omega) (k + 2)
  have hfm : Fits w Φ.constraints.length := by
    refine (fits_of_lt_pow (k := 3) (n := Φ.scale) ?_).mono hw3
    calc Φ.constraints.length ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
      _ < Φ.scale + 1 := Nat.lt_succ_self _
      _ = (Φ.scale + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Φ.scale + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨hf2, hfk, hfm⟩

/-- Exact `O(n^γ)` `maxCSP_k(neg F) ↔ minCSP_k(F)` Word-RAM duality (`0 ≤ γ`). -/
theorem maxCSPAtRate_neg_iff_minCSPAtRate {F : ConstraintFamily} {k : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    MaxCSPAtRate (negConstraintFamily F) k γ ↔ MinCSPAtRate F k γ := by
  constructor
  · rintro ⟨kW, r, p, time, K, hkW, hK, hp, hb⟩
    let kW' := max (max kW 3) (k + 2)
    refine ⟨kW', r + 5, wrapDualityProg k p, fun Φ w ↦ time (negCSPInstance Φ) w + 13, K + 13,
      by dsimp [kW']; omega, by omega, fun Φ w hw hfit ↦ ?_, fun Φ w hn hw ↦ ?_⟩
    · have hw0 : logWidth kW (negCSPInstance Φ).scale ≤ w := by
        rw [scale_negCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hfit0 : InputFits w (encodeCSPInstance (negCSPInstance Φ)) := by
        rwa [encodeCSPInstance_negCSPInstance]
      obtain ⟨ns, hexec, hns⟩ := hp (negCSPInstance Φ) w hw0 hfit0
      dsimp only at hexec
      rw [encodeCSPInstance_negCSPInstance] at hexec
      obtain ⟨hf2, hfk, hfm⟩ := fits_two_and_k_and_m_of_scale k kW w Φ hw
      obtain ⟨nt, hexec_t, hnt⟩ := executes_wrapDualityProg _ p hf2 hfk hfm hexec
      have hval : (if Φ.n < k then 0 else Φ.constraints.length - maxCSPVal k (negCSPInstance Φ)) =
          minCSPVal k Φ := by
        split_ifs with hlt
        · exact (maxCSPVal_and_minCSPVal_eq_zero_of_lt Φ hlt).2.symm
        · exact (minCSPVal_eq_sub_maxCSPVal_neg Φ (Nat.le_of_not_lt hlt)).symm
      rw [hval] at hexec_t
      exact ⟨nt, hexec_t, hnt.trans (Nat.add_le_add_right hns 13)⟩
    · have hw0 : logWidth kW (negCSPInstance Φ).scale ≤ w := by
        rw [scale_negCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hb0 := hb (negCSPInstance Φ) w hn hw0
      have h1 : (1 : ℝ) ≤ (Φ.n : ℝ) ^ γ := by
        rw [← Real.rpow_zero (Φ.n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ
      have hneg_n : ((negCSPInstance Φ).n : ℝ) = (Φ.n : ℝ) := rfl
      rw [hneg_n] at hb0
      change ((time (negCSPInstance Φ) w + 13 : ℕ) : ℝ) ≤ _
      push_cast
      linarith
  · rintro ⟨kW, r, p, time, K, hkW, hK, hp, hb⟩
    let kW' := max (max kW 3) (k + 2)
    refine ⟨kW', r + 5, wrapDualityProg k p, fun Ψ w ↦ time (unnegCSPInstance Ψ) w + 13, K + 13,
      by dsimp [kW']; omega, by omega, fun Ψ w hw hfit ↦ ?_, fun Ψ w hn hw ↦ ?_⟩
    · have hw0 : logWidth kW (unnegCSPInstance Ψ).scale ≤ w := by
        rw [scale_unnegCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hfit0 : InputFits w (encodeCSPInstance (unnegCSPInstance Ψ)) := by
        rwa [encodeCSPInstance_unnegCSPInstance]
      obtain ⟨ns, hexec, hns⟩ := hp (unnegCSPInstance Ψ) w hw0 hfit0
      dsimp only at hexec
      rw [encodeCSPInstance_unnegCSPInstance] at hexec
      obtain ⟨hf2, hfk, hfm⟩ := fits_two_and_k_and_m_of_scale k kW w Ψ hw
      obtain ⟨nt, hexec_t, hnt⟩ := executes_wrapDualityProg _ p hf2 hfk hfm hexec
      have hval : (if Ψ.n < k then 0 else Ψ.constraints.length - minCSPVal k (unnegCSPInstance Ψ)) =
          maxCSPVal k Ψ := by
        split_ifs with hlt
        · exact (maxCSPVal_and_minCSPVal_eq_zero_of_lt Ψ hlt).1.symm
        · exact (maxCSPVal_eq_sub_minCSPVal_unneg Ψ (Nat.le_of_not_lt hlt)).symm
      rw [hval] at hexec_t
      exact ⟨nt, hexec_t, hnt.trans (Nat.add_le_add_right hns 13)⟩
    · have hw0 : logWidth kW (unnegCSPInstance Ψ).scale ≤ w := by
        rw [scale_unnegCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hb0 := hb (unnegCSPInstance Ψ) w hn hw0
      have h1 : (1 : ℝ) ≤ (Ψ.n : ℝ) ^ γ := by
        rw [← Real.rpow_zero (Ψ.n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ
      have hun_n : ((unnegCSPInstance Ψ).n : ℝ) = (Ψ.n : ℝ) := rfl
      rw [hun_n] at hb0
      change ((time (unnegCSPInstance Ψ) w + 13 : ℕ) : ℝ) ≤ _
      push_cast
      linarith

/-- Exact `O(n^γ)` set-instance `maxCSP_k(neg F) ↔ minCSP_k(F)` Word-RAM duality (`0 ≤ γ`). -/
theorem maxCSPSetAtRate_neg_iff_minCSPSetAtRate {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) :
    MaxCSPSetAtRate (negConstraintFamily F) k γ ↔ MinCSPSetAtRate F k γ := by
  constructor
  · rintro ⟨kW, r, p, time, K, hkW, hK, hp, hb⟩
    let kW' := max (max kW 3) (k + 2)
    let mapSet (x : CSPSetInstance F) : CSPSetInstance (negConstraintFamily F) :=
      ⟨negCSPInstance x.inst, nodup_negCSPInstance x.nodup⟩
    refine ⟨kW', r + 5, wrapDualityProg k p, fun x w ↦ time (mapSet x) w + 13, K + 13,
      by dsimp [kW']; omega, by omega, fun x w hw hfit ↦ ?_, fun x w hn hw ↦ ?_⟩
    · have hw0 : logWidth kW (mapSet x).inst.scale ≤ w := by
        dsimp only [mapSet]; rw [scale_negCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hfit0 : InputFits w (encodeCSPInstance (mapSet x).inst) := by
        dsimp only [mapSet]; rwa [encodeCSPInstance_negCSPInstance]
      obtain ⟨ns, hexec, hns⟩ := hp (mapSet x) w hw0 hfit0
      dsimp only [mapSet] at hexec
      rw [encodeCSPInstance_negCSPInstance] at hexec
      obtain ⟨hf2, hfk, hfm⟩ := fits_two_and_k_and_m_of_scale k kW w x.inst hw
      obtain ⟨nt, hexec_t, hnt⟩ := executes_wrapDualityProg _ p hf2 hfk hfm hexec
      have hval : (if x.inst.n < k then 0 else
            x.inst.constraints.length - maxCSPVal k (negCSPInstance x.inst)) =
          minCSPVal k x.inst := by
        split_ifs with hlt
        · exact (maxCSPVal_and_minCSPVal_eq_zero_of_lt x.inst hlt).2.symm
        · exact (minCSPVal_eq_sub_maxCSPVal_neg x.inst (Nat.le_of_not_lt hlt)).symm
      rw [hval] at hexec_t
      exact ⟨nt, hexec_t, hnt.trans (Nat.add_le_add_right hns 13)⟩
    · have hw0 : logWidth kW (mapSet x).inst.scale ≤ w := by
        dsimp only [mapSet]; rw [scale_negCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hb0 := hb (mapSet x) w hn hw0
      have h1 : (1 : ℝ) ≤ (x.inst.n : ℝ) ^ γ := by
        rw [← Real.rpow_zero (x.inst.n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ
      have hmn : ((mapSet x).inst.n : ℝ) = (x.inst.n : ℝ) := rfl
      rw [hmn] at hb0
      change ((time (mapSet x) w + 13 : ℕ) : ℝ) ≤ _
      push_cast
      linarith
  · rintro ⟨kW, r, p, time, K, hkW, hK, hp, hb⟩
    let kW' := max (max kW 3) (k + 2)
    let mapSet (y : CSPSetInstance (negConstraintFamily F)) : CSPSetInstance F :=
      ⟨unnegCSPInstance y.inst, nodup_unnegCSPInstance y.nodup⟩
    refine ⟨kW', r + 5, wrapDualityProg k p, fun y w ↦ time (mapSet y) w + 13, K + 13,
      by dsimp [kW']; omega, by omega, fun y w hw hfit ↦ ?_, fun y w hn hw ↦ ?_⟩
    · have hw0 : logWidth kW (mapSet y).inst.scale ≤ w := by
        dsimp only [mapSet]; rw [scale_unnegCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hfit0 : InputFits w (encodeCSPInstance (mapSet y).inst) := by
        dsimp only [mapSet]; rwa [encodeCSPInstance_unnegCSPInstance]
      obtain ⟨ns, hexec, hns⟩ := hp (mapSet y) w hw0 hfit0
      dsimp only [mapSet] at hexec
      rw [encodeCSPInstance_unnegCSPInstance] at hexec
      obtain ⟨hf2, hfk, hfm⟩ := fits_two_and_k_and_m_of_scale k kW w y.inst hw
      obtain ⟨nt, hexec_t, hnt⟩ := executes_wrapDualityProg _ p hf2 hfk hfm hexec
      have hval : (if y.inst.n < k then 0 else
            y.inst.constraints.length - minCSPVal k (unnegCSPInstance y.inst)) =
          maxCSPVal k y.inst := by
        split_ifs with hlt
        · exact (maxCSPVal_and_minCSPVal_eq_zero_of_lt y.inst hlt).1.symm
        · exact (maxCSPVal_eq_sub_minCSPVal_unneg y.inst (Nat.le_of_not_lt hlt)).symm
      rw [hval] at hexec_t
      exact ⟨nt, hexec_t, hnt.trans (Nat.add_le_add_right hns 13)⟩
    · have hw0 : logWidth kW (mapSet y).inst.scale ≤ w := by
        dsimp only [mapSet]; rw [scale_unnegCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hb0 := hb (mapSet y) w hn hw0
      have h1 : (1 : ℝ) ≤ (y.inst.n : ℝ) ^ γ := by
        rw [← Real.rpow_zero (y.inst.n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ
      have hmn : ((mapSet y).inst.n : ℝ) = (y.inst.n : ℝ) := rfl
      rw [hmn] at hb0
      change ((time (mapSet y) w + 13 : ℕ) : ℝ) ≤ _
      push_cast
      linarith

/-- Exact `O(m + n^γ)` `maxCSP_k(neg F) ↔ minCSP_k(F)` Word-RAM duality (`0 ≤ γ`). -/
theorem maxCSPInLinearPlusRate_neg_iff_minCSPInLinearPlusRate {F : ConstraintFamily} {k : ℕ}
    {γ : ℝ} (hγ : 0 ≤ γ) :
    MaxCSPInLinearPlusRate (negConstraintFamily F) k γ ↔ MinCSPInLinearPlusRate F k γ := by
  constructor
  · rintro ⟨kW, r, p, time, K, hkW, hK, hp, hb⟩
    let kW' := max (max kW 3) (k + 2)
    refine ⟨kW', r + 5, wrapDualityProg k p, fun Φ w ↦ time (negCSPInstance Φ) w + 13, K + 13,
      by dsimp [kW']; omega, by omega, fun Φ w hw hfit ↦ ?_, fun Φ w hn hw ↦ ?_⟩
    · have hw0 : logWidth kW (negCSPInstance Φ).scale ≤ w := by
        rw [scale_negCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hfit0 : InputFits w (encodeCSPInstance (negCSPInstance Φ)) := by
        rwa [encodeCSPInstance_negCSPInstance]
      obtain ⟨ns, hexec, hns⟩ := hp (negCSPInstance Φ) w hw0 hfit0
      dsimp only at hexec
      rw [encodeCSPInstance_negCSPInstance] at hexec
      obtain ⟨hf2, hfk, hfm⟩ := fits_two_and_k_and_m_of_scale k kW w Φ hw
      obtain ⟨nt, hexec_t, hnt⟩ := executes_wrapDualityProg _ p hf2 hfk hfm hexec
      have hval : (if Φ.n < k then 0 else Φ.constraints.length - maxCSPVal k (negCSPInstance Φ)) =
          minCSPVal k Φ := by
        split_ifs with hlt
        · exact (maxCSPVal_and_minCSPVal_eq_zero_of_lt Φ hlt).2.symm
        · exact (minCSPVal_eq_sub_maxCSPVal_neg Φ (Nat.le_of_not_lt hlt)).symm
      rw [hval] at hexec_t
      exact ⟨nt, hexec_t, hnt.trans (Nat.add_le_add_right hns 13)⟩
    · have hw0 : logWidth kW (negCSPInstance Φ).scale ≤ w := by
        rw [scale_negCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hb0 := hb (negCSPInstance Φ) w hn hw0
      have h1 : (1 : ℝ) ≤ (Φ.n : ℝ) ^ γ := by
        rw [← Real.rpow_zero (Φ.n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ
      have hm0 : (0 : ℝ) ≤ (Φ.constraints.length : ℝ) := Nat.cast_nonneg _
      have hneg_n : ((negCSPInstance Φ).n : ℝ) = (Φ.n : ℝ) := rfl
      have hneg_m : ((negCSPInstance Φ).constraints.length : ℝ) =
          (Φ.constraints.length : ℝ) :=
        congrArg (Nat.cast : ℕ → ℝ) (List.length_map _)
      rw [hneg_n, hneg_m] at hb0
      change ((time (negCSPInstance Φ) w + 13 : ℕ) : ℝ) ≤ _
      push_cast
      linarith
  · rintro ⟨kW, r, p, time, K, hkW, hK, hp, hb⟩
    let kW' := max (max kW 3) (k + 2)
    refine ⟨kW', r + 5, wrapDualityProg k p, fun Ψ w ↦ time (unnegCSPInstance Ψ) w + 13, K + 13,
      by dsimp [kW']; omega, by omega, fun Ψ w hw hfit ↦ ?_, fun Ψ w hn hw ↦ ?_⟩
    · have hw0 : logWidth kW (unnegCSPInstance Ψ).scale ≤ w := by
        rw [scale_unnegCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hfit0 : InputFits w (encodeCSPInstance (unnegCSPInstance Ψ)) := by
        rwa [encodeCSPInstance_unnegCSPInstance]
      obtain ⟨ns, hexec, hns⟩ := hp (unnegCSPInstance Ψ) w hw0 hfit0
      dsimp only at hexec
      rw [encodeCSPInstance_unnegCSPInstance] at hexec
      obtain ⟨hf2, hfk, hfm⟩ := fits_two_and_k_and_m_of_scale k kW w Ψ hw
      obtain ⟨nt, hexec_t, hnt⟩ := executes_wrapDualityProg _ p hf2 hfk hfm hexec
      have hval : (if Ψ.n < k then 0 else Ψ.constraints.length - minCSPVal k (unnegCSPInstance Ψ)) =
          maxCSPVal k Ψ := by
        split_ifs with hlt
        · exact (maxCSPVal_and_minCSPVal_eq_zero_of_lt Ψ hlt).1.symm
        · exact (maxCSPVal_eq_sub_minCSPVal_unneg Ψ (Nat.le_of_not_lt hlt)).symm
      rw [hval] at hexec_t
      exact ⟨nt, hexec_t, hnt.trans (Nat.add_le_add_right hns 13)⟩
    · have hw0 : logWidth kW (unnegCSPInstance Ψ).scale ≤ w := by
        rw [scale_unnegCSPInstance]
        exact le_trans (logWidth_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl) hw
      have hb0 := hb (unnegCSPInstance Ψ) w hn hw0
      have h1 : (1 : ℝ) ≤ (Ψ.n : ℝ) ^ γ := by
        rw [← Real.rpow_zero (Ψ.n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hγ
      have hm0 : (0 : ℝ) ≤ (Ψ.constraints.length : ℝ) := Nat.cast_nonneg _
      have hun_n : ((unnegCSPInstance Ψ).n : ℝ) = (Ψ.n : ℝ) := rfl
      have hun_m : ((unnegCSPInstance Ψ).constraints.length : ℝ) =
          (Ψ.constraints.length : ℝ) := by simp [unnegCSPInstance]
      rw [hun_n, hun_m] at hb0
      change ((time (unnegCSPInstance Ψ) w + 13 : ℕ) : ℝ) ≤ _
      push_cast
      linarith

/-- Symmetric `MaxCSPInLinearPlusRate F k γ ↔ MinCSPInLinearPlusRate (negConstraintFamily F) k γ`
equivalence. -/
theorem maxCSPInLinearPlusRate_iff_minCSPInLinearPlusRate_neg {F : ConstraintFamily} {k : ℕ}
    {γ : ℝ} (hγ : 0 ≤ γ) :
    MaxCSPInLinearPlusRate F k γ ↔ MinCSPInLinearPlusRate (negConstraintFamily F) k γ := by
  have h := maxCSPInLinearPlusRate_neg_iff_minCSPInLinearPlusRate (F := negConstraintFamily F)
    (k := k) hγ
  rwa [negConstraintFamily_negConstraintFamily] at h

/-- Symmetric `MaxCSPAtRate F k γ ↔ MinCSPAtRate (negConstraintFamily F) k γ`. -/
theorem maxCSPAtRate_iff_minCSPAtRate_neg {F : ConstraintFamily} {k : ℕ}
    {γ : ℝ} (hγ : 0 ≤ γ) :
    MaxCSPAtRate F k γ ↔ MinCSPAtRate (negConstraintFamily F) k γ := by
  have h := maxCSPAtRate_neg_iff_minCSPAtRate (F := negConstraintFamily F) (k := k) hγ
  rwa [negConstraintFamily_negConstraintFamily] at h

/-- Symmetric `MaxCSPSetAtRate F k γ ↔ MinCSPSetAtRate (negConstraintFamily F) k γ`. -/
theorem maxCSPSetAtRate_iff_minCSPSetAtRate_neg {F : ConstraintFamily} {k : ℕ}
    {γ : ℝ} (hγ : 0 ≤ γ) :
    MaxCSPSetAtRate F k γ ↔ MinCSPSetAtRate (negConstraintFamily F) k γ := by
  have h := maxCSPSetAtRate_neg_iff_minCSPSetAtRate (F := negConstraintFamily F) (k := k) hγ
  rwa [negConstraintFamily_negConstraintFamily] at h

end Papers.arxiv_2505_17314

end
