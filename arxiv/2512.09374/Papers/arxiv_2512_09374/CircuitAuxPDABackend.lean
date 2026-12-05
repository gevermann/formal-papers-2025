module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CircuitAuxPDASurface
public import Papers.arxiv_2512_09374.CircuitDoubleCountDFS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-Arithmetic `BalancedGate` Decoder and OR-Child Classifier (`PolyTimeLinSpace`)

Decodes `Cslib.Circuits.Boolean.balancedGateEquivFin` in 0-step pure `ℕ` arithmetic:
- `balancedGateInfo`: computes `gateKindTuple (balancedCircuitFin ...)` in `PolyTimeLinSpace`.
- `balancedOrClassify`: classifies `(g, c)` into known-`false` (`0`), known-`true` (`1`),
  base `orP 0 u v` (`2`), base `orQ 0 u v x y` (`3`), or `output → andAccept v` (`4`) in
  `PolyTimeLinSpace`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Circuits.Boolean

section BalancedGateArith

/-- Pure arithmetic `gateKindTuple` evaluator `(layer, tag, c1, c2)` for `balancedCircuitFin`. -/
@[expose] def balancedGateInfo (S R startID g : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let S2 := S * S
  let S4 := S2 * S2
  let S5 := S4 * S
  let S6 := S4 * S2
  let o2 := 2
  let o3 := o2 + (R + 1) * S2
  let o4 := o3 + (R + 1) * S4
  let o5 := o4 + R * S4
  let o6 := o5 + R * S6
  let o7 := o6 + R * S5
  let o8 := o7 + R * S5
  let o9 := o8 + S
  if g = 0 then (0, 1, 0, 0)
  else if g = 1 then (1, 2, 0, 0)
  else if g < o3 then
    let r := (g - o2) / S2
    (2 * r + 2, 4, 0, 0)
  else if g < o4 then
    let r := (g - o3) / S4
    (2 * r + 2, 4, 0, 0)
  else if g < o5 then
    let d := g - o4
    let r := d / S4
    let rem := d % S4
    let xy := rem % S2
    (2 * r + 3, 3, o3 + r * S4 + rem, o2 + r * S2 + xy)
  else if g < o6 then
    let d := g - o5
    let r := d / S6
    let rem := d % S6
    let uvab := rem / S2
    let ab := uvab % S2
    let xy := rem % S2
    (2 * r + 3, 3, o3 + r * S4 + uvab, o3 + r * S4 + (ab * S2 + xy))
  else if g < o7 then
    let d := g - o6
    let r := d / S5
    let rem := d % S5
    let uwvx := rem / S
    let y := rem % S
    let uw := uwvx / S2
    let vx := uwvx % S2
    let w := uw % S
    let v := vx / S
    let x := vx % S
    (2 * r + 3, 3, o2 + r * S2 + uw, o3 + r * S4 + ((w * S + v) * S2 + (x * S + y)))
  else if g < o8 then
    let d := g - o7
    let r := d / S5
    let rem := d % S5
    let uwvx := rem / S
    let y := rem % S
    let uw := uwvx / S2
    let vx := uwvx % S2
    let w := uw % S
    let v := vx / S
    let x := vx % S
    (2 * r + 3, 3, o3 + r * S4 + (uw * S2 + (x * S + y)), o2 + r * S2 + (w * S + v))
  else if g < o9 then
    let v := g - o8
    (2 * R + 3, 2, o2 + R * S2 + (startID * S + v), 0)
  else (2 * R + 4, 4, 0, 0)

/-- Classification of `(g, c)` for `orChild` of `balancedCircuitFin`:
- `0`: known `false`
- `1`: known `true`
- `2`: base `orP 0 u v` with `c = 1` (need `u = v ∨ stay u v`)
- `3`: base `orQ 0 u v x y` with `c = 1` (need `(u = x ∧ v = y) ∨ pushPop u x y v`)
- `4`: `output` with `c = andAccept v` (need `accept v`). -/
@[expose] def balancedOrClassify (S R g c : ℕ) : ℕ :=
  let S2 := S * S
  let S4 := S2 * S2
  let S5 := S4 * S
  let S6 := S4 * S2
  let o2 := 2
  let o3 := o2 + (R + 1) * S2
  let o4 := o3 + (R + 1) * S4
  let o5 := o4 + R * S4
  let o6 := o5 + R * S6
  let o7 := o6 + R * S5
  let o8 := o7 + R * S5
  let o9 := o8 + S
  if o2 ≤ g ∧ g < o3 then
    let dG := g - o2
    let r1 := dG / S2
    let uv := dG % S2
    if r1 = 0 then
      if c = 1 then 2 else 0
    else if o4 ≤ c ∧ c < o5 then
      let dC := c - o4
      let r' := dC / S4
      let uv' := (dC % S4) / S2
      if r' + 1 = r1 ∧ uv' = uv then 1 else 0
    else 0
  else if o3 ≤ g ∧ g < o4 then
    let dG := g - o3
    let r1 := dG / S4
    let remG := dG % S4
    let uv := remG / S2
    let xy := remG % S2
    let u := uv / S
    let v := uv % S
    let x := xy / S
    let y := xy % S
    if r1 = 0 then
      if c = 1 then 3 else 0
    else if o5 ≤ c ∧ c < o6 then
      let dC := c - o5
      let r' := dC / S6
      let remC := dC % S6
      let uv' := (remC / S2) / S2
      let xy' := remC % S2
      if r' + 1 = r1 ∧ uv' = uv ∧ xy' = xy then 1 else 0
    else if o6 ≤ c ∧ c < o7 then
      let dC := c - o6
      let r' := dC / S5
      let remC := dC % S5
      let uwvx := remC / S
      let y' := remC % S
      let u' := (uwvx / S2) / S
      let vx' := uwvx % S2
      let v' := vx' / S
      let x' := vx' % S
      if r' + 1 = r1 ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y then 1 else 0
    else if o7 ≤ c ∧ c < o8 then
      let dC := c - o7
      let r' := dC / S5
      let remC := dC % S5
      let uwvx := remC / S
      let y' := remC % S
      let u' := (uwvx / S2) / S
      let vx' := uwvx % S2
      let v' := vx' / S
      let x' := vx' % S
      if r' + 1 = r1 ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y then 1 else 0
    else 0
  else if g = o9 ∧ o8 ≤ c ∧ c < o9 then 4
  else 0

theorem balancedGateInfo_zero (S R startID : ℕ) :
    balancedGateInfo S R startID 0 = (0, 1, 0, 0) := rfl

theorem balancedOrClassify_le_four (S R g c : ℕ) : balancedOrClassify S R g c ≤ 4 := by
  unfold balancedOrClassify; dsimp only; repeat (split_ifs <;> omega)

private lemma val_balancedGateEquivFin_cases {S R : ℕ} (g : BalancedGate (Fin S) R) :
    let S2 := S * S
    let S4 := S2 * S2
    let S5 := S4 * S
    let S6 := S4 * S2
    let o2 := 2
    let o3 := o2 + (R + 1) * S2
    let o4 := o3 + (R + 1) * S4
    let o5 := o4 + R * S4
    let o6 := o5 + R * S6
    let o7 := o6 + R * S5
    let o8 := o7 + R * S5
    let o9 := o8 + S
    match g with
    | .leafTrue => (balancedGateEquivFin S R g).val = 0
    | .andTrue => (balancedGateEquivFin S R g).val = 1
    | .orP r u v => (balancedGateEquivFin S R g).val = o2 + (r.val * S2 + (u.val * S + v.val))
    | .orQ r u v x y =>
        (balancedGateEquivFin S R g).val =
          o3 + (r.val * S4 + ((u.val * S + v.val) * S2 + (x.val * S + y.val)))
    | .andPPlug r u v x y =>
        (balancedGateEquivFin S R g).val =
          o4 + (r.val * S4 + ((u.val * S + v.val) * S2 + (x.val * S + y.val)))
    | .andQComp r u v a b x y =>
        (balancedGateEquivFin S R g).val =
          o5 + (r.val * S6 + (((u.val * S + v.val) * S2 + (a.val * S + b.val)) * S2 +
            (x.val * S + y.val)))
    | .andQLeft r u w v x y =>
        (balancedGateEquivFin S R g).val =
          o6 + (r.val * S5 + (((u.val * S + w.val) * S2 + (v.val * S + x.val)) * S + y.val))
    | .andQRight r u w v x y =>
        (balancedGateEquivFin S R g).val =
          o7 + (r.val * S5 + (((u.val * S + w.val) * S2 + (v.val * S + x.val)) * S + y.val))
    | .andAccept v => (balancedGateEquivFin S R g).val = o8 + v.val
    | .output => (balancedGateEquivFin S R g).val = o9 := by
  cases g with
  | leafTrue => rfl
  | andTrue => rfl
  | orP r u v =>
    change 1 + 1 + ((v.val + S * u.val) + (S * S) * r.val) = _; ring
  | orQ r u v x y =>
    change 1 + 1 + (R + 1) * (S * S) +
      (((y.val + S * x.val) + (S * S) * (v.val + S * u.val)) +
        ((S * S) * (S * S)) * r.val) = _; ring
  | andPPlug r u v x y =>
    change 1 + 1 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
      (((y.val + S * x.val) + (S * S) * (v.val + S * u.val)) +
        ((S * S) * (S * S)) * r.val) = _; ring
  | andQComp r u v a b x y =>
    change 1 + 1 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
      R * ((S * S) * (S * S)) +
      (((y.val + S * x.val) + (S * S) * ((b.val + S * a.val) + (S * S) * (v.val + S * u.val))) +
        (((S * S) * (S * S)) * (S * S)) * r.val) = _; ring
  | andQLeft r u w v x y =>
    change 1 + 1 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
      R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
      ((y.val + S * ((x.val + S * v.val) + (S * S) * (w.val + S * u.val))) +
        (((S * S) * (S * S)) * S) * r.val) = _; ring
  | andQRight r u w v x y =>
    change 1 + 1 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
      R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
      R * (((S * S) * (S * S)) * S) +
      ((y.val + S * ((x.val + S * v.val) + (S * S) * (w.val + S * u.val))) +
        (((S * S) * (S * S)) * S) * r.val) = _; ring
  | andAccept v =>
    change 1 + 1 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
      R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
      R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) + v.val = _; ring
  | output =>
    change 1 + 1 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
      R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
      R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) + S + 0 = _; ring

theorem balancedOutputGate_val (S R : ℕ) :
    (balancedOutputGate S R).val =
      2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
        R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
        R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) + S :=
  val_balancedGateEquivFin_cases (S := S) (R := R) .output

private lemma div_mod_prod {b x y : ℕ} (hy : y < b) :
    (x * b + y) / b = x ∧ (x * b + y) % b = y := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by omega)
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hy, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

private lemma fin2_lt {S : ℕ} (u v : Fin S) : u.val * S + v.val < S * S := by
  have hu : u.val + 1 ≤ S := u.isLt; have hv := v.isLt; nlinarith

private lemma fin4_lt {S : ℕ} (u v x y : Fin S) :
    (u.val * S + v.val) * (S * S) + (x.val * S + y.val) < (S * S) * (S * S) := by
  have h1 : u.val * S + v.val + 1 ≤ S * S := fin2_lt u v
  have h2 := fin2_lt x y; nlinarith

private lemma fin5_lt {S : ℕ} (u w v x y : Fin S) :
    ((u.val * S + w.val) * (S * S) + (v.val * S + x.val)) * S + y.val <
      ((S * S) * (S * S)) * S := by
  have h1 : (u.val * S + w.val) * (S * S) + (v.val * S + x.val) + 1 ≤ (S * S) * (S * S) :=
    fin4_lt u w v x
  have h2 := y.isLt; nlinarith

private lemma fin6_lt {S : ℕ} (u v a b x y : Fin S) :
    ((u.val * S + v.val) * (S * S) + (a.val * S + b.val)) * (S * S) + (x.val * S + y.val) <
      ((S * S) * (S * S)) * (S * S) := by
  have h1 : (u.val * S + v.val) * (S * S) + (a.val * S + b.val) + 1 ≤ (S * S) * (S * S) :=
    fin4_lt u v a b
  have h2 := fin2_lt x y; nlinarith

private lemma ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private lemma ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

theorem balancedGateInfo_eq_gateKindTuple {S R : ℕ} (start : Fin S)
    (accept : Fin S → Prop) (stay : Fin S → Fin S → Prop)
    (pushPop : Fin S → Fin S → Fin S → Fin S → Prop)
    (g : Fin (balancedGateCount S R)) :
    balancedGateInfo S R start.val g.val =
      gateKindTuple (balancedCircuitFin start accept stay pushPop R) g := by
  obtain ⟨bg, rfl⟩ := (balancedGateEquivFin S R).surjective g
  have hgt : gateKindTuple (balancedCircuitFin start accept stay pushPop R)
        (balancedGateEquivFin S R bg) =
      match BalancedGate.kind start bg with
      | .leaf false => (bg.layer, 0, 0, 0)
      | .leaf true => (bg.layer, 1, 0, 0)
      | .and (.unary c) => (bg.layer, 2, (balancedGateEquivFin S R c).val, 0)
      | .and (.binary l r) =>
          (bg.layer, 3, (balancedGateEquivFin S R l).val, (balancedGateEquivFin S R r).val)
      | .or => (bg.layer, 4, 0, 0) := by
    rw [gateKindTuple_eq]
    unfold balancedCircuitFin LayeredSemiUnboundedCircuit.reindex balancedCircuit
    simp only [Equiv.symm_apply_apply]
    cases BalancedGate.kind start bg with
    | leaf b => cases b <;> rfl
    | and inp => cases inp <;> rfl
    | or => rfl
  rw [hgt]
  cases bg with
  | leafTrue =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) .leafTrue
    simp [balancedGateInfo, hv, BalancedGate.kind, BalancedGate.layer]
  | andTrue =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) .andTrue
    have h0 := val_balancedGateEquivFin_cases (S := S) (R := R) .leafTrue
    simp [balancedGateInfo, hv, h0, BalancedGate.kind, BalancedGate.layer]
  | orP r u v =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.orP r u v)
    have hlt := fin2_lt u v
    have hdm := div_mod_prod (x := r.val) hlt
    have hmul : (r.val + 1) * (S * S) ≤ (R + 1) * (S * S) := Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_t (by omega), Nat.add_sub_cancel_left, hdm.1]
    rfl
  | orQ r u v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r u v x y)
    have hlt := fin4_lt u v x y
    have hdm := div_mod_prod (x := r.val) hlt
    have hmul : (r.val + 1) * ((S * S) * (S * S)) ≤ (R + 1) * ((S * S) * (S * S)) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega),
      Nat.add_sub_cancel_left, hdm.1]
    rfl
  | andPPlug r u v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andPPlug r u v x y)
    have hlt4 := fin4_lt u v x y
    have hdm := div_mod_prod (x := r.val) hlt4
    have hdm2 := div_mod_prod (x := u.val * S + v.val) (fin2_lt x y)
    have hmul : (r.val + 1) * ((S * S) * (S * S)) ≤ R * ((S * S) * (S * S)) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul
    have hc1 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r.castSucc u v x y)
    have hc2 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orP r.castSucc x y)
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
      ite_t (by omega), Nat.add_sub_cancel_left, hdm.1, hdm.2, hdm2.2]
    simp only [BalancedGate.kind, BalancedGate.layer, hc1, hc2, Fin.val_castSucc, Prod.mk.injEq,
      true_and]
    constructor <;> omega
  | andQComp r u v a b x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQComp r u v a b x y)
    have hlt6 := fin6_lt u v a b x y
    have hdm := div_mod_prod (x := r.val) hlt6
    have hdm2 := div_mod_prod
      (x := (u.val * S + v.val) * (S * S) + (a.val * S + b.val)) (fin2_lt x y)
    have hdm3 := div_mod_prod (x := u.val * S + v.val) (fin2_lt a b)
    have hmul : (r.val + 1) * (((S * S) * (S * S)) * (S * S)) ≤
        R * (((S * S) * (S * S)) * (S * S)) := Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul
    have hc1 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r.castSucc u v a b)
    have hc2 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r.castSucc a b x y)
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
      ite_f (by omega), ite_t (by omega), Nat.add_sub_cancel_left, hdm.1, hdm.2, hdm2.1, hdm2.2,
      hdm3.2]
    simp only [BalancedGate.kind, BalancedGate.layer, hc1, hc2, Fin.val_castSucc, Prod.mk.injEq,
      true_and]
    constructor <;> omega
  | andQLeft r u w v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQLeft r u w v x y)
    have hlt5 := fin5_lt u w v x y
    have hdm := div_mod_prod (x := r.val) hlt5
    have hdmY := div_mod_prod (x := (u.val * S + w.val) * (S * S) + (v.val * S + x.val)) y.isLt
    have hdmVX := div_mod_prod (x := u.val * S + w.val) (fin2_lt v x)
    have hdmW := div_mod_prod (x := u.val) w.isLt
    have hdmX := div_mod_prod (x := v.val) x.isLt
    have hmul : (r.val + 1) * (((S * S) * (S * S)) * S) ≤ R * (((S * S) * (S * S)) * S) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul
    have hc1 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orP r.castSucc u w)
    have hc2 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r.castSucc w v x y)
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
      ite_f (by omega), ite_f (by omega), ite_t (by omega), Nat.add_sub_cancel_left, hdm.1, hdm.2,
      hdmY.1, hdmY.2, hdmVX.1, hdmVX.2, hdmW.2, hdmX.1, hdmX.2]
    simp only [BalancedGate.kind, BalancedGate.layer, hc1, hc2, Fin.val_castSucc, Prod.mk.injEq,
      true_and]
    constructor <;> omega
  | andQRight r u w v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQRight r u w v x y)
    have hlt5 := fin5_lt u w v x y
    have hdm := div_mod_prod (x := r.val) hlt5
    have hdmY := div_mod_prod (x := (u.val * S + w.val) * (S * S) + (v.val * S + x.val)) y.isLt
    have hdmVX := div_mod_prod (x := u.val * S + w.val) (fin2_lt v x)
    have hdmW := div_mod_prod (x := u.val) w.isLt
    have hdmX := div_mod_prod (x := v.val) x.isLt
    have hmul : (r.val + 1) * (((S * S) * (S * S)) * S) ≤ R * (((S * S) * (S * S)) * S) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul
    have hc1 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r.castSucc u w x y)
    have hc2 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orP r.castSucc w v)
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
      ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega),
      Nat.add_sub_cancel_left, hdm.1, hdm.2, hdmY.1, hdmY.2, hdmVX.1, hdmVX.2, hdmW.2,
      hdmX.1, hdmX.2]
    simp only [BalancedGate.kind, BalancedGate.layer, hc1, hc2, Fin.val_castSucc, Prod.mk.injEq,
      true_and]
    constructor <;> omega
  | andAccept v =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andAccept v)
    have hvLt := v.isLt
    have hc1 := val_balancedGateEquivFin_cases (S := S) (R := R) (.orP (Fin.last R) start v)
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
      ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_t (by omega),
      Nat.add_sub_cancel_left]
    simp only [BalancedGate.kind, BalancedGate.layer, hc1, Fin.val_last, Prod.mk.injEq,
      true_and, and_true]
    omega
  | output =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) .output
    unfold balancedGateInfo; dsimp only
    rw [hv, ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega),
      ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega), ite_f (by omega)]
    rfl

private lemma balancedGate_bounds {S R : ℕ} (bg : BalancedGate (Fin S) R) :
    let S2 := S * S
    let S4 := S2 * S2
    let S5 := S4 * S
    let S6 := S4 * S2
    let o2 := 2
    let o3 := o2 + (R + 1) * S2
    let o4 := o3 + (R + 1) * S4
    let o5 := o4 + R * S4
    let o6 := o5 + R * S6
    let o7 := o6 + R * S5
    let o8 := o7 + R * S5
    let o9 := o8 + S
    match bg with
    | .leafTrue => (balancedGateEquivFin S R bg).val = 0
    | .andTrue => (balancedGateEquivFin S R bg).val = 1
    | .orP _ _ _ => o2 ≤ (balancedGateEquivFin S R bg).val ∧ (balancedGateEquivFin S R bg).val < o3
    | .orQ _ _ _ _ _ =>
        o3 ≤ (balancedGateEquivFin S R bg).val ∧ (balancedGateEquivFin S R bg).val < o4
    | .andPPlug _ _ _ _ _ =>
        o4 ≤ (balancedGateEquivFin S R bg).val ∧ (balancedGateEquivFin S R bg).val < o5
    | .andQComp _ _ _ _ _ _ _ =>
        o5 ≤ (balancedGateEquivFin S R bg).val ∧ (balancedGateEquivFin S R bg).val < o6
    | .andQLeft _ _ _ _ _ _ =>
        o6 ≤ (balancedGateEquivFin S R bg).val ∧ (balancedGateEquivFin S R bg).val < o7
    | .andQRight _ _ _ _ _ _ =>
        o7 ≤ (balancedGateEquivFin S R bg).val ∧ (balancedGateEquivFin S R bg).val < o8
    | .andAccept _ =>
        o8 ≤ (balancedGateEquivFin S R bg).val ∧ (balancedGateEquivFin S R bg).val < o9
    | .output => (balancedGateEquivFin S R bg).val = o9 := by
  cases bg with
  | leafTrue => exact val_balancedGateEquivFin_cases .leafTrue
  | andTrue => exact val_balancedGateEquivFin_cases .andTrue
  | orP r u v =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.orP r u v)
    rw [hv]; have := fin2_lt u v
    have hmul : (r.val + 1) * (S * S) ≤ (R + 1) * (S * S) := Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul; constructor <;> omega
  | orQ r u v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r u v x y)
    rw [hv]; have := fin4_lt u v x y
    have hmul : (r.val + 1) * ((S * S) * (S * S)) ≤ (R + 1) * ((S * S) * (S * S)) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul; constructor <;> omega
  | andPPlug r u v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andPPlug r u v x y)
    rw [hv]; have := fin4_lt u v x y
    have hmul : (r.val + 1) * ((S * S) * (S * S)) ≤ R * ((S * S) * (S * S)) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul; constructor <;> omega
  | andQComp r u v a b x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQComp r u v a b x y)
    rw [hv]; have := fin6_lt u v a b x y
    have hmul : (r.val + 1) * (((S * S) * (S * S)) * (S * S)) ≤
        R * (((S * S) * (S * S)) * (S * S)) := Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul; constructor <;> omega
  | andQLeft r u w v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQLeft r u w v x y)
    rw [hv]; have := fin5_lt u w v x y
    have hmul : (r.val + 1) * (((S * S) * (S * S)) * S) ≤ R * (((S * S) * (S * S)) * S) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul; constructor <;> omega
  | andQRight r u w v x y =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQRight r u w v x y)
    rw [hv]; have := fin5_lt u w v x y
    have hmul : (r.val + 1) * (((S * S) * (S * S)) * S) ≤ R * (((S * S) * (S * S)) * S) :=
      Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, one_mul] at hmul; constructor <;> omega
  | andAccept v =>
    have hv := val_balancedGateEquivFin_cases (S := S) (R := R) (.andAccept v)
    rw [hv]; have := v.isLt; constructor <;> omega
  | output => exact val_balancedGateEquivFin_cases .output

private abbrev OrClassifyProp {S R : ℕ} (accept : Fin S → Prop)
    (stay : Fin S → Fin S → Prop) (pushPop : Fin S → Fin S → Fin S → Fin S → Prop)
    (bg bc : BalancedGate (Fin S) R) : Prop :=
  let g := balancedGateEquivFin S R bg
  let c := balancedGateEquivFin S R bc
  let cl := balancedOrClassify S R g.val c.val
  let P := BalancedGate.orChild accept stay pushPop bg bc
  (cl = 0 → ¬ P) ∧
  (cl = 1 → P) ∧
  (cl = 2 →
    let d := g.val - 2
    ∃ hu : d / S < S, ∃ hv : d % S < S,
      (P ↔ d / S = d % S ∨ stay ⟨d / S, hu⟩ ⟨d % S, hv⟩)) ∧
  (cl = 3 →
    let d := g.val - (2 + (R + 1) * (S * S))
    let uv := d / (S * S)
    let xy := d % (S * S)
    ∃ hu : uv / S < S, ∃ hv : uv % S < S, ∃ hx : xy / S < S, ∃ hy : xy % S < S,
      (P ↔
        (uv / S = xy / S ∧ uv % S = xy % S) ∨
          pushPop ⟨uv / S, hu⟩ ⟨xy / S, hx⟩ ⟨xy % S, hy⟩ ⟨uv % S, hv⟩)) ∧
  (cl = 4 →
    let o8 := 2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
      R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
      R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S)
    ∃ hv : c.val - o8 < S, (P ↔ accept ⟨c.val - o8, hv⟩))

private lemma balancedOrClassify_orP_spec {S R : ℕ}
    (accept : Fin S → Prop) (stay : Fin S → Fin S → Prop)
    (pushPop : Fin S → Fin S → Fin S → Fin S → Prop)
    (r : Fin (R + 1)) (u v : Fin S) (bc : BalancedGate (Fin S) R) :
    OrClassifyProp accept stay pushPop (.orP r u v) bc := by
  dsimp only [OrClassifyProp]
  have hbg := balancedGate_bounds (S := S) (R := R) (.orP r u v)
  have hbc := balancedGate_bounds (S := S) (R := R) bc
  dsimp only at hbg
  have hvg := val_balancedGateEquivFin_cases (S := S) (R := R) (.orP r u v)
  have hlt2 := fin2_lt u v
  have hdm := div_mod_prod (x := r.val) hlt2
  rcases r with ⟨r, hr⟩
  cases r with
  | zero =>
    have hdmUV := div_mod_prod (x := u.val) v.isLt
    cases bc with
    | andTrue =>
      have hvc := val_balancedGateEquivFin_cases (S := S) (R := R) .andTrue
      have hcl2 : balancedOrClassify S R (balancedGateEquivFin S R (.orP ⟨0, hr⟩ u v)).val
          (balancedGateEquivFin S R .andTrue).val = 2 := by
        unfold balancedOrClassify; dsimp only
        rw [ite_t hbg, hvg, hvc, Nat.add_sub_cancel_left, hdm.1]
        simp
      rw [hcl2]
      refine ⟨(fun h => by cases h), (fun h => by cases h), fun _ => ?_,
        (fun h => by cases h), (fun h => by cases h)⟩
      simp only [hvg, zero_mul, zero_add, Nat.add_sub_cancel_left, hdmUV.1, hdmUV.2]
      refine ⟨u.isLt, v.isLt, ?_⟩
      simp only [BalancedGate.orChild, Fin.ext_iff]
    | _ =>
      dsimp only at hbc
      have hcl0 : ∀ cVal : ℕ, cVal ≠ 1 →
          balancedOrClassify S R (balancedGateEquivFin S R (.orP ⟨0, hr⟩ u v)).val cVal = 0 := by
        intro cVal hcNe
        unfold balancedOrClassify; dsimp only
        rw [ite_t hbg, hvg, Nat.add_sub_cancel_left, hdm.1]
        simp [hcNe]
      rw [hcl0 _ (by omega)]; simp [BalancedGate.orChild]
  | succ r =>
    have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
    cases bc with
    | andPPlug r' u' v' x' y' =>
      dsimp only at hbc
      have hvc := val_balancedGateEquivFin_cases (S := S) (R := R) (.andPPlug r' u' v' x' y')
      have hdmC := div_mod_prod (x := r'.val) (fin4_lt u' v' x' y')
      have hdmUV' := div_mod_prod (x := u'.val * S + v'.val) (fin2_lt x' y')
      have hcl : balancedOrClassify S R (balancedGateEquivFin S R (.orP ⟨r + 1, hr⟩ u v)).val
          (balancedGateEquivFin S R (.andPPlug r' u' v' x' y')).val =
          if r'.val = r ∧ u' = u ∧ v' = v then 1 else 0 := by
        unfold balancedOrClassify; dsimp only
        rw [ite_t hbg, ite_f (by rw [hvg, Nat.add_sub_cancel_left, hdm.1]; exact hne0),
          ite_t hbc, hvg, hvc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
          hdm.1, hdm.2, hdmC.1, hdmC.2, hdmUV'.1]
        have heq : (r'.val + 1 = r + 1 ∧ u'.val * S + v'.val = u.val * S + v.val) ↔
            (r'.val = r ∧ u' = u ∧ v' = v) := by
          constructor
          · rintro ⟨h1, h2⟩
            have hdu := div_mod_prod (x := u.val) v.isLt
            have hdu' := div_mod_prod (x := u'.val) v'.isLt
            refine ⟨by omega, Fin.ext ?_, Fin.ext ?_⟩
            · rw [← hdu'.1, ← hdu.1, h2]
            · rw [← hdu'.2, ← hdu.2, h2]
          · rintro ⟨h1, rfl, rfl⟩; exact ⟨by omega, rfl⟩
        simp only [heq]
      rw [hcl]; split_ifs with hp
      · exact ⟨(fun h => by cases h), fun _ => hp, (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨fun _ => hp, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
    | _ =>
      dsimp only at hbc
      have hcl0 : ∀ cVal : ℕ,
          ¬ (2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) ≤ cVal ∧
             cVal < 2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
               R * ((S * S) * (S * S))) →
          balancedOrClassify S R (balancedGateEquivFin S R (.orP ⟨r + 1, hr⟩ u v)).val cVal =
            0 := by
        intro cVal hnot45
        unfold balancedOrClassify; dsimp only
        rw [ite_t hbg, ite_f (by rw [hvg, Nat.add_sub_cancel_left, hdm.1]; exact hne0),
          ite_f hnot45]
      rw [hcl0 _ (by omega)]; simp [BalancedGate.orChild]

private lemma balancedOrClassify_orQ_spec {S R : ℕ}
    (accept : Fin S → Prop) (stay : Fin S → Fin S → Prop)
    (pushPop : Fin S → Fin S → Fin S → Fin S → Prop)
    (r : Fin (R + 1)) (u v x y : Fin S) (bc : BalancedGate (Fin S) R) :
    OrClassifyProp accept stay pushPop (.orQ r u v x y) bc := by
  dsimp only [OrClassifyProp]
  have hbg := balancedGate_bounds (S := S) (R := R) (.orQ r u v x y)
  have hbc := balancedGate_bounds (S := S) (R := R) bc
  dsimp only at hbg
  have hvg := val_balancedGateEquivFin_cases (S := S) (R := R) (.orQ r u v x y)
  have hdm := div_mod_prod (x := r.val) (fin4_lt u v x y)
  have hdmUVXY := div_mod_prod (x := u.val * S + v.val) (fin2_lt x y)
  have hdmUV := div_mod_prod (x := u.val) v.isLt
  have hdmXY := div_mod_prod (x := x.val) y.isLt
  have hnot23 : ¬ (2 ≤ (balancedGateEquivFin S R (.orQ r u v x y)).val ∧
      (balancedGateEquivFin S R (.orQ r u v x y)).val < 2 + (R + 1) * (S * S)) := by omega
  rcases r with ⟨r, hr⟩
  cases r with
  | zero =>
    cases bc with
    | andTrue =>
      have hvc := val_balancedGateEquivFin_cases (S := S) (R := R) .andTrue
      have hcl3 : balancedOrClassify S R (balancedGateEquivFin S R (.orQ ⟨0, hr⟩ u v x y)).val
          (balancedGateEquivFin S R .andTrue).val = 3 := by
        unfold balancedOrClassify; dsimp only
        rw [ite_f hnot23, ite_t hbg, hvg, hvc, Nat.add_sub_cancel_left, hdm.1]
        simp
      rw [hcl3]
      refine ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        fun _ => ?_, (fun h => by cases h)⟩
      simp only [hvg, zero_mul, zero_add, Nat.add_sub_cancel_left, hdmUVXY.1, hdmUVXY.2,
        hdmUV.1, hdmUV.2, hdmXY.1, hdmXY.2]
      refine ⟨u.isLt, v.isLt, x.isLt, y.isLt, ?_⟩
      simp only [BalancedGate.orChild, Fin.ext_iff]
    | _ =>
      dsimp only at hbc
      have hcl0 : ∀ cVal : ℕ, cVal ≠ 1 →
          balancedOrClassify S R (balancedGateEquivFin S R (.orQ ⟨0, hr⟩ u v x y)).val cVal =
            0 := by
        intro cVal hne1
        unfold balancedOrClassify; dsimp only
        rw [ite_f hnot23, ite_t hbg, hvg, Nat.add_sub_cancel_left, hdm.1]
        simp [hne1]
      rw [hcl0 _ (by omega)]; simp [BalancedGate.orChild]
  | succ r =>
    have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
    cases bc with
    | andQComp r' u' v' a' b' x' y' =>
      dsimp only at hbc
      have hvc := val_balancedGateEquivFin_cases (S := S) (R := R)
        (.andQComp r' u' v' a' b' x' y')
      have hdmC := div_mod_prod (x := r'.val) (fin6_lt u' v' a' b' x' y')
      have hdmC1 := div_mod_prod
        (x := (u'.val * S + v'.val) * (S * S) + (a'.val * S + b'.val)) (fin2_lt x' y')
      have hdmC2 := div_mod_prod (x := u'.val * S + v'.val) (fin2_lt a' b')
      have hcl : balancedOrClassify S R
          (balancedGateEquivFin S R (.orQ ⟨r + 1, hr⟩ u v x y)).val
          (balancedGateEquivFin S R (.andQComp r' u' v' a' b' x' y')).val =
          if r'.val = r ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y then 1 else 0 := by
        unfold balancedOrClassify; dsimp only
        rw [ite_f hnot23, ite_t hbg,
          ite_f (by rw [hvg, Nat.add_sub_cancel_left, hdm.1]; exact hne0),
          ite_t hbc, hvg, hvc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
          hdm.1, hdm.2, hdmUVXY.1, hdmUVXY.2, hdmC.1, hdmC.2, hdmC1.1, hdmC1.2, hdmC2.1]
        have heq : (r'.val + 1 = r + 1 ∧ u'.val * S + v'.val = u.val * S + v.val ∧
            x'.val * S + y'.val = x.val * S + y.val) ↔
            (r'.val = r ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y) := by
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hdu' := div_mod_prod (x := u'.val) v'.isLt
            have hdx' := div_mod_prod (x := x'.val) y'.isLt
            refine ⟨by omega, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
            · rw [← hdu'.1, ← hdmUV.1, h2]
            · rw [← hdu'.2, ← hdmUV.2, h2]
            · rw [← hdx'.1, ← hdmXY.1, h3]
            · rw [← hdx'.2, ← hdmXY.2, h3]
          · rintro ⟨h1, rfl, rfl, rfl, rfl⟩; exact ⟨by omega, rfl, rfl⟩
        simp only [heq]
      rw [hcl]; split_ifs with hp
      · exact ⟨(fun h => by cases h), fun _ => hp, (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨fun _ => hp, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
    | andQLeft r' u' w' v' x' y' =>
      dsimp only at hbc
      have hvc := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQLeft r' u' w' v' x' y')
      have hdmC := div_mod_prod (x := r'.val) (fin5_lt u' w' v' x' y')
      have hdmY' := div_mod_prod (x := (u'.val * S + w'.val) * (S * S) + (v'.val * S + x'.val))
        y'.isLt
      have hdmVX' := div_mod_prod (x := u'.val * S + w'.val) (fin2_lt v' x')
      have hdmU' := div_mod_prod (x := u'.val) w'.isLt
      have hdmX' := div_mod_prod (x := v'.val) x'.isLt
      have hnot56 : ¬ (2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
          R * ((S * S) * (S * S)) ≤
          (balancedGateEquivFin S R (.andQLeft r' u' w' v' x' y')).val ∧
          (balancedGateEquivFin S R (.andQLeft r' u' w' v' x' y')).val <
            2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
              R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S))) := by omega
      have hcl : balancedOrClassify S R
          (balancedGateEquivFin S R (.orQ ⟨r + 1, hr⟩ u v x y)).val
          (balancedGateEquivFin S R (.andQLeft r' u' w' v' x' y')).val =
          if r'.val = r ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y then 1 else 0 := by
        unfold balancedOrClassify; dsimp only
        rw [ite_f hnot23, ite_t hbg,
          ite_f (by rw [hvg, Nat.add_sub_cancel_left, hdm.1]; exact hne0),
          ite_f hnot56, ite_t hbc, hvg, hvc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
          hdm.1, hdm.2, hdmUVXY.1, hdmUVXY.2, hdmUV.1, hdmUV.2, hdmXY.1, hdmXY.2,
          hdmC.1, hdmC.2, hdmY'.1, hdmY'.2, hdmVX'.1, hdmVX'.2, hdmU'.1, hdmX'.1, hdmX'.2]
        have heq : (r'.val + 1 = r + 1 ∧ u'.val = u.val ∧ v'.val = v.val ∧
            x'.val = x.val ∧ y'.val = y.val) ↔
            (r'.val = r ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y) := by
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩
            exact ⟨by omega, Fin.ext h2, Fin.ext h3, Fin.ext h4, Fin.ext h5⟩
          · rintro ⟨h1, rfl, rfl, rfl, rfl⟩; exact ⟨by omega, rfl, rfl, rfl, rfl⟩
        simp only [heq]
      rw [hcl]; split_ifs with hp
      · exact ⟨(fun h => by cases h), fun _ => hp, (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨fun _ => hp, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
    | andQRight r' u' w' v' x' y' =>
      dsimp only at hbc
      have hvc := val_balancedGateEquivFin_cases (S := S) (R := R) (.andQRight r' u' w' v' x' y')
      have hdmC := div_mod_prod (x := r'.val) (fin5_lt u' w' v' x' y')
      have hdmY' := div_mod_prod (x := (u'.val * S + w'.val) * (S * S) + (v'.val * S + x'.val))
        y'.isLt
      have hdmVX' := div_mod_prod (x := u'.val * S + w'.val) (fin2_lt v' x')
      have hdmU' := div_mod_prod (x := u'.val) w'.isLt
      have hdmX' := div_mod_prod (x := v'.val) x'.isLt
      have hnot56 : ¬ (2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
          R * ((S * S) * (S * S)) ≤
          (balancedGateEquivFin S R (.andQRight r' u' w' v' x' y')).val ∧
          (balancedGateEquivFin S R (.andQRight r' u' w' v' x' y')).val <
            2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
              R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S))) := by omega
      have hnot67 : ¬ (2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
          R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) ≤
          (balancedGateEquivFin S R (.andQRight r' u' w' v' x' y')).val ∧
          (balancedGateEquivFin S R (.andQRight r' u' w' v' x' y')).val <
            2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
              R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
              R * (((S * S) * (S * S)) * S)) := by omega
      have hcl : balancedOrClassify S R
          (balancedGateEquivFin S R (.orQ ⟨r + 1, hr⟩ u v x y)).val
          (balancedGateEquivFin S R (.andQRight r' u' w' v' x' y')).val =
          if r'.val = r ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y then 1 else 0 := by
        unfold balancedOrClassify; dsimp only
        rw [ite_f hnot23, ite_t hbg,
          ite_f (by rw [hvg, Nat.add_sub_cancel_left, hdm.1]; exact hne0),
          ite_f hnot56, ite_f hnot67, ite_t hbc, hvg, hvc,
          Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
          hdm.1, hdm.2, hdmUVXY.1, hdmUVXY.2, hdmUV.1, hdmUV.2, hdmXY.1, hdmXY.2,
          hdmC.1, hdmC.2, hdmY'.1, hdmY'.2, hdmVX'.1, hdmVX'.2, hdmU'.1, hdmX'.1, hdmX'.2]
        have heq : (r'.val + 1 = r + 1 ∧ u'.val = u.val ∧ v'.val = v.val ∧
            x'.val = x.val ∧ y'.val = y.val) ↔
            (r'.val = r ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y) := by
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩
            exact ⟨by omega, Fin.ext h2, Fin.ext h3, Fin.ext h4, Fin.ext h5⟩
          · rintro ⟨h1, rfl, rfl, rfl, rfl⟩; exact ⟨by omega, rfl, rfl, rfl, rfl⟩
        simp only [heq]
      rw [hcl]; split_ifs with hp
      · exact ⟨(fun h => by cases h), fun _ => hp, (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨fun _ => hp, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
    | _ =>
      dsimp only at hbc
      have hcl0 : ∀ cVal : ℕ,
          (cVal < 2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
              R * ((S * S) * (S * S)) ∨
            2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
              R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
              R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) ≤ cVal) →
          balancedOrClassify S R
            (balancedGateEquivFin S R (.orQ ⟨r + 1, hr⟩ u v x y)).val cVal = 0 := by
        intro cVal hcOut
        unfold balancedOrClassify; dsimp only
        rw [ite_f hnot23, ite_t hbg,
          ite_f (by rw [hvg, Nat.add_sub_cancel_left, hdm.1]; exact hne0),
          ite_f (by omega), ite_f (by omega), ite_f (by omega)]
      rw [hcl0 _ (by omega)]; simp [BalancedGate.orChild]

private lemma balancedOrClassify_output_spec {S R : ℕ}
    (accept : Fin S → Prop) (stay : Fin S → Fin S → Prop)
    (pushPop : Fin S → Fin S → Fin S → Fin S → Prop)
    (bc : BalancedGate (Fin S) R) :
    OrClassifyProp accept stay pushPop .output bc := by
  dsimp only [OrClassifyProp]
  have hbg := balancedGate_bounds (S := S) (R := R) .output
  have hbc := balancedGate_bounds (S := S) (R := R) bc
  dsimp only at hbg
  cases bc with
  | andAccept v =>
    dsimp only at hbc
    have hvc := val_balancedGateEquivFin_cases (S := S) (R := R) (.andAccept v)
    have hcl4 : balancedOrClassify S R (balancedGateEquivFin S R .output).val
        (balancedGateEquivFin S R (.andAccept v)).val = 4 := by
      unfold balancedOrClassify; dsimp only
      rw [ite_f (by omega), ite_f (by omega), ite_t (by omega)]
    rw [hcl4]
    refine ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), fun _ => ?_⟩
    simp only [hvc, Nat.add_sub_cancel_left]
    exact ⟨v.isLt, Iff.rfl⟩
  | _ =>
    dsimp only at hbc
    have hcl0 : ∀ cVal : ℕ,
        ¬ (2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
            R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
            R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) ≤ cVal ∧
          cVal < 2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
            R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
            R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) + S) →
        balancedOrClassify S R (balancedGateEquivFin S R .output).val cVal = 0 := by
      intro cVal hcOut
      unfold balancedOrClassify; dsimp only
      rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
    rw [hcl0 _ (by omega)]; simp [BalancedGate.orChild]

theorem balancedOrClassify_spec {S R : ℕ} (start : Fin S)
    (accept : Fin S → Prop) (stay : Fin S → Fin S → Prop)
    (pushPop : Fin S → Fin S → Fin S → Fin S → Prop)
    (g c : Fin (balancedGateCount S R)) :
    let cl := balancedOrClassify S R g.val c.val
    let C := balancedCircuitFin start accept stay pushPop R
    (cl = 0 → ¬ C.orChild g c) ∧
    (cl = 1 → C.orChild g c) ∧
    (cl = 2 →
      let d := g.val - 2
      ∃ hu : d / S < S, ∃ hv : d % S < S,
        (C.orChild g c ↔ d / S = d % S ∨ stay ⟨d / S, hu⟩ ⟨d % S, hv⟩)) ∧
    (cl = 3 →
      let d := g.val - (2 + (R + 1) * (S * S))
      let uv := d / (S * S)
      let xy := d % (S * S)
      ∃ hu : uv / S < S, ∃ hv : uv % S < S, ∃ hx : xy / S < S, ∃ hy : xy % S < S,
        (C.orChild g c ↔
          (uv / S = xy / S ∧ uv % S = xy % S) ∨
            pushPop ⟨uv / S, hu⟩ ⟨xy / S, hx⟩ ⟨xy % S, hy⟩ ⟨uv % S, hv⟩)) ∧
    (cl = 4 →
      let o8 := 2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
        R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
        R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S)
      ∃ hv : c.val - o8 < S, (C.orChild g c ↔ accept ⟨c.val - o8, hv⟩)) := by
  intro cl C
  obtain ⟨bg, rfl⟩ := (balancedGateEquivFin S R).surjective g
  obtain ⟨bc, rfl⟩ := (balancedGateEquivFin S R).surjective c
  have horEq : C.orChild (balancedGateEquivFin S R bg) (balancedGateEquivFin S R bc) ↔
      BalancedGate.orChild accept stay pushPop bg bc := by
    simp only [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit,
      Equiv.symm_apply_apply]
  have hbg := balancedGate_bounds (S := S) (R := R) bg
  have hclZero : ∀ gVal : ℕ,
      (gVal < 2 ∨
        (2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) ≤ gVal ∧
         gVal < 2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
           R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
           R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) + S)) →
      balancedOrClassify S R gVal (balancedGateEquivFin S R bc).val = 0 := by
    intro gVal hgVal
    unfold balancedOrClassify; dsimp only
    rw [ite_f (by omega), ite_f (by omega), ite_f (by omega)]
  rw [horEq]
  cases bg with
  | orP r u v => exact balancedOrClassify_orP_spec accept stay pushPop r u v bc
  | orQ r u v x y => exact balancedOrClassify_orQ_spec accept stay pushPop r u v x y bc
  | output => exact balancedOrClassify_output_spec accept stay pushPop bc
  | leafTrue | andTrue | andPPlug _ _ _ _ _ | andQComp _ _ _ _ _ _ _
  | andQLeft _ _ _ _ _ _ | andQRight _ _ _ _ _ _ | andAccept _ =>
    dsimp only at hbg; dsimp only [cl]
    rw [hclZero _ (by omega)]; simp [BalancedGate.orChild]

theorem balancedGateInfo_ptls :
    PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => balancedGateInfo p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encPair encNat (encPair encNat (encPair encNat encNat))) := by
  let encIn := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hS : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst
  have hR : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.fst
  have hSt : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  have hG : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd
  let c (n : ℕ) : PolyTimeLinSpace (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => n) encIn encNat := .const n
  have hS2 := hS.natMul hS
  have hS4 := hS2.natMul hS2
  have hS5 := hS4.natMul hS
  have hS6 := hS4.natMul hS2
  have ho2 := c 2
  have ho3 := ho2.natAdd (hR.natSucc.natMul hS2)
  have ho4 := ho3.natAdd (hR.natSucc.natMul hS4)
  have ho5 := ho4.natAdd (hR.natMul hS4)
  have ho6 := ho5.natAdd (hR.natMul hS6)
  have ho7 := ho6.natAdd (hR.natMul hS5)
  have ho8 := ho7.natAdd (hR.natMul hS5)
  have ho9 := ho8.natAdd hS
  let mk4 {fa fb fc1 fc2 : (ℕ × ℕ) × ℕ × ℕ → ℕ}
      (a : PolyTimeLinSpace fa encIn encNat) (b : PolyTimeLinSpace fb encIn encNat)
      (c1 : PolyTimeLinSpace fc1 encIn encNat) (c2 : PolyTimeLinSpace fc2 encIn encNat) :=
    a.prod (b.prod (c1.prod c2))
  have b0 := mk4 (c 0) (c 1) (c 0) (c 0)
  have b1 := mk4 (c 1) (c 2) (c 0) (c 0)
  have r2 := (hG.natSub ho2).natDiv hS2
  have b2 := mk4 (((c 2).natMul r2).natAdd (c 2)) (c 4) (c 0) (c 0)
  have r3 := (hG.natSub ho3).natDiv hS4
  have b3 := mk4 (((c 2).natMul r3).natAdd (c 2)) (c 4) (c 0) (c 0)
  have d4 := hG.natSub ho4; have r4 := d4.natDiv hS4; have rem4 := d4.natMod hS4
  have b4 := mk4 (((c 2).natMul r4).natAdd (c 3)) (c 3)
    ((ho3.natAdd (r4.natMul hS4)).natAdd rem4)
    ((ho2.natAdd (r4.natMul hS2)).natAdd (rem4.natMod hS2))
  have d5 := hG.natSub ho5; have r5 := d5.natDiv hS6; have rem5 := d5.natMod hS6
  have uvab5 := rem5.natDiv hS2
  have b5 := mk4 (((c 2).natMul r5).natAdd (c 3)) (c 3)
    ((ho3.natAdd (r5.natMul hS4)).natAdd uvab5)
    ((ho3.natAdd (r5.natMul hS4)).natAdd
      (((uvab5.natMod hS2).natMul hS2).natAdd (rem5.natMod hS2)))
  have d6 := hG.natSub ho6; have r6 := d6.natDiv hS5; have rem6 := d6.natMod hS5
  have uwvx6 := rem6.natDiv hS; have y6 := rem6.natMod hS
  have uw6 := uwvx6.natDiv hS2; have vx6 := uwvx6.natMod hS2
  have w6 := uw6.natMod hS; have v6 := vx6.natDiv hS; have x6 := vx6.natMod hS
  have b6 := mk4 (((c 2).natMul r6).natAdd (c 3)) (c 3)
    ((ho2.natAdd (r6.natMul hS2)).natAdd uw6)
    ((ho3.natAdd (r6.natMul hS4)).natAdd
      ((((w6.natMul hS).natAdd v6).natMul hS2).natAdd ((x6.natMul hS).natAdd y6)))
  have d7 := hG.natSub ho7; have r7 := d7.natDiv hS5; have rem7 := d7.natMod hS5
  have uwvx7 := rem7.natDiv hS; have y7 := rem7.natMod hS
  have uw7 := uwvx7.natDiv hS2; have vx7 := uwvx7.natMod hS2
  have w7 := uw7.natMod hS; have v7 := vx7.natDiv hS; have x7 := vx7.natMod hS
  have b7 := mk4 (((c 2).natMul r7).natAdd (c 3)) (c 3)
    ((ho3.natAdd (r7.natMul hS4)).natAdd ((uw7.natMul hS2).natAdd ((x7.natMul hS).natAdd y7)))
    ((ho2.natAdd (r7.natMul hS2)).natAdd ((w7.natMul hS).natAdd v7))
  have v8 := hG.natSub ho8
  have b8 := mk4 (((c 2).natMul hR).natAdd (c 3)) (c 2)
    ((ho2.natAdd (hR.natMul hS2)).natAdd ((hSt.natMul hS).natAdd v8)) (c 0)
  have b9 := mk4 (((c 2).natMul hR).natAdd (c 4)) (c 4) (c 0) (c 0)
  exact (PolyTimeLinSpace.iteDecide (hG.eq (c 0)) b0
    (PolyTimeLinSpace.iteDecide (hG.eq (c 1)) b1
      (PolyTimeLinSpace.iteDecide (hG.natLt ho3) b2
        (PolyTimeLinSpace.iteDecide (hG.natLt ho4) b3
          (PolyTimeLinSpace.iteDecide (hG.natLt ho5) b4
            (PolyTimeLinSpace.iteDecide (hG.natLt ho6) b5
              (PolyTimeLinSpace.iteDecide (hG.natLt ho7) b6
                (PolyTimeLinSpace.iteDecide (hG.natLt ho8) b7
                  (PolyTimeLinSpace.iteDecide (hG.natLt ho9) b8 b9))))))))).of_fun_eq fun _ => rfl

theorem balancedOrClassify_ptls :
    PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => balancedOrClassify p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat := by
  let encIn := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hS : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst
  have hR : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.fst
  have hG : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  have hC : PolyTimeLinSpace (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd
  let c (n : ℕ) : PolyTimeLinSpace (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => n) encIn encNat := .const n
  have hS2 := hS.natMul hS; have hS4 := hS2.natMul hS2
  have hS5 := hS4.natMul hS; have hS6 := hS4.natMul hS2
  have ho2 := c 2; have ho3 := ho2.natAdd (hR.natSucc.natMul hS2)
  have ho4 := ho3.natAdd (hR.natSucc.natMul hS4); have ho5 := ho4.natAdd (hR.natMul hS4)
  have ho6 := ho5.natAdd (hR.natMul hS6); have ho7 := ho6.natAdd (hR.natMul hS5)
  have ho8 := ho7.natAdd (hR.natMul hS5); have ho9 := ho8.natAdd hS
  let inRange {fx flo fhi : (ℕ × ℕ) × ℕ × ℕ → ℕ} (x : PolyTimeLinSpace fx encIn encNat)
      (lo : PolyTimeLinSpace flo encIn encNat) (hi : PolyTimeLinSpace fhi encIn encNat) :
      PolyTimeLinSpace (fun p => decide (flo p ≤ fx p ∧ fx p < fhi p)) encIn encBool :=
    ((lo.natLe x).boolAnd (x.natLt hi)).of_fun_eq fun _ => Bool.eq_iff_iff.mpr (by simp)
  have dG1 := hG.natSub ho2; have r1 := dG1.natDiv hS2; have uv1 := dG1.natMod hS2
  have dC4 := hC.natSub ho4
  let hc4 : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ × ℕ =>
      let S := p.1.1; let R := p.1.2; let g := p.2.1; let c := p.2.2
      let S2 := S * S; let S4 := S2 * S2
      let o4 := 2 + (R + 1) * S2 + (R + 1) * S4
      decide ((c - o4) / S4 + 1 = (g - 2) / S2 ∧ ((c - o4) % S4) / S2 = (g - 2) % S2))
      encIn encBool :=
    (((dC4.natDiv hS4).natSucc.eq r1).boolAnd (((dC4.natMod hS4).natDiv hS2).eq uv1)).of_fun_eq
      fun _ => Bool.eq_iff_iff.mpr (by simp)
  have hBr1 := PolyTimeLinSpace.iteDecide (r1.eq (c 0))
    (PolyTimeLinSpace.iteDecide (hC.eq (c 1)) (c 2) (c 0))
    (PolyTimeLinSpace.iteDecide (inRange hC ho4 ho5)
      (PolyTimeLinSpace.iteDecide hc4 (c 1) (c 0))
      (c 0))
  have dG2 := hG.natSub ho3; have r2 := dG2.natDiv hS4; have remG2 := dG2.natMod hS4
  have uv2 := remG2.natDiv hS2; have xy2 := remG2.natMod hS2
  have u2 := uv2.natDiv hS; have v2 := uv2.natMod hS
  have x2 := xy2.natDiv hS; have y2 := xy2.natMod hS
  have dC5 := hC.natSub ho5; have remC5 := dC5.natMod hS6
  let hc5 : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ × ℕ =>
      let S := p.1.1; let R := p.1.2; let g := p.2.1; let c := p.2.2
      let S2 := S * S; let S4 := S2 * S2; let S6 := S4 * S2
      let o3 := 2 + (R + 1) * S2; let o5 := o3 + (R + 1) * S4 + R * S4
      let remG := (g - o3) % S4; let remC := (c - o5) % S6
      decide ((c - o5) / S6 + 1 = (g - o3) / S4 ∧
        (remC / S2) / S2 = remG / S2 ∧ remC % S2 = remG % S2)) encIn encBool :=
    (((dC5.natDiv hS6).natSucc.eq r2).boolAnd
      ((((remC5.natDiv hS2).natDiv hS2).eq uv2).boolAnd ((remC5.natMod hS2).eq xy2))).of_fun_eq
      fun _ => Bool.eq_iff_iff.mpr (by simp)
  let mk5Check {fho : (ℕ × ℕ) × ℕ × ℕ → ℕ} (ho : PolyTimeLinSpace fho encIn encNat) :
      PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ × ℕ =>
        let S := p.1.1; let R := p.1.2; let g := p.2.1; let c := p.2.2
        let S2 := S * S; let S4 := S2 * S2; let S5 := S4 * S
        let o3 := 2 + (R + 1) * S2
        let remG := (g - o3) % S4; let uv := remG / S2; let xy := remG % S2
        let dC := c - fho p; let remC := dC % S5; let uwvx := remC / S; let vx := uwvx % S2
        decide (dC / S5 + 1 = (g - o3) / S4 ∧ (uwvx / S2) / S = uv / S ∧
          vx / S = uv % S ∧ vx % S = xy / S ∧ remC % S = xy % S)) encIn encBool :=
    let dC := hC.natSub ho; let remC := dC.natMod hS5
    let uwvx := remC.natDiv hS; let vx := uwvx.natMod hS2
    (((dC.natDiv hS5).natSucc.eq r2).boolAnd
      ((((uwvx.natDiv hS2).natDiv hS).eq u2).boolAnd
        (((vx.natDiv hS).eq v2).boolAnd
          (((vx.natMod hS).eq x2).boolAnd ((remC.natMod hS).eq y2))))).of_fun_eq
      fun _ => Bool.eq_iff_iff.mpr (by simp)
  have hBr2 := PolyTimeLinSpace.iteDecide (r2.eq (c 0))
    (PolyTimeLinSpace.iteDecide (hC.eq (c 1)) (c 3) (c 0))
    (PolyTimeLinSpace.iteDecide (inRange hC ho5 ho6)
      (PolyTimeLinSpace.iteDecide hc5 (c 1) (c 0))
      (PolyTimeLinSpace.iteDecide (inRange hC ho6 ho7)
        (PolyTimeLinSpace.iteDecide (mk5Check ho6) (c 1) (c 0))
        (PolyTimeLinSpace.iteDecide (inRange hC ho7 ho8)
          (PolyTimeLinSpace.iteDecide (mk5Check ho7) (c 1) (c 0)) (c 0))))
  let hcOut : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ × ℕ =>
      let S := p.1.1; let R := p.1.2; let g := p.2.1; let c := p.2.2
      let S2 := S * S; let S4 := S2 * S2; let S5 := S4 * S; let S6 := S4 * S2
      let o8 := 2 + (R + 1) * S2 + (R + 1) * S4 + R * S4 + R * S6 + R * S5 + R * S5
      decide (g = o8 + S ∧ o8 ≤ c ∧ c < o8 + S)) encIn encBool :=
    ((hG.eq ho9).boolAnd (inRange hC ho8 ho9)).of_fun_eq fun _ =>
      Bool.eq_iff_iff.mpr (by simp)
  exact (PolyTimeLinSpace.iteDecide (inRange hG ho2 ho3) hBr1
    (PolyTimeLinSpace.iteDecide (inRange hG ho3 ho4) hBr2
      (PolyTimeLinSpace.iteDecide hcOut (c 4) (c 0)))).of_fun_eq fun _ => rfl

end BalancedGateArith

end Papers.arxiv_2512_09374
