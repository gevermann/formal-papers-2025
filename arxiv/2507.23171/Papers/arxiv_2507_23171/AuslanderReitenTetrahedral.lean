module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.McKayQuiver
public import Papers.arxiv_2507_23171.McKayProductExamples
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsTetrahedral

/-!
# Auslander–Reiten Comparisons for the Twisted Tetrahedral Family (`\S 7.4`)

Formalizes Lemma 7.8 (`lem:cong`) and Proposition 7.9 (`eq:AR.MQ.Tm`) of Section 7 (`sec:AR`) of
José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of small finite subgroups of
$GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms:

* **Lemma 7.8 (`lem:cong`)**: `lem_cong` proving $m(m - 1)/2 \equiv m \pmod{3m}$ when
  $m = 3r$ with $r$ odd.
* **Proposition 7.9 (`eq:AR.MQ.Tm`, Twisted tetrahedral family)**: `ARTetraVertex`, explicit
  quiver isomorphism `tetraShift_equiv_arTetra` identifying `TetraShiftVertex k l` (`2 ≤ k`,
  `Odd l`, `Coprime l 3`) with `ARTetraVertex (3^(k-1) * l)`, and composition
  `smallTetrahedralTwisted_equiv_arTetra` on `u2NatRep`.
-/

public section

namespace Papers.arxiv_2507_23171

private def qEquivTrans'' {A B C : Type*} [Quiver A] [Quiver B] [Quiver C]
    (e₁ : Quiver.Equiv A B) (e₂ : Quiver.Equiv B C) : Quiver.Equiv A C where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv {a b} := e₁.homEquiv.trans (e₂.homEquiv (a := e₁.objEquiv a) (b := e₁.objEquiv b))

private def finEquivFin'' {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    Fin (if P then 1 else 0) ≃ Fin (if Q then 1 else 0) :=
  finCongr (by by_cases hp : P <;> simp [hp, h.mp, mt h.mpr])

private def zmodRingEquivOfEq'' {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b :=
  h ▸ RingEquiv.refl (ZMod a)

private lemma zmodRingEquivOfEq_val'' {a b : ℕ} (h : a = b) (q : ZMod a) :
    (zmodRingEquivOfEq'' h q).val = q.val := by
  subst h; rfl

private lemma zmod_cast_val_mod_eq'' {a b : ℕ} [NeZero b] (hab : a ∣ b) (x : ZMod b) :
    (ZMod.cast x : ZMod a).val = x.val % a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast hab, ZMod.val_natCast]

/-! ### Section 7.4: Lemma 7.8 (`lem:cong`) and Proposition 7.9 (`eq:AR.MQ.Tm`) -/

section Lemma78Prop79

/-- **Lemma 7.8 (`lem:cong`)**: if `r` is odd and `m = 3 * r`, then
`m * (m - 1) / 2 ≡ m [MOD 3 * m]`. -/
theorem lem_cong (r : ℕ) (hr : Odd r) :
    let m := 3 * r
    m * (m - 1) / 2 ≡ m [MOD 3 * m] := by
  obtain ⟨s, rfl⟩ := hr
  intro m
  have h1 : 3 * (2 * s + 1) - 1 = 6 * s + 2 := by omega
  have hmul : (3 * (2 * s + 1)) * (3 * (2 * s + 1) - 1) =
      2 * (s * (3 * (3 * (2 * s + 1))) + 3 * (2 * s + 1)) := by
    rw [h1]; ring
  have hdiv : m * (m - 1) / 2 = s * (3 * m) + m := by
    dsimp [m]; rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hdiv, Nat.ModEq, Nat.mul_add_mod_self_right]

/-- Auslander–Reiten quiver vertices `{(u, i) | 0 ≤ i < m}`, `{(v, i) | 0 ≤ i < 3m}`, and
`{(w, i) | 0 ≤ i < 3m}` for `\mathbb{T}_m` with `gcd(m, 6) = 3` (`\eqref{eq:AR.MQ.Tm}`). -/
inductive ARTetraVertex (m : ℕ) : Type
  /-- Branch vertex `(u, i)` (`i ∈ ZMod m`). -/
  | u (i : ZMod m)
  /-- Central vertex `(v, i)` (`i ∈ ZMod (3 * m)`). -/
  | v (i : ZMod (3 * m))
  /-- Leaf vertex `(w, i)` (`i ∈ ZMod (3 * m)`). -/
  | w (i : ZMod (3 * m))
  deriving DecidableEq

/-- Explicit adjacency predicate of `\eqref{eq:AR.MQ.Tm}` matching Auslander–Reiten
Proposition 7(g). -/
@[expose] def arTetraAdj (m : ℕ) (x y : ARTetraVertex m) : Prop :=
  match x with
  | .w i => y = .v i
  | .v i => y = .w (i - 1) ∨ y = .u (ZMod.cast i)
  | .u i =>
    y = .v ((i.val : ZMod (3 * m)) - 1) ∨
    y = .v ((m : ZMod (3 * m)) + (i.val : ZMod (3 * m)) - 1) ∨
    y = .v ((2 * m : ZMod (3 * m)) + (i.val : ZMod (3 * m)) - 1)

instance instDecidableARTetraAdj (m : ℕ) (x y : ARTetraVertex m) :
    Decidable (arTetraAdj m x y) := by
  cases x <;> simp only [arTetraAdj] <;> infer_instance

/-- Directed Auslander–Reiten quiver structure on `ARTetraVertex m`. -/
instance instQuiverARTetraVertex (m : ℕ) : Quiver.{0} (ARTetraVertex m) where
  Hom x y := Fin (if arTetraAdj m x y then 1 else 0)

theorem arTetraAdj_u_v_iff {m : ℕ} (hm : 0 < m) (i : ZMod m) (j : ZMod (3 * m)) :
    arTetraAdj m (.u i) (.v j) ↔ (ZMod.cast (j + 1) : ZMod m) = i := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (3 * m) := ⟨by omega⟩
  have hdvd : m ∣ 3 * m := ⟨3, by ring⟩
  simp only [arTetraAdj, ARTetraVertex.v.injEq]
  constructor
  · rintro (rfl | rfl | rfl)
    · simp only [sub_add_cancel, ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
    · simp only [sub_add_cancel, ZMod.cast_add hdvd, ZMod.cast_natCast hdvd,
        ZMod.natCast_self, ZMod.natCast_zmod_val, zero_add]
    · simp only [sub_add_cancel, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_natCast hdvd,
        ZMod.natCast_self, ZMod.natCast_zmod_val, mul_zero, zero_add]
  · intro hj
    have hval : (j + 1).val % m = i.val := by
      have hv := congrArg ZMod.val hj
      rwa [zmod_cast_val_mod_eq'' hdvd] at hv
    have hj_lt : (j + 1).val < 3 * m := ZMod.val_lt _
    let a := (j + 1).val / m
    have ha_lt : a < 3 := Nat.div_lt_of_lt_mul (by omega : (j + 1).val < m * 3)
    have hdecomp : (j + 1).val = a * m + i.val := by
      have hdm := Nat.div_add_mod (j + 1).val m
      rw [hval, mul_comm] at hdm; exact hdm.symm
    have hj_eq : j = ((a * m + i.val : ℕ) : ZMod (3 * m)) - 1 := by
      rw [eq_sub_iff_add_eq, ← hdecomp, ZMod.natCast_zmod_val]
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by
      match a, ha_lt with
      | 0, _ => exact .inl rfl
      | 1, _ => exact .inr (.inl rfl)
      | 2, _ => exact .inr (.inr rfl)
    rcases ha_cases with ha0 | ha1 | ha2
    · left; rw [hj_eq, ha0, zero_mul, zero_add]
    · right; left; rw [hj_eq, ha1, one_mul, Nat.cast_add, add_sub_assoc]
    · right; right; rw [hj_eq, ha2]; push_cast; ring

/-- **Proposition 7.9 (`eq:AR.MQ.Tm`)**: for `2 ≤ k` and `Odd l`, let `m = 3 ^ (k - 1) * l` (so
`3 ^ k * l = 3 * m`); then `TetraShiftVertex k l` is isomorphic to `ARTetraVertex m` via
`\tilde{\alpha}_q ↦ (w, (3m-1)/2 * q)`, `\tilde{\varrho}_q ↦ (v, (3m-1)/2 * q + (3m+1)/2)`,
`\tilde{\varsigma}_q ↦ (u, (m-1)/2 * q + 1)`. -/
noncomputable def tetraShift_equiv_arTetra (k l : ℕ) (hk : 2 ≤ k) (hodd : Odd l) :
    Quiver.Equiv (TetraShiftVertex k l) (ARTetraVertex (3 ^ (k - 1) * l)) :=
  let m := 3 ^ (k - 1) * l
  have hm_pos : 0 < m := mul_pos (pow_pos (by decide) _) hodd.pos
  have hm_odd : Odd m := (Odd.pow (by decide : Odd 3)).mul hodd
  have h3m_odd : Odd (3 * m) := (by decide : Odd 3).mul hm_odd
  have h3k : 3 ^ k * l = 3 * m := by
    dsimp [m]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have : NeZero (3 ^ k * l) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) hodd.pos.ne'⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : NeZero (3 * m) := ⟨by omega⟩
  have hdvd : m ∣ 3 * m := ⟨3, by ring⟩
  have hdvd' : m ∣ 3 ^ k * l := ⟨3, by rw [h3k]; ring⟩
  let e3 := zmodRingEquivOfEq'' h3k
  let a : ZMod (3 * m) := (((3 * m - 1) / 2 : ℕ) : ZMod (3 * m))
  let b : ZMod (3 * m) := (((3 * m + 1) / 2 : ℕ) : ZMod (3 * m))
  let c : ZMod m := (((m - 1) / 2 : ℕ) : ZMod m)
  have ha2 : (-2 : ZMod (3 * m)) * a = 1 := by
    obtain ⟨s, hs⟩ := h3m_odd
    have hdiv : (3 * m - 1) / 2 = s := by omega
    have hsum : (2 : ZMod (3 * m)) * (s : ZMod (3 * m)) + 1 = 0 :=
      calc (2 : ZMod (3 * m)) * (s : ZMod (3 * m)) + 1 = ((2 * s + 1 : ℕ) : ZMod (3 * m)) := by
            push_cast; rfl
        _ = ((3 * m : ℕ) : ZMod (3 * m)) := by rw [← hs]
        _ = 0 := ZMod.natCast_self _
    dsimp [a]; rw [hdiv]; linear_combination -hsum
  have hc2 : (-2 : ZMod m) * c = 1 := by
    obtain ⟨s, hs⟩ := hm_odd
    have hdiv : (m - 1) / 2 = s := by omega
    have hsum : (2 : ZMod m) * (s : ZMod m) + 1 = 0 :=
      calc (2 : ZMod m) * (s : ZMod m) + 1 = ((2 * s + 1 : ℕ) : ZMod m) := by push_cast; rfl
        _ = ((m : ℕ) : ZMod m) := by rw [← hs]
        _ = 0 := ZMod.natCast_self _
    dsimp [c]; rw [hdiv]; linear_combination -hsum
  have hab : a + b = 0 := by
    dsimp [a, b]
    obtain ⟨s, hs⟩ := h3m_odd
    have hsum : (3 * m - 1) / 2 + (3 * m + 1) / 2 = 3 * m := by omega
    rw [← Nat.cast_add, hsum, ZMod.natCast_self]
  have hb_sub : b - 1 = a := by
    dsimp [a, b]
    obtain ⟨s, hs⟩ := h3m_odd
    have hsub : (3 * m + 1) / 2 = (3 * m - 1) / 2 + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hcast_a : (ZMod.cast a : ZMod m) = c := by
    dsimp [a, c]
    obtain ⟨s, hs⟩ := hm_odd
    have hdiv : (3 * m - 1) / 2 = m + (m - 1) / 2 := by omega
    rw [ZMod.cast_natCast hdvd, hdiv, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hcast_b : (ZMod.cast b : ZMod m) = c + 1 := by
    have hb : b = a + 1 := eq_add_of_sub_eq hb_sub
    rw [hb, ZMod.cast_add hdvd, ZMod.cast_one hdvd, hcast_a]
  have hcast_e3 (q : ZMod (3 ^ k * l)) :
      (ZMod.cast (e3 q) : ZMod m) = (ZMod.cast q : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (e3 q), ZMod.cast_natCast hdvd]
    conv_rhs => rw [← ZMod.natCast_zmod_val q, ZMod.cast_natCast hdvd']
    congr 1
    exact zmodRingEquivOfEq_val'' h3k q
  let eVert : TetraShiftVertex k l ≃ ARTetraVertex m :=
    { toFun := fun
        | .oneDim q => .w (a * e3 q)
        | .twoDim q => .v (a * e3 q + b)
        | .threeDim q => .u (c * q + 1)
      invFun := fun
        | .w i => .oneDim (e3.symm ((-2) * i))
        | .v i => .twoDim (e3.symm ((-2) * (i - b)))
        | .u i => .threeDim ((-2) * (i - 1))
      left_inv := fun
        | .oneDim q => by
          dsimp; congr 1
          calc e3.symm (-2 * (a * e3 q)) = e3.symm ((-2 * a) * e3 q) := by congr 1; ring
            _ = e3.symm (e3 q) := by rw [ha2, one_mul]
            _ = q := e3.symm_apply_apply q
        | .twoDim q => by
          dsimp; congr 1
          calc e3.symm (-2 * (a * e3 q + b - b)) = e3.symm ((-2 * a) * e3 q) := by congr 1; ring
            _ = e3.symm (e3 q) := by rw [ha2, one_mul]
            _ = q := e3.symm_apply_apply q
        | .threeDim q => by
          dsimp; congr 1
          calc -2 * (c * q + 1 - 1) = (-2 * c) * q := by ring
            _ = q := by rw [hc2, one_mul]
      right_inv := fun
        | .w i => by
          dsimp; congr 1; rw [e3.apply_symm_apply]
          calc a * (-2 * i) = (-2 * a) * i := by ring
            _ = i := by rw [ha2, one_mul]
        | .v i => by
          dsimp; congr 1; rw [e3.apply_symm_apply]
          calc a * (-2 * (i - b)) + b = (-2 * a) * (i - b) + b := by ring
            _ = i := by rw [ha2, one_mul]; ring
        | .u i => by
          dsimp; congr 1
          calc c * (-2 * (i - 1)) + 1 = (-2 * c) * (i - 1) + 1 := by ring
            _ = i := by rw [hc2, one_mul]; ring }
  have he1 (q : ZMod (3 ^ k * l)) : eVert (.oneDim q) = .w (a * e3 q) := rfl
  have he2 (q : ZMod (3 ^ k * l)) : eVert (.twoDim q) = .v (a * e3 q + b) := rfl
  have he3 (q : ZMod m) : eVert (.threeDim q) = .u (c * q + 1) := rfl
  have hcast_u (q : ZMod m) (j : ZMod (3 ^ k * l)) :
      (j = ((q.val + 1 : ℕ) : ZMod (3 ^ k * l)) ∨
        j = ((m + (q.val + 1) : ℕ) : ZMod (3 ^ k * l)) ∨
        j = ((2 * m + (q.val + 1) : ℕ) : ZMod (3 ^ k * l))) ↔
      (ZMod.cast (e3 j) : ZMod m) = q + 1 := by
    have h_iff (n : ℕ) : j = (n : ZMod (3 ^ k * l)) ↔ e3 j = (n : ZMod (3 * m)) := by
      constructor <;> intro h
      · rw [h]; exact map_natCast e3 n
      · exact e3.injective (h.trans (map_natCast e3 n).symm)
    rw [h_iff, h_iff, h_iff]
    constructor
    · rintro (h | h | h) <;> (rw [h, ZMod.cast_natCast hdvd]; simp)
    · intro hj
      have hj1 : (ZMod.cast (e3 j - 1) : ZMod m) = q := by
        rw [ZMod.cast_sub hdvd, ZMod.cast_one hdvd, hj, add_sub_cancel_right]
      have hval : (e3 j - 1).val % m = q.val := by
        have hv := congrArg ZMod.val hj1
        rwa [zmod_cast_val_mod_eq'' hdvd] at hv
      have hq_lt : q.val < m := ZMod.val_lt q
      have hj_lt : (e3 j - 1).val < 3 * m := ZMod.val_lt _
      let d := (e3 j - 1).val / m
      have hd_lt : d < 3 := Nat.div_lt_of_lt_mul (by omega : (e3 j - 1).val < m * 3)
      have hdec : (e3 j - 1).val = d * m + q.val := by
        have hdm := Nat.div_add_mod (e3 j - 1).val m
        rw [hval, mul_comm] at hdm; exact hdm.symm
      have hej : e3 j = ((d * m + (q.val + 1) : ℕ) : ZMod (3 * m)) := by
        calc e3 j = (e3 j - 1) + 1 := (sub_add_cancel _ 1).symm
          _ = ((e3 j - 1).val : ZMod (3 * m)) + 1 := by rw [ZMod.natCast_zmod_val]
          _ = ((d * m + q.val : ℕ) : ZMod (3 * m)) + 1 := by rw [hdec]
          _ = ((d * m + (q.val + 1) : ℕ) : ZMod (3 * m)) := by push_cast; ring
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by
        match d, hd_lt with
        | 0, _ => exact .inl rfl
        | 1, _ => exact .inr (.inl rfl)
        | 2, _ => exact .inr (.inr rfl)
      rcases hd_cases with hd0 | hd1 | hd2
      · left; rw [hej, hd0, zero_mul, zero_add]
      · right; left; rw [hej, hd1, one_mul]
      · right; right; rw [hej, hd2]
  { objEquiv := eVert
    homEquiv := fun {x y} ↦ by
      change Fin (if tetraShiftAdj k l x y then 1 else 0) ≃
        Fin (if arTetraAdj m (eVert x) (eVert y) then 1 else 0)
      refine finEquivFin'' ?_
      rcases x with q₁ | q₁ | q₁ <;> rcases y with q₂ | q₂ | q₂
      · rw [he1, he1]; simp [tetraShiftAdj_oneDim, arTetraAdj]
      · rw [he1, he2]
        simp only [tetraShiftAdj_oneDim, arTetraAdj, TetraShiftVertex.twoDim.injEq,
          ARTetraVertex.v.injEq]
        constructor
        · intro hq
          rw [hq, map_add, map_one, mul_add, mul_one, add_assoc, hab, add_zero]
        · intro hq
          have h2 : e3 q₂ = e3 q₁ + 1 := by
            rw [← sub_eq_zero]
            linear_combination (-2) * hq + 2 * hab - (e3 q₂ - e3 q₁ - 1) * ha2
          rw [← map_one e3, ← map_add] at h2
          exact e3.injective h2
      · rw [he1, he3]; simp [tetraShiftAdj_oneDim, arTetraAdj]
      · rw [he2, he1]
        simp only [tetraShiftAdj_twoDim, arTetraAdj, TetraShiftVertex.oneDim.injEq,
          ARTetraVertex.w.injEq, reduceCtorEq, or_false]
        constructor
        · intro hq
          rw [hq, map_add, map_one, mul_add, mul_one, ← hb_sub]; ring
        · intro hq
          have h2 : e3 q₂ = e3 q₁ + 1 := by
            rw [← sub_eq_zero]
            linear_combination (-2) * hq - 2 * hb_sub - (e3 q₂ - e3 q₁ - 1) * ha2
          rw [← map_one e3, ← map_add] at h2
          exact e3.injective h2
      · rw [he2, he2]; simp [tetraShiftAdj_twoDim, arTetraAdj]
      · rw [he2, he3]
        simp only [tetraShiftAdj_twoDim, arTetraAdj, TetraShiftVertex.threeDim.injEq,
          ARTetraVertex.u.injEq, reduceCtorEq, false_or]
        have hrhs : (ZMod.cast (a * e3 q₁ + b) : ZMod m) =
            c * (ZMod.cast (q₁ + 1) : ZMod m) + 1 := by
          rw [ZMod.cast_add hdvd, ZMod.cast_mul hdvd, hcast_a, hcast_b, hcast_e3,
            ZMod.cast_add hdvd', ZMod.cast_one hdvd']
          ring
        rw [hrhs, add_right_cancel_iff]
        constructor
        · intro hq; rw [hq]
        · intro hq
          rw [← sub_eq_zero]
          linear_combination (-2) * hq - (q₂ - (ZMod.cast (q₁ + 1) : ZMod m)) * hc2
      · rw [he3, he1]; simp [tetraShiftAdj_threeDim, arTetraAdj]
      · rw [he3, he2]
        simp only [tetraShiftAdj_threeDim, TetraShiftVertex.twoDim.injEq]
        rw [mul_assoc 2 (3 ^ (k - 1)) l, hcast_u q₁ q₂, arTetraAdj_u_v_iff hm_pos]
        have h2c : (2 : ZMod m) * c + 1 = 0 := by linear_combination -hc2
        have hrhs : (ZMod.cast (a * e3 q₂ + b + 1) : ZMod m) =
            c * ((ZMod.cast (e3 q₂) : ZMod m) - 1) + 1 := by
          rw [ZMod.cast_add hdvd, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_one hdvd,
            hcast_a, hcast_b]
          linear_combination h2c
        rw [hrhs, add_right_cancel_iff]
        constructor
        · intro hq; rw [hq, add_sub_cancel_right]
        · intro hq
          have h1 : (ZMod.cast (e3 q₂) : ZMod m) - 1 = q₁ := by
            rw [← sub_eq_zero]
            linear_combination (-2) * hq - (((ZMod.cast (e3 q₂) : ZMod m) - 1) - q₁) * hc2
          exact eq_add_of_sub_eq h1
      · rw [he3, he3]; simp [tetraShiftAdj_threeDim, arTetraAdj] }

/-- **Proposition 7.9 on the genuine `U(2)` subgroup `P'_{8 · 3^k} × C_l`**: for `2 ≤ k`, `Odd l`,
and `Coprime l 3`, `McKayQuiver (u2NatRep (smallTetrahedralTwistedU2 k l))` is isomorphic to the
Auslander–Reiten quiver `ARTetraVertex (3^(k-1) * l)`. -/
noncomputable def smallTetrahedralTwisted_equiv_arTetra (k l : ℕ) (hk : 2 ≤ k) (hodd : Odd l)
    (hcop : Nat.Coprime l 3) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralTwistedU2 k l)))
      (ARTetraVertex (3 ^ (k - 1) * l)) :=
  qEquivTrans'' (smallTetrahedralTwisted_tetraShiftEquiv k l hk hodd hcop)
    (tetraShift_equiv_arTetra k l hk hodd)

end Lemma78Prop79

end Papers.arxiv_2507_23171
