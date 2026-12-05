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

public import Papers.arxiv_2504_17020.RationalCircuits
public import TauCeti.RingTheory.Derivation.Localization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth- and Size-Preserving Partial Derivatives (Baur–Strassen / Morgenstern)

This module formalizes Theorem 6 (`thm:part-der`, `main.tex:407–409`, Baur–Strassen [TCS 1983]
and Morgenstern [SIGACT News 1985]) of `arXiv:2504.17020`, unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `ratPDeriv`: formal partial derivative `∂/∂x_k` on
  `RatFun m = FractionRing (MvPolynomial (Fin m) ℚ)`, extending `MvPolynomial.pderiv k` via
  `Derivation.extendOfIsLocalization`.
* Huffman-style depth-optimal binary summation (`huffman_sum_exists`): merges terms of depths
  `d_1, …, d_r` in `r - 1` addition gates with root depth `d` satisfying `2^d ≤ 2 * ∑ 2^{d_j}`.
* `thm_part_der_rat`: **Theorem 6 (`thm:part-der`)** for rational circuits over `ℚ(x₁, …, xₘ)` —
  simultaneously computes `(f, ∂₁f, …, ∂ₘf)` in size `≤ 11 * c.size + 3` and depth
  `≤ 6 * c.depth + 3`, preserving well-definedness.
* `thm_part_der_poly` and `thm_part_der_sign`: linear-size (`≤ 5 * c.size + 2`) and linear-depth
  (`≤ 4 * c.depth + 2`) gradient circuits over `ℚ` and over `SignConst = {-1, 0, 1}` (used in
  `ValueCircuits.lean` for Theorem 7 `thm:part-der-val`).
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Cslib.Circuits

/-! ### Formal Partial Derivative on `ℚ(x₁, …, xₘ)` -/

/-- Formal partial derivative `∂ / ∂x_k` on `RatFun m = FractionRing (MvPolynomial (Fin m) ℚ)`,
defined as the unique extension of `MvPolynomial.pderiv k` along localization. -/
noncomputable def ratPDeriv {m : ℕ} (k : Fin m) : Derivation ℚ (RatFun m) (RatFun m) :=
  ((Algebra.linearMap (MvPolynomial (Fin m) ℚ) (RatFun m)).compDer
    (MvPolynomial.pderiv k)).extendOfIsLocalization (nonZeroDivisors (MvPolynomial (Fin m) ℚ))

theorem ratPDeriv_poly {m : ℕ} (k : Fin m) (f : MvPolynomial (Fin m) ℚ) :
    ratPDeriv k (polyToRatFun m f) = polyToRatFun m (pderiv k f) := by
  simp [ratPDeriv, polyToRatFun_eq_algebraMap]

theorem ratPDeriv_C {m : ℕ} (k : Fin m) (q : ℚ) :
    ratPDeriv k (polyToRatFun m (C q)) = 0 := by
  rw [ratPDeriv_poly, pderiv_C, map_zero]

theorem ratPDeriv_X {m : ℕ} (k i : Fin m) :
    ratPDeriv k (polyToRatFun m (X i)) = if i = k then 1 else 0 := by
  rw [ratPDeriv_poly, pderiv_X]
  by_cases h : i = k
  · subst h; simp [Pi.single_eq_same]
  · simp [h]

theorem ratPDeriv_div {m : ℕ} (k : Fin m) {x y : RatFun m} (hy : y ≠ 0) :
    ratPDeriv k (x / y) = (1 / y) * ratPDeriv k x + (-(x / (y * y))) * ratPDeriv k y := by
  have hxy : (x / y) * y = x := div_mul_cancel₀ x hy
  have hd : ratPDeriv k ((x / y) * y) = ratPDeriv k x := congrArg (ratPDeriv k) hxy
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have hy2 : y * y ≠ 0 := mul_ne_zero hy hy
  field_simp [hy, hy2]
  have hscaled : y * (x / y) = x := mul_div_cancel₀ x hy
  have hd' : y * ((x / y) * ratPDeriv k y + y * ratPDeriv k (x / y)) = y * ratPDeriv k x :=
    congrArg (y * ·) hd
  rw [mul_add, ← mul_assoc, hscaled] at hd'
  linear_combination hd'

/-! ### Huffman Depth-Optimal Binary Summation -/

/-- Abstract circuit-builder interface supporting addition gates with depth tracking. -/
private structure AddBuilder (R : Type*) [AddCommMonoid R] (St : Type*) where
  size : St → ℕ
  Extends : St → St → Prop
  extends_refl : ∀ S, Extends S S
  extends_trans : ∀ {S₁ S₂ S₃}, Extends S₁ S₂ → Extends S₂ S₃ → Extends S₁ S₃
  HasWire : St → R → ℕ → Prop
  hasWire_mono : ∀ {S r d₁ d₂}, HasWire S r d₁ → d₁ ≤ d₂ → HasWire S r d₂
  hasWire_extends : ∀ {S₁ S₂ r d}, Extends S₁ S₂ → HasWire S₁ r d → HasWire S₂ r d
  pushAdd : ∀ (S : St) (r₁ r₂ : R) (d₁ d₂ : ℕ), HasWire S r₁ d₁ → HasWire S r₂ d₂ →
    ∃ S' : St, size S' = size S + 1 ∧ Extends S S' ∧ HasWire S' (r₁ + r₂) (max d₁ d₂ + 1)

private theorem list_extractMin {α : Type*} (key : α → ℕ) :
    ∀ (L : List α), L ≠ [] →
      ∃ (x : α) (rest : List α), L.Perm (x :: rest) ∧ ∀ y ∈ rest, key x ≤ key y := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a tl ih =>
    intro _
    cases tl with
    | nil => exact ⟨a, [], List.Perm.refl _, fun _ h => by simp at h⟩
    | cons b bs =>
      obtain ⟨m, rest, hperm, hmin⟩ := ih (List.cons_ne_nil b bs)
      by_cases hle : key a ≤ key m
      · refine ⟨a, m :: rest, hperm.cons a, fun y hy => ?_⟩
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hle
        · exact hle.trans (hmin y hy)
      · refine ⟨m, a :: rest, (hperm.cons a).trans (List.Perm.swap m a rest), fun y hy => ?_⟩
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact hmin y hy

private theorem huffman_sum_ge_two {R St : Type*} [AddCommMonoid R] (B : AddBuilder R St) :
    ∀ (n : ℕ), 2 ≤ n → ∀ (S : St) (L : List (R × ℕ)),
      L.length = n → (∀ p ∈ L, B.HasWire S p.1 p.2) →
      ∃ (S' : St) (d m0 : ℕ),
        (∀ p ∈ L, m0 ≤ p.2) ∧ (∃ p ∈ L, p.2 = m0) ∧
        B.size S' ≤ B.size S + (n - 1) ∧ B.Extends S S' ∧
        B.HasWire S' (L.map Prod.fst).sum d ∧
        2 ^ d ≤ 2 * ((L.map fun p => 2 ^ p.2).sum - 2 ^ m0) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn S L hlen hL
    have hLne : L ≠ [] := fun h => by subst h; simp at hlen
    obtain ⟨x₁, rest₁, hperm₁, hmin₁⟩ := list_extractMin Prod.snd L hLne
    have hlen₁ : rest₁.length = n := by
      have := hperm₁.length_eq; simp at this; omega
    have hrest₁_ne : rest₁ ≠ [] := fun h => by subst h; simp at hlen₁; omega
    obtain ⟨x₂, rest, hperm₂, hmin₂⟩ := list_extractMin Prod.snd rest₁ hrest₁_ne
    have hperm : L.Perm (x₁ :: x₂ :: rest) := hperm₁.trans (hperm₂.cons x₁)
    have hx₁_mem : x₁ ∈ L := hperm.mem_iff.mpr List.mem_cons_self
    have hx₂_mem : x₂ ∈ L := hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    have h12 : x₁.2 ≤ x₂.2 := hmin₁ x₂ (hperm₂.mem_iff.mpr List.mem_cons_self)
    have hx₁_min : ∀ p ∈ L, x₁.2 ≤ p.2 := fun p hp => by
      have hp' := hperm₁.mem_iff.mp hp
      rw [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact le_rfl
      · exact hmin₁ p hp'
    have hsum_fst : (L.map Prod.fst).sum = x₁.1 + x₂.1 + (rest.map Prod.fst).sum := by
      rw [(hperm.map Prod.fst).sum_eq]; simp [add_assoc]
    have hsum_pow : (L.map fun p => 2 ^ p.2).sum =
        2 ^ x₁.2 + 2 ^ x₂.2 + (rest.map fun p => 2 ^ p.2).sum := by
      rw [(hperm.map fun p => 2 ^ p.2).sum_eq]; simp [add_assoc]
    obtain ⟨S₁, hs₁, he₁, hadd⟩ := B.pushAdd S x₁.1 x₂.1 x₁.2 x₂.2 (hL x₁ hx₁_mem) (hL x₂ hx₂_mem)
    have hmax12 : max x₁.2 x₂.2 = x₂.2 := Nat.max_eq_right h12
    rw [hmax12] at hadd
    cases rest with
    | nil =>
      have hn1 : n = 1 := by
        have := hperm.length_eq; simp at this; omega
      refine ⟨S₁, x₂.2 + 1, x₁.2, hx₁_min, ⟨x₁, hx₁_mem, rfl⟩, by omega, he₁, ?_, ?_⟩
      · simpa [hsum_fst] using hadd
      · rw [hsum_pow, List.map_nil, List.sum_nil, add_zero, Nat.add_sub_cancel_left,
          pow_succ, mul_comm]
    | cons y ys =>
      let L' : List (R × ℕ) := (x₁.1 + x₂.1, x₂.2 + 1) :: y :: ys
      have hlen' : L'.length = n := by
        have := hperm.length_eq; simp [L'] at this ⊢; omega
      have hn2 : 2 ≤ n := by simp [L'] at hlen'; omega
      have hL' : ∀ p ∈ L', B.HasWire S₁ p.1 p.2 := by
        intro p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hadd
        · exact B.hasWire_extends he₁
            (hL p (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
      obtain ⟨S₂, d, m0', hm0'_le, ⟨p0', hp0'_mem, hp0'_eq⟩, hs₂, he₂, hw₂, hpow₂⟩ :=
        ih hn2 S₁ L' hlen' hL'
      have hx₂_le_m0' : x₂.2 ≤ m0' := by
        rw [← hp0'_eq]
        rw [List.mem_cons] at hp0'_mem
        rcases hp0'_mem with rfl | hp0'_mem
        · dsimp only; omega
        · exact hmin₂ p0' hp0'_mem
      have hsum_fst' : (L'.map Prod.fst).sum = (L.map Prod.fst).sum := by
        rw [hsum_fst]; simp [L', add_assoc]
      have hsum_pow' : (L'.map fun p => 2 ^ p.2).sum =
          2 ^ (x₂.2 + 1) + ((y :: ys).map fun p => 2 ^ p.2).sum := by
        simp [L']
      have hpot_le : (L'.map fun p => 2 ^ p.2).sum - 2 ^ m0' ≤
          (L.map fun p => 2 ^ p.2).sum - 2 ^ x₁.2 := by
        have hpow_mono : 2 ^ x₂.2 ≤ 2 ^ m0' := Nat.pow_le_pow_right (by decide) hx₂_le_m0'
        have h2x2 : 2 ^ (x₂.2 + 1) = 2 ^ x₂.2 + 2 ^ x₂.2 := by rw [pow_succ]; omega
        rw [hsum_pow', hsum_pow, h2x2]
        omega
      refine ⟨S₂, d, x₁.2, hx₁_min, ⟨x₁, hx₁_mem, rfl⟩, by omega, B.extends_trans he₁ he₂,
        by rwa [hsum_fst'] at hw₂, hpow₂.trans (Nat.mul_le_mul_left 2 hpot_le)⟩

/-- **Huffman depth-optimal summation**: any nonempty list `L` of `(value, depth)` pairs already
available in `S` can be summed using at most `L.length - 1` addition gates with root depth `d`
satisfying `2 ^ d ≤ 2 * ∑_{(v, k) ∈ L} 2 ^ k`. -/
private theorem huffman_sum_exists {R St : Type*} [AddCommMonoid R] (B : AddBuilder R St)
    (S : St) (L : List (R × ℕ)) (hLne : L ≠ []) (hL : ∀ p ∈ L, B.HasWire S p.1 p.2) :
    ∃ (S' : St) (d : ℕ),
      B.size S' ≤ B.size S + (L.length - 1) ∧ B.Extends S S' ∧
      B.HasWire S' (L.map Prod.fst).sum d ∧
      2 ^ d ≤ 2 * (L.map fun p => 2 ^ p.2).sum := by
  by_cases h1 : L.length = 1
  · match L with
    | [] => exact absurd rfl hLne
    | [p] =>
      refine ⟨S, p.2, by simp, B.extends_refl S, by simpa using hL p List.mem_cons_self, by simp⟩
    | _ :: _ :: _ => simp at h1
  · have h2 : 2 ≤ L.length := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons _ tl => cases tl <;> simp at h1 ⊢
    obtain ⟨S', d, m0, -, -, hs, he, hw, hpow⟩ := huffman_sum_ge_two B L.length h2 S L rfl hL
    exact ⟨S', d, hs, he, hw, hpow.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))⟩

/-! ### Universal Circuit-DAG Path Counts and Semantic Adjoints -/

private def wireIdx {m g : ℕ} : Wire m g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

private theorem line_wires_cast {σ : Signature} {m g : ℕ} {l₁ l₂ : Line σ m g}
    (hl : l₁ = l₂) (k : Fin (σ.Arity l₁.op)) :
    l₁.wires k = l₂.wires (congrArg (fun l => Fin (σ.Arity l.op)) hl ▸ k) := by
  subst hl; rfl

private theorem line_wires_cast_symm {σ : Signature} {m g : ℕ} {l₁ l₂ : Line σ m g}
    (hl : l₁ = l₂) (k : Fin (σ.Arity l₂.op)) :
    l₁.wires (congrArg (fun l => Fin (σ.Arity l.op)) hl.symm ▸ k) = l₂.wires k := by
  subst hl; rfl

private theorem lines_gate_last_wires {σ : Signature} {m g : ℕ}
    (p : Program σ m g) (line : Line σ m g)
    (k : Fin (σ.Arity ((p.gate line).lines (Fin.last g)).op)) :
    ∃ k' : Fin (σ.Arity line.op),
      ((p.gate line).lines (Fin.last g)).wires k = (line.wires k').castSucc := by
  have hl := Program.lines_gate_last p line
  exact ⟨congrArg (fun l => Fin (σ.Arity l.op)) hl ▸ k, by rw [line_wires_cast hl k]; rfl⟩

private theorem lines_gate_castSucc_wires {σ : Signature} {m g : ℕ}
    (p : Program σ m g) (line : Line σ m g) (j' : Fin g)
    (k : Fin (σ.Arity ((p.gate line).lines j'.castSucc).op)) :
    ∃ k' : Fin (σ.Arity (p.lines j').op),
      ((p.gate line).lines j'.castSucc).wires k = ((p.lines j').wires k').castSucc := by
  have hl := Program.lines_gate_castSucc p line j'
  exact ⟨congrArg (fun l => Fin (σ.Arity l.op)) hl ▸ k, by rw [line_wires_cast hl k]; rfl⟩

private theorem lines_wires_idx_lt {σ : Signature} {m : ℕ} :
    ∀ {g : ℕ} (p : Program σ m g) (j : Fin g) (k : Fin (σ.Arity (p.lines j).op)),
      wireIdx ((p.lines j).wires k) < wireIdx (.gate (inputCount := m) j) := by
  intro g p
  induction p with
  | empty => intro j; exact j.elim0
  | @gate g p line ih =>
    intro j k
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨k', hkw⟩ := lines_gate_last_wires p line k
      rw [hkw]
      cases h : line.wires k' with
      | input i => simp [wireIdx]
      | gate r => simp [wireIdx]
    | cast j' =>
      obtain ⟨k', hkw⟩ := lines_gate_castSucc_wires p line j' k
      rw [hkw]
      have hih := ih j' k'
      cases h : (p.lines j').wires k' with
      | input i => simp [wireIdx]
      | gate r => simp only [h, wireIdx] at hih ⊢; exact hih

private theorem lines_wireDepths_lt {σ : Signature} {m : ℕ} :
    ∀ {g : ℕ} (p : Program σ m g) (j : Fin g) (k : Fin (σ.Arity (p.lines j).op)),
      p.wireDepths ((p.lines j).wires k) < p.wireDepths (.gate j) := by
  intro g p
  induction p with
  | empty => intro j; exact j.elim0
  | @gate g p line ih =>
    intro j k
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨k', hkw⟩ := lines_gate_last_wires p line k
      rw [hkw, Program.wireDepths_gate_castSucc, Program.wireDepths_gateWire,
        Program.depths_gate_last]
      have hle_all := (Line.depth_le_add_one_iff (d := line.depth p.wireDepths - 1)
        line p.wireDepths).mp (by simp [Line.depth])
      have h1 := hle_all k'
      have hpos : 1 ≤ line.depth p.wireDepths := by simp [Line.depth]
      omega
    | cast j' =>
      obtain ⟨k', hkw⟩ := lines_gate_castSucc_wires p line j' k
      rw [hkw, Program.wireDepths_gate_castSucc]
      simpa [Program.wireDepths_gateWire, Program.depths_gate_castSucc] using ih j' k'

private theorem fanInAtMost_lines {σ : Signature} {m : ℕ} :
    ∀ {g : ℕ} (p : Program σ m g) (r : ℕ), p.FanInAtMost r →
      ∀ j : Fin g, σ.Arity (p.lines j).op ≤ r := by
  intro g p r
  induction p with
  | empty => intro _ j; exact j.elim0
  | @gate g p line ih =>
    rintro ⟨hp, hline⟩ j
    induction j using Fin.lastCases with
    | last => simpa [Program.lines_gate_last] using hline
    | cast j' => simpa [Program.lines_gate_castSucc] using ih hp j'

/-- Semantic reverse-mode adjoint `∂ u / ∂ w` over any `CommSemiring R` given local edge weights
`lp j k`. When `R = ℕ` and `lp = 1`, this counts directed paths from `w` to `u`. -/
private def trueAdjTo {σ : Signature} {R : Type*} [CommSemiring R] {m g : ℕ}
    (p : Program σ m g) (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R)
    (u w : Wire m g) : R :=
  match u with
  | .input i => if w = .input i then 1 else 0
  | .gate j =>
      if w = .gate j then 1
      else ∑ k : Fin (σ.Arity (p.lines j).op), lp j k * trueAdjTo p lp ((p.lines j).wires k) w
termination_by wireIdx u
decreasing_by exact lines_wires_idx_lt p j k

/-- Number of directed paths from wire `w` to wire `u` in `p`. -/
private abbrev pathCountTo {σ : Signature} {m g : ℕ} (p : Program σ m g)
    (u w : Wire m g) : ℕ :=
  trueAdjTo (R := ℕ) p (fun _ _ => 1) u w

private theorem trueAdjTo_self {σ : Signature} {R : Type*} [CommSemiring R] {m g : ℕ}
    (p : Program σ m g) (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R) (u : Wire m g) :
    trueAdjTo p lp u u = 1 := by
  cases u <;> (rw [trueAdjTo]; simp)

private theorem trueAdjTo_eq_zero_of_idx_lt {σ : Signature} {R : Type*} [CommSemiring R] {m g : ℕ}
    (p : Program σ m g) (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R)
    (u w : Wire m g) (hlt : wireIdx u < wireIdx w) : trueAdjTo p lp u w = 0 := by
  suffices hgen : ∀ n : ℕ, ∀ u : Wire m g, wireIdx u < n → wireIdx u < wireIdx w →
      trueAdjTo p lp u w = 0 from
    hgen (wireIdx u + 1) u (Nat.lt_succ_self _) hlt
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hun hlt
    have hne : w ≠ u := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    cases u with
    | input i => rw [trueAdjTo]; simp [hne]
    | gate j =>
      rw [trueAdjTo]; simp only [hne, ite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hlt_k := lines_wires_idx_lt p j k
      rw [ih ((p.lines j).wires k) (by omega) (lt_trans hlt_k hlt), mul_zero]

private theorem trueAdjTo_eq_zero_of_depth_lt {σ : Signature} {R : Type*} [CommSemiring R]
    {m g : ℕ} (p : Program σ m g) (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R)
    (u w : Wire m g) (hlt : p.wireDepths u < p.wireDepths w) : trueAdjTo p lp u w = 0 := by
  suffices hgen : ∀ n : ℕ, ∀ u : Wire m g, wireIdx u < n →
      p.wireDepths u < p.wireDepths w → trueAdjTo p lp u w = 0 from
    hgen (wireIdx u + 1) u (Nat.lt_succ_self _) hlt
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hun hlt
    have hne : w ≠ u := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    cases u with
    | input i => rw [trueAdjTo]; simp [hne]
    | gate j =>
      rw [trueAdjTo]; simp only [hne, ite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hidx_k := lines_wires_idx_lt p j k
      have hdep_k := lines_wireDepths_lt p j k
      rw [ih ((p.lines j).wires k) (by omega) (lt_trans hdep_k hlt), mul_zero]

private theorem pathCountTo_le_two_pow {σ : Signature} {m g : ℕ} (p : Program σ m g)
    (hfan : p.FanInAtMost 2) (u w : Wire m g) :
    pathCountTo p u w ≤ 2 ^ (p.wireDepths u - p.wireDepths w) := by
  suffices hgen : ∀ n : ℕ, ∀ u : Wire m g, wireIdx u < n →
      pathCountTo p u w ≤ 2 ^ (p.wireDepths u - p.wireDepths w) from
    hgen (wireIdx u + 1) u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hun
    cases u with
    | input i =>
      rw [pathCountTo, trueAdjTo]
      split_ifs
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    | gate j =>
      rw [pathCountTo, trueAdjTo]
      split_ifs with hwu
      · exact Nat.one_le_pow _ _ (by decide)
      · by_cases hle : p.wireDepths (.gate j) ≤ p.wireDepths w
        · have h0 : ∑ k : Fin (σ.Arity (p.lines j).op),
              1 * pathCountTo p ((p.lines j).wires k) w = 0 :=
            Finset.sum_eq_zero fun k _ => by
              rw [one_mul]
              exact trueAdjTo_eq_zero_of_depth_lt p _ _ w
                (lt_of_lt_of_le (lines_wireDepths_lt p j k) hle)
          rw [h0]; exact Nat.zero_le _
        · have harity : σ.Arity (p.lines j).op ≤ 2 := fanInAtMost_lines p 2 hfan j
          calc ∑ k : Fin (σ.Arity (p.lines j).op), 1 * pathCountTo p ((p.lines j).wires k) w
              ≤ ∑ _k : Fin (σ.Arity (p.lines j).op),
                  2 ^ (p.wireDepths (.gate j) - 1 - p.wireDepths w) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [one_mul]
                have hidx_k := lines_wires_idx_lt p j k
                have hdep_k := lines_wireDepths_lt p j k
                exact (ih _ (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
            _ = σ.Arity (p.lines j).op * 2 ^ (p.wireDepths (.gate j) - 1 - p.wireDepths w) := by
                simp
            _ ≤ 2 * 2 ^ (p.wireDepths (.gate j) - 1 - p.wireDepths w) :=
                Nat.mul_le_mul_right _ harity
            _ = 2 ^ (p.wireDepths (.gate j) - p.wireDepths w) := by
                have hsub : p.wireDepths (.gate j) - 1 - p.wireDepths w + 1 =
                    p.wireDepths (.gate j) - p.wireDepths w := by omega
                rw [← hsub, pow_succ, mul_comm]

private theorem trueAdjTo_eq_zero_of_pathCountTo_zero {σ : Signature} {R : Type*} [CommSemiring R]
    {m g : ℕ} (p : Program σ m g) (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R)
    (u w : Wire m g) (h0 : pathCountTo p u w = 0) : trueAdjTo p lp u w = 0 := by
  suffices hgen : ∀ n : ℕ, ∀ u : Wire m g, wireIdx u < n →
      pathCountTo p u w = 0 → trueAdjTo p lp u w = 0 from
    hgen (wireIdx u + 1) u (Nat.lt_succ_self _) h0
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hun h0
    cases u with
    | input i =>
      rw [pathCountTo, trueAdjTo] at h0; rw [trueAdjTo]
      by_cases hwi : w = .input i
      · simp [hwi] at h0
      · simp [hwi]
    | gate j =>
      rw [pathCountTo, trueAdjTo] at h0; rw [trueAdjTo]
      by_cases hwu : w = .gate j
      · simp [hwu] at h0
      · simp only [hwu, ite_false] at h0 ⊢
        rw [Finset.sum_eq_zero_iff] at h0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hidx_k := lines_wires_idx_lt p j k
        have hk0 : pathCountTo p ((p.lines j).wires k) w = 0 := by
          simpa using h0 k (Finset.mem_univ k)
        rw [ih _ (by omega) hk0, mul_zero]

/-- Reverse-sum identity for `trueAdjTo` over any `CommSemiring R` (specializes to both the exact
algebraic adjoint recurrence and the path-count recurrence). -/
private theorem trueAdjTo_eq_sum_consumers {σ : Signature} {R : Type*} [CommSemiring R] {m g : ℕ}
    (p : Program σ m g) (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R)
    (u w : Wire m g) :
    trueAdjTo p lp u w =
      (if w = u then 1 else 0) +
        ∑ j : Fin g, ∑ k : Fin (σ.Arity (p.lines j).op),
          if (p.lines j).wires k = w then trueAdjTo p lp u (.gate j) * lp j k else 0 := by
  suffices hgen : ∀ n : ℕ, ∀ u : Wire m g, wireIdx u < n →
      trueAdjTo p lp u w =
        (if w = u then 1 else 0) +
          ∑ j : Fin g, ∑ k : Fin (σ.Arity (p.lines j).op),
            if (p.lines j).wires k = w then trueAdjTo p lp u (.gate j) * lp j k else 0 from
    hgen (wireIdx u + 1) u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hun
    cases u with
    | input i =>
      rw [trueAdjTo]
      have hzero : ∑ j : Fin g, ∑ k : Fin (σ.Arity (p.lines j).op),
          (if (p.lines j).wires k = w then
            trueAdjTo p lp (.input i) (.gate j) * lp j k else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · rw [trueAdjTo_eq_zero_of_idx_lt p lp (.input i) (.gate j) (by simp [wireIdx]), zero_mul]
        · rfl
      rw [hzero, add_zero]
    | gate r =>
      by_cases hwr : w = .gate r
      · subst hwr
        simp only [trueAdjTo_self, ite_true]
        have hzero : ∑ j : Fin g, ∑ k : Fin (σ.Arity (p.lines j).op),
            (if (p.lines j).wires k = .gate r then
              trueAdjTo p lp (.gate r) (.gate j) * lp j k else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
          split_ifs with hkw
          · have hlt := lines_wires_idx_lt p j k
            rw [hkw] at hlt
            rw [trueAdjTo_eq_zero_of_idx_lt p lp (.gate r) (.gate j) hlt, zero_mul]
          · rfl
        rw [hzero, add_zero]
      · rw [trueAdjTo]
        simp only [hwr, ite_false, zero_add]
        have hstep : ∀ a : Fin (σ.Arity (p.lines r).op),
            trueAdjTo p lp ((p.lines r).wires a) w =
              (if w = (p.lines r).wires a then 1 else 0) +
                ∑ j : Fin g, ∑ k : Fin (σ.Arity (p.lines j).op),
                  if (p.lines j).wires k = w then
                    trueAdjTo p lp ((p.lines r).wires a) (.gate j) * lp j k else 0 :=
          fun a => ih _ (by have := lines_wires_idx_lt p r a; omega)
        simp_rw [hstep, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin g,
            (∑ a : Fin (σ.Arity (p.lines r).op), ∑ k : Fin (σ.Arity (p.lines j).op),
              lp r a * if (p.lines j).wires k = w then
                trueAdjTo p lp ((p.lines r).wires a) (.gate j) * lp j k else 0) =
            if j = r then 0 else
              ∑ k : Fin (σ.Arity (p.lines j).op),
                if (p.lines j).wires k = w then
                  trueAdjTo p lp (.gate r) (.gate j) * lp j k else 0 := by
          intro j
          rw [Finset.sum_comm]
          by_cases hjr : j = r
          · subst hjr; simp only [ite_true]
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
            split_ifs
            · rw [trueAdjTo_eq_zero_of_idx_lt p lp _ (.gate j) (lines_wires_idx_lt p j a),
                zero_mul, mul_zero]
            · rw [mul_zero]
          · simp only [hjr, ite_false]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hkw
            · rw [trueAdjTo]
              have hne : (Wire.gate j : Wire m g) ≠ .gate r := fun h => hjr (Wire.gate.inj h)
              simp only [hne, ite_false, Finset.sum_mul, mul_assoc]
            · simp
        simp_rw [hinner]
        have hsplit : (∑ j : Fin g, ∑ k : Fin (σ.Arity (p.lines j).op),
              if (p.lines j).wires k = w then
                trueAdjTo p lp (.gate r) (.gate j) * lp j k else 0) =
            (∑ k : Fin (σ.Arity (p.lines r).op),
              if (p.lines r).wires k = w then
                trueAdjTo p lp (.gate r) (.gate r) * lp r k else 0) +
            ∑ j : Fin g, if j = r then 0 else
              ∑ k : Fin (σ.Arity (p.lines j).op),
                if (p.lines j).wires k = w then
                  trueAdjTo p lp (.gate r) (.gate j) * lp j k else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          congr 1
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
          simp only [ite_true, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
          simp [hjr]
        rw [hsplit]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trueAdjTo_self, one_mul]
        by_cases h : (p.lines r).wires a = w
        · simp [h]
        · simp [h, Ne.symm h]

/-- Forward chain rule: if `δ : R → R` agrees with the local partials `lp` on every gate of `p`,
then `δ (trace u) = ∑ i : Fin m, trueAdjTo p lp u (.input i) * δ (inputs i)`. -/
private theorem forward_chain_rule {σ : Signature} {R : Type*} [CommRing R] {m g : ℕ}
    (p : Program σ m g) (I : Interpretation σ R) (inputs : Fin m → R)
    (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R)
    (δ : R → R)
    (hgate : ∀ j : Fin g,
      δ (p.trace I inputs (.gate j)) =
        ∑ k : Fin (σ.Arity (p.lines j).op),
          lp j k * δ (p.trace I inputs ((p.lines j).wires k)))
    (u : Wire m g) :
    δ (p.trace I inputs u) = ∑ i : Fin m, trueAdjTo p lp u (.input i) * δ (inputs i) := by
  suffices hgen : ∀ n : ℕ, ∀ u : Wire m g, wireIdx u < n →
      δ (p.trace I inputs u) = ∑ i : Fin m, trueAdjTo p lp u (.input i) * δ (inputs i) from
    hgen (wireIdx u + 1) u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hun
    cases u with
    | input i₀ =>
      rw [Program.trace_input]
      symm
      rw [Finset.sum_eq_single i₀]
      · rw [trueAdjTo_self, one_mul]
      · intro i _ hne
        rw [trueAdjTo]
        have hne' : (Wire.input i : Wire m g) ≠ .input i₀ := fun h => hne (Wire.input.inj h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ i₀) h
    | gate j =>
      rw [hgate j]
      have hsub : ∀ k : Fin (σ.Arity (p.lines j).op),
          δ (p.trace I inputs ((p.lines j).wires k)) =
            ∑ i : Fin m, trueAdjTo p lp ((p.lines j).wires k) (.input i) * δ (inputs i) :=
        fun k => ih _ (by have := lines_wires_idx_lt p j k; omega)
      simp_rw [hsub, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trueAdjTo]
      have hne : (Wire.input i : Wire m g) ≠ .gate j := by intro h; cases h
      simp only [hne, ite_false, Finset.sum_mul, mul_assoc]

/-! ### Unified Reverse-Mode Depth- and Size-Preserving Synthesis Engine -/

/-- Reverse-mode synthesis of `trueAdjTo p lp o w` for all wires `w` of `p`, achieving linear
gate overhead and linear depth `≤ (L_step + 3) * D + 1` where `D = p.wireDepths o`. -/
private theorem reverse_mode_synthesize {σ : Signature} {R : Type} {St : Type*} [CommRing R]
    {m g : ℕ} (B : AddBuilder R St) (p : Program σ m g) (hfan : p.FanInAtMost 2)
    (lp : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → R)
    (o : Wire m g) (S₀ : St) (h0 : B.HasWire S₀ 0 1) (h1 : B.HasWire S₀ 1 1)
    (G_step L_step : ℕ)
    (termStep : ∀ (S : St) (j : Fin g) (k : Fin (σ.Arity (p.lines j).op)) (dj : ℕ),
      B.Extends S₀ S → 0 < pathCountTo p o (.gate j) →
      B.HasWire S (trueAdjTo p lp o (.gate j)) dj →
      ∃ S' : St, B.size S' ≤ B.size S + G_step ∧ B.Extends S S' ∧
        B.HasWire S' (trueAdjTo p lp o (.gate j) * lp j k)
          (max dj (p.wireDepths o) + L_step)) :
    let D := p.wireDepths o
    ∃ S_fin : St,
      B.size S_fin ≤ B.size S₀ + (G_step + 1) * (2 * g) ∧
      B.Extends S₀ S_fin ∧
      ∀ i : Fin m, B.HasWire S_fin (trueAdjTo p lp o (.input i)) ((L_step + 3) * D + 1) := by
  classical
  intro D
  let Bstep := 2 ^ (L_step + 1)
  have hBstep_pos : 1 ≤ Bstep := Nat.one_le_pow _ _ (by decide)
  -- Active consumer slots `(j, k)` reading wire `w` with `pathCountTo p o (.gate j) > 0`.
  let allSlots : List (Σ j : Fin g, Fin (σ.Arity (p.lines j).op)) :=
    (List.finRange g).flatMap fun j =>
      (List.finRange (σ.Arity (p.lines j).op)).map fun k => ⟨j, k⟩
  have hallSlots_len : allSlots.length ≤ 2 * g := by
    have hsum : allSlots.length = ∑ j : Fin g, σ.Arity (p.lines j).op := by
      simp only [allSlots, List.length_flatMap, List.length_map, List.length_finRange]
      rw [← Fin.sum_univ_def]
    rw [hsum]
    calc ∑ j : Fin g, σ.Arity (p.lines j).op
        ≤ ∑ _j : Fin g, 2 := Finset.sum_le_sum fun j _ => fanInAtMost_lines p 2 hfan j
      _ = 2 * g := by simp [mul_comm]
  let activeFor (w : Wire m g) : List (Σ j : Fin g, Fin (σ.Arity (p.lines j).op)) :=
    allSlots.filter fun s => decide ((p.lines s.1).wires s.2 = w ∧ 0 < pathCountTo p o (.gate s.1))
  -- Synthesis step for a single wire `w`, assuming all strictly later gates already satisfy
  -- the depth invariant.
  have hWireStep : ∀ (S : St) (w : Wire m g), B.Extends S₀ S →
      (∀ j : Fin g, wireIdx w < wireIdx (.gate (inputCount := m) j) →
        0 < pathCountTo p o (.gate j) →
        ∃ dj : ℕ, B.HasWire S (trueAdjTo p lp o (.gate j)) dj ∧
          2 ^ dj ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate j)) *
            pathCountTo p o (.gate j)) →
      ∃ (S' : St) (dw : ℕ),
        B.size S' ≤ B.size S + (G_step + 1) * (activeFor w).length ∧
        B.Extends S S' ∧
        B.HasWire S' (trueAdjTo p lp o w) dw ∧
        (0 < pathCountTo p o w →
          2 ^ dw ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths w) * pathCountTo p o w) ∧
        (pathCountTo p o w = 0 → dw ≤ 1) := by
    intro S w hS₀S hLater
    by_cases hpc0 : pathCountTo p o w = 0
    · refine ⟨S, 1, by simp, B.extends_refl S, ?_, fun h => by omega, fun _ => le_rfl⟩
      rw [trueAdjTo_eq_zero_of_pathCountTo_zero p lp o w hpc0]
      exact B.hasWire_extends hS₀S h0
    · have hpc_pos : 0 < pathCountTo p o w := Nat.pos_of_ne_zero hpc0
      by_cases hwo : w = o
      · subst hwo
        refine ⟨S, 1, by simp, B.extends_refl S, ?_, fun _ => ?_, fun h => by omega⟩
        · rw [trueAdjTo_self]; exact B.hasWire_extends hS₀S h1
        · rw [pathCountTo, trueAdjTo_self, mul_one]
          have h1le : 1 ≤ Bstep ^ (D - p.wireDepths w) := Nat.one_le_pow _ _ hBstep_pos
          have h2le : 2 ^ 1 ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          calc 2 ^ 1 ≤ 2 ^ (D + 1) := h2le
            _ = 2 ^ (D + 1) * 1 := (mul_one _).symm
            _ ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths w) := Nat.mul_le_mul_left _ h1le
      · -- `w ≠ o` and `pathCountTo p o w > 0`: build active consumer terms, then Huffman sum.
        let L := activeFor w
        -- Build all terms `(trueAdjTo p lp o (.gate s.1) * lp s.1 s.2, termDepth)` in `S`.
        have hBuildTerms : ∀ (slots : List (Σ j : Fin g, Fin (σ.Arity (p.lines j).op))),
            (∀ s ∈ slots, (p.lines s.1).wires s.2 = w ∧ 0 < pathCountTo p o (.gate s.1)) →
            ∃ (S₁ : St) (terms : List (R × ℕ)),
              B.size S₁ ≤ B.size S + G_step * slots.length ∧
              B.Extends S S₁ ∧
              terms.length = slots.length ∧
              (terms.map Prod.fst).sum =
                (slots.map fun s => trueAdjTo p lp o (.gate s.1) * lp s.1 s.2).sum ∧
              (∀ t ∈ terms, B.HasWire S₁ t.1 t.2) ∧
              (terms.map fun t => 2 ^ t.2).sum ≤
                2 ^ L_step * 2 ^ (D + 1) *
                  (slots.map fun s => Bstep ^ (D - p.wireDepths (.gate s.1)) *
                    pathCountTo p o (.gate s.1)).sum := by
          intro slots
          induction slots with
          | nil =>
            intro _
            exact ⟨S, [], by simp, B.extends_refl S, rfl, rfl, fun _ h => by simp at h, by simp⟩
          | cons s ss ihs =>
            intro hss
            obtain ⟨hs_wire, hs_pos⟩ := hss s List.mem_cons_self
            obtain ⟨S₁, terms, hs₁, he₁, hlen₁, hsum₁, hwire₁, hpow₁⟩ :=
              ihs fun s' hs' => hss s' (List.mem_cons_of_mem s hs')
            have hidx_lt : wireIdx w < wireIdx (.gate (inputCount := m) s.1) := by
              rw [← hs_wire]; exact lines_wires_idx_lt p s.1 s.2
            obtain ⟨dj, hdj_wire, hdj_pow⟩ := hLater s.1 hidx_lt hs_pos
            obtain ⟨S₂, hs₂, he₂, hterm⟩ := termStep S₁ s.1 s.2 dj (B.extends_trans hS₀S he₁)
              hs_pos (B.hasWire_extends he₁ hdj_wire)
            let dterm := max dj D + L_step
            have h2dterm : 2 ^ dterm ≤
                2 ^ L_step * (2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate s.1)) *
                  pathCountTo p o (.gate s.1)) := by
              have hD_le : 2 ^ D ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate s.1)) *
                  pathCountTo p o (.gate s.1) := by
                have h1 : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                have h2 : 1 ≤ Bstep ^ (D - p.wireDepths (.gate s.1)) *
                    pathCountTo p o (.gate s.1) :=
                  Nat.mul_pos (Nat.pow_pos hBstep_pos) hs_pos
                calc 2 ^ D ≤ 2 ^ (D + 1) := h1
                  _ = 2 ^ (D + 1) * 1 := (mul_one _).symm
                  _ ≤ 2 ^ (D + 1) * (Bstep ^ (D - p.wireDepths (.gate s.1)) *
                        pathCountTo p o (.gate s.1)) := Nat.mul_le_mul_left _ h2
                  _ = 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate s.1)) *
                        pathCountTo p o (.gate s.1) := by ring
              have hmax_pow : 2 ^ max dj D ≤
                  2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate s.1)) *
                    pathCountTo p o (.gate s.1) := by
                rcases le_total dj D with hle | hle
                · rw [Nat.max_eq_right hle]; exact hD_le
                · rw [Nat.max_eq_left hle]; exact hdj_pow
              dsimp only [dterm]
              rw [pow_add, mul_comm]
              exact Nat.mul_le_mul_left (2 ^ L_step) hmax_pow
            refine ⟨S₂, (trueAdjTo p lp o (.gate s.1) * lp s.1 s.2, dterm) :: terms, ?_,
              B.extends_trans he₁ he₂, by simp [hlen₁], by simp [hsum₁], ?_, ?_⟩
            · simp only [List.length_cons, Nat.mul_succ]; omega
            · intro t ht
              rw [List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact hterm
              · exact B.hasWire_extends he₂ (hwire₁ t ht)
            · simp only [List.map_cons, List.sum_cons, mul_add]
              have h2' : 2 ^ dterm ≤ 2 ^ L_step * 2 ^ (D + 1) *
                  (Bstep ^ (D - p.wireDepths (.gate s.1)) * pathCountTo p o (.gate s.1)) := by
                have := h2dterm; ring_nf at this ⊢; exact this
              exact Nat.add_le_add h2' hpow₁
        have hL_ok : ∀ s ∈ L, (p.lines s.1).wires s.2 = w ∧ 0 < pathCountTo p o (.gate s.1) := by
          intro s hs
          have h := (List.mem_filter.mp hs).2
          simpa using h
        -- Check `L` matches the exact sum of `pathCountTo` and `trueAdjTo`.
        have hall_sum : ∀ {α : Type} [AddCommMonoid α]
            (f : (j : Fin g) → Fin (σ.Arity (p.lines j).op) → α),
            (∀ j k, pathCountTo p o (.gate j) = 0 → f j k = 0) →
            (L.map fun s => f s.1 s.2).sum =
              ∑ j : Fin g, ∑ k : Fin (σ.Arity (p.lines j).op),
                if (p.lines j).wires k = w then f j k else 0 := by
          intro α _ f hf0
          have hfilt : ∀ (K : List (Σ j : Fin g, Fin (σ.Arity (p.lines j).op)))
              (P : (Σ j : Fin g, Fin (σ.Arity (p.lines j).op)) → Bool)
              (G : (Σ j : Fin g, Fin (σ.Arity (p.lines j).op)) → α),
              ((K.filter P).map G).sum = (K.map fun s => if P s then G s else 0).sum := by
            intro K P G
            induction K with
            | nil => simp
            | cons a as ihK =>
              cases hPa : P a <;> simp [hPa, ihK]
          rw [show L = allSlots.filter _ from rfl, hfilt]
          have hmap_flat : ∀ (J : List (Fin g)),
              ((J.flatMap fun j =>
                  (List.finRange (σ.Arity (p.lines j).op)).map fun k => (⟨j, k⟩ : Σ j, _)).map
                fun s => if decide ((p.lines s.1).wires s.2 = w ∧ 0 < pathCountTo p o (.gate s.1))
                  then f s.1 s.2 else 0).sum =
              (J.map fun j => ∑ k : Fin (σ.Arity (p.lines j).op),
                if (p.lines j).wires k = w then f j k else 0).sum := by
            intro J
            induction J with
            | nil => simp
            | cons j js ihJ =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, ihJ]
              congr 1
              rw [List.map_map, Fin.sum_univ_def]
              have hfn : ((fun s : Σ j : Fin g, Fin (σ.Arity (p.lines j).op) =>
                    if decide ((p.lines s.1).wires s.2 = w ∧ 0 < pathCountTo p o (.gate s.1))
                    then f s.1 s.2 else 0) ∘ fun k => ⟨j, k⟩) =
                  fun k => if (p.lines j).wires k = w then f j k else 0 := by
                funext k
                dsimp only [Function.comp_apply]
                by_cases hw : (p.lines j).wires k = w
                · by_cases hp : 0 < pathCountTo p o (.gate j)
                  · simp [hw, hp]
                  · have hp0 : pathCountTo p o (.gate j) = 0 := by omega
                    simp [hw, hp, hf0 j k hp0]
                · simp [hw]
              rw [hfn]
          rw [hmap_flat, ← Fin.sum_univ_def]
        have hL_pc : (L.map fun s => pathCountTo p o (.gate s.1)).sum = pathCountTo p o w := by
          rw [hall_sum (fun j _ => pathCountTo p o (.gate j)) (fun _ _ h => h)]
          have hrev := trueAdjTo_eq_sum_consumers (R := ℕ) p (fun _ _ => 1) o w
          simp only [mul_one, hwo, ite_false, zero_add] at hrev
          exact hrev.symm
        have hL_adj : (L.map fun s => trueAdjTo p lp o (.gate s.1) * lp s.1 s.2).sum =
            trueAdjTo p lp o w := by
          rw [hall_sum (fun j k => trueAdjTo p lp o (.gate j) * lp j k)
            (fun j k h0 => by rw [trueAdjTo_eq_zero_of_pathCountTo_zero p lp o (.gate j) h0,
              zero_mul])]
          have hrev := trueAdjTo_eq_sum_consumers p lp o w
          simp only [hwo, ite_false, zero_add] at hrev
          exact hrev.symm
        have hLne : L ≠ [] := by
          intro hnil
          rw [hnil, List.map_nil, List.sum_nil] at hL_pc
          omega
        obtain ⟨S₁, terms, hs₁, he₁, hlen_t, hsum_t, hwire_t, hpow_t⟩ := hBuildTerms L hL_ok
        have hterms_ne : terms ≠ [] := fun h => hLne (List.eq_nil_of_length_eq_zero (by
          rw [← hlen_t, h]; rfl))
        obtain ⟨S₂, dw, hs₂, he₂, hw₂, hpow₂⟩ := huffman_sum_exists B S₁ terms hterms_ne hwire_t
        refine ⟨S₂, dw, ?_, B.extends_trans he₁ he₂, ?_, fun _ => ?_, fun h => by omega⟩
        · have : terms.length - 1 ≤ L.length := by omega
          have : (G_step + 1) * L.length = G_step * L.length + L.length := by ring
          dsimp only [L] at *; omega
        · rwa [hsum_t, hL_adj] at hw₂
        · -- Every `s ∈ L` has `p.wireDepths w < p.wireDepths (.gate s.1) ≤ D`, so
          -- `Bstep * Bstep ^ (D - wireDepths (.gate s.1)) ≤ Bstep ^ (D - wireDepths w)`!
          have hstep_sum : Bstep * (L.map fun s => Bstep ^ (D - p.wireDepths (.gate s.1)) *
              pathCountTo p o (.gate s.1)).sum ≤
              Bstep ^ (D - p.wireDepths w) * (L.map fun s => pathCountTo p o (.gate s.1)).sum := by
            have hgen_sum : ∀ (K : List (Σ j : Fin g, Fin (σ.Arity (p.lines j).op))),
                (∀ s ∈ K, (p.lines s.1).wires s.2 = w ∧ 0 < pathCountTo p o (.gate s.1)) →
                Bstep * (K.map fun s => Bstep ^ (D - p.wireDepths (.gate s.1)) *
                  pathCountTo p o (.gate s.1)).sum ≤
                Bstep ^ (D - p.wireDepths w) *
                  (K.map fun s => pathCountTo p o (.gate s.1)).sum := by
              intro K
              induction K with
              | nil => intro _; simp
              | cons s ss ihK =>
                intro hK
                obtain ⟨hsw, hsp⟩ := hK s List.mem_cons_self
                have hdep_lt : p.wireDepths w < p.wireDepths (.gate s.1) := by
                  rw [← hsw]; exact lines_wireDepths_lt p s.1 s.2
                have hdep_leD : p.wireDepths (.gate s.1) ≤ D := by
                  by_contra hgt; push Not at hgt
                  have h0 := trueAdjTo_eq_zero_of_depth_lt (R := ℕ) p (fun _ _ => 1) o
                    (.gate s.1) hgt
                  change 0 < trueAdjTo (R := ℕ) p (fun _ _ => 1) o (.gate s.1) at hsp
                  rw [h0] at hsp; exact Nat.lt_irrefl 0 hsp
                have hexp : D - p.wireDepths (.gate s.1) + 1 ≤ D - p.wireDepths w := by omega
                have hpow_le : Bstep * Bstep ^ (D - p.wireDepths (.gate s.1)) ≤
                    Bstep ^ (D - p.wireDepths w) := by
                  rw [mul_comm, ← pow_succ]
                  exact Nat.pow_le_pow_right hBstep_pos hexp
                simp only [List.map_cons, List.sum_cons, mul_add]
                refine Nat.add_le_add ?_ (ihK fun s' hs' => hK s' (List.mem_cons_of_mem s hs'))
                calc Bstep * (Bstep ^ (D - p.wireDepths (.gate s.1)) * pathCountTo p o (.gate s.1))
                    = (Bstep * Bstep ^ (D - p.wireDepths (.gate s.1))) *
                        pathCountTo p o (.gate s.1) := by ring
                  _ ≤ Bstep ^ (D - p.wireDepths w) * pathCountTo p o (.gate s.1) :=
                      Nat.mul_le_mul_right _ hpow_le
            exact hgen_sum L hL_ok
          have h2L : 2 * 2 ^ L_step = Bstep := by dsimp only [Bstep]; rw [pow_succ, mul_comm]
          calc 2 ^ dw
              ≤ 2 * (terms.map fun t => 2 ^ t.2).sum := hpow₂
            _ ≤ 2 * (2 ^ L_step * 2 ^ (D + 1) *
                  (L.map fun s => Bstep ^ (D - p.wireDepths (.gate s.1)) *
                    pathCountTo p o (.gate s.1)).sum) := Nat.mul_le_mul_left 2 hpow_t
            _ = 2 ^ (D + 1) * (Bstep * (L.map fun s => Bstep ^ (D - p.wireDepths (.gate s.1)) *
                  pathCountTo p o (.gate s.1)).sum) := by
                rw [← h2L]; ring
            _ ≤ 2 ^ (D + 1) * (Bstep ^ (D - p.wireDepths w) *
                  (L.map fun s => pathCountTo p o (.gate s.1)).sum) :=
                Nat.mul_le_mul_left _ hstep_sum
            _ = 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths w) * pathCountTo p o w := by
                rw [hL_pc]; ring
  -- Phase 1: Synthesize all gate adjoints in reverse order `g - 1, …, 0`.
  have hGates : ∀ r : ℕ, r ≤ g →
      ∃ S : St,
        B.size S ≤ B.size S₀ + (G_step + 1) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin g => g - r ≤ j.val),
            (activeFor (.gate j)).length) ∧
        B.Extends S₀ S ∧
        ∀ j : Fin g, g - r ≤ j.val → 0 < pathCountTo p o (.gate j) →
          ∃ dj : ℕ, B.HasWire S (trueAdjTo p lp o (.gate j)) dj ∧
            2 ^ dj ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate j)) *
              pathCountTo p o (.gate j) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨S₀, by simp, B.extends_refl S₀, fun j hj => by omega⟩
    | succ r ihr =>
      obtain ⟨S, hs, he, hdone⟩ := ihr (by omega)
      let j₀ : Fin g := ⟨g - (r + 1), by omega⟩
      have hLater : ∀ j : Fin g,
          wireIdx (.gate (inputCount := m) j₀) < wireIdx (.gate (inputCount := m) j) →
          0 < pathCountTo p o (.gate j) →
          ∃ dj : ℕ, B.HasWire S (trueAdjTo p lp o (.gate j)) dj ∧
            2 ^ dj ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate j)) *
              pathCountTo p o (.gate j) := by
        intro j hlt hpos; simp only [wireIdx, j₀] at hlt; exact hdone j (by omega) hpos
      obtain ⟨S', dj₀, hs', he', hw', hpow', -⟩ := hWireStep S (.gate j₀) he hLater
      refine ⟨S', ?_, B.extends_trans he he', fun j hj hpos => ?_⟩
      · have hfilt_eq : Finset.univ.filter (fun j : Fin g => g - (r + 1) ≤ j.val) =
            insert j₀ (Finset.univ.filter (fun j : Fin g => g - r ≤ j.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin g => g - r ≤ j.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]; omega
        rw [hfilt_eq, Finset.sum_insert hnotmem, mul_add]; omega
      · by_cases hjeq : j = j₀
        · subst hjeq; exact ⟨dj₀, hw', hpow' hpos⟩
        · obtain ⟨dj, hdj_w, hdj_p⟩ := hdone j (by
            have : j.val ≠ j₀.val := fun h => hjeq (Fin.ext h); dsimp only [j₀] at this; omega) hpos
          exact ⟨dj, B.hasWire_extends he' hdj_w, hdj_p⟩
  obtain ⟨S_gates, hSg_size, hSg_ext, hSg_done⟩ := hGates g le_rfl
  have hInputs : ∀ k : ℕ, k ≤ m →
      ∃ S : St,
        B.size S ≤ B.size S_gates + (G_step + 1) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
            (activeFor (.input i)).length) ∧
        B.Extends S_gates S ∧
        ∀ i : Fin m, i.val < k →
          B.HasWire S (trueAdjTo p lp o (.input i)) ((L_step + 3) * D + 1) := by
    intro k hk
    induction k with
    | zero => exact ⟨S_gates, by simp, B.extends_refl S_gates, fun i hi => by omega⟩
    | succ k ihk =>
      obtain ⟨S, hs, he, hdone⟩ := ihk (by omega)
      let i₀ : Fin m := ⟨k, hk⟩
      have hLater : ∀ j : Fin g,
          wireIdx (.input (gateCount := g) i₀) < wireIdx (.gate (inputCount := m) j) →
          0 < pathCountTo p o (.gate j) →
          ∃ dj : ℕ, B.HasWire S (trueAdjTo p lp o (.gate j)) dj ∧
            2 ^ dj ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.gate j)) *
              pathCountTo p o (.gate j) := fun j _ hpos => by
        obtain ⟨dj, hdj_w, hdj_p⟩ := hSg_done j (by omega) hpos
        exact ⟨dj, B.hasWire_extends he hdj_w, hdj_p⟩
      obtain ⟨S', di₀, hs', he', hw', hpow', hzero'⟩ :=
        hWireStep S (.input i₀) (B.extends_trans hSg_ext he) hLater
      have hdi₀_le : di₀ ≤ (L_step + 3) * D + 1 := by
        by_cases hpc0 : pathCountTo p o (.input i₀) = 0
        · have := hzero' hpc0; omega
        · have hpos : 0 < pathCountTo p o (.input i₀) := Nat.pos_of_ne_zero hpc0
          have hpc_le : pathCountTo p o (.input i₀) ≤ 2 ^ D := by
            have := pathCountTo_le_two_pow p hfan o (.input i₀)
            simpa [D] using this
          have h2le : 2 ^ di₀ ≤ 2 ^ ((L_step + 3) * D + 1) := by
            calc 2 ^ di₀
                ≤ 2 ^ (D + 1) * Bstep ^ (D - p.wireDepths (.input i₀)) *
                    pathCountTo p o (.input i₀) := hpow' hpos
              _ ≤ 2 ^ (D + 1) * Bstep ^ D * 2 ^ D := by
                  have hB : Bstep ^ (D - p.wireDepths (.input i₀)) ≤ Bstep ^ D :=
                    Nat.pow_le_pow_right hBstep_pos (Nat.sub_le _ _)
                  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hB) hpc_le
              _ = 2 ^ ((L_step + 3) * D + 1) := by
                  dsimp only [Bstep]
                  rw [← pow_mul, ← pow_add, ← pow_add]
                  congr 1; ring
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2le
      refine ⟨S', ?_, B.extends_trans he he', fun i hi => ?_⟩
      · have hfilt_eq : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i₀]; omega
        have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m => i.val < k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀]; omega
        rw [hfilt_eq, Finset.sum_insert hnotmem, mul_add]
        omega
      · by_cases hieq : i = i₀
        · subst hieq; exact B.hasWire_mono hw' hdi₀_le
        · exact B.hasWire_extends he' (hdone i (by
            have : i.val ≠ k := fun h => hieq (Fin.ext h); omega))
  obtain ⟨S_fin, hSf_size, hSf_ext, hSf_done⟩ := hInputs m le_rfl
  -- Total active slots across all distinct wires `Wire m g` is at most `allSlots.length ≤ 2 * g`.
  have hTotalSlots :
      (∑ j : Fin g, (activeFor (.gate j)).length) +
        (∑ i : Fin m, (activeFor (.input i)).length) ≤ allSlots.length := by
    let hit (w : Wire m g) (s : Σ j : Fin g, Fin (σ.Arity (p.lines j).op)) : Bool :=
      decide ((p.lines s.1).wires s.2 = w ∧ 0 < pathCountTo p o (.gate s.1))
    suffices hdisj : ∀ K : List (Σ j : Fin g, Fin (σ.Arity (p.lines j).op)),
        (∑ j : Fin g, (K.filter (hit (.gate j))).length) +
          (∑ i : Fin m, (K.filter (hit (.input i))).length) ≤ K.length from hdisj allSlots
    intro K
    induction K with
    | nil => simp
    | cons s ss ihK =>
      have hstep : ∀ w, ((s :: ss).filter (hit w)).length =
          (if hit w s then 1 else 0) + (ss.filter (hit w)).length :=
        fun w => by cases h : hit w s <;> simp [h, add_comm]
      simp_rw [hstep, Finset.sum_add_distrib]
      have hone : (∑ j : Fin g, if hit (.gate j) s then 1 else 0) +
          (∑ i : Fin m, if hit (.input i) s then 1 else 0) ≤ 1 := by
        cases hw : (p.lines s.1).wires s.2 with
        | gate j₀ =>
          have h1 : (∑ i : Fin m, if hit (.input i) s then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [hit, hw]
          have h2 : (∑ j : Fin g, if hit (.gate j) s then 1 else 0) ≤ 1 := by
            rw [Finset.sum_eq_single j₀]
            · split_ifs <;> omega
            · intro j _ hne; simp [hit, hw, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          omega
        | input i₀ =>
          have h1 : (∑ j : Fin g, if hit (.gate j) s then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hit, hw]
          have h2 : (∑ i : Fin m, if hit (.input i) s then 1 else 0) ≤ 1 := by
            rw [Finset.sum_eq_single i₀]
            · split_ifs <;> omega
            · intro i _ hne; simp [hit, hw, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          omega
      rw [List.length_cons]; omega
  have hfg : Finset.univ.filter (fun j : Fin g => g - g ≤ j.val) = Finset.univ := by ext j; simp
  have hfi : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by ext i; simp
  rw [hfg] at hSg_size; rw [hfi] at hSf_size
  refine ⟨S_fin, ?_, B.extends_trans hSg_ext hSf_ext, fun i => hSf_done i i.isLt⟩
  have hmul := Nat.mul_le_mul_left (G_step + 1) (hTotalSlots.trans hallSlots_len)
  rw [mul_add] at hmul; omega

private theorem prog_gate_extends {σ : Signature} {R : Type*} {m g : ℕ}
    (I : Interpretation σ R) (xs : Fin m → R) (p : Program σ m g) (line : Line σ m g)
    {f : R} {d : ℕ} (h : ∃ w : Wire m g, p.trace I xs w = f ∧ p.wireDepths w ≤ d) :
    ∃ w : Wire m (g + 1), (p.gate line).trace I xs w = f ∧ (p.gate line).wireDepths w ≤ d := by
  obtain ⟨w, hw, hd⟩ := h
  exact ⟨w.castSucc, by simpa [Program.trace_gate_castSucc] using hw, by simpa using hd⟩

private theorem prog_gate_depth_binary {σ : Signature} {m g : ℕ}
    (p : Program σ m g) {op : σ.Op} (h2 : σ.Arity op = 2) {w₁ w₂ : Wire m g} {d₁ d₂ : ℕ}
    (hd₁ : p.wireDepths w₁ ≤ d₁) (hd₂ : p.wireDepths w₂ ≤ d₂) :
    (p.gate (⟨op, h2 ▸ ![w₁, w₂]⟩ : Line σ m g)).wireDepths (.gate (Fin.last g)) ≤
      max d₁ d₂ + 1 := by
  simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
  refine (Line.depth_le_add_one_iff _ p.wireDepths).mpr fun j => ?_
  have hgen : ∀ (n : ℕ) (hn : n = 2) (j : Fin n),
      p.wireDepths ((hn ▸ ![w₁, w₂] : Fin n → Wire m g) j) ≤ max d₁ d₂ := by
    intro n hn; subst hn; intro j
    fin_cases j
    · exact hd₁.trans (le_max_left d₁ d₂)
    · exact hd₂.trans (le_max_right d₁ d₂)
  exact hgen (σ.Arity op) h2 j

/-! ### Polynomial Circuit Gradient (`arithSignature α`, `ℚ` and `SignConst`) -/

private structure PolyProg (α : Type*) (m : ℕ) where
  size : ℕ
  prog : Program (arithSignature α) m size

private def polyAddBuilder {α : Type*} (toQ : α → ℚ) (m : ℕ) :
    AddBuilder (MvPolynomial (Fin m) ℚ) (PolyProg α m) where
  size P := P.size
  Extends P₁ P₂ := ∀ f d,
    (∃ w : Wire m P₁.size, P₁.prog.trace (arithInterpretationWith α (C ∘ toQ)) X w = f ∧
      P₁.prog.wireDepths w ≤ d) →
    (∃ w : Wire m P₂.size, P₂.prog.trace (arithInterpretationWith α (C ∘ toQ)) X w = f ∧
      P₂.prog.wireDepths w ≤ d)
  extends_refl _ _ _ h := h
  extends_trans h₁ h₂ f d h := h₂ f d (h₁ f d h)
  HasWire P f d := ∃ w : Wire m P.size,
    P.prog.trace (arithInterpretationWith α (C ∘ toQ)) X w = f ∧ P.prog.wireDepths w ≤ d
  hasWire_mono := fun ⟨w, hw, hd⟩ hle => ⟨w, hw, hd.trans hle⟩
  hasWire_extends he h := he _ _ h
  pushAdd P f₁ f₂ d₁ d₂ := fun ⟨w₁, hw₁, hd₁⟩ ⟨w₂, hw₂, hd₂⟩ =>
    ⟨⟨P.size + 1, P.prog.gate ⟨.add, ![w₁, w₂]⟩⟩, rfl,
      fun _ _ => prog_gate_extends _ _ P.prog _,
      ⟨.gate (Fin.last P.size), by
        rw [DepthProg.program_trace_gate_last]; exact congrArg₂ (· + ·) hw₁ hw₂,
        prog_gate_depth_binary P.prog rfl hd₁ hd₂⟩⟩

private theorem poly_push_const {α : Type*} (toQ : α → ℚ) {m : ℕ} (P : PolyProg α m) (a : α) :
    let B := polyAddBuilder toQ m
    ∃ P' : PolyProg α m, P'.size = P.size + 1 ∧ B.Extends P P' ∧ B.HasWire P' (C (toQ a)) 1 :=
  ⟨⟨P.size + 1, P.prog.gate ⟨.const a, Fin.elim0⟩⟩, rfl, fun _ _ => prog_gate_extends _ _ P.prog _,
    ⟨.gate (Fin.last P.size), by rw [DepthProg.program_trace_gate_last]; rfl, by
      simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
      exact (Line.depth_le_add_one_iff _ P.prog.wireDepths).mpr fun j => j.elim0⟩⟩

private theorem poly_push_mul {α : Type*} (toQ : α → ℚ) {m : ℕ} (P : PolyProg α m)
    {f₁ f₂ : MvPolynomial (Fin m) ℚ} {d₁ d₂ : ℕ}
    (h₁ : (polyAddBuilder toQ m).HasWire P f₁ d₁)
    (h₂ : (polyAddBuilder toQ m).HasWire P f₂ d₂) :
    let B := polyAddBuilder toQ m
    ∃ P' : PolyProg α m, P'.size = P.size + 1 ∧ B.Extends P P' ∧
      B.HasWire P' (f₁ * f₂) (max d₁ d₂ + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁; obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  exact ⟨⟨P.size + 1, P.prog.gate ⟨.mul, ![w₁, w₂]⟩⟩, rfl,
    fun _ _ => prog_gate_extends _ _ P.prog _,
    ⟨.gate (Fin.last P.size), by
      rw [DepthProg.program_trace_gate_last]; exact congrArg₂ (· * ·) hw₁ hw₂,
      prog_gate_depth_binary P.prog rfl hd₁ hd₂⟩⟩

private noncomputable def polyLineLP {α : Type*} (toQ : α → ℚ) {m g : ℕ}
    (p : Program (arithSignature α) m g) :
    (l : Line (arithSignature α) m g) → Fin ((arithSignature α).Arity l.op) →
      MvPolynomial (Fin m) ℚ
  | ⟨.const _, _⟩ => Fin.elim0
  | ⟨.add, _⟩ => fun _ => 1
  | ⟨.mul, ws⟩ => fun k =>
      let I := arithInterpretationWith α (C (σ := Fin m) ∘ toQ)
      if k = 0 then p.trace I X (ws 1) else p.trace I X (ws 0)

private theorem polyLineLP_chain {α : Type*} (toQ : α → ℚ) {m g : ℕ}
    (p : Program (arithSignature α) m g) (i : Fin m) (l : Line (arithSignature α) m g) :
    let I := arithInterpretationWith α (C (σ := Fin m) ∘ toQ)
    pderiv i (l.eval I X (p.eval I X)) =
      ∑ k : Fin ((arithSignature α).Arity l.op),
        polyLineLP toQ p l k * pderiv i (p.trace I X (l.wires k)) := by
  rcases l with ⟨op, ws⟩
  cases op with
  | const a =>
    change pderiv i (C (toQ a)) = ∑ k : Fin 0, _
    simp
  | add =>
    change pderiv i (p.trace _ X (ws 0) + p.trace _ X (ws 1)) = ∑ k : Fin 2, _
    rw [map_add, Fin.sum_univ_two]
    simp [polyLineLP]
  | mul =>
    change pderiv i (p.trace _ X (ws 0) * p.trace _ X (ws 1)) = ∑ k : Fin 2, _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Fin.sum_univ_two]
    simp [polyLineLP]; ring

/-- Generic linear-size (`≤ 5 * c.size + 2`) and linear-depth (`≤ 4 * c.depth + 2`) Baur–Strassen /
Morgenstern gradient synthesis for `Circuit (arithSignature α) m 1` (works for both `α = ℚ` and
`α = SignConst`). -/
private theorem thm_part_der_arith_gen {α : Type*} (toQ : α → ℚ) (c0 c1 : α)
    (hc0 : toQ c0 = 0) (hc1 : toQ c1 = 1) {m : ℕ} (c : Circuit (arithSignature α) m 1) :
    ∃ c' : Circuit (arithSignature α) m (m + 1),
      c'.size ≤ 5 * c.size + 2 ∧
      c'.depth ≤ 4 * c.depth + 2 ∧
      c'.eval (arithInterpretationWith α (C ∘ toQ)) X 0 =
        c.eval (arithInterpretationWith α (C ∘ toQ)) X 0 ∧
      ∀ i : Fin m, c'.eval (arithInterpretationWith α (C ∘ toQ)) X i.succ =
        pderiv i (c.eval (arithInterpretationWith α (C ∘ toQ)) X 0) := by
  let B := polyAddBuilder toQ m
  let I := arithInterpretationWith α (C (σ := Fin m) ∘ toQ)
  let p := c.program
  let o := c.outputs 0
  have hfan : p.FanInAtMost 2 := by
    have h : ∀ {g : ℕ} (q : Program (arithSignature α) m g), q.FanInAtMost 2 := by
      intro g q
      induction q with
      | empty => trivial
      | gate q l ih => refine ⟨ih, ?_⟩; cases l.op <;> simp [ArithOp.arity]
    exact h p
  let P_init : PolyProg α m := ⟨c.size, p⟩
  obtain ⟨P₁, hs₁, he₁, hw0⟩ := poly_push_const toQ P_init c0
  obtain ⟨P₀, hs₀, he₀, hw1⟩ := poly_push_const toQ P₁ c1
  have hw0' : B.HasWire P₀ 0 1 := by
    rw [hc0, map_zero] at hw0; exact B.hasWire_extends he₀ hw0
  have hw1' : B.HasWire P₀ 1 1 := by
    rw [hc1, map_one] at hw1; exact hw1
  have hOrig : ∀ w : Wire m c.size, B.HasWire P₀ (p.trace I X w) (p.wireDepths w) :=
    fun w => B.hasWire_extends (B.extends_trans he₁ he₀) ⟨w, rfl, le_rfl⟩
  let lp := fun j => polyLineLP toQ p (p.lines j)
  have hterm : ∀ (S : PolyProg α m) (j : Fin c.size)
      (k : Fin ((arithSignature α).Arity (p.lines j).op)) (dj : ℕ),
      B.Extends P₀ S → 0 < pathCountTo p o (.gate j) →
      B.HasWire S (trueAdjTo p lp o (.gate j)) dj →
      ∃ S' : PolyProg α m, B.size S' ≤ B.size S + 1 ∧ B.Extends S S' ∧
        B.HasWire S' (trueAdjTo p lp o (.gate j) * lp j k) (max dj (p.wireDepths o) + 1) := by
    intro S j k dj hP₀S hpos hadj
    have hdep_le : p.wireDepths (.gate j) ≤ p.wireDepths o := by
      by_contra hgt; push Not at hgt
      have h0 := trueAdjTo_eq_zero_of_depth_lt (R := ℕ) p (fun _ _ => 1) o (.gate j) hgt
      change 0 < trueAdjTo (R := ℕ) p (fun _ _ => 1) o (.gate j) at hpos
      rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
    have hstep_line : ∀ (l : Line (arithSignature α) m c.size) (hl : p.lines j = l)
        (k : Fin ((arithSignature α).Arity l.op)),
        ∃ S' : PolyProg α m, B.size S' ≤ B.size S + 1 ∧ B.Extends S S' ∧
          B.HasWire S' (trueAdjTo p lp o (.gate j) * polyLineLP toQ p l k)
            (max dj (p.wireDepths o) + 1) := by
      rintro ⟨op, ws⟩ hl k
      cases op with
      | const _ => exact k.elim0
      | add =>
        simp only [polyLineLP, mul_one]
        exact ⟨S, le_add_right le_rfl, B.extends_refl S, B.hasWire_mono hadj (by omega)⟩
      | mul =>
        let r : Fin 2 := if k = 0 then 1 else 0
        have hdep_r : p.wireDepths (ws r) ≤ p.wireDepths o := by
          have hlt := lines_wireDepths_lt p j
            (congrArg (fun l => Fin ((arithSignature α).Arity l.op)) hl.symm ▸ r)
          rw [line_wires_cast_symm hl r] at hlt
          exact hlt.le.trans hdep_le
        have hwr_S : B.HasWire S (p.trace I X (ws r)) (p.wireDepths o) :=
          B.hasWire_mono (B.hasWire_extends hP₀S (hOrig (ws r))) hdep_r
        obtain ⟨S', hs', he', hmul⟩ := poly_push_mul toQ S hadj hwr_S
        have hlp_eq : polyLineLP toQ p ⟨.mul, ws⟩ k = p.trace I X (ws r) := by
          dsimp only [polyLineLP, r]; split_ifs <;> rfl
        rw [hlp_eq]
        exact ⟨S', by dsimp only [B, polyAddBuilder]; omega, he', hmul⟩
    exact hstep_line (p.lines j) rfl k
  obtain ⟨S_fin, hSf_size, hSf_ext, hSf_inputs⟩ :=
    reverse_mode_synthesize B p hfan lp o P₀ hw0' hw1' 1 1 hterm
  have hD_le : p.wireDepths o ≤ c.depth := (Circuit.depth_le_iff c).mp le_rfl 0
  obtain ⟨w_out, hw_out, hd_out⟩ := B.hasWire_mono (B.hasWire_extends hSf_ext (hOrig o))
    (by omega : p.wireDepths o ≤ 4 * c.depth + 2)
  have hgrad_wire : ∀ i : Fin m,
      B.HasWire S_fin (pderiv i (p.trace I X o)) (4 * c.depth + 2) := by
    intro i
    have hchain := forward_chain_rule p I X lp (pderiv i) (fun j => by
      change pderiv i (p.eval I X j) = _
      rw [← p.lines_eval I X j]; exact polyLineLP_chain toQ p i (p.lines j)) o
    have hpd_eq : pderiv i (p.trace I X o) = trueAdjTo p lp o (.input i) := by
      rw [hchain, Finset.sum_eq_single i]
      · rw [pderiv_X_self, mul_one]
      · intro r _ hne; rw [pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hpd_eq]; exact B.hasWire_mono (hSf_inputs i) (by omega)
  choose w_pd hw_pd hd_pd using hgrad_wire
  let outs : Fin (m + 1) → Wire m S_fin.size := Fin.cases w_out w_pd
  refine ⟨⟨S_fin.prog, outs⟩, ?_, ?_, hw_out, fun i => hw_pd i⟩
  · change S_fin.size ≤ 5 * c.size + 2
    dsimp only [B, polyAddBuilder, P_init] at hSf_size hs₁ hs₀; omega
  · rw [Circuit.depth_le_iff]
    intro k; induction k using Fin.cases with | zero => exact hd_out | succ i => exact hd_pd i

/-- **Theorem 6 (`thm:part-der`, polynomial version over `ℚ`)**: For any polynomial circuit `c` over
`ℚ[x₁, …, xₘ]` computing `f`, there exists a circuit `c'` of size `≤ 5 * c.size + 2` and depth
`≤ 4 * c.depth + 2` computing `(f, ∂₁f, …, ∂ₘf)`. -/
theorem thm_part_der_poly {m : ℕ} (c : Circuit (arithSignature ℚ) m 1) :
    ∃ c' : Circuit (arithSignature ℚ) m (m + 1),
      c'.size ≤ 5 * c.size + 2 ∧
      c'.depth ≤ 4 * c.depth + 2 ∧
      c'.polynomial 0 = c.polynomial 0 ∧
      ∀ i : Fin m, c'.polynomial i.succ = pderiv i (c.polynomial 0) := by
  simpa [Circuit.polynomial, Function.comp_id] using
    thm_part_der_arith_gen (id : ℚ → ℚ) 0 1 rfl rfl c

/-- **Theorem 6 (`thm:part-der`, `SignConst`-restricted polynomial version)**: For any
`SignConst`-constant polynomial circuit `c` computing `f`, there exists a `SignConst`-constant
circuit `c'` of size `≤ 5 * c.size + 2` and depth `≤ 4 * c.depth + 2` computing
`(f, ∂₁f, …, ∂ₘf)`. -/
theorem thm_part_der_sign {m : ℕ} (c : Circuit (arithSignature SignConst) m 1) :
    ∃ c' : Circuit (arithSignature SignConst) m (m + 1),
      c'.size ≤ 5 * c.size + 2 ∧
      c'.depth ≤ 4 * c.depth + 2 ∧
      signCircPoly c' 0 = signCircPoly c 0 ∧
      ∀ i : Fin m, signCircPoly c' i.succ = pderiv i (signCircPoly c 0) := by
  simpa [signCircPoly_eq_eval] using
    thm_part_der_arith_gen SignConst.toRat .zero .one rfl rfl c

/-! ### Rational Circuit Gradient: Theorem 6 (`thm:part-der`, `main.tex:407–409`) -/

private structure RatProg (m : ℕ) where
  size : ℕ
  prog : Program (ratSignature ℚ) m size
  wd : RatProgWellDefined prog

private def ratAddBuilder (m : ℕ) : AddBuilder (RatFun m) (RatProg m) where
  size P := P.size
  Extends P₁ P₂ := ∀ f d,
    (∃ w : Wire m P₁.size, P₁.prog.trace (ratFunInterp m) (ratFunInputs m) w = f ∧
      P₁.prog.wireDepths w ≤ d) →
    (∃ w : Wire m P₂.size, P₂.prog.trace (ratFunInterp m) (ratFunInputs m) w = f ∧
      P₂.prog.wireDepths w ≤ d)
  extends_refl _ _ _ h := h
  extends_trans h₁ h₂ f d h := h₂ f d (h₁ f d h)
  HasWire P f d := ∃ w : Wire m P.size,
    P.prog.trace (ratFunInterp m) (ratFunInputs m) w = f ∧ P.prog.wireDepths w ≤ d
  hasWire_mono := fun ⟨w, hw, hd⟩ hle => ⟨w, hw, hd.trans hle⟩
  hasWire_extends he h := he _ _ h
  pushAdd P f₁ f₂ d₁ d₂ := fun ⟨w₁, hw₁, hd₁⟩ ⟨w₂, hw₂, hd₂⟩ =>
    ⟨⟨P.size + 1, P.prog.gate ⟨.add, ![w₁, w₂]⟩, ⟨P.wd, fun h => by cases h⟩⟩, rfl,
      fun _ _ => prog_gate_extends _ _ P.prog _,
      ⟨.gate (Fin.last P.size), by
        rw [DepthProg.program_trace_gate_last]; exact congrArg₂ (· + ·) hw₁ hw₂,
        prog_gate_depth_binary P.prog rfl hd₁ hd₂⟩⟩

private theorem rat_push_const {m : ℕ} (P : RatProg m) (q : ℚ) :
    let B := ratAddBuilder m
    ∃ P' : RatProg m, P'.size = P.size + 1 ∧ B.Extends P P' ∧
      B.HasWire P' (polyToRatFun m (C q)) 1 :=
  ⟨⟨P.size + 1, P.prog.gate ⟨.const q, Fin.elim0⟩, ⟨P.wd, fun h => by cases h⟩⟩, rfl,
    fun _ _ => prog_gate_extends _ _ P.prog _,
    ⟨.gate (Fin.last P.size), by rw [DepthProg.program_trace_gate_last]; rfl, by
      simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
      exact (Line.depth_le_add_one_iff _ P.prog.wireDepths).mpr fun j => j.elim0⟩⟩

private theorem rat_push_mul {m : ℕ} (P : RatProg m) {f₁ f₂ : RatFun m} {d₁ d₂ : ℕ}
    (h₁ : (ratAddBuilder m).HasWire P f₁ d₁) (h₂ : (ratAddBuilder m).HasWire P f₂ d₂) :
    let B := ratAddBuilder m
    ∃ P' : RatProg m, P'.size = P.size + 1 ∧ B.Extends P P' ∧
      B.HasWire P' (f₁ * f₂) (max d₁ d₂ + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁; obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  exact ⟨⟨P.size + 1, P.prog.gate ⟨.mul, ![w₁, w₂]⟩, ⟨P.wd, fun h => by cases h⟩⟩, rfl,
    fun _ _ => prog_gate_extends _ _ P.prog _,
    ⟨.gate (Fin.last P.size), by
      rw [DepthProg.program_trace_gate_last]; exact congrArg₂ (· * ·) hw₁ hw₂,
      prog_gate_depth_binary P.prog rfl hd₁ hd₂⟩⟩

private theorem rat_push_div {m : ℕ} (P : RatProg m) {f₁ f₂ : RatFun m} {d₁ d₂ : ℕ}
    (h₁ : (ratAddBuilder m).HasWire P f₁ d₁) (h₂ : (ratAddBuilder m).HasWire P f₂ d₂)
    (hf₂ : f₂ ≠ 0) :
    let B := ratAddBuilder m
    ∃ P' : RatProg m, P'.size = P.size + 1 ∧ B.Extends P P' ∧
      B.HasWire P' (f₁ / f₂) (max d₁ d₂ + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁; obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  exact ⟨⟨P.size + 1, P.prog.gate ⟨.div, ![w₁, w₂]⟩, ⟨P.wd, fun _ => by simpa [hw₂] using hf₂⟩⟩,
    rfl, fun _ _ => prog_gate_extends _ _ P.prog _,
    ⟨.gate (Fin.last P.size), by
      rw [DepthProg.program_trace_gate_last]; exact congrArg₂ (· / ·) hw₁ hw₂,
      prog_gate_depth_binary P.prog rfl hd₁ hd₂⟩⟩

private theorem ratProgWellDefined_lines {m : ℕ} :
    ∀ {g : ℕ} (p : Program (ratSignature ℚ) m g), RatProgWellDefined p →
      ∀ (j : Fin g) (ws : Fin 2 → Wire m g), p.lines j = ⟨.div, ws⟩ →
        p.trace (ratFunInterp m) (ratFunInputs m) (ws 1) ≠ 0 := by
  intro g p
  induction p with
  | empty => intro _ j; exact j.elim0
  | @gate g p line ih =>
    rintro ⟨hwdp, hdiv⟩ j ws hline
    induction j using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last] at hline
      rcases line with ⟨op', ws'⟩
      cases op' with
      | div =>
        cases hline
        simpa [Program.trace_gate_castSucc] using hdiv rfl
      | const _ | add | mul => cases hline
    | cast j' =>
      rw [Program.lines_gate_castSucc] at hline
      rcases hl' : p.lines j' with ⟨op', ws'⟩
      rw [hl'] at hline
      cases op' with
      | div =>
        cases hline
        simpa [Program.trace_gate_castSucc] using ih hwdp j' ws' hl'
      | const _ | add | mul => cases hline

private noncomputable def ratLineLP {m g : ℕ} (p : Program (ratSignature ℚ) m g) :
    (l : Line (ratSignature ℚ) m g) → Fin ((ratSignature ℚ).Arity l.op) → RatFun m
  | ⟨.const _, _⟩ => Fin.elim0
  | ⟨.add, _⟩ => fun _ => 1
  | ⟨.mul, ws⟩ => fun k =>
      if k = 0 then p.trace (ratFunInterp m) (ratFunInputs m) (ws 1)
      else p.trace (ratFunInterp m) (ratFunInputs m) (ws 0)
  | ⟨.div, ws⟩ => fun k =>
      let vx := p.trace (ratFunInterp m) (ratFunInputs m) (ws 0)
      let vy := p.trace (ratFunInterp m) (ratFunInputs m) (ws 1)
      if k = 0 then 1 / vy else -(vx / (vy * vy))

private theorem ratLineLP_chain {m g : ℕ} (p : Program (ratSignature ℚ) m g)
    (hwd : RatProgWellDefined p) (i : Fin m) (j : Fin g) :
    ratPDeriv i ((p.lines j).eval (ratFunInterp m) (ratFunInputs m)
        (p.eval (ratFunInterp m) (ratFunInputs m))) =
      ∑ k : Fin ((ratSignature ℚ).Arity (p.lines j).op),
        ratLineLP p (p.lines j) k *
          ratPDeriv i (p.trace (ratFunInterp m) (ratFunInputs m) ((p.lines j).wires k)) := by
  have hgen : ∀ (l : Line (ratSignature ℚ) m g), p.lines j = l →
      ratPDeriv i (l.eval (ratFunInterp m) (ratFunInputs m)
          (p.eval (ratFunInterp m) (ratFunInputs m))) =
        ∑ k : Fin ((ratSignature ℚ).Arity l.op),
          ratLineLP p l k *
            ratPDeriv i (p.trace (ratFunInterp m) (ratFunInputs m) (l.wires k)) := by
    rintro ⟨op, ws⟩ hl
    cases op with
    | const q =>
      change ratPDeriv i (polyToRatFun m (C q)) = ∑ k : Fin 0, _
      simp [ratPDeriv_C]
    | add =>
      change ratPDeriv i (p.trace _ _ (ws 0) + p.trace _ _ (ws 1)) = ∑ k : Fin 2, _
      rw [map_add, Fin.sum_univ_two]; simp [ratLineLP]
    | mul =>
      change ratPDeriv i (p.trace _ _ (ws 0) * p.trace _ _ (ws 1)) = ∑ k : Fin 2, _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Fin.sum_univ_two]
      simp [ratLineLP]; ring
    | div =>
      have hvy : p.trace (ratFunInterp m) (ratFunInputs m) (ws 1) ≠ 0 :=
        ratProgWellDefined_lines p hwd j ws hl
      change ratPDeriv i (p.trace _ _ (ws 0) / p.trace _ _ (ws 1)) = ∑ k : Fin 2, _
      rw [ratPDeriv_div i hvy, Fin.sum_univ_two]
      simp [ratLineLP]
  exact hgen (p.lines j) rfl

/-- **Theorem 6 (`thm:part-der`, `main.tex:407–409`, Baur–Strassen [TCS 1983] & Morgenstern
[SIGACT News 1985])**: For any well-defined rational arithmetic circuit `c` over `ℚ(x₁, …, xₘ)`
computing `f`, there exists a well-defined rational circuit `c'` of size `≤ 11 * c.size + 3` and
depth `≤ 6 * c.depth + 3` computing `(f, ∂f/∂x₁, …, ∂f/∂xₘ)`. -/
theorem thm_part_der_rat {m : ℕ} (c : Circuit (ratSignature ℚ) m 1)
    (hwd : RatCircuitWellDefined c) :
    ∃ c' : Circuit (ratSignature ℚ) m (m + 1),
      RatCircuitWellDefined c' ∧
      c'.size ≤ 11 * c.size + 3 ∧
      c'.depth ≤ 6 * c.depth + 3 ∧
      ratCircuitVal c' 0 = ratCircuitVal c 0 ∧
      ∀ i : Fin m, ratCircuitVal c' i.succ = ratPDeriv i (ratCircuitVal c 0) := by
  let B := ratAddBuilder m
  let I := ratFunInterp m
  let xs := ratFunInputs m
  let p := c.program
  let o := c.outputs 0
  have hfan : p.FanInAtMost 2 := by
    have h : ∀ {g : ℕ} (q : Program (ratSignature ℚ) m g), q.FanInAtMost 2 := by
      intro g q
      induction q with
      | empty => trivial
      | gate q l ih => refine ⟨ih, ?_⟩; cases l.op <;> simp
    exact h p
  let P_init : RatProg m := ⟨c.size, p, hwd⟩
  obtain ⟨P₁, hs₁, he₁, hw0⟩ := rat_push_const P_init 0
  obtain ⟨P₂, hs₂, he₂, hw1⟩ := rat_push_const P₁ 1
  obtain ⟨P₀, hs₀, he₀, hwm1⟩ := rat_push_const P₂ (-1)
  have hw0' : B.HasWire P₀ 0 1 := by simpa using B.hasWire_extends (B.extends_trans he₂ he₀) hw0
  have hw1' : B.HasWire P₀ 1 1 := by simpa using B.hasWire_extends he₀ hw1
  have hwm1' : B.HasWire P₀ (-1) 1 := by simpa using hwm1
  have hOrig : ∀ w : Wire m c.size, B.HasWire P₀ (p.trace I xs w) (p.wireDepths w) :=
    fun w => B.hasWire_extends (B.extends_trans he₁ (B.extends_trans he₂ he₀)) ⟨w, rfl, le_rfl⟩
  let lp := fun j => ratLineLP p (p.lines j)
  have hterm : ∀ (S : RatProg m) (j : Fin c.size)
      (k : Fin ((ratSignature ℚ).Arity (p.lines j).op)) (dj : ℕ),
      B.Extends P₀ S → 0 < pathCountTo p o (.gate j) →
      B.HasWire S (trueAdjTo p lp o (.gate j)) dj →
      ∃ S' : RatProg m, B.size S' ≤ B.size S + 4 ∧ B.Extends S S' ∧
        B.HasWire S' (trueAdjTo p lp o (.gate j) * lp j k) (max dj (p.wireDepths o) + 3) := by
    intro S j k dj hP₀S hpos hadj
    have hdep_le : p.wireDepths (.gate j) ≤ p.wireDepths o := by
      by_contra hgt; push Not at hgt
      have h0 := trueAdjTo_eq_zero_of_depth_lt (R := ℕ) p (fun _ _ => 1) o (.gate j) hgt
      change 0 < trueAdjTo (R := ℕ) p (fun _ _ => 1) o (.gate j) at hpos
      rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
    have hstep_line : ∀ (l : Line (ratSignature ℚ) m c.size) (hl : p.lines j = l)
        (k : Fin ((ratSignature ℚ).Arity l.op)),
        ∃ S' : RatProg m, B.size S' ≤ B.size S + 4 ∧ B.Extends S S' ∧
          B.HasWire S' (trueAdjTo p lp o (.gate j) * ratLineLP p l k)
            (max dj (p.wireDepths o) + 3) := by
      rintro ⟨op, ws⟩ hl k
      have hdep_of : ∀ (r : Fin ((ratSignature ℚ).Arity op)),
          p.wireDepths (ws r) ≤ p.wireDepths o := fun r => by
        have hlt := lines_wireDepths_lt p j
          (congrArg (fun l => Fin ((ratSignature ℚ).Arity l.op)) hl.symm ▸ r)
        rw [line_wires_cast_symm hl r] at hlt; exact hlt.le.trans hdep_le
      cases op with
      | const _ => exact k.elim0
      | add =>
        simp only [ratLineLP, mul_one]
        exact ⟨S, Nat.le_add_right _ _, B.extends_refl S, B.hasWire_mono hadj (by omega)⟩
      | mul =>
        let r : Fin 2 := if k = 0 then 1 else 0
        have hwr_S : B.HasWire S (p.trace I xs (ws r)) (p.wireDepths o) :=
          B.hasWire_mono (B.hasWire_extends hP₀S (hOrig (ws r))) (hdep_of r)
        obtain ⟨S', hs', he', hmul⟩ := rat_push_mul S hadj hwr_S
        have hlp_eq : ratLineLP p ⟨.mul, ws⟩ k = p.trace I xs (ws r) := by
          dsimp only [ratLineLP, r]; split_ifs <;> rfl
        rw [hlp_eq]
        exact ⟨S', by dsimp only [B, ratAddBuilder]; omega, he', B.hasWire_mono hmul (by omega)⟩
      | div =>
        let vx := p.trace I xs (ws 0)
        let vy := p.trace I xs (ws 1)
        have hvy_ne : vy ≠ 0 := ratProgWellDefined_lines p hwd j ws hl
        have hwx_S : B.HasWire S vx (p.wireDepths o) :=
          B.hasWire_mono (B.hasWire_extends hP₀S (hOrig (ws 0))) (hdep_of 0)
        have hwy_S : B.HasWire S vy (p.wireDepths o) :=
          B.hasWire_mono (B.hasWire_extends hP₀S (hOrig (ws 1))) (hdep_of 1)
        by_cases hk0 : k = 0
        · have hlp_eq : ratLineLP p ⟨.div, ws⟩ k = 1 / vy := by simp [ratLineLP, hk0, vy, I, xs]
          obtain ⟨S', hs', he', hdiv⟩ := rat_push_div S hadj hwy_S hvy_ne
          have heq : trueAdjTo p lp o (.gate j) / vy = trueAdjTo p lp o (.gate j) * (1 / vy) := by
            ring
          rw [hlp_eq, ← heq]
          exact ⟨S', by dsimp only [B, ratAddBuilder]; omega, he', B.hasWire_mono hdiv (by omega)⟩
        · have hlp_eq : ratLineLP p ⟨.div, ws⟩ k = -(vx / (vy * vy)) := by
            simp [ratLineLP, hk0, vx, vy, I, xs]
          obtain ⟨S₁, hs₁', he₁', hvy2⟩ := rat_push_mul S hwy_S hwy_S
          obtain ⟨S₂, hs₂', he₂', hadjx⟩ :=
            rat_push_mul S₁ (B.hasWire_extends he₁' hadj) (B.hasWire_extends he₁' hwx_S)
          obtain ⟨S₃, hs₃', he₃', hneg⟩ := rat_push_mul S₂
            (B.hasWire_extends (B.extends_trans hP₀S (B.extends_trans he₁' he₂')) hwm1') hadjx
          obtain ⟨S₄, hs₄', he₄', hquot⟩ := rat_push_div S₃ hneg
            (B.hasWire_extends (B.extends_trans he₂' he₃') hvy2) (mul_ne_zero hvy_ne hvy_ne)
          have heq : (-1 * (trueAdjTo p lp o (.gate j) * vx)) / (vy * vy) =
              trueAdjTo p lp o (.gate j) * -(vx / (vy * vy)) := by ring
          rw [hlp_eq, ← heq]
          refine ⟨S₄, by dsimp only [B, ratAddBuilder]; omega,
            B.extends_trans he₁' (B.extends_trans he₂' (B.extends_trans he₃' he₄')),
            B.hasWire_mono hquot (by omega)⟩
    exact hstep_line (p.lines j) rfl k
  obtain ⟨S_fin, hSf_size, hSf_ext, hSf_inputs⟩ :=
    reverse_mode_synthesize B p hfan lp o P₀ hw0' hw1' 4 3 hterm
  have hD_le : p.wireDepths o ≤ c.depth := (Circuit.depth_le_iff c).mp le_rfl 0
  obtain ⟨w_out, hw_out, hd_out⟩ := B.hasWire_mono (B.hasWire_extends hSf_ext (hOrig o))
    (by omega : p.wireDepths o ≤ 6 * c.depth + 3)
  have hgrad_wire : ∀ i : Fin m,
      B.HasWire S_fin (ratPDeriv i (p.trace I xs o)) (6 * c.depth + 3) := by
    intro i
    have hchain := forward_chain_rule p I xs lp (ratPDeriv i) (fun j => by
      change ratPDeriv i (p.eval I xs j) = _
      rw [← p.lines_eval I xs j]; exact ratLineLP_chain p hwd i j) o
    have hpd_eq : ratPDeriv i (p.trace I xs o) = trueAdjTo p lp o (.input i) := by
      rw [hchain, Finset.sum_eq_single i]
      · simp [xs, ratFunInputs_apply, ratPDeriv_X]
      · intro r _ hne; simp [xs, ratFunInputs_apply, ratPDeriv_X, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hpd_eq]; exact B.hasWire_mono (hSf_inputs i) (by omega)
  choose w_pd hw_pd hd_pd using hgrad_wire
  let outs : Fin (m + 1) → Wire m S_fin.size := Fin.cases w_out w_pd
  refine ⟨⟨S_fin.prog, outs⟩, S_fin.wd, ?_, ?_, hw_out, fun i => hw_pd i⟩
  · change S_fin.size ≤ 11 * c.size + 3
    dsimp only [B, ratAddBuilder, P_init] at hSf_size hs₁ hs₂ hs₀; omega
  · rw [Circuit.depth_le_iff]
    intro k; induction k using Fin.cases with | zero => exact hd_out | succ i => exact hd_pd i

end Papers.arxiv_2504_17020
