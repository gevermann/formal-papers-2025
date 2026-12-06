module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.Bounds
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases

/-!
# Radius Capture Number of Sierpiński Graphs

Formalizes Section 5.2 ("Sierpiński graphs", lines 398–489,
including Figure 2 $S(3, 3)$) of Tanja Dravec, Vesna Iršič Chenoweth, and Andrej Taranenko,
*The radius capture number* (`arXiv:2502.10136`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_10136.sierpinskiK`: the Sierpiński graph $S(n, k)$ over `Fin k` of word
  length `n`, defined as `(⊤ : SimpleGraph (Fin k)).sierpinskiGraph n`.
* `Papers.arxiv_2502_10136.sierpinskiTwoIsoPathGraph`: isomorphism
  `sierpinskiK n 2 ≃g pathGraph (2 ^ n)`.
* `Papers.arxiv_2502_10136.radius_sierpinskiK_of_lt`: $\mathrm{rad}(S(n, k)) = 2^n - 1$ for
  $n < k$.
* `Papers.arxiv_2502_10136.radius_sierpinskiK_three`: $\mathrm{rad}(S(n, 3)) = 3 \cdot 2^{n-2}$
  for $n \ge 2$.
* `radiusCaptureNumber_sierpinskiK_three`: repaired Theorem proving $\mathrm{rc}(S(n, 3)) = 3
  \cdot 2^{n-2} - 1$ for
  $n \ge 3$ (in fact for $n \ge 2$).
* `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_zero_three`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_one_three`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_two_three`: small cases
  $n \in \{0, 1, 2\}$ showing $\mathrm{rc}(S(n, 3)) = \mathrm{rad}(S(n, 3)) - 1$.
* `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_three_one_ne` and
  `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_three_two_ne`: compiling
  counterexamples ($S(3, 1)$ and $S(3, 2)$) refuting the literal `S(n, k)` typo in
  Theorem 18.
* `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_three_three` and
  `Papers.arxiv_2502_10136.radiusCaptureNumber_sierpinskiK_three_four`: concrete values on
  Figure 2 $S(3, 3)$ and $S(3, 4)$ showing $\mathrm{rc}(S(3, 4)) = 5 \ne 6 = \mathrm{rad} - 1$.

## Source correspondence

* Section 5.2 (Sierpiński graphs,
  `main.tex`, lines 398–489):
  * Definition of $S(n, k)$ and $S(1, 3) \cong K_3$ (lines 402–403): `sierpinskiK`,
    `sierpinskiK_zero_eq_bot`, `sierpinskiK_succ_adj_cons_iff`, `sierpinskiKOneThreeIsoTop`.
  * Figure 2 (lines 404–463): `radius_sierpinskiK_three_three`,
    `radiusCaptureNumber_sierpinskiK_three_three`.
  * Theorem 18 (lines 465–478): repaired statement
    `radiusCaptureNumber_sierpinskiK_three` (plus `radius_sierpinskiK_three`).
  * Small values $n \in \{0, 1, 2\}$ (line 480): `radius_sierpinskiK_of_lt`,
    `radiusCaptureNumber_sierpinskiK_zero_three`, `radiusCaptureNumber_sierpinskiK_one_three`,
    `radiusCaptureNumber_sierpinskiK_two_three`, and `*_eq_radius_sub_one`.
  * $k \ge 4$ remark (lines 482–486, with open question left unformalized):
    `radius_sierpinskiK_three_four`, `radiusCaptureNumber_sierpinskiK_three_four`,
    `radiusCaptureNumber_sierpinskiK_three_four_ne_radius_sub_one`.

## Formalization Notes

* Theorem 18 (`main.tex`, line 467, and proof line 471): states
  $\mathrm{rc}(S(n, k)) = 3 \cdot 2^{n-2} - 1$ for $n \ge 3$ with `k` instead of `3`. Disproved
  for $k = 1$ and $k = 2$ by `radiusCaptureNumber_sierpinskiK_three_one_ne` ($S(3, 1)$) and
  `radiusCaptureNumber_sierpinskiK_three_two_ne` ($S(3, 2)$); repaired for $k = 3$ in
  `radiusCaptureNumber_sierpinskiK_three`.
-/

public section

open SimpleGraph Function

namespace Papers.arxiv_2502_10136

/-! ### 1. Carrier, Basic Properties, and General Diameter/Projection Helpers -/

section BasicProperties

/-- The Sierpiński graph $S(n, k)$ with vertex set `Fin n → Fin k`, defined as
`(⊤ : SimpleGraph (Fin k)).sierpinskiGraph n`. -/
abbrev sierpinskiK (n k : ℕ) : SimpleGraph (Fin n → Fin k) :=
  (⊤ : SimpleGraph (Fin k)).sierpinskiGraph n

/-- Definitional expansion of `sierpinskiK`. -/
theorem sierpinskiK_def (n k : ℕ) :
    sierpinskiK n k = (⊤ : SimpleGraph (Fin k)).sierpinskiGraph n := rfl

/-- `S(0, k)` has no edges (`⊥`). -/
theorem sierpinskiK_zero_eq_bot (k : ℕ) : sierpinskiK 0 k = ⊥ :=
  sierpinskiGraph_zero_eq_bot _

/-- Recursive `Fin.cons` adjacency characterization matching the paper's definition of $S(n, k)$.
-/
theorem sierpinskiK_succ_adj_cons_iff (n k : ℕ) (a b : Fin k) (u w : Fin n → Fin k) :
    (sierpinskiK (n + 1) k).Adj (Fin.cons a u) (Fin.cons b w) ↔
      (a = b ∧ (sierpinskiK n k).Adj u w) ∨
        (a ≠ b ∧ u = Function.const (Fin n) b ∧ w = Function.const (Fin n) a) := by
  simpa [sierpinskiK] using
    sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin k)) n a b u w

/-- For `1 ≤ k`, `sierpinskiK n k` is connected. -/
theorem connected_sierpinskiK (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : (sierpinskiK n k).Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact SimpleGraph.connected_top.sierpinskiGraph n

/-- Example (`main.tex:403`): $S(1, 3) \cong K_3$. -/
def sierpinskiKOneThreeIsoTop : sierpinskiK 1 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
  sierpinskiGraphOneIso (⊤ : SimpleGraph (Fin 3))

private lemma edist_sierpinskiK_cons_bridge {m k : ℕ} {a b : Fin k} (hab : a ≠ b)
    (u v : Fin m → Fin k) :
    (sierpinskiK (m + 1) k).edist (Fin.cons a u) (Fin.cons b v) ≤
      (sierpinskiK m k).edist u (Function.const (Fin m) b) + 1 +
        (sierpinskiK m k).edist (Function.const (Fin m) a) v := by
  have hbridge : (sierpinskiK (m + 1) k).Adj (Fin.cons a (Function.const (Fin m) b))
      (Fin.cons b (Function.const (Fin m) a)) :=
    (sierpinskiK_succ_adj_cons_iff m k _ _ _ _).mpr (Or.inr ⟨hab, rfl, rfl⟩)
  have h1 : (sierpinskiK (m + 1) k).edist (Fin.cons a u)
      (Fin.cons a (Function.const (Fin m) b)) =
      (sierpinskiK m k).edist u (Function.const (Fin m) b) :=
    sierpinskiGraph_succ_edist_cons _ _ _ _ _
  have h2 : (sierpinskiK (m + 1) k).edist (Fin.cons a (Function.const (Fin m) b))
      (Fin.cons b (Function.const (Fin m) a)) = 1 :=
    edist_eq_one_iff_adj.mpr hbridge
  have h3 : (sierpinskiK (m + 1) k).edist (Fin.cons b (Function.const (Fin m) a))
      (Fin.cons b v) = (sierpinskiK m k).edist (Function.const (Fin m) a) v :=
    sierpinskiGraph_succ_edist_cons _ _ _ _ _
  calc
    (sierpinskiK (m + 1) k).edist (Fin.cons a u) (Fin.cons b v)
      ≤ (sierpinskiK (m + 1) k).edist (Fin.cons a u) (Fin.cons b (Function.const (Fin m) a)) +
          (sierpinskiK (m + 1) k).edist (Fin.cons b (Function.const (Fin m) a)) (Fin.cons b v) :=
        SimpleGraph.edist_triangle
    _ ≤ ((sierpinskiK (m + 1) k).edist (Fin.cons a u) (Fin.cons a (Function.const (Fin m) b)) +
          (sierpinskiK (m + 1) k).edist (Fin.cons a (Function.const (Fin m) b))
            (Fin.cons b (Function.const (Fin m) a))) +
          (sierpinskiK (m + 1) k).edist (Fin.cons b (Function.const (Fin m) a)) (Fin.cons b v) :=
        add_le_add SimpleGraph.edist_triangle le_rfl
    _ = (sierpinskiK m k).edist u (Function.const (Fin m) b) + 1 +
          (sierpinskiK m k).edist (Function.const (Fin m) a) v := by rw [h1, h2, h3]

/-- Every pair of vertices in `sierpinskiK n k` has extended distance at most `2 ^ n - 1`. -/
theorem edist_sierpinskiK_le (n : ℕ) {k : ℕ} (u v : Fin n → Fin k) :
    (sierpinskiK n k).edist u v ≤ ((2 ^ n - 1 : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    have heq : u = v := Subsingleton.elim u v
    simp [heq]
  | succ n ih =>
    rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    by_cases h0 : u 0 = v 0
    · rw [h0, sierpinskiGraph_succ_edist_cons]
      refine (ih _ _).trans (Nat.cast_le.mpr ?_)
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    · refine (edist_sierpinskiK_cons_bridge h0 _ _).trans ?_
      refine (add_le_add (add_le_add (ih _ _) le_rfl) (ih _ _)).trans_eq ?_
      norm_cast
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Every pair of vertices in `sierpinskiK n k` has finite distance at most `2 ^ n - 1`. -/
theorem dist_sierpinskiK_le (n : ℕ) {k : ℕ} (u v : Fin n → Fin k) :
    (sierpinskiK n k).dist u v ≤ 2 ^ n - 1 := by
  have h := edist_sierpinskiK_le n u v
  have hfin : (sierpinskiK n k).edist u v ≠ ⊤ :=
    (lt_of_le_of_lt h (ENat.natCast_lt_top _)).ne
  rw [← (reachable_of_edist_ne_top hfin).coe_dist_eq_edist, Nat.cast_le] at h
  exact h

/-- Any map preserving `IsStepOrStay` contracts extended graph distances. -/
private lemma edist_le_of_isStepOrStay {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ x y : V, G.IsStepOrStay x y → H.IsStepOrStay (f x) (f y))
    (x y : V) : H.edist (f x) (f y) ≤ G.edist x y := by
  refine le_iInf fun w ↦ ?_
  induction w with
  | nil => simp
  | @cons a b c hadj w ih =>
    have h1 : H.edist (f a) (f b) ≤ 1 := by
      rcases hf a b (.inr hadj) with heq | hadj'
      · simp [heq]
      · exact (edist_eq_one_iff_adj.mpr hadj').le
    calc
      H.edist (f a) (f c) ≤ H.edist (f a) (f b) + H.edist (f b) (f c) := H.edist_triangle
      _ ≤ 1 + (w.length : ℕ∞) := add_le_add h1 ih
      _ = ((w.cons hadj).length : ℕ∞) := by
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

/-- Any coordinatewise symbol map `f : Fin k₁ → Fin k₂` induces a `IsStepOrStay`-preserving map
from `sierpinskiK n k₁` to `sierpinskiK n k₂`. -/
private lemma sierpinskiK_comp_isStepOrStay {n k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    {x y : Fin n → Fin k₁} (h : (sierpinskiK n k₁).IsStepOrStay x y) :
    (sierpinskiK n k₂).IsStepOrStay (f ∘ x) (f ∘ y) := by
  rcases h with rfl | hadj
  · exact .inl rfl
  · obtain ⟨p, hlt, hp, hgt⟩ := hadj
    by_cases hfp : f (x p) = f (y p)
    · refine .inl (funext fun i ↦ ?_)
      rcases lt_trichotomy i p with hi | rfl | hi
      · exact congrArg f (hlt i hi)
      · exact hfp
      · obtain ⟨hx, hy⟩ := hgt i hi
        simp only [Function.comp_apply, hx, hy, hfp]
    · refine .inr ⟨p, fun i hi ↦ congrArg f (hlt i hi), hfp, fun i hi ↦ ?_⟩
      obtain ⟨hx, hy⟩ := hgt i hi
      exact ⟨congrArg f hx, congrArg f hy⟩

end BasicProperties

/-! ### 2. Path Isomorphism for $S(n, 2)$ and Radius for $n < k$ -/

section PathAndSmallRadius

private def fin2ToNat : (n : ℕ) → (Fin n → Fin 2) → ℕ
  | 0, _ => 0
  | n + 1, x => (x 0).val * 2 ^ n + fin2ToNat n (Fin.tail x)

private def natToFin2 : (n : ℕ) → ℕ → (Fin n → Fin 2)
  | 0, _ => Fin.elim0
  | n + 1, m => Fin.cons (Fin.ofNat 2 (m / 2 ^ n)) (natToFin2 n (m % 2 ^ n))

private lemma fin2ToNat_lt (n : ℕ) (x : Fin n → Fin 2) : fin2ToNat n x < 2 ^ n := by
  induction n with
  | zero => simp [fin2ToNat]
  | succ n ih =>
    have hx0 : (x 0).val ≤ 1 := by have := (x 0).isLt; omega
    have htail := ih (Fin.tail x)
    dsimp [fin2ToNat]
    rw [Nat.pow_succ, Nat.mul_two]
    nlinarith

private lemma fin2ToNat_natToFin2 (n m : ℕ) (hm : m < 2 ^ n) :
    fin2ToNat n (natToFin2 n m) = m := by
  induction n generalizing m with
  | zero => simp only [Nat.pow_zero] at hm; dsimp [fin2ToNat]; omega
  | succ n ih =>
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hdiv : m / 2 ^ n < 2 := by
      rw [Nat.pow_succ, Nat.mul_two] at hm
      exact Nat.div_lt_of_lt_mul (by omega)
    simp only [natToFin2, fin2ToNat, Fin.cons_zero, Fin.tail_cons, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt hdiv, ih (m % 2 ^ n) (Nat.mod_lt m hpos)]
    exact Nat.div_add_mod' m (2 ^ n)

private lemma natToFin2_fin2ToNat (n : ℕ) (x : Fin n → Fin 2) :
    natToFin2 n (fin2ToNat n x) = x := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have htail : fin2ToNat n (Fin.tail x) < 2 ^ n := fin2ToNat_lt n (Fin.tail x)
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hdiv : fin2ToNat (n + 1) x / 2 ^ n = (x 0).val := by
      dsimp [fin2ToNat]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt htail, zero_add]
    have hmod : fin2ToNat (n + 1) x % 2 ^ n = fin2ToNat n (Fin.tail x) := by
      dsimp [fin2ToNat]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htail]
    dsimp [natToFin2]
    rw [hdiv, hmod, ih (Fin.tail x)]
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => rfl

private lemma fin2ToNat_const_zero (n : ℕ) :
    fin2ToNat n (Function.const (Fin n) 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0 : Fin 2).val * 2 ^ n + fin2ToNat n (Function.const (Fin n) 0) = 0
    rw [ih, Fin.val_zero, zero_mul, zero_add]

private lemma fin2ToNat_const_one (n : ℕ) :
    fin2ToNat n (Function.const (Fin n) 1) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    change (1 : Fin 2).val * 2 ^ n + fin2ToNat n (Function.const (Fin n) 1) = 2 ^ (n + 1) - 1
    rw [ih, Fin.val_one, one_mul, Nat.pow_succ, Nat.mul_two]
    omega

private lemma fin2ToNat_cons (n : ℕ) (b : Fin 2) (u : Fin n → Fin 2) :
    fin2ToNat (n + 1) (Fin.cons b u) = b.val * 2 ^ n + fin2ToNat n u := rfl

private lemma fin2ToNat_injective (n : ℕ) : Function.Injective (fin2ToNat n) := by
  intro x y h
  have := congrArg (natToFin2 n) h
  rwa [natToFin2_fin2ToNat, natToFin2_fin2ToNat] at this

private lemma fin2ToNat_tail_eq_const_iff (n : ℕ) (u : Fin n → Fin 2) (a : Fin 2) :
    u = Function.const (Fin n) a ↔ fin2ToNat n u = a.val * (2 ^ n - 1) := by
  constructor
  · intro h; subst h; fin_cases a
    · simpa using fin2ToNat_const_zero n
    · simpa using fin2ToNat_const_one n
  · intro h; apply fin2ToNat_injective n; rw [h]; fin_cases a
    · simpa using (fin2ToNat_const_zero n).symm
    · simpa using (fin2ToNat_const_one n).symm

private lemma fin2ToNat_adj_iff (n : ℕ) (x y : Fin n → Fin 2) :
    (pathGraph (2 ^ n)).Adj ⟨fin2ToNat n x, fin2ToNat_lt n x⟩
        ⟨fin2ToNat n y, fin2ToNat_lt n y⟩ ↔
      (sierpinskiK n 2).Adj x y := by
  induction n with
  | zero =>
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  | succ n ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
    have htx : fin2ToNat n (Fin.tail x) < 2 ^ n := fin2ToNat_lt n (Fin.tail x)
    have hty : fin2ToNat n (Fin.tail y) < 2 ^ n := fin2ToNat_lt n (Fin.tail y)
    rw [sierpinskiK_succ_adj_cons_iff, pathGraph_adj]
    simp only [fin2ToNat_cons]
    by_cases heq : x 0 = y 0
    · rw [heq, ← ih (Fin.tail x) (Fin.tail y), pathGraph_adj]
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> omega
    · simp only [heq, false_and, ne_eq, not_false_eq_true, true_and, false_or,
        fin2ToNat_tail_eq_const_iff]
      match hx0 : x 0, hy0 : y 0 with
      | 0, 0 => exact (heq (hx0.trans hy0.symm)).elim
      | 0, 1 => simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul]; omega
      | 1, 0 => simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul]; omega
      | 1, 1 => exact (heq (hx0.trans hy0.symm)).elim

/-- Explicit graph isomorphism $S(n, 2) \simeq_g P_{2^n}$ via standard binary value. -/
def sierpinskiTwoIsoPathGraph (n : ℕ) : sierpinskiK n 2 ≃g pathGraph (2 ^ n) where
  toFun x := ⟨fin2ToNat n x, fin2ToNat_lt n x⟩
  invFun m := natToFin2 n m.val
  left_inv x := natToFin2_fin2ToNat n x
  right_inv m := Fin.ext (fin2ToNat_natToFin2 n m.val m.isLt)
  map_rel_iff' {x y} := fin2ToNat_adj_iff n x y

theorem sierpinskiTwoIsoPathGraph_const_zero (n : ℕ) :
    sierpinskiTwoIsoPathGraph n (Function.const (Fin n) 0) =
      ⟨0, Nat.pow_pos (by decide)⟩ :=
  Fin.ext (fin2ToNat_const_zero n)

theorem sierpinskiTwoIsoPathGraph_const_one (n : ℕ) :
    sierpinskiTwoIsoPathGraph n (Function.const (Fin n) 1) =
      ⟨2 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ :=
  Fin.ext (fin2ToNat_const_one n)

private lemma natAbs_sub_le_pathGraph_length {m : ℕ} {u v : Fin m}
    (w : (pathGraph m).Walk u v) : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    rw [pathGraph_adj] at hadj
    simp only [Walk.length_cons]
    omega

/-- In `sierpinskiK n 2`, the extreme constant vertices `const 0` and `const 1` are at extended
distance `2 ^ n - 1`. -/
theorem edist_sierpinskiK_two_const (n : ℕ) :
    (sierpinskiK n 2).edist (Function.const (Fin n) 0) (Function.const (Fin n) 1) =
      ((2 ^ n - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (edist_sierpinskiK_le n _ _) ?_
  have hiso := (sierpinskiTwoIsoPathGraph n).edist_eq
    (Function.const (Fin n) 0) (Function.const (Fin n) 1)
  rw [← hiso, sierpinskiTwoIsoPathGraph_const_zero, sierpinskiTwoIsoPathGraph_const_one]
  by_cases htop : (pathGraph (2 ^ n)).edist ⟨0, Nat.pow_pos (by decide)⟩
      ⟨2 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    rw [← hw, Nat.cast_le]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hlen := natAbs_sub_le_pathGraph_length w
    dsimp only at hlen
    omega

/-- If `u : Fin n → Fin k` omits some value `a : Fin k`, then
`edist u (const a) = 2 ^ n - 1` in `sierpinskiK n k`. -/
theorem edist_sierpinskiK_const_eq_of_forall_ne (n : ℕ) {k : ℕ} {u : Fin n → Fin k} {a : Fin k}
    (hne : ∀ i : Fin n, u i ≠ a) :
    (sierpinskiK n k).edist u (Function.const (Fin n) a) = ((2 ^ n - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (edist_sierpinskiK_le n u _) ?_
  let f : Fin k → Fin 2 := fun c ↦ if c = a then 1 else 0
  have hfu : f ∘ u = Function.const (Fin n) 0 := funext fun i ↦ by simp [f, hne i]
  have hfa : f ∘ Function.const (Fin n) a = Function.const (Fin n) 1 := funext fun _ ↦ by simp [f]
  have hle := edist_le_of_isStepOrStay (fun x : Fin n → Fin k ↦ f ∘ x)
    (fun _ _ h ↦ sierpinskiK_comp_isStepOrStay f h) u (Function.const (Fin n) a)
  rwa [hfu, hfa, edist_sierpinskiK_two_const] at hle

/-- Radius formula for $n < k$ (`main.tex:480`): $\mathrm{rad}(S(n, k)) = 2^n - 1$. -/
theorem radius_sierpinskiK_of_lt {n k : ℕ} (hlt : n < k) :
    (sierpinskiK n k).radius = ((2 ^ n - 1 : ℕ) : ℕ∞) := by
  have hk : 1 ≤ k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · exact (SimpleGraph.radius_le_eccent (u := Function.const (Fin n) ⟨0, hk⟩)).trans
      ((eccent_le_iff _ _).mpr fun v ↦ edist_sierpinskiK_le n _ v)
  · have hcard : (Finset.univ.image u).card < (Finset.univ : Finset (Fin k)).card :=
      Finset.card_image_le.trans_lt (by simpa [Finset.card_fin] using hlt)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hne : ∀ i : Fin n, u i ≠ a := fun i hi ↦
      ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    rw [← edist_sierpinskiK_const_eq_of_forall_ne n hne]
    exact SimpleGraph.edist_le_eccent

/-- Every nonempty path graph `pathGraph (m + 1)` has `radiusCaptureNumber = 0`. -/
theorem radiusCaptureNumber_pathGraph (m : ℕ) :
    radiusCaptureNumber (pathGraph (m + 1)) = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, radiusCaptureNumber_le_iff]
  have hwin : ∀ d : ℕ, ∀ c r : Fin (m + 1), c.val ≤ r.val → m - c.val ≤ d →
      CopTurnRadiusCaptures (pathGraph (m + 1)) 0 c r := by
    intro d
    induction d with
    | zero =>
      intro c r hle hdc
      have hcr : c = r := Fin.ext (by omega)
      subst hcr
      exact .caught (by simp)
    | succ d ih =>
      intro c r hle hdc
      by_cases hcr : c.val = r.val
      · exact .caught (by rw [Fin.ext hcr]; simp)
      · have hlt : c.val < r.val := lt_of_le_of_ne hle hcr
        let c' : Fin (m + 1) := ⟨c.val + 1, by omega⟩
        have hc'_val : c'.val = c.val + 1 := rfl
        have hc' : (pathGraph (m + 1)).Adj c c' := pathGraph_adj.mpr (Or.inl rfl)
        by_cases hcr' : c'.val = r.val
        · exact .copWin (.inr hc') (by rw [Fin.ext hcr']; simp)
        · refine .step (.inr hc') fun r' hr' ↦ ih c' r' ?_ (by rw [hc'_val]; omega)
          rw [hc'_val]
          rcases hr' with rfl | hadj
          · exact Nat.succ_le_of_lt hlt
          · rw [pathGraph_adj] at hadj
            omega
  exact ⟨0, fun r₁ ↦ hwin m 0 r₁ (Nat.zero_le _) (Nat.sub_le _ _)⟩

/-- `radiusCaptureNumber (sierpinskiK n 2) = 0` for all `n : ℕ`. -/
theorem radiusCaptureNumber_sierpinskiK_two (n : ℕ) :
    radiusCaptureNumber (sierpinskiK n 2) = 0 := by
  rw [Iso.radiusCaptureNumber_eq (sierpinskiTwoIsoPathGraph n)]
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 :=
    ⟨2 ^ n - 1, by have := Nat.one_le_pow n 2 (by decide); omega⟩
  rw [hm]
  exact radiusCaptureNumber_pathGraph m

/-- **Discrepancy counterexample (`S(3, 1)`)**: `radiusCaptureNumber (sierpinskiK 3 1) = 0 ≠ 5`,
refuting the literal `k` statement in Theorem 18 (`main.tex:467`). -/
theorem radiusCaptureNumber_sierpinskiK_three_one_ne :
    radiusCaptureNumber (sierpinskiK 3 1) ≠ ((3 * 2 ^ (3 - 2) - 1 : ℕ) : ℕ∞) := by
  rw [radiusCaptureNumber_of_subsingleton (sierpinskiK 3 1)]
  norm_num

/-- **Discrepancy counterexample (`S(3, 2)`)**: `radiusCaptureNumber (sierpinskiK 3 2) = 0 ≠ 5`,
refuting the literal `k` statement in Theorem 18 (`main.tex:467`). -/
theorem radiusCaptureNumber_sierpinskiK_three_two_ne :
    radiusCaptureNumber (sierpinskiK 3 2) ≠ ((3 * 2 ^ (3 - 2) - 1 : ℕ) : ℕ∞) := by
  rw [radiusCaptureNumber_sierpinskiK_two 3]
  norm_num

end PathAndSmallRadius

/-! ### 3. Radius and Capture-Radius Upper Bounds for $S(n, 3)$ ($n \ge 2$) -/

section ThreeColorUpperBound

private def centerVertex (m : ℕ) : Fin (m + 2) → Fin 3 :=
  Fin.cons 0 (Fin.cons 1 (Function.const (Fin m) 2))

private lemma edist_centerVertex_le (m : ℕ) (y : Fin (m + 2) → Fin 3) :
    (sierpinskiK (m + 2) 3).edist (centerVertex m) y ≤ ((3 * 2 ^ m : ℕ) : ℕ∞) := by
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hpow1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
  have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
  have hcons (c : Fin 3) : Function.const (Fin (m + 1)) c =
      Fin.cons c (Function.const (Fin m) c) :=
    funext fun i ↦ by cases i using Fin.cases <;> rfl
  rw [← Fin.cons_self_tail y]
  match hy0 : y 0 with
  | 0 =>
    dsimp [centerVertex]
    rw [sierpinskiGraph_succ_edist_cons]
    refine (edist_sierpinskiK_le (m + 1) _ (Fin.tail y)).trans (Nat.cast_le.mpr ?_)
    rw [hpow_succ, show 3 * 2 ^ m = 2 * 2 ^ m + 2 ^ m from by ring]
    omega
  | 1 =>
    refine (edist_sierpinskiK_cons_bridge (by decide : (0 : Fin 3) ≠ 1) _ _).trans ?_
    have h1 : (sierpinskiK (m + 1) 3).edist (Fin.cons 1 (Function.const (Fin m) 2))
        (Function.const (Fin (m + 1)) 1) ≤ ((2 ^ m - 1 : ℕ) : ℕ∞) := by
      rw [hcons 1, sierpinskiGraph_succ_edist_cons]
      exact edist_sierpinskiK_le m _ _
    have h2 := edist_sierpinskiK_le (m + 1) (Function.const (Fin (m + 1)) 0) (Fin.tail y)
    refine (add_le_add (add_le_add h1 le_rfl) h2).trans ?_
    norm_cast
    rw [hpow_succ]
    omega
  | 2 =>
    refine (edist_sierpinskiK_cons_bridge (by decide : (0 : Fin 3) ≠ 2) _ _).trans ?_
    have h1 : (sierpinskiK (m + 1) 3).edist (Fin.cons 1 (Function.const (Fin m) 2))
        (Function.const (Fin (m + 1)) 2) ≤ ((2 ^ m : ℕ) : ℕ∞) := by
      rw [hcons 2]
      refine (edist_sierpinskiK_cons_bridge (by decide : (1 : Fin 3) ≠ 2) _ _).trans ?_
      rw [SimpleGraph.edist_self, zero_add]
      refine (add_le_add le_rfl (edist_sierpinskiK_le m _ _)).trans_eq ?_
      norm_cast
      omega
    have h2 := edist_sierpinskiK_le (m + 1) (Function.const (Fin (m + 1)) 0) (Fin.tail y)
    refine (add_le_add (add_le_add h1 le_rfl) h2).trans ?_
    norm_cast
    rw [hpow_succ]
    omega

/-- Radius upper bound for $S(n, 3)$ ($n \ge 2$): $\mathrm{rad}(S(n, 3)) \le 3 \cdot 2^{n - 2}$.
-/
theorem radius_sierpinskiK_three_le {n : ℕ} (hn : 2 ≤ n) :
    (sierpinskiK n 3).radius ≤ ((3 * 2 ^ (n - 2) : ℕ) : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact (SimpleGraph.radius_le_eccent (u := centerVertex m)).trans
    ((eccent_le_iff _ _).mpr (edist_centerVertex_le m))

/-- Upper bound for Theorem 18: for $n \ge 2$,
$\mathrm{rc}(S(n, 3)) \le 3 \cdot 2^{n - 2} - 1$. -/
theorem radiusCaptureNumber_sierpinskiK_three_le {n : ℕ} (hn : 2 ≤ n) :
    radiusCaptureNumber (sierpinskiK n 3) ≤ ((3 * 2 ^ (n - 2) - 1 : ℕ) : ℕ∞) := by
  have hup := radiusCaptureNumber_le_radius_sub_one (connected_sierpinskiK n (k := 3) (by decide))
  have hrad := radius_sierpinskiK_three_le hn
  calc
    radiusCaptureNumber (sierpinskiK n 3) ≤ (sierpinskiK n 3).radius - 1 := hup
    _ ≤ ((3 * 2 ^ (n - 2) : ℕ) : ℕ∞) - ((1 : ℕ) : ℕ∞) := tsub_le_tsub_right hrad 1
    _ = ((3 * 2 ^ (n - 2) - 1 : ℕ) : ℕ∞) := (ENat.natCast_sub _ 1).symm

end ThreeColorUpperBound

/-! ### 4. Folding Maps $\sigma^a_n$, Cycle Retraction $\sigma$, and Lower Bound -/

section FoldingAndLowerBound

private def fin2ToAvoid (a : Fin 3) : Fin 2 → Fin 3 :=
  fun i ↦ if i = 0 then a + 1 else a + 2

private def avoidToFin2 (a : Fin 3) : Fin 3 → Fin 2 :=
  fun c ↦ if c = a + 2 then 1 else 0

private lemma fin2ToAvoid_zero (a : Fin 3) : fin2ToAvoid a 0 = a + 1 := rfl
private lemma fin2ToAvoid_one (a : Fin 3) : fin2ToAvoid a 1 = a + 2 := rfl

private lemma fin2ToAvoid_ne (a : Fin 3) (i : Fin 2) : fin2ToAvoid a i ≠ a := by
  fin_cases a <;> fin_cases i <;> decide

private lemma avoidToFin2_fin2ToAvoid (a : Fin 3) (i : Fin 2) :
    avoidToFin2 a (fin2ToAvoid a i) = i := by
  fin_cases a <;> fin_cases i <;> decide

private lemma fin2ToAvoid_avoidToFin2 (a c : Fin 3) (hc : c ≠ a) :
    fin2ToAvoid a (avoidToFin2 a c) = c := by
  fin_cases a <;> fin_cases c <;> simp_all [fin2ToAvoid, avoidToFin2]

private lemma fin2ToAvoid_injective (a : Fin 3) : Function.Injective (fin2ToAvoid a) := by
  intro i j h
  have := congrArg (avoidToFin2 a) h
  simpa only [avoidToFin2_fin2ToAvoid] using this

private def fin2ToAvoidEmb (a : Fin 3) :
    (⊤ : SimpleGraph (Fin 2)) ↪g (⊤ : SimpleGraph (Fin 3)) where
  toFun := fin2ToAvoid a
  inj' := fin2ToAvoid_injective a
  map_rel_iff' := by
    simp only [Function.Embedding.coeFn_mk, top_adj, ne_eq, (fin2ToAvoid_injective a).eq_iff,
      implies_true]

private def idxToAvoid (a : Fin 3) (m idx : ℕ) : Fin m → Fin 3 :=
  fin2ToAvoid a ∘ natToFin2 m idx

private lemma idxToAvoid_ne (a : Fin 3) (m idx : ℕ) (i : Fin m) :
    idxToAvoid a m idx i ≠ a :=
  fin2ToAvoid_ne a _

private lemma natToFin2_zero (m : ℕ) : natToFin2 m 0 = Function.const (Fin m) 0 := by
  apply fin2ToNat_injective m
  rw [fin2ToNat_natToFin2 m 0 (Nat.pow_pos (by decide)), fin2ToNat_const_zero]

private lemma natToFin2_two_pow_sub_one (m : ℕ) :
    natToFin2 m (2 ^ m - 1) = Function.const (Fin m) 1 := by
  apply fin2ToNat_injective m
  rw [fin2ToNat_natToFin2 m (2 ^ m - 1) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)),
    fin2ToNat_const_one]

private lemma idxToAvoid_zero (a : Fin 3) (m : ℕ) :
    idxToAvoid a m 0 = Function.const (Fin m) (a + 1) :=
  funext fun i ↦ by simp [idxToAvoid, natToFin2_zero, fin2ToAvoid_zero]

private lemma idxToAvoid_two_pow_sub_one (a : Fin 3) (m : ℕ) :
    idxToAvoid a m (2 ^ m - 1) = Function.const (Fin m) (a + 2) :=
  funext fun i ↦ by simp [idxToAvoid, natToFin2_two_pow_sub_one, fin2ToAvoid_one]

private lemma idxToAvoid_pow (a : Fin 3) (n : ℕ) :
    idxToAvoid a (n + 1) (2 ^ n) = Fin.cons (a + 2) (Function.const (Fin n) (a + 1)) := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  funext i
  cases i using Fin.cases with
  | zero => simp [idxToAvoid, natToFin2, Nat.div_self hpos, fin2ToAvoid_one]
  | succ j => simp [idxToAvoid, natToFin2, Nat.mod_self, natToFin2_zero, fin2ToAvoid_zero]

private lemma idxToAvoid_pow_sub_one (a : Fin 3) (n : ℕ) :
    idxToAvoid a (n + 1) (2 ^ n - 1) = Fin.cons (a + 1) (Function.const (Fin n) (a + 2)) := by
  have hlt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  funext i
  cases i using Fin.cases with
  | zero => simp [idxToAvoid, natToFin2, Nat.div_eq_of_lt hlt, fin2ToAvoid_zero]
  | succ j =>
    simp [idxToAvoid, natToFin2, Nat.mod_eq_of_lt hlt, natToFin2_two_pow_sub_one, fin2ToAvoid_one]

private lemma idxToAvoid_adj_succ (a : Fin 3) (m d : ℕ) (hd : d + 1 < 2 ^ m) :
    (sierpinskiK m 3).Adj (idxToAvoid a m d) (idxToAvoid a m (d + 1)) := by
  have hpath : (pathGraph (2 ^ m)).Adj ⟨d, by omega⟩ ⟨d + 1, hd⟩ :=
    pathGraph_adj.mpr (Or.inl rfl)
  have h1 : sierpinskiTwoIsoPathGraph m (natToFin2 m d) = ⟨d, by omega⟩ :=
    (sierpinskiTwoIsoPathGraph m).right_inv ⟨d, by omega⟩
  have h2 : sierpinskiTwoIsoPathGraph m (natToFin2 m (d + 1)) = ⟨d + 1, hd⟩ :=
    (sierpinskiTwoIsoPathGraph m).right_inv ⟨d + 1, hd⟩
  have hs2 : (sierpinskiK m 2).Adj (natToFin2 m d) (natToFin2 m (d + 1)) := by
    rw [← (sierpinskiTwoIsoPathGraph m).map_rel_iff, h1, h2]
    exact hpath
  exact ((fin2ToAvoidEmb a).sierpinskiGraphMap m).map_rel_iff.mpr hs2

private lemma idxToAvoid_isStepOrStay (a : Fin 3) (m d₁ d₂ : ℕ)
    (hd₁ : d₁ < 2 ^ m) (hd₂ : d₂ < 2 ^ m) (hdist : Nat.dist d₁ d₂ ≤ 1) :
    (sierpinskiK m 3).IsStepOrStay (idxToAvoid a m d₁) (idxToAvoid a m d₂) := by
  rcases eq_or_ne d₁ d₂ with rfl | hne
  · exact .inl rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain rfl : d₂ = d₁ + 1 := by rw [Nat.dist] at hdist; omega
      exact .inr (idxToAvoid_adj_succ a m d₁ hd₂)
    · obtain rfl : d₁ = d₂ + 1 := by rw [Nat.dist] at hdist; omega
      exact .inr (idxToAvoid_adj_succ a m d₂ hd₁).symm

private lemma fin3_cases (a b : Fin 3) : b = a ∨ b = a + 1 ∨ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin3_ne_add_one (a : Fin 3) : a ≠ a + 1 := by fin_cases a <;> decide
private lemma fin3_ne_add_two (a : Fin 3) : a ≠ a + 2 := by fin_cases a <;> decide
private lemma fin3_add_one_ne_add_two (a : Fin 3) : a + 1 ≠ a + 2 := by fin_cases a <;> decide

private lemma dist_sierpinskiK_const_of_ne (n : ℕ) {a b : Fin 3} (hne : a ≠ b) :
    (sierpinskiK n 3).dist (Function.const (Fin n) a) (Function.const (Fin n) b) = 2 ^ n - 1 := by
  have heq := edist_sierpinskiK_const_eq_of_forall_ne n (u := Function.const (Fin n) a)
    (a := b) (fun _ ↦ hne)
  rw [SimpleGraph.dist, heq, ENat.toNat_natCast]

private lemma dist_sierpinskiK_adj_le (n : ℕ) {u v : Fin n → Fin 3}
    (hadj : (sierpinskiK n 3).Adj u v) (w : Fin n → Fin 3) :
    Nat.dist ((sierpinskiK n 3).dist u w) ((sierpinskiK n 3).dist v w) ≤ 1 := by
  have hconn := connected_sierpinskiK n (k := 3) (by decide)
  have h1 := hconn.dist_triangle (u := u) (v := v) (w := w)
  have h2 := hconn.dist_triangle (u := v) (v := u) (w := w)
  rw [dist_eq_one_iff_adj.mpr hadj] at h1
  rw [dist_eq_one_iff_adj.mpr hadj.symm] at h2
  rw [Nat.dist]
  omega

private lemma sierpinskiK_cons_isStepOrStay {n : ℕ} (c : Fin 3) {u v : Fin n → Fin 3}
    (h : (sierpinskiK n 3).IsStepOrStay u v) :
    (sierpinskiK (n + 1) 3).IsStepOrStay (Fin.cons c u) (Fin.cons c v) := by
  rcases h with rfl | hadj
  · exact .inl rfl
  · exact .inr ((sierpinskiK_succ_adj_cons_iff n 3 c c u v).mpr (Or.inl ⟨rfl, hadj⟩))

private lemma bridge_avoid_adj (a : Fin 3) (m : ℕ) :
    (sierpinskiK (m + 1) 3).Adj
      (Fin.cons (a + 1) (Function.const (Fin m) (a + 2)))
      (Fin.cons (a + 2) (Function.const (Fin m) (a + 1))) :=
  (sierpinskiK_succ_adj_cons_iff m 3 _ _ _ _).mpr
    (Or.inr ⟨fin3_add_one_ne_add_two a, rfl, rfl⟩)

private noncomputable def sigmaFoldHead (a : Fin 3) (n : ℕ) (u : Fin (n + 1) → Fin 3) :
    Fin (n + 2) → Fin 3 :=
  let b := u 0
  let z := Fin.tail u
  if b = a then
    if (sierpinskiK n 3).dist z (Function.const (Fin n) (a + 1)) <
        (sierpinskiK n 3).dist z (Function.const (Fin n) (a + 2)) then
      Fin.cons (a + 1) (Function.const (Fin (n + 1)) (a + 2))
    else
      Fin.cons (a + 2) (Function.const (Fin (n + 1)) (a + 1))
  else if b = a + 1 then
    Fin.cons (a + 1) (idxToAvoid a (n + 1)
      (2 ^ n + (sierpinskiK n 3).dist z (Function.const (Fin n) (a + 1))))
  else
    Fin.cons (a + 2) (idxToAvoid a (n + 1)
      (2 ^ n - 1 - (sierpinskiK n 3).dist z (Function.const (Fin n) (a + 2))))

private noncomputable def sigmaDir (a : Fin 3) :
    (n : ℕ) → (Fin n → Fin 3) → (Fin n → Fin 3)
  | 0, x => x
  | 1, x => fun _ ↦ if x 0 = a then a + 1 else x 0
  | n + 2, x =>
      if x 0 = a then sigmaFoldHead a n (Fin.tail x)
      else Fin.cons (x 0) (sigmaDir a (n + 1) (Fin.tail x))

private lemma sigmaFoldHead_ne (a : Fin 3) (n : ℕ) (u : Fin (n + 1) → Fin 3) (i : Fin (n + 2)) :
    sigmaFoldHead a n u i ≠ a := by
  cases i using Fin.cases with
  | zero =>
    dsimp [sigmaFoldHead]
    split_ifs
    · exact (fin3_ne_add_one a).symm
    · exact (fin3_ne_add_two a).symm
    · exact (fin3_ne_add_one a).symm
    · exact (fin3_ne_add_two a).symm
  | succ j =>
    dsimp [sigmaFoldHead]
    split_ifs
    · exact (fin3_ne_add_two a).symm
    · exact (fin3_ne_add_one a).symm
    · exact idxToAvoid_ne a (n + 1) _ j
    · exact idxToAvoid_ne a (n + 1) _ j

private lemma sigmaDir_ne (a : Fin 3) (n : ℕ) (x : Fin n → Fin 3) (i : Fin n) :
    sigmaDir a n x i ≠ a := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases n with
    | zero =>
      dsimp [sigmaDir]
      split_ifs with h
      · exact (fin3_ne_add_one a).symm
      · exact h
    | succ m =>
      dsimp [sigmaDir]
      split_ifs
      · exact sigmaFoldHead_ne a m (Fin.tail x) i
      · cases i using Fin.cases with
        | zero => assumption
        | succ j => exact ih (Fin.tail x) j

private lemma sigmaDir_eq_self (a : Fin 3) (n : ℕ) {x : Fin n → Fin 3}
    (hx : ∀ i : Fin n, x i ≠ a) : sigmaDir a n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      funext i
      rw [Fin.eq_zero i]
      dsimp [sigmaDir]
      simp [hx 0]
    | succ m =>
      dsimp [sigmaDir]
      have htail : sigmaDir a (m + 1) (Fin.tail x) = Fin.tail x := ih (fun j ↦ hx j.succ)
      simp only [hx 0, ↓reduceIte, htail, Fin.cons_self_tail]

private lemma sigmaFoldHead_same_head_isStepOrStay (a : Fin 3) (n : ℕ) {b : Fin 3}
    {z₁ z₂ : Fin n → Fin 3} (hadj : (sierpinskiK n 3).Adj z₁ z₂) :
    (sierpinskiK (n + 2) 3).IsStepOrStay
      (sigmaFoldHead a n (Fin.cons b z₁)) (sigmaFoldHead a n (Fin.cons b z₂)) := by
  have h12 := bridge_avoid_adj a (n + 1)
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hpow1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  have hd1 := dist_sierpinskiK_le n z₁ (Function.const (Fin n) (a + 1))
  have hd2 := dist_sierpinskiK_le n z₂ (Function.const (Fin n) (a + 1))
  have he1 := dist_sierpinskiK_le n z₁ (Function.const (Fin n) (a + 2))
  have he2 := dist_sierpinskiK_le n z₂ (Function.const (Fin n) (a + 2))
  rcases fin3_cases a b with rfl | rfl | rfl
  · simp only [sigmaFoldHead, Fin.cons_zero, Fin.tail_cons, ↓reduceIte]
    split_ifs
    · exact .inl rfl
    · exact .inr h12
    · exact .inr h12.symm
    · exact .inl rfl
  · simp only [sigmaFoldHead, Fin.cons_zero, Fin.tail_cons, (fin3_ne_add_one a).symm, ↓reduceIte]
    refine sierpinskiK_cons_isStepOrStay (a + 1) (idxToAvoid_isStepOrStay a (n + 1) _ _
      (by omega) (by omega) ?_)
    have hnd := dist_sierpinskiK_adj_le n hadj (Function.const (Fin n) (a + 1))
    rw [Nat.dist] at hnd ⊢
    omega
  · simp only [sigmaFoldHead, Fin.cons_zero, Fin.tail_cons, (fin3_ne_add_two a).symm,
      (fin3_add_one_ne_add_two a).symm, ↓reduceIte]
    refine sierpinskiK_cons_isStepOrStay (a + 2) (idxToAvoid_isStepOrStay a (n + 1) _ _
      (by omega) (by omega) ?_)
    have hnd := dist_sierpinskiK_adj_le n hadj (Function.const (Fin n) (a + 2))
    rw [Nat.dist] at hnd ⊢
    omega

private lemma sigmaFoldHead_bridge_isStepOrStay_aux (a : Fin 3) (n : ℕ) {b₁ b₂ : Fin 3}
    (h12 : (b₁ = a ∧ b₂ = a + 1) ∨ (b₁ = a ∧ b₂ = a + 2) ∨ (b₁ = a + 1 ∧ b₂ = a + 2)) :
    (sierpinskiK (n + 2) 3).IsStepOrStay
      (sigmaFoldHead a n (Fin.cons b₁ (Function.const (Fin n) b₂)))
      (sigmaFoldHead a n (Fin.cons b₂ (Function.const (Fin n) b₁))) := by
  have hbridge := bridge_avoid_adj a (n + 1)
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hpow1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  rcases h12 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · rw [hb1, hb2]
    simp only [sigmaFoldHead, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
      (fin3_ne_add_one a).symm, SimpleGraph.dist_self,
      dist_sierpinskiK_const_of_ne n (fin3_add_one_ne_add_two a),
      dist_sierpinskiK_const_of_ne n (fin3_ne_add_one a)]
    rw [show 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 from by omega, idxToAvoid_two_pow_sub_one]
    split_ifs
    · exact .inl rfl
    · exact .inr hbridge.symm
  · rw [hb1, hb2]
    simp only [sigmaFoldHead, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
      (fin3_ne_add_two a).symm, (fin3_add_one_ne_add_two a).symm, SimpleGraph.dist_self,
      dist_sierpinskiK_const_of_ne n (fin3_add_one_ne_add_two a).symm,
      dist_sierpinskiK_const_of_ne n (fin3_ne_add_two a)]
    rw [Nat.sub_self, idxToAvoid_zero]
    split_ifs
    · exact .inr hbridge
    · exact .inl rfl
  · rw [hb1, hb2]
    simp only [sigmaFoldHead, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
      (fin3_ne_add_one a).symm, (fin3_ne_add_two a).symm, (fin3_add_one_ne_add_two a).symm,
      dist_sierpinskiK_const_of_ne n (fin3_add_one_ne_add_two a).symm,
      dist_sierpinskiK_const_of_ne n (fin3_add_one_ne_add_two a)]
    rw [show 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 from by omega, Nat.sub_self,
      idxToAvoid_two_pow_sub_one, idxToAvoid_zero]
    exact .inr hbridge

private lemma sigmaFoldHead_isStepOrStay (a : Fin 3) (n : ℕ) {u v : Fin (n + 1) → Fin 3}
    (hadj : (sierpinskiK (n + 1) 3).Adj u v) :
    (sierpinskiK (n + 2) 3).IsStepOrStay (sigmaFoldHead a n u) (sigmaFoldHead a n v) := by
  rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v] at hadj ⊢
  rw [sierpinskiK_succ_adj_cons_iff] at hadj
  rcases hadj with ⟨h0, htail⟩ | ⟨hne, hu, hv⟩
  · rw [h0]
    exact sigmaFoldHead_same_head_isStepOrStay a n htail
  · rw [hu, hv]
    rcases fin3_cases a (u 0) with hu0 | hu0 | hu0 <;>
      rcases fin3_cases a (v 0) with hv0 | hv0 | hv0
    · exact (hne (hu0.trans hv0.symm)).elim
    · exact sigmaFoldHead_bridge_isStepOrStay_aux a n (Or.inl ⟨hu0, hv0⟩)
    · exact sigmaFoldHead_bridge_isStepOrStay_aux a n (Or.inr (Or.inl ⟨hu0, hv0⟩))
    · exact (sigmaFoldHead_bridge_isStepOrStay_aux a n (Or.inl ⟨hv0, hu0⟩)).symm
    · exact (hne (hu0.trans hv0.symm)).elim
    · exact sigmaFoldHead_bridge_isStepOrStay_aux a n (Or.inr (Or.inr ⟨hu0, hv0⟩))
    · exact (sigmaFoldHead_bridge_isStepOrStay_aux a n (Or.inr (Or.inl ⟨hv0, hu0⟩))).symm
    · exact (sigmaFoldHead_bridge_isStepOrStay_aux a n (Or.inr (Or.inr ⟨hv0, hu0⟩))).symm
    · exact (hne (hu0.trans hv0.symm)).elim

private lemma sigmaDir_const_a_one (a : Fin 3) :
    sigmaDir a 1 (Function.const (Fin 1) a) = Function.const (Fin 1) (a + 1) := by
  funext i; rw [Fin.eq_zero i]; simp [sigmaDir]

private lemma sigmaDir_const_a_succ (a : Fin 3) (m : ℕ) :
    sigmaDir a (m + 2) (Function.const (Fin (m + 2)) a) =
      Fin.cons (a + 2) (Function.const (Fin (m + 1)) (a + 1)) := by
  have h1 : Fin.tail (Function.const (Fin (m + 2)) a) = Function.const (Fin (m + 1)) a := rfl
  have h2 : Fin.tail (Function.const (Fin (m + 1)) a) = Function.const (Fin m) a := rfl
  simp only [sigmaDir, sigmaFoldHead, Function.const_apply, ↓reduceIte, h1, h2,
    dist_sierpinskiK_const_of_ne m (fin3_ne_add_one a),
    dist_sierpinskiK_const_of_ne m (fin3_ne_add_two a), lt_self_iff_false]

private lemma sigmaFoldHead_bridge_top (a : Fin 3) (n : ℕ) {b : Fin 3} (hb : b ≠ a) :
    (sierpinskiK (n + 2) 3).IsStepOrStay
      (sigmaFoldHead a n (Function.const (Fin (n + 1)) b))
      (Fin.cons b (sigmaDir a (n + 1) (Function.const (Fin (n + 1)) a))) := by
  have hct (c : Fin 3) : Fin.tail (Function.const (Fin (n + 1)) c) = Function.const (Fin n) c := rfl
  rcases fin3_cases a b with rfl | rfl | rfl
  · exact (hb rfl).elim
  · simp only [sigmaFoldHead, Function.const_apply, (fin3_ne_add_one a).symm, ↓reduceIte,
      hct, SimpleGraph.dist_self, add_zero, idxToAvoid_pow]
    cases n with
    | zero =>
      rw [sigmaDir_const_a_one]
      have hconst : Function.const (Fin 1) (a + 1) =
          Fin.cons (a + 1) (Function.const (Fin 0) (a + 2)) :=
        funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      rw [hconst]
      exact .inr ((sierpinskiK_succ_adj_cons_iff 1 3 _ _ _ _).mpr (Or.inl ⟨rfl,
        (sierpinskiK_succ_adj_cons_iff 0 3 _ _ _ _).mpr
          (Or.inr ⟨(fin3_add_one_ne_add_two a).symm, rfl, rfl⟩)⟩))
    | succ m => rw [sigmaDir_const_a_succ]; exact .inl rfl
  · simp only [sigmaFoldHead, Function.const_apply, (fin3_ne_add_two a).symm,
      (fin3_add_one_ne_add_two a).symm, ↓reduceIte, hct, SimpleGraph.dist_self,
      Nat.sub_zero, idxToAvoid_pow_sub_one]
    cases n with
    | zero =>
      rw [sigmaDir_const_a_one]
      exact .inl (funext fun i ↦ by fin_cases i <;> rfl)
    | succ m =>
      rw [sigmaDir_const_a_succ]
      exact .inr ((sierpinskiK_succ_adj_cons_iff (m + 2) 3 _ _ _ _).mpr
        (Or.inl ⟨rfl, bridge_avoid_adj a (m + 1)⟩))

private lemma sigmaDir_isStepOrStay (a : Fin 3) (n : ℕ) {x y : Fin n → Fin 3}
    (h : (sierpinskiK n 3).IsStepOrStay x y) :
    (sierpinskiK n 3).IsStepOrStay (sigmaDir a n x) (sigmaDir a n y) := by
  induction n with
  | zero => exact .inl (Subsingleton.elim _ _)
  | succ n ih =>
    cases n with
    | zero =>
      rcases h with rfl | _
      · exact .inl rfl
      · by_cases heq : sigmaDir a 1 x = sigmaDir a 1 y
        · exact .inl heq
        · refine .inr ?_
          rw [← Fin.cons_self_tail (sigmaDir a 1 x), ← Fin.cons_self_tail (sigmaDir a 1 y),
            sierpinskiK_succ_adj_cons_iff]
          exact Or.inr ⟨fun h0 ↦ heq (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0),
            Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    | succ m =>
      rcases h with rfl | hadj
      · exact .inl rfl
      · rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, sierpinskiK_succ_adj_cons_iff]
          at hadj
        rcases hadj with ⟨h0, htail⟩ | ⟨hne, hx, hy⟩
        · by_cases hxa : x 0 = a
          · have hya : y 0 = a := h0.symm.trans hxa
            simp only [sigmaDir, hxa, hya, ↓reduceIte]
            exact sigmaFoldHead_isStepOrStay a m htail
          · have hya : y 0 ≠ a := fun h ↦ hxa (h0.trans h)
            simp only [sigmaDir, hxa, ↓reduceIte, ← h0]
            exact sierpinskiK_cons_isStepOrStay (x 0) (ih (.inr htail))
        · by_cases hxa : x 0 = a
          · have hya : y 0 ≠ a := fun h ↦ hne (hxa.trans h.symm)
            simp only [sigmaDir, hxa, hya, ↓reduceIte, hx, hy]
            exact sigmaFoldHead_bridge_top a m hya
          · by_cases hya : y 0 = a
            · simp only [sigmaDir, hxa, hya, ↓reduceIte, hx, hy]
              exact (sigmaFoldHead_bridge_top a m hxa).symm
            · have hfix (z : Fin (m + 2) → Fin 3) (hz0 : z 0 ≠ a) {c : Fin 3} (hc : c ≠ a)
                  (hzt : Fin.tail z = Function.const (Fin (m + 1)) c) :
                  sigmaDir a (m + 2) z = z := by
                refine sigmaDir_eq_self a (m + 2) fun i ↦ ?_
                cases i using Fin.cases with
                | zero => exact hz0
                | succ j => change Fin.tail z j ≠ a; rw [hzt]; exact hc
              rw [hfix x hxa hya hx, hfix y hya hxa hy]
              refine .inr ?_
              rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hx, hy,
                sierpinskiK_succ_adj_cons_iff]
              exact Or.inr ⟨hne, rfl, rfl⟩

private lemma fin3_neg_add_one (q : Fin 3) : -(q + 1) = -q + 2 := by fin_cases q <;> decide
private lemma fin3_opp_cases (a b : Fin 3) (hne : a ≠ b) : b = a + 2 ∨ a = b + 2 := by
  fin_cases a <;> fin_cases b <;> simp_all
private lemma fin3_add_two_eq_add_one {a b : Fin 3} (h : b = a + 2) : a = b + 1 := by
  subst h; fin_cases a <;> decide
private lemma fin3_neg_add_two_add_one (q : Fin 3) : -q + 2 + 1 = -q := by fin_cases q <;> decide
private lemma fin3_neg_bridge_val (a : Fin 3) (p : ℕ) (hp : 0 < p) :
    (-(a + 2)).val * p = ((-a).val * p + p) % (3 * p) := by
  fin_cases a
  · change 1 * p = (0 * p + p) % (3 * p)
    rw [one_mul, zero_mul, zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · change 0 * p = (2 * p + p) % (3 * p)
    rw [zero_mul, show 2 * p + p = 3 * p from by ring, Nat.mod_self]
  · change 2 * p = (1 * p + p) % (3 * p)
    rw [one_mul, show p + p = 2 * p from by ring]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private def cycleBlock (r : ℕ) (t : Fin (3 * 2 ^ r)) : Fin 3 :=
  ⟨t.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := t.isLt; omega)⟩

private def cycleToVert (r : ℕ) (t : Fin (3 * 2 ^ r)) : Fin (r + 1) → Fin 3 :=
  Fin.cons (-(cycleBlock r t)) (idxToAvoid (-(cycleBlock r t)) r (t.val % 2 ^ r))

private lemma cycleToVert_adj_add_one (r : ℕ) (t : Fin (3 * 2 ^ r)) :
    (sierpinskiK (r + 1) 3).Adj (cycleToVert r t) (cycleToVert r (t + 1)) := by
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hm3 : 3 ≤ 3 * 2 ^ r := by omega
  have ht := t.isLt
  have hdiv_lt : t.val / 2 ^ r < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hmod_lt : t.val % 2 ^ r < 2 ^ r := Nat.mod_lt t.val hpos
  have hdiv_mod := Nat.div_add_mod t.val (2 ^ r)
  have hadd_val : (t + 1).val = if t.val + 1 < 3 * 2 ^ r then t.val + 1 else 0 := by
    rw [Fin.val_add, Fin.val_one' (3 * 2 ^ r), Nat.mod_eq_of_lt (by omega : 1 < 3 * 2 ^ r)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · simp [show t.val + 1 = 3 * 2 ^ r from by omega]
  by_cases hwrap : t.val % 2 ^ r + 1 < 2 ^ r
  · have hlt_sum : t.val + 1 < 3 * 2 ^ r := by nlinarith
    have hv1 : (t + 1).val = t.val + 1 := by simp [hadd_val, hlt_sum]
    have hsplit : t.val + 1 = (t.val % 2 ^ r + 1) + 2 ^ r * (t.val / 2 ^ r) := by omega
    have hq : cycleBlock r (t + 1) = cycleBlock r t := by
      apply Fin.ext
      dsimp [cycleBlock]
      rw [hv1, hsplit, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hwrap, zero_add]
    have hr : (t + 1).val % 2 ^ r = t.val % 2 ^ r + 1 := by
      rw [hv1, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
    dsimp [cycleToVert]
    rw [hq, hr]
    exact (sierpinskiK_succ_adj_cons_iff r 3 _ _ _ _).mpr
      (Or.inl ⟨rfl, idxToAvoid_adj_succ (-(cycleBlock r t)) r (t.val % 2 ^ r) hwrap⟩)
  · have hmod_end : t.val % 2 ^ r = 2 ^ r - 1 := by omega
    have hq_succ : cycleBlock r (t + 1) = cycleBlock r t + 1 ∧ (t + 1).val % 2 ^ r = 0 := by
      by_cases hq2 : (cycleBlock r t).val < 2
      · have hq_lt : t.val / 2 ^ r < 2 := hq2
        have hlt_sum : t.val + 1 < 3 * 2 ^ r := by nlinarith
        have hv1 : (t + 1).val = 2 ^ r * (t.val / 2 ^ r + 1) := by
          simp only [hadd_val, hlt_sum, ↓reduceIte]
          nlinarith
        have hcb_val : (cycleBlock r t).val = t.val / 2 ^ r := rfl
        have hc_succ : (cycleBlock r t + 1).val = t.val / 2 ^ r + 1 := by
          rw [Fin.val_add, Fin.val_one' 3, Nat.mod_eq_of_lt (by omega : 1 < 3), hcb_val,
            Nat.mod_eq_of_lt (by omega)]
        refine ⟨Fin.ext ?_, by rw [hv1, Nat.mul_mod_right]⟩
        rw [hc_succ]
        change (t + 1).val / 2 ^ r = t.val / 2 ^ r + 1
        rw [hv1, Nat.mul_div_right _ hpos]
      · have hq_eq2 : t.val / 2 ^ r = 2 := by dsimp [cycleBlock] at hq2; omega
        have hlast : ¬ t.val + 1 < 3 * 2 ^ r := by rw [hq_eq2, hmod_end] at hdiv_mod; omega
        have hv1 : (t + 1).val = 0 := by simp [hadd_val, hlast]
        have hcb : cycleBlock r t = 2 := Fin.ext hq_eq2
        refine ⟨Fin.ext ?_, by rw [hv1, Nat.zero_mod]⟩
        rw [hcb]
        change (t + 1).val / 2 ^ r = (2 + 1 : Fin 3).val
        rw [hv1, Nat.zero_div]
        rfl
    dsimp [cycleToVert]
    rw [hq_succ.1, hq_succ.2, hmod_end, idxToAvoid_two_pow_sub_one, idxToAvoid_zero,
      fin3_neg_add_one, fin3_neg_add_two_add_one, sierpinskiK_succ_adj_cons_iff]
    exact Or.inr ⟨fin3_ne_add_two _, rfl, rfl⟩

private def cycleToVertHom (r : ℕ) :
    cycleGraph (3 * 2 ^ r) →g sierpinskiK (r + 1) 3 where
  toFun := cycleToVert r
  map_rel' {t₁ t₂} h := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact cycleToVert_adj_add_one r t₁
    · exact (cycleToVert_adj_add_one r t₂).symm

private noncomputable def vertToCycle (r : ℕ) (x : Fin (r + 1) → Fin 3) : Fin (3 * 2 ^ r) :=
  ⟨(-x 0).val * 2 ^ r + fin2ToNat r (avoidToFin2 (x 0) ∘ sigmaDir (x 0) r (Fin.tail x)), by
    have ha : (-x 0).val < 3 := (-x 0).isLt
    have hu : fin2ToNat r (avoidToFin2 (x 0) ∘ sigmaDir (x 0) r (Fin.tail x)) < 2 ^ r :=
      fin2ToNat_lt r _
    nlinarith⟩

private lemma vertToCycle_val (r : ℕ) (x : Fin (r + 1) → Fin 3) :
    (vertToCycle r x).val =
      (-x 0).val * 2 ^ r + fin2ToNat r (avoidToFin2 (x 0) ∘ sigmaDir (x 0) r (Fin.tail x)) :=
  rfl

private lemma vertToCycle_cycleToVert (r : ℕ) (t : Fin (3 * 2 ^ r)) :
    vertToCycle r (cycleToVert r t) = t := by
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hfix := sigmaDir_eq_self (-(cycleBlock r t)) r
    (idxToAvoid_ne (-(cycleBlock r t)) r (t.val % 2 ^ r))
  have hcomp : avoidToFin2 (-(cycleBlock r t)) ∘
      idxToAvoid (-(cycleBlock r t)) r (t.val % 2 ^ r) = natToFin2 r (t.val % 2 ^ r) :=
    funext fun _ ↦ avoidToFin2_fin2ToAvoid _ _
  ext
  rw [vertToCycle_val]
  dsimp [cycleToVert]
  simp only [Fin.cons_zero, Fin.tail_cons, neg_neg]
  rw [hfix, hcomp, fin2ToNat_natToFin2 r (t.val % 2 ^ r) (Nat.mod_lt t.val hpos)]
  exact Nat.div_add_mod' t.val (2 ^ r)

private lemma avoidToFin2_isStepOrStay (a : Fin 3) (r : ℕ) {w₁ w₂ : Fin r → Fin 3}
    (hw₁ : ∀ i : Fin r, w₁ i ≠ a) (hw₂ : ∀ i : Fin r, w₂ i ≠ a)
    (h : (sierpinskiK r 3).IsStepOrStay w₁ w₂) :
    (sierpinskiK r 2).IsStepOrStay (avoidToFin2 a ∘ w₁) (avoidToFin2 a ∘ w₂) := by
  rcases h with rfl | hadj
  · exact .inl rfl
  · refine .inr ?_
    have h1 : fin2ToAvoid a ∘ (avoidToFin2 a ∘ w₁) = w₁ :=
      funext fun i ↦ fin2ToAvoid_avoidToFin2 a (w₁ i) (hw₁ i)
    have h2 : fin2ToAvoid a ∘ (avoidToFin2 a ∘ w₂) = w₂ :=
      funext fun i ↦ fin2ToAvoid_avoidToFin2 a (w₂ i) (hw₂ i)
    rw [← ((fin2ToAvoidEmb a).sierpinskiGraphMap r).map_rel_iff]
    change (sierpinskiK r 3).Adj (fin2ToAvoid a ∘ (avoidToFin2 a ∘ w₁))
      (fin2ToAvoid a ∘ (avoidToFin2 a ∘ w₂))
    rwa [h1, h2]

private lemma vertToCycle_same_head_adj (r : ℕ) {x y : Fin (r + 1) → Fin 3}
    (h0 : x 0 = y 0)
    (hsucc : fin2ToNat r (avoidToFin2 (x 0) ∘ sigmaDir (x 0) r (Fin.tail x)) + 1 =
      fin2ToNat r (avoidToFin2 (y 0) ∘ sigmaDir (y 0) r (Fin.tail y))) :
    (cycleGraph (3 * 2 ^ r)).Adj (vertToCycle r x) (vertToCycle r y) := by
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hm3 : 3 ≤ 3 * 2 ^ r := by omega
  have hsum_lt : (vertToCycle r x).val + 1 < 3 * 2 ^ r := by
    rw [vertToCycle_val]
    have ha := (-x 0).isLt
    have hu := fin2ToNat_lt r (avoidToFin2 (y 0) ∘ sigmaDir (y 0) r (Fin.tail y))
    nlinarith
  have heq : vertToCycle r y = vertToCycle r x + 1 := by
    ext
    rw [Fin.val_add, Fin.val_one' (3 * 2 ^ r), Nat.mod_eq_of_lt (by omega : 1 < 3 * 2 ^ r),
      Nat.mod_eq_of_lt hsum_lt, vertToCycle_val, vertToCycle_val]
    rw [← h0] at hsucc ⊢
    omega
  rw [heq]
  exact TauCeti.cycleGraph_adj_add_one hm3 (vertToCycle r x)

private lemma vertToCycle_bridge_succ (r : ℕ) {x y : Fin (r + 1) → Fin 3}
    (hy_eq : y 0 = x 0 + 2) (hx : Fin.tail x = Function.const (Fin r) (y 0))
    (hy : Fin.tail y = Function.const (Fin r) (x 0)) :
    (cycleGraph (3 * 2 ^ r)).Adj (vertToCycle r x) (vertToCycle r y) := by
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hm3 : 3 ≤ 3 * 2 ^ r := by omega
  have hfix_x : sigmaDir (x 0) r (Fin.tail x) = Function.const (Fin r) (y 0) := by
    rw [hx]
    exact sigmaDir_eq_self (x 0) r fun _ ↦ hy_eq.symm ▸ (fin3_ne_add_two _).symm
  have hfix_y : sigmaDir (y 0) r (Fin.tail y) = Function.const (Fin r) (x 0) := by
    rw [hy]
    exact sigmaDir_eq_self (y 0) r fun _ ↦ hy_eq.symm ▸ fin3_ne_add_two _
  have hux : avoidToFin2 (x 0) ∘ sigmaDir (x 0) r (Fin.tail x) = Function.const (Fin r) 1 := by
    funext i; rw [hfix_x]; simp [avoidToFin2, hy_eq]
  have huy : avoidToFin2 (y 0) ∘ sigmaDir (y 0) r (Fin.tail y) = Function.const (Fin r) 0 := by
    have hx_eq := fin3_add_two_eq_add_one hy_eq
    funext i; rw [hfix_y]; simp [avoidToFin2, hx_eq]
  have hsucc : vertToCycle r y = vertToCycle r x + 1 := by
    ext
    rw [Fin.val_add, Fin.val_one' (3 * 2 ^ r), Nat.mod_eq_of_lt (by omega : 1 < 3 * 2 ^ r),
      vertToCycle_val, vertToCycle_val, hux, huy, fin2ToNat_const_one, fin2ToNat_const_zero,
      add_zero, hy_eq, fin3_neg_bridge_val (x 0) (2 ^ r) hpos]
    have : (-x 0).val * 2 ^ r + (2 ^ r - 1) + 1 = (-x 0).val * 2 ^ r + 2 ^ r := by omega
    rw [this]
  rw [hsucc]
  exact TauCeti.cycleGraph_adj_add_one hm3 (vertToCycle r x)

private lemma vertToCycle_isStepOrStay (r : ℕ) {x y : Fin (r + 1) → Fin 3}
    (h : (sierpinskiK (r + 1) 3).IsStepOrStay x y) :
    (cycleGraph (3 * 2 ^ r)).IsStepOrStay (vertToCycle r x) (vertToCycle r y) := by
  rcases h with rfl | hadj
  · exact .inl rfl
  · rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, sierpinskiK_succ_adj_cons_iff] at hadj
    rcases hadj with ⟨h0, htail⟩ | ⟨hne, hx, hy⟩
    · have hw := sigmaDir_isStepOrStay (x 0) r (.inr htail)
      have hu := avoidToFin2_isStepOrStay (x 0) r
        (sigmaDir_ne (x 0) r (Fin.tail x)) (sigmaDir_ne (x 0) r (Fin.tail y)) hw
      rcases hu with heq | hadj2
      · refine .inl (Fin.ext ?_)
        rw [vertToCycle_val, vertToCycle_val, ← h0]
        exact congrArg ((-x 0).val * 2 ^ r + fin2ToNat r ·) heq
      · have hpath := (fin2ToNat_adj_iff r _ _).mpr hadj2
        rw [pathGraph_adj] at hpath
        rcases hpath with hlt | hgt
        · exact .inr (vertToCycle_same_head_adj r h0 (by dsimp at hlt; simp only [← h0]; exact hlt))
        · exact .inr (vertToCycle_same_head_adj r h0.symm
            (by dsimp at hgt; rw [← h0]; exact hgt)).symm
    · rcases fin3_opp_cases (x 0) (y 0) hne with hy_eq | hx_eq
      · exact .inr (vertToCycle_bridge_succ r hy_eq hx hy)
      · exact .inr (vertToCycle_bridge_succ r hx_eq hy hx).symm

private lemma not_isRadiusCaptureWin_of_even_cycle_retract {V : Type*} {G : SimpleGraph V}
    (N m : ℕ) (hN : N = 2 * m) (hm : 2 ≤ m) (σ : V → Fin N) (ι : cycleGraph N →g G)
    (hret : ∀ t, σ (ι t) = t)
    (hstep : ∀ x y, G.IsStepOrStay x y → (cycleGraph N).IsStepOrStay (σ x) (σ y)) :
    ¬ IsRadiusCaptureWin G (m - 2) := by
  subst hN
  have hne0 : NeZero (2 * m) := ⟨by omega⟩
  let m0 : Fin (2 * m) := ⟨m, by omega⟩
  have hm0_double : m0 + m0 = 0 := Fin.ext (by
    change (m + m) % (2 * m) = 0
    rw [← two_mul, Nat.mod_self])
  let A : cycleGraph (2 * m) ≃g cycleGraph (2 * m) :=
    { toFun := fun x ↦ x + m0
      invFun := fun x ↦ x + m0
      left_inv := fun x ↦ by dsimp only; rw [add_assoc, hm0_double, add_zero]
      right_inv := fun x ↦ by dsimp only; rw [add_assoc, hm0_double, add_zero]
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_right_eq_sub] }
  have hA_dist : ∀ x : Fin (2 * m), (m : ℕ∞) ≤ (cycleGraph (2 * m)).edist x (A x) := by
    intro x
    have hhalf := half_le_edist_cycleGraph_add_half (n := 2 * m) (by omega) x
    have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m (by decide)
    have hAx : A x = ⟨(x.val + (2 * m) / 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
      ext
      change (x + m0).val = (x.val + (2 * m) / 2) % (2 * m)
      simp only [Fin.val_add, m0, hdiv]
    rw [hAx]
    simpa [hdiv] using hhalf
  refine not_isRadiusCaptureWin_of_invariant (fun c rp ↦ rp = ι (A (σ c)))
    (fun c₁ ↦ ⟨ι (A (σ c₁)), rfl⟩) ?_ ?_
  · intro c rp hcr hd
    subst hcr
    have h1 := edist_le_of_isStepOrStay σ hstep c (ι (A (σ c)))
    have hdist := hA_dist (σ c)
    rw [hret] at h1
    have hle : (m : ℕ∞) ≤ ((m - 2 : ℕ) : ℕ∞) := (hdist.trans h1).trans hd
    rw [Nat.cast_le] at hle
    omega
  · intro c rp c' hcr hc'
    subst hcr
    have hσ_step := hstep c c' hc'
    have hc_c' : (cycleGraph (2 * m)).edist (σ c) (σ c') ≤ 1 := by
      rcases hσ_step with heq | hadj
      · simp [heq]
      · exact (edist_eq_one_iff_adj.mpr hadj).le
    have h1 : (cycleGraph (2 * m)).edist (σ c') (A (σ c)) ≤
        G.edist c' (ι (A (σ c))) := by
      calc
        (cycleGraph (2 * m)).edist (σ c') (A (σ c))
          = (cycleGraph (2 * m)).edist (σ c') (σ (ι (A (σ c)))) := by rw [hret]
        _ ≤ G.edist c' (ι (A (σ c))) := edist_le_of_isStepOrStay σ hstep _ _
    have hdist := hA_dist (σ c)
    refine ⟨fun hd ↦ ?_, ι (A (σ c')), ?_, rfl⟩
    · have htri : (m : ℕ∞) ≤ 1 + ((m - 2 : ℕ) : ℕ∞) := by
        calc
          (m : ℕ∞) ≤ (cycleGraph (2 * m)).edist (σ c) (A (σ c)) := hdist
          _ ≤ (cycleGraph (2 * m)).edist (σ c) (σ c') +
                (cycleGraph (2 * m)).edist (σ c') (A (σ c)) := SimpleGraph.edist_triangle
          _ ≤ 1 + ((m - 2 : ℕ) : ℕ∞) := add_le_add hc_c' (h1.trans hd)
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at htri
      omega
    · rcases hσ_step with heq | hadj
      · exact .inl (congrArg (fun t ↦ ι (A t)) heq)
      · exact .inr (ι.map_rel (A.map_rel_iff.mpr hadj))

/-- Lower bound for $S(n, 3)$ ($n \ge 2$): the cop cannot force capture within radius
$3 \cdot 2^{n - 2} - 2$. -/
theorem not_isRadiusCaptureWin_sierpinskiK_three {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsRadiusCaptureWin (sierpinskiK n 3) (3 * 2 ^ (n - 2) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  exact not_isRadiusCaptureWin_of_even_cycle_retract (3 * 2 ^ (m + 1)) (3 * 2 ^ m)
    (by rw [Nat.pow_succ]; ring) (by omega) (vertToCycle (m + 1)) (cycleToVertHom (m + 1))
    (vertToCycle_cycleToVert (m + 1)) (fun _ _ h ↦ vertToCycle_isStepOrStay (m + 1) h)

/-- **Repaired Theorem 18 (`main.tex:467`)**: for every $n \ge 3$ (and
in fact for all $n \ge 2$), $\mathrm{rc}(S(n, 3)) = 3 \cdot 2^{n - 2} - 1$. -/
theorem radiusCaptureNumber_sierpinskiK_three {n : ℕ} (hn : 3 ≤ n) :
    radiusCaptureNumber (sierpinskiK n 3) = ((3 * 2 ^ (n - 2) - 1 : ℕ) : ℕ∞) := by
  have hn2 : 2 ≤ n := by omega
  have h1 : 1 ≤ 3 * 2 ^ (n - 2) := by have := Nat.one_le_pow (n - 2) 2 (by decide); omega
  refine le_antisymm (radiusCaptureNumber_sierpinskiK_three_le hn2)
    (le_radiusCaptureNumber_of_not_win fun _ ↦ ?_)
  rw [show 3 * 2 ^ (n - 2) - 1 - 1 = 3 * 2 ^ (n - 2) - 2 from by omega]
  exact not_isRadiusCaptureWin_sierpinskiK_three hn2

/-- Exact radius of $S(n, 3)$ for $n \ge 2$: $\mathrm{rad}(S(n, 3)) = 3 \cdot 2^{n - 2}$
(`main.tex:471`). -/
theorem radius_sierpinskiK_three {n : ℕ} (hn : 2 ≤ n) :
    (sierpinskiK n 3).radius = ((3 * 2 ^ (n - 2) : ℕ) : ℕ∞) := by
  refine le_antisymm (radius_sierpinskiK_three_le hn) ?_
  have h1 : 1 ≤ 3 * 2 ^ (n - 2) := by have := Nat.one_le_pow (n - 2) 2 (by decide); omega
  have hge : ((3 * 2 ^ (n - 2) - 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber (sierpinskiK n 3) := by
    refine le_radiusCaptureNumber_of_not_win fun _ ↦ ?_
    rw [show 3 * 2 ^ (n - 2) - 1 - 1 = 3 * 2 ^ (n - 2) - 2 from by omega]
    exact not_isRadiusCaptureWin_sierpinskiK_three hn
  have hsub := hge.trans (radiusCaptureNumber_le_radius_sub_one (connected_sierpinskiK n (k := 3)
    (by decide)))
  have hne_top : (sierpinskiK n 3).radius ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (radius_sierpinskiK_three_le hn)
  rw [← ENat.natCast_toNat hne_top] at hsub ⊢
  conv at hsub => rhs; rw [← Nat.cast_one, ← ENat.natCast_sub]
  rw [Nat.cast_le] at hsub
  exact Nat.cast_le.mpr (by omega)

end FoldingAndLowerBound

/-! ### 5. Small Cases ($n \in \{0, 1, 2\}$), Figure 2 ($S(3, 3)$), and $S(3, 4)$ -/

section SmallCasesAndExamples

/-- Small case $n = 0$ (`main.tex:480`): $\mathrm{rc}(S(0, 3)) = 0$. -/
theorem radiusCaptureNumber_sierpinskiK_zero_three :
    radiusCaptureNumber (sierpinskiK 0 3) = 0 :=
  radiusCaptureNumber_of_subsingleton (sierpinskiK 0 3)

/-- Small case $n = 0$ (`main.tex:480`): over `ℕ∞`, truncated subtraction gives
$\mathrm{rc}(S(0, 3)) = 0 = 0 - 1 = \mathrm{rad}(S(0, 3)) - 1$ (though over $\mathbb{Z}$ one has
$\mathrm{rc}(S(0, 3)) + 1 = 1 \ne 0 = \mathrm{rad}(S(0, 3))$; see
`radiusCaptureNumber_sierpinskiK_zero_three_add_one_ne_radius`). -/
theorem radiusCaptureNumber_sierpinskiK_zero_three_eq_radius_sub_one :
    radiusCaptureNumber (sierpinskiK 0 3) = (sierpinskiK 0 3).radius - 1 := by
  rw [radiusCaptureNumber_sierpinskiK_zero_three, radius_sierpinskiK_of_lt (by decide)]
  norm_num

/-- Discrepancy at $n = 0$ (`main.tex:480`): since $S(0, 3) \cong K_1$ has
$\mathrm{rc}(S(0, 3)) = 0$ and $\mathrm{rad}(S(0, 3)) = 0$, the untruncated relation
$\mathrm{rc}(S(0, 3)) + 1 = \mathrm{rad}(S(0, 3))$ fails (`1 ≠ 0`). -/
theorem radiusCaptureNumber_sierpinskiK_zero_three_add_one_ne_radius :
    radiusCaptureNumber (sierpinskiK 0 3) + 1 ≠ (sierpinskiK 0 3).radius := by
  rw [radiusCaptureNumber_sierpinskiK_zero_three, radius_sierpinskiK_of_lt (by decide)]
  norm_num

/-- Small case $n = 1$ (`main.tex:480`): $\mathrm{rc}(S(1, 3)) = 0$. -/
theorem radiusCaptureNumber_sierpinskiK_one_three :
    radiusCaptureNumber (sierpinskiK 1 3) = 0 := by
  rw [Iso.radiusCaptureNumber_eq sierpinskiKOneThreeIsoTop]
  exact radiusCaptureNumber_top

/-- Small case $n = 1$ (`main.tex:480`): $\mathrm{rc}(S(1, 3)) = \mathrm{rad}(S(1, 3)) - 1$. -/
theorem radiusCaptureNumber_sierpinskiK_one_three_eq_radius_sub_one :
    radiusCaptureNumber (sierpinskiK 1 3) = (sierpinskiK 1 3).radius - 1 := by
  rw [radiusCaptureNumber_sierpinskiK_one_three, radius_sierpinskiK_of_lt (by decide)]
  norm_num

/-- Small case $n = 2$ (`main.tex:480`): $\mathrm{rc}(S(2, 3)) = 2$. -/
theorem radiusCaptureNumber_sierpinskiK_two_three :
    radiusCaptureNumber (sierpinskiK 2 3) = 2 := by
  refine le_antisymm ?_ (le_radiusCaptureNumber_of_not_win fun _ ↦ ?_)
  · simpa using radiusCaptureNumber_sierpinskiK_three_le (n := 2) (by decide)
  · simpa using not_isRadiusCaptureWin_sierpinskiK_three (n := 2) (by decide)

/-- Small case $n = 2$ (`main.tex:480`): $\mathrm{rc}(S(2, 3)) = \mathrm{rad}(S(2, 3)) - 1$. -/
theorem radiusCaptureNumber_sierpinskiK_two_three_eq_radius_sub_one :
    radiusCaptureNumber (sierpinskiK 2 3) = (sierpinskiK 2 3).radius - 1 := by
  rw [radiusCaptureNumber_sierpinskiK_two_three, radius_sierpinskiK_of_lt (by decide),
    show ((2 ^ 2 - 1 : ℕ) : ℕ∞) - 1 = ((3 - 1 : ℕ) : ℕ∞) from (ENat.natCast_sub 3 1).symm]
  norm_num

/-- Figure 2 (`main.tex:404–463`): $\mathrm{rad}(S(3, 3)) = 6$. -/
theorem radius_sierpinskiK_three_three : (sierpinskiK 3 3).radius = 6 := by
  simpa using radius_sierpinskiK_three (n := 3) (by decide)

/-- Figure 2 (`main.tex:404–463`): $\mathrm{rc}(S(3, 3)) = 5$. -/
theorem radiusCaptureNumber_sierpinskiK_three_three :
    radiusCaptureNumber (sierpinskiK 3 3) = 5 := by
  simpa using radiusCaptureNumber_sierpinskiK_three (n := 3) (by decide)

private def v3 (a b c : Fin 4) : Fin 3 → Fin 4 :=
  Fin.cons a (Fin.cons b (Function.const (Fin 1) c))

private lemma edist_v3_head_eq (a b c : Fin 4) {y : Fin 3 → Fin 4} (hy : y 0 = a) :
    (sierpinskiK 3 4).edist (v3 a b c) y ≤ 5 := by
  rw [← Fin.cons_self_tail y, hy, v3, sierpinskiGraph_succ_edist_cons]
  exact (edist_sierpinskiK_le 2 _ _).trans (by norm_num)

private lemma edist_v3_head_snd {a b : Fin 4} (hab : a ≠ b) (c : Fin 4) {y : Fin 3 → Fin 4}
    (hy : y 0 = b) : (sierpinskiK 3 4).edist (v3 a b c) y ≤ 5 := by
  rw [← Fin.cons_self_tail y, hy, v3]
  refine (edist_sierpinskiK_cons_bridge hab _ _).trans ?_
  have h1 : (sierpinskiK 2 4).edist (Fin.cons b (Function.const (Fin 1) c))
      (Function.const (Fin 2) b) ≤ 1 := by
    have hcons : Function.const (Fin 2) b = Fin.cons b (Function.const (Fin 1) b) :=
      funext fun i ↦ by cases i using Fin.cases <;> rfl
    rw [hcons, sierpinskiGraph_succ_edist_cons]
    exact (edist_sierpinskiK_le 1 _ _).trans (by norm_num)
  have h2 := edist_sierpinskiK_le 2 (Function.const (Fin 2) a) (Fin.tail y)
  refine (add_le_add (add_le_add h1 le_rfl) h2).trans ?_
  norm_num

private lemma v3_adj_mid {a b c : Fin 4} (hbc : b ≠ c) :
    (sierpinskiK 3 4).Adj (v3 a b c) (v3 a c b) :=
  (sierpinskiK_succ_adj_cons_iff 2 4 _ _ _ _).mpr (Or.inl ⟨rfl,
    (sierpinskiK_succ_adj_cons_iff 1 4 _ _ _ _).mpr (Or.inr ⟨hbc, rfl, rfl⟩)⟩)

private lemma const_one_eq_cons (c d : Fin 4) :
    Function.const (Fin 1) c = Fin.cons c (Function.const (Fin 0) d) :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl

private lemma v3_adj_last {a b c d : Fin 4} (hcd : c ≠ d) :
    (sierpinskiK 3 4).Adj (v3 a b c) (v3 a b d) :=
  (sierpinskiK_succ_adj_cons_iff 2 4 _ _ _ _).mpr (Or.inl ⟨rfl,
    (sierpinskiK_succ_adj_cons_iff 1 4 _ _ _ _).mpr (Or.inl ⟨rfl, by
      rw [const_one_eq_cons c d, const_one_eq_cons d c, sierpinskiK_succ_adj_cons_iff]
      exact Or.inr ⟨hcd, rfl, rfl⟩⟩)⟩)

private lemma head_ne_of_step {u v : Fin 3 → Fin 4} (h : (sierpinskiK 3 4).IsStepOrStay u v)
    (hne : u 0 ≠ v 0) : u = v3 (u 0) (v 0) (v 0) := by
  rcases h with rfl | hadj
  · exact (hne rfl).elim
  · rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, sierpinskiK_succ_adj_cons_iff] at hadj
    rcases hadj with ⟨h0, _⟩ | ⟨_, hu, _⟩
    · exact (hne h0).elim
    · rw [← Fin.cons_self_tail u, hu]
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl

private lemma not_step_v3_322_311 : ¬ (sierpinskiK 3 4).IsStepOrStay (v3 3 2 2) (v3 3 1 1) := by
  rintro (heq | hadj)
  · have := congrFun heq 1; revert this; decide
  · rw [v3, v3, sierpinskiK_succ_adj_cons_iff] at hadj
    rcases hadj with ⟨_, hadj2⟩ | ⟨hne, _, _⟩
    · rw [sierpinskiK_succ_adj_cons_iff] at hadj2
      rcases hadj2 with ⟨h1, _⟩ | ⟨_, h2, _⟩
      · revert h1; decide
      · have := congrFun h2 0; revert this; decide
    · exact hne rfl

/-- Remark (`main.tex:482`): $\mathrm{rad}(S(3, 4)) = 7$. -/
theorem radius_sierpinskiK_three_four : (sierpinskiK 3 4).radius = 7 := by
  simpa using radius_sierpinskiK_of_lt (by decide : 3 < 4)

/-- Remark (`main.tex:482`): $\mathrm{rc}(S(3, 4)) = 5$. -/
theorem radiusCaptureNumber_sierpinskiK_three_four :
    radiusCaptureNumber (sierpinskiK 3 4) = 5 := by
  refine le_antisymm ?_ (le_radiusCaptureNumber_of_not_win fun _ ↦ ?_)
  · rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, radiusCaptureNumber_le_iff]
    refine ⟨v3 0 1 2, fun r₁ ↦ ?_⟩
    match hr₁0 : r₁ 0 with
    | 0 => exact .caught (edist_v3_head_eq 0 1 2 hr₁0)
    | 1 => exact .caught (edist_v3_head_snd (by decide) 2 hr₁0)
    | 2 =>
      exact .copWin (.inr (v3_adj_mid (by decide))) (edist_v3_head_snd (by decide) 1 hr₁0)
    | 3 =>
      by_cases h322 : r₁ = v3 3 2 2
      · subst h322
        refine .step (.inr (v3_adj_mid (by decide))) fun r₂ hr₂ ↦ ?_
        match hr₂0 : r₂ 0 with
        | 0 =>
          exfalso
          have h := congrFun (head_ne_of_step hr₂ (by rw [hr₂0]; decide)) 1
          simp [v3, hr₂0] at h
        | 1 =>
          exfalso
          have h := congrFun (head_ne_of_step hr₂ (by rw [hr₂0]; decide)) 1
          simp [v3, hr₂0] at h
        | 2 => exact .caught (edist_v3_head_snd (by decide) 1 hr₂0)
        | 3 =>
          have hne311 : r₂ ≠ v3 3 1 1 := fun heq ↦ not_step_v3_322_311 (heq ▸ hr₂)
          refine .step (.inr (v3_adj_last (d := 3) (by decide))) fun r₃ hr₃ ↦ ?_
          match hr₃0 : r₃ 0 with
          | 0 => exact .caught (edist_v3_head_eq 0 2 3 hr₃0)
          | 1 =>
            have h23 : r₂ 0 ≠ r₃ 0 := by rw [hr₂0, hr₃0]; decide
            have hr2 : r₂ = v3 3 1 1 := by
              have h := head_ne_of_step hr₃ h23
              rwa [hr₂0, hr₃0] at h
            exact (hne311 hr2).elim
          | 2 => exact .caught (edist_v3_head_snd (by decide) 3 hr₃0)
          | 3 =>
            exact .copWin (.inr (v3_adj_mid (by decide))) (edist_v3_head_snd (by decide) 2 hr₃0)
      · refine .step (.inr (v3_adj_last (d := 3) (by decide))) fun r₂ hr₂ ↦ ?_
        match hr₂0 : r₂ 0 with
        | 0 => exact .caught (edist_v3_head_eq 0 1 3 hr₂0)
        | 1 => exact .caught (edist_v3_head_snd (by decide) 3 hr₂0)
        | 2 =>
          have h12 : r₁ 0 ≠ r₂ 0 := by rw [hr₁0, hr₂0]; decide
          have hr1 : r₁ = v3 3 2 2 := by
            have h := head_ne_of_step hr₂ h12
            rwa [hr₁0, hr₂0] at h
          exact (h322 hr1).elim
        | 3 =>
          exact .copWin (.inr (v3_adj_mid (by decide))) (edist_v3_head_snd (by decide) 1 hr₂0)
  · rw [show 5 - 1 = 6 - 2 from rfl]
    let clamp : Fin 4 → Fin 3 := fun c ↦ if h : c.val < 3 then ⟨c.val, h⟩ else 2
    let emb : (⊤ : SimpleGraph (Fin 3)) ↪g (⊤ : SimpleGraph (Fin 4)) :=
      { toEmbedding := Fin.castLEEmb (by decide)
        map_rel_iff' := by simp }
    refine not_isRadiusCaptureWin_of_even_cycle_retract (3 * 2 ^ 2) 6 rfl (by decide)
      (fun x ↦ vertToCycle 2 (clamp ∘ x))
      (((emb.sierpinskiGraphMap 3).toHom).comp (cycleToVertHom 2)) ?_ ?_
    · intro t
      have hclamp : clamp ∘ (fun i ↦ emb (cycleToVert 2 t i)) = cycleToVert 2 t := by
        funext i
        have hlt : (cycleToVert 2 t i).val < 3 := (cycleToVert 2 t i).isLt
        simp [clamp, emb, hlt]
      change vertToCycle 2 (clamp ∘ (fun i ↦ emb (cycleToVert 2 t i))) = t
      rw [hclamp, vertToCycle_cycleToVert]
    · intro x y h
      exact vertToCycle_isStepOrStay 2 (sierpinskiK_comp_isStepOrStay clamp h)

/-- Remark (`main.tex:482`): $\mathrm{rc}(S(3, 4)) = 5 \ne 6 = \mathrm{rad}(S(3, 4)) - 1$. -/
theorem radiusCaptureNumber_sierpinskiK_three_four_ne_radius_sub_one :
    radiusCaptureNumber (sierpinskiK 3 4) ≠ (sierpinskiK 3 4).radius - 1 := by
  rw [radiusCaptureNumber_sierpinskiK_three_four, radius_sierpinskiK_three_four,
    show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, ← Nat.cast_one, ← ENat.natCast_sub]
  norm_num

end SmallCasesAndExamples

end Papers.arxiv_2502_10136
