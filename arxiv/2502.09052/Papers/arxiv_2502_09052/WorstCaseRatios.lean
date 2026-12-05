module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs
public import Papers.arxiv_2502_09052.GeneralBounds
public import Papers.arxiv_2502_09052.Theorem11

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worst-Case Connected Bipartite Turán Ratios for Trees (Theorem 12)

This module formalizes Theorem 12 of Caro, Patkós, and Tuza
(`arXiv:2502.09052`) and re-exports Theorem 11 from
`Papers.arxiv_2502_09052.Theorem11`:

1. **Unrestricted worst-case ratio**: $\gamma_b = 2 / 3$ (via `Theorem11`).
2. **Connected worst-case ratio and connected-to-unrestricted comparison**:
   With $x_0 = (7 + \sqrt{7}) / 14$ (the larger root of $14 x^2 - 14 x + 3 = 0$),
   $\gamma_{b,c} \ge (2 - 2 x_0) / 3 > 0.207$ and $\gamma_{b \leftrightarrow c} \ge 0.1035$.

## Main declarations

- `Papers.arxiv_2502_09052.worstCaseRoot`: $x_0 = (7 + \sqrt{7}) / 14$.
- `Papers.arxiv_2502_09052.worstCaseRoot_quad`: `14 * x₀ ^ 2 - 14 * x₀ + 3 = 0`.
- `Papers.arxiv_2502_09052.worstCaseBound_eq`: `(2 - 2 * x₀) / 3 = (2 * x₀ - 1) ^ 2 / x₀`.
- `Papers.arxiv_2502_09052.worstCaseBound_le_gammaBC`: `(2 - 2 * worstCaseRoot) / 3 ≤ gammaBC`.
- `Papers.arxiv_2502_09052.gammaBC_ge_207_div_1000`: `(207 : ℝ) / 1000 ≤ gammaBC`.
- `Papers.arxiv_2502_09052.gammaBCTree_le_two_mul_gammaBToCTree`:
  `gammaBCTree T ≤ 2 * gammaBToCTree T`.
- `Papers.arxiv_2502_09052.gammaBToC_ge_1035_div_10000`: `(1035 : ℝ) / 10000 ≤ gammaBToC`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.4
(lines 458–478) and Section 2 (lines 695–723).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ## Section 1: Algebraic Constants for Theorem 12 -/

section Theorem12

/-- The larger root $x_0 = (7 + \sqrt{7}) / 14$ of $14 x^2 - 14 x + 3 = 0$, balancing the
connected bipartite constructions in Theorem 12. -/
noncomputable def worstCaseRoot : ℝ := (7 + Real.sqrt 7) / 14

/-- **Quadratic equation (`main.tex` line 713)**: `14 * x₀ ^ 2 - 14 * x₀ + 3 = 0`. -/
theorem worstCaseRoot_quad : 14 * worstCaseRoot ^ 2 - 14 * worstCaseRoot + 3 = 0 := by
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have h1 : (14 * worstCaseRoot - 7) ^ 2 = 7 := by
    rw [show 14 * worstCaseRoot - 7 = Real.sqrt 7 by unfold worstCaseRoot; ring, hsq]
  have h2 : 14 * (14 * worstCaseRoot ^ 2 - 14 * worstCaseRoot + 3) =
      (14 * worstCaseRoot - 7) ^ 2 - 7 := by ring
  linarith

private lemma worstCaseRoot_bounds :
    (68 : ℝ) / 100 < worstCaseRoot ∧ worstCaseRoot < (7 : ℝ) / 10 := by
  have hlo : (264 : ℝ) / 100 < Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 7 < (265 : ℝ) / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold worstCaseRoot; constructor <;> linarith

/-- **Balance identity (`main.tex` line 713)**: `(2 - 2 * x₀) / 3 = (2 * x₀ - 1) ^ 2 / x₀`. -/
theorem worstCaseBound_eq :
    (2 - 2 * worstCaseRoot) / 3 = (2 * worstCaseRoot - 1) ^ 2 / worstCaseRoot := by
  have hc : 0 < worstCaseRoot := by linarith [worstCaseRoot_bounds.1]
  rw [div_eq_div_iff (by norm_num) (ne_of_gt hc)]; linarith [worstCaseRoot_quad]

/-- **Numerical lower bound**: `207 / 1000 < (2 - 2 * x₀) / 3`. -/
theorem worstCaseBound_gt : (207 : ℝ) / 1000 < (2 - 2 * worstCaseRoot) / 3 := by
  have hhi : Real.sqrt 7 < (265 : ℝ) / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold worstCaseRoot; linarith

private lemma worstCase_case1_alg {c k a m : ℝ}
    (hc_lo : (68 : ℝ) / 100 < c) (hc_hi : c < (7 : ℝ) / 10) (hk100 : 100 ≤ k) (hm_pos : 0 < m)
    (ha_lo : (2 * c - 1) * k - 4 ≤ a) (hm_hi : m ≤ c * k + 1) :
    ((2 * c - 1) ^ 2 / c) * (1 - 30 / k) ≤ a ^ 2 / (m * k) := by
  have hc_pos : 0 < c := by linarith
  have hk_pos : 0 < k := by linarith
  have h2c1 : 0 < 2 * c - 1 := by linarith
  have h30c1 : 0 < 30 * c - 1 := by linarith
  rw [one_sub_div (ne_of_gt hk_pos), div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hc_pos hk_pos) (mul_pos hm_pos hk_pos)]
  have ha0 : 0 ≤ (2 * c - 1) * k - 4 := by nlinarith
  have hsq : ((2 * c - 1) * k - 4) ^ 2 ≤ a ^ 2 := by nlinarith
  have hnonneg : 0 ≤ (2 * c - 1) ^ 2 * (k - 30) := by nlinarith
  have h3 : (2 * c - 1) ^ 2 * (k - 30) * (m * k) ≤
      (2 * c - 1) ^ 2 * (k - 30) * ((c * k + 1) * k) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_hi hk_pos.le) hnonneg
  have hdiff : ((2 * c - 1) * k - 4) ^ 2 * (c * k) -
      (2 * c - 1) ^ 2 * (k - 30) * ((c * k + 1) * k) =
      ((2 * c - 1) * ((30 * c - 1) * (2 * c - 1) - 8 * c) * k +
        (16 * c + 30 * (2 * c - 1) ^ 2)) * k := by ring
  have hcoeff : 0 ≤ (30 * c - 1) * (2 * c - 1) - 8 * c := by nlinarith
  have hpos1 : 0 ≤ (2 * c - 1) * ((30 * c - 1) * (2 * c - 1) - 8 * c) * k +
      (16 * c + 30 * (2 * c - 1) ^ 2) := by nlinarith
  have hpoly : (2 * c - 1) ^ 2 * (k - 30) * ((c * k + 1) * k) ≤
      ((2 * c - 1) * k - 4) ^ 2 * (c * k) := by nlinarith
  have h4 : (2 * c - 1) ^ 2 * (k - 30) * (m * k) ≤ a ^ 2 * (c * k) :=
    h3.trans (hpoly.trans (mul_le_mul_of_nonneg_right hsq (mul_pos hc_pos hk_pos).le))
  linarith

/-! ## Section 5: Connected Bipartite Constructions & Proof of Theorem 12 -/

private def isLeftSum {A B : Type*} : A ⊕ B → Bool | .inl _ => true | .inr _ => false

/-- Any homomorphism from a connected nonempty bipartite graph `T'` into a bipartite graph `G`
either preserves or swaps the two bipartition sides. -/
private lemma bipartite_hom_side_split {s L n : ℕ}
    {T' : SimpleGraph (Fin s ⊕ Fin L)} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hTle : T' ≤ completeBipartiteGraph (Fin s) (Fin L)) (hTconn : T'.Connected)
    (hs : 1 ≤ s) (hGle : G ≤ completeBipartiteGraph (Fin n) (Fin n)) (f : T' →g G) :
    ((∀ i : Fin s, ∃ idx : Fin n, f (.inl i) = .inl idx) ∧
     (∀ j : Fin L, ∃ idx : Fin n, f (.inr j) = .inr idx)) ∨
    ((∀ i : Fin s, ∃ idx : Fin n, f (.inl i) = .inr idx) ∧
     (∀ j : Fin L, ∃ idx : Fin n, f (.inr j) = .inl idx)) := by
  have hadj_par : ∀ {u v : Fin s ⊕ Fin L}, T'.Adj u v →
      (isLeftSum u == isLeftSum v) = (isLeftSum (f u) == isLeftSum (f v)) := fun {u v} h ↦ by
    have ht := hTle h; have hg := hGle (f.map_adj h)
    cases hfu : f u <;> cases hfv : f v <;>
      rw [hfu, hfv] at hg <;> cases u <;> cases v <;> simp [isLeftSum] at ht hg ⊢
  have hwalk : ∀ {x y : Fin s ⊕ Fin L} (w : T'.Walk x y),
      (isLeftSum x == isLeftSum y) = (isLeftSum (f x) == isLeftSum (f y)) := by
    intro x y w; induction w with
    | nil => simp
    | @cons u v z h _ ih =>
      have hp := hadj_par h; revert hp ih
      generalize isLeftSum u = b₁, isLeftSum v = b₂, isLeftSum z = b₃,
        isLeftSum (f u) = c₁, isLeftSum (f v) = c₂, isLeftSum (f z) = c₃
      intro hp ih; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;>
        simp_all
  let x₀ : Fin s ⊕ Fin L := .inl ⟨0, hs⟩
  have hrel : ∀ y : Fin s ⊕ Fin L,
      (isLeftSum x₀ == isLeftSum y) = (isLeftSum (f x₀) == isLeftSum (f y)) := fun y ↦ by
    obtain ⟨w⟩ := hTconn x₀ y; exact hwalk w
  have hex : ∀ (b : Bool), isLeftSum (f x₀) = b →
      (∀ i : Fin s, ∃ idx : Fin n, f (.inl i) = if b then .inl idx else .inr idx) ∧
      (∀ j : Fin L, ∃ idx : Fin n, f (.inr j) = if b then .inr idx else .inl idx) := fun b hb ↦
    ⟨fun i ↦ by have hw := hrel (.inl i); rw [hb] at hw
                rcases hfi : f (.inl i) with idx | idx <;> rw [hfi] at hw <;>
                  cases b <;> simp [x₀, isLeftSum] at hw ⊢,
     fun j ↦ by have hw := hrel (.inr j); rw [hb] at hw
                rcases hfj : f (.inr j) with idx | idx <;> rw [hfj] at hw <;>
                  cases b <;> simp [x₀, isLeftSum] at hw ⊢⟩
  cases hfx₀ : isLeftSum (f x₀)
  · right; simpa using hex false hfx₀
  · left; simpa using hex true hfx₀

private lemma div_mul_add_eq {m : ℕ} (hm : 0 < m) (t r : ℕ) (hr : r < m) : (t * m + r) / m = t := by
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]

private lemma mod_mul_add_eq {m : ℕ} (t r : ℕ) (hr : r < m) : (t * m + r) % m = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- **Construction (i) (`main.tex` line 706)**: Adjacency between `.inl i` and `.inr j` in the
connected alternating $K_{a,a}$ and $P_{2b}$ graph on `Fin n ⊕ Fin n`. -/
private def altAdj (n a b : ℕ) (i j : Fin n) : Prop :=
  let m := a + b; (i.1 / m = j.1 / m ∧ i.1 % m < a ∧ j.1 % m < a) ∨
  (i.1 / m = j.1 / m ∧ a ≤ i.1 % m ∧ a ≤ j.1 % m ∧ (i.1 % m = j.1 % m ∨ i.1 % m = j.1 % m + 1)) ∨
  (i.1 / m = j.1 / m ∧ i.1 % m = a ∧ j.1 % m = 0) ∨
  (j.1 / m + 1 = i.1 / m ∧ i.1 % m = 0 ∧ j.1 % m = m - 1)

private instance instDecidableAltAdj (n a b : ℕ) (i j : Fin n) : Decidable (altAdj n a b i j) := by
  unfold altAdj; infer_instance

private def alternatingBlockPathGraph (n a b : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl i, .inr j => altAdj n a b i j | .inr j, .inl i => altAdj n a b i j | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

private instance instDecidableRelAlternatingBlockPathGraph (n a b : ℕ) :
    DecidableRel (alternatingBlockPathGraph n a b).Adj := by
  intro x y; cases x <;> cases y <;> dsimp [alternatingBlockPathGraph] <;> infer_instance

private lemma alternatingBlockPathGraph_le (n a b : ℕ) :
    alternatingBlockPathGraph n a b ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro x y h; dsimp [alternatingBlockPathGraph] at h; cases x <;> cases y <;> simp at h ⊢

private lemma card_edgeFinset_alternatingBlockPathGraph {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (n / (a + b)) * a ^ 2 ≤ #(alternatingBlockPathGraph n a b).edgeFinset := by
  have hm : 0 < a + b := by omega
  have hlt : ∀ (q : Fin (n / (a + b))) (r : Fin a), q.1 * (a + b) + r.1 < n := fun q r ↦ by
    have hmul : (q.1 + 1) * (a + b) ≤ (n / (a + b)) * (a + b) := Nat.mul_le_mul_right _ q.2
    have hdiv : (n / (a + b)) * (a + b) ≤ n := Nat.div_mul_le_self n (a + b)
    have h1 : (q.1 + 1) * (a + b) = q.1 * (a + b) + (a + b) := by ring
    have hr := r.isLt; omega
  let emb : Fin (n / (a + b)) × Fin a × Fin a ↪ Sym2 (Fin n ⊕ Fin n) :=
    ⟨fun ⟨q, r₁, r₂⟩ ↦
      s(.inl ⟨q.1 * (a + b) + r₁.1, hlt q r₁⟩, .inr ⟨q.1 * (a + b) + r₂.1, hlt q r₂⟩), by
      rintro ⟨q₁, r₁, s₁⟩ ⟨q₂, r₂, s₂⟩ h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hi := congrArg Fin.val (Sum.inl.inj h1); have hj := congrArg Fin.val (Sum.inr.inj h2)
        simp only at hi hj
        have hr1 : r₁.1 < a + b := by have := r₁.isLt; omega
        have hr2 : r₂.1 < a + b := by have := r₂.isLt; omega
        have hs1 : s₁.1 < a + b := by have := s₁.isLt; omega
        have hs2 : s₂.1 < a + b := by have := s₂.isLt; omega
        have hq1 : (q₁.1 * (a + b) + r₁.1) / (a + b) = q₁.1 := div_mul_add_eq hm q₁.1 r₁.1 hr1
        have hq2 : (q₂.1 * (a + b) + r₂.1) / (a + b) = q₂.1 := div_mul_add_eq hm q₂.1 r₂.1 hr2
        have hq : q₁ = q₂ := Fin.ext (by rw [← hq1, ← hq2, hi])
        subst hq
        have hr_eq : r₁ = r₂ := Fin.ext (by
          have := mod_mul_add_eq q₁.1 r₁.1 hr1; have := mod_mul_add_eq q₁.1 r₂.1 hr2; omega)
        have hs_eq : s₁ = s₂ := Fin.ext (by
          have := mod_mul_add_eq q₁.1 s₁.1 hs1; have := mod_mul_add_eq q₁.1 s₂.1 hs2; omega)
        subst hr_eq hs_eq; rfl
      · simp at h1⟩
  have hsub : univ.map emb ⊆ (alternatingBlockPathGraph n a b).edgeFinset := fun e he ↦ by
    obtain ⟨⟨q, r₁, r₂⟩, _, rfl⟩ := Finset.mem_map.mp he
    rw [mem_edgeFinset]; dsimp [alternatingBlockPathGraph, altAdj]; left
    rw [div_mul_add_eq hm q.1 r₁.1 (by omega), div_mul_add_eq hm q.1 r₂.1 (by omega),
      mod_mul_add_eq q.1 r₁.1 (by omega), mod_mul_add_eq q.1 r₂.1 (by omega)]
    exact ⟨rfl, r₁.2, r₂.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hcard
  have hsq : (n / (a + b)) * a ^ 2 = (n / (a + b)) * (a * a) := by ring
  omega

private lemma alternatingBlockPathGraph_connected {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : a + b ≤ n) :
    (alternatingBlockPathGraph n a b).Connected := by
  let G := alternatingBlockPathGraph n a b; have hm : 0 < a + b := by omega
  have hdiv0 : ∀ t, (t * (a + b)) / (a + b) = t := fun t ↦ div_mul_add_eq hm t 0 hm
  have hmod0 : ∀ t, (t * (a + b)) % (a + b) = 0 := fun t ↦ mod_mul_add_eq t 0 hm
  have hdiv_off : ∀ (t r : ℕ), r < b → (t * (a + b) + a + r) / (a + b) = t :=
    fun t r hr ↦ by rw [add_assoc]; exact div_mul_add_eq hm t (a + r) (by omega)
  have hmod_off : ∀ (t r : ℕ), r < b → (t * (a + b) + a + r) % (a + b) = a + r :=
    fun t r hr ↦ by rw [add_assoc]; exact mod_mul_add_eq t (a + r) (by omega)
  have hpath_seg : ∀ (t d : ℕ) (hd : d < b) (hbound : t * (a + b) + a + d < n),
      G.Reachable (.inl ⟨t * (a + b) + a + d, hbound⟩) (.inl ⟨t * (a + b) + a, by omega⟩) ∧
      G.Reachable (.inr ⟨t * (a + b) + a + d, hbound⟩) (.inl ⟨t * (a + b) + a, by omega⟩) := by
    intro t d; induction d with
    | zero =>
      intro _ hbound
      have hadj0 : G.Adj (.inr ⟨t * (a + b) + a, hbound⟩) (.inl ⟨t * (a + b) + a, hbound⟩) :=
        Or.inr (Or.inl ⟨rfl, by rw [mod_mul_add_eq t a (by omega)],
          by rw [mod_mul_add_eq t a (by omega)], Or.inl rfl⟩)
      exact ⟨Reachable.refl _, hadj0.reachable⟩
    | succ d ih =>
      intro hd hbound; obtain ⟨_, hprev_r⟩ := ih (by omega) (by omega)
      have hs1 : G.Adj (.inl ⟨t * (a + b) + a + (d + 1), hbound⟩)
          (.inr ⟨t * (a + b) + a + d, by omega⟩) :=
        Or.inr (Or.inl ⟨by rw [hdiv_off t (d + 1) hd, hdiv_off t d (by omega)],
          by rw [hmod_off t (d + 1) hd]; omega,
          by rw [hmod_off t d (by omega)]; omega,
          Or.inr (by rw [hmod_off t (d + 1) hd, hmod_off t d (by omega)]; omega)⟩)
      have hs2 : G.Adj (.inr ⟨t * (a + b) + a + (d + 1), hbound⟩)
          (.inl ⟨t * (a + b) + a + (d + 1), hbound⟩) :=
        Or.inr (Or.inl ⟨rfl, by rw [hmod_off t (d + 1) hd]; omega,
          by rw [hmod_off t (d + 1) hd]; omega, Or.inl rfl⟩)
      exact ⟨hs1.reachable.trans hprev_r, hs2.reachable.trans (hs1.reachable.trans hprev_r)⟩
  have hstart_to_path : ∀ (t : ℕ) (hbound : t * (a + b) + a < n),
      G.Reachable (.inl ⟨t * (a + b) + a, hbound⟩) (.inl ⟨t * (a + b), by omega⟩) := fun t hbound ↦
    (show G.Adj (.inl ⟨t * (a + b) + a, hbound⟩) (.inr ⟨t * (a + b), by omega⟩) from
      Or.inr (Or.inr (Or.inl ⟨by rw [div_mul_add_eq hm t a (by omega), hdiv0 t],
        mod_mul_add_eq t a (by omega), hmod0 t⟩))).reachable.trans
    (show G.Adj (.inr ⟨t * (a + b), by omega⟩) (.inl ⟨t * (a + b), by omega⟩) from
      Or.inl ⟨rfl, by rw [hmod0 t]; omega, by rw [hmod0 t]; omega⟩).reachable
  have hblock_zero : ∀ (t : ℕ) (hbound : t * (a + b) < n),
      G.Reachable (.inl ⟨t * (a + b), hbound⟩) (.inl ⟨0, by omega⟩) := by
    intro t; induction t with
    | zero =>
      intro hbound
      have h0 : (⟨0 * (a + b), hbound⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mul _)
      exact h0 ▸ Reachable.refl _
    | succ t ih =>
      intro hbound; have hstep : (t + 1) * (a + b) = t * (a + b) + (a + b) := by ring
      obtain ⟨_, hp_end⟩ := hpath_seg t (b - 1) (by omega) (by omega)
      exact (show G.Adj (.inl ⟨(t + 1) * (a + b), hbound⟩)
          (.inr ⟨t * (a + b) + a + (b - 1), by omega⟩) from
        Or.inr (Or.inr (Or.inr ⟨by rw [hdiv0 (t + 1), hdiv_off t (b - 1) (by omega)],
          hmod0 (t + 1), by rw [hmod_off t (b - 1) (by omega)]; omega⟩))).reachable.trans
        (hp_end.trans ((hstart_to_path t (by omega)).trans (ih (by omega))))
  have hto_zero : ∀ x : Fin n ⊕ Fin n, G.Reachable x (.inl ⟨0, by omega⟩) := fun x ↦ by
    let v : Fin n := Sum.elim id id x
    have hdiv_r := Nat.div_add_mod v.1 (a + b); have hmod_lt := Nat.mod_lt v.1 hm
    by_cases hr : v.1 % (a + b) < a
    · rcases x with i | j
      · have hi_lt : i.1 / (a + b) * (a + b) < n := by
          have := Nat.div_mul_le_self i.1 (a + b); omega
        exact (show G.Adj (.inl i) (.inr ⟨i.1 / (a + b) * (a + b), hi_lt⟩) from
            Or.inl ⟨by dsimp; rw [hdiv0], hr, by dsimp; rw [hmod0]; omega⟩).reachable.trans
          ((show G.Adj (.inr ⟨i.1 / (a + b) * (a + b), hi_lt⟩)
              (.inl ⟨i.1 / (a + b) * (a + b), hi_lt⟩) from
            Or.inl ⟨rfl, by rw [hmod0]; omega, by rw [hmod0]; omega⟩).reachable.trans
            (hblock_zero _ hi_lt))
      · have hj_lt : j.1 / (a + b) * (a + b) < n := by
          have := Nat.div_mul_le_self j.1 (a + b); omega
        exact (show G.Adj (.inr j) (.inl ⟨j.1 / (a + b) * (a + b), hj_lt⟩) from
            Or.inl ⟨by dsimp; rw [hdiv0], by dsimp; rw [hmod0]; omega, hr⟩).reachable.trans
          (hblock_zero _ hj_lt)
    · have hv_eq_nat : v.1 / (a + b) * (a + b) + a + (v.1 % (a + b) - a) = v.1 := by
        rw [Nat.mul_comm] at hdiv_r; omega
      have hbound : v.1 / (a + b) * (a + b) + a + (v.1 % (a + b) - a) < n := by omega
      obtain ⟨hp1, hp2⟩ := hpath_seg (v.1 / (a + b)) (v.1 % (a + b) - a) (by omega) hbound
      rcases x with i | j
      · have hi_eq : i = ⟨i.1 / (a + b) * (a + b) + a + (i.1 % (a + b) - a), hbound⟩ :=
          Fin.ext hv_eq_nat.symm
        rw [hi_eq]; exact hp1.trans ((hstart_to_path _ (by omega)).trans (hblock_zero _ (by omega)))
      · have hj_eq : j = ⟨j.1 / (a + b) * (a + b) + a + (j.1 % (a + b) - a), hbound⟩ :=
          Fin.ext hv_eq_nat.symm
        rw [hj_eq]; exact hp2.trans ((hstart_to_path _ (by omega)).trans (hblock_zero _ (by omega)))
  have : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, by omega⟩⟩
  exact ⟨fun x y ↦ (hto_zero x).trans (hto_zero y).symm⟩

private def altBeta (a b : ℕ) {n : ℕ} : Fin n ⊕ Fin n → ℕ
  | .inl i => 2 * (i.1 / (a + b)) + if i.1 % (a + b) < a then 0 else 1
  | .inr j => 2 * (j.1 / (a + b)) + if j.1 % (a + b) < a then 0 else 1

private def altPathCoord (a b : ℕ) {n : ℕ} : Fin n ⊕ Fin n → ℕ
  | .inl i => 2 * (i.1 % (a + b) - a)
  | .inr j => 2 * (j.1 % (a + b) - a) + 1

private lemma alternatingBlockPathGraph_free {n a b s L : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hs : 1 ≤ s) (hs_lt : s ≤ b - 1) (hL_gt : a + b + 2 < L)
    {T' : SimpleGraph (Fin s ⊕ Fin L)} (hTconn : T'.Connected)
    (hTle : T' ≤ completeBipartiteGraph (Fin s) (Fin L)) :
    ¬ (T' ⊑ alternatingBlockPathGraph n a b) := by
  rintro ⟨f⟩; let G := alternatingBlockPathGraph n a b; have hm : 0 < a + b := by omega
  have hβ_trans : ∀ x y t, G.Adj x y →
      (altBeta a b x ≤ 2 * t → altBeta a b y < 2 * t + 2) ∧
      (altBeta a b x ≤ 2 * t → altBeta a b y = 2 * t + 1 → altPathCoord a b y = 0) ∧
      (altBeta a b x = 2 * t + 1 → 2 * t + 2 ≤ altBeta a b y → altPathCoord a b x = 2 * b - 1) ∧
      (altBeta a b x = 2 * t + 1 → altBeta a b y = 2 * t + 1 →
        altPathCoord a b x ≤ altPathCoord a b y + 1 ∧
        altPathCoord a b y ≤ altPathCoord a b x + 1) := fun x y t hadj ↦ by
    rcases x with i | j <;> rcases y with i' | j'
    · exact False.elim hadj
    · change altAdj n a b i j' at hadj
      dsimp [altAdj] at hadj; dsimp [altBeta, altPathCoord]
      have hi_lt := Nat.mod_lt i.1 hm; have hj_lt := Nat.mod_lt j'.1 hm
      set q₁ := i.1 / (a + b); set q₂ := j'.1 / (a + b)
      set r₁ := i.1 % (a + b); set r₂ := j'.1 % (a + b)
      rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4 | h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        split_ifs <;> refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_,
          fun _ _ ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩⟩ <;> omega
    · change altAdj n a b i' j at hadj
      dsimp [altAdj] at hadj; dsimp [altBeta, altPathCoord]
      have hi_lt := Nat.mod_lt i'.1 hm; have hj_lt := Nat.mod_lt j.1 hm
      set q₁ := i'.1 / (a + b); set q₂ := j.1 / (a + b)
      set r₁ := i'.1 % (a + b); set r₂ := j.1 % (a + b)
      rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4 | h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        split_ifs <;> refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_,
          fun _ _ ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩⟩ <;> omega
    · exact False.elim hadj
  have hwalk_cross : ∀ (t : ℕ) {u v : Fin s ⊕ Fin L} (w : T'.Walk u v) (c : ℕ), c < 2 * b →
      (altBeta a b (f u) ≤ 2 * t ∨ (altBeta a b (f u) = 2 * t + 1 ∧ altPathCoord a b (f u) ≤ c)) →
      (2 * t + 2 ≤ altBeta a b (f v) ∨
        (altBeta a b (f v) = 2 * t + 1 ∧ c ≤ altPathCoord a b (f v))) →
      ∃ z : Fin s ⊕ Fin L, altBeta a b (f z) = 2 * t + 1 ∧ altPathCoord a b (f z) = c := by
    intro t u v w; induction w with
    | nil =>
      intro c _ h1 h2; rcases h1 with h1 | ⟨h1, _⟩ <;> rcases h2 with h2 | ⟨h2, _⟩ <;> try omega
      exact ⟨_, h1, by omega⟩
    | @cons u u' v hadj w' ih =>
      intro c hc h1 h2
      obtain ⟨hstep_lt, henter, hexit, hst⟩ := hβ_trans (f u) (f u') t (f.toHom.map_adj hadj)
      by_cases hle : altBeta a b (f u') ≤ 2 * t
      · exact ih c hc (Or.inl hle) h2
      · by_cases hge : 2 * t + 2 ≤ altBeta a b (f u')
        · rcases h1 with h1 | ⟨h1, _⟩
          · exact absurd (hstep_lt h1) (by omega)
          · have := hexit h1 hge; exact ⟨u, h1, by omega⟩
        · have heq : altBeta a b (f u') = 2 * t + 1 := by omega
          rcases h1 with h1 | ⟨h1, _⟩
          · have := henter h1 heq; exact ih c hc (Or.inr ⟨heq, by omega⟩) h2
          · have := hst h1 heq; by_cases hle_c : altPathCoord a b (f u') ≤ c
            · exact ih c hc (Or.inr ⟨heq, hle_c⟩) h2
            · exact ⟨u, h1, by omega⟩
  have hne_u : (univ : Finset (Fin s ⊕ Fin L)).Nonempty := ⟨.inl ⟨0, hs⟩, mem_univ _⟩
  obtain ⟨x₁, _, hx₁⟩ := Finset.exists_min_image univ (fun x ↦ altBeta a b (f x)) hne_u
  obtain ⟨x₂, _, hx₂⟩ := Finset.exists_max_image univ (fun x ↦ altBeta a b (f x)) hne_u
  have hx₁_le : ∀ x, altBeta a b (f x₁) ≤ altBeta a b (f x) := fun x ↦ hx₁ x (mem_univ x)
  have hx₂_ge : ∀ x, altBeta a b (f x) ≤ altBeta a b (f x₂) := fun x ↦ hx₂ x (mem_univ x)
  have hside := bipartite_hom_side_split hTle hTconn hs (alternatingBlockPathGraph_le n a b) f.toHom
  obtain ⟨sideL, hside_inr⟩ : ∃ sideL : Bool, ∀ j : Fin L, isLeftSum (f (.inr j)) = !sideL := by
    rcases hside with ⟨_, hR⟩ | ⟨_, hR⟩
    · refine ⟨true, fun j ↦ ?_⟩; obtain ⟨_, hk⟩ := hR j; change isLeftSum (f.toHom (.inr j)) = _
      rw [hk]; rfl
    · refine ⟨false, fun j ↦ ?_⟩; obtain ⟨_, hk⟩ := hR j; change isLeftSum (f.toHom (.inr j)) = _
      rw [hk]; rfl
  by_cases hspan : ∃ t : ℕ, altBeta a b (f x₁) ≤ 2 * t ∧ 2 * t + 2 ≤ altBeta a b (f x₂)
  · obtain ⟨t, ht1, ht2⟩ := hspan; obtain ⟨w⟩ := hTconn x₁ x₂
    have hhit : ∀ c < 2 * b, ∃ z, altBeta a b (f z) = 2 * t + 1 ∧ altPathCoord a b (f z) = c :=
      fun c hc ↦ hwalk_cross t w c hc (Or.inl ht1) (Or.inl ht2)
    let cd : Fin b → ℕ := fun d ↦ 2 * d.1 + if sideL then 0 else 1
    have hcd_lt : ∀ d : Fin b, cd d < 2 * b := fun d ↦ by
      have hd := d.isLt; dsimp [cd]
      cases sideL
      · simp; omega
      · simp
    let g : Fin b → Fin s := fun d ↦
      match Classical.choose (hhit (cd d) (hcd_lt d)) with | .inl i => i | .inr _ => ⟨0, hs⟩
    have hg_spec : ∀ d : Fin b, ∃ i : Fin s,
        Classical.choose (hhit (cd d) (hcd_lt d)) = .inl i ∧
        altPathCoord a b (f (.inl i)) = cd d := fun d ↦ by
      obtain ⟨_, hc⟩ := Classical.choose_spec (hhit (cd d) (hcd_lt d))
      rcases hcz : Classical.choose (hhit (cd d) (hcd_lt d)) with i | j
      · exact ⟨i, rfl, hcz ▸ hc⟩
      · exfalso; rw [hcz] at hc; have h1 := hside_inr j
        rcases hfj : f (.inr j) with i' | j' <;> rw [hfj] at h1 hc <;>
          cases sideL <;> simp [isLeftSum, altPathCoord, cd] at h1 hc <;> omega
    have h1 : #(univ : Finset (Fin b)) ≤ #(univ : Finset (Fin s)) :=
      Finset.card_le_card_of_injOn g (fun _ _ ↦ mem_univ _) fun d₁ _ d₂ _ h ↦ by
        obtain ⟨i₁, hc1, hcr1⟩ := hg_spec d₁; obtain ⟨i₂, hc2, hcr2⟩ := hg_spec d₂
        have hi : i₁ = i₂ := by dsimp [g] at h; rw [hc1, hc2] at h; exact h
        subst hi; rw [hcr1] at hcr2; dsimp [cd] at hcr2
        cases sideL <;> simp at hcr2 <;> exact Fin.ext (by omega)
    simp at h1; omega
  · push Not at hspan
    obtain ⟨t, ht⟩ : ∃ t : ℕ, ∀ x, 2 * t ≤ altBeta a b (f x) + 1 ∧ altBeta a b (f x) ≤ 2 * t + 1 :=
      if hev : altBeta a b (f x₁) % 2 = 0 then
        ⟨altBeta a b (f x₁) / 2, fun x ↦ by
          have := hx₁_le x; have := hx₂_ge x; have := hspan (altBeta a b (f x₁) / 2); omega⟩
      else ⟨altBeta a b (f x₁) / 2 + 1, fun x ↦ by
          have := hx₁_le x; have := hx₂_ge x; have := hspan (altBeta a b (f x₁) / 2 + 1); omega⟩
    let sumVal : Fin n ⊕ Fin n → ℕ | .inl i => i.1 | .inr j => j.1
    have hbig_inj : ∀ j₁ j₂ : Fin L, altBeta a b (f (.inr j₁)) = altBeta a b (f (.inr j₂)) →
        sumVal (f (.inr j₁)) % (a + b) = sumVal (f (.inr j₂)) % (a + b) → j₁ = j₂ := by
      intro j₁ j₂ hβ hmod; apply Sum.inr.inj; apply f.injective
      have hsame : sumVal (f (.inr j₁)) = sumVal (f (.inr j₂)) := by
        have hβ' : 2 * (sumVal (f (.inr j₁)) / (a + b)) +
              (if sumVal (f (.inr j₁)) % (a + b) < a then 0 else 1) =
            2 * (sumVal (f (.inr j₂)) / (a + b)) +
              (if sumVal (f (.inr j₂)) % (a + b) < a then 0 else 1) := by
          rcases hf1 : f (.inr j₁) with i | j <;> rcases hf2 : f (.inr j₂) with i' | j' <;>
            rw [hf1, hf2] at hβ <;> exact hβ
        have hd1 := Nat.div_add_mod (sumVal (f (.inr j₁))) (a + b)
        have hd2 := Nat.div_add_mod (sumVal (f (.inr j₂))) (a + b)
        have hm1 := Nat.mod_lt (sumVal (f (.inr j₁))) hm
        have hm2 := Nat.mod_lt (sumVal (f (.inr j₂))) hm
        have hdiv : sumVal (f (.inr j₁)) / (a + b) = sumVal (f (.inr j₂)) / (a + b) := by
          split_ifs at hβ' <;> omega
        have hmul_div : (a + b) * (sumVal (f (.inr j₁)) / (a + b)) =
            (a + b) * (sumVal (f (.inr j₂)) / (a + b)) := congrArg ((a + b) * ·) hdiv
        omega
      have h1 := hside_inr j₁; have h2 := hside_inr j₂
      rcases hf1 : f (.inr j₁) with i₁ | j₁' <;> rcases hf2 : f (.inr j₂) with i₂ | j₂' <;>
        rw [hf1] at h1 <;> rw [hf2] at h2 <;> rw [hf1, hf2] at hsame <;> cases sideL <;>
        simp [isLeftSum] at h1 h2 <;> simp [sumVal] at hsame <;> simp [Fin.ext hsame]
    let B_mid := univ.filter fun j : Fin L ↦ altBeta a b (f (.inr j)) = 2 * t
    let B_hi := univ.filter fun j : Fin L ↦ altBeta a b (f (.inr j)) = 2 * t + 1
    let B_lo := univ.filter fun j : Fin L ↦ altBeta a b (f (.inr j)) + 1 = 2 * t
    have hbig_part : L ≤ #B_lo + #B_mid + #B_hi := by
      calc L = #(univ : Finset (Fin L)) := (Finset.card_fin L).symm
        _ ≤ #(B_lo ∪ B_mid ∪ B_hi) := Finset.card_le_card fun j _ ↦ by
            have := ht (.inr j); simp only [B_lo, B_mid, B_hi, Finset.mem_union, mem_filter,
              mem_univ, true_and]; omega
        _ ≤ #B_lo + #B_mid + #B_hi :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hfib_le : ∀ (β cap : ℕ), (∀ j : Fin L, altBeta a b (f (.inr j)) = β →
          (if β % 2 = 0 then 0 else a) ≤ sumVal (f (.inr j)) % (a + b) ∧
          sumVal (f (.inr j)) % (a + b) - (if β % 2 = 0 then 0 else a) < cap) →
        #(univ.filter fun j : Fin L ↦ altBeta a b (f (.inr j)) = β) ≤ cap := fun β cap hcap ↦
      (Finset.card_le_card_of_injOn
        (fun j ↦ sumVal (f (.inr j)) % (a + b) - (if β % 2 = 0 then 0 else a))
        (fun j hj ↦ Finset.mem_range.mpr (hcap j (mem_filter.mp hj).2).2)
        (fun j₁ hj₁ j₂ hj₂ hp ↦ by
          have h1 := (mem_filter.mp hj₁).2; have h2 := (mem_filter.mp hj₂).2
          have hc1 := (hcap j₁ h1).1; have hc2 := (hcap j₂ h2).1
          exact hbig_inj j₁ j₂ (h1.trans h2.symm) (by dsimp at hp; omega))).trans_eq
        (Finset.card_range cap)
    have hmid_le : #B_mid ≤ a := hfib_le (2 * t) a fun j hβ ↦ by
      rcases hfz : f (.inr j) with i | j' <;> simp only [hfz, Nat.mul_mod_right, ↓reduceIte] at hβ ⊢
      · dsimp [altBeta, sumVal] at hβ ⊢; split_ifs at hβ with hlt
        · exact ⟨Nat.zero_le _, by omega⟩
        · omega
      · dsimp [altBeta, sumVal] at hβ ⊢; split_ifs at hβ with hlt
        · exact ⟨Nat.zero_le _, by omega⟩
        · omega
    have hstep1 : ∀ x y : Fin n ⊕ Fin n, G.Adj x y →
        altBeta a b x ≤ altBeta a b y + 1 ∧ altBeta a b y ≤ altBeta a b x + 1 := fun x y hadj ↦ by
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim hadj
      · change altAdj n a b i j' at hadj; dsimp [altAdj] at hadj; dsimp [altBeta]
        have := Nat.mod_lt i.1 hm; have := Nat.mod_lt j'.1 hm
        rcases hadj with ⟨_, _, _⟩ | ⟨_, _, _, _ | _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          split_ifs <;> omega
      · change altAdj n a b i' j at hadj; dsimp [altAdj] at hadj; dsimp [altBeta]
        have := Nat.mod_lt i'.1 hm; have := Nat.mod_lt j.1 hm
        rcases hadj with ⟨_, _, _⟩ | ⟨_, _, _, _ | _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          split_ifs <;> omega
      · exact False.elim hadj
    have hodd_le : ∀ k : ℕ,
        #(univ.filter fun j : Fin L ↦ altBeta a b (f (.inr j)) = 2 * k + 1) ≤ b :=
      fun k ↦ hfib_le (2 * k + 1) b fun j hβ ↦ by
        rcases hfz : f (.inr j) with i | j' <;> simp only [hfz] at hβ ⊢
        · dsimp [altBeta, sumVal] at hβ ⊢
          have hk : (2 * k + 1) % 2 = 1 := by omega
          simp only [hk, one_ne_zero, ↓reduceIte]
          split_ifs at hβ with hlt
          · omega
          · have := Nat.mod_lt i.1 hm; omega
        · dsimp [altBeta, sumVal] at hβ ⊢
          have hk : (2 * k + 1) % 2 = 1 := by omega
          simp only [hk, one_ne_zero, ↓reduceIte]
          split_ifs at hβ with hlt
          · omega
          · have := Nat.mod_lt j'.1 hm; omega
    have hhi_le : #B_hi ≤ b := hodd_le t
    have hlo_le : #B_lo ≤ b := by
      by_cases ht0 : t = 0
      · have : B_lo = ∅ := by ext j; simp [B_lo, ht0]
        simp [this]
      · exact (Finset.card_le_card fun j hj ↦ by
          simp only [B_lo, mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩).trans (hodd_le (t - 1))
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin s ⊕ Fin L, altBeta a b (f z₀) = 2 * t := by
      by_cases hm_ne : B_mid.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hm_ne; exact ⟨.inr j₀, (mem_filter.mp hj₀).2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hm_ne
        have h0 : #B_mid = 0 := by simp [hm_ne]
        by_cases hlo_ne : B_lo.Nonempty
        · by_cases hhi_ne : B_hi.Nonempty
          · obtain ⟨j_lo, hj_lo⟩ := hlo_ne; obtain ⟨j_hi, hj_hi⟩ := hhi_ne
            have hlo_eq := (mem_filter.mp hj_lo).2; have hhi_eq := (mem_filter.mp hj_hi).2
            obtain ⟨w⟩ := hTconn (.inr j_lo) (.inr j_hi)
            have hinter : ∀ {u v : Fin s ⊕ Fin L} (q : T'.Walk u v),
                altBeta a b (f u) < 2 * t → 2 * t ≤ altBeta a b (f v) →
                ∃ z : Fin s ⊕ Fin L, altBeta a b (f z) = 2 * t := by
              intro u v q; induction q with
              | nil => intro h1 h2; omega
              | @cons u u' v hadj _ ih =>
                intro h1 h2; obtain ⟨hs1, hs2⟩ := hstep1 (f u) (f u') (f.toHom.map_adj hadj)
                by_cases hlt : altBeta a b (f u') < 2 * t
                · exact ih hlt h2
                · exact ⟨u', by omega⟩
            exact hinter w (by omega) (by omega)
          · rw [Finset.not_nonempty_iff_eq_empty] at hhi_ne
            have h1 : #B_hi = 0 := by simp [hhi_ne]
            omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hlo_ne
          have h1 : #B_lo = 0 := by simp [hlo_ne]
          omega
    let S_hi := univ.filter fun i : Fin s ↦ altBeta a b (f (.inl i)) = 2 * t + 1
    let S_lo := univ.filter fun i : Fin s ↦ altBeta a b (f (.inl i)) + 1 = 2 * t
    let bit : ℕ := if sideL then 1 else 0
    have hbig_coord_par : ∀ j : Fin L, altPathCoord a b (f (.inr j)) % 2 = bit := fun j ↦ by
      have h1 := hside_inr j; rcases hfz : f (.inr j) with i | j' <;> simp only [hfz] at h1 ⊢ <;>
        cases sideL <;> simp [isLeftSum, bit, altPathCoord] at h1 ⊢
    have hmod_of_coord : ∀ j₁ j₂ : Fin L, altBeta a b (f (.inr j₁)) % 2 = 1 →
        altBeta a b (f (.inr j₁)) = altBeta a b (f (.inr j₂)) →
        altPathCoord a b (f (.inr j₁)) = altPathCoord a b (f (.inr j₂)) →
        sumVal (f (.inr j₁)) % (a + b) = sumVal (f (.inr j₂)) % (a + b) := by
      intro j₁ j₂ hodd hβ hc; have hs1 := hside_inr j₁; have hs2 := hside_inr j₂
      rcases hf1 : f (.inr j₁) with i₁ | j₁' <;> rcases hf2 : f (.inr j₂) with i₂ | j₂' <;>
        simp only [hf1, hf2] at hs1 hs2 hβ hodd hc ⊢
      · dsimp [altPathCoord, altBeta, sumVal] at hc hβ hodd ⊢
        have hm1 := Nat.mod_lt i₁.1 hm; have hm2 := Nat.mod_lt i₂.1 hm
        split_ifs at hβ hodd hc <;> omega
      · revert hs1 hs2; cases sideL <;> simp [isLeftSum]
      · revert hs1 hs2; cases sideL <;> simp [isLeftSum]
      · dsimp [altPathCoord, altBeta, sumVal] at hc hβ hodd ⊢
        have hm1 := Nat.mod_lt j₁'.1 hm; have hm2 := Nat.mod_lt j₂'.1 hm
        split_ifs at hβ hodd hc <;> omega
    have hcoord_lt : ∀ z, altBeta a b (f z) % 2 = 1 → altPathCoord a b (f z) < 2 * b := by
      intro z hodd; rcases hfz : f z with i | j <;> simp only [hfz] at hodd ⊢
      · dsimp [altPathCoord, altBeta] at hodd ⊢
        have := Nat.mod_lt i.1 hm; split_ifs at hodd <;> omega
      · dsimp [altPathCoord, altBeta] at hodd ⊢
        have := Nat.mod_lt j.1 hm; split_ifs at hodd <;> omega
    have hpair_bound : ∀ (B_set : Finset (Fin L)) (S_set : Finset (Fin s)) (t_odd : ℕ) (rev : Bool)
        (hB_sub : ∀ j ∈ B_set, altBeta a b (f (.inr j)) = 2 * t_odd + 1)
        (hS_sub : ∀ i : Fin s, altBeta a b (f (.inl i)) = 2 * t_odd + 1 → i ∈ S_set),
        (∀ j_m ∈ B_set, ∀ c ≤ (if rev then 2 * b - 1 - altPathCoord a b (f (.inr j_m))
            else altPathCoord a b (f (.inr j_m))), ∃ z, altBeta a b (f z) = 2 * t_odd + 1 ∧
          (if rev then 2 * b - 1 - altPathCoord a b (f z) else altPathCoord a b (f z)) = c) →
        #B_set ≤ #S_set + 1 := by
      intro B_set S_set t_odd rev hB_sub hS_sub hreach; by_cases hB0 : B_set = ∅
      · simp [hB0]
      · let coord : Fin s ⊕ Fin L → ℕ := fun z ↦
          if rev then 2 * b - 1 - altPathCoord a b (f z) else altPathCoord a b (f z)
        obtain ⟨j_m, hj_m, hj_m_spec⟩ := Finset.exists_max_image B_set (fun j ↦ coord (.inr j))
          (Finset.nonempty_iff_ne_empty.mpr hB0)
        have hj_β := hB_sub j_m hj_m; have hj_lt := hcoord_lt (.inr j_m) (by omega)
        have hpar_big : ∀ j : Fin L, altBeta a b (f (.inr j)) % 2 = 1 →
            coord (.inr j) % 2 = if rev then 1 - bit else bit := fun j hodd ↦ by
          have hp := hbig_coord_par j; have hlt := hcoord_lt (.inr j) hodd
          have hbit : bit ≤ 1 := by dsimp [bit]; cases sideL <;> simp
          dsimp [coord]; cases rev <;> simp <;> omega
        have hB_bound : #B_set ≤ coord (.inr j_m) / 2 + 1 :=
          (Finset.card_le_card_of_injOn (fun j ↦ coord (.inr j) / 2)
            (fun j hj ↦ Finset.mem_range.mpr (by
              have := hj_m_spec j hj; change coord (.inr j) / 2 < coord (.inr j_m) / 2 + 1; omega))
            (fun j₁ hj₁ j₂ hj₂ hp ↦ by
              have hβ1 := hB_sub j₁ hj₁; have hβ2 := hB_sub j₂ hj₂
              have hp1 := hpar_big j₁ (by omega); have hp2 := hpar_big j₂ (by omega)
              have := hcoord_lt (.inr j₁) (by omega); have := hcoord_lt (.inr j₂) (by omega)
              have hc_eq : altPathCoord a b (f (.inr j₁)) = altPathCoord a b (f (.inr j₂)) := by
                dsimp [coord] at hp hp1 hp2; cases rev <;> simp at hp hp1 hp2 <;> omega
              exact hbig_inj j₁ j₂ (hβ1.trans hβ2.symm)
                (hmod_of_coord j₁ j₂ (by omega) (hβ1.trans hβ2.symm) hc_eq))).trans_eq
            (Finset.card_range _)
        have hS_bound : coord (.inr j_m) / 2 ≤ #S_set := by
          let pbit : ℕ := if rev then bit else 1 - bit
          have hp_m := hpar_big j_m (by omega)
          have hpbit_sum : pbit + (if rev then 1 - bit else bit) = 1 := by
            dsimp [pbit, bit]; cases sideL <;> cases rev <;> simp
          have hcm_eq : coord (.inr j_m) = (if rev then 2 * b - 1 - altPathCoord a b (f (.inr j_m))
              else altPathCoord a b (f (.inr j_m))) := rfl
          let g : ℕ → Fin s := fun r ↦
            if hr : r < coord (.inr j_m) / 2 then
              match Classical.choose (hreach j_m hj_m (2 * r + pbit)
                (by dsimp [pbit]; rw [← hcm_eq]; omega)) with
              | .inl i => i | .inr _ => ⟨0, hs⟩
            else ⟨0, hs⟩
          have hg_spec : ∀ r < coord (.inr j_m) / 2,
              altBeta a b (f (.inl (g r))) = 2 * t_odd + 1 ∧
              coord (.inl (g r)) = 2 * r + pbit := fun r hr ↦ by
            let hex := hreach j_m hj_m (2 * r + pbit) (by dsimp [pbit]; rw [← hcm_eq]; omega)
            obtain ⟨hβr, hcr⟩ := Classical.choose_spec hex
            dsimp [g]; simp only [hr, ↓reduceDIte]
            rcases hcz : Classical.choose hex with i | j
            · exact ⟨hcz ▸ hβr, hcz ▸ hcr⟩
            · exfalso
              have hβj : altBeta a b (f (.inr j)) = 2 * t_odd + 1 := by rw [← hcz]; exact hβr
              have hpj := hpar_big j (by omega)
              have hcj : coord (.inr j) = 2 * r + pbit := by
                have hcr' : (if rev then 2 * b - 1 - altPathCoord a b (f (Classical.choose hex))
                    else altPathCoord a b (f (Classical.choose hex))) = 2 * r + pbit := hcr
                rw [hcz] at hcr'; exact hcr'
              rw [hcj] at hpj; omega
          calc coord (.inr j_m) / 2 = #(Finset.range (coord (.inr j_m) / 2)) :=
                (Finset.card_range _).symm
            _ ≤ #S_set := Finset.card_le_card_of_injOn g
                (fun r hr ↦ hS_sub (g r) (hg_spec r (Finset.mem_range.mp hr)).1)
                (fun r₁ hr₁ r₂ hr₂ h ↦ by
                  have h1 := (hg_spec r₁ (Finset.mem_range.mp hr₁)).2
                  have h2 := (hg_spec r₂ (Finset.mem_range.mp hr₂)).2
                  rw [h] at h1; omega)
        omega
    have hhi_pair : #B_hi ≤ #S_hi + 1 :=
      hpair_bound B_hi S_hi t false (fun j hj ↦ (mem_filter.mp hj).2)
        (fun i hβ ↦ mem_filter.mpr ⟨mem_univ i, hβ⟩) fun j_m hj_m c hc ↦ by
          have hjβ := (mem_filter.mp hj_m).2; simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
          obtain ⟨w⟩ := hTconn z₀ (.inr j_m)
          exact hwalk_cross t w c (lt_of_le_of_lt hc (hcoord_lt (.inr j_m) (by omega)))
            (Or.inl (by omega)) (Or.inr ⟨hjβ, hc⟩)
    have hlo_pair : #B_lo ≤ #S_lo + 1 := by
      by_cases hB0 : B_lo = ∅
      · simp [hB0]
      · obtain ⟨j_any, hj_any⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
        have ht1 : 1 ≤ t := by have := (mem_filter.mp hj_any).2; omega
        refine hpair_bound B_lo S_lo (t - 1) true
          (fun j hj ↦ by have := (mem_filter.mp hj).2; omega)
          (fun i hβ ↦ mem_filter.mpr ⟨mem_univ i, by omega⟩) fun j_m hj_m c hc ↦ ?_
        have hjβ := (mem_filter.mp hj_m).2; simp only [↓reduceIte] at hc ⊢
        have hlt_m := hcoord_lt (.inr j_m) (by omega); obtain ⟨w⟩ := hTconn (.inr j_m) z₀
        obtain ⟨z, hβz, hcz⟩ := hwalk_cross (t - 1) w (2 * b - 1 - c) (by omega)
          (Or.inr ⟨by omega, by omega⟩) (Or.inl (by omega))
        exact ⟨z, hβz, by have := hcoord_lt z (by omega); omega⟩
    have hsmall_union : #S_lo + #S_hi ≤ s := by
      have hdisj : Disjoint S_lo S_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin s)
    omega

/-- **Construction (ii) (`main.tex` line 708)**: Bipartite graph with universal vertex `.inl 0`
and universal vertices `.inr j` for `j < h - 1`, having no path on `2 * h + 1` vertices. -/
private def asymmetricUniversalGraph (n h : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl i, .inr j => i.1 = 0 ∨ j.1 + 1 < h
    | .inr j, .inl i => i.1 = 0 ∨ j.1 + 1 < h | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

private instance instDecidableRelAsymmetricUniversalGraph (n h : ℕ) :
    DecidableRel (asymmetricUniversalGraph n h).Adj := by
  intro x y; cases x <;> cases y <;> dsimp [asymmetricUniversalGraph] <;> infer_instance

private lemma asymmetricUniversalGraph_le (n h : ℕ) :
    asymmetricUniversalGraph n h ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro x y h1; dsimp [asymmetricUniversalGraph] at h1; cases x <;> cases y <;> simp at h1 ⊢

private lemma card_edgeFinset_asymmetricUniversalGraph {n h : ℕ} (hh : 2 ≤ h) (hn : h ≤ n) :
    n + (h - 1) * (n - 1) ≤ #(asymmetricUniversalGraph n h).edgeFinset := by
  let S₁ : Finset (Sym2 (Fin n ⊕ Fin n)) :=
    (univ : Finset (Fin n)).image fun j ↦ s(.inl ⟨0, by omega⟩, .inr j)
  let S₂ : Finset (Sym2 (Fin n ⊕ Fin n)) :=
    ((univ : Finset (Fin (h - 1))) ×ˢ (univ : Finset (Fin (n - 1)))).image fun ⟨j, i⟩ ↦
      s(.inl ⟨i.1 + 1, by omega⟩, .inr ⟨j.1, by omega⟩)
  have hS₁ : S₁ ⊆ (asymmetricUniversalGraph n h).edgeFinset := fun e he ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; rw [mem_edgeFinset]; exact Or.inl rfl
  have hS₂ : S₂ ⊆ (asymmetricUniversalGraph n h).edgeFinset := fun e he ↦ by
    obtain ⟨⟨j, i⟩, _, rfl⟩ := Finset.mem_image.mp he; rw [mem_edgeFinset]
    exact Or.inr (by dsimp; omega)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨⟨j₂, i₂⟩, _, h2⟩ := Finset.mem_image.mp he2; rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val (Sum.inl.inj h1); simp only at this; omega
    · simp at h1
  have hc1 : #S₁ = n := by
    rw [Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · simp at h1]
    simp
  have hc2 : #S₂ = (h - 1) * (n - 1) := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext
          (Fin.ext (by have := congrArg Fin.val (Sum.inr.inj h2); simp at this; omega))
          (Fin.ext (by have := congrArg Fin.val (Sum.inl.inj h1); simp at this; omega))
      · simp at h1)]
    simp
  calc n + (h - 1) * (n - 1) = #(S₁ ∪ S₂) := by
        rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
    _ ≤ #(asymmetricUniversalGraph n h).edgeFinset :=
        Finset.card_le_card (Finset.union_subset hS₁ hS₂)

private lemma asymmetricUniversalGraph_connected {n h : ℕ} (hh : 2 ≤ h) (hn : h ≤ n) :
    (asymmetricUniversalGraph n h).Connected := by
  let G := asymmetricUniversalGraph n h; let u₀ : Fin n ⊕ Fin n := .inl ⟨0, by omega⟩
  have hto_u₀ : ∀ x : Fin n ⊕ Fin n, G.Reachable x u₀ := fun x ↦ by
    rcases x with i | j
    · exact (show G.Adj (.inl i) (.inr ⟨0, by omega⟩) from Or.inr (by simp; omega)).reachable.trans
        (show G.Adj (.inr ⟨0, by omega⟩) u₀ from Or.inl rfl).reachable
    · exact (show G.Adj (.inr j) u₀ from Or.inl rfl).reachable
  have : Nonempty (Fin n ⊕ Fin n) := ⟨u₀⟩; exact ⟨fun x y ↦ (hto_u₀ x).trans (hto_u₀ y).symm⟩

private lemma asymmetricUniversalGraph_pathGraph_free {n h : ℕ} (hh : 2 ≤ h) :
    ¬ (pathGraph (2 * h + 1) ⊑ asymmetricUniversalGraph n h) := by
  rintro ⟨f⟩; let G := asymmetricUniversalGraph n h
  have hadj_step : ∀ (k : ℕ) (hk : k + 1 < 2 * h + 1), G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) :=
    fun k hk ↦ f.toHom.map_adj (by simp [pathGraph_adj])
  have hparity : ∀ (k : ℕ) (hk : k < 2 * h + 1), isLeftSum (f ⟨k, hk⟩) =
      if k % 2 = 0 then isLeftSum (f ⟨0, by omega⟩) else !isLeftSum (f ⟨0, by omega⟩) := by
    intro k; induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk; have h1 := ih (by omega); have h2 := hadj_step k hk
      have hne : isLeftSum (f ⟨k, by omega⟩) ≠ isLeftSum (f ⟨k + 1, hk⟩) := by
        rcases hu : f ⟨k, by omega⟩ with i | j <;> rcases hv : f ⟨k + 1, hk⟩ with i' | j'
        · rw [hu, hv] at h2; exact False.elim h2
        · simp [isLeftSum]
        · simp [isLeftSum]
        · rw [hu, hv] at h2; exact False.elim h2
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk0
      · simp only [hk0, ↓reduceIte, show (k + 1) % 2 ≠ 0 by omega] at h1 ⊢
        revert h1 hne
        cases isLeftSum (f ⟨0, by omega⟩) <;> cases isLeftSum (f ⟨k, by omega⟩) <;>
          cases isLeftSum (f ⟨k + 1, hk⟩) <;> decide
      · simp only [show k % 2 ≠ 0 by omega, ↓reduceIte, show (k + 1) % 2 = 0 by omega] at h1 ⊢
        revert h1 hne
        cases isLeftSum (f ⟨0, by omega⟩) <;> cases isLeftSum (f ⟨k, by omega⟩) <;>
          cases isLeftSum (f ⟨k + 1, hk⟩) <;> decide
  have htwo_nbrs : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 < 2 * h + 1) (j : Fin n),
      f ⟨m, by omega⟩ = .inr j → j.1 + 1 < h := by
    intro m hm1 hm2 j hfm; have hadj1 := hadj_step (m - 1) (by omega); have hadj2 := hadj_step m hm2
    have hm_eq : (⟨m - 1 + 1, by omega⟩ : Fin (2 * h + 1)) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hm_eq, hfm] at hadj1; rw [hfm] at hadj2
    have hfne : f ⟨m - 1, by omega⟩ ≠ f ⟨m + 1, hm2⟩ :=
      fun e ↦ Fin.ne_of_val_ne (by omega : m - 1 ≠ m + 1) (f.injective e)
    rcases ha : f ⟨m - 1, by omega⟩ with ia | ja <;>
      rcases hb : f ⟨m + 1, hm2⟩ with ib | jb
    · rw [ha] at hadj1; rw [hb] at hadj2
      dsimp [G, asymmetricUniversalGraph] at hadj1 hadj2
      rcases hadj1 with ha0 | hlt
      · rcases hadj2 with hb0 | hlt
        · exfalso; apply hfne; rw [ha, hb]; congr 1; exact Fin.ext (by omega)
        · exact hlt
      · exact hlt
    · rw [hb] at hadj2; exact False.elim hadj2
    · rw [ha] at hadj1; exact False.elim hadj1
    · rw [ha] at hadj1; exact False.elim hadj1
  have hcontradict : ∀ (idx_fn : Fin h → ℕ) (hidx_lt : ∀ r, idx_fn r < 2 * h + 1),
      Function.Injective idx_fn →
      (∀ r, ∃ j : Fin n, f ⟨idx_fn r, hidx_lt r⟩ = .inr j ∧ j.1 + 1 < h) → False := by
    intro idx_fn hidx_lt hidx_inj hr_inr
    let g : Fin h → Fin (h - 1) := fun r ↦
      ⟨(Classical.choose (hr_inr r)).1, by have := (Classical.choose_spec (hr_inr r)).2; omega⟩
    have hg_inj : Function.Injective g := fun r₁ r₂ heq ↦ by
      have hs1 := (Classical.choose_spec (hr_inr r₁)).1
      have hs2 := (Classical.choose_spec (hr_inr r₂)).1
      have hfin : Classical.choose (hr_inr r₁) = Classical.choose (hr_inr r₂) :=
        Fin.ext (congrArg (fun x : Fin (h - 1) ↦ x.1) heq)
      rw [hfin, ← hs2] at hs1; exact hidx_inj (congrArg Fin.val (f.injective hs1))
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard; omega
  have hinr_of_par : ∀ {m : ℕ} (hm_lt : m < 2 * h + 1),
      isLeftSum (f ⟨m, hm_lt⟩) = false → ∃ j : Fin n, f ⟨m, hm_lt⟩ = .inr j := by
    intro m hm_lt hp
    rcases hfm : f ⟨m, hm_lt⟩ with i | j
    · rw [hfm] at hp; simp [isLeftSum] at hp
    · exact ⟨j, rfl⟩
  cases h0 : f ⟨0, by omega⟩ with
  | inl i₀ =>
    refine hcontradict (fun r ↦ 2 * r.1 + 1) (fun r ↦ by have := r.isLt; omega)
      (fun r₁ r₂ h ↦ Fin.ext (by dsimp at h; omega)) fun r ↦ ?_
    have hr_lt := r.isLt
    obtain ⟨j, hj⟩ := hinr_of_par (by omega : 2 * r.1 + 1 < 2 * h + 1)
      (by have hp := hparity (2 * r.1 + 1) (by omega); rw [h0] at hp
          simpa [isLeftSum] using hp)
    exact ⟨j, hj, htwo_nbrs (2 * r.1 + 1) (by omega) (by omega) j hj⟩
  | inr j₀ =>
    obtain ⟨j_last, hj_last⟩ := hinr_of_par (by omega : 2 * h < 2 * h + 1)
      (by have hp := hparity (2 * h) (by omega); rw [h0] at hp; simpa [isLeftSum] using hp)
    have hnbr_inl0 : ∀ {a : ℕ} (ha : a < 2 * h + 1) (j : Fin n),
        G.Adj (f ⟨a, ha⟩) (.inr j) → ¬ (j.1 + 1 < h) →
        f ⟨a, ha⟩ = .inl ⟨0, j.isLt.trans_le' (Nat.zero_le _)⟩ := by
      intro a ha j hadj hnot
      rcases hua : f ⟨a, ha⟩ with ia | ja
      · rw [hua] at hadj; dsimp [G, asymmetricUniversalGraph] at hadj
        rcases hadj with hi0 | hlt
        · exact congrArg Sum.inl (Fin.ext hi0)
        · exact absurd hlt hnot
      · rw [hua] at hadj; exact False.elim hadj
    have hend_small : j₀.1 + 1 < h ∨ j_last.1 + 1 < h := by
      by_contra hboth; push Not at hboth
      have hadj0 : G.Adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := (hadj_step 0 (by omega)).symm
      rw [h0] at hadj0
      have hf1 := hnbr_inl0 (by omega : 1 < 2 * h + 1) j₀ hadj0 (by omega)
      have hadjL := hadj_step (2 * h - 1) (by omega)
      have h2h : (⟨2 * h - 1 + 1, by omega⟩ : Fin (2 * h + 1)) = ⟨2 * h, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h2h, hj_last] at hadjL
      have hfL := hnbr_inl0 (by omega : 2 * h - 1 < 2 * h + 1) j_last hadjL (by omega)
      have hfinj := congrArg Fin.val (f.injective (hf1.trans hfL.symm)); dsimp at hfinj; omega
    let m_end : ℕ := if j₀.1 + 1 < h then 0 else 2 * h
    have hm_end_lt : m_end < 2 * h + 1 := by dsimp [m_end]; split_ifs <;> omega
    refine hcontradict (fun r ↦ if r.1 = 0 then m_end else 2 * r.1)
      (fun r ↦ by have := r.isLt; dsimp [m_end]; split_ifs <;> omega)
      (fun r₁ r₂ h ↦ by dsimp [m_end] at h; split_ifs at h <;> exact Fin.ext (by omega)) fun r ↦ ?_
    have hr_lt := r.isLt
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceIte]; dsimp [m_end]; split_ifs with hlt0
      · exact ⟨j₀, h0, hlt0⟩
      · exact ⟨j_last, hj_last, hend_small.resolve_left hlt0⟩
    · simp only [hr0, ↓reduceIte]
      have h2r_lt : 2 * r.1 < 2 * h + 1 := by omega
      obtain ⟨j, hj⟩ := hinr_of_par h2r_lt
        (by have hp := hparity (2 * r.1) h2r_lt; rw [h0] at hp; simpa [isLeftSum] using hp)
      exact ⟨j, hj, htwo_nbrs (2 * r.1) (by omega) (by omega) j hj⟩

/-- **Construction (iii) (`main.tex` line 710)**: Bipartite graph on `Fin n ⊕ Fin n` consisting of
a path $P$ of length $2 m_0 - 1$ on $[0, m_0) \oplus [0, m_0)$ from $u = \mathrm{inl}\,0$ to
$v = \mathrm{inr}\,(m_0 - 1)$ bridging complete bipartite graphs $K_{A_2, B_3 \cup \{v\}}$ and
$K_{A_3 \cup \{u\}, B_2}$. -/
private def bridgeAdj (n m₀ α : ℕ) (i j : Fin n) : Prop :=
  (i.1 < m₀ ∧ j.1 < m₀ ∧ (i.1 = j.1 ∨ j.1 + 1 = i.1)) ∨
  (m₀ ≤ i.1 ∧ i.1 < m₀ + α ∧ (m₀ + α ≤ j.1 ∨ j.1 = m₀ - 1)) ∨
  ((m₀ + α ≤ i.1 ∨ i.1 = 0) ∧ m₀ ≤ j.1 ∧ j.1 < m₀ + α)

private instance instDecidableBridgeAdj (n m₀ α : ℕ) (i j : Fin n) :
    Decidable (bridgeAdj n m₀ α i j) := by unfold bridgeAdj; infer_instance

private def pathBridgedBipartiteGraph (n m₀ α : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | .inl i, .inr j => bridgeAdj n m₀ α i j
    | .inr j, .inl i => bridgeAdj n m₀ α i j | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

private instance instDecidableRelPathBridgedBipartiteGraph (n m₀ α : ℕ) :
    DecidableRel (pathBridgedBipartiteGraph n m₀ α).Adj := by
  intro x y; cases x <;> cases y <;> dsimp [pathBridgedBipartiteGraph] <;> infer_instance

private lemma pathBridgedBipartiteGraph_le (n m₀ α : ℕ) :
    pathBridgedBipartiteGraph n m₀ α ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro x y h1; dsimp [pathBridgedBipartiteGraph] at h1; cases x <;> cases y <;> simp at h1 ⊢

private lemma card_edgeFinset_pathBridgedBipartiteGraph {n m₀ α : ℕ}
    (hm₀ : 1 ≤ m₀) (hα : 1 ≤ α) (hn : m₀ + α + 1 ≤ n) :
    2 * α * (n - m₀ - α + 1) ≤ #(pathBridgedBipartiteGraph n m₀ α).edgeFinset := by
  let S₁ : Finset (Sym2 (Fin n ⊕ Fin n)) :=
    ((univ : Finset (Fin α)) ×ˢ (univ : Finset (Fin (n - m₀ - α + 1)))).image fun p ↦
      s(.inl ⟨m₀ + p.1.1, by omega⟩,
        .inr ⟨if p.2.1 = 0 then m₀ - 1 else m₀ + α + (p.2.1 - 1), by split_ifs <;> omega⟩)
  let S₂ : Finset (Sym2 (Fin n ⊕ Fin n)) :=
    ((univ : Finset (Fin (n - m₀ - α + 1))) ×ˢ (univ : Finset (Fin α))).image fun p ↦
      s(.inl ⟨if p.1.1 = 0 then 0 else m₀ + α + (p.1.1 - 1), by split_ifs <;> omega⟩,
        .inr ⟨m₀ + p.2.1, by omega⟩)
  have hS₁ : S₁ ⊆ (pathBridgedBipartiteGraph n m₀ α).edgeFinset := fun e he ↦ by
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp he; rw [mem_edgeFinset]
    dsimp [pathBridgedBipartiteGraph, bridgeAdj]; right; left; dsimp; split_ifs <;> omega
  have hS₂ : S₂ ⊆ (pathBridgedBipartiteGraph n m₀ α).edgeFinset := fun e he ↦ by
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp he; rw [mem_edgeFinset]
    dsimp [pathBridgedBipartiteGraph, bridgeAdj]; right; right; dsimp; split_ifs <;> omega
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨⟨a₂, b₂⟩, _, h2⟩ := Finset.mem_image.mp he2; rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val (Sum.inl.inj h1); simp only at this; split_ifs at this <;> omega
    · simp at h1
  have hcard_prod : ∀ {p q : ℕ} (f : Fin p × Fin q → Sym2 (Fin n ⊕ Fin n)),
      Function.Injective f →
      #(((univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q))).image f) = p * q := fun f hf ↦ by
    rw [Finset.card_image_of_injective _ hf]; simp
  have hc1 : #S₁ = α * (n - m₀ - α + 1) := hcard_prod _ (by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · refine Prod.ext
        (Fin.ext (by have := congrArg Fin.val (Sum.inl.inj h1); simp at this; omega))
        (Fin.ext (by
          have hval := congrArg Fin.val (Sum.inr.inj h2); dsimp at hval ⊢
          have hb1_lt := b₁.isLt; have hb2_lt := b₂.isLt
          split_ifs at hval <;> omega))
    · simp at h1)
  have hc2 : #S₂ = (n - m₀ - α + 1) * α := hcard_prod _ (by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · refine Prod.ext
        (Fin.ext (by
          have hval := congrArg Fin.val (Sum.inl.inj h1); dsimp at hval ⊢
          have ha1_lt := a₁.isLt; have ha2_lt := a₂.isLt
          split_ifs at hval <;> omega))
        (Fin.ext (by have := congrArg Fin.val (Sum.inr.inj h2); simp at this; omega))
    · simp at h1)
  calc 2 * α * (n - m₀ - α + 1) = #(S₁ ∪ S₂) := by
        rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]; ring
    _ ≤ #(pathBridgedBipartiteGraph n m₀ α).edgeFinset :=
        Finset.card_le_card (Finset.union_subset hS₁ hS₂)

private lemma pathBridgedBipartiteGraph_connected {n m₀ α : ℕ}
    (hm₀ : 1 ≤ m₀) (hα : 1 ≤ α) (hn : m₀ + α + 1 ≤ n) :
    (pathBridgedBipartiteGraph n m₀ α).Connected := by
  let G := pathBridgedBipartiteGraph n m₀ α
  let u₀ : Fin n ⊕ Fin n := .inl ⟨0, by omega⟩; let v₀ : Fin n ⊕ Fin n := .inr ⟨m₀ - 1, by omega⟩
  have hpath : ∀ (d : ℕ) (hd : d < m₀),
      G.Reachable (.inl ⟨d, by omega⟩) u₀ ∧ G.Reachable (.inr ⟨d, by omega⟩) u₀ := by
    intro d; induction d with
    | zero => intro _; exact ⟨Reachable.refl _,
        (show G.Adj (.inr ⟨0, by omega⟩) u₀ from Or.inl ⟨hm₀, hm₀, Or.inl rfl⟩).reachable⟩
    | succ d ih =>
      intro hd; obtain ⟨_, hr_prev⟩ := ih (by omega)
      have h1 : G.Adj (.inl ⟨d + 1, by omega⟩) (.inr ⟨d, by omega⟩) :=
        Or.inl ⟨by simp; omega, by simp; omega, Or.inr rfl⟩
      have h2 : G.Adj (.inr ⟨d + 1, by omega⟩) (.inl ⟨d + 1, by omega⟩) :=
        Or.inl ⟨by simp; omega, by simp; omega, Or.inl rfl⟩
      exact ⟨h1.reachable.trans hr_prev, h2.reachable.trans (h1.reachable.trans hr_prev)⟩
  have hv₀ : G.Reachable v₀ u₀ := (hpath (m₀ - 1) (by omega)).2
  have hto_u₀ : ∀ x : Fin n ⊕ Fin n, G.Reachable x u₀ := fun x ↦ by
    rcases x with i | j
    · by_cases hi1 : i.1 < m₀
      · exact (hpath i.1 hi1).1
      · by_cases hi2 : i.1 < m₀ + α
        · exact (show G.Adj (.inl i) v₀ from
            Or.inr (Or.inl ⟨by omega, hi2, Or.inr rfl⟩)).reachable.trans hv₀
        · exact (show G.Adj (.inl i) (.inr ⟨m₀, by omega⟩) from
              Or.inr (Or.inr ⟨Or.inl (by omega), by simp, by simp; omega⟩)).reachable.trans
            (show G.Adj (.inr ⟨m₀, by omega⟩) u₀ from
              Or.inr (Or.inr ⟨Or.inr rfl, by simp, by simp; omega⟩)).reachable
    · by_cases hj1 : j.1 < m₀
      · exact (hpath j.1 hj1).2
      · by_cases hj2 : j.1 < m₀ + α
        · exact (show G.Adj (.inr j) u₀ from Or.inr (Or.inr ⟨Or.inr rfl, by omega, hj2⟩)).reachable
        · exact (show G.Adj (.inr j) (.inl ⟨m₀, by omega⟩) from
              Or.inr (Or.inl ⟨by simp, by simp; omega, Or.inl (by omega)⟩)).reachable.trans
            ((show G.Adj (.inl ⟨m₀, by omega⟩) v₀ from
              Or.inr (Or.inl ⟨by simp, by simp; omega, Or.inr rfl⟩)).reachable.trans hv₀)
  have : Nonempty (Fin n ⊕ Fin n) := ⟨u₀⟩; exact ⟨fun x y ↦ (hto_u₀ x).trans (hto_u₀ y).symm⟩

private def bridgeCoord (m₀ α : ℕ) {n : ℕ} : Fin n ⊕ Fin n → ℤ
  | .inl i => if i.1 < m₀ then 2 * (i.1 : ℤ) else if i.1 < m₀ + α then 2 * (m₀ : ℤ) else -1
  | .inr j => if j.1 < m₀ then 2 * (j.1 : ℤ) + 1 else if j.1 < m₀ + α then -1 else 2 * (m₀ : ℤ)

private lemma pathBridgedBipartiteGraph_free {n m₀ α s L : ℕ}
    (hm₀ : 1 ≤ m₀) (hs : 1 ≤ s) (hs_gt : m₀ + α < s) (hsL : s ≤ L)
    {T' : SimpleGraph (Fin s ⊕ Fin L)} (hTconn : T'.Connected)
    (hTle : T' ≤ completeBipartiteGraph (Fin s) (Fin L)) (hno_path : ¬ (pathGraph (2 * m₀) ⊑ T')) :
    ¬ (T' ⊑ pathBridgedBipartiteGraph n m₀ α) := by
  rintro ⟨f⟩; let G := pathBridgedBipartiteGraph n m₀ α
  have hc_adj : ∀ x y, G.Adj x y →
      bridgeCoord m₀ α x ≤ bridgeCoord m₀ α y + 1 ∧
      bridgeCoord m₀ α y ≤ bridgeCoord m₀ α x + 1 := fun x y hadj ↦ by
    cases x <;> cases y <;> simp only [G, pathBridgedBipartiteGraph] at hadj <;>
      dsimp [bridgeAdj] at hadj <;> dsimp [bridgeCoord] <;>
      rcases hadj with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1 | h1, h2, h3⟩ <;>
      split_ifs <;> omega
  have hc_walk : ∀ {x y : Fin s ⊕ Fin L} (w : T'.Walk x y),
      bridgeCoord m₀ α (f x) ≤ bridgeCoord m₀ α (f y) + (w.length : ℤ) := by
    intro x y w; induction w with
    | nil => simp
    | @cons u v z h _ ih =>
      have h1 := (hc_adj (f u) (f v) (f.toHom.map_adj h)).1
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
  by_cases hboth : (∃ x, bridgeCoord m₀ α (f x) = -1) ∧ (∃ y, bridgeCoord m₀ α (f y) = 2 * (m₀ : ℤ))
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hboth; obtain ⟨w⟩ := hTconn y x
    have hp_len : 2 * m₀ ≤ w.bypass.length + 1 := by
      have h1 := hc_walk w.bypass; rw [hx, hy] at h1
      omega
    exact hno_path ((pathGraph_sub_of_le hp_len).trans w.bypass_isPath.isContained_pathGraph)
  · have hside :=
      bipartite_hom_side_split hTle hTconn hs (pathBridgedBipartiteGraph_le n m₀ α) f.toHom
    have hbound_card : ∀ (k_sz : ℕ) (emb : Fin k_sz → Fin s ⊕ Fin L) (isL : Bool),
        Function.Injective emb →
        (∀ w : Fin k_sz, ∃ idx : Fin n, f (emb w) = if isL then .inl idx else .inr idx) →
        (∀ x, bridgeCoord m₀ α (f x) ≠ if isL then -1 else 2 * (m₀ : ℤ)) → k_sz ≤ m₀ + α := by
      intro k_sz emb isL hemb h_side h_forbid
      have hlt_w : ∀ w : Fin k_sz, (Classical.choose (h_side w)).1 < m₀ + α := fun w ↦ by
        have hspec := Classical.choose_spec (h_side w)
        have hne := h_forbid (emb w); rw [hspec] at hne
        cases isL <;> simp at hne <;> dsimp [bridgeCoord] at hne <;> split_ifs at hne <;> omega
      let g : Fin k_sz → Fin (m₀ + α) := fun w ↦ ⟨(Classical.choose (h_side w)).1, hlt_w w⟩
      have h1 : #(univ : Finset (Fin k_sz)) ≤ #(univ : Finset (Fin (m₀ + α))) :=
        Finset.card_le_card_of_injOn g (fun _ _ ↦ mem_univ _) fun w₁ _ w₂ _ h ↦ by
          have hs1 := Classical.choose_spec (h_side w₁)
          have hs2 := Classical.choose_spec (h_side w₂)
          have hfin : Classical.choose (h_side w₁) = Classical.choose (h_side w₂) :=
            Fin.ext (congrArg (fun x : Fin (m₀ + α) ↦ x.1) h)
          rw [hfin] at hs1; exact hemb (f.injective (hs1.trans hs2.symm))
      simpa using h1
    rw [not_and_or] at hboth; rcases hboth with hno_neg | hno_hi
    · push Not at hno_neg; rcases hside with ⟨hL_inl, _⟩ | ⟨_, hR_inl⟩
      · have := hbound_card s Sum.inl true Sum.inl_injective hL_inl (by simpa using hno_neg); omega
      · have := hbound_card L Sum.inr true Sum.inr_injective hR_inl (by simpa using hno_neg); omega
    · push Not at hno_hi; rcases hside with ⟨_, hR_inr⟩ | ⟨hL_inr, _⟩
      · have := hbound_card L Sum.inr false Sum.inr_injective hR_inr (by simpa using hno_hi); omega
      · have := hbound_card s Sum.inl false Sum.inl_injective hL_inr (by simpa using hno_hi); omega

private lemma gammaBCTree_eventually_bounds {m : ℕ} (hm : 3 ≤ m)
    {T : SimpleGraph (Fin m)} (hT : T.IsTree) :
    (∀ᶠ (n : ℕ) in atTop, 0 ≤ (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
      (((card (Fin m) : ℝ) - 2) * (n : ℝ))) ∧
    (∀ᶠ (n : ℕ) in atTop, (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
      (((card (Fin m) : ℝ) - 2) * (n : ℝ)) ≤ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨Eventually.of_forall fun _ ↦ by rw [Fintype.card_fin]; positivity,
    (eventually_ge_atTop (1 : ℕ)).mono fun (n : ℕ) hn1 ↦ ?_⟩
  rw [Fintype.card_fin, div_le_iff₀ (mul_pos hm_pos (Nat.cast_pos.mpr (by omega)))]
  have hgreed := bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul hT
    (by rw [Fintype.card_fin]; omega) n
  rw [Fintype.card_fin] at hgreed
  have hreal : (bipartiteConnectedExtremalNumberSymm n T : ℝ) ≤ ((2 * (m - 2) * n : ℕ) : ℝ) := by
    exact_mod_cast (bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber n n T).trans hgreed
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m)] at hreal
  push_cast at hreal; linarith

private lemma gammaBCTree_nonneg {m : ℕ} (hm : 3 ≤ m) {T : SimpleGraph (Fin m)} (hT : T.IsTree) :
    0 ≤ gammaBCTree T :=
  limsup_nonneg_of_eventually (gammaBCTree_eventually_bounds hm hT).1
    (gammaBCTree_eventually_bounds hm hT).2

private lemma gammaBCTree_le_two {m : ℕ} (hm : 3 ≤ m) {T : SimpleGraph (Fin m)} (hT : T.IsTree) :
    gammaBCTree T ≤ 2 :=
  limsup_le_of_eventually (gammaBCTree_eventually_bounds hm hT).1
    (gammaBCTree_eventually_bounds hm hT).2

private lemma gammaBToCTree_eventually_bounds {m : ℕ} (T : SimpleGraph (Fin m)) :
    (∀ᶠ (n : ℕ) in atTop,
      0 ≤ (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (bipartiteExtremalNumberSymm n T : ℝ)) ∧
    (∀ᶠ (n : ℕ) in atTop,
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (bipartiteExtremalNumberSymm n T : ℝ) ≤ 1) :=
  ⟨Eventually.of_forall fun _ ↦ by positivity, Eventually.of_forall fun n ↦ by
    by_cases h0 : bipartiteExtremalNumberSymm n T = 0
    · simp [h0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact_mod_cast bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber n n T⟩

private lemma gammaBToCTree_nonneg {m : ℕ} (T : SimpleGraph (Fin m)) :
    0 ≤ gammaBToCTree T :=
  limsup_nonneg_of_eventually (gammaBToCTree_eventually_bounds T).1
    (gammaBToCTree_eventually_bounds T).2

private lemma gammaBToCTree_le_one {m : ℕ} (T : SimpleGraph (Fin m)) :
    gammaBToCTree T ≤ 1 :=
  limsup_le_of_eventually (gammaBToCTree_eventually_bounds T).1
    (gammaBToCTree_eventually_bounds T).2

private lemma sInf_tree_bounds (φ : ∀ {m : ℕ}, SimpleGraph (Fin m) → ℝ) {B : ℝ}
    (hlo : ∀ {m : ℕ}, 3 ≤ m → ∀ {T : SimpleGraph (Fin m)}, T.IsTree → 0 ≤ φ T)
    (hhi : ∀ {m : ℕ}, 3 ≤ m → ∀ {T : SimpleGraph (Fin m)}, T.IsTree → φ T ≤ B)
    {k : ℕ} (hk : 3 ≤ k) :
    BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } ∧
    0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } ∧
    sInf { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } ≤ B := by
  have hbdd : BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } :=
    ⟨0, by rintro r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, rfl⟩; exact hlo (hk.trans hm_ge) hT⟩
  have hmem : φ (pathGraph k) ∈ { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } :=
    ⟨⟨k, ⟨pathGraph k, le_rfl, isTree_pathGraph.mpr (by omega)⟩⟩, rfl⟩
  refine ⟨hbdd, le_csInf ⟨φ (pathGraph k), hmem⟩ fun r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, hEq⟩ ↦
      hEq ▸ hlo (hk.trans hm_ge) hT,
    (csInf_le hbdd hmem).trans (hhi hk (isTree_pathGraph.mpr (by omega)))⟩

private lemma floor_sub_bounds {x : ℝ} {d : ℕ} (hd : (d : ℝ) ≤ x) :
    ((⌊x⌋₊ - d : ℕ) : ℝ) + (d : ℝ) ≤ x ∧ x < ((⌊x⌋₊ - d : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) := by
  have hcast : (((⌊x⌋₊ - d + d : ℕ)) : ℝ) = (⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.le_floor hd)
  push_cast at hcast ⊢
  exact ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ x)], by linarith [Nat.lt_floor_add_one x]⟩

private lemma scaled_sub_div_le {N k n E : ℝ} (hk : 2 < k) (hn : 0 < n)
    (h : N * (k - 2) * n - N * k * k ≤ E * k) :
    (N / k - (N * k / (k - 2)) / n) * ((k - 2) * n) ≤ E := by
  have h1 : (N / k - (N * k / (k - 2)) / n) * ((k - 2) * n) =
      (N * (k - 2) * n - N * k * k) / k := by
    field_simp [show k - 2 ≠ 0 by linarith, ne_of_gt hn, show k ≠ 0 by linarith]
  rw [h1, div_le_iff₀ (by linarith)]; exact h

/-- **Per-tree lower bound in Theorem 12**:
For every tree `T` on `k ≥ 100` vertices, `gammaBCTree T ≥ ((2 - 2 * x₀) / 3) * (1 - 30 / k)`. -/
private theorem lower_bound_gammaBCTree {k : ℕ} (hk : 100 ≤ k)
    {T : SimpleGraph (Fin k)} (hT : T.IsTree) :
    ((2 - 2 * worstCaseRoot) / 3) * (1 - 30 / (k : ℝ)) ≤ gammaBCTree T := by
  obtain ⟨s, L, T', hsL, hsum, hs1, ⟨hiso⟩, _, hTconn, hTle⟩ := exists_tree_bipartite_iso hT
  have hs_pos : 1 ≤ s := hs1 (by omega)
  let c : ℝ := worstCaseRoot; let p : ℝ := (4 - 4 * c) / 3; let B : ℝ := (2 - 2 * c) / 3
  obtain ⟨hc_lo, hc_hi⟩ := worstCaseRoot_bounds
  have hp_lo : (2 : ℝ) / 5 < p := by dsimp [p, c]; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (2 : ℝ) < (k : ℝ) := by linarith
  have hB_pos : (207 : ℝ) / 1000 < B := worstCaseBound_gt
  have hB_sub30 : B * (1 - 30 / (k : ℝ)) * (k : ℝ) = B * (k : ℝ) - 30 * B := by
    field_simp [ne_of_gt hk_pos]
  obtain ⟨_, hhi⟩ := gammaBCTree_eventually_bounds (by omega : 3 ≤ k) hT
  have hiso_sub : ∀ {W : Type} {H : SimpleGraph W}, T ⊑ H → T' ⊑ H :=
    fun ⟨g⟩ ↦ ⟨g.comp hiso.symm.toCopy⟩
  have hlim_of : ∀ {N : ℝ} {N₀ : ℕ},
      (∀ n : ℕ, max N₀ 1 ≤ n → N * ((k : ℝ) - 2) * (n : ℝ) - N * (k : ℝ) * (k : ℝ) ≤
        (bipartiteConnectedExtremalNumberSymm n T : ℝ) * (k : ℝ)) →
      N / (k : ℝ) ≤ gammaBCTree T := fun {N N₀} hstep ↦
    le_limsup_of_eventually_sub_div (B := 2) hhi
      ((eventually_ge_atTop (max N₀ 1)).mono fun n hn ↦ by
        have hn1 : 1 ≤ n := le_of_max_le_right hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Fintype.card_fin, le_div_iff₀ (mul_pos (by linarith) hn_pos)]
        exact scaled_sub_div_le hk2 hn_pos (hstep n hn))
  by_cases hcase1 : c * (k : ℝ) < (L : ℝ)
  · let a : ℕ := ⌊(2 * c - 1) * (k : ℝ)⌋₊ - 3; let b : ℕ := ⌊(1 - c) * (k : ℝ)⌋₊ + 1
    have hck1 : 36 < (2 * c - 1) * (k : ℝ) := by dsimp [c]; nlinarith only [hc_lo, hk100]
    have hck2 : 30 < (1 - c) * (k : ℝ) := by dsimp [c]; nlinarith only [hc_hi, hk100]
    have ha_fl : (a : ℝ) + 3 ≤ (2 * c - 1) * (k : ℝ) ∧ (2 * c - 1) * (k : ℝ) < (a : ℝ) + 4 := by
      simpa [a] using floor_sub_bounds (d := 3) (show (3 : ℝ) ≤ (2 * c - 1) * (k : ℝ) by linarith)
    have hb_fl : (1 - c) * (k : ℝ) < (b : ℝ) ∧ (b : ℝ) ≤ (1 - c) * (k : ℝ) + 1 := by
      dsimp [b]; push_cast; exact ⟨by linarith [Nat.lt_floor_add_one ((1 - c) * (k : ℝ))],
        by linarith [Nat.floor_le (by linarith : 0 ≤ (1 - c) * (k : ℝ))]⟩
    have ha2 : 2 ≤ a := by exact_mod_cast (by linarith [ha_fl.2, hck1] : (2 : ℝ) ≤ (a : ℝ))
    have hb2 : 2 ≤ b := by exact_mod_cast (by linarith [hb_fl.1, hck2] : (2 : ℝ) ≤ (b : ℝ))
    have hs_lt : s ≤ b - 1 := by
      have : (s : ℝ) + (L : ℝ) = (k : ℝ) := by exact_mod_cast hsum
      have hsb : s < b := by exact_mod_cast (by linarith [hb_fl.1] : (s : ℝ) < (b : ℝ))
      omega
    have hL_gt : a + b + 2 < L := by
      exact_mod_cast (by linarith [ha_fl.1, hb_fl.2] : (a + b + 2 : ℝ) < (L : ℝ))
    let m := a + b; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlim_step : ((a : ℝ) ^ 2 / (m : ℝ)) / (k : ℝ) ≤ gammaBCTree T := by
      refine hlim_of (N₀ := m) fun n hn ↦ ?_
      have hnm : m ≤ n := le_of_max_le_left hn
      have hedge := (card_edgeFinset_alternatingBlockPathGraph ha2 hb2).trans
        (card_edgeFinset_le_bipartiteConnectedExtremalNumber (alternatingBlockPathGraph_le n a b)
          (alternatingBlockPathGraph_connected ha2 hb2 hnm) fun hsub ↦
            alternatingBlockPathGraph_free ha2 hb2 hs_pos hs_lt hL_gt hTconn hTle
              (hiso_sub hsub))
      rw [Fintype.card_fin] at hedge
      have hedge_r : (((n / m) * a ^ 2 : ℕ) : ℝ) ≤
          (bipartiteConnectedExtremalNumberSymm n T : ℝ) := by exact_mod_cast hedge
      push_cast at hedge_r
      have hdiv_r : (n : ℝ) - (m : ℝ) ≤ ((n / m : ℕ) : ℝ) * (m : ℝ) := by
        have hnat : n ≤ (n / m + 1) * m := by
          have := Nat.lt_div_mul_add (a := n) (by omega : 0 < m)
          have hm1 : (n / m + 1) * m = n / m * m + m := by ring
          omega
        have h1 : (n : ℝ) ≤ (((n / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at h1; linarith
      have h0 : (a : ℝ) ^ 2 * ((k : ℝ) - 2) * (n : ℝ) - (a : ℝ) ^ 2 * (k : ℝ) * (k : ℝ) ≤
          (a : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) - (a : ℝ) ^ 2 * (k : ℝ) * (m : ℝ) := by
        have hm_le_L : m ≤ L := by omega
        have hL_le_k : L ≤ k := by omega
        have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hm_le_L.trans hL_le_k)
        have hkm_nn : 0 ≤ (k : ℝ) - (m : ℝ) := sub_nonneg.mpr hmk
        have ha_sq : 0 ≤ (a : ℝ) ^ 2 := sq_nonneg (a : ℝ)
        have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        have h1_diff :
            (a : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) - (a : ℝ) ^ 2 * (k : ℝ) * (m : ℝ) -
            ((a : ℝ) ^ 2 * ((k : ℝ) - 2) * (n : ℝ) - (a : ℝ) ^ 2 * (k : ℝ) * (k : ℝ)) =
            2 * (a : ℝ) ^ 2 * (n : ℝ) + (a : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) - (m : ℝ)) := by ring
        have ht1 : 0 ≤ 2 * (a : ℝ) ^ 2 * (n : ℝ) := by positivity
        have ht2 : 0 ≤ (a : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) - (m : ℝ)) := by positivity
        linarith
      have h1 : (a : ℝ) ^ 2 * (k : ℝ) * ((n : ℝ) - (m : ℝ)) ≤
          ((n / m : ℕ) : ℝ) * (a : ℝ) ^ 2 * (m : ℝ) * (k : ℝ) := by
        calc (a : ℝ) ^ 2 * (k : ℝ) * ((n : ℝ) - (m : ℝ))
            ≤ (a : ℝ) ^ 2 * (k : ℝ) * (((n / m : ℕ) : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_r (by positivity)
          _ = ((n / m : ℕ) : ℝ) * (a : ℝ) ^ 2 * (m : ℝ) * (k : ℝ) := by ring
      have h2 : ((n / m : ℕ) : ℝ) * (a : ℝ) ^ 2 * (m : ℝ) * (k : ℝ) ≤
          (bipartiteConnectedExtremalNumberSymm n T : ℝ) * (k : ℝ) * (m : ℝ) := by
        have htmp : ((n / m : ℕ) : ℝ) * (a : ℝ) ^ 2 * (k : ℝ) ≤
            (bipartiteConnectedExtremalNumberSymm n T : ℝ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hedge_r hk_pos.le
        have hmul := mul_le_mul_of_nonneg_right htmp hm_pos.le
        rwa [show ((n / m : ℕ) : ℝ) * (a : ℝ) ^ 2 * (k : ℝ) * (m : ℝ) =
            ((n / m : ℕ) : ℝ) * (a : ℝ) ^ 2 * (m : ℝ) * (k : ℝ) by ring] at hmul
      have hsub1 : (a : ℝ) ^ 2 * (k : ℝ) * ((n : ℝ) - (m : ℝ)) =
          (a : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) - (a : ℝ) ^ 2 * (k : ℝ) * (m : ℝ) := by ring
      rw [hsub1] at h1
      rw [show (a : ℝ) ^ 2 / (m : ℝ) * ((k : ℝ) - 2) * (n : ℝ) -
            (a : ℝ) ^ 2 / (m : ℝ) * (k : ℝ) * (k : ℝ) =
            ((a : ℝ) ^ 2 * ((k : ℝ) - 2) * (n : ℝ) - (a : ℝ) ^ 2 * (k : ℝ) * (k : ℝ)) / (m : ℝ)
            by ring, div_le_iff₀ hm_pos]
      exact h0.trans (h1.trans h2)
    have hm_le : (m : ℝ) ≤ c * (k : ℝ) + 1 := by
      dsimp [m]; push_cast; linarith [ha_fl.1, hb_fl.2]
    refine (?_ : B * (1 - 30 / (k : ℝ)) ≤ ((a : ℝ) ^ 2 / (m : ℝ)) / (k : ℝ)).trans hlim_step
    rw [div_div, show B = (2 * c - 1) ^ 2 / c from worstCaseBound_eq]
    exact worstCase_case1_alg hc_lo hc_hi hk100 hm_pos (by linarith [ha_fl.2]) hm_le
  · push Not at hcase1
    let h : ℕ := ⌊p * (k : ℝ) / 2⌋₊
    have hpk : 20 < p * (k : ℝ) / 2 := by nlinarith only [hp_lo, hk100]
    have hh_fl : (h : ℝ) ≤ p * (k : ℝ) / 2 ∧ p * (k : ℝ) / 2 < (h : ℝ) + 1 :=
      ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
    by_cases hcase2 : ∃ (x y : Fin k) (w : T.Walk x y), w.IsPath ∧ p * (k : ℝ) < (w.length + 1 : ℝ)
    · obtain ⟨x, y, w, hw_path, hw_len⟩ := hcase2
      have hh2 : 2 ≤ h := by exact_mod_cast (by linarith [hh_fl.2] : (2 : ℝ) ≤ (h : ℝ))
      have hpath_emb : pathGraph (2 * h + 1) ⊑ T := by
        have h2 : 2 * h < w.length + 1 := by
          exact_mod_cast (by push_cast; linarith [hh_fl.1] : ((2 * h : ℕ) : ℝ) < (w.length + 1 : ℝ))
        exact (pathGraph_sub_of_le (by omega)).trans hw_path.isContained_pathGraph
      have hlim_step : ((h : ℝ) - 1) / (k : ℝ) ≤ gammaBCTree T := by
        refine hlim_of (N₀ := h) fun n hn ↦ ?_
        have hnh : h ≤ n := le_of_max_le_left hn
        have hedge := (card_edgeFinset_asymmetricUniversalGraph hh2 hnh).trans
          (card_edgeFinset_le_bipartiteConnectedExtremalNumber (asymmetricUniversalGraph_le n h)
            (asymmetricUniversalGraph_connected hh2 hnh) fun hsub ↦
              asymmetricUniversalGraph_pathGraph_free hh2 (hpath_emb.trans hsub))
        rw [Fintype.card_fin] at hedge
        have hedge_r : ((n + (h - 1) * (n - 1) : ℕ) : ℝ) ≤
            (bipartiteConnectedExtremalNumberSymm n T : ℝ) := by exact_mod_cast hedge
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ h),
          Nat.cast_sub (by omega : 1 ≤ n)] at hedge_r; push_cast at hedge_r
        have hh_r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
        have hn_r : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnh
        have hdiff_nonneg : 0 ≤ ((h : ℝ) * (n : ℝ) - (h : ℝ) + 1) * (k : ℝ) -
            (((h : ℝ) - 1) * ((k : ℝ) - 2) * (n : ℝ) - ((h : ℝ) - 1) * (k : ℝ) * (k : ℝ)) := by
          have hfac : ((h : ℝ) * (n : ℝ) - (h : ℝ) + 1) * (k : ℝ) -
              (((h : ℝ) - 1) * ((k : ℝ) - 2) * (n : ℝ) - ((h : ℝ) - 1) * (k : ℝ) * (k : ℝ)) =
              ((k : ℝ) + 2 * ((h : ℝ) - 1)) * (n : ℝ) +
                ((h : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1) := by ring
          rw [hfac]
          have hn_nn : 0 ≤ (n : ℝ) := by linarith
          have hh1_nn : 0 ≤ (h : ℝ) - 1 := by linarith
          have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith
          have hkh_nn : 0 ≤ (k : ℝ) + 2 * ((h : ℝ) - 1) := by linarith
          exact add_nonneg (mul_nonneg hkh_nn hn_nn)
            (mul_nonneg (mul_nonneg hh1_nn hk_pos.le) hk1_nn)
        have h2 : (n : ℝ) + ((h : ℝ) - 1) * ((n : ℝ) - 1) =
            (h : ℝ) * (n : ℝ) - (h : ℝ) + 1 := by ring
        have h3 := mul_le_mul_of_nonneg_right hedge_r hk_pos.le
        rw [h2] at h3
        exact (sub_nonneg.mp hdiff_nonneg).trans h3
      refine (?_ : B * (1 - 30 / (k : ℝ)) ≤ ((h : ℝ) - 1) / (k : ℝ)).trans hlim_step
      rw [le_div_iff₀ hk_pos]; have hB_p : p = 2 * B := by dsimp [p, B]; ring
      rw [hB_p] at hh_fl; rw [hB_sub30]; linarith [hh_fl.2, hB_pos]
    · push Not at hcase2; let m₀ : ℕ := h + 1
      let α : ℕ := ⌊(1 - c - p / 2) * (k : ℝ)⌋₊ - 2
      have hcp_pos : (1 : ℝ) / 10 < 1 - c - p / 2 := by dsimp [p, c]; linarith [hc_hi]
      have hcp_k : 4 < (1 - c - p / 2) * (k : ℝ) := by nlinarith only [hcp_pos, hk100]
      have hα_fl : (α : ℝ) + 2 ≤ (1 - c - p / 2) * (k : ℝ) ∧
          (1 - c - p / 2) * (k : ℝ) < (α : ℝ) + 3 := by
        simpa [α] using
          floor_sub_bounds (d := 2) (show (2 : ℝ) ≤ (1 - c - p / 2) * (k : ℝ) by linarith)
      have hm₀1 : 1 ≤ m₀ := by omega
      have hα1 : 1 ≤ α := by exact_mod_cast (by linarith [hα_fl.2, hcp_k] : (1 : ℝ) ≤ (α : ℝ))
      have hs_gt : m₀ + α < s := by
        have : (s : ℝ) + (L : ℝ) = (k : ℝ) := by exact_mod_cast hsum
        exact_mod_cast (by dsimp [m₀]; push_cast; linarith [hh_fl.1, hα_fl.1] :
          (m₀ + α : ℝ) < (s : ℝ))
      have hno_path : ¬ (pathGraph (2 * m₀) ⊑ T') := by
        rintro ⟨g⟩; let g' : (pathGraph (2 * m₀)).Copy T := hiso.symm.toCopy.comp g
        let pw : (pathGraph (2 * m₀)).Walk ⟨0, by omega⟩ ⟨2 * m₀ - 1, by omega⟩ :=
          ((connected_pathGraph.mpr (by omega)).preconnected
            ⟨0, by omega⟩ ⟨2 * m₀ - 1, by omega⟩).some
        have hp_len_ge : 2 * m₀ - 1 ≤ pw.bypass.length := by
          have hdiff : ∀ {u v : Fin (2 * m₀)} (q : (pathGraph (2 * m₀)).Walk u v),
              v.1 ≤ u.1 + q.length := fun q ↦ by
            induction q with
            | nil => simp
            | @cons _ _ _ h₁ _ ihq =>
              simp only [pathGraph_adj] at h₁; simp only [Walk.length_cons]; omega
          have h1 := hdiff pw.bypass; simp at h1; dsimp [m₀] at h1 ⊢; omega
        let w : T.Walk (g' ⟨0, by omega⟩) (g' ⟨2 * m₀ - 1, by omega⟩) := pw.bypass.map g'.toHom
        have hw_len : 2 * m₀ - 1 ≤ w.length := by dsimp [w]; rw [Walk.length_map]; exact hp_len_ge
        have hbound := hcase2 (g' ⟨0, by omega⟩) (g' ⟨2 * m₀ - 1, by omega⟩) w
          (pw.bypass_isPath.map g'.injective)
        have hlen_r : ((2 * m₀ - 1 : ℕ) : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hw_len
        have hcast : ((2 * m₀ - 1 : ℕ) : ℝ) + 1 = 2 * ((h : ℝ) + 1) := by
          dsimp [m₀]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * (h + 1))]; push_cast; ring
        linarith [hh_fl.2]
      have hlim_step : (2 * (α : ℝ)) / (k : ℝ) ≤ gammaBCTree T := by
        refine hlim_of (N₀ := m₀ + α + 1) fun n hn ↦ ?_
        have hnn : m₀ + α + 1 ≤ n := le_of_max_le_left hn
        have hedge := (card_edgeFinset_pathBridgedBipartiteGraph hm₀1 hα1 hnn).trans
          (card_edgeFinset_le_bipartiteConnectedExtremalNumber (pathBridgedBipartiteGraph_le n m₀ α)
            (pathBridgedBipartiteGraph_connected hm₀1 hα1 hnn) fun hsub ↦
              pathBridgedBipartiteGraph_free hm₀1 hs_pos hs_gt hsL hTconn hTle hno_path
                (hiso_sub hsub))
        rw [Fintype.card_fin] at hedge
        have hedge_r : ((2 * α * (n - m₀ - α + 1) : ℕ) : ℝ) ≤
            (bipartiteConnectedExtremalNumberSymm n T : ℝ) := by exact_mod_cast hedge
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : α ≤ n - m₀),
          Nat.cast_sub (by omega : m₀ ≤ n)] at hedge_r; push_cast at hedge_r
        have hmk : (m₀ : ℝ) + (α : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m₀ + α ≤ k)
        have hα_nonneg : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
        have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        have hk_rem_nn : 0 ≤ (k : ℝ) - (m₀ : ℝ) - (α : ℝ) + 1 := by linarith
        have h_est : 2 * (α : ℝ) * ((k : ℝ) - 2) * (n : ℝ) - 2 * (α : ℝ) * (k : ℝ) * (k : ℝ) ≤
            (2 * (α : ℝ) * ((n : ℝ) - (m₀ : ℝ) - (α : ℝ) + 1)) * (k : ℝ) := by
          have hfac : (2 * (α : ℝ) * ((n : ℝ) - (m₀ : ℝ) - (α : ℝ) + 1)) * (k : ℝ) -
              (2 * (α : ℝ) * ((k : ℝ) - 2) * (n : ℝ) - 2 * (α : ℝ) * (k : ℝ) * (k : ℝ)) =
              2 * (α : ℝ) * (2 * (n : ℝ) + (k : ℝ) * ((k : ℝ) - (m₀ : ℝ) - (α : ℝ) + 1)) := by
            ring
          have hpos_rhs : 0 ≤ 2 * (α : ℝ) *
              (2 * (n : ℝ) + (k : ℝ) * ((k : ℝ) - (m₀ : ℝ) - (α : ℝ) + 1)) :=
            mul_nonneg (mul_nonneg (by norm_num) hα_nonneg)
              (add_nonneg (mul_nonneg (by norm_num) hn_nonneg) (mul_nonneg hk_pos.le hk_rem_nn))
          linarith [hfac, hpos_rhs]
        exact h_est.trans (mul_le_mul_of_nonneg_right hedge_r hk_pos.le)
      refine (?_ : B * (1 - 30 / (k : ℝ)) ≤ (2 * (α : ℝ)) / (k : ℝ)).trans hlim_step
      rw [le_div_iff₀ hk_pos]; have hB_eq2 : 2 * (1 - c - p / 2) = B := by dsimp [p, B]; ring
      have hBk : B * (k : ℝ) < 2 * (α : ℝ) + 6 := by nlinarith only [hα_fl.2, hB_eq2]
      rw [hB_sub30]; linarith [hB_pos]

/-- **Theorem 12, symbolic lower bound**: `(2 - 2 * x₀) / 3 ≤ gammaBC`. -/
theorem worstCaseBound_le_gammaBC : (2 - 2 * worstCaseRoot) / 3 ≤ gammaBC := by
  let B := (2 - 2 * worstCaseRoot) / 3
  have hB_pos : 0 < B := by dsimp [B]; linarith [worstCaseBound_gt]
  have hB_le2 : B ≤ 2 := by dsimp [B]; linarith [worstCaseRoot_bounds.1]
  have hB_term_le : ∀ k : ℕ, B * (1 - 30 / (k : ℝ)) ≤ 2 := fun k ↦ by
    have : 0 ≤ 30 / (k : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _); nlinarith
  have hseq : ∀ᶠ (k : ℕ) in atTop,
      B * (1 - 30 / (k : ℝ)) ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } :=
    (eventually_ge_atTop (100 : ℕ)).mono fun (k : ℕ) hk ↦
      le_csInf ⟨gammaBCTree (pathGraph k),
        ⟨k, ⟨pathGraph k, le_rfl, isTree_pathGraph.mpr (by omega)⟩⟩, rfl⟩
        fun r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, hEq⟩ ↦ by
          subst hEq; have hdiv : 30 / (m : ℝ) ≤ 30 / (k : ℝ) := div_le_div_of_nonneg_left
            (by norm_num) (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hm_ge)
          exact (by nlinarith : B * (1 - 30 / (k : ℝ)) ≤ B * (1 - 30 / (m : ℝ))).trans
            (lower_bound_gammaBCTree (hk.trans hm_ge) hT)
  have hlim_inf : B ≤ Filter.liminf (fun k : ℕ ↦ B * (1 - 30 / (k : ℝ))) atTop :=
    le_liminf_of_eventually_sub_div (C := 30 * B) (B := 2) (Eventually.of_forall hB_term_le)
      (Eventually.of_forall fun k ↦ by
        have hEq : B * (1 - 30 / (k : ℝ)) = B - 30 * B / (k : ℝ) := by ring
        linarith)
  have hbdd_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ B * (1 - 30 / (k : ℝ))) :=
    ⟨0, (eventually_ge_atTop (30 : ℕ)).mono fun (k : ℕ) hk ↦ by
      have hdiv : 30 / (k : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hk)
      change 0 ≤ B * (1 - 30 / (k : ℝ)); nlinarith⟩
  have hbdd_hi : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r }) :=
    ⟨2, (eventually_ge_atTop (3 : ℕ)).mono fun (k : ℕ) hk ↦
      (sInf_tree_bounds (fun {m} T ↦ gammaBCTree T)
        gammaBCTree_nonneg gammaBCTree_le_two hk).2.2⟩
  exact hlim_inf.trans (Filter.liminf_le_liminf hseq hbdd_lo hbdd_hi.isCoboundedUnder_ge)

/-- **Theorem 12, numerical lower bound on $\gamma_{b,c}$**:
`207 / 1000 ≤ gammaBC`. -/
theorem gammaBC_ge_207_div_1000 : (207 : ℝ) / 1000 ≤ gammaBC :=
  (le_of_lt worstCaseBound_gt).trans worstCaseBound_le_gammaBC

/-- Comparison between connected and unrestricted ratios for any tree `T` on `m ≥ 3` vertices:
`gammaBCTree T ≤ 2 * gammaBToCTree T` (using `ex_b(n, T) ≤ 2 * (m - 2) * n`). -/
theorem gammaBCTree_le_two_mul_gammaBToCTree {m : ℕ} (hm : 3 ≤ m)
    {T : SimpleGraph (Fin m)} (hT : T.IsTree) :
    gammaBCTree T ≤ 2 * gammaBToCTree T := by
  obtain ⟨hlo, hhi⟩ := gammaBToCTree_eventually_bounds T
  have hmul_eq : 2 * gammaBToCTree T = Filter.limsup (fun n : ℕ ↦
      2 * ((bipartiteConnectedExtremalNumberSymm n T : ℝ) /
        (bipartiteExtremalNumberSymm n T : ℝ))) atTop :=
    (limsup_const_mul_of_pos (B := 1) (by norm_num : (0 : ℝ) < 2) hlo hhi).symm
  rw [hmul_eq]
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_lb : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
        (((card (Fin m) : ℝ) - 2) * (n : ℝ))) :=
    ⟨0, (eventually_ge_atTop (0 : ℕ)).mono fun n _ ↦ by
      have hm2_nn : 0 ≤ (card (Fin m) : ℝ) - 2 := by rw [Fintype.card_fin]; linarith
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hm2_nn (Nat.cast_nonneg n))⟩
  have h_cob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
        (((card (Fin m) : ℝ) - 2) * (n : ℝ))) := h_lb.isCoboundedUnder_le
  have h_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      2 * ((bipartiteConnectedExtremalNumberSymm n T : ℝ) /
        (bipartiteExtremalNumberSymm n T : ℝ))) :=
    ⟨2, hhi.mono fun n hn ↦ mul_le_of_le_one_right (by norm_num) hn⟩
  refine limsup_le_limsup ?_ h_cob h_bdd
  refine (eventually_ge_atTop (m + 1)).mono fun (n : ℕ) hn ↦ ?_
  rw [Fintype.card_fin]
  have hm2 : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgreed := bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul hT
    (by rw [Fintype.card_fin]; omega) n
  rw [Fintype.card_fin] at hgreed
  have hgreed_r : (bipartiteExtremalNumberSymm n T : ℝ) ≤ 2 * ((m : ℝ) - 2) * (n : ℝ) := by
    have h1 : (bipartiteExtremalNumberSymm n T : ℝ) ≤ ((2 * (m - 2) * n : ℕ) : ℝ) := by
      exact_mod_cast hgreed
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m)] at h1
    push_cast at h1; exact h1
  have hex_pos : (0 : ℝ) < (bipartiteExtremalNumberSymm n T : ℝ) := by
    classical
    have hedge : 2 ≤ #T.edgeFinset := by
      have hc := hT.card_edgeFinset
      rw [Fintype.card_fin] at hc
      omega
    have hdeg : ∀ w : Fin m, T.degree w - 1 ≤ n := fun w ↦ by
      have hw := T.degree_lt_card_verts w
      rw [Fintype.card_fin] at hw
      omega
    have hlb := bipartiteExtremalNumberSymm_ge_self_of_two_le_edges hedge hdeg
    exact Nat.cast_pos.mpr (by omega)
  calc (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (((m : ℝ) - 2) * (n : ℝ))
      = 2 * ((bipartiteConnectedExtremalNumberSymm n T : ℝ) /
          (2 * ((m : ℝ) - 2) * (n : ℝ))) := by
          field_simp [hm2, ne_of_gt hn_pos]
    _ ≤ 2 * ((bipartiteConnectedExtremalNumberSymm n T : ℝ) /
          (bipartiteExtremalNumberSymm n T : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hex_pos hgreed_r) (by norm_num)

/-- **Theorem 12, numerical lower bound on $\gamma_{b \leftrightarrow c}$**:
`1035 / 10000 ≤ gammaBToC`. -/
theorem gammaBToC_ge_1035_div_10000 : (1035 : ℝ) / 10000 ≤ gammaBToC := by
  have hb_u : ∀ {k : ℕ}, 3 ≤ k →
      BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ∧
      0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ∧
      sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ≤ 1 := fun {k} hk ↦
    sInf_tree_bounds (fun {m} T ↦ gammaBToCTree T)
      (fun {_} _ T _ ↦ gammaBToCTree_nonneg T) (fun {_} _ T _ ↦ gammaBToCTree_le_one T) hk
  have hb_c : ∀ {k : ℕ}, 3 ≤ k →
      BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ∧
      0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ∧
      sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ≤ 2 := fun {k} hk ↦
    sInf_tree_bounds (fun {m} T ↦ gammaBCTree T) gammaBCTree_nonneg gammaBCTree_le_two hk
  have h1 : gammaBC ≤ 2 * gammaBToC := by
    have hseq : ∀ᶠ (k : ℕ) in atTop,
        sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ≤
          2 * sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } :=
      (eventually_ge_atTop (3 : ℕ)).mono fun (k : ℕ) hk ↦ by
        rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
        refine le_csInf ⟨gammaBToCTree (pathGraph k),
          ⟨k, ⟨pathGraph k, le_rfl, isTree_pathGraph.mpr (by omega)⟩⟩, rfl⟩
          fun r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, hEq⟩ ↦ ?_
        subst hEq; rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
        exact (csInf_le (hb_c hk).1 ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, rfl⟩).trans
          (gammaBCTree_le_two_mul_gammaBToCTree (hk.trans hm_ge) hT)
    have hu_lo : ∀ᶠ (k : ℕ) in atTop,
        0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } :=
      (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (hb_u hk).2.1
    have hu_hi : ∀ᶠ (k : ℕ) in atTop,
        sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ≤ 1 :=
      (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (hb_u hk).2.2
    have h_bdd_hi : Filter.IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
        2 * sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r }) :=
      ⟨2, hu_hi.mono fun k hk ↦ mul_le_of_le_one_right (by norm_num) hk⟩
    calc gammaBC ≤ Filter.liminf (fun k : ℕ ↦
          2 * sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r }) atTop :=
          Filter.liminf_le_liminf hseq
            ⟨0, (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (hb_c hk).2.1⟩
            h_bdd_hi.isCoboundedUnder_ge
      _ = 2 * gammaBToC := liminf_const_mul_of_pos (B := 1) (by norm_num : (0 : ℝ) < 2) hu_lo hu_hi
  linarith [gammaBC_ge_207_div_1000]

end Theorem12

end Papers.arxiv_2502_09052
