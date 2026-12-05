module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2512_17071.FiniteCirculations

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Walk Sums, Rational Approximation, and the Rational Net `ℬ_n`

Formalizes the finite-graph rational net construction of Kun–Tóth (`arXiv:2512.17071`,
Section 3.3.1, `subsec:construction`):
1. Directed walk sums (`walkSum`), behavior under concatenation, reversal, gradients, and
   rational-to-real casts.
2. Orthogonality of finite circulations to gradients (`sum_finiteEdgeInner_circ_grad_eq_zero`)
   and nonzero closed-walk detection (`exists_closedWalk_walkSum_ne_zero_of_circ`).
3. Rational approximation inside rational linear subspaces (`exists_rat_approx_of_linear_eqs`).
4. Existence of the finite rational net `ℬ_n` (`exists_rat_net`) with common denominator `D_n`,
   bound `M_n`, orthogonality to `α`, two sign-changing gradients per vertex, and a nonzero
   rational circulation `b₀`.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section WalkSums

/-- Sum of an edge function `f : V × V → R` along the directed edges of a graph walk. -/
def walkSum {V R : Type*} [AddCommMonoid R] {H : SimpleGraph V} (f : V × V → R) :
    ∀ {u v : V}, H.Walk u v → R
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => f (u, v) + walkSum f p

@[simp] lemma walkSum_nil {V R : Type*} [AddCommMonoid R] {H : SimpleGraph V}
    (f : V × V → R) (u : V) : walkSum f (SimpleGraph.Walk.nil : H.Walk u u) = 0 := by rfl

@[simp] lemma walkSum_cons {V R : Type*} [AddCommMonoid R] {H : SimpleGraph V}
    (f : V × V → R) {u v w : V} (h : H.Adj u v) (p : H.Walk v w) :
    walkSum f (SimpleGraph.Walk.cons h p) = f (u, v) + walkSum f p := by rfl

@[simp] lemma walkSum_append {V R : Type*} [AddCommMonoid R] {H : SimpleGraph V}
    (f : V × V → R) {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    walkSum f (p.append q) = walkSum f p + walkSum f q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

@[simp] lemma walkSum_copy {V R : Type*} [AddCommMonoid R] {H : SimpleGraph V}
    (f : V × V → R) {u v u' v' : V} (p : H.Walk u v) (hu : u = u') (hv : v = v') :
    walkSum f (p.copy hu hv) = walkSum f p := by subst_vars; rfl

private lemma walkSum_reverseAux {V R : Type*} [AddCommGroup R] {H : SimpleGraph V}
    {f : V × V → R} (hf : ∀ u v, H.Adj u v → f (v, u) = -f (u, v))
    {u v w : V} (p : H.Walk u v) (q : H.Walk u w) :
    walkSum f (p.reverseAux q) = walkSum f q - walkSum f p := by
  induction p generalizing w with
  | nil => simp [SimpleGraph.Walk.reverseAux]
  | cons h _ ih =>
    rw [SimpleGraph.Walk.reverseAux, ih (SimpleGraph.Walk.cons h.symm q), walkSum_cons,
      walkSum_cons, hf _ _ h]; abel

/-- Reversing a walk negates `walkSum` when the edge function is antisymmetric on edges. -/
lemma walkSum_reverse {V R : Type*} [AddCommGroup R] {H : SimpleGraph V}
    {f : V × V → R} (hf : ∀ u v, H.Adj u v → f (v, u) = -f (u, v))
    {u v : V} (w : H.Walk u v) : walkSum f w.reverse = -walkSum f w := by
  rw [SimpleGraph.Walk.reverse, walkSum_reverseAux hf w .nil, walkSum_nil, zero_sub]

/-- Telescoping identity: `walkSum` of a vertex-potential gradient equals the endpoint
difference. -/
lemma walkSum_grad {V R : Type*} [AddCommGroup R] {H : SimpleGraph V} (φ : V → R)
    {u v : V} (w : H.Walk u v) : walkSum (fun p ↦ φ p.2 - φ p.1) w = φ v - φ u := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

/-- Rational `walkSum` commutes with coercion to `ℝ`. -/
lemma walkSum_rat_cast {V : Type*} {H : SimpleGraph V} (f : V × V → ℚ)
    {u v : V} (w : H.Walk u v) : ((walkSum f w : ℚ) : ℝ) = walkSum (fun p ↦ (f p : ℝ)) w := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

end WalkSums

section CirculationOrthogonality

/-- Any finite-graph circulation is orthogonal to every vertex-potential gradient in
`finiteEdgeInner`. -/
theorem sum_finiteEdgeInner_circ_grad_eq_zero {V : Type*} [Fintype V] {H : SimpleGraph V}
    {α : V × V → ℝ} (φ : V → ℝ) (hα : IsFiniteCirculation H α) :
    finiteEdgeInner H α (fun p ↦ φ p.2 - φ p.1) = 0 := by
  classical
  obtain ⟨hα_symm, hα_sum⟩ := isFiniteCirculation_iff.mp hα
  have h2 : (∑ u : V, ∑ v : V, if H.Adj u v then α (u, v) * φ u else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by
      have hrow : (∑ v : V, if H.Adj u v then α (u, v) * φ u else 0) =
          finiteVertexSum H α u * φ u := by
        rw [finiteVertexSum_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      rw [hrow, hα_sum u, zero_mul]
  have h1 : (∑ u : V, ∑ v : V, if H.Adj u v then α (u, v) * φ v else 0) = 0 := by
    have hneg : (∑ u : V, ∑ v : V, if H.Adj u v then α (u, v) * φ v else 0) =
        -(∑ v : V, ∑ u : V, if H.Adj v u then α (v, u) * φ v else 0) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases huv : H.Adj u v
      · simp [huv, huv.symm, hα_symm u v huv]
      · have hvu : ¬H.Adj v u := fun h ↦ huv h.symm; simp [huv, hvu]
    rw [hneg, h2, neg_zero]
  rw [finiteEdgeInner_def, div_eq_zero_iff]; left
  calc (∑ u : V, ∑ v : V, if H.Adj u v then α (u, v) * (φ v - φ u) else 0)
      = (∑ u : V, ∑ v : V, if H.Adj u v then α (u, v) * φ v else 0) -
          (∑ u : V, ∑ v : V, if H.Adj u v then α (u, v) * φ u else 0) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    _ = 0 := by rw [h1, h2, sub_self]

/-- A nonzero circulation on a connected finite graph has nonzero `walkSum` along some closed
walk starting and ending at any prescribed base vertex `u₀`. -/
theorem exists_closedWalk_walkSum_ne_zero_of_circ {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) {γ : V × V → ℝ} (hγ : IsFiniteCirculation H γ)
    (hnz : ∃ a b : V, H.Adj a b ∧ γ (a, b) ≠ 0) (u₀ : V) :
    ∃ c : H.Walk u₀ u₀, walkSum γ c ≠ 0 := by
  classical
  have ⟨hγ_symm, _⟩ := isFiniteCirculation_iff.mp hγ
  by_contra hnone; push Not at hnone
  let p : ∀ v : V, H.Walk u₀ v := fun v ↦ (hconn u₀ v).some
  let φ : V → ℝ := fun v ↦ walkSum γ (p v)
  have hgrad : ∀ u v : V, H.Adj u v → γ (u, v) = φ v - φ u := fun u v huv ↦ by
    have hc := hnone ((p u).append (.cons huv (p v).reverse))
    simp only [walkSum_append, walkSum_cons, walkSum_reverse hγ_symm] at hc; linarith
  have hinner_zero : finiteEdgeInner H γ γ = 0 := by
    have heq : finiteEdgeInner H γ γ = finiteEdgeInner H γ (fun q ↦ φ q.2 - φ q.1) := by
      simp only [finiteEdgeInner_def]; congr 1
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with huv <;> [rw [hgrad u v huv]; rfl]
    rw [heq]; exact sum_finiteEdgeInner_circ_grad_eq_zero φ hγ
  rcases hnz with ⟨a, b, hab, hne⟩
  have hdir_pos : 0 < dirEdgeCount H := by
    rw [dirEdgeCount_eq_ncard_adjSet]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨(a, b), hab⟩
  have hsum_pos : 0 < ∑ u : V, ∑ v : V, if H.Adj u v then γ (u, v) * γ (u, v) else 0 :=
    Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs <;> [exact mul_self_nonneg _; exact le_rfl]) ⟨a, Finset.mem_univ a,
      Finset.sum_pos' (fun v _ ↦ by split_ifs <;> [exact mul_self_nonneg _; exact le_rfl])
        ⟨b, Finset.mem_univ b, by simpa [hab] using mul_self_pos.mpr hne⟩⟩
  have hinner_pos : 0 < finiteEdgeInner H γ γ := by
    rw [finiteEdgeInner_def]; exact div_pos hsum_pos (Nat.cast_pos.mpr hdir_pos)
  linarith

end CirculationOrthogonality

section RationalLinearApprox

/-- Any real solution to a finite list of rational homogeneous linear equations can be
arbitrarily well approximated in `ℓ^∞` by a rational solution to the same equations. -/
theorem exists_rat_approx_of_linear_eqs {E : Type*} [Fintype E] (eqs : List (E → ℚ))
    (y : E → ℝ) (hy : ∀ f ∈ eqs, ∑ e : E, (f e : ℝ) * y e = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : E → ℚ, (∀ f ∈ eqs, ∑ e : E, f e * q e = 0) ∧ ∀ e : E, |(q e : ℝ) - y e| < δ := by
  induction eqs generalizing δ with
  | nil =>
    have hex : ∀ e : E, ∃ r : ℚ, |(r : ℝ) - y e| < δ := fun e ↦ by
      obtain ⟨r, _, _⟩ := exists_rat_btwn (show y e - δ < y e + δ by linarith)
      exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hex; exact ⟨q, fun _ hmem ↦ by simp at hmem, hq⟩
  | cons f rest ih =>
    have hy_f : ∑ e : E, (f e : ℝ) * y e = 0 := hy f List.mem_cons_self
    have hy_rest : ∀ g ∈ rest, ∑ e : E, (g e : ℝ) * y e = 0 :=
      fun g hg ↦ hy g (List.mem_cons_of_mem f hg)
    by_cases hker :
        ∀ q : E → ℚ, (∀ g ∈ rest, ∑ e : E, g e * q e = 0) → ∑ e : E, f e * q e = 0
    · obtain ⟨q, hq_rest, hq_approx⟩ := ih hy_rest hδ
      exact ⟨q, fun g hg ↦ (List.mem_cons.mp hg).elim (fun h ↦ h ▸ hker q hq_rest)
        (hq_rest g), hq_approx⟩
    · push Not at hker
      obtain ⟨q', hq'_rest, hq'_ne⟩ := hker
      let s : ℚ := ∑ e : E, f e * q' e; let q₀ : E → ℚ := fun e ↦ q' e / s
      have hsum_q₀ : ∀ c : E → ℚ, ∑ e : E, c e * q₀ e = (∑ e : E, c e * q' e) * s⁻¹ := fun c ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by dsimp only [q₀]; ring
      have hq₀_rest : ∀ g ∈ rest, ∑ e : E, g e * q₀ e = 0 := fun g hg ↦ by
        rw [hsum_q₀, hq'_rest g hg, zero_mul]
      have hq₀_f : ∑ e : E, f e * q₀ e = 1 := by rw [hsum_q₀]; exact mul_inv_cancel₀ hq'_ne
      let C₀ : ℝ := ∑ e : E, |(q₀ e : ℝ)|; let C_f : ℝ := ∑ e : E, |(f e : ℝ)|
      have hCf : 0 ≤ C_f := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      let D : ℝ := 1 + C₀ * C_f; have hD_pos : 0 < D := by positivity
      let δ₁ : ℝ := δ / D; have hδ₁_pos : 0 < δ₁ := div_pos hδ hD_pos
      obtain ⟨q₁, hq₁_rest, hq₁_approx⟩ := ih hy_rest hδ₁_pos
      let r : ℚ := ∑ e : E, f e * q₁ e; let q : E → ℚ := fun e ↦ q₁ e - r * q₀ e
      refine ⟨q, fun g hg ↦ ?_, fun e ↦ ?_⟩
      · have hg_comb : ∀ c : E → ℚ, ∑ e : E, c e * q e =
            (∑ e : E, c e * q₁ e) - r * (∑ e : E, c e * q₀ e) := fun c ↦ by
          simp_rw [q, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun e _ ↦ by ring
        rcases List.mem_cons.mp hg with rfl | hmem
        · rw [hg_comb g, hq₀_f, mul_one, sub_self]
        · rw [hg_comb g, hq₁_rest g hmem, hq₀_rest g hmem, mul_zero, sub_zero]
      · have hr_eq : (r : ℝ) = ∑ e' : E, (f e' : ℝ) * ((q₁ e' : ℝ) - y e') := by
          rw [show (r : ℝ) = (∑ e' : E, (f e' : ℝ) * (q₁ e' : ℝ)) - 0 by
            simp only [r, Rat.cast_sum, Rat.cast_mul, sub_zero], ← hy_f,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e' _ ↦ by ring
        have hr_le : |(r : ℝ)| ≤ C_f * δ₁ := by
          dsimp only [C_f]; rw [hr_eq, Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e' _ ↦ ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq₁_approx e').le (abs_nonneg _)
        have hmul_le : |(r : ℝ) * (q₀ e : ℝ)| ≤ C_f * δ₁ * C₀ := by
          rw [abs_mul]
          exact mul_le_mul hr_le
            (Finset.single_le_sum (fun e' _ ↦ abs_nonneg (q₀ e' : ℝ)) (Finset.mem_univ e))
            (abs_nonneg _) (mul_nonneg hCf hδ₁_pos.le)
        calc |(q e : ℝ) - y e|
            = |((q₁ e : ℝ) - y e) - (r : ℝ) * (q₀ e : ℝ)| := by
              congr 1; simp only [q, Rat.cast_sub, Rat.cast_mul]; ring
          _ ≤ |(q₁ e : ℝ) - y e| + |(r : ℝ) * (q₀ e : ℝ)| := abs_sub _ _
          _ < δ₁ + C_f * δ₁ * C₀ := add_lt_add_of_lt_of_le (hq₁_approx e) hmul_le
          _ = δ := by dsimp only [δ₁, D]; field_simp [hD_pos.ne']

end RationalLinearApprox

section RationalNetConstruction

private abbrev PosEdge {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) : Type _ :=
  {p : V × V // G.Adj p.1 p.2 ∧ lt p.1 p.2}

private noncomputable def symmExt {V R : Type*} [Neg R] [Zero R] (G : SimpleGraph V)
    {lt : V → V → Prop} (q : PosEdge G lt → R) (p : V × V) : R := by
  classical
  exact if h₁ : G.Adj p.1 p.2 ∧ lt p.1 p.2 then q ⟨p, h₁⟩
    else if h₂ : G.Adj p.2 p.1 ∧ lt p.2 p.1 then -q ⟨(p.2, p.1), h₂⟩ else 0

private lemma symmExt_of_pos {V R : Type*} [Neg R] [Zero R] {G : SimpleGraph V}
    {lt : V → V → Prop} (q : PosEdge G lt → R) {u v : V} (huv : G.Adj u v) (hlt : lt u v) :
    symmExt G q (u, v) = q ⟨(u, v), huv, hlt⟩ := by classical simp [symmExt, huv, hlt]

private lemma symmExt_of_neg {V R : Type*} [Neg R] [Zero R] {G : SimpleGraph V}
    {lt : V → V → Prop} (hlt_asym : ∀ u v, lt u v → ¬lt v u) (q : PosEdge G lt → R)
    {u v : V} (huv : G.Adj u v) (hlt : lt v u) :
    symmExt G q (u, v) = -q ⟨(v, u), huv.symm, hlt⟩ := by
  classical
  have hnot : ¬(G.Adj u v ∧ lt u v) := fun h ↦ hlt_asym v u hlt h.2
  simp [symmExt, hnot, huv.symm, hlt]

private lemma symmExt_antisymm {V R : Type*} [AddGroup R] {G : SimpleGraph V}
    {lt : V → V → Prop} (hlt_asym : ∀ u v, lt u v → ¬lt v u)
    (hlt_tot : ∀ u v, G.Adj u v → lt u v ∨ lt v u) (q : PosEdge G lt → R)
    {u v : V} (huv : G.Adj u v) : symmExt G q (v, u) = -symmExt G q (u, v) := by
  rcases hlt_tot u v huv with hlt | hlt
  · rw [symmExt_of_pos q huv hlt, symmExt_of_neg hlt_asym q huv.symm hlt]
  · rw [symmExt_of_neg hlt_asym q huv hlt, symmExt_of_pos q huv.symm hlt, neg_neg]

private lemma symmExt_not_adj {V R : Type*} [Neg R] [Zero R] {G : SimpleGraph V}
    {lt : V → V → Prop} (q : PosEdge G lt → R) {u v : V} (huv : ¬G.Adj u v) :
    symmExt G q (u, v) = 0 := by
  classical have hvu : ¬G.Adj v u := fun h ↦ huv h.symm; simp [symmExt, huv, hvu]

private lemma symmExt_add {V : Type*} {G : SimpleGraph V} {lt : V → V → Prop}
    (q₁ q₂ : PosEdge G lt → ℚ) (p : V × V) :
    symmExt G (q₁ + q₂) p = symmExt G q₁ p + symmExt G q₂ p := by
  classical simp only [symmExt, Pi.add_apply]; split_ifs <;> ring

private lemma symmExt_smul {V : Type*} {G : SimpleGraph V} {lt : V → V → Prop}
    (c : ℚ) (q : PosEdge G lt → ℚ) (p : V × V) :
    symmExt G (c • q) p = c * symmExt G q p := by
  classical simp only [symmExt, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma abs_symmExt_le_rat {V : Type*} {G : SimpleGraph V} {lt : V → V → Prop}
    (hlt_asym : ∀ u v, lt u v → ¬lt v u) (hlt_tot : ∀ u v, G.Adj u v → lt u v ∨ lt v u)
    (q : PosEdge G lt → ℚ) {C : ℚ} (hC : ∀ e, |q e| ≤ C) {u v : V} (huv : G.Adj u v) :
    |symmExt G q (u, v)| ≤ C := by
  rcases hlt_tot u v huv with hlt | hlt
  · rw [symmExt_of_pos q huv hlt]; exact hC _
  · rw [symmExt_of_neg hlt_asym q huv hlt, abs_neg]; exact hC _

private lemma sum_adj_eq_two_mul_posEdge {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) {lt : V → V → Prop} [DecidableRel G.Adj] [DecidableRel lt]
    (hlt_asym : ∀ u v, lt u v → ¬lt v u) (hlt_tot : ∀ u v, G.Adj u v → lt u v ∨ lt v u)
    (F : V × V → M) (hF : ∀ u v, G.Adj u v → F (v, u) = F (u, v)) :
    (∑ u : V, ∑ v : V, if G.Adj u v then F (u, v) else 0) =
      2 • ∑ e : PosEdge G lt, F e.1 := by
  classical
  have hsplit : ∀ u v : V, (if G.Adj u v then F (u, v) else 0) =
      (if G.Adj u v ∧ lt u v then F (u, v) else 0) +
        (if G.Adj v u ∧ lt v u then F (v, u) else 0) := fun u v ↦ by
    by_cases huv : G.Adj u v
    · rcases hlt_tot u v huv with h | h <;>
        simp [huv, huv.symm, h, hlt_asym _ _ h, hF u v huv]
    · have hvu : ¬G.Adj v u := fun h ↦ huv h.symm; simp [huv, hvu]
  have hpos : (∑ u : V, ∑ v : V, if G.Adj u v ∧ lt u v then F (u, v) else 0) =
      ∑ e : PosEdge G lt, F e.1 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact (Finset.sum_bij (fun e _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  calc (∑ u : V, ∑ v : V, if G.Adj u v then F (u, v) else 0)
      = (∑ u : V, ∑ v : V, if G.Adj u v ∧ lt u v then F (u, v) else 0) +
          (∑ u : V, ∑ v : V, if G.Adj v u ∧ lt v u then F (v, u) else 0) := by
        simp_rw [hsplit, Finset.sum_add_distrib]
    _ = 2 • ∑ e : PosEdge G lt, F e.1 := by
        rw [Finset.sum_comm (f := fun u v ↦ if G.Adj v u ∧ lt v u then F (v, u) else 0),
          hpos, two_nsmul]

private lemma sum_finiteVertexSum_eq_zero {V : Type*} [Fintype V] (H : SimpleGraph V)
    {g : V × V → ℝ} (hg : ∀ u v, H.Adj u v → g (v, u) = -g (u, v)) :
    ∑ u : V, finiteVertexSum H g u = 0 := by
  classical
  have hS : (∑ u : V, ∑ v : V, if H.Adj u v then g (u, v) else 0) =
      -(∑ u : V, ∑ v : V, if H.Adj u v then g (u, v) else 0) := by
    calc (∑ u : V, ∑ v : V, if H.Adj u v then g (u, v) else 0)
        = ∑ v : V, ∑ u : V, if H.Adj u v then g (u, v) else 0 := Finset.sum_comm
      _ = -(∑ v : V, ∑ u : V, if H.Adj v u then g (v, u) else 0) := by
          simp_rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huv : H.Adj u v
          · simp [huv, huv.symm, hg u v huv]
          · have hvu : ¬H.Adj v u := fun h ↦ huv h.symm; simp [huv, hvu]
  simpa [finiteVertexSum_def] using (by linarith :
    ∑ u : V, ∑ v : V, (if H.Adj u v then g (u, v) else 0) = 0)

private lemma finiteEdgeInner_symmExt_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) {lt : V → V → Prop} [DecidableRel G.Adj] [DecidableRel lt]
    (hlt_asym : ∀ u v, lt u v → ¬lt v u) (hlt_tot : ∀ u v, G.Adj u v → lt u v ∨ lt v u)
    {α : V × V → ℝ} (hα_symm : ∀ u v, G.Adj u v → α (v, u) = -α (u, v))
    (q : PosEdge G lt → ℚ) (hq : ∑ e : PosEdge G lt, α e.1 * (q e : ℝ) = 0) :
    finiteEdgeInner G α (fun p ↦ ((symmExt G q p : ℚ) : ℝ)) = 0 := by
  have hF : ∀ u v, G.Adj u v → α (v, u) * ((symmExt G q (v, u) : ℚ) : ℝ) =
      α (u, v) * ((symmExt G q (u, v) : ℚ) : ℝ) := fun u v huv ↦ by
    rw [hα_symm u v huv, symmExt_antisymm hlt_asym hlt_tot q huv, Rat.cast_neg, neg_mul_neg]
  have hsum := sum_adj_eq_two_mul_posEdge G hlt_asym hlt_tot
    (fun p ↦ α p * ((symmExt G q p : ℚ) : ℝ)) hF
  have hpos_eq : (∑ e : PosEdge G lt, α e.1 * ((symmExt G q e.1 : ℚ) : ℝ)) =
      ∑ e : PosEdge G lt, α e.1 * (q e : ℝ) :=
    Finset.sum_congr rfl fun e _ ↦ by rw [symmExt_of_pos q e.2.1 e.2.2]
  rw [finiteEdgeInner_def, div_eq_zero_iff]; left
  calc _ = 2 • ∑ e : PosEdge G lt, α e.1 * ((symmExt G q e.1 : ℚ) : ℝ) := by convert hsum
    _ = 0 := by rw [nsmul_eq_mul, Nat.cast_ofNat, hpos_eq, hq, mul_zero]

private lemma exists_common_denom {α β : Type*} [Finite α] [Finite β] (f : α → β → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ a b, ∃ z : ℤ, f a b = (z : ℚ) / (D : ℚ) := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  let D : ℕ := ∏ a : α, ∏ b : β, (f a b).den
  have hD : 0 < D := Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b _ ↦ (f a b).pos
  refine ⟨D, hD, fun a b ↦ ?_⟩
  have hdvd : (f a b).den ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ (f a x).den) (Finset.mem_univ b))
      (Finset.dvd_prod_of_mem (fun x ↦ ∏ y : β, (f x y).den) (Finset.mem_univ a))
  rcases hdvd with ⟨m, hm⟩
  have hden_ne : ((f a b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f a b).den_nz
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left (hm ▸ hD)).ne'
  refine ⟨(f a b).num * (m : ℤ), ?_⟩
  conv_lhs => rw [← (f a b).num_div_den]
  push_cast [hm]; field_simp [hden_ne, hm_ne]

/-- Constructs the finite rational net `ℬ_n` on a connected `d`-regular graph (`d ≥ 3`)
orthogonal to `k` given rational circulations (`2k < (d - 2)|V| + 2`), satisfying all boundedness,
common-denominator, per-vertex gradient, nonzero-circulation, and `ε/2`-net requirements. -/
theorem exists_rat_net {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hconn : G.Connected) {d k : ℕ} (hd : 3 ≤ d) (hreg : ∀ u : V, (G.neighborSet u).ncard = d)
    (α : Fin k → V × V → ℚ) (hα : ∀ i : Fin k, IsFiniteCirculation G (fun p ↦ (α i p : ℝ)))
    (hk : 2 * k < (d - 2) * Fintype.card V + 2) {M_n : ℕ} (hM : 1 ≤ M_n) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (D_n : ℕ) (β : Fin N → V × V → ℚ) (b₀ : Fin N),
      2 ≤ N ∧
      0 < D_n ∧
      (∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) ∧
      (∀ b u v, ¬G.Adj u v → β b (u, v) = 0) ∧
      (∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)) ∧
      (∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) ∧
      (∀ b i, finiteEdgeInner G (fun p ↦ (α i p : ℝ)) (fun p ↦ (β b p : ℝ)) = 0) ∧
      (∀ x : V, ∃ b₁ b₂ : Fin N, b₁ ≠ b₂ ∧
        (∃ v₁, G.Adj x v₁ ∧ 0 < β b₁ (x, v₁)) ∧
        (∃ v₂, G.Adj x v₂ ∧ β b₁ (x, v₂) < 0) ∧
        (∃ v₃, G.Adj x v₃ ∧ 0 < β b₂ (x, v₃)) ∧
        (∃ v₄, G.Adj x v₄ ∧ β b₂ (x, v₄) < 0)) ∧
      (∀ u : V, ∃ c : G.Walk u u, walkSum (β b₀) c ≠ 0) ∧
      (∀ w : V × V → ℝ,
        (∀ u v, G.Adj u v → w (v, u) = -w (u, v)) →
        (∀ i : Fin k, finiteEdgeInner G (fun p ↦ (α i p : ℝ)) w = 0) →
        (∀ u v, G.Adj u v → |w (u, v)| ≤ (M_n : ℝ)) →
        ∃ b : Fin N, finiteEdgeNorm G (fun p ↦ (β b p : ℝ) - w p) < ε / 2) := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let lt : V → V → Prop := fun u v ↦ (eV u).1 < (eV v).1
  have hlt_asym : ∀ u v, lt u v → ¬lt v u := fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2
  have hlt_tot : ∀ u v, G.Adj u v → lt u v ∨ lt v u := fun u v huv ↦
    Nat.lt_or_gt.mp fun h ↦ G.ne_of_adj huv (eV.injective (Fin.ext h))
  let E_pos := PosEdge G lt
  have hneigh_card : ∀ u : V, (Finset.univ.filter fun v : V ↦ G.Adj u v).card = d := fun u ↦ by
    have hu : G.neighborSet u = ((Finset.univ.filter fun v : V ↦ G.Adj u v) : Set V) := by
      ext v; simp [SimpleGraph.mem_neighborSet]
    rw [← hreg u, hu, Set.ncard_coe_finset]
  have hdir : dirEdgeCount G = d * Fintype.card V := dirEdgeCount_eq_mul_of_regular G hreg
  have hcard_pos : 2 * Fintype.card E_pos = d * Fintype.card V := by
    have hsum := sum_adj_eq_two_mul_posEdge G hlt_asym hlt_tot (fun _ ↦ (1 : ℕ)) (fun _ _ _ ↦ rfl)
    have hlhs : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℕ) else 0) = d * Fintype.card V := by
      simp_rw [← Finset.card_filter, hneigh_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    rw [hlhs, show (2 • ∑ _e : E_pos, (1 : ℕ)) = 2 * Fintype.card E_pos by simp] at hsum
    exact hsum.symm
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  have hdir_pos : 0 < dirEdgeCount G := by rw [hdir]; positivity
  -- Part 1: rational ε/2-net on grid centers
  have hM_real_pos : (0 : ℝ) < (M_n : ℝ) := Nat.cast_pos.mpr hM
  let η : ℝ := min (1 / 2) (ε / (16 * (M_n : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_mul_M : η * (M_n : ℝ) ≤ ε / 16 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_real_pos.le).trans_eq
      (by field_simp [hM_real_pos.ne'])
  have h1mη_pos : 0 < 1 - η := by linarith [min_le_left (1 / 2) (ε / (16 * (M_n : ℝ)))]
  have h1mη_le : 1 - η ≤ 1 := by linarith
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (8 * (M_n : ℝ) / ε)
  let L_grid : ℕ := L₀ + 1
  have hL_real_pos : (0 : ℝ) < (L_grid : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos L₀)
  have hgrid_step : (M_n : ℝ) / (L_grid : ℝ) < ε / 8 := by
    have hlt : 8 * (M_n : ℝ) / ε < (L_grid : ℝ) :=
      hL₀.trans (by exact_mod_cast Nat.lt_succ_self L₀)
    rw [div_lt_iff₀ hε] at hlt; rw [div_lt_div_iff₀ hL_real_pos (by norm_num)]; linarith
  let N_grid : ℕ := 2 * L_grid + 1
  let center : Fin N_grid → ℝ := fun j ↦ -(M_n : ℝ) + (j : ℝ) * ((M_n : ℝ) / (L_grid : ℝ))
  let IsGoodGrid : (E_pos → Fin N_grid) → Prop := fun g ↦
    ∃ y : E_pos → ℝ, (∀ i : Fin k, ∑ e : E_pos, (α i e.1 : ℝ) * y e = 0) ∧
      (∀ e : E_pos, |y e| ≤ (1 - η) * (M_n : ℝ)) ∧
      (∀ e : E_pos, |y e - center (g e)| ≤ (M_n : ℝ) / (L_grid : ℝ))
  let GoodGrid := {g : E_pos → Fin N_grid // IsGoodGrid g}
  let δ_approx : ℝ := min (η * (M_n : ℝ)) (ε / 8)
  have hδ_pos : 0 < δ_approx := lt_min (mul_pos hη_pos hM_real_pos) (by positivity)
  let eqs : List (E_pos → ℚ) := List.ofFn (fun i : Fin k ↦ fun e : E_pos ↦ α i e.1)
  have hnet_exists : ∀ g : GoodGrid, ∃ q : E_pos → ℚ,
      (∀ i : Fin k, ∑ e : E_pos, α i e.1 * q e = 0) ∧ (∀ e : E_pos, |q e| ≤ (M_n : ℚ)) ∧
      (∀ e : E_pos, |(q e : ℝ) - (Classical.choose g.2) e| < δ_approx) := fun g ↦ by
    let y_g := Classical.choose g.2; have hy_g := Classical.choose_spec g.2
    have hy_eqs : ∀ f ∈ eqs, ∑ e : E_pos, (f e : ℝ) * y_g e = 0 := fun f hf ↦ by
      dsimp only [eqs] at hf; rw [List.mem_ofFn'] at hf; rcases hf with ⟨i, rfl⟩; exact hy_g.1 i
    obtain ⟨q, hq_eqs, hq_approx⟩ := exists_rat_approx_of_linear_eqs eqs y_g hy_eqs hδ_pos
    refine ⟨q, fun i ↦ hq_eqs _ (by dsimp only [eqs]; rw [List.mem_ofFn']; exact ⟨i, rfl⟩),
      fun e ↦ ?_, hq_approx⟩
    have htri := abs_add_le ((q e : ℝ) - y_g e) (y_g e)
    rw [sub_add_cancel] at htri
    exact_mod_cast (show |(q e : ℝ)| ≤ (M_n : ℝ) by
      linarith [min_le_left (η * (M_n : ℝ)) (ε / 8), hy_g.2.1 e, hq_approx e])
  choose q_net hq_net_spec using hnet_exists
  let netFn : GoodGrid → V × V → ℚ := fun g ↦ symmExt G (q_net g)
  -- Part 2: two sign-changing gradients per vertex
  have hneigh_two : ∀ x : V, ∃ v₁ v₂ : V, G.Adj x v₁ ∧ G.Adj x v₂ ∧ v₁ ≠ v₂ := fun x ↦ by
    obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ :=
      Finset.one_lt_card_iff.mp (by rw [hneigh_card x]; omega)
    exact ⟨v₁, v₂, (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2, hne⟩
  choose v1 v2 hv12 using hneigh_two
  let gradPot : V → Fin 2 → V → ℚ := fun x j u ↦
    let c : ℚ := if j = 0 then 1 / 2 else 1 / 3
    if u = v1 x then c else if u = v2 x then -c else 0
  let gradFn : V × Fin 2 → V × V → ℚ := fun xj p ↦
    if G.Adj p.1 p.2 then gradPot xj.1 xj.2 p.2 - gradPot xj.1 xj.2 p.1 else 0
  -- Part 3: nonzero rational circulation b₀
  let u₀ : V := Classical.arbitrary V
  let T : (E_pos → ℚ) →ₗ[ℚ] (({u : V // u ≠ u₀} → ℚ) × (Fin k → ℚ)) :=
    { toFun := fun q ↦
        (fun u ↦ ∑ v : V, if G.Adj u.1 v then symmExt G q (u.1, v) else 0,
         fun i ↦ ∑ e : E_pos, α i e.1 * q e)
      map_add' := fun q₁ q₂ ↦ by
        ext u
        · simp only [Prod.fst_add, Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by
            split_ifs <;> [exact symmExt_add q₁ q₂ (u.1, v); ring]
        · simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by
        ext u
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by
            split_ifs <;> [exact symmExt_smul c q (u.1, v); ring]
        · simp [Finset.mul_sum, mul_left_comm] }
  have hfinrank_lt : Module.finrank ℚ (({u : V // u ≠ u₀} → ℚ) × (Fin k → ℚ)) <
      Module.finrank ℚ (E_pos → ℚ) := by
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    have hcard_ne : Fintype.card {u : V // u ≠ u₀} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl (fun u : V ↦ u = u₀)]; simp
    have hcard_mul : (d - 2) * Fintype.card V + 2 * Fintype.card V = d * Fintype.card V := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : 2 * (Fintype.card V - 1 + k) < 2 * Fintype.card E_pos := by
      rw [hcard_pos, ← hcard_mul]; omega
    rw [hcard_ne]; omega
  obtain ⟨f₀, hf₀_ker, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hfinrank_lt)
  obtain ⟨e₀, he₀_ne⟩ : ∃ e₀ : E_pos, f₀ e₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf₀_ne (funext h)
  let S_max : ℚ := Finset.univ.sup' ⟨e₀, Finset.mem_univ e₀⟩ (fun e ↦ |f₀ e|)
  have hS_pos : 0 < S_max :=
    lt_of_lt_of_le (abs_pos.mpr he₀_ne) (Finset.le_sup' (fun e ↦ |f₀ e|) (Finset.mem_univ e₀))
  let q₀ : E_pos → ℚ := ((M_n : ℚ) / S_max) • f₀
  let circFn : V × V → ℚ := symmExt G q₀
  -- Assemble ℬ_n
  let Idx := GoodGrid ⊕ (V × Fin 2) ⊕ Unit
  let N : ℕ := Fintype.card Idx
  let eIdx : Idx ≃ Fin N := Fintype.equivFin Idx
  let β : Fin N → V × V → ℚ := fun b ↦
    match eIdx.symm b with
    | .inl g => netFn g
    | .inr (.inl xj) => gradFn xj
    | .inr (.inr ()) => circFn
  let b₀ : Fin N := eIdx (.inr (.inr ()))
  have hN_ge : 2 ≤ N := by
    have : N = Fintype.card GoodGrid + (Fintype.card V * 2 + 1) := by
      simp [N, Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨D_n, hD_pos, hD_dvd⟩ := exists_common_denom β
  refine ⟨N, D_n, β, b₀, hN_ge, hD_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b u v huv; dsimp only [β]
    rcases eIdx.symm b with g | xj | _
    · exact symmExt_antisymm hlt_asym hlt_tot (q_net g) huv
    · simp only [gradFn, huv, huv.symm, ↓reduceIte]; ring
    · exact symmExt_antisymm hlt_asym hlt_tot q₀ huv
  · intro b u v huv; dsimp only [β]
    rcases eIdx.symm b with g | xj | _
    · exact symmExt_not_adj (q_net g) huv
    · simp only [gradFn, huv, ↓reduceIte]
    · exact symmExt_not_adj q₀ huv
  · intro b u v huv; dsimp only [β]
    rcases eIdx.symm b with g | xj | _
    · exact abs_symmExt_le_rat hlt_asym hlt_tot (q_net g) (hq_net_spec g).2.1 huv
    · have hc_le : ∀ w : V, |gradPot xj.1 xj.2 w| ≤ 1 / 2 := fun w ↦ by
        dsimp only [gradPot]; split_ifs <;> norm_num
      have hdiff : |gradFn xj (u, v)| ≤ 1 := by
        simp only [gradFn, huv, ↓reduceIte]
        exact (abs_sub _ _).trans (by linarith [hc_le v, hc_le u])
      exact hdiff.trans (by exact_mod_cast hM)
    · refine abs_symmExt_le_rat hlt_asym hlt_tot q₀ (fun e ↦ ?_) huv
      have hdiv : 0 ≤ (M_n : ℚ) / S_max := div_nonneg (Nat.cast_nonneg M_n) hS_pos.le
      calc |q₀ e| = ((M_n : ℚ) / S_max) * |f₀ e| := by
            simp only [q₀, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hdiv]
        _ ≤ ((M_n : ℚ) / S_max) * S_max := mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun x ↦ |f₀ x|) (Finset.mem_univ e)) hdiv
        _ = (M_n : ℚ) := div_mul_cancel₀ _ hS_pos.ne'
  · intro b u v _; exact hD_dvd b (u, v)
  · intro b i
    have hα_symm := (isFiniteCirculation_iff.mp (hα i)).1; dsimp only [β]
    rcases eIdx.symm b with g | xj | _
    · exact finiteEdgeInner_symmExt_eq_zero G hlt_asym hlt_tot hα_symm (q_net g)
        (by exact_mod_cast (hq_net_spec g).1 i)
    · have heq : finiteEdgeInner G (fun p ↦ (α i p : ℝ)) (fun p ↦ (gradFn xj p : ℝ)) =
          finiteEdgeInner G (fun p ↦ (α i p : ℝ))
            (fun p ↦ ((gradPot xj.1 xj.2 p.2 : ℝ) - (gradPot xj.1 xj.2 p.1 : ℝ))) := by
        simp only [finiteEdgeInner_def]; congr 1
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          split_ifs with huv <;> simp [gradFn, huv]
      rw [heq]
      exact sum_finiteEdgeInner_circ_grad_eq_zero (fun v ↦ (gradPot xj.1 xj.2 v : ℝ)) (hα i)
    · refine finiteEdgeInner_symmExt_eq_zero G hlt_asym hlt_tot hα_symm q₀ ?_
      have hf₀_orth : ∑ e : E_pos, α i e.1 * f₀ e = 0 := by
        simpa [T] using congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hf₀_ker)) i
      have hq₀_orth : ∑ e : E_pos, α i e.1 * q₀ e = 0 := by
        rw [show (∑ e : E_pos, α i e.1 * q₀ e) =
            ((M_n : ℚ) / S_max) * ∑ e : E_pos, α i e.1 * f₀ e by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_; dsimp [q₀]; ring,
          hf₀_orth, mul_zero]
      exact_mod_cast hq₀_orth
  · intro x
    let b₁ : Fin N := eIdx (.inr (.inl (x, 0))); let b₂ : Fin N := eIdx (.inr (.inl (x, 1)))
    have hne : b₁ ≠ b₂ := fun h ↦
      absurd (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (eIdx.injective h)))).2 (by decide)
    have hgrad_vals : ∀ j : Fin 2,
        0 < gradFn (x, j) (x, v1 x) ∧ gradFn (x, j) (x, v2 x) < 0 := fun j ↦ by
      obtain ⟨h1, h2, h12⟩ := hv12 x
      simp only [gradFn, gradPot, h1, h2, ↓reduceIte, G.ne_of_adj h1, G.ne_of_adj h2, h12.symm]
      split_ifs <;> constructor <;> norm_num
    refine ⟨b₁, b₂, hne,
      ⟨v1 x, (hv12 x).1, by simpa [β, b₁] using (hgrad_vals 0).1⟩,
      ⟨v2 x, (hv12 x).2.1, by simpa [β, b₁] using (hgrad_vals 0).2⟩,
      ⟨v1 x, (hv12 x).1, by simpa [β, b₂] using (hgrad_vals 1).1⟩,
      ⟨v2 x, (hv12 x).2.1, by simpa [β, b₂] using (hgrad_vals 1).2⟩⟩
  · intro u
    have hcirc : IsFiniteCirculation G (fun p ↦ (circFn p : ℝ)) := by
      have hsymm : ∀ a b, G.Adj a b → (circFn (b, a) : ℝ) = -(circFn (a, b) : ℝ) :=
        fun a b hab ↦ by exact_mod_cast symmExt_antisymm hlt_asym hlt_tot q₀ hab
      refine isFiniteCirculation_iff.mpr ⟨hsymm, fun v ↦ ?_⟩
      have hne_u0 : ∀ w : V, w ≠ u₀ → finiteVertexSum G (fun p ↦ (circFn p : ℝ)) w = 0 :=
        fun w hw ↦ by
          have hf₀_w : ∑ v' : V, (if G.Adj w v' then symmExt G f₀ (w, v') else 0) = 0 := by
            simpa [T] using congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hf₀_ker)) ⟨w, hw⟩
          have hq₀_w : ∑ v' : V, (if G.Adj w v' then circFn (w, v') else 0) = 0 := by
            calc (∑ v' : V, if G.Adj w v' then circFn (w, v') else 0)
                = ((M_n : ℚ) / S_max) *
                    ∑ v' : V, (if G.Adj w v' then symmExt G f₀ (w, v') else 0) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v' _ ↦ ?_
                  split_ifs <;> [exact symmExt_smul _ _ _; simp]
              _ = 0 := by rw [hf₀_w, mul_zero]
          rw [finiteVertexSum_def,
            show (∑ v' : V, if G.Adj w v' then (circFn (w, v') : ℝ) else 0) =
                ((∑ v' : V, if G.Adj w v' then circFn (w, v') else 0 : ℚ) : ℝ) by
              simp only [Rat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
                split_ifs <;> simp,
            hq₀_w, Rat.cast_zero]
      by_cases hv : v = u₀
      · subst hv
        have hsum0 := sum_finiteVertexSum_eq_zero G (g := fun p ↦ (circFn p : ℝ)) hsymm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
          Finset.sum_eq_zero fun w hw ↦ hne_u0 w (Finset.ne_of_mem_erase hw), add_zero] at hsum0
        exact hsum0
      · exact hne_u0 v hv
    have hnz : ∃ a b : V, G.Adj a b ∧ (circFn (a, b) : ℝ) ≠ 0 :=
      ⟨e₀.1.1, e₀.1.2, e₀.2.1, by
        rw [show circFn e₀.1 = ((M_n : ℚ) / S_max) * f₀ e₀ by
          simp [circFn, q₀, symmExt_of_pos q₀ e₀.2.1 e₀.2.2]]
        exact_mod_cast mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hS_pos.ne')
          he₀_ne⟩
    obtain ⟨c, hc⟩ := exists_closedWalk_walkSum_ne_zero_of_circ hconn hcirc hnz u
    exact ⟨c, fun hzero ↦ hc <| by
      rw [← walkSum_rat_cast circFn c, show circFn = β b₀ by simp [β, b₀], hzero, Rat.cast_zero]⟩
  · intro w hw_symm hw_orth hw_bound
    let w' : E_pos → ℝ := fun e ↦ (1 - η) * w e.1
    have hw'_orth : ∀ i : Fin k, ∑ e : E_pos, (α i e.1 : ℝ) * w' e = 0 := fun i ↦ by
      have hF : ∀ u v, G.Adj u v → (α i (v, u) : ℝ) * w (v, u) = (α i (u, v) : ℝ) * w (u, v) :=
        fun u v huv ↦ by rw [(isFiniteCirculation_iff.mp (hα i)).1 u v huv, hw_symm u v huv,
          neg_mul_neg]
      have h0 := hw_orth i
      rw [finiteEdgeInner_def,
        sum_adj_eq_two_mul_posEdge G hlt_asym hlt_tot (fun p ↦ (α i p : ℝ) * w p) hF,
        nsmul_eq_mul, Nat.cast_ofNat, div_eq_zero_iff] at h0
      have hpos0 : ∑ e : E_pos, (α i e.1 : ℝ) * w e.1 = 0 :=
        h0.elim (fun hm ↦ (mul_eq_zero.mp hm).resolve_left (by norm_num))
          (fun hm ↦ absurd hm (Nat.cast_ne_zero.mpr hdir_pos.ne'))
      simp_rw [w', mul_left_comm, ← Finset.mul_sum, hpos0, mul_zero]
    have hw'_bound : ∀ e : E_pos, |w' e| ≤ (1 - η) * (M_n : ℝ) := fun e ↦ by
      simp only [w', abs_mul, abs_of_nonneg h1mη_pos.le]
      exact mul_le_mul_of_nonneg_left (hw_bound e.1.1 e.1.2 e.2.1) h1mη_pos.le
    have hgrid_choose : ∀ e : E_pos, ∃ j : Fin N_grid,
        |w' e - center j| ≤ (M_n : ℝ) / (L_grid : ℝ) := fun e ↦ by
      rcases abs_le.mp ((hw'_bound e).trans (mul_le_of_le_one_left hM_real_pos.le h1mη_le)) with
        ⟨hlo_w, hhi_w⟩
      let t : ℝ := (w' e + (M_n : ℝ)) * (L_grid : ℝ) / (M_n : ℝ)
      have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (by linarith) hL_real_pos.le) hM_real_pos.le
      have ht_le : t ≤ ((2 * L_grid : ℕ) : ℝ) := by
        calc t ≤ (2 * (M_n : ℝ)) * (L_grid : ℝ) / (M_n : ℝ) := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hL_real_pos.le) hM_real_pos.le
          _ = ((2 * L_grid : ℕ) : ℝ) := by push_cast; field_simp [hM_real_pos.ne']
      have hstep_pos : 0 < (M_n : ℝ) / (L_grid : ℝ) := div_pos hM_real_pos hL_real_pos
      have ht_mul : t * ((M_n : ℝ) / (L_grid : ℝ)) = w' e + (M_n : ℝ) := by
        simp only [t]; field_simp [hM_real_pos.ne', hL_real_pos.ne']
      have hlo := mul_le_mul_of_nonneg_right (Nat.floor_le ht_nn) hstep_pos.le
      have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hstep_pos
      rw [ht_mul] at hlo hhi
      refine ⟨⟨Nat.floor t, Nat.lt_succ_of_le (Nat.floor_le_of_le ht_le)⟩,
        abs_le.mpr ⟨?_, ?_⟩⟩ <;> · simp only [center]; linarith
    choose g_idx hg_idx using hgrid_choose
    let g : GoodGrid := ⟨g_idx, ⟨w', hw'_orth, hw'_bound, hg_idx⟩⟩
    let b : Fin N := eIdx (.inl g); have hβ_eq : β b = netFn g := by simp [β, b]
    have hy_g_spec := Classical.choose_spec g.2
    have hpos_err : ∀ e : E_pos, |(q_net g e : ℝ) - w e.1| < 7 * ε / 16 := fun e ↦ by
      have h1 := lt_of_lt_of_le ((hq_net_spec g).2.2 e) (min_le_right _ _)
      have h2 := lt_of_le_of_lt (hy_g_spec.2.2 e) hgrid_step
      have h3 : |center (g_idx e) - w' e| < ε / 8 := by
        rw [abs_sub_comm]; exact lt_of_le_of_lt (hg_idx e) hgrid_step
      have h4 : |w' e - w e.1| ≤ ε / 16 := by
        rw [show w' e - w e.1 = -η * w e.1 by simp only [w']; ring, abs_mul, abs_neg,
          abs_of_nonneg hη_pos.le]
        exact (mul_le_mul_of_nonneg_left (hw_bound e.1.1 e.1.2 e.2.1) hη_pos.le).trans hη_mul_M
      linarith [abs_sub_le (q_net g e : ℝ) (Classical.choose g.2 e) (center (g_idx e)),
        abs_sub_le (q_net g e : ℝ) (center (g_idx e)) (w' e),
        abs_sub_le (q_net g e : ℝ) (w' e) (w e.1)]
    have hedge_err : ∀ u v : V, G.Adj u v → |(β b (u, v) : ℝ) - w (u, v)| ≤ 7 * ε / 16 :=
      fun u v huv ↦ by
        rw [hβ_eq]
        rcases hlt_tot u v huv with hlt | hlt
        · simpa [netFn, symmExt_of_pos (q_net g) huv hlt] using (hpos_err ⟨(u, v), huv, hlt⟩).le
        · rw [show (netFn g (u, v) : ℝ) = -(q_net g ⟨(v, u), huv.symm, hlt⟩ : ℝ) by
            simp [netFn, symmExt_of_neg hlt_asym (q_net g) huv hlt], hw_symm v u huv.symm,
            show -(q_net g ⟨(v, u), huv.symm, hlt⟩ : ℝ) - -w (v, u) =
              -((q_net g ⟨(v, u), huv.symm, hlt⟩ : ℝ) - w (v, u)) by ring, abs_neg]
          exact (hpos_err ⟨(v, u), huv.symm, hlt⟩).le
    have hsup :=
      (finiteEdgeSupNorm_le_iff (H := G) (f := fun p ↦ (β b p : ℝ) - w p) (by positivity)).mpr
        hedge_err
    exact ⟨b, (finiteEdgeNorm_le_finiteEdgeSupNorm G _).trans_lt (hsup.trans_lt (by linarith))⟩

end RationalNetConstruction

end Papers.arxiv_2512_17071
