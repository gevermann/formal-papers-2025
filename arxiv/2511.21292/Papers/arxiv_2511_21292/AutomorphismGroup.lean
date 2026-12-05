module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_21292.ExplicitAutomorphisms
public import Papers.arxiv_2511_21292.WeierstrassSemigroup

import TauCeti.Algebra.CharP.Lemmas

/-!
# Full Automorphism Group and Stabilizer of the Infinity Place of the Abdón–Torres Curve

Determines the stabilizer $G(P_\infty)$ of the infinity place $P_\infty$ of the Abdón–Torres
function field $h(y) = x^{2^n + 1}$ ($n \ge 2$, $\mathrm{char}(k) = 2$) directly from the
Riemann–Roch spaces $\mathcal{L}(2^{n-1} P_\infty)$ and $\mathcal{L}((2^n + 1) P_\infty)$ and the
linear independence of weighted monomials at $P_\infty$, and combines this stabilizer structure with
the global invariance of $P_\infty$ over $\mathbb{F}_{(2^n)^2}$ to prove that every
$k$-automorphism of $F$ is uniquely represented by an explicit triple $[a, b, c]$, that
$\mathrm{Aut}(F / k) \simeq N \rtimes C$ has order $(2^n + 1)(2^n)^3 / 2$, and that
$8 g(F)^2 < |\mathrm{Aut}(F / k)|$, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.exists_triple_apply_of_smul_inftyPlace_eq`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.exists_autOfTriple_of_smul_inftyPlace_eq`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.stabilizer_inftyPlace_eq_explicitAutSubgroup`:
  complete determination of the stabilizer of $P_\infty$ in $\mathrm{Aut}(F / k)$.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.explicitAutSubgroup_eq_top`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.exists_autOfTriple`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.existsUnique_autOfTriple`:
  equality $\mathrm{Aut}(F / k) = \mathrm{explicitAutSubgroup}$ and unique triple representation of
  every $k$-automorphism.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.natCard_aut`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.finite_aut`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.semidirectProductEquivAut`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.autToCyclicHom`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.ker_autToCyclicHom`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.normal_translationAutSubgroup`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.eight_mul_genus_sq_lt_natCard_aut`:
  order $(2^n + 1)(2^n)^3 / 2$, semidirect product isomorphism $N \rtimes C \simeq
  \mathrm{Aut}(F / k)$, projection homomorphism onto $C$ with kernel $N$, and large-automorphism
  bound $8 g(F)^2 < |\mathrm{Aut}(F / k)|$.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`):
  - Section 3.1, Proposition `\label{prop:stabilizer}` (`\label{prop:struct_stab}`, `L368–415`):
    `IsAbdonTorresCoordinates.exists_triple_apply_of_smul_inftyPlace_eq`,
    `IsAbdonTorresCoordinates.exists_autOfTriple_of_smul_inftyPlace_eq`,
    `IsAbdonTorresCoordinates.mem_stabilizer_inftyPlace_iff`,
    `IsAbdonTorresCoordinates.stabilizer_inftyPlace_eq_explicitAutSubgroup`.
  - Section 3.3, Proposition `\label{prop:semiproduct}` (`L549–571`):
    `IsAbdonTorresCoordinates.explicitAutSubgroup_eq_top`,
    `IsAbdonTorresCoordinates.exists_autOfTriple`,
    `IsAbdonTorresCoordinates.existsUnique_autOfTriple`,
    `IsAbdonTorresCoordinates.natCard_aut`,
    `IsAbdonTorresCoordinates.semidirectProductEquivAut`,
    `IsAbdonTorresCoordinates.autToCyclicHom`,
    `IsAbdonTorresCoordinates.surjective_autToCyclicHom`,
    `IsAbdonTorresCoordinates.ker_autToCyclicHom`,
    `IsAbdonTorresCoordinates.normal_translationAutSubgroup`,
    `IsAbdonTorresCoordinates.translationAutSubgroup_sup_cyclicAutSubgroup`.
  - Section 3.3, Remark (`L573–579`):
    `IsAbdonTorresCoordinates.eight_mul_genus_sq_lt_natCard_aut`.

## Formalization Notes

See `Papers/arxiv_2511_21292/ExplicitAutomorphisms.lean` regarding the exponent-$4$ non-abelian
structure of $N$ in `\label{prop:semiproduct}` (`L559`).
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

private abbrev stabMonomialIdx (n : ℕ) : Type :=
  Fin 4 ⊕ Fin (n - 1) ⊕ Fin (n - 1)

private def stabMonomialEmb {n : ℕ} : stabMonomialIdx n → {p : ℕ × ℕ // p.2 < 2 ^ (n - 1)}
  | Sum.inl 0 => ⟨(2 ^ n + 1, 0), Nat.two_pow_pos _⟩
  | Sum.inl 1 => ⟨(2 ^ n, 0), Nat.two_pow_pos _⟩
  | Sum.inl 2 => ⟨(1, 0), Nat.two_pow_pos _⟩
  | Sum.inl 3 => ⟨(0, 0), Nat.two_pow_pos _⟩
  | Sum.inr (Sum.inl t) => ⟨(2 ^ (t.1 + 1), 0), Nat.two_pow_pos _⟩
  | Sum.inr (Sum.inr t) => ⟨(0, 2 ^ t.1), Nat.pow_lt_pow_right (by decide) t.2⟩

private theorem stabMonomialEmb_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (stabMonomialEmb (n := n)) := by
  have h2n_gt : ∀ t : Fin (n - 1), 2 ^ (t.1 + 1) < 2 ^ n := fun t ↦
    Nat.pow_lt_pow_right (by decide) (by have := t.2; omega)
  have h2t_gt_one : ∀ t : Fin (n - 1), 1 < 2 ^ (t.1 + 1) := fun t ↦
    Nat.one_lt_two_pow (by omega)
  have h4 : 4 ≤ 2 ^ n := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [pow_add] using Nat.mul_le_mul_left 4 (Nat.two_pow_pos r)
  intro u v heq
  have hp := congrArg Subtype.val heq
  rcases u with i | (t | t) <;> rcases v with j | (s | s)
  · fin_cases i <;> fin_cases j <;> simp [stabMonomialEmb] at hp ⊢ <;> omega
  · have hs1 := s.2; have hs2 := h2n_gt s; have hs3 := h2t_gt_one s
    have hs4 := Nat.two_pow_pos (s.1 + 1)
    fin_cases i <;> simp [stabMonomialEmb] at hp <;> omega
  · have hs4 := Nat.two_pow_pos s.1
    fin_cases i <;> simp [stabMonomialEmb] at hp; omega
  · have ht1 := t.2; have ht2 := h2n_gt t; have ht3 := h2t_gt_one t
    have ht4 := Nat.two_pow_pos (t.1 + 1)
    fin_cases j <;> simp [stabMonomialEmb] at hp <;> omega
  · simp only [stabMonomialEmb, Prod.mk.injEq, and_true] at hp
    have ht := Nat.pow_right_injective le_rfl hp
    exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (Nat.succ.inj ht))
  · simp [stabMonomialEmb] at hp
  · fin_cases j <;> simp [stabMonomialEmb] at hp
  · simp [stabMonomialEmb] at hp
  · simp only [stabMonomialEmb, Prod.mk.injEq, true_and] at hp
    exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (Nat.pow_right_injective le_rfl hp))

namespace IsAbdonTorresCoordinates

/-! ### 1. Stabilizer of the Infinity Place $P_\infty$ -/

section StabilizerOverField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

private theorem smul_mem_riemannRochSpace_inftyPlace_of_smul_eq {σ : F ≃ₐ[k] F}
    (hσ : σ • h.inftyPlace = h.inftyPlace) {m : ℕ} {f : F} (hf0 : f ≠ 0)
    (hf : f ∈ riemannRochSpace (((m : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) :
    σ f ∈ riemannRochSpace (((m : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  obtain ⟨hord_inf, hord_out⟩ := (mem_riemannRochSpace_zsmul_ofPoint_iff hf0).mp hf
  rw [mem_riemannRochSpace_zsmul_ofPoint_iff ((_root_.map_ne_zero σ).mpr hf0)]
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · calc -((m : ℕ) : ℤ) ≤ h.inftyPlace.ord f := hord_inf
      _ = (σ • h.inftyPlace).ord (σ f) := (Place.ord_smul_apply _ _ _).symm
      _ = h.inftyPlace.ord (σ f) := by rw [hσ]
  · have hQ' : σ⁻¹ • Q ≠ h.inftyPlace := fun heq ↦ hQ <| by
      rw [← smul_inv_smul σ Q, heq, hσ]
    rw [← smul_inv_smul σ Q, Place.ord_smul_apply]
    exact hord_out (σ⁻¹ • Q) hQ'

private theorem x_mem_riemannRochSpace_inftyPlace_half :
    x ∈ riemannRochSpace (((2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  rw [mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_x.ne_zero]
  exact ⟨by rw [h.ord_inftyPlace_x]; push_cast; omega,
    fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp (h.x_mem_integers_of_ne_inftyPlace hQ)⟩

private theorem y_mem_riemannRochSpace_inftyPlace_succ_two_pow :
    y ∈ riemannRochSpace (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  rw [mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_y.ne_zero]
  exact ⟨by rw [h.ord_inftyPlace_y],
    fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp (h.y_mem_integers_of_ne_inftyPlace hQ)⟩

private theorem exists_linear_x_of_smul_inftyPlace_eq {σ : F ≃ₐ[k] F}
    (hσ : σ • h.inftyPlace = h.inftyPlace) :
    ∃ a b : k, a ≠ 0 ∧ σ x = algebraMap k F a * x + algebraMap k F b := by
  have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (Nat.sub_lt h.one_le one_pos)
  have hmem := h.smul_mem_riemannRochSpace_inftyPlace_of_smul_eq hσ h.transcendental_x.ne_zero
    h.x_mem_riemannRochSpace_inftyPlace_half
  obtain ⟨a, b, hab⟩ := (h.mem_riemannRochSpace_inftyPlace_half_iff le_rfl hlt).mp hmem
  refine ⟨a, b, fun ha0 ↦ h.transcendental_x ?_, hab⟩
  rw [ha0, map_zero, zero_mul, zero_add] at hab
  have hx : x = algebraMap k F b := by
    calc x = σ.symm (σ x) := (σ.symm_apply_apply x).symm
      _ = σ.symm (algebraMap k F b) := by rw [hab]
      _ = algebraMap k F b := σ.symm.commutes b
  exact hx ▸ isAlgebraic_algebraMap b

private theorem exists_quad_y_of_smul_inftyPlace_eq {σ : F ≃ₐ[k] F}
    (hσ : σ • h.inftyPlace = h.inftyPlace) :
    ∃ E A B c : k, E ≠ 0 ∧
      σ y = algebraMap k F E * y + algebraMap k F A * x ^ 2 +
        algebraMap k F B * x + algebraMap k F c := by
  have hmem := h.smul_mem_riemannRochSpace_inftyPlace_of_smul_eq hσ h.transcendental_y.ne_zero
    h.y_mem_riemannRochSpace_inftyPlace_succ_two_pow
  obtain ⟨E, A, B, c, hy⟩ := h.mem_riemannRochSpace_inftyPlace_succ_two_pow_iff.mp hmem
  refine ⟨E, A, B, c, fun hE0 ↦ ?_, hy⟩
  rw [hE0, map_zero, zero_mul, zero_add] at hy
  have hrr : σ y ∈ riemannRochSpace (((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    rw [hy, h.riemannRochSpace_inftyPlace_two_pow]
    have hsmul (r : k) {z : F} (hz : z ∈ Submodule.span k {(1 : F), x, x ^ 2}) :
        algebraMap k F r * z ∈ Submodule.span k {(1 : F), x, x ^ 2} := by
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hz
    refine add_mem (add_mem (hsmul A (Submodule.subset_span (by simp)))
      (hsmul B (Submodule.subset_span (by simp)))) ?_
    rw [← mul_one (algebraMap k F c)]
    exact hsmul c (Submodule.subset_span (by simp))
  have hσy0 : σ y ≠ 0 := (_root_.map_ne_zero σ).mpr h.transcendental_y.ne_zero
  have hord_ge := ((mem_riemannRochSpace_zsmul_ofPoint_iff hσy0).mp hrr).1
  have hord_eq : h.inftyPlace.ord (σ y) = -((2 ^ n + 1 : ℕ) : ℤ) := by
    calc h.inftyPlace.ord (σ y)
        = (σ • h.inftyPlace).ord (σ y) := by rw [hσ]
      _ = h.inftyPlace.ord y := Place.ord_smul_apply _ _ _
      _ = -((2 ^ n + 1 : ℕ) : ℤ) := h.ord_inftyPlace_y
  omega

private theorem linearIndependent_weightedMonomial_unbounded :
    LinearIndependent k (fun p : {p : ℕ × ℕ // p.2 < 2 ^ (n - 1)} ↦ x ^ p.1.1 * y ^ p.1.2) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum p hp
  set m := s.sup fun q ↦ q.1.1 * 2 ^ (n - 1) + q.1.2 * (2 ^ n + 1)
  let I := {q : ℕ × ℕ // q.2 < 2 ^ (n - 1) ∧ q.1 * 2 ^ (n - 1) + q.2 * (2 ^ n + 1) ≤ m}
  have hlin := h.hasWeightedMonomialBasis_inftyPlace.linearIndependent m
  rw [linearIndependent_iff'] at hlin
  let f : {q : {r : ℕ × ℕ // r.2 < 2 ^ (n - 1)} // q ∈ s} → I := fun u ↦
    ⟨u.1.1, u.1.2, Finset.le_sup (f := fun q : {r : ℕ × ℕ // r.2 < 2 ^ (n - 1)} ↦
      q.1.1 * 2 ^ (n - 1) + q.1.2 * (2 ^ n + 1)) u.2⟩
  have hf_inj : Function.Injective f := fun _ _ heq ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : I ↦ z.1) heq))
  let sI : Finset I := s.attach.map ⟨f, hf_inj⟩
  let gI : I → k := fun q ↦ if hq : ⟨q.1, q.2.1⟩ ∈ s then g ⟨q.1, q.2.1⟩ else 0
  have hsumI : ∑ q ∈ sI, gI q • (x ^ q.1.1 * y ^ q.1.2) = 0 := by
    simp only [sI, Finset.sum_map, Function.Embedding.coeFn_mk]
    have heq : ∑ u ∈ s.attach, gI (f u) • (x ^ (f u).1.1 * y ^ (f u).1.2) =
        ∑ q ∈ s, g q • (x ^ q.1.1 * y ^ q.1.2) := by
      rw [← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu : (⟨(f u).1, (f u).2.1⟩ : {r : ℕ × ℕ // r.2 < 2 ^ (n - 1)}) = u.1 := rfl
      simp only [gI, hu, u.2, ↓reduceDIte]; rfl
    rw [heq, hsum]
  have hpI : f ⟨p, hp⟩ ∈ sI := Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
  have hzero := hlin sI gI hsumI (f ⟨p, hp⟩) hpI
  simpa only [gI, f, Subtype.coe_eta, hp, ↓reduceDIte] using hzero

private theorem eval_abdonTorresPoly_mul_y (E : k) :
    (abdonTorresPoly F n).eval (algebraMap k F E * y) =
      algebraMap k F (E ^ (2 ^ (n - 1))) * x ^ (2 ^ n + 1) +
        ∑ j ∈ Finset.range (n - 1),
          algebraMap k F (E ^ (2 ^ j) + E ^ (2 ^ (n - 1))) * y ^ (2 ^ j) := by
  have := h.char_two; have := h.charP_top
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel h.one_le).symm
  have hy_pow : y ^ (2 ^ (n - 1)) =
      x ^ (2 ^ n + 1) + ∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) := by
    have heq := h.eval_equation
    conv_lhs at heq => rw [hn_eq, abdonTorresPoly_succ, eval_add, eval_X_pow, eval_abdonTorresPoly]
    calc y ^ (2 ^ (n - 1))
        = (∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) + y ^ (2 ^ (n - 1))) +
            ∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) := by
          rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
      _ = x ^ (2 ^ n + 1) + ∑ j ∈ Finset.range (n - 1), y ^ (2 ^ j) := by rw [heq]
  conv_lhs => rw [hn_eq, eval_abdonTorresPoly, Finset.sum_range_succ]
  simp only [mul_pow, ← map_pow]
  rw [hy_pow, mul_add, Finset.mul_sum, ← add_assoc, add_comm _ (algebraMap k F _ * x ^ _),
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, add_mul]

private theorem eval_abdonTorresPoly_quad_x (A B : k) :
    (abdonTorresPoly F n).eval (algebraMap k F A * x ^ 2) +
      (abdonTorresPoly F n).eval (algebraMap k F B * x) =
      algebraMap k F (A ^ (2 ^ (n - 1))) * x ^ (2 ^ n) +
        (∑ j ∈ Finset.range (n - 1),
          algebraMap k F (A ^ (2 ^ j) + B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1))) +
        algebraMap k F B * x := by
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel h.one_le).symm
  have hA : (abdonTorresPoly F n).eval (algebraMap k F A * x ^ 2) =
      (∑ j ∈ Finset.range (n - 1), algebraMap k F (A ^ (2 ^ j)) * x ^ (2 ^ (j + 1))) +
        algebraMap k F (A ^ (2 ^ (n - 1))) * x ^ (2 ^ n) := by
    conv_lhs => rw [hn_eq, eval_abdonTorresPoly, Finset.sum_range_succ]
    simp only [mul_pow, ← map_pow, ← pow_mul, show ∀ j : ℕ, 2 * 2 ^ j = 2 ^ (j + 1) from
      fun j ↦ by rw [pow_succ, mul_comm]]
    rw [show (n - 1) + 1 = n from hn_eq.symm]
  have hB : (abdonTorresPoly F n).eval (algebraMap k F B * x) =
      algebraMap k F B * x +
        ∑ j ∈ Finset.range (n - 1), algebraMap k F (B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1)) := by
    conv_lhs => rw [hn_eq, eval_abdonTorresPoly, Finset.sum_range_succ']
    rw [pow_zero, pow_one, add_comm]
    simp only [mul_pow, ← map_pow]
  rw [hA, hB]
  have hcombine :
      (∑ j ∈ Finset.range (n - 1), algebraMap k F (A ^ (2 ^ j)) * x ^ (2 ^ (j + 1))) +
        (∑ j ∈ Finset.range (n - 1), algebraMap k F (B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1))) =
      ∑ j ∈ Finset.range (n - 1),
        algebraMap k F (A ^ (2 ^ j) + B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, add_mul]
  calc ((∑ j ∈ Finset.range (n - 1), algebraMap k F (A ^ (2 ^ j)) * x ^ (2 ^ (j + 1))) +
          algebraMap k F (A ^ (2 ^ (n - 1))) * x ^ (2 ^ n)) +
        (algebraMap k F B * x +
          ∑ j ∈ Finset.range (n - 1), algebraMap k F (B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1)))
      = algebraMap k F (A ^ (2 ^ (n - 1))) * x ^ (2 ^ n) +
          ((∑ j ∈ Finset.range (n - 1), algebraMap k F (A ^ (2 ^ j)) * x ^ (2 ^ (j + 1))) +
            ∑ j ∈ Finset.range (n - 1), algebraMap k F (B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1))) +
          algebraMap k F B * x := by ring
    _ = algebraMap k F (A ^ (2 ^ (n - 1))) * x ^ (2 ^ n) +
          (∑ j ∈ Finset.range (n - 1),
            algebraMap k F (A ^ (2 ^ j) + B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1))) +
          algebraMap k F B * x := by rw [hcombine]

/-- Over any field $k$ of characteristic $2$ with $n \ge 2$, every $k$-automorphism $\sigma$ of $F$
fixing $P_\infty$ acts on $(x, y)$ via a triple $(a, b, c) \in k^3$ satisfying $a^{2^n + 1} = 1$,
$h(c) = b^{2^n + 1}$, $\sigma(x) = a x + b$, and
$\sigma(y) = y + (a b^{2^n})^2 x^2 + a b^{2^n} x + c$. -/
theorem exists_triple_apply_of_smul_inftyPlace_eq {σ : F ≃ₐ[k] F}
    (hσ : σ • h.inftyPlace = h.inftyPlace) :
    ∃ a b c : k, a ^ (2 ^ n + 1) = 1 ∧ (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1) ∧
      σ x = algebraMap k F a * x + algebraMap k F b ∧
      σ y = y + algebraMap k F ((a * b ^ (2 ^ n)) ^ 2) * x ^ 2 +
        algebraMap k F (a * b ^ (2 ^ n)) * x + algebraMap k F c := by
  have := h.char_two; have := h.charP_top
  obtain ⟨a, b, _, hσx⟩ := h.exists_linear_x_of_smul_inftyPlace_eq hσ
  obtain ⟨E, A, B, c, hE0, hσy⟩ := h.exists_quad_y_of_smul_inftyPlace_eq hσ
  have heq_σ : (abdonTorresPoly F n).eval (σ y) = (σ x) ^ (2 ^ n + 1) := by
    have hmap : σ ((abdonTorresPoly F n).eval y) = (abdonTorresPoly F n).eval (σ y) := by
      simp [eval_abdonTorresPoly]
    rw [← hmap, h.eval_equation, map_pow]
  have hlhs : (abdonTorresPoly F n).eval (σ y) =
      algebraMap k F (E ^ (2 ^ (n - 1))) * x ^ (2 ^ n + 1) +
        algebraMap k F (A ^ (2 ^ (n - 1))) * x ^ (2 ^ n) +
        (∑ j ∈ Finset.range (n - 1),
          algebraMap k F (A ^ (2 ^ j) + B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1))) +
        algebraMap k F B * x +
        (∑ j ∈ Finset.range (n - 1),
          algebraMap k F (E ^ (2 ^ j) + E ^ (2 ^ (n - 1))) * y ^ (2 ^ j)) +
        algebraMap k F ((abdonTorresPoly k n).eval c) := by
    rw [hσy, eval_abdonTorresPoly_add, eval_abdonTorresPoly_add, eval_abdonTorresPoly_add,
      h.eval_abdonTorresPoly_mul_y E,
      show (abdonTorresPoly F n).eval (algebraMap k F c) =
          algebraMap k F ((abdonTorresPoly k n).eval c) by
        rw [← map_abdonTorresPoly (algebraMap k F), eval_map_apply]]
    have hAB := h.eval_abdonTorresPoly_quad_x A B
    linear_combination hAB
  have hrhs : (σ x) ^ (2 ^ n + 1) =
      algebraMap k F (a ^ (2 ^ n + 1)) * x ^ (2 ^ n + 1) +
        algebraMap k F (a ^ (2 ^ n) * b) * x ^ (2 ^ n) +
        algebraMap k F (a * b ^ (2 ^ n)) * x +
        algebraMap k F (b ^ (2 ^ n + 1)) := by
    rw [hσx, pow_succ (algebraMap k F a * x + algebraMap k F b) (2 ^ n),
      add_pow_expChar_pow _ _ 2 n, mul_pow, ← map_pow, ← map_pow]
    simp only [pow_succ, map_mul, map_pow]
    ring
  have hdiff0 : (abdonTorresPoly F n).eval (σ y) + (σ x) ^ (2 ^ n + 1) = 0 := by
    rw [heq_σ, CharTwo.add_self_eq_zero]
  let fam : stabMonomialIdx n → F :=
    (fun p : {p : ℕ × ℕ // p.2 < 2 ^ (n - 1)} ↦ x ^ p.1.1 * y ^ p.1.2) ∘ stabMonomialEmb
  have hlin : LinearIndependent k fam :=
    h.linearIndependent_weightedMonomial_unbounded.comp stabMonomialEmb
      (stabMonomialEmb_injective h.two_le)
  let coeff : stabMonomialIdx n → k
    | Sum.inl 0 => E ^ (2 ^ (n - 1)) + a ^ (2 ^ n + 1)
    | Sum.inl 1 => A ^ (2 ^ (n - 1)) + a ^ (2 ^ n) * b
    | Sum.inl 2 => B + a * b ^ (2 ^ n)
    | Sum.inl 3 => (abdonTorresPoly k n).eval c + b ^ (2 ^ n + 1)
    | Sum.inr (Sum.inl t) => A ^ (2 ^ t.1) + B ^ (2 ^ (t.1 + 1))
    | Sum.inr (Sum.inr t) => E ^ (2 ^ t.1) + E ^ (2 ^ (n - 1))
  have hsum_eq : ∑ idx : stabMonomialIdx n, coeff idx • fam idx = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_four]
    simp only [coeff, fam, Function.comp_apply, stabMonomialEmb, Algebra.smul_def,
      pow_zero, pow_one, mul_one, one_mul, map_add]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
          (algebraMap k F (A ^ 2 ^ j) + algebraMap k F (B ^ 2 ^ (j + 1))) * x ^ 2 ^ (j + 1)),
      Fin.sum_univ_eq_sum_range (fun j ↦
          (algebraMap k F (E ^ 2 ^ j) + algebraMap k F (E ^ 2 ^ (n - 1))) * y ^ 2 ^ j)]
    rw [hlhs, hrhs] at hdiff0
    have hsum1 :
        ∑ j ∈ Finset.range (n - 1),
            (algebraMap k F (A ^ 2 ^ j) + algebraMap k F (B ^ 2 ^ (j + 1))) * x ^ 2 ^ (j + 1) =
          ∑ j ∈ Finset.range (n - 1),
            algebraMap k F (A ^ (2 ^ j) + B ^ (2 ^ (j + 1))) * x ^ (2 ^ (j + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_add]
    have hsum2 :
        ∑ j ∈ Finset.range (n - 1),
            (algebraMap k F (E ^ 2 ^ j) + algebraMap k F (E ^ 2 ^ (n - 1))) * y ^ 2 ^ j =
          ∑ j ∈ Finset.range (n - 1),
            algebraMap k F (E ^ (2 ^ j) + E ^ (2 ^ (n - 1))) * y ^ (2 ^ j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_add]
    rw [hsum1, hsum2]
    linear_combination hdiff0
  have hall := Fintype.linearIndependent_iff.mp hlin coeff hsum_eq
  have hE_rel : E ^ (2 ^ (n - 2)) + E ^ (2 ^ (n - 1)) = 0 :=
    hall (Sum.inr (Sum.inr ⟨n - 2, by have := h.two_le; omega⟩))
  have hE_pow1 : E ^ (2 ^ (n - 2)) = 1 := by
    have hsq : E ^ (2 ^ (n - 1)) = (E ^ (2 ^ (n - 2))) ^ 2 := by
      rw [← pow_mul, ← pow_succ, show n - 2 + 1 = n - 1 by have := h.two_le; omega]
    rw [hsq] at hE_rel
    have hfac : E ^ (2 ^ (n - 2)) * (E ^ (2 ^ (n - 2)) + 1) = 0 := by
      calc E ^ (2 ^ (n - 2)) * (E ^ (2 ^ (n - 2)) + 1)
          = E ^ (2 ^ (n - 2)) + (E ^ (2 ^ (n - 2))) ^ 2 := by ring
        _ = 0 := hE_rel
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hE0))
  have hE1 : E = 1 := by
    have hpow0 : (E + 1) ^ (2 ^ (n - 2)) = 0 := by
      rw [add_pow_expChar_pow _ _ 2 (n - 2), hE_pow1, one_pow, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
  have ha1 : a ^ (2 ^ n + 1) = 1 := by
    have h0 := hall (Sum.inl 0)
    dsimp only [coeff] at h0
    rw [hE1, one_pow, add_comm] at h0
    exact CharTwo.add_eq_zero.mp h0
  have hB_eq : B = a * b ^ (2 ^ n) :=
    CharTwo.add_eq_zero.mp (hall (Sum.inl 2))
  have hA_eq : A = (a * b ^ (2 ^ n)) ^ 2 := by
    have hAB0 := hall (Sum.inr (Sum.inl ⟨0, by have := h.two_le; omega⟩))
    dsimp only [coeff] at hAB0
    rw [pow_zero, pow_one, pow_one, hB_eq] at hAB0
    exact CharTwo.add_eq_zero.mp hAB0
  have hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1) :=
    CharTwo.add_eq_zero.mp (hall (Sum.inl 3))
  refine ⟨a, b, c, ha1, hbc, hσx, ?_⟩
  rw [hσy, hE1, hA_eq, hB_eq, map_one, one_mul]

end StabilizerOverField

/-! ### 2. Full Automorphism Group and Semidirect Product Structure Over $\mathbb{F}_{(2^n)^2}$ -/

section FiniteFieldAut

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include h hk

/-- Over $\mathbb{F}_{(2^n)^2}$, every $k$-automorphism of $F$ fixing $P_\infty$ has the form
`h.autOfTriple hk ha hbc` for $a, b, c \in k$ with $a^{2^n + 1} = 1$ and $h(c) = b^{2^n + 1}$. -/
theorem exists_autOfTriple_of_smul_inftyPlace_eq {σ : F ≃ₐ[k] F}
    (hσ : σ • h.inftyPlace = h.inftyPlace) :
    ∃ (a b c : k) (ha : a ^ (2 ^ n + 1) = 1)
      (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)),
      σ = h.autOfTriple hk ha hbc := by
  obtain ⟨a, b, c, ha, hbc, hσx, hσy⟩ := h.exists_triple_apply_of_smul_inftyPlace_eq hσ
  refine ⟨a, b, c, ha, hbc, IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩
  rintro z (rfl | rfl)
  · rw [hσx, h.autOfTriple_apply_x]
  · rw [hσy, h.autOfTriple_apply_y]

/-- Membership characterization for the stabilizer of $P_\infty$ in $\mathrm{Aut}(F / k)$ over
$\mathbb{F}_{(2^n)^2}$. -/
theorem mem_stabilizer_inftyPlace_iff {σ : F ≃ₐ[k] F} :
    σ ∈ MulAction.stabilizer (F ≃ₐ[k] F) h.inftyPlace ↔
      ∃ (a b c : k) (ha : a ^ (2 ^ n + 1) = 1)
        (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)),
        σ = h.autOfTriple hk ha hbc := by
  rw [MulAction.mem_stabilizer_iff]
  exact ⟨h.exists_autOfTriple_of_smul_inftyPlace_eq hk,
    fun ⟨_, _, _, ha, hbc, h_eq⟩ ↦ h_eq ▸ h.autOfTriple_smul_inftyPlace hk ha hbc⟩

/-- **Stabilizer of $P_\infty$**: over $\mathbb{F}_{(2^n)^2}$, the stabilizer of $P_\infty$ in
$\mathrm{Aut}(F / k)$ coincides with `h.explicitAutSubgroup hk`. -/
theorem stabilizer_inftyPlace_eq_explicitAutSubgroup :
    MulAction.stabilizer (F ≃ₐ[k] F) h.inftyPlace = h.explicitAutSubgroup hk := by
  ext σ
  rw [h.mem_stabilizer_inftyPlace_iff hk, h.mem_explicitAutSubgroup_iff hk]

/-- **Exhaustiveness of explicit automorphisms**: over $\mathbb{F}_{(2^n)^2}$, every
$k$-automorphism of the Abdón–Torres function field belongs to `h.explicitAutSubgroup hk`. -/
theorem explicitAutSubgroup_eq_top : h.explicitAutSubgroup hk = ⊤ := by
  rw [← h.stabilizer_inftyPlace_eq_explicitAutSubgroup hk, h.stabilizer_inftyPlace hk]

/-- Every $k$-automorphism of the Abdón–Torres function field over $\mathbb{F}_{(2^n)^2}$ has the
form `h.autOfTriple hk ha hbc`. -/
theorem exists_autOfTriple (σ : F ≃ₐ[k] F) :
    ∃ (a b c : k) (ha : a ^ (2 ^ n + 1) = 1)
      (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)),
      σ = h.autOfTriple hk ha hbc :=
  h.exists_autOfTriple_of_smul_inftyPlace_eq hk (h.smul_inftyPlace hk σ)

/-- **Unique triple parameterization of $\mathrm{Aut}(F / k)$**: over $\mathbb{F}_{(2^n)^2}$, every
$k$-automorphism $\sigma$ of $F$ is represented by a unique admissible triple $(a, b, c) \in k^3$
with $a^{2^n + 1} = 1$ and $h(c) = b^{2^n + 1}$. -/
theorem existsUnique_autOfTriple (σ : F ≃ₐ[k] F) :
    ∃! t : {p : k × k × k //
        p.1 ^ (2 ^ n + 1) = 1 ∧ (abdonTorresPoly k n).eval p.2.2 = p.2.1 ^ (2 ^ n + 1)},
      σ = h.autOfTriple hk t.2.1 t.2.2 := by
  obtain ⟨a, b, c, ha, hbc, hσ⟩ := h.exists_autOfTriple hk σ
  refine ⟨⟨(a, b, c), ha, hbc⟩, hσ, fun ⟨⟨a', b', c'⟩, ha', hbc'⟩ hσ' ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := (h.autOfTriple_inj hk ha' hbc' ha hbc).mp (hσ'.symm.trans hσ)
  rfl

/-- **Order of the full automorphism group**: over $\mathbb{F}_{(2^n)^2}$,
$|\mathrm{Aut}(F / k)| = (2^n + 1)(2^n)^3 / 2$. -/
theorem natCard_aut : Nat.card (F ≃ₐ[k] F) = (2 ^ n + 1) * (2 ^ n) ^ 3 / 2 := by
  rw [← Subgroup.card_top (G := F ≃ₐ[k] F), ← h.explicitAutSubgroup_eq_top hk,
    h.natCard_explicitAutSubgroup hk]

/-- **Large-automorphism inequality**: over $\mathbb{F}_{(2^n)^2}$,
$8 g(F)^2 < |\mathrm{Aut}(F / k)|$. -/
theorem eight_mul_genus_sq_lt_natCard_aut :
    8 * genus k F ^ 2 < Nat.card (F ≃ₐ[k] F) := by
  rw [h.natCard_aut hk, ← h.natCard_explicitAutSubgroup hk]
  exact h.eight_mul_genus_sq_lt_natCard_explicitAutSubgroup hk

/-- Over $\mathbb{F}_{(2^n)^2}$, the full automorphism group $\mathrm{Aut}(F / k)$ is finite. -/
theorem finite_aut : Finite (F ≃ₐ[k] F) :=
  Nat.finite_of_card_ne_zero
    ((Nat.zero_le _).trans_lt (h.eight_mul_genus_sq_lt_natCard_aut hk)).ne'

/-- **Semidirect product decomposition of $\mathrm{Aut}(F / k)$**: over $\mathbb{F}_{(2^n)^2}$,
$N \rtimes C \simeq \mathrm{Aut}(F / k)$. -/
noncomputable def semidirectProductEquivAut :
    (h.translationAutSubgroup hk ⋊[h.cyclicActOnTranslationHom hk] h.cyclicAutSubgroup hk) ≃*
      (F ≃ₐ[k] F) :=
  MulEquiv.ofBijective
    ({ toFun p := (p.left : F ≃ₐ[k] F) * (p.right : F ≃ₐ[k] F)
       map_one' := by simp
       map_mul' p₁ p₂ := by
         simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
           h.coe_cyclicActOnTranslationHom_apply]
         group } :
      (h.translationAutSubgroup hk ⋊[h.cyclicActOnTranslationHom hk] h.cyclicAutSubgroup hk) →*
        (F ≃ₐ[k] F))
    ⟨fun ⟨n₁, c₁⟩ ⟨n₂, c₂⟩ heq ↦ by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk] at heq
      have heq_nc : ((n₂⁻¹ * n₁ : h.translationAutSubgroup hk) : F ≃ₐ[k] F) =
          ((c₂ * c₁⁻¹ : h.cyclicAutSubgroup hk) : F ≃ₐ[k] F) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        calc (n₂ : F ≃ₐ[k] F)⁻¹ * (n₁ : F ≃ₐ[k] F) =
            (n₂ : F ≃ₐ[k] F)⁻¹ * ((n₁ : F ≃ₐ[k] F) * (c₁ : F ≃ₐ[k] F)) * (c₁ : F ≃ₐ[k] F)⁻¹ := by
              group
          _ = (c₂ : F ≃ₐ[k] F) * (c₁ : F ≃ₐ[k] F)⁻¹ := by rw [heq]; group
      obtain ⟨_, _, _, hn_eq⟩ := (h.mem_translationAutSubgroup_iff hk).mp (n₂⁻¹ * n₁).2
      obtain ⟨_, _, hc_eq⟩ := (h.mem_cyclicAutSubgroup_iff hk).mp (c₂ * c₁⁻¹).2
      rw [hn_eq, hc_eq, h.autOfTriple_inj] at heq_nc
      obtain ⟨rfl, rfl, rfl⟩ := heq_nc
      have hc1 : c₂ * c₁⁻¹ = 1 := Subtype.ext (hc_eq.trans (h.autOfTriple_one hk _ _))
      have hn1 : n₂⁻¹ * n₁ = 1 := Subtype.ext (hn_eq.trans (h.autOfTriple_one hk _ _))
      obtain rfl : n₁ = n₂ := inv_mul_eq_one.mp hn1 ▸ rfl
      obtain rfl : c₁ = c₂ := (mul_inv_eq_one.mp hc1).symm
      rfl,
     fun σ ↦ by
      obtain ⟨a, b, c, ha, hbc, rfl⟩ := h.exists_autOfTriple hk σ
      have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by positivity)] at ha; exact zero_ne_one ha
      have habc : (abdonTorresPoly k n).eval c = (a⁻¹ * b) ^ (2 ^ n + 1) := by
        rw [mul_pow, autTripleInv_fst_pow ha, one_mul, hbc]
      refine ⟨⟨⟨h.autOfTriple hk (one_pow _) habc,
          (h.mem_translationAutSubgroup_iff hk).mpr ⟨a⁻¹ * b, c, habc, rfl⟩⟩,
        ⟨h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n),
          (h.mem_cyclicAutSubgroup_iff hk).mpr ⟨a, ha, rfl⟩⟩⟩, ?_⟩
      change h.autOfTriple hk (one_pow _) habc * h.autOfTriple hk ha _ = h.autOfTriple hk ha hbc
      rw [h.autOfTriple_mul, h.autOfTriple_inj]
      refine ⟨mul_one a, ?_, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩
      rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul, add_zero]⟩

@[simp] theorem semidirectProductEquivAut_apply
    (p : h.translationAutSubgroup hk ⋊[h.cyclicActOnTranslationHom hk] h.cyclicAutSubgroup hk) :
    h.semidirectProductEquivAut hk p = (p.left : F ≃ₐ[k] F) * (p.right : F ≃ₐ[k] F) := by rfl

/-- The translation subgroup $N$ is normal in the full automorphism group $\mathrm{Aut}(F / k)$. -/
theorem normal_translationAutSubgroup : (h.translationAutSubgroup hk).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← h.explicitAutSubgroup_eq_top hk]
  exact h.explicitAutSubgroup_le_normalizer_translationAutSubgroup hk

/-- Over $\mathbb{F}_{(2^n)^2}$, the subgroups $N$ and $C$ generate $\mathrm{Aut}(F / k)$. -/
theorem translationAutSubgroup_sup_cyclicAutSubgroup :
    h.translationAutSubgroup hk ⊔ h.cyclicAutSubgroup hk = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  obtain ⟨p, rfl⟩ := (h.semidirectProductEquivAut hk).surjective σ
  rw [h.semidirectProductEquivAut_apply]
  exact mul_mem (Subgroup.mem_sup_left p.left.2) (Subgroup.mem_sup_right p.right.2)

/-- The canonical projection homomorphism $\varphi : \mathrm{Aut}(F / k) \to C$ sending
$[a, b, c] \mapsto [a, 0, 0]$. -/
noncomputable def autToCyclicHom : (F ≃ₐ[k] F) →* h.cyclicAutSubgroup hk :=
  SemidirectProduct.rightHom.comp (h.semidirectProductEquivAut hk).symm.toMonoidHom

@[simp] theorem autToCyclicHom_autOfTriple {a b c : k} (ha : a ^ (2 ^ n + 1) = 1)
    (hbc : (abdonTorresPoly k n).eval c = b ^ (2 ^ n + 1)) :
    h.autToCyclicHom hk (h.autOfTriple hk ha hbc) =
      ⟨h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n),
        (h.mem_cyclicAutSubgroup_iff hk).mpr ⟨a, ha, rfl⟩⟩ := by
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_pow (by positivity)] at ha; exact zero_ne_one ha
  have habc : (abdonTorresPoly k n).eval c = (a⁻¹ * b) ^ (2 ^ n + 1) := by
    rw [mul_pow, autTripleInv_fst_pow ha, one_mul, hbc]
  let p : h.translationAutSubgroup hk ⋊[h.cyclicActOnTranslationHom hk] h.cyclicAutSubgroup hk :=
    ⟨⟨h.autOfTriple hk (one_pow _) habc,
        (h.mem_translationAutSubgroup_iff hk).mpr ⟨a⁻¹ * b, c, habc, rfl⟩⟩,
      ⟨h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n),
        (h.mem_cyclicAutSubgroup_iff hk).mpr ⟨a, ha, rfl⟩⟩⟩
  have hp : h.semidirectProductEquivAut hk p = h.autOfTriple hk ha hbc := by
    rw [h.semidirectProductEquivAut_apply]
    change h.autOfTriple hk (one_pow _) habc * h.autOfTriple hk ha _ = h.autOfTriple hk ha hbc
    rw [h.autOfTriple_mul, h.autOfTriple_inj]
    refine ⟨mul_one a, ?_, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul, add_zero]
  rw [← hp, autToCyclicHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply]
  rfl

/-- The projection homomorphism $\varphi : \mathrm{Aut}(F / k) \to C$ is surjective. -/
theorem surjective_autToCyclicHom : Function.Surjective (h.autToCyclicHom hk) :=
  SemidirectProduct.rightHom_surjective.comp (h.semidirectProductEquivAut hk).symm.surjective

/-- The kernel of the projection $\varphi : \mathrm{Aut}(F / k) \to C$ is the translation subgroup
$N$. -/
@[simp] theorem ker_autToCyclicHom : (h.autToCyclicHom hk).ker = h.translationAutSubgroup hk := by
  ext σ
  obtain ⟨a, b, c, ha, hbc, rfl⟩ := h.exists_autOfTriple hk σ
  rw [MonoidHom.mem_ker, h.autToCyclicHom_autOfTriple hk ha hbc, Subtype.ext_iff, Subgroup.coe_one,
    ← h.autOfTriple_one hk (one_pow _) (eval_abdonTorresPoly_zero_eq_zero_pow k n),
    h.autOfTriple_inj, h.mem_translationAutSubgroup_iff hk]
  refine ⟨fun ⟨ha1, _, _⟩ ↦ ?_, fun ⟨b', c', hbc', heq⟩ ↦ ?_⟩
  · subst ha1; exact ⟨b, c, hbc, rfl⟩
  · obtain ⟨ha1, _, _⟩ := (h.autOfTriple_inj hk ha hbc (one_pow _) hbc').mp heq
    exact ⟨ha1, rfl, rfl⟩

end FiniteFieldAut

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
