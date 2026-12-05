module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Bunkova, "Polynomial vector fields
   in $\mathbb{C}^\infty$ determining differentiation of hyperelliptic functions of any genus",
   arXiv:2512.14605, https://arxiv.org/abs/2512.14605. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Derivation.Lie
public import Papers.arxiv_2512_14605.Defs
public import Papers.arxiv_2512_14605.DirectLimitSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Commutativity of the Polynomial Vector Field Derivations $\mathcal{D}_k$

This module defines the polynomial vector fields `polyVecFieldStage` on $\mathbb{C}^{3g}$ and
`polyVecField` on $\mathbb{C}^\infty = \lim_{\rightarrow} \mathbb{C}^{3g}$, proves their
continuity and directional derivative properties, and establishes that all odd-indexed
derivations $\mathcal{D}_k$ commute with one another ($[\mathcal{D}_k, \mathcal{D}_l] = 0$).

## Main declarations

* `Papers.arxiv_2512_14605.polyVecFieldStage`, `Papers.arxiv_2512_14605.polyVecField`,
  `Papers.arxiv_2512_14605.continuous_polyVecField`,
  `Papers.arxiv_2512_14605.polyVecField_stageIncl`,
  `Papers.arxiv_2512_14605.hasDerivAt_evalCInf_polyVecField`: finite-stage and global
  polynomial vector fields associated with $\mathcal{D}_k$ over $\mathbb{C}$, their continuity
  in the direct limit topology, and directional differentiation along them.
* `Papers.arxiv_2512_14605.derivOp_derivOne_bOdd_two`,
  `Papers.arxiv_2512_14605.derivOne_derivOp_bOdd_two`,
  `Papers.arxiv_2512_14605.commutator_derivOne_derivMode`,
  `Papers.arxiv_2512_14605.commutator_derivOne_derivOp`: explicit expansions of
  $\mathcal{D}_k(\mathcal{D}_1(b_{3,j}))$ and $\mathcal{D}_1(\mathcal{D}_k(b_{3,j}))$ and the
  base commutator relation $[\mathcal{D}_1, \mathcal{D}_k] = 0$.
* `Papers.arxiv_2512_14605.doubleSumExpr`,
  `Papers.arxiv_2512_14605.doubleSumExpr_symm`,
  `Papers.arxiv_2512_14605.doubleSum_D11_symm`,
  `Papers.arxiv_2512_14605.doubleSum_D12_symm`: symmetry of the cubic double sums appearing in
  $\mathcal{D}_l(\mathcal{D}_k(b_{1,j}))$.
* `Papers.arxiv_2512_14605.commutator_derivMode`,
  `Papers.arxiv_2512_14605.comthm`,
  `Papers.arxiv_2512_14605.comthm_complex`,
  `Papers.arxiv_2512_14605.commutator_derivOpLie`,
  `Papers.arxiv_2512_14605.commute_derivOp_apply`,
  `Papers.arxiv_2512_14605.evalCInf_commutator_polyVecField`: commutativity
  $[\mathcal{D}_k, \mathcal{D}_l] = 0$ over any commutative ring $R$ and over $\mathbb{C}$,
  together with commutation of directional derivatives along the polynomial vector fields.
* `Papers.arxiv_2512_14605.derivOp_one_ne_derivOp_three_complex`,
  `Papers.arxiv_2512_14605.commutator_derivOp_one_three_complex`: concrete non-vacuity
  witnesses showing $\mathcal{D}_1 \neq \mathcal{D}_3$ yet $[\mathcal{D}_1, \mathcal{D}_3] = 0$.

## Source correspondence

Formalizes Section 2 of `PolyVecFields.tex`
(`arXiv:2512.14605`):
* Equations `\eqref{D7}` and `\eqref{D8}`: `derivOp_derivOne_bOdd_two`,
  `derivOne_derivOp_bOdd_two`.
* Equation `\eqref{D6}` ($[\mathcal{D}_1, \mathcal{D}_k] = 0$): `commutator_derivOne_derivMode`,
  `commutator_derivOne_derivOp`.
* Equations `\eqref{D11}` and `\eqref{D12}` (symmetry of double sums): `doubleSumExpr_symm`,
  `doubleSum_D11_symm`, `doubleSum_D12_symm`.
* Theorem `\label{comthm}` ($[\mathcal{D}_k, \mathcal{D}_l] = 0$): `commutator_derivMode`,
  `comthm`, `comthm_complex`, `commutator_derivOpLie`, `commute_derivOp_apply`,
  `evalCInf_commutator_polyVecField`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_14605

noncomputable section

/-! ### Polynomial vector fields on $\mathbb{C}^{3g}$ and $\mathbb{C}^\infty$ -/

section VectorFields

/-- The polynomial vector field on the finite stage $\mathbb{C}^{3g}$ determined by
$\mathcal{D}_k$ for odd $k$. -/
noncomputable def polyVecFieldStage (g k : ℕ) (hk : Odd k) : C3 g → C3 g :=
  vectorFieldStage (derivOp ℂ k hk) g

/-- Coordinate evaluation of `polyVecFieldStage g k hk`. -/
@[simp, grind =]
theorem polyVecFieldStage_apply (g k : ℕ) (hk : Odd k) (x : C3 g) (j : Fin g) (i : Fin 3) :
    polyVecFieldStage g k hk x j i = evalC3 g (derivOp ℂ k hk (bGen ℂ i j.1)) x := by
  rw [polyVecFieldStage, vectorFieldStage_apply, bGen_def]

/-- The global polynomial vector field on $\mathbb{C}^\infty$ determined by $\mathcal{D}_k$ for
odd $k$. -/
noncomputable def polyVecField (k : ℕ) (hk : Odd k) : CInf → CInf :=
  vectorField (derivOp ℂ k hk)
    (fun g x i m hm ↦ eval_derivOp_bGen_eq_zero_of_ge _
      (fun i' p hp ↦ by simp [coord_stageIncl, hp]) k hk i m hm)

/-- Coordinate evaluation of `polyVecField k hk` on $\mathbb{C}^\infty$. -/
@[simp, grind =]
theorem coord_polyVecField (k : ℕ) (hk : Odd k) (b : CInf) (i : Fin 3) (n : ℕ) :
    (polyVecField k hk b).coord i n = evalCInf (derivOp ℂ k hk (bGen ℂ i n)) b :=
  rfl

/-- Every polynomial vector field `polyVecField k hk : CInf → CInf` is continuous in the direct
limit topology on $\mathbb{C}^\infty$. -/
theorem continuous_polyVecField (k : ℕ) (hk : Odd k) : Continuous (polyVecField k hk) :=
  continuous_vectorField _ _

/-- Compatibility of `polyVecField k hk` with the canonical stage inclusions
$\mathbb{C}^{3g} \hookrightarrow \mathbb{C}^\infty$. -/
theorem polyVecField_stageIncl (k : ℕ) (hk : Odd k) (g : ℕ) (x : C3 g) :
    polyVecField k hk (stageIncl g x) = stageIncl g (polyVecFieldStage g k hk x) :=
  vectorField_stageIncl _ _ g x

/-- Directional derivative of polynomial evaluation along `polyVecField k hk` at $b \in
\mathbb{C}^\infty$. -/
theorem hasDerivAt_evalCInf_polyVecField (k : ℕ) (hk : Odd k) (p : CoordPoly ℂ) (b : CInf) :
    HasDerivAt (fun t : ℂ ↦ evalCInf p (b + t • polyVecField k hk b))
      (evalCInf (derivOp ℂ k hk p) b) 0 :=
  hasDerivAt_evalCInf_vectorField _ _ p b

/-- Directional derivative of `evalCInf p` along `polyVecField k hk` at $b \in \mathbb{C}^\infty$
expressed via `deriv`. -/
theorem deriv_evalCInf_polyVecField (k : ℕ) (hk : Odd k) (p : CoordPoly ℂ) (b : CInf) :
    deriv (fun t : ℂ ↦ evalCInf p (b + t • polyVecField k hk b)) 0 =
      evalCInf (derivOp ℂ k hk p) b :=
  (hasDerivAt_evalCInf_polyVecField k hk p b).deriv

/-- Directional derivative of polynomial evaluation along `polyVecFieldStage g k hk` at
$x \in \mathbb{C}^{3g}$. -/
theorem hasDerivAt_evalC3_polyVecFieldStage (g k : ℕ) (hk : Odd k) (p : CoordPoly ℂ)
    (x : C3 g) :
    HasDerivAt (fun t : ℂ ↦ evalC3 g p (x + t • polyVecFieldStage g k hk x))
      (evalC3 g (derivOp ℂ k hk p) x) 0 := by
  have hfun : (fun t : ℂ ↦ evalC3 g p (x + t • polyVecFieldStage g k hk x)) =
      fun t : ℂ ↦ evalCInf p (stageIncl g x + t • polyVecField k hk (stageIncl g x)) := by
    ext t
    rw [evalC3_apply, map_add, LinearMap.map_smul, polyVecField_stageIncl]
  rw [hfun, evalC3_apply]
  exact hasDerivAt_evalCInf_polyVecField k hk p (stageIncl g x)

end VectorFields

/-! ### Commutator of $\mathcal{D}_1$ and $\mathcal{D}_k$ -/

section CommutatorOne

private lemma sum_Icc_attach_eq_sum_range {α : Type*} [AddCommMonoid α] {r : ℕ}
    (f : {s : ℕ // s ∈ Finset.Icc 1 r} → α) :
    ∑ s ∈ (Finset.Icc 1 r).attach, f s =
      ∑ t ∈ Finset.range r,
        if ht : t < r then f ⟨t + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩⟩ else 0 := by
  refine Finset.sum_bij (fun s _ ↦ s.1 - 1) ?_ ?_ ?_ ?_
  · intro s _
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp s.2
    exact Finset.mem_range.mpr (by omega)
  · intro s₁ _ s₂ _ h
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp s₁.2
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp s₂.2
    exact Subtype.ext (by omega)
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    exact ⟨⟨t + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht'⟩⟩, Finset.mem_attach _ _, by simp⟩
  · intro s _
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp s.2
    have hlt : s.1 - 1 < r := by omega
    split_ifs
    congr 1
    exact Subtype.ext (by dsimp; omega)

private lemma sum_range_ite_lt {α : Type*} [AddCommMonoid α] {r : ℕ} (g : ℕ → α) :
    (∑ t ∈ Finset.range r, if _ : t < r then g t else 0) = ∑ t ∈ Finset.range r, g t := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  split_ifs
  · rfl
  · exact absurd (Finset.mem_range.mp ht) ‹_›

private lemma bOdd_eq_bGen {R : Type*} [CommRing R] {i : Fin 3} {j : ℕ} {hj : Odd j} :
    bOdd R i j hj = bGen R i ((j - 1) / 2) :=
  bOdd_def R i j hj

private lemma deriv_one_eq_zero (R : Type*) [CommRing R]
    (D : Derivation R (CoordPoly R) (CoordPoly R)) : D 1 = 0 := by
  have h1 : (1 : CoordPoly R) = algebraMap R (CoordPoly R) 1 := rfl
  rw [h1, Derivation.map_algebraMap]

private lemma deriv_two (R : Type*) [CommRing R]
    (D : Derivation R (CoordPoly R) (CoordPoly R)) : D 2 = 0 := by
  rw [← one_add_one_eq_two, map_add, deriv_one_eq_zero, add_zero]

private lemma deriv_four (R : Type*) [CommRing R]
    (D : Derivation R (CoordPoly R) (CoordPoly R)) : D 4 = 0 := by
  rw [show (4 : CoordPoly R) = 2 + 2 from by norm_num, map_add, deriv_two, add_zero]

private lemma telescoping_bGen_sum (R : Type*) [CommRing R] (a b : Fin 3) (r m : ℕ) :
    ∑ t ∈ Finset.range r, bGen R a (t + 1) * bGen R b (m + r - 1 - t) +
      bGen R a 0 * bGen R b (m + r) =
    ∑ t ∈ Finset.range r, bGen R a t * bGen R b (m + r - t) +
      bGen R a r * bGen R b m := by
  let f : ℕ → CoordPoly R := fun t ↦ bGen R a t * bGen R b (m + r - t)
  have h1 : Finset.sum (Finset.range (r + 1)) f =
      ∑ t ∈ Finset.range r, bGen R a (t + 1) * bGen R b (m + r - 1 - t) +
        bGen R a 0 * bGen R b (m + r) := by
    rw [Finset.sum_range_succ']
    change ∑ t ∈ Finset.range r, bGen R a (t + 1) * bGen R b (m + r - (t + 1)) +
      bGen R a 0 * bGen R b (m + r - 0) = _
    rw [Nat.sub_zero]
    refine congrArg (· + _) (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [show m + r - (t + 1) = m + r - 1 - t from by omega]
  have h2 : Finset.sum (Finset.range (r + 1)) f =
      ∑ t ∈ Finset.range r, bGen R a t * bGen R b (m + r - t) +
        bGen R a r * bGen R b m := by
    rw [Finset.sum_range_succ]
    change ∑ t ∈ Finset.range r, bGen R a t * bGen R b (m + r - t) +
      bGen R a r * bGen R b (m + r - r) = _
    rw [Nat.add_sub_cancel_right]
  exact h1.symm.trans h2

private lemma derivMode_derivOne_bGen_two (R : Type*) [CommRing R] (r m : ℕ) :
    derivMode R r (derivOne R (bGen R 2 m)) =
      4 * (2 * (bGen R 1 r * bGen R 1 m) +
        2 * (bGen R 0 0 * bGen R 2 (m + r)) +
        2 * (bGen R 0 0 * ∑ t ∈ Finset.range r, bGen R 2 t * bGen R 0 (m + r - 1 - t)) -
        2 * (bGen R 0 0 * ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 2 (m + r - 1 - t)) +
        bGen R 2 r * bGen R 0 m +
        bGen R 1 0 * bGen R 1 (m + r) +
        bGen R 1 0 * ∑ t ∈ Finset.range r, bGen R 1 t * bGen R 0 (m + r - 1 - t) -
        bGen R 1 0 * ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 1 (m + r - 1 - t) +
        bGen R 2 (m + r + 1) +
        ∑ t ∈ Finset.range r, bGen R 2 t * bGen R 0 (m + r - t) -
        ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 2 (m + r - t)) := by
  rw [derivOne_bGen_two]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, deriv_two, deriv_four, mul_zero, add_zero]
  rw [derivMode_bGen_zero_zero, derivMode_bGen_one_zero]
  simp only [derivMode_bGen_one, derivMode_bGen_zero]
  have h2 : ∀ t, m + 1 + r - 1 - t = m + r - t := fun t ↦ by omega
  simp_rw [h2]
  rw [show m + 1 + r = m + r + 1 from by omega]
  simp only [Finset.sum_sub_distrib]
  ring

private lemma derivOne_derivMode_bGen_two (R : Type*) [CommRing R] (r m : ℕ) :
    derivOne R (derivMode R r (bGen R 2 m)) =
      4 * (2 * (bGen R 0 0 * bGen R 2 (m + r)) +
        3 * (bGen R 1 0 * bGen R 1 (m + r)) +
        bGen R 2 0 * bGen R 0 (m + r) +
        bGen R 2 (m + r + 1) +
        ∑ t ∈ Finset.range r, 2 * (bGen R 1 (t + 1) * bGen R 1 (m + r - 1 - t)) -
        ∑ t ∈ Finset.range r, 2 * (bGen R 1 t * bGen R 1 (m + r - t)) +
        2 * (bGen R 0 0 * ∑ t ∈ Finset.range r,
          (bGen R 2 t * bGen R 0 (m + r - 1 - t) - bGen R 0 t * bGen R 2 (m + r - 1 - t))) +
        bGen R 1 0 * ∑ t ∈ Finset.range r,
          (bGen R 1 t * bGen R 0 (m + r - 1 - t) - bGen R 0 t * bGen R 1 (m + r - 1 - t)) +
        ∑ t ∈ Finset.range r, bGen R 2 (t + 1) * bGen R 0 (m + r - 1 - t) -
        ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 2 (m + r - t)) := by
  rw [derivMode_bGen_two]
  simp only [map_sub, map_add, map_sum, Derivation.leibniz, smul_eq_mul, deriv_two, deriv_four,
    mul_zero, add_zero, derivOne_bGen_zero, derivOne_bGen_one, derivOne_bGen_two]
  simp only [mul_add, Finset.mul_sum, sub_eq_add_neg, add_assoc]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hhead : ∀ S : CoordPoly R,
      4 * (2 * (bGen R 0 0 * bGen R 2 (m + r))) + (4 * (2 * (bGen R 1 (m + r) * bGen R 1 0)) +
          (4 * (bGen R 1 0 * bGen R 1 (m + r)) + (4 * (bGen R 0 (m + r) * bGen R 2 0) +
          (4 * bGen R 2 (m + (r + 1)) + S)))) =
        4 * (2 * (bGen R 0 0 * bGen R 2 (m + r))) + (4 * (3 * (bGen R 1 0 * bGen R 1 (m + r))) +
          (4 * (bGen R 2 0 * bGen R 0 (m + r)) + (4 * bGen R 2 (m + (r + 1)) + S))) := by
    intro S
    ring
  rw [hhead]
  simp only [add_right_inj]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.mp ht
  rw [show m + r - 1 - t + 1 = m + r - t from by omega]
  ring

/-- Explicit expansion of $\mathcal{D}_k(\mathcal{D}_1(b_{3,j}))$ for odd $j, k$. -/
theorem derivOp_derivOne_bOdd_two (R : Type*) [CommRing R]
    (k : ℕ) (hk : Odd k) (j : ℕ) (hj : Odd j) :
    derivOp R k hk (derivOne R (bOdd R 2 j hj)) =
      4 * (2 * (bOdd R 1 k hk * bOdd R 1 j hj) +
        2 * (bOdd R 0 1 odd_one * bOdd R 2 (j + k - 1) (odd_add_sub_one hj hk)) +
        2 * (bOdd R 0 1 odd_one * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 2 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2)) -
        2 * (bOdd R 0 1 odd_one * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 2 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2)) +
        bOdd R 2 k hk * bOdd R 0 j hj +
        bOdd R 1 1 odd_one * bOdd R 1 (j + k - 1) (odd_add_sub_one hj hk) +
        bOdd R 1 1 odd_one * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
        bOdd R 1 1 odd_one * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) +
        bOdd R 2 (j + k + 1) (odd_add_add_one hj hk) +
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 2 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + k - 2 * s.1 + 1) (odd_add_sub_two_mul_add_one hj hk s.2) -
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 2 (j + k - 2 * s.1 + 1) (odd_add_sub_two_mul_add_one hj hk s.2)) := by
  rw [derivOp_def]
  simp_rw [sum_Icc_attach_eq_sum_range, bOdd_eq_bGen, sum_range_ite_lt]
  obtain ⟨m, rfl⟩ := hj
  obtain ⟨p, rfl⟩ := hk
  have hp : (2 * p + 1 - 1) / 2 = p := by omega
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have h1 : (1 - 1) / 2 = 0 := rfl
  have hmp : (2 * m + 1 + (2 * p + 1) - 1 - 1) / 2 = m + p := by omega
  have hmp1 : (2 * m + 1 + (2 * p + 1) + 1 - 1) / 2 = m + p + 1 := by omega
  have ht1 : ∀ t, (2 * (t + 1) - 1 - 1) / 2 = t := fun t ↦ by omega
  have ht2 : ∀ t, (2 * m + 1 + (2 * p + 1) - 2 * (t + 1) - 1 - 1) / 2 = m + p - 1 - t :=
    fun t ↦ by omega
  have ht3 : ∀ t, (2 * m + 1 + (2 * p + 1) - 2 * (t + 1) + 1 - 1) / 2 = m + p - t :=
    fun t ↦ by omega
  simp_rw [hp, hm, h1, hmp, hmp1, ht1, ht2, ht3]
  exact derivMode_derivOne_bGen_two R p m

/-- Explicit expansion of $\mathcal{D}_1(\mathcal{D}_k(b_{3,j}))$ for odd $j, k$. -/
theorem derivOne_derivOp_bOdd_two (R : Type*) [CommRing R]
    (k : ℕ) (hk : Odd k) (j : ℕ) (hj : Odd j) :
    derivOne R (derivOp R k hk (bOdd R 2 j hj)) =
      4 * (2 * (bOdd R 0 1 odd_one * bOdd R 2 (j + k - 1) (odd_add_sub_one hj hk)) +
        3 * (bOdd R 1 1 odd_one * bOdd R 1 (j + k - 1) (odd_add_sub_one hj hk)) +
        bOdd R 2 1 odd_one * bOdd R 0 (j + k - 1) (odd_add_sub_one hj hk) +
        bOdd R 2 (j + k + 1) (odd_add_add_one hj hk) +
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          2 * (bOdd R 1 (2 * s.1 + 1) (odd_two_mul_add_one s.1) *
            bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2)) -
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          2 * (bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 1 (j + k - 2 * s.1 + 1) (odd_add_sub_two_mul_add_one hj hk s.2)) +
        2 * (bOdd R 0 1 odd_one * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          (bOdd R 2 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 2 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2))) +
        bOdd R 1 1 odd_one * ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          (bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2)) +
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 2 (2 * s.1 + 1) (odd_two_mul_add_one s.1) *
            bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) -
        ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
          bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
            bOdd R 2 (j + k - 2 * s.1 + 1) (odd_add_sub_two_mul_add_one hj hk s.2)) := by
  rw [derivOp_def]
  simp_rw [sum_Icc_attach_eq_sum_range, bOdd_eq_bGen, sum_range_ite_lt]
  obtain ⟨m, rfl⟩ := hj
  obtain ⟨p, rfl⟩ := hk
  have hp : (2 * p + 1 - 1) / 2 = p := by omega
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have h1 : (1 - 1) / 2 = 0 := rfl
  have hmp : (2 * m + 1 + (2 * p + 1) - 1 - 1) / 2 = m + p := by omega
  have hmp1 : (2 * m + 1 + (2 * p + 1) + 1 - 1) / 2 = m + p + 1 := by omega
  have ht0 : ∀ t, (2 * (t + 1) + 1 - 1) / 2 = t + 1 := fun t ↦ by omega
  have ht1 : ∀ t, (2 * (t + 1) - 1 - 1) / 2 = t := fun t ↦ by omega
  have ht2 : ∀ t, (2 * m + 1 + (2 * p + 1) - 2 * (t + 1) - 1 - 1) / 2 = m + p - 1 - t :=
    fun t ↦ by omega
  have ht3 : ∀ t, (2 * m + 1 + (2 * p + 1) - 2 * (t + 1) + 1 - 1) / 2 = m + p - t :=
    fun t ↦ by omega
  simp_rw [hp, hm, h1, hmp, hmp1, ht0, ht1, ht2, ht3]
  exact derivOne_derivMode_bGen_two R p m

private lemma derivOne_derivMode_bGen_two_eq (R : Type*) [CommRing R] (r m : ℕ) :
    derivOne R (derivMode R r (bGen R 2 m)) = derivMode R r (derivOne R (bGen R 2 m)) := by
  rw [derivOne_derivMode_bGen_two, derivMode_derivOne_bGen_two]
  have htel1 := telescoping_bGen_sum R 1 1 r m
  have htel2 := telescoping_bGen_sum R 2 0 r m
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination 8 * htel1 + 4 * htel2

/-- The derivations $\mathcal{D}_1$ and $\mathcal{D}_{2r+1}$ commute for every $r \in \mathbb{N}$.
-/
theorem commutator_derivOne_derivMode (R : Type*) [CommRing R] (r : ℕ) :
    ⁅derivOne R, derivMode R r⁆ = 0 := by
  refine MvPolynomial.derivation_ext fun ⟨i, m⟩ ↦ ?_
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
  change derivOne R (derivMode R r (bGen R i m)) = derivMode R r (derivOne R (bGen R i m))
  fin_cases i
  · dsimp
    rw [derivOne_bGen_zero, derivMode_bGen_one_eq_derivOne]
  · dsimp
    rw [derivOne_bGen_one, derivMode_bGen_two_eq_derivOne]
  · dsimp
    exact derivOne_derivMode_bGen_two_eq R r m

/-- Pointwise commutativity of $\mathcal{D}_1$ and $\mathcal{D}_{2r+1}$ on `CoordPoly R`. -/
theorem commute_derivOne_derivMode_apply (R : Type*) [CommRing R] (r : ℕ) (p : CoordPoly R) :
    derivOne R (derivMode R r p) = derivMode R r (derivOne R p) := by
  have h := DFunLike.congr_fun (commutator_derivOne_derivMode R r) p
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h
  exact h

/-- The derivations $\mathcal{D}_1$ and $\mathcal{D}_k$ commute for every odd $k$. -/
theorem commutator_derivOne_derivOp (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k) :
    ⁅derivOne R, derivOp R k hk⁆ = 0 := by
  rw [derivOp_def]
  exact commutator_derivOne_derivMode R ((k - 1) / 2)

end CommutatorOne

/-! ### Symmetry of the cubic double sums -/

section DoubleSumSymmetry

/-- Oddness of `2 * s + l - 2 * n - 2` in the double-sum range. -/
theorem odd_two_mul_add_sub_two_mul_sub_two {k l s n : ℕ} (hl : Odd l)
    (hs : s ∈ Finset.Icc 1 ((k - 1) / 2)) (hn : n ∈ Finset.Icc 1 ((l - 1) / 2)) :
    Odd (2 * s + l - 2 * n - 2) := by
  obtain ⟨q, rfl⟩ := hl
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
  exact ⟨s + q - n - 1, by omega⟩

/-- Oddness of `j + k + l - 2 * s - 2 * n - 2` in the double-sum range. -/
theorem odd_add_add_sub_two_mul_sub_two_mul_sub_two {j k l s n : ℕ}
    (hj : Odd j) (hk : Odd k) (hl : Odd l)
    (hs : s ∈ Finset.Icc 1 ((k - 1) / 2)) (hn : n ∈ Finset.Icc 1 ((l - 1) / 2)) :
    Odd (j + k + l - 2 * s - 2 * n - 2) := by
  obtain ⟨m, rfl⟩ := hj
  obtain ⟨p, rfl⟩ := hk
  obtain ⟨q, rfl⟩ := hl
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
  exact ⟨m + p + q - s - n, by omega⟩

/-- The cubic double-sum expression appearing in the second-order expansion
$\mathcal{D}_l(\mathcal{D}_k(b_{1,j}))$. -/
def doubleSumExpr (R : Type*) [CommRing R] (x y : ℕ → CoordPoly R) (p q m : ℕ) :
    CoordPoly R :=
  ∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
    x u * y (t + q - 1 - u) * y (m + p - 1 - t) -
  ∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
    y u * x (t + q - 1 - u) * y (m + p - 1 - t) -
  ∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
    y t * x u * y (m + p + q - 2 - t - u)

private lemma sum_range_extend {R : Type*} [CommRing R] (p q : ℕ) (g : ℕ → CoordPoly R) :
    ∑ v ∈ Finset.range q, g v =
      ∑ v ∈ Finset.range (p + q), if v < q then g v else 0 := by
  rw [add_comm p q, Finset.sum_range_add]
  have h1 : ∑ v ∈ Finset.range q, (if v < q then g v else 0) = ∑ v ∈ Finset.range q, g v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_range.mp hv) h
  have h2 : ∑ v ∈ Finset.range p, (if q + v < q then g (q + v) else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with h
    · omega
    · rfl
  rw [h1, h2, add_zero]

private lemma doubleSumExpr_part1 {R : Type*} [CommRing R]
    (x y : ℕ → CoordPoly R) (p q m : ℕ) :
    (∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
      x u * y (t + q - 1 - u) * y (m + p - 1 - t)) =
    ∑ v ∈ Finset.range (p + q), if v < q then
      ∑ b ∈ Finset.Ico (q - 1 - v) (p + q - 1 - v),
        x v * y b * y (m + p + q - 2 - v - b) else 0 := by
  rw [Finset.sum_comm, sum_range_extend p q]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hv
  · refine Finset.sum_bij (fun t _ ↦ t + q - 1 - v) ?_ ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro t₁ ht₁ t₂ ht₂ h
      have ht₁' := Finset.mem_range.mp ht₁
      have ht₂' := Finset.mem_range.mp ht₂
      omega
    · intro b hb
      obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb
      exact ⟨b - (q - 1 - v), Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [show m + p - 1 - t = m + p + q - 2 - v - (t + q - 1 - v) from by omega]
  · rfl

private lemma doubleSumExpr_part2 {R : Type*} [CommRing R]
    (x y : ℕ → CoordPoly R) {p q : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
      y u * x (t + q - 1 - u) * y (m + p - 1 - t)) =
    ∑ v ∈ Finset.range (p + q),
      ∑ b ∈ Finset.Ico (q - 1 - v) (min q (p + q - 1 - v)),
        x v * y b * y (m + p + q - 2 - v - b) := by
  have h1 :
      (∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
        y u * x (t + q - 1 - u) * y (m + p - 1 - t)) =
      ∑ z ∈ (Finset.range p).sigma (fun _ ↦ Finset.range q),
        y z.2 * x (z.1 + q - 1 - z.2) * y (m + p - 1 - z.1) := by
    rw [Finset.sum_sigma']
  have h2 :
      (∑ v ∈ Finset.range (p + q),
        ∑ b ∈ Finset.Ico (q - 1 - v) (min q (p + q - 1 - v)),
          x v * y b * y (m + p + q - 2 - v - b)) =
      ∑ w ∈ (Finset.range (p + q)).sigma
        (fun v ↦ Finset.Ico (q - 1 - v) (min q (p + q - 1 - v))),
        x w.1 * y w.2 * y (m + p + q - 2 - w.1 - w.2) := by
    rw [Finset.sum_sigma']
  rw [h1, h2]
  refine Finset.sum_bij (fun z _ ↦ ⟨z.1 + q - 1 - z.2, z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨t, u⟩ hz
    obtain ⟨ht, hu⟩ := Finset.mem_sigma.mp hz
    dsimp at ht hu
    have ht' := Finset.mem_range.mp ht
    have hu' := Finset.mem_range.mp hu
    rw [Finset.mem_sigma]
    dsimp
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨t₁, u₁⟩ hz₁ ⟨t₂, u₂⟩ hz₂ h
    obtain ⟨ht₁, hu₁⟩ := Finset.mem_sigma.mp hz₁
    obtain ⟨ht₂, hu₂⟩ := Finset.mem_sigma.mp hz₂
    dsimp at ht₁ hu₁ ht₂ hu₂
    have ht₁' := Finset.mem_range.mp ht₁
    have hu₁' := Finset.mem_range.mp hu₁
    have ht₂' := Finset.mem_range.mp ht₂
    have hu₂' := Finset.mem_range.mp hu₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    have ht_eq : t₁ = t₂ := by omega
    subst ht_eq
    have hu_eq : u₁ = u₂ := h.2
    subst hu_eq
    rfl
  · rintro ⟨v, b⟩ hw
    obtain ⟨hv, hb⟩ := Finset.mem_sigma.mp hw
    dsimp at hv hb
    have hv' := Finset.mem_range.mp hv
    obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb
    refine ⟨⟨v + b + 1 - q, b⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      dsimp
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · ext
      · dsimp; omega
      · simp
  · rintro ⟨t, u⟩ hz
    obtain ⟨ht, hu⟩ := Finset.mem_sigma.mp hz
    dsimp at ht hu ⊢
    have ht' := Finset.mem_range.mp ht
    have hu' := Finset.mem_range.mp hu
    rw [mul_comm (y u) (x (t + q - 1 - u)),
      show m + p - 1 - t = m + p + q - 2 - (t + q - 1 - u) - u from by omega]

private lemma doubleSumExpr_part3 {R : Type*} [CommRing R]
    (x y : ℕ → CoordPoly R) (p q m : ℕ) :
    (∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
      y t * x u * y (m + p + q - 2 - t - u)) =
    ∑ v ∈ Finset.range (p + q), if v < q then
      ∑ b ∈ Finset.Ico 0 p, x v * y b * y (m + p + q - 2 - v - b) else 0 := by
  rw [Finset.sum_comm, sum_range_extend p q]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm (y b) (x v), show m + p + q - 2 - b - v = m + p + q - 2 - v - b from by omega]
  · rfl

private lemma doubleSumExpr_term_cases {R : Type*} [CommRing R]
    (F : ℕ → CoordPoly R) {p q v : ℕ} :
    (if v < q then ∑ b ∈ Finset.Ico (q - 1 - v) (p + q - 1 - v), F b else 0) -
      (∑ b ∈ Finset.Ico (q - 1 - v) (min q (p + q - 1 - v)), F b) -
      (if v < q then ∑ b ∈ Finset.Ico 0 p, F b else 0) =
    if v < p then
      if v < q then
        ∑ b ∈ Finset.Ico 0 (p + q - 1 - v), F b -
          ∑ b ∈ Finset.Ico 0 p, F b - ∑ b ∈ Finset.Ico 0 q, F b
      else
        -(∑ b ∈ Finset.Ico 0 q, F b)
    else
      if v < q then
        -(∑ b ∈ Finset.Ico 0 p, F b)
      else
        -(∑ b ∈ Finset.Ico 0 (p + q - 1 - v), F b) := by
  split_ifs with hqv hpv
  · have hmin : min q (p + q - 1 - v) = q := by omega
    rw [hmin]
    have hsplit1 := (Finset.sum_Ico_consecutive F
      (show q - 1 - v ≤ q by omega) (show q ≤ p + q - 1 - v by omega)).symm
    have hsplit2 := (Finset.sum_Ico_consecutive F
      (Nat.zero_le q) (show q ≤ p + q - 1 - v by omega)).symm
    rw [hsplit1, hsplit2]
    abel
  · have hmin : min q (p + q - 1 - v) = p + q - 1 - v := by omega
    rw [hmin]
    abel
  · have hlo : q - 1 - v = 0 := by omega
    have hmin : min q (p + q - 1 - v) = q := by omega
    rw [hlo, hmin]
    abel
  · have hlo : q - 1 - v = 0 := by omega
    have hmin : min q (p + q - 1 - v) = p + q - 1 - v := by omega
    rw [hlo, hmin]
    abel

/-- Symmetry of `doubleSumExpr` with respect to $p$ and $q$. -/
theorem doubleSumExpr_symm (R : Type*) [CommRing R]
    (x y : ℕ → CoordPoly R) (p q m : ℕ) :
    doubleSumExpr R x y p q m = doubleSumExpr R x y q p m := by
  by_cases hp0 : p = 0
  · subst hp0
    simp [doubleSumExpr]
  by_cases hq0 : q = 0
  · subst hq0
    simp [doubleSumExpr]
  have hp : 1 ≤ p := Nat.pos_of_ne_zero hp0
  have hq : 1 ≤ q := Nat.pos_of_ne_zero hq0
  have expand : ∀ a b : ℕ, 1 ≤ a →
      doubleSumExpr R x y a b m =
        ∑ v ∈ Finset.range (a + b),
          let F : ℕ → CoordPoly R := fun c ↦ x v * y c * y (m + a + b - 2 - v - c)
          if v < a then
            if v < b then
              ∑ c ∈ Finset.Ico 0 (a + b - 1 - v), F c -
                ∑ c ∈ Finset.Ico 0 a, F c - ∑ c ∈ Finset.Ico 0 b, F c
            else
              -(∑ c ∈ Finset.Ico 0 b, F c)
          else
            if v < b then
              -(∑ c ∈ Finset.Ico 0 a, F c)
            else
              -(∑ c ∈ Finset.Ico 0 (a + b - 1 - v), F c) := by
    intro a b ha
    rw [doubleSumExpr, doubleSumExpr_part1 x y a b m, doubleSumExpr_part2 x y ha m,
      doubleSumExpr_part3 x y a b m]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact doubleSumExpr_term_cases (fun c ↦ x v * y c * y (m + a + b - 2 - v - c))
  rw [expand p q hp, expand q p hq, add_comm p q]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hF : (fun c ↦ x v * y c * y (m + p + q - 2 - v - c)) =
      fun c ↦ x v * y c * y (m + q + p - 2 - v - c) := by
    ext c
    rw [show m + p + q - 2 - v - c = m + q + p - 2 - v - c from by omega]
  dsimp only
  rw [hF]
  split_ifs
  · abel
  · rfl
  · rfl
  · rfl

private lemma doubleSum_bOdd_eq_doubleSumExpr (R : Type*) [CommRing R]
    (a b : Fin 3) (k : ℕ) (hk : Odd k) (l : ℕ) (hl : Odd l) (j : ℕ) (hj : Odd j) :
    (∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R b (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R a (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R b (2 * s.1 + l - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hl s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R b (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R b (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R a (2 * s.1 + l - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hl s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R b (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R a (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R b (j + k + l - 2 * s.1 - 2 * n.1 - 2)
                (odd_add_add_sub_two_mul_sub_two_mul_sub_two hj hk hl s.2 n.2)) =
    doubleSumExpr R (bGen R a) (bGen R b) ((k - 1) / 2) ((l - 1) / 2) ((j - 1) / 2) := by
  simp_rw [sum_Icc_attach_eq_sum_range, bOdd_eq_bGen, sum_range_ite_lt, Finset.mul_sum]
  obtain ⟨m, rfl⟩ := hj
  obtain ⟨p, rfl⟩ := hk
  obtain ⟨q, rfl⟩ := hl
  have hp : (2 * p + 1 - 1) / 2 = p := by omega
  have hq : (2 * q + 1 - 1) / 2 = q := by omega
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hp, hq, hm, doubleSumExpr]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      have hi1 : (2 * m + 1 + (2 * p + 1) - 2 * (t + 1) - 1 - 1) / 2 = m + p - 1 - t := by omega
      have hi2 : (2 * (u + 1) - 1 - 1) / 2 = u := by omega
      have hi3 : (2 * (t + 1) + (2 * q + 1) - 2 * (u + 1) - 2 - 1) / 2 = t + q - 1 - u := by
        omega
      rw [hi1, hi2, hi3]
      ring
    · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      have hi1 : (2 * m + 1 + (2 * p + 1) - 2 * (t + 1) - 1 - 1) / 2 = m + p - 1 - t := by omega
      have hi2 : (2 * (u + 1) - 1 - 1) / 2 = u := by omega
      have hi3 : (2 * (t + 1) + (2 * q + 1) - 2 * (u + 1) - 2 - 1) / 2 = t + q - 1 - u := by
        omega
      rw [hi1, hi2, hi3]
      ring
  · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hi1 : (2 * (t + 1) - 1 - 1) / 2 = t := by omega
    have hi2 : (2 * (u + 1) - 1 - 1) / 2 = u := by omega
    have hi3 : (2 * m + 1 + (2 * p + 1) + (2 * q + 1) - 2 * (t + 1) - 2 * (u + 1) - 2 - 1) / 2 =
        m + p + q - 2 - t - u := by omega
    rw [hi1, hi2, hi3]
    ring

/-- Symmetry with respect to odd $k$ and $l$ of the first cubic double sum in
$\mathcal{D}_l(\mathcal{D}_k(b_{1,j}))$. -/
theorem doubleSum_D11_symm (R : Type*) [CommRing R]
    (k : ℕ) (hk : Odd k) (l : ℕ) (hl : Odd l) (j : ℕ) (hj : Odd j) :
    (∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R 2 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 0 (2 * s.1 + l - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hl s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 0 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R 0 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 2 (2 * s.1 + l - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hl s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R 2 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 0 (j + k + l - 2 * s.1 - 2 * n.1 - 2)
                (odd_add_add_sub_two_mul_sub_two_mul_sub_two hj hk hl s.2 n.2)) =
    (∑ s ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
        bOdd R 0 (j + l - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hl s.2) *
          ∑ n ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
            bOdd R 2 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 0 (2 * s.1 + k - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hk s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
        bOdd R 0 (j + l - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hl s.2) *
          ∑ n ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
            bOdd R 0 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 2 (2 * s.1 + k - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hk s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
        bOdd R 0 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          ∑ n ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
            bOdd R 2 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 0 (j + l + k - 2 * s.1 - 2 * n.1 - 2)
                (odd_add_add_sub_two_mul_sub_two_mul_sub_two hj hl hk s.2 n.2)) := by
  rw [doubleSum_bOdd_eq_doubleSumExpr R 2 0 k hk l hl j hj,
    doubleSum_bOdd_eq_doubleSumExpr R 2 0 l hl k hk j hj,
    doubleSumExpr_symm]

/-- Symmetry with respect to odd $k$ and $l$ of the second cubic double sum in
$\mathcal{D}_l(\mathcal{D}_k(b_{1,j}))$. -/
theorem doubleSum_D12_symm (R : Type*) [CommRing R]
    (k : ℕ) (hk : Odd k) (l : ℕ) (hl : Odd l) (j : ℕ) (hj : Odd j) :
    (∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R 0 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 1 (2 * s.1 + l - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hl s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 1 (j + k - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hk s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R 1 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 0 (2 * s.1 + l - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hl s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
        bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          ∑ n ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
            bOdd R 0 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 1 (j + k + l - 2 * s.1 - 2 * n.1 - 2)
                (odd_add_add_sub_two_mul_sub_two_mul_sub_two hj hk hl s.2 n.2)) =
    (∑ s ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
        bOdd R 1 (j + l - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hl s.2) *
          ∑ n ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
            bOdd R 0 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 1 (2 * s.1 + k - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hk s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
        bOdd R 1 (j + l - 2 * s.1 - 1) (odd_add_sub_two_mul_sub_one hj hl s.2) *
          ∑ n ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
            bOdd R 1 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 0 (2 * s.1 + k - 2 * n.1 - 2)
                (odd_two_mul_add_sub_two_mul_sub_two hk s.2 n.2) -
      ∑ s ∈ (Finset.Icc 1 ((l - 1) / 2)).attach,
        bOdd R 1 (2 * s.1 - 1) (odd_two_mul_sub_one s.2) *
          ∑ n ∈ (Finset.Icc 1 ((k - 1) / 2)).attach,
            bOdd R 0 (2 * n.1 - 1) (odd_two_mul_sub_one n.2) *
              bOdd R 1 (j + l + k - 2 * s.1 - 2 * n.1 - 2)
                (odd_add_add_sub_two_mul_sub_two_mul_sub_two hj hl hk s.2 n.2)) := by
  rw [doubleSum_bOdd_eq_doubleSumExpr R 0 1 k hk l hl j hj,
    doubleSum_bOdd_eq_doubleSumExpr R 0 1 l hl k hk j hj,
    doubleSumExpr_symm]

end DoubleSumSymmetry

/-! ### Commutativity of $\mathcal{D}_k$ and $\mathcal{D}_l$ -/

section MainTheorem

private def derivModeModeExpand (R : Type*) [CommRing R] (p q m : ℕ) : CoordPoly R :=
  bGen R 2 (m + p + q) +
  ∑ v ∈ Finset.range (p + q), bGen R 2 v * bGen R 0 (m + p + q - 1 - v) +
  (∑ t ∈ Finset.range p, bGen R 1 t * bGen R 1 (m + p + q - 1 - t) +
    ∑ u ∈ Finset.range q, bGen R 1 u * bGen R 1 (m + p + q - 1 - u) -
    ∑ v ∈ Finset.range (p + q), bGen R 1 v * bGen R 1 (m + p + q - 1 - v)) -
  (∑ u ∈ Finset.range q, bGen R 0 u * bGen R 2 (m + p + q - 1 - u) +
    ∑ t ∈ Finset.range p, bGen R 0 t * bGen R 2 (m + p + q - 1 - t)) +
  ∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
    bGen R 0 t * bGen R 0 u * bGen R 2 (m + p + q - 2 - t - u) +
  ∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
    bGen R 1 t * bGen R 1 u * bGen R 0 (m + p + q - 2 - t - u) +
  doubleSumExpr R (bGen R 2) (bGen R 0) p q m +
  doubleSumExpr R (bGen R 0) (bGen R 1) p q m

private lemma sum_range_add_shift {R : Type*} [CommRing R] (f : ℕ → ℕ → CoordPoly R)
    (p q m : ℕ) :
    ∑ u ∈ Finset.range q, f u (m + p + q - 1 - u) +
      ∑ t ∈ Finset.range p, f (t + q) (m + p - 1 - t) =
    ∑ v ∈ Finset.range (p + q), f v (m + p + q - 1 - v) := by
  rw [add_comm p q, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [add_comm q t, show m + p + q - 1 - (t + q) = m + p - 1 - t from by omega]

private lemma derivMode_bGen_zero_of_lt (R : Type*) [CommRing R] (q m p t : ℕ) (ht : t < p) :
    derivMode R q (bGen R 0 (m + p - 1 - t)) =
      bGen R 1 (m + p + q - 1 - t) +
        ∑ u ∈ Finset.range q,
          (bGen R 1 u * bGen R 0 (m + p + q - 2 - t - u) -
            bGen R 0 u * bGen R 1 (m + p + q - 2 - t - u)) := by
  rw [derivMode_bGen_zero, show m + p - 1 - t + q = m + p + q - 1 - t from by omega]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show m + p + q - 1 - t - 1 - u = m + p + q - 2 - t - u from by omega]

private lemma derivMode_bGen_one_of_lt (R : Type*) [CommRing R] (q m p t : ℕ) (ht : t < p) :
    derivMode R q (bGen R 1 (m + p - 1 - t)) =
      bGen R 2 (m + p + q - 1 - t) +
        ∑ u ∈ Finset.range q,
          (bGen R 2 u * bGen R 0 (m + p + q - 2 - t - u) -
            bGen R 0 u * bGen R 2 (m + p + q - 2 - t - u)) := by
  rw [derivMode_bGen_one, show m + p - 1 - t + q = m + p + q - 1 - t from by omega]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show m + p + q - 1 - t - 1 - u = m + p + q - 2 - t - u from by omega]

private lemma derivMode_derivMode_bGen_zero (R : Type*) [CommRing R] (p q m : ℕ) :
    derivMode R q (derivMode R p (bGen R 0 m)) = derivModeModeExpand R p q m := by
  rw [derivMode_bGen_zero, map_add, map_sum, derivMode_bGen_one]
  have hbody :
      (∑ t ∈ Finset.range p,
        derivMode R q (bGen R 1 t * bGen R 0 (m + p - 1 - t) -
          bGen R 0 t * bGen R 1 (m + p - 1 - t))) =
      ∑ t ∈ Finset.range p,
        ((bGen R 2 (t + q) + ∑ u ∈ Finset.range q,
            (bGen R 2 u * bGen R 0 (t + q - 1 - u) -
              bGen R 0 u * bGen R 2 (t + q - 1 - u))) * bGen R 0 (m + p - 1 - t) +
          bGen R 1 t * (bGen R 1 (m + p + q - 1 - t) + ∑ u ∈ Finset.range q,
            (bGen R 1 u * bGen R 0 (m + p + q - 2 - t - u) -
              bGen R 0 u * bGen R 1 (m + p + q - 2 - t - u))) -
          (bGen R 1 (t + q) + ∑ u ∈ Finset.range q,
            (bGen R 1 u * bGen R 0 (t + q - 1 - u) -
              bGen R 0 u * bGen R 1 (t + q - 1 - u))) * bGen R 1 (m + p - 1 - t) -
          bGen R 0 t * (bGen R 2 (m + p + q - 1 - t) + ∑ u ∈ Finset.range q,
            (bGen R 2 u * bGen R 0 (m + p + q - 2 - t - u) -
              bGen R 0 u * bGen R 2 (m + p + q - 2 - t - u)))) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivMode_bGen_zero_of_lt R q m p t ht', derivMode_bGen_one_of_lt R q m p t ht',
      derivMode_bGen_one, derivMode_bGen_zero]
    ring
  rw [hbody]
  simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  have hshift20 := sum_range_add_shift (fun a b ↦ bGen R 2 a * bGen R 0 b) p q m
  have hshift11 := sum_range_add_shift (fun a b ↦ bGen R 1 a * bGen R 1 b) p q m
  rw [derivModeModeExpand, doubleSumExpr, doubleSumExpr, ← hshift20, ← hshift11]
  abel

private lemma sum_range_add_symm {R : Type*} [CommRing R] (a b : Fin 3) (p q m : ℕ) :
    ∑ v ∈ Finset.range (p + q), bGen R a v * bGen R b (m + p + q - 1 - v) =
      ∑ v ∈ Finset.range (q + p), bGen R a v * bGen R b (m + q + p - 1 - v) := by
  rw [add_comm p q]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show m + p + q - 1 - v = m + q + p - 1 - v from by omega]

private lemma sum_range_double_symm {R : Type*} [CommRing R] (a b : Fin 3) (p q m : ℕ) :
    (∑ t ∈ Finset.range p, ∑ u ∈ Finset.range q,
      bGen R a t * bGen R a u * bGen R b (m + p + q - 2 - t - u)) =
    ∑ u ∈ Finset.range q, ∑ t ∈ Finset.range p,
      bGen R a u * bGen R a t * bGen R b (m + q + p - 2 - u - t) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_comm (bGen R a t) (bGen R a u),
    show m + p + q - 2 - t - u = m + q + p - 2 - u - t from by omega]

private lemma derivModeModeExpand_symm (R : Type*) [CommRing R] (p q m : ℕ) :
    derivModeModeExpand R p q m = derivModeModeExpand R q p m := by
  rw [derivModeModeExpand, derivModeModeExpand]
  have hlead : bGen R 2 (m + p + q) = bGen R 2 (m + q + p) := by
    rw [add_assoc, add_comm p q, ← add_assoc]
  have hidx : ∀ r, ∑ t ∈ Finset.range r, bGen R 1 t * bGen R 1 (m + p + q - 1 - t) =
      ∑ t ∈ Finset.range r, bGen R 1 t * bGen R 1 (m + q + p - 1 - t) := fun r ↦
    Finset.sum_congr rfl fun t _ ↦ by rw [show m + p + q - 1 - t = m + q + p - 1 - t from by omega]
  have hidx02 : ∀ r, ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 2 (m + p + q - 1 - t) =
      ∑ t ∈ Finset.range r, bGen R 0 t * bGen R 2 (m + q + p - 1 - t) := fun r ↦
    Finset.sum_congr rfl fun t _ ↦ by rw [show m + p + q - 1 - t = m + q + p - 1 - t from by omega]
  rw [hlead, sum_range_add_symm (R := R) 2 0 p q m, sum_range_add_symm (R := R) 1 1 p q m,
    hidx p, hidx q, hidx02 p, hidx02 q,
    sum_range_double_symm (R := R) 0 2 p q m, sum_range_double_symm (R := R) 1 0 p q m,
    doubleSumExpr_symm R (bGen R 2) (bGen R 0) p q m,
    doubleSumExpr_symm R (bGen R 0) (bGen R 1) p q m]
  abel

private lemma derivMode_commute_bGen_zero (R : Type*) [CommRing R] (p q m : ℕ) :
    derivMode R p (derivMode R q (bGen R 0 m)) =
      derivMode R q (derivMode R p (bGen R 0 m)) := by
  rw [derivMode_derivMode_bGen_zero, derivMode_derivMode_bGen_zero, derivModeModeExpand_symm]

private lemma derivMode_commute_bGen_one (R : Type*) [CommRing R] (p q m : ℕ) :
    derivMode R p (derivMode R q (bGen R 1 m)) =
      derivMode R q (derivMode R p (bGen R 1 m)) := by
  rw [derivMode_bGen_one_eq_derivOne, derivMode_bGen_one_eq_derivOne,
    ← commute_derivOne_derivMode_apply, ← commute_derivOne_derivMode_apply,
    derivMode_commute_bGen_zero]

private lemma derivMode_commute_bGen_two (R : Type*) [CommRing R] (p q m : ℕ) :
    derivMode R p (derivMode R q (bGen R 2 m)) =
      derivMode R q (derivMode R p (bGen R 2 m)) := by
  rw [derivMode_bGen_two_eq_derivOne, derivMode_bGen_two_eq_derivOne,
    ← commute_derivOne_derivMode_apply, ← commute_derivOne_derivMode_apply,
    derivMode_commute_bGen_one]

/-- All mode derivations $\mathcal{D}_{2p+1}$ and $\mathcal{D}_{2q+1}$ commute on
`CoordPoly R`. -/
theorem commutator_derivMode (R : Type*) [CommRing R] (p q : ℕ) :
    ⁅derivMode R p, derivMode R q⁆ = 0 := by
  refine MvPolynomial.derivation_ext fun ⟨i, m⟩ ↦ ?_
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
  change derivMode R p (derivMode R q (bGen R i m)) =
    derivMode R q (derivMode R p (bGen R i m))
  fin_cases i
  · exact derivMode_commute_bGen_zero R p q m
  · exact derivMode_commute_bGen_one R p q m
  · exact derivMode_commute_bGen_two R p q m

/-- All odd-indexed polynomial vector field derivations $\mathcal{D}_k$ and $\mathcal{D}_l$
commute on `CoordPoly R`: $[\mathcal{D}_k, \mathcal{D}_l] = 0$. -/
theorem comthm (R : Type*) [CommRing R] (k l : ℕ) (hk : Odd k) (hl : Odd l) :
    ⁅derivOp R k hk, derivOp R l hl⁆ = 0 := by
  rw [derivOp_def, derivOp_def]
  exact commutator_derivMode R ((k - 1) / 2) ((l - 1) / 2)

/-- Specialization of commutativity $[\mathcal{D}_k, \mathcal{D}_l] = 0$ to `CoordPoly ℂ`. -/
theorem comthm_complex (k l : ℕ) (hk : Odd k) (hl : Odd l) :
    ⁅derivOp ℂ k hk, derivOp ℂ l hl⁆ = 0 :=
  comthm ℂ k l hk hl

/-- Commutativity $[\mathcal{D}_k, \mathcal{D}_l] = 0$ in `TauCeti.derivationLieAlgebra`. -/
theorem commutator_derivOpLie (R : Type*) [CommRing R]
    (k l : ℕ) (hk : Odd k) (hl : Odd l) :
    ⁅derivOpLie R k hk, derivOpLie R l hl⁆ = 0 :=
  (derivOpLie_bracket_eq_zero_iff k l hk hl).mpr (comthm R k l hk hl)

/-- Pointwise commutativity of $\mathcal{D}_k$ and $\mathcal{D}_l$ on every polynomial
$p \in R[b_{i,2j-1}]$. -/
theorem commute_derivOp_apply (R : Type*) [CommRing R]
    (k l : ℕ) (hk : Odd k) (hl : Odd l) (p : CoordPoly R) :
    derivOp R k hk (derivOp R l hl p) = derivOp R l hl (derivOp R k hk p) := by
  have h := DFunLike.congr_fun (comthm R k l hk hl) p
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h
  exact h

/-- Iterated directional derivative of a polynomial $P$ along `polyVecField k hk` followed by
`polyVecField l hl` at $b \in \mathbb{C}^\infty$. -/
theorem hasDerivAt_evalCInf_commutator_polyVecField
    (k l : ℕ) (hk : Odd k) (hl : Odd l) (P : CoordPoly ℂ) (b : CInf) :
    HasDerivAt (fun t : ℂ ↦ deriv (fun s : ℂ ↦
      evalCInf P ((b + t • polyVecField k hk b) +
        s • polyVecField l hl (b + t • polyVecField k hk b))) 0)
      (evalCInf (derivOp ℂ k hk (derivOp ℂ l hl P)) b) 0 := by
  have hfun :
      (fun t : ℂ ↦ deriv (fun s : ℂ ↦
        evalCInf P ((b + t • polyVecField k hk b) +
          s • polyVecField l hl (b + t • polyVecField k hk b))) 0) =
      fun t : ℂ ↦ evalCInf (derivOp ℂ l hl P) (b + t • polyVecField k hk b) := by
    ext t
    exact deriv_evalCInf_polyVecField l hl P (b + t • polyVecField k hk b)
  rw [hfun]
  exact hasDerivAt_evalCInf_polyVecField k hk (derivOp ℂ l hl P) b

/-- At every point $b \in \mathbb{C}^\infty$ and on every polynomial $P$, the directional
derivatives along `polyVecField k hk` and `polyVecField l hl` commute. -/
theorem evalCInf_commutator_polyVecField
    (k l : ℕ) (hk : Odd k) (hl : Odd l) (P : CoordPoly ℂ) (b : CInf) :
    deriv (fun t : ℂ ↦ deriv (fun s : ℂ ↦
      evalCInf P ((b + t • polyVecField k hk b) +
        s • polyVecField l hl (b + t • polyVecField k hk b))) 0) 0 =
    deriv (fun s : ℂ ↦ deriv (fun t : ℂ ↦
      evalCInf P ((b + s • polyVecField l hl b) +
        t • polyVecField k hk (b + s • polyVecField l hl b))) 0) 0 := by
  rw [(hasDerivAt_evalCInf_commutator_polyVecField k l hk hl P b).deriv,
    (hasDerivAt_evalCInf_commutator_polyVecField l k hl hk P b).deriv,
    commute_derivOp_apply ℂ k l hk hl P]

/-- On every finite stage $\mathbb{C}^{3g}$, the directional derivatives along
`polyVecFieldStage g k hk` and `polyVecFieldStage g l hl` commute on every polynomial $P$. -/
theorem evalC3_commutator_polyVecFieldStage
    (g k l : ℕ) (hk : Odd k) (hl : Odd l) (P : CoordPoly ℂ) (x : C3 g) :
    deriv (fun t : ℂ ↦ deriv (fun s : ℂ ↦
      evalC3 g P ((x + t • polyVecFieldStage g k hk x) +
        s • polyVecFieldStage g l hl (x + t • polyVecFieldStage g k hk x))) 0) 0 =
    deriv (fun s : ℂ ↦ deriv (fun t : ℂ ↦
      evalC3 g P ((x + s • polyVecFieldStage g l hl x) +
        t • polyVecFieldStage g k hk (x + s • polyVecFieldStage g l hl x))) 0) 0 := by
  have h1 :
      (fun t : ℂ ↦ deriv (fun s : ℂ ↦
        evalC3 g P ((x + t • polyVecFieldStage g k hk x) +
          s • polyVecFieldStage g l hl (x + t • polyVecFieldStage g k hk x))) 0) =
      fun t : ℂ ↦ evalC3 g (derivOp ℂ l hl P) (x + t • polyVecFieldStage g k hk x) := by
    ext t
    exact (hasDerivAt_evalC3_polyVecFieldStage g l hl P
      (x + t • polyVecFieldStage g k hk x)).deriv
  have h2 :
      (fun s : ℂ ↦ deriv (fun t : ℂ ↦
        evalC3 g P ((x + s • polyVecFieldStage g l hl x) +
          t • polyVecFieldStage g k hk (x + s • polyVecFieldStage g l hl x))) 0) =
      fun s : ℂ ↦ evalC3 g (derivOp ℂ k hk P) (x + s • polyVecFieldStage g l hl x) := by
    ext s
    exact (hasDerivAt_evalC3_polyVecFieldStage g k hk P
      (x + s • polyVecFieldStage g l hl x)).deriv
  rw [h1, h2, (hasDerivAt_evalC3_polyVecFieldStage g k hk (derivOp ℂ l hl P) x).deriv,
    (hasDerivAt_evalC3_polyVecFieldStage g l hl (derivOp ℂ k hk P) x).deriv,
    commute_derivOp_apply ℂ k l hk hl P]

end MainTheorem

/-! ### Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- Concrete non-vacuity witness: `derivOp ℂ 1 odd_one` and `derivOp ℂ 3 (by decide)` are
distinct derivations on `CoordPoly ℂ`. -/
theorem derivOp_one_ne_derivOp_three_complex :
    derivOp ℂ 1 odd_one ≠ derivOp ℂ 3 (by decide) := by
  intro h
  have happ : derivOp ℂ 1 odd_one (bGen ℂ 0 0) = derivOp ℂ 3 (by decide) (bGen ℂ 0 0) := by
    rw [h]
  rw [derivOp_one_bGen_zero_zero_complex, derivOp_three_bGen_zero_zero_complex,
    bGen_def, bGen_def, MvPolynomial.X_inj] at happ
  exact absurd (congrArg Prod.snd happ) (by decide)

/-- Concrete non-vacuity witness: `derivOp ℂ 1 odd_one` and `derivOp ℂ 3 (by decide)` commute.
-/
theorem commutator_derivOp_one_three_complex :
    ⁅derivOp ℂ 1 odd_one, derivOp ℂ 3 (by decide)⁆ = 0 :=
  comthm_complex 1 3 odd_one (by decide)

end ConcreteWitnesses

end

end Papers.arxiv_2512_14605
