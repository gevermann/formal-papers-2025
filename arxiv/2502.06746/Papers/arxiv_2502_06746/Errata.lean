module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Białożyt, "Medial Axis in
   Pseudo-Euclidean Spaces", arXiv:2502.06746, https://arxiv.org/abs/2502.06746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06746.RegularityAndNash

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples for Errata and Hypothesis Sharpness in `arXiv:2502.06746v1`

Genuine-carrier counterexamples (under standard Lean axioms) refuting mathematical errata 1–4
and verifying sharpness of the omitted positive-dimension and nonempty-limit hypotheses in
`main.tex`:

## Main declarations

1. **`main.tex:73-75` (Erratum 1)**: `erratum_quadratic_triangle_euclidean` and
   `erratum_quadratic_triangle_pseudoEuclidean` disprove both quadratic triangle inequalities on
   2-dimensional Euclidean and pseudo-Euclidean subspaces.
2. **`main.tex:160-162` (Erratum 2)**: `erratum_medialAxis_vacantAxis_parentheses` refutes the
   unparenthesized formula `(Set.univ \ ⋃ a, strictNormalSet X a) ∪ vacantAxis X = medialAxis X`
   for both a nonempty closed half-diagonal ray in `PseudoEuclid 1 1` and `X = ∅`.
3. **`main.tex:194-196` (Erratum 3)**: `erratum_example1_rho_nonzero` and
   `erratum_example1_closestPoints_wrong_point` disprove $\rho(\boldsymbol{v}) = 0$ and
   $m(\boldsymbol{v}) = \{(v, v^2/(1 + v^2), v)\}$ on $V$ in Example 3.6.
4. **`main.tex:262-265` (Erratum 4)**: `erratum_localization_L_eq_one` shows Lemma 3.12 fails for
   $L = 1$ in `PseudoEuclid 1 1`.
5. **`main.tex:374-379` (Theorem 6.2 positive-dimension sharpness)**: `sharpness_codim_full_space`
   shows Theorem 6.2 requires $\mathrm{codim}\, X < l + p$ ($\dim X \ge 1$): for
   $X = \{0\} \subset \mathbb{R}_{(1,0)}$, $0 \in m(x)$ for every $x$, yet $0 \in Reg_1^0 X$.
6. **`main.tex:327-330` (Lemma 5.3 nonempty-limit sharpness)**: `sharpness_kuratowski_empty_limit`
   shows Lemma 5.3 requires $X_0 \neq \emptyset$: Kuratowski convergence of $X_n = \{n\}$ to
   $\emptyset$ fails to preserve $\rho(0, X_n) = n^2 \to +\infty$.
-/

public section

namespace Papers.arxiv_2502_06746

open Filter Set Topology
open scoped BigOperators Manifold Topology

/-! ### Shared Coordinate Helpers -/

section Helpers

private lemma pseudoQuad_20_sub (x y : PseudoEuclid 2 0) :
    pseudoQuad 2 0 (x - y) = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, leftNorm_sq, rightNorm_sq]
  simp [Fin.sum_univ_two]

private lemma pseudoQuad_11_sub (x y : PseudoEuclid 1 1) :
    pseudoQuad 1 1 (x - y) = (x 0 - y 0) ^ 2 - (x 1 - y 1) ^ 2 := by
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, leftNorm_sq, rightNorm_sq]
  simp

private lemma pseudoQuad_21_sub (x y : PseudoEuclid 2 1) :
    pseudoQuad 2 1 (x - y) =
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 - (x 2 - y 2) ^ 2 := by
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, leftNorm_sq, rightNorm_sq]
  simp [Fin.sum_univ_two]

private lemma pseudoQuad_10_sub (x y : PseudoEuclid 1 0) :
    pseudoQuad 1 0 (x - y) = (x 0 - y 0) ^ 2 := by
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, leftNorm_sq, rightNorm_sq]
  simp

private lemma coord_abs_sub_lt_of_mem_ball {l p : ℕ} {a b : PseudoEuclid l p} {r : ℝ}
    (hb : b ∈ Metric.ball a r) (i : Fin (l + p)) : |b i - a i| < r := by
  have h1 : ‖(b - a) i‖ ≤ ‖b - a‖ := PiLp.norm_apply_le (b - a) i
  have h2 : ‖b - a‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hb
  have h3 : |b i - a i| = ‖(b - a) i‖ := by simp [Real.norm_eq_abs, PiLp.sub_apply]
  linarith

end Helpers

/-! ### Erratum 1: Quadratic Triangle Inequalities (`main.tex:73-75`) -/

section Erratum1

/-- **Erratum 1a (`main.tex:74`)**: In `PseudoEuclid 2 0`, $x = (1, 0)$ and $y = (1, 1)$ span a
2-dimensional Euclidean subspace, yet $|Q(x + y)| = 5 > 3 = |Q(x)| + |Q(y)|$. -/
theorem erratum_quadratic_triangle_euclidean :
    let x : PseudoEuclid 2 0 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let y : PseudoEuclid 2 0 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    IsEuclideanSubspace2D (Submodule.span ℝ ({x, y} : Set (PseudoEuclid 2 0))) ∧
      |pseudoQuad 2 0 x| + |pseudoQuad 2 0 y| < |pseudoQuad 2 0 (x + y)| := by
  intro x y
  let V := Submodule.span ℝ ({x, y} : Set (PseudoEuclid 2 0))
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hx_mem : x ∈ V := Submodule.subset_span (by simp)
    have hy_mem : y ∈ V := Submodule.subset_span (by simp)
    have hz_eq : z = (z 0 - z 1) • x + (z 1) • y := by
      ext i; fin_cases i <;> simp [x, y]
    rw [hz_eq]
    exact V.add_mem (V.smul_mem _ hx_mem) (V.smul_mem _ hy_mem)
  have hfin : Module.finrank ℝ V = 2 := by
    rw [hV_top, finrank_top, finrank_euclideanSpace_fin]
  have haniso : ((pseudoQuad 2 0).comp V.subtype).Anisotropic := by
    intro v hv
    have h0 : pseudoQuad 2 0 ((v : PseudoEuclid 2 0) - 0) = 0 := by simpa using hv
    rw [pseudoQuad_20_sub] at h0
    apply Subtype.ext
    ext i; fin_cases i <;> simp at h0 ⊢ <;> nlinarith
  have hQx : pseudoQuad 2 0 x = 1 := by
    rw [← sub_zero x, pseudoQuad_20_sub]; simp [x]
  have hQy : pseudoQuad 2 0 y = 2 := by
    rw [← sub_zero y, pseudoQuad_20_sub]; simp [y]; norm_num
  have hQxy : pseudoQuad 2 0 (x + y) = 5 := by
    rw [← sub_zero (x + y), pseudoQuad_20_sub]; simp [x, y]; norm_num
  refine ⟨isEuclideanSubspace2D_iff.mpr ⟨hfin, haniso⟩, ?_⟩
  rw [hQx, hQy, hQxy]
  norm_num

/-- **Erratum 1b (`main.tex:75`)**: In `PseudoEuclid 1 1`, $x = (1, 0)$ and $y = (0, 1)$ span a
2-dimensional pseudo-Euclidean subspace, yet $|Q(x + y)| = 0 < 2 = |Q(x)| + |Q(y)|$. -/
theorem erratum_quadratic_triangle_pseudoEuclidean :
    let x : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let y : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    IsPseudoEuclideanSubspace2D (Submodule.span ℝ ({x, y} : Set (PseudoEuclid 1 1))) ∧
      |pseudoQuad 1 1 (x + y)| < |pseudoQuad 1 1 x| + |pseudoQuad 1 1 y| := by
  intro x y
  let V := Submodule.span ℝ ({x, y} : Set (PseudoEuclid 1 1))
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hx_mem : x ∈ V := Submodule.subset_span (by simp)
    have hy_mem : y ∈ V := Submodule.subset_span (by simp)
    have hz_eq : z = (z 0) • x + (z 1) • y := by
      ext i; fin_cases i <;> simp [x, y]
    rw [hz_eq]
    exact V.add_mem (V.smul_mem _ hx_mem) (V.smul_mem _ hy_mem)
  have hfin : Module.finrank ℝ V = 2 := by
    rw [hV_top, finrank_top, finrank_euclideanSpace_fin]
  have hnondeg : ((pseudoQuad 1 1).comp V.subtype).Nondegenerate := by
    let e : ((pseudoQuad 1 1).comp V.subtype).IsometryEquiv (pseudoQuad 1 1) :=
      { toLinearEquiv := LinearEquiv.ofTop V hV_top
        map_app' := fun _ ↦ rfl }
    exact e.nondegenerate_iff.mpr (nondegenerate_pseudoQuad 1 1)
  have hnot_aniso : ¬ ((pseudoQuad 1 1).comp V.subtype).Anisotropic := by
    intro haniso
    have hxyV : x + y ∈ V := hV_top ▸ Submodule.mem_top
    have hq0 : ((pseudoQuad 1 1).comp V.subtype) ⟨x + y, hxyV⟩ = 0 := by
      change pseudoQuad 1 1 (x + y) = 0
      rw [← sub_zero (x + y), pseudoQuad_11_sub]
      simp [x, y]
    have hzero := congrArg (fun v : V ↦ (v : PseudoEuclid 1 1) 0) (haniso ⟨x + y, hxyV⟩ hq0)
    simp [x, y] at hzero
  have hQx : pseudoQuad 1 1 x = 1 := by
    rw [← sub_zero x, pseudoQuad_11_sub]; simp [x]
  have hQy : pseudoQuad 1 1 y = -1 := by
    rw [← sub_zero y, pseudoQuad_11_sub]; simp [y]
  have hQxy : pseudoQuad 1 1 (x + y) = 0 := by
    rw [← sub_zero (x + y), pseudoQuad_11_sub]; simp [x, y]
  refine ⟨isPseudoEuclideanSubspace2D_iff.mpr ⟨hfin, hnondeg, hnot_aniso⟩, ?_⟩
  rw [hQx, hQy, hQxy]
  norm_num

end Erratum1

/-! ### Erratum 2: Missing Parentheses in `M_X` Decomposition (`main.tex:160-162`) -/

section Erratum2

/-- **Erratum 2 (`main.tex:160-162`)**: Without parentheses around
`(\bigcup a, \mathcal{N}'(a)) \cup W_X`, standard precedence gives
`(Set.univ \ ⋃ a, strictNormalSet X a) ∪ vacantAxis X ≠ medialAxis X`, refuted both by the
nonempty closed half-diagonal ray `X = {![t, t] | t ≥ 0}` in `PseudoEuclid 1 1` and by `X = ∅`.
-/
theorem erratum_medialAxis_vacantAxis_parentheses :
    (let X : Set (PseudoEuclid 1 1) := {x | 0 ≤ x 0 ∧ x 1 = x 0}
     let p : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
     IsClosed X ∧ X.Nonempty ∧ p ∈ vacantAxis X \ medialAxis X ∧
       (Set.univ \ ⋃ a, strictNormalSet X a) ∪ vacantAxis X ≠ medialAxis X) ∧
    (IsClosed (∅ : Set (PseudoEuclid 1 1)) ∧
      (0 : PseudoEuclid 1 1) ∈ vacantAxis (∅ : Set (PseudoEuclid 1 1)) \
        medialAxis (∅ : Set (PseudoEuclid 1 1)) ∧
      (Set.univ \ ⋃ a, strictNormalSet (∅ : Set (PseudoEuclid 1 1)) a) ∪
          vacantAxis (∅ : Set (PseudoEuclid 1 1)) ≠
        medialAxis (∅ : Set (PseudoEuclid 1 1))) := by
  refine ⟨?_, ?_⟩
  · intro X p
    have hcont : ∀ i : Fin 2, Continuous (fun x : PseudoEuclid 1 1 ↦ x i) :=
      fun i ↦ (EuclideanSpace.proj i).continuous
    have hXc : IsClosed X :=
      (isClosed_le continuous_const (hcont 0)).inter (isClosed_eq (hcont 1) (hcont 0))
    have hXne : X.Nonempty := ⟨0, le_rfl, rfl⟩
    have hp_vac : p ∈ vacantAxis X := by
      rw [mem_vacantAxis_iff, eq_empty_iff_forall_notMem]
      intro x hx
      have hxX := (mem_closestPoints_iff.mp hx).1
      let q : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 + 1, x 0 + 1]
      have hqX : q ∈ X := ⟨by change 0 ≤ x 0 + 1; linarith [hxX.1], rfl⟩
      have hmin := (mem_closestPoints_iff.mp hx).2 q hqX
      rw [pseudoQuad_11_sub, pseudoQuad_11_sub, hxX.2] at hmin
      have hq0 : q 0 = x 0 + 1 := rfl
      have hq1 : q 1 = x 0 + 1 := rfl
      have hp0 : p 0 = 0 := rfl
      have hp1 : p 1 = -1 := rfl
      rw [hq0, hq1, hp0, hp1] at hmin
      linarith [hxX.1]
    have hp_not_med : p ∉ medialAxis X := by
      intro hpM
      obtain ⟨x, hx, -⟩ := mem_medialAxis_iff.mp hpM
      rw [mem_vacantAxis_iff.mp hp_vac] at hx
      exact hx
    refine ⟨hXc, hXne, ⟨hp_vac, hp_not_med⟩, fun heq ↦ ?_⟩
    have hp_lhs : p ∈ (Set.univ \ ⋃ a, strictNormalSet X a) ∪ vacantAxis X := Or.inr hp_vac
    rw [heq] at hp_lhs
    exact hp_not_med hp_lhs
  · have hvac0 : (0 : PseudoEuclid 1 1) ∈ vacantAxis (∅ : Set (PseudoEuclid 1 1)) := by
      rw [mem_vacantAxis_iff, eq_empty_iff_forall_notMem]
      intro x hx; exact (mem_closestPoints_iff.mp hx).1
    have hnot_med0 : (0 : PseudoEuclid 1 1) ∉ medialAxis (∅ : Set (PseudoEuclid 1 1)) := by
      intro hpM
      obtain ⟨x, hx, -⟩ := mem_medialAxis_iff.mp hpM
      exact (mem_closestPoints_iff.mp hx).1
    refine ⟨isClosed_empty, ⟨hvac0, hnot_med0⟩, fun heq ↦ ?_⟩
    have h0_lhs : (0 : PseudoEuclid 1 1) ∈
        (Set.univ \ ⋃ a, strictNormalSet (∅ : Set (PseudoEuclid 1 1)) a) ∪
          vacantAxis (∅ : Set (PseudoEuclid 1 1)) := Or.inr hvac0
    rw [heq] at h0_lhs
    exact hnot_med0 h0_lhs

end Erratum2

/-! ### Erratum 3: False Values on `V` in Example 3.6 (`main.tex:194-196`) -/

section Erratum3

/-- **Erratum 3a (`main.tex:195`)**: On Example 3.6's curve
$X = \{(t, t^2/(1 + t^2), t) \in \mathbb{R}_{(2,1)}\}$, at $a = (0, 2, 0) \in V = \{x_0 = x_2\}$,
$\rho(a, X) = 1 \neq 0$ (both in `EReal` and `ℝ`) and $m(a) = \emptyset$. -/
theorem erratum_example1_rho_nonzero :
    let X : Set (PseudoEuclid 2 1) := {x | x 1 = x 0 ^ 2 / (1 + x 0 ^ 2) ∧ x 2 = x 0}
    let V : Set (PseudoEuclid 2 1) := {x | x 0 = x 2}
    let a : PseudoEuclid 2 1 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 2, 0]
    a ∈ V ∧ pseudoDistSqEReal X a = (1 : EReal) ∧ pseudoDistSqEReal X a ≠ 0 ∧
      pseudoDistSq X a = 1 ∧ pseudoDistSq X a ≠ 0 ∧ closestPoints X a = ∅ := by
  intro X V a
  have haV : a ∈ V := rfl
  have hQ_eq : ∀ x ∈ X, pseudoQuad 2 1 (x - a) = (x 0 ^ 2 / (1 + x 0 ^ 2) - 2) ^ 2 := by
    intro x hx
    rw [pseudoQuad_21_sub, hx.1, hx.2]
    have ha0 : a 0 = 0 := rfl
    have ha1 : a 1 = 2 := rfl
    have ha2 : a 2 = 0 := rfl
    rw [ha0, ha1, ha2]
    ring
  have hQ_gt_one : ∀ x ∈ X, 1 < pseudoQuad 2 1 (x - a) := by
    intro x hx
    rw [hQ_eq x hx]
    have hpos : 0 < 1 + x 0 ^ 2 := by positivity
    have hlt1 : x 0 ^ 2 / (1 + x 0 ^ 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  have hEReal_eq : pseudoDistSqEReal X a = (1 : EReal) := by
    refine le_antisymm ?_ (le_pseudoDistSqEReal_iff.mpr fun x hx ↦
      EReal.coe_le_coe_iff.mpr (hQ_gt_one x hx).le)
    by_contra hnot
    have hgt : (1 : EReal) < pseudoDistSqEReal X a := not_le.mp hnot
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hgt
    have hr1' : (1 : ℝ) < r := EReal.coe_lt_coe_iff.mp hr1
    let N : ℝ := max 1 (4 / (r - 1))
    have hN : 0 < N := by positivity
    let x : PseudoEuclid 2 1 :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![Real.sqrt N, N / (1 + N), Real.sqrt N]
    have hxX : x ∈ X := by
      refine ⟨?_, rfl⟩
      change N / (1 + N) = Real.sqrt N ^ 2 / (1 + Real.sqrt N ^ 2)
      rw [Real.sq_sqrt hN.le]
    have hxQ : pseudoQuad 2 1 (x - a) = (N / (1 + N) - 2) ^ 2 := by
      rw [hQ_eq x hxX]
      change (Real.sqrt N ^ 2 / (1 + Real.sqrt N ^ 2) - 2) ^ 2 = _
      rw [Real.sq_sqrt hN.le]
    have hsub : 2 - N / (1 + N) = 1 + 1 / (1 + N) := by
      have : (1 + N) ≠ 0 := by positivity
      field_simp; ring
    have hsq_le : (N / (1 + N) - 2) ^ 2 ≤ 1 + 3 / (1 + N) := by
      rw [show (N / (1 + N) - 2) ^ 2 = (2 - N / (1 + N)) ^ 2 by ring, hsub]
      have h01 : 1 / (1 + N) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsq : (1 / (1 + N)) ^ 2 ≤ 1 / (1 + N) := by
        nlinarith [show 0 ≤ 1 / (1 + N) by positivity]
      have hexp : (1 + 1 / (1 + N)) ^ 2 = 1 + 2 * (1 / (1 + N)) + (1 / (1 + N)) ^ 2 := by ring
      rw [show (3 : ℝ) / (1 + N) = 3 * (1 / (1 + N)) by ring]
      linarith
    have h3_lt : 3 / (1 + N) < r - 1 := by
      have hNge : 4 / (r - 1) ≤ N := le_max_right _ _
      have h1N : 4 / (r - 1) < 1 + N := by linarith
      have hr0 : 0 < r - 1 := sub_pos.mpr hr1'
      rw [div_lt_iff₀ (by positivity)]
      have h4 : 4 < (1 + N) * (r - 1) := (div_lt_iff₀ hr0).mp h1N
      linarith
    have hle_r : (pseudoQuad 2 1 (x - a) : EReal) ≤ (r : EReal) :=
      EReal.coe_le_coe_iff.mpr (hxQ.symm ▸ (by linarith))
    exact absurd ((pseudoDistSqEReal_le_of_mem hxX).trans hle_r) (not_le_of_gt hr2)
  have hreal_eq : pseudoDistSq X a = 1 := by
    rw [pseudoDistSq_def, hEReal_eq]
    rfl
  have hcp_empty : closestPoints X a = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_closestPoints_iff_pseudoDistSqEReal, hEReal_eq] at hx
    exact (hQ_gt_one x hx.1).ne' (EReal.coe_eq_coe_iff.mp hx.2)
  refine ⟨haV, hEReal_eq, ?_, hreal_eq, ?_, hcp_empty⟩
  · rw [hEReal_eq]; exact EReal.coe_ne_zero.mpr one_ne_zero
  · rw [hreal_eq]; norm_num

/-- **Erratum 3b (`main.tex:195`)**: On Example 3.6's curve, at $v = (1, 0, 1) \in V$, the claimed
point $(1, 1/2, 1)$ is not in $m(v)$ (since $Q((1, 1/2, 1) - v) = 1/4 > 0 = Q(0 - v)$). -/
theorem erratum_example1_closestPoints_wrong_point :
    let X : Set (PseudoEuclid 2 1) := {x | x 1 = x 0 ^ 2 / (1 + x 0 ^ 2) ∧ x 2 = x 0}
    let V : Set (PseudoEuclid 2 1) := {x | x 0 = x 2}
    let v : PseudoEuclid 2 1 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 1]
    let claimed : PseudoEuclid 2 1 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1 / 2, 1]
    v ∈ V ∧ claimed ∈ X ∧ claimed ∉ closestPoints X v ∧
      (0 : PseudoEuclid 2 1) ∈ closestPoints X v := by
  intro X V v claimed
  have hvV : v ∈ V := rfl
  have hclX : claimed ∈ X := ⟨by norm_num [claimed], rfl⟩
  have h0X : (0 : PseudoEuclid 2 1) ∈ X := by simp [X]
  have hQ_x : ∀ x ∈ X, pseudoQuad 2 1 (x - v) = x 1 ^ 2 := by
    intro x hx
    rw [pseudoQuad_21_sub, hx.2]
    have hv0 : v 0 = 1 := rfl
    have hv1 : v 1 = 0 := rfl
    have hv2 : v 2 = 1 := rfl
    rw [hv0, hv1, hv2]
    ring
  have h0_cp : (0 : PseudoEuclid 2 1) ∈ closestPoints X v := by
    refine mem_closestPoints_iff.mpr ⟨h0X, fun q hq ↦ ?_⟩
    rw [hQ_x 0 h0X, hQ_x q hq]
    simp [sq_nonneg]
  have hcl_not : claimed ∉ closestPoints X v := by
    intro hmem
    have hle := (mem_closestPoints_iff.mp hmem).2 0 h0X
    rw [hQ_x claimed hclX, hQ_x 0 h0X] at hle
    have h1 : claimed 1 = 1 / 2 := rfl
    have h2 : (0 : PseudoEuclid 2 1) 1 = 0 := rfl
    rw [h1, h2] at hle
    norm_num at hle
  exact ⟨hvV, hclX, hcl_not, h0_cp⟩

end Erratum3

/-! ### Erratum 4: Localization Lemma 3.12 Fails for `L = 1` (`main.tex:262-265`) -/

section Erratum4

/-- **Erratum 4 (`main.tex:262-265`)**: For `L = 1`, Lemma 3.12 fails: on
$X = \{x \in \mathbb{R}_{(1,1)} \mid x_1 = \max(1/2, x_0)\}$ with $x_0 = 0 \notin X$ and $r = 0$,
$X_1 = B(0, 0) \cap X$ is nonempty, yet every neighborhood of $0$ contains points $x$ with
$\rho(x, X) = -\infty \neq \rho(x, X_1)$ (and `pseudoDistSq X x ≠ pseudoDistSq X₁ x`). -/
theorem erratum_localization_L_eq_one :
    let X : Set (PseudoEuclid 1 1) := {x | x 1 = max (1 / 2) (x 0)}
    let X_piece : Fin 1 → Set (PseudoEuclid 1 1) := fun _ ↦ pseudoBall 0 0 ∩ X
    IsClosed X ∧ X.Nonempty ∧ IsPseudoLipschitz 1 X ∧
      (0 : PseudoEuclid 1 1) ∉ X ∧
      pseudoBall (0 : PseudoEuclid 1 1) 0 ∩ X = ⋃ j : Fin 1, X_piece j ∧
      (∀ j, (X_piece j).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (X_piece i) (X_piece j)) ∧
      (∃ j, (X_piece j ∩ pseudoBall (0 : PseudoEuclid 1 1) 0).Nonempty) ∧
      ∀ U ∈ 𝓝 (0 : PseudoEuclid 1 1), ∃ x ∈ U,
        pseudoDistSqEReal X x ≠ ⨅ j : Fin 1, pseudoDistSqEReal (X_piece j) x ∧
        pseudoDistSq X x ≠ ⨅ j : Fin 1, pseudoDistSq (X_piece j) x := by
  intro X X_piece
  have hcont : ∀ i : Fin 2, Continuous (fun x : PseudoEuclid 1 1 ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hXc : IsClosed X :=
    isClosed_eq (hcont 1) (continuous_const.max (hcont 0))
  have hp_mem : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2] : PseudoEuclid 1 1) ∈
      pseudoBall 0 0 ∩ X := by
    refine ⟨?_, ?_⟩
    · rw [mem_pseudoBall_iff, pseudoQuad_11_sub]
      norm_num
    · change (1 / 2 : ℝ) = max (1 / 2) 0
      norm_num
  have hLip : IsPseudoLipschitz 1 X := by
    refine isPseudoLipschitz_iff.mpr ⟨zero_le_one, fun x y hx hy ↦ ?_⟩
    rw [rightNorm_def, leftNorm_def]
    have hnormR : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun j ↦ (x - y) (Fin.natAdd 1 j))‖ = |x 1 - y 1| := by
      rw [PiLp.norm_eq_of_L2]
      simp [Real.norm_eq_abs, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
    have hnormL : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm
        (fun i ↦ (x - y) (Fin.castAdd 1 i))‖ = |x 0 - y 0| := by
      rw [PiLp.norm_eq_of_L2]
      simp [Real.norm_eq_abs, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
    rw [hnormR, hnormL, one_mul, hx, hy, max_comm (1 / 2) (x 0), max_comm (1 / 2) (y 0)]
    exact abs_max_sub_max_le_abs (x 0) (y 0) (1 / 2)
  have h0_not : (0 : PseudoEuclid 1 1) ∉ X := by
    intro h0
    change (0 : ℝ) = max (1 / 2) 0 at h0
    norm_num at h0
  have hpiece_eq : ∀ y ∈ X_piece 0, y 1 = 1 / 2 := by
    intro y hy
    have hball : pseudoQuad 1 1 (0 - y) < 0 := mem_pseudoBall_iff.mp hy.1
    rw [pseudoQuad_11_sub] at hball
    have hy_max : y 1 = max (1 / 2) (y 0) := hy.2
    have hy0_lt : y 0 < 1 / 2 := by
      by_contra hge
      have h1 : y 1 = y 0 := hy_max.trans (max_eq_right (not_lt.mp hge))
      have h00 : (0 : PseudoEuclid 1 1) 0 = 0 := rfl
      have h01 : (0 : PseudoEuclid 1 1) 1 = 0 := rfl
      rw [h00, h01, h1] at hball
      nlinarith
    exact hy_max.trans (max_eq_left hy0_lt.le)
  refine ⟨hXc, ⟨_, hp_mem.2⟩, hLip, h0_not, (iUnion_const _).symm,
    fun _ ↦ ⟨_, hp_mem⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    ⟨0, _, hp_mem, hp_mem.1⟩, fun U hU ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  let x : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -ε]
  have hxU : x ∈ U := hball <| by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L2]
    have hsq : ∑ i : Fin 2, ‖x i‖ ^ 2 = ε ^ 2 := by
      simp [x, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_sq hε.le]
    exact half_lt_self hδ
  have hbot : pseudoDistSqEReal X x = ⊥ := by
    have hle : ∀ M : ℝ, pseudoDistSqEReal X x ≤ (M : EReal) := fun M ↦ by
      let t : ℝ := max (1 / 2) (max 0 (-M / (2 * ε)))
      have ht_ge : 1 / 2 ≤ t := le_max_left _ _
      let q : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, t]
      have hqX : q ∈ X := by
        change t = max (1 / 2) t
        exact (max_eq_right ht_ge).symm
      have hqQ : pseudoQuad 1 1 (q - x) = -2 * ε * t - ε ^ 2 := by
        rw [pseudoQuad_11_sub]
        have hq0 : q 0 = t := rfl
        have hq1 : q 1 = t := rfl
        have hx0 : x 0 = 0 := rfl
        have hx1 : x 1 = -ε := rfl
        rw [hq0, hq1, hx0, hx1]
        ring
      have hMt : -M / (2 * ε) ≤ t := (le_max_right 0 _).trans (le_max_right _ _)
      have hmul : -M ≤ 2 * ε * t := (div_le_iff₀' (by positivity)).mp hMt
      exact (pseudoDistSqEReal_le_of_mem hqX).trans
        (EReal.coe_le_coe_iff.mpr (by rw [hqQ]; nlinarith [sq_nonneg ε]))
    cases hval : pseudoDistSqEReal X x with
    | bot => rfl
    | top => exact absurd (hval ▸ hle 0) (not_le_of_gt (EReal.coe_lt_top 0))
    | coe r => exact absurd (EReal.coe_le_coe_iff.mp (hval ▸ hle (r - 1))) (by linarith)
  have hpiece_eq_val :
      pseudoDistSqEReal (X_piece 0) x = ((-(1 / 2 + ε) ^ 2 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_pseudoDistSqEReal_iff.mpr fun y hy ↦ ?_)
    · refine (pseudoDistSqEReal_le_of_mem hp_mem).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [pseudoQuad_11_sub]
      have hp0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2] :
          PseudoEuclid 1 1) 0 = 0 := rfl
      have hp1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2] :
          PseudoEuclid 1 1) 1 = 1 / 2 := rfl
      have hx0 : x 0 = 0 := rfl
      have hx1 : x 1 = -ε := rfl
      rw [hp0, hp1, hx0, hx1]
      exact le_of_eq (by ring)
    · rw [EReal.coe_le_coe_iff, pseudoQuad_11_sub, hpiece_eq y hy]
      have hx1 : x 1 = -ε := rfl
      rw [hx1]
      nlinarith [sq_nonneg (y 0 - x 0)]
  have hinf_ereal : (⨅ j : Fin 1, pseudoDistSqEReal (X_piece j) x) =
      ((-(1 / 2 + ε) ^ 2 : ℝ) : EReal) := by
    rw [iInf_unique, hpiece_eq_val]
  have hreal_X : pseudoDistSq X x = 0 := by rw [pseudoDistSq_def, hbot]; rfl
  have hreal_piece : (⨅ j : Fin 1, pseudoDistSq (X_piece j) x) = -(1 / 2 + ε) ^ 2 := by
    rw [ciInf_unique, pseudoDistSq_def, hpiece_eq_val]; rfl
  refine ⟨x, hxU, ?_, ?_⟩
  · rw [hbot, hinf_ereal]; exact EReal.bot_ne_coe _
  · rw [hreal_X, hreal_piece]; exact (neg_lt_zero.mpr (by positivity)).ne'

end Erratum4

/-! ### Sharpness of Theorem 6.2 Positive-Dimension Hypothesis (`main.tex:374-379`) -/

section SharpnessCodimFullSpace

/-- **Theorem 6.2 positive-dimension sharpness (`main.tex:374-379`)**: Theorem 6.2 requires
$\mathrm{codim}\, X < l + p$ ($\dim X \ge 1$): for $X = \{0\} \subset \mathbb{R}_{(1,0)}$,
$0 \in m(x)$ for every $x$, yet $0 \in Reg_1^0 X$ ($0 \notin Sng_1^0 X$). -/
theorem sharpness_codim_full_space :
    let X : Set (PseudoEuclid 1 0) := {0}
    IsClosed X ∧ IsAcausal X ∧ IsPseudoLipschitz 0 X ∧
      (0 : PseudoEuclid 1 0) ∈ X ∧
      (∀ x : PseudoEuclid 1 0, (0 : PseudoEuclid 1 0) ∈ closestPoints X x) ∧
      (0 : PseudoEuclid 1 0) ∈ regSet 1 0 X ∧
      (0 : PseudoEuclid 1 0) ∉ sngSet 1 0 X := by
  intro X
  have hsing : ∀ x : PseudoEuclid 1 0, (0 : PseudoEuclid 1 0) ∈ closestPoints X x := fun x ↦
    mem_closestPoints_iff.mpr ⟨rfl, fun q hq ↦ by rw [mem_singleton_iff.mp hq]⟩
  have hreg : (0 : PseudoEuclid 1 0) ∈ regSet 1 0 X := by
    refine mem_regSet_iff.mpr ⟨rfl, Set.univ, isOpen_univ, mem_univ _, ?_⟩
    rw [inter_univ]
    exact Manifold.isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ, PseudoEuclid 1 0)) (r := 1) 0
  have hAcausal : IsAcausal X := isAcausal_iff.mpr fun x y hx hy hne ↦
    absurd ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm) hne
  have hLip : IsPseudoLipschitz 0 X := isPseudoLipschitz_iff.mpr ⟨le_rfl, fun x y hx hy ↦ by
    have : x = y := (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
    subst this
    have hr0 : rightNorm 1 0 (0 : PseudoEuclid 1 0) = 0 := by
      rw [rightNorm_def]
      have h0 : (EuclideanSpace.equiv (Fin 0) ℝ).symm
          (fun j ↦ (0 : PseudoEuclid 1 0) (Fin.natAdd 1 j)) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
    rw [sub_self, hr0, zero_mul]⟩
  exact ⟨isClosed_singleton, hAcausal, hLip, rfl, hsing, hreg,
    fun h ↦ (mem_sngSet_iff.mp h).2 hreg⟩

end SharpnessCodimFullSpace

/-! ### Sharpness of Lemma 5.3 Nonempty-Limit Hypothesis (`main.tex:327-330`) -/

section SharpnessKuratowskiEmptyLimit

/-- **Lemma 5.3 nonempty-limit sharpness (`main.tex:327-330`)**: Lemma 5.3 requires
$X_0 \neq \emptyset$: the sets $X_n = \{n\} \subset \mathbb{R}_{(1,0)}$ are nonempty, closed, and
$0$-pseudo-Lipschitz, and Kuratowski-converge to $X_0 = \emptyset$, yet
$\rho(0, X_n) = n^2 \to +\infty \neq 0 = \rho(0, \emptyset)$. -/
theorem sharpness_kuratowski_empty_limit :
    let X : ℕ → Set (PseudoEuclid 1 0) :=
      fun n ↦ {(EuclideanSpace.equiv (Fin 1) ℝ).symm ![(n : ℝ)]}
    let X₀ : Set (PseudoEuclid 1 0) := ∅
    (∀ n, IsClosed (X n) ∧ (X n).Nonempty ∧ IsPseudoLipschitz 0 (X n)) ∧
      X₀ ⊆ TopologicalSpace.seqSetLiminf X ∧
      TopologicalSpace.seqSetLimsup X ⊆ X₀ ∧
      (∀ n, pseudoDistSq (X n) 0 = (n : ℝ) ^ 2) ∧
      pseudoDistSq X₀ 0 = 0 ∧
      Tendsto (fun n ↦ pseudoDistSq (X n) 0) atTop atTop ∧
      ¬ Tendsto (fun n ↦ pseudoDistSq (X n) 0) atTop (𝓝 (pseudoDistSq X₀ 0)) := by
  intro X X₀
  have hprops : ∀ n, IsClosed (X n) ∧ (X n).Nonempty ∧ IsPseudoLipschitz 0 (X n) := fun n ↦ by
    refine ⟨isClosed_singleton, singleton_nonempty _, isPseudoLipschitz_iff.mpr ⟨le_rfl, ?_⟩⟩
    intro x y hx hy
    have hxy : x = y := (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
    subst hxy
    have hr0 : rightNorm 1 0 (0 : PseudoEuclid 1 0) = 0 := by
      rw [rightNorm_def]
      have h0 : (EuclideanSpace.equiv (Fin 0) ℝ).symm
          (fun j ↦ (0 : PseudoEuclid 1 0) (Fin.natAdd 1 j)) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
    rw [sub_self, hr0, zero_mul]
  have hsup : TopologicalSpace.seqSetLimsup X ⊆ X₀ := by
    intro x hx
    have hfreq := (TopologicalSpace.seqSetLimsup_def X ▸ hx)
      (Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1)
    have hev : ∀ᶠ n in atTop, ¬ (Metric.ball x 1 ∩ X n).Nonempty := by
      refine eventually_atTop.mpr ⟨N, fun n hn ⟨y, hyb, hyn⟩ ↦ ?_⟩
      rw [mem_singleton_iff] at hyn
      have hy0 : y 0 = (n : ℝ) := by rw [hyn]; rfl
      have hcoord : |y 0 - x 0| < 1 := coord_abs_sub_lt_of_mem_ball hyb 0
      have hx0 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      have hNle : (N : ℝ) ≤ n := by exact_mod_cast hn
      have : (n : ℝ) - |x 0| ≤ |y 0 - x 0| := by
        rw [hy0]
        exact (sub_le_sub_right (le_abs_self (n : ℝ)) |x 0|).trans
          (abs_sub_abs_le_abs_sub (n : ℝ) (x 0))
      linarith
    exact absurd hfreq (not_frequently.mpr hev)
  have hdist_n : ∀ n, pseudoDistSq (X n) 0 = (n : ℝ) ^ 2 := fun n ↦ by
    let p : PseudoEuclid 1 0 := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![(n : ℝ)]
    have hQ : pseudoQuad 1 0 (p - 0) = (n : ℝ) ^ 2 := by
      rw [pseudoQuad_10_sub]; simp [p]
    have hbdd : BddBelow ((fun x ↦ pseudoQuad 1 0 (x - 0)) '' X n) :=
      ⟨(n : ℝ) ^ 2, by
        rintro _ ⟨x, hx, rfl⟩
        have hxp : x = p := mem_singleton_iff.mp hx
        dsimp only
        rw [hxp, hQ]⟩
    rw [pseudoDistSq_eq_sInf ⟨p, mem_singleton p⟩ hbdd]
    have him : ((fun x ↦ pseudoQuad 1 0 (x - 0)) '' X n) = {(n : ℝ) ^ 2} := by
      ext r
      simp only [mem_image, mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨p, rfl, hr ▸ hQ⟩⟩
      rintro ⟨x, hx, rfl⟩
      have hxp : x = p := hx
      exact hxp ▸ hQ
    rw [him, csInf_singleton]
  have hdist_0 : pseudoDistSq X₀ 0 = 0 := by
    have htop : pseudoDistSqEReal X₀ 0 = ⊤ := by
      rw [pseudoDistSqEReal_def]
      simp [X₀]
    rw [pseudoDistSq_def, htop]; rfl
  have htend : Tendsto (fun n ↦ pseudoDistSq (X n) 0) atTop atTop := by
    simp_rw [hdist_n]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hnot : ¬ Tendsto (fun n ↦ pseudoDistSq (X n) 0) atTop (𝓝 (pseudoDistSq X₀ 0)) := by
    intro ht
    obtain ⟨n, hn1, hn2⟩ := (ht.eventually (gt_mem_nhds (by linarith [hdist_0] :
      pseudoDistSq X₀ 0 < 1))).and (htend.eventually (eventually_gt_atTop 1)) |>.exists
    linarith
  exact ⟨hprops, empty_subset _, hsup, hdist_n, hdist_0, htend, hnot⟩

end SharpnessKuratowskiEmptyLimit

end Papers.arxiv_2502_06746
