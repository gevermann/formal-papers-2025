module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Stratified Algebra",
   arXiv:2505.18863 (v1), https://arxiv.org/abs/2505.18863. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_18863.Parametric3D

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Nonlinear Model and Finite-Field Stratified Dynamics

This module formalizes Sections 4 and 5 of Stanislav Semenov, *Stratified Algebra*
(`arXiv:2505.18863v1`): the 3-dimensional nonlinear multiplication combining bilinear and linear
terms, its tensor-plus-linear decomposition, non-representability as a matrix-generated product,
its exact affine-shift isomorphism `v ↦ v + (1, 0, 0)` with the 3-dimensional linear parametric
algebra (`F ↦ -F`), finite-field strata cardinalities over `ZMod p`, the `p = 5` cyclic stratum
verification and non-closed base-list counterexample, and the cryptographic key-exchange
agreement theorem `S₁₂ = S₂₁`.

## Main declarations

* `nonlinMul`: the 3-dimensional nonlinear product combining bilinear and linear terms.
* `nonlinMul_eq_tensor_plus_linear`: decomposition into `tensorMul` plus linear terms.
* `nonlinMul_not_matrixMul`: proof that `nonlinMul` cannot be written as `matrixMul E lam`.
* `affineShift`, `affineShift_nonlinMul`: the bijective affine shift `v ↦ v + ![1, 0, 0]`
  conjugating `nonlinMul p` to `param3Mul { p with F := -p.F }`.
* `nonlinStratum`, `nonlinMul_sa1`, `nonlin_leftAssoc_perm`, `nonlin_bracketing_witness`:
  transport of `(SA1)`, universal `S_m` permutation symmetry `(SA3)`, and bracketing sensitivity
  `(SA4)` to the nonlinear model.
* `card_fin3_zmod`, `card_nonlinFiniteStratumFp`, `card_textualBaseStratumFp`,
  `nonlinFiniteStratumFp_five_three_iff`, `textualBaseStratumFp_five_not_closed`: exact
  finite-field strata cardinalities over `ZMod p` and verification of the `p = 5` examples.
* `stratified_keyExchange_agreement`, `nonlin_keyExchange_agreement`: exact agreement
  `S₁₂ = S₂₁` for the multi-multiplier key-exchange protocol in Section 5.4.

## Source correspondence

* Section 4.1 (Nonlinear Example with Mixed Terms): `nonlinMul`, `nonlinMul_zero`,
  `nonlinMul_one`, `nonlinMul_two`.
* Section 4.2 (Tensor and Linear Representation): `nonlinMul_eq_tensor_plus_linear`.
* Section 4.3 (Structural Features & Full Stratification): `nonlinMul_not_matrixMul`,
  `affineShift`, `affineShift_nonlinMul`, `nonlinStratum`, `nonlinMul_sa1`,
  `nonlin_leftAssoc_perm`, `nonlin_bracketing_witness`.
* Section 5.2 (Nonlinear Stratified Algebra over `𝔽_p`): `card_fin3_zmod`,
  `card_nonlinFiniteStratumFp`, `card_textualBaseStratumFp`,
  `nonlinFiniteStratumFp_five_three_iff`, `textualBaseStratumFp_five_not_closed`.
* Sections 5.3–5.4 (Orbit Dynamics & Cryptographic Key Exchange):
  `stratified_keyExchange_agreement`, `nonlin_keyExchange_agreement`.

## Formalization Notes

* Section 5.2 describes `clust[0]` over `𝔽_p` as
  `{[0, 0, z], [1, 0, z] | z ≠ 0} ∪ {[x, 0, z] | x ≥ 2}` of cardinality `p² - 2`, omitting
  `[0, 0, 0]` and `[1, 0, 0]` (whereas the affine shift of the `(0, 0, 0)`-punctured linear
  partition omits only `(-1, 0, 0) = (p - 1, 0, 0)` and has `(p² - 1) + p · p(p - 1) = p³ - 1`
  elements). At `p = 5`, `clust[0]` is not closed under `nonlinMul`
  (`textualBaseStratumFp_five_not_closed`).
-/

@[expose] public section

namespace Papers.arxiv_2505_18863

/-! ### Section 4: The Nonlinear Operation with Bilinear and Linear Terms -/

/-- The 3-dimensional nonlinear multiplication `a ⋆ b` from Section 4.1 combining bilinear and
linear terms on `Fin 3 → K`. -/
def nonlinMul {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) : Fin 3 → K :=
  ![a 0 + b 0 + a 0 * b 0 + p.A * a 1 * b 1 + p.C * a 2 * b 1 + p.B * a 2 * b 2 + p.D * a 1 * b 2,
    a 1 + b 1 + a 0 * b 1 + a 1 * b 0 + p.E * a 2 * b 1 - p.E * a 1 * b 2,
    a 2 + b 2 + a 0 * b 2 + a 2 * b 0 + p.F * a 1 * b 2 - p.F * a 2 * b 1]

@[simp]
theorem nonlinMul_zero {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    nonlinMul p a b 0 =
      a 0 + b 0 + a 0 * b 0 + p.A * a 1 * b 1 + p.C * a 2 * b 1 +
        p.B * a 2 * b 2 + p.D * a 1 * b 2 :=
  rfl

@[simp]
theorem nonlinMul_one {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    nonlinMul p a b 1 = a 1 + b 1 + a 0 * b 1 + a 1 * b 0 + p.E * a 2 * b 1 - p.E * a 1 * b 2 :=
  rfl

@[simp]
theorem nonlinMul_two {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    nonlinMul p a b 2 = a 2 + b 2 + a 0 * b 2 + a 2 * b 0 + p.F * a 1 * b 2 - p.F * a 2 * b 1 :=
  rfl

/-- Section 4.2: Tensor-plus-linear decomposition `(a ⋆ b)_k = (tensorMul α a b)_k + a_k + b_k`
where `α = param3Tensor { p with F := -p.F }`. -/
theorem nonlinMul_eq_tensor_plus_linear {K : Type*} [CommRing K] (p : Param3 K)
    (a b : Fin 3 → K) :
    nonlinMul p a b = tensorMul (param3Tensor { p with F := -p.F }) a b + a + b := by
  ext k
  fin_cases k <;>
    simp [param3Tensor_def, tensorMul_apply, Fin.sum_univ_three] <;>
    ring

/-- Section 4.1 & 4.3: Over any nontrivial commutative ring `K`, `nonlinMul p` cannot be
represented as a matrix-generated multiplication `matrixMul E lam`, since `nonlinMul p 0 b = b`
whereas `matrixMul E lam 0 b = 0`. -/
theorem nonlinMul_not_matrixMul {K : Type*} [CommRing K] [Nontrivial K] (p : Param3 K) :
    ¬ ∃ (r : ℕ) (E : Fin r → Matrix (Fin 3) (Fin 3) K)
      (lam : Fin r → (Fin 3 → K) →ₗ[K] K),
      matrixMul E lam = nonlinMul p := by
  rintro ⟨r, E, lam, h⟩
  have h0 := congr_fun (congr_fun h 0) ![1, 0, 0]
  have hmat : matrixMul E lam 0 ![1, 0, 0] = 0 := matrixMul_zero_left E lam ![1, 0, 0]
  have hnl : nonlinMul p 0 ![1, 0, 0] = ![1, 0, 0] := by
    ext k
    fin_cases k <;> simp
  rw [hmat, hnl] at h0
  exact one_ne_zero (congr_fun h0 0).symm

/-! ### Exact Affine-Shift Isomorphism with the 3D Linear Parametric Algebra -/

/-- The affine shift equivalence `v ↦ v + ![1, 0, 0]` on `Fin 3 → K`. -/
def affineShift (K : Type*) [Ring K] : (Fin 3 → K) ≃ (Fin 3 → K) :=
  Equiv.addRight ![1, 0, 0]

@[simp]
theorem affineShift_apply {K : Type*} [Ring K] (v : Fin 3 → K) :
    affineShift K v = v + ![1, 0, 0] :=
  rfl

/-- `affineShift K` is a magma isomorphism from `nonlinMul p` to
`param3Mul { p with F := -p.F }`. -/
theorem affineShift_nonlinMul {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    affineShift K (nonlinMul p a b) =
      param3Mul { p with F := -p.F } (affineShift K a) (affineShift K b) := by
  ext k
  fin_cases k <;>
    simp [affineShift, nonlinMul, param3Mul_zero, param3Mul_one, param3Mul_two,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

/-- Exact commutator formula for `nonlinMul p`. -/
theorem nonlinMul_commutator {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    nonlinMul p a b - nonlinMul p b a =
      (a 2 * b 1 - a 1 * b 2) • ![p.C - p.D, 2 * p.E, -2 * p.F] := by
  ext k
  fin_cases k <;> simp <;> ring

/-- The proportionality stratum `nonlinStratum α` for the nonlinear model (invariant under
`affineShift K`, since `affineShift K v` leaves coordinates `1` and `2` unchanged). -/
def nonlinStratum {K : Type*} [Mul K] [Zero K] (α : OnePoint K) : Set (Fin 3 → K) :=
  propStratum3 α

/-- Section 4.3: Each stratum `nonlinStratum α` is closed, commutative, and associative under
`nonlinMul p` (`(SA1)`). -/
theorem nonlinMul_sa1 {K : Type*} [CommRing K] (p : Param3 K) (α : OnePoint K) :
    (∀ a ∈ nonlinStratum α, ∀ b ∈ nonlinStratum α, nonlinMul p a b ∈ nonlinStratum α) ∧
    (∀ a ∈ nonlinStratum α, ∀ b ∈ nonlinStratum α, nonlinMul p a b = nonlinMul p b a) ∧
    (∀ a ∈ nonlinStratum α, ∀ b ∈ nonlinStratum α, ∀ c ∈ nonlinStratum α,
      nonlinMul p (nonlinMul p a b) c = nonlinMul p a (nonlinMul p b c)) := by
  let p' : Param3 K := { p with F := -p.F }
  have hshift : ∀ v : Fin 3 → K, affineShift K v ∈ propStratum3 α ↔ v ∈ nonlinStratum α := by
    intro v
    cases α <;>
      simp [nonlinStratum, affineShift, Matrix.vecHead, Matrix.vecTail]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb
    rw [← hshift, affineShift_nonlinMul]
    exact param3Mul_mem_propStratum3 p' ((hshift a).mpr ha) ((hshift b).mpr hb)
  · intro a ha b hb
    apply (affineShift K).injective
    rw [affineShift_nonlinMul, affineShift_nonlinMul]
    exact param3Mul_comm_of_prop p' ((hshift a).mpr ha) ((hshift b).mpr hb)
  · intro a ha b hb c hc
    apply (affineShift K).injective
    simp only [affineShift_nonlinMul]
    exact sub_eq_zero.mp
      (param3_case1 p' ((hshift a).mpr ha) ((hshift b).mpr hb) ((hshift c).mpr hc)).2.1

/-- Section 4.3: Universal `S_m` permutation invariance `(SA3)` for `nonlinMul p` when acting
elements lie in a common stratum `nonlinStratum α`. -/
theorem nonlin_leftAssoc_perm {K : Type*} [CommRing K] (p : Param3 K) {α : OnePoint K}
    (b : Fin 3 → K) {m : ℕ} (a : Fin m → Fin 3 → K)
    (ha : ∀ i : Fin m, a i ∈ nonlinStratum α) (σ : Equiv.Perm (Fin m)) :
    leftAssoc (nonlinMul p) b (List.ofFn a) = leftAssoc (nonlinMul p) b (List.ofFn (a ∘ σ)) := by
  let p' : Param3 K := { p with F := -p.F }
  have hfold : ∀ (x : Fin 3 → K) (xs : List (Fin 3 → K)),
      affineShift K (leftAssoc (nonlinMul p) x xs) =
        leftAssoc (param3Mul p') (affineShift K x) (xs.map (affineShift K)) := by
    intro x xs
    induction xs generalizing x with
    | nil => rfl
    | cons y rest ih =>
        rw [leftAssoc_cons, List.map_cons, ih, affineShift_nonlinMul]
        rfl
  apply (affineShift K).injective
  rw [hfold, hfold]
  have h1 : (List.ofFn a).map (affineShift K) = List.ofFn (fun i ↦ affineShift K (a i)) :=
    List.map_ofFn
  have h2 : (List.ofFn (a ∘ σ)).map (affineShift K) =
      List.ofFn ((fun i ↦ affineShift K (a i)) ∘ σ) :=
    List.map_ofFn
  rw [h1, h2]
  refine param3_case4_perm (α := α) p' (affineShift K b) (fun i ↦ affineShift K (a i)) ?_ σ
  intro i
  have hai := ha i
  cases α <;>
    simpa [nonlinStratum, affineShift, Matrix.vecHead, Matrix.vecTail] using hai

/-- Section 4.3: Concrete realization of bracketing sensitivity `(SA4)` for `nonlinMul` with
`(16, 8, 5, 3, 7, -11)` over `ℚ`. -/
theorem nonlin_bracketing_witness :
    let p : Param3 ℚ := ⟨16, 8, 5, 3, 7, -11⟩
    let a : Fin 3 → ℚ := ![-1, 1, 0]
    let b : Fin 3 → ℚ := ![-1, 0, 1]
    let c : Fin 3 → ℚ := ![0, 0, 1]
    let d : Fin 3 → ℚ := ![1, 0, 1]
    a ∈ nonlinStratum (OnePoint.infty : OnePoint ℚ) ∧
    b ∈ nonlinStratum ((0 : ℚ) : OnePoint ℚ) ∧
    c ∈ nonlinStratum ((0 : ℚ) : OnePoint ℚ) ∧
    d ∈ nonlinStratum ((0 : ℚ) : OnePoint ℚ) ∧
    nonlinMul p (nonlinMul p a b) (nonlinMul p c d) ≠
      nonlinMul p (nonlinMul p (nonlinMul p a b) c) d ∧
    nonlinMul p (nonlinMul p a b) (nonlinMul p c d) ∉
      nonlinStratum (OnePoint.infty : OnePoint ℚ) ∪ nonlinStratum ((0 : ℚ) : OnePoint ℚ) := by
  refine ⟨by simp [nonlinStratum], by simp [nonlinStratum], by simp [nonlinStratum],
    by simp [nonlinStratum], ?_, ?_⟩
  · intro h; have := congr_fun h 1; simp at this; norm_num at this
  · simp only [Set.mem_union, nonlinStratum, mem_propStratum3_infty, mem_propStratum3_coe, not_or,
      nonlinMul_zero, nonlinMul_one, nonlinMul_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-! ### Section 5.2: Strata Cardinalities over Finite Fields `𝔽_p` (`ZMod p`) -/

/-- Total cardinality `|𝔽_p³| = p³` for `ZMod p`. -/
theorem card_fin3_zmod (p : ℕ) [NeZero p] :
    Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by
  simp [ZMod.card]

/-- Each of the `p` finite-ratio strata `{v : Fin 3 → ZMod p | v 2 ≠ 0 ∧ v 1 = α * v 2}`
(`α : ZMod p`) has exact cardinality `p * (p - 1)`. -/
def nonlinFiniteStratumFp (p : ℕ) [NeZero p] (α : ZMod p) : Finset (Fin 3 → ZMod p) :=
  Finset.univ.filter fun v ↦ v 2 ≠ 0 ∧ v 1 = α * v 2

theorem card_nonlinFiniteStratumFp (p : ℕ) [NeZero p] (α : ZMod p) :
    (nonlinFiniteStratumFp p α).card = p * (p - 1) := by
  have heq : (nonlinFiniteStratumFp p α).card =
      Fintype.card (ZMod p × {z : ZMod p // z ≠ 0}) := by
    refine Finset.card_bij (fun v hv ↦ (v 0, ⟨v 2, (Finset.mem_filter.mp hv).2.1⟩)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u hu v hv h
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have h0 : u 0 = v 0 := congrArg Prod.fst h
      have h2 : u 2 = v 2 := congrArg Subtype.val (congrArg Prod.snd h)
      ext k
      fin_cases k
      · exact h0
      · simp [hu'.2, hv'.2, h2]
      · exact h2
    · rintro ⟨x, ⟨z, hz⟩⟩ _
      refine ⟨![x, α * z, z], Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, rfl⟩, ?_⟩
      ext <;> simp
  have hcompl : Fintype.card {z : ZMod p // z ≠ 0} = p - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [heq, Fintype.card_prod, ZMod.card, hcompl]

/-- The textual base subset `clust[0]` from Section 5.2 (`v 1 = 0`, excluding `(0, 0, 0)` and
`(1, 0, 0)`). -/
def textualBaseStratumFp (p : ℕ) [NeZero p] : Finset (Fin 3 → ZMod p) :=
  Finset.univ.filter fun v ↦ v 1 = 0 ∧ v ≠ ![0, 0, 0] ∧ v ≠ ![1, 0, 0]

/-- Over `ZMod p` for prime `p`, `textualBaseStratumFp p` has exact cardinality `p² - 2`. -/
theorem card_textualBaseStratumFp (p : ℕ) [Fact p.Prime] :
    (textualBaseStratumFp p).card = p ^ 2 - 2 := by
  let plane : Finset (Fin 3 → ZMod p) := Finset.univ.filter fun v ↦ v 1 = 0
  have hplane_card : plane.card = p ^ 2 := by
    have heq : plane.card = Fintype.card (ZMod p × ZMod p) := by
      refine Finset.card_bij (fun v _ ↦ (v 0, v 2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro u hu v hv h
        have hu1 : u 1 = 0 := (Finset.mem_filter.mp hu).2
        have hv1 : v 1 = 0 := (Finset.mem_filter.mp hv).2
        ext k
        fin_cases k
        · exact congrArg Prod.fst h
        · exact hu1.trans hv1.symm
        · exact congrArg Prod.snd h
      · rintro ⟨x, z⟩ _
        exact ⟨![x, 0, z], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [heq, Fintype.card_prod, ZMod.card, sq]
  have hsub : textualBaseStratumFp p =
      plane \ ({![0, 0, 0], ![1, 0, 0]} : Finset (Fin 3 → ZMod p)) := by
    ext v
    simp only [textualBaseStratumFp, plane, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  have hmem : ({![0, 0, 0], ![1, 0, 0]} : Finset (Fin 3 → ZMod p)) ⊆ plane := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [plane]
  have hne : (![0, 0, 0] : Fin 3 → ZMod p) ≠ ![1, 0, 0] := by
    intro h
    exact zero_ne_one (congr_fun h 0)
  rw [hsub, Finset.card_sdiff, Finset.inter_eq_left.mpr hmem, hplane_card, Finset.card_pair hne]

/-- Verification of the concrete `p = 5` cyclic stratum `clust[3]` (`α = 3` in `ZMod 5`) from
Section 5.2: `v 1 = 3 * v 2` with `v 2 ≠ 0` holds if and only if `(v 1, v 2)` is one of the
four pairs `(1, 2), (2, 4), (3, 1), (4, 3)`. -/
theorem nonlinFiniteStratumFp_five_three_iff (v : Fin 3 → ZMod 5) :
    v ∈ nonlinFiniteStratumFp 5 3 ↔
      (v 1 = 1 ∧ v 2 = 2) ∨ (v 1 = 2 ∧ v 2 = 4) ∨
      (v 1 = 3 ∧ v 2 = 1) ∨ (v 1 = 4 ∧ v 2 = 3) := by
  simp only [nonlinFiniteStratumFp, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx5 : v 1 = 0 ∨ v 1 = 1 ∨ v 1 = 2 ∨ v 1 = 3 ∨ v 1 = 4 := by
    rcases v 1 with ⟨_ | _ | _ | _ | _ | _, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · simp at h; omega
  have hy5 : v 2 = 0 ∨ v 2 = 1 ∨ v 2 = 2 ∨ v 2 = 3 ∨ v 2 = 4 := by
    rcases v 2 with ⟨_ | _ | _ | _ | _ | _, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · simp at h; omega
  rcases hx5 with h1 | h1 | h1 | h1 | h1 <;>
    rcases hy5 with h2 | h2 | h2 | h2 | h2 <;>
    simp only [h1, h2] <;>
    decide

/-- **Erratum (Section 5.2)**: At `p = 5` with `param3Example (ZMod 5)`, `[0, 0, 1]` and
`[3, 0, 1]` both lie in `textualBaseStratumFp 5`, yet their product `[0, 0, 1] ⋆ [3, 0, 1]`
equals `[1, 0, 0]`, which is excluded from `textualBaseStratumFp 5`. -/
theorem textualBaseStratumFp_five_not_closed :
    let param := param3Example (ZMod 5)
    let a : Fin 3 → ZMod 5 := ![0, 0, 1]
    let b : Fin 3 → ZMod 5 := ![3, 0, 1]
    a ∈ textualBaseStratumFp 5 ∧
    b ∈ textualBaseStratumFp 5 ∧
    nonlinMul param a b ∉ textualBaseStratumFp 5 := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-! ### Sections 5.3–5.4: Orbit Dynamics and Cryptographic Key Exchange Agreement -/

/-- **General Key-Exchange Agreement (Section 5.4)**: In any stratified algebra satisfying `(SA2)`
and `(SA3)`, if Alice and Bob share a public base element `base ∈ S.V α` and choose private
multiplier lists `qA` and `qB` drawn from a common stratum `S.V β` (`β ≠ α`), then Alice's
derived key `S₁₂ = leftAssoc mul (leftAssoc mul base qA) qB` equals Bob's derived key
`S₂₁ = leftAssoc mul (leftAssoc mul base qB) qA`. -/
theorem stratified_keyExchange_agreement {Λ X : Type*} [AddGroup X]
    {S : Stratification Λ X} {mul : X → X → X}
    (hsa2 : SatisfiesSA2 S mul) (hsa3 : SatisfiesSA3 S mul)
    {α β : Λ} (hαβ : α ≠ β) {base : X} (hbase : base ∈ S.V α)
    {qA qB : List X} (hqA : ∀ q ∈ qA, q ∈ S.V β) (hqB : ∀ q ∈ qB, q ∈ S.V β) :
    leftAssoc mul (leftAssoc mul base qA) qB =
      leftAssoc mul (leftAssoc mul base qB) qA := by
  have hlps : ∀ {α β : Λ}, α ≠ β → ∀ a ∈ S.V α, ∀ b ∈ S.V β, ∀ c ∈ S.V β,
      lps mul a b c = 0 :=
    (sa3_iff_lps_eq_zero hsa2).mp hsa3
  have hswap : ∀ {α' γ' : Λ}, α' ≠ γ' → ∀ x ∈ S.V γ', ∀ y ∈ S.V α', ∀ z ∈ S.V α',
      mul (mul x y) z = mul (mul x z) y := by
    intro α' γ' hαγ x hx y hy z hz
    exact (lps_eq_zero_iff mul x y z).mp (hlps hαγ.symm x hx y hy z hz)
  rw [← leftAssoc_append, ← leftAssoc_append]
  refine leftAssoc_perm_of_swap hsa2 hswap hαβ.symm hbase (List.perm_append_comm) ?_
  intro x hx
  rcases List.mem_append.mp hx with hxA | hxB
  · exact hqA x hxA
  · exact hqB x hxB

/-- **Nonlinear Key-Exchange Agreement (Section 5.4)**: For the 3-dimensional nonlinear stratified
algebra `nonlinMul param` over any commutative ring `K` (including finite fields `ZMod prime`),
for any public base element `base : Fin 3 → K` and any private multiplier sequences `qA, qB` drawn
from a common stratum `nonlinStratum α`, Alice and Bob compute the identical shared key
`S₁₂ = S₂₁`. -/
theorem nonlin_keyExchange_agreement {K : Type*} [CommRing K] (param : Param3 K)
    {α : OnePoint K} (base : Fin 3 → K) {qA qB : List (Fin 3 → K)}
    (hqA : ∀ q ∈ qA, q ∈ nonlinStratum α) (hqB : ∀ q ∈ qB, q ∈ nonlinStratum α) :
    leftAssoc (nonlinMul param) (leftAssoc (nonlinMul param) base qA) qB =
      leftAssoc (nonlinMul param) (leftAssoc (nonlinMul param) base qB) qA := by
  rw [← leftAssoc_append, ← leftAssoc_append]
  have hlist : ∀ {as bs : List (Fin 3 → K)}, as.Perm bs →
      (∀ x ∈ as, x ∈ nonlinStratum α) →
      leftAssoc (nonlinMul param) base as = leftAssoc (nonlinMul param) base bs := by
    intro as bs hperm
    induction hperm generalizing base with
    | nil => intro _; rfl
    | cons x _ ih =>
        intro has
        exact ih (nonlinMul param base x) (fun y hy ↦ has y (List.mem_cons_of_mem x hy))
    | swap x y l =>
        intro has
        have hy : y ∈ nonlinStratum α := has y (List.mem_cons_self ..)
        have hx : x ∈ nonlinStratum α := has x (List.mem_cons_of_mem y (List.mem_cons_self ..))
        simp only [leftAssoc_cons]
        have hxy : nonlinMul param (nonlinMul param base y) x =
            nonlinMul param (nonlinMul param base x) y := by
          have f2 := nonlin_leftAssoc_perm param base ![y, x]
            (fun i ↦ by fin_cases i <;> assumption) (Equiv.swap 0 1)
          simpa [leftAssoc_def] using f2
        rw [hxy]
    | trans h₁ _ ih₁ ih₂ =>
        intro has
        exact (ih₁ base has).trans (ih₂ base fun y hy ↦ has y (h₁.mem_iff.mpr hy))
  refine hlist List.perm_append_comm ?_
  intro x hx
  rcases List.mem_append.mp hx with hxA | hxB
  · exact hqA x hxA
  · exact hqB x hxB

end Papers.arxiv_2505_18863
