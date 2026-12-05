module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.Asymptotics
public import Papers.arxiv_2502_13889.Permutations

/-!
# Section 5.2 (Part 3): Permutation-Addressability No-Go for Non-Product 2-Qudit Gates

This module formalizes Corollary `coro style`, bullet 2 (`main.tex:958-969`) of Guyot and Jaques,
*On the Addressability Problem on CSS Codes*, establishing that every non-product 2-qudit unitary
(in particular every entangling 2-qudit gate, as well as `SWAP`) is eventually not
permutation-addressable on CSS code families of distance `≥ 3` and asymptotic rate `> 3/4`.

## Main definitions and results

- `IsProductTwoQuditUnitary`, `IsNonProductTwoQuditUnitary`: factorization of a 2-qudit unitary
  as `A ⊗ B` vs. genuine two-qudit interaction.
- `placeDisjointTuples_single_apply`: computational-basis product formula for parallel placement.
- `placeDisjointTuples_nonCollinear_of_nonProduct`: distinct unordered matchings induce
  non-collinear logical unitaries for every non-product 2-qudit gate.
- `not_permAddressable_nonProduct_of_rate_gt_three_fourths`: Corollary `coro style`, bullet 2
  (sharp repaired statement for every non-product 2-qudit gate).
-/

open scoped Matrix ComplexOrder Nat
open InformationTheory Coding TauCeti

namespace Papers.arxiv_2502_13889

public section

/-! ### 1. Product vs. non-product 2-qudit unitaries -/

/-- A 2-qudit unitary `G` is a *product gate* (`A ⊗ B`) if it factors as two single-qudit unitaries
acting independently on qudits `0` and `1`. -/
@[expose] def IsProductTwoQuditUnitary {F : Type*} [Fintype F]
    (G : UnitaryOp F (Fin 2)) : Prop :=
  ∃ A B : UnitaryOp F (Fin 1),
    G = compUnitary
      (placeUnitary ⟨fun _ ↦ (0 : Fin 2), fun _ _ _ ↦ Subsingleton.elim _ _⟩ A)
      (placeUnitary ⟨fun _ ↦ (1 : Fin 2), fun _ _ _ ↦ Subsingleton.elim _ _⟩ B)

/-- A 2-qudit unitary `G` is *non-product* (entangling or swapping across the two qudits) if it
does not factor as `A ⊗ B`. -/
@[expose] def IsNonProductTwoQuditUnitary {F : Type*} [Fintype F]
    (G : UnitaryOp F (Fin 2)) : Prop :=
  ¬ IsProductTwoQuditUnitary G

/-- If the computational-basis matrix of a 2-qudit unitary `G` factors as
`M (y 0) (x 0) * N (y 1) (x 1)`, then `G` is a product unitary `A ⊗ B`. -/
private lemma isProductTwoQuditUnitary_of_matrix_factor {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {G : UnitaryOp F (Fin 2)} {M N : F → F → ℂ}
    (hG : ∀ x y : Fin 2 → F,
      (G (EuclideanSpace.single x (1 : ℂ))).ofLp y = M (y 0) (x 0) * N (y 1) (x 1)) :
    IsProductTwoQuditUnitary G := by
  have hinner : ∀ x x' : Fin 2 → F,
      ∑ y : Fin 2 → F, starRingEnd ℂ ((G (EuclideanSpace.single x 1)).ofLp y) *
        (G (EuclideanSpace.single x' 1)).ofLp y = if x = x' then 1 else 0 := by
    intro x x'
    have h1 := G.inner_map_map (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single x' (1 : ℂ))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
    have h3 : inner ℂ (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single x' (1 : ℂ)) =
        if x = x' then (1 : ℂ) else 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single]
    rw [h3] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [mul_comm]
  let pairEquiv : (F × F) ≃ (Fin 2 → F) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun y ↦ (y 0, y 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun y ↦ by ext i; fin_cases i <;> rfl }
  have hfactor : ∀ a a' b b' : F,
      (∑ y₀ : F, starRingEnd ℂ (M y₀ a) * M y₀ a') *
        (∑ y₁ : F, starRingEnd ℂ (N y₁ b) * N y₁ b') =
      if a = a' ∧ b = b' then (1 : ℂ) else 0 := by
    intro a a' b b'
    have hx_eq : pairEquiv (a, b) = pairEquiv (a', b') ↔ a = a' ∧ b = b' := by
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        exact ⟨h0, h1⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hsum := hinner (pairEquiv (a, b)) (pairEquiv (a', b'))
    rw [if_congr hx_eq rfl rfl] at hsum
    rw [← hsum, ← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y₀ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [hG, hG]
    simp only [pairEquiv, Equiv.coe_fn_mk, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, map_mul]
    ring
  let α : ℝ := ∑ y₁ : F, ‖N y₁ 0‖ ^ 2
  have hα_complex : (α : ℂ) = ∑ y₁ : F, starRingEnd ℂ (N y₁ 0) * N y₁ 0 := by
    dsimp [α]; push_cast
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [mul_comm, Complex.mul_conj']
  have hprod0 := hfactor 0 0 0 0
  simp only [and_self, ↓reduceIte] at hprod0
  have hα_ne : (α : ℂ) ≠ 0 := by
    intro hz
    rw [← hα_complex, hz, mul_zero] at hprod0
    exact zero_ne_one hprod0
  have hα_pos : 0 < α := by
    have hnonneg : 0 ≤ α := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases lt_or_eq_of_le hnonneg with h | h
    · exact h
    · exfalso; exact hα_ne (by simp [← h])
  set s : ℝ := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα_pos
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  have hs_sq : (s : ℂ) * (s : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hα_pos)]
  let M' : F → F → ℂ := fun y x ↦ (s : ℂ) * M y x
  let N' : F → F → ℂ := fun y x ↦ (s : ℂ)⁻¹ * N y x
  have hM'_ortho : ∀ a a' : F,
      ∑ y₀ : F, starRingEnd ℂ (M' y₀ a) * M' y₀ a' = if a = a' then (1 : ℂ) else 0 := by
    intro a a'
    have h := hfactor a a' 0 0
    simp only [and_true] at h
    rw [← hα_complex] at h
    have hsum : ∑ y₀ : F, starRingEnd ℂ (M' y₀ a) * M' y₀ a' =
        (∑ y₀ : F, starRingEnd ℂ (M y₀ a) * M y₀ a') * (α : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
      dsimp [M']
      rw [map_mul, Complex.conj_ofReal]
      calc (s : ℂ) * starRingEnd ℂ (M y₀ a) * ((s : ℂ) * M y₀ a')
          = starRingEnd ℂ (M y₀ a) * M y₀ a' * ((s : ℂ) * (s : ℂ)) := by ring
        _ = starRingEnd ℂ (M y₀ a) * M y₀ a' * (α : ℂ) := by rw [hs_sq]
    rw [hsum, h]
  have hN'_ortho : ∀ b b' : F,
      ∑ y₁ : F, starRingEnd ℂ (N' y₁ b) * N' y₁ b' = if b = b' then (1 : ℂ) else 0 := by
    intro b b'
    have hM0_sum : (∑ y₀ : F, starRingEnd ℂ (M y₀ 0) * M y₀ 0) = (α : ℂ)⁻¹ := by
      rw [← hα_complex] at hprod0
      exact eq_inv_of_mul_eq_one_left hprod0
    have h := hfactor 0 0 b b'
    simp only [true_and] at h
    rw [hM0_sum] at h
    have hsum : ∑ y₁ : F, starRingEnd ℂ (N' y₁ b) * N' y₁ b' =
        (α : ℂ)⁻¹ * ∑ y₁ : F, starRingEnd ℂ (N y₁ b) * N y₁ b' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      dsimp [N']
      rw [map_mul, map_inv₀, Complex.conj_ofReal]
      have hinv : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ = (α : ℂ)⁻¹ := by
        rw [← mul_inv, hs_sq]
      calc (s : ℂ)⁻¹ * starRingEnd ℂ (N y₁ b) * ((s : ℂ)⁻¹ * N y₁ b')
          = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * (starRingEnd ℂ (N y₁ b) * N y₁ b') := by ring
        _ = (α : ℂ)⁻¹ * (starRingEnd ℂ (N y₁ b) * N y₁ b') := by rw [hinv]
    rw [hsum, h]
  have mkOneQudit : ∀ K : F → F → ℂ,
      (∀ a a' : F, ∑ y : F, starRingEnd ℂ (K y a) * K y a' = if a = a' then (1 : ℂ) else 0) →
      ∃ U : UnitaryOp F (Fin 1), ∀ x y : Fin 1 → F,
        (U (EuclideanSpace.single x (1 : ℂ))).ofLp y = K (y 0) (x 0) := by
    intro K hK
    let f : QuditSpace F (Fin 1) →ₗ[ℂ] QuditSpace F (Fin 1) :=
      { toFun := fun ψ ↦ WithLp.toLp 2 (fun y : Fin 1 → F ↦
          ∑ x : Fin 1 → F, K (y 0) (x 0) * ψ.ofLp x)
        map_add' := fun u v ↦ by ext y; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          ext y
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring }
    have hnorm : ∀ ψ : QuditSpace F (Fin 1), ‖f ψ‖ = ‖ψ‖ := by
      intro ψ
      have hinner_eq : inner ℂ (f ψ) (f ψ) = inner ℂ ψ ψ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct]
        have hrewrite :
            ∑ y : Fin 1 → F, (f ψ).ofLp y * star (f ψ).ofLp y =
            ∑ x : Fin 1 → F, ∑ x' : Fin 1 → F,
              ψ.ofLp x' * starRingEnd ℂ (ψ.ofLp x) *
                (∑ y : Fin 1 → F, starRingEnd ℂ (K (y 0) (x 0)) * K (y 0) (x' 0)) := by
          have hstep : ∀ y : Fin 1 → F,
              (f ψ).ofLp y * star (f ψ).ofLp y =
                ∑ x : Fin 1 → F, ∑ x' : Fin 1 → F,
                  ψ.ofLp x' * starRingEnd ℂ (ψ.ofLp x) *
                    (starRingEnd ℂ (K (y 0) (x 0)) * K (y 0) (x' 0)) := by
            intro y
            change (∑ x' : Fin 1 → F, K (y 0) (x' 0) * ψ.ofLp x') *
                starRingEnd ℂ (∑ x : Fin 1 → F, K (y 0) (x 0) * ψ.ofLp x) = _
            rw [map_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [map_mul]; ring
          simp_rw [hstep]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [← Finset.mul_sum]
        rw [hrewrite]
        have hfin1 : ∀ x x' : Fin 1 → F,
            ∑ y : Fin 1 → F, starRingEnd ℂ (K (y 0) (x 0)) * K (y 0) (x' 0) =
              if x = x' then (1 : ℂ) else 0 := by
          intro x x'
          let e1 : F ≃ (Fin 1 → F) := (Equiv.funUnique (Fin 1) F).symm
          rw [← Equiv.sum_comp e1]
          have heq : (x 0 = x' 0) ↔ (x = x') := by
            constructor
            · intro h; ext i; fin_cases i; exact h
            · intro h; exact congrFun h 0
          simpa [e1, heq] using hK (x 0) (x' 0)
        simp_rw [hfin1]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp
      have hsq : ‖f ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        have h1 : ((‖f ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (f ψ) (f ψ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        have h2 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        exact Complex.ofReal_injective (by rw [h1, h2, hinner_eq])
      nlinarith [norm_nonneg (f ψ), norm_nonneg ψ]
    let iso : QuditSpace F (Fin 1) →ₗᵢ[ℂ] QuditSpace F (Fin 1) := ⟨f, hnorm⟩
    have hsurj : Function.Surjective iso := LinearMap.surjective_of_injective iso.injective
    let U : UnitaryOp F (Fin 1) := LinearIsometryEquiv.ofSurjective iso hsurj
    refine ⟨U, fun x y ↦ ?_⟩
    change ∑ x' : Fin 1 → F, K (y 0) (x' 0) * (EuclideanSpace.single x (1 : ℂ)).ofLp x' =
      K (y 0) (x 0)
    simp [EuclideanSpace.single]
  obtain ⟨A, hA⟩ := mkOneQudit M' hM'_ortho
  obtain ⟨B, hB⟩ := mkOneQudit N' hN'_ortho
  refine ⟨A, B, ?_⟩
  let e0 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e1 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have h1_not_e0 : (1 : Fin 2) ∉ Finset.univ.image e0 := by
    intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    fin_cases j; exact absurd hj (by decide)
  have h0_not_e1 : (0 : Fin 2) ∉ Finset.univ.image e1 := by
    intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    fin_cases j; exact absurd hj (by decide)
  have hon_basis : ∀ x y : Fin 2 → F,
      (G (EuclideanSpace.single x (1 : ℂ))).ofLp y =
        (compUnitary (placeUnitary e0 A) (placeUnitary e1 B)
          (EuclideanSpace.single x (1 : ℂ))).ofLp y := by
    intro x y
    rw [hG x y, compUnitary_apply, placeUnitary_apply_sum]
    simp_rw [placeUnitary_apply_sum]
    have hcomp1 : ∀ a : Fin 1 → F, mergeTuple e0 a y ∘ e1 = fun _ ↦ y 1 := by
      intro a; ext i; fin_cases i
      exact mergeTuple_apply_not_mem e0 a y h1_not_e0
    simp_rw [hcomp1]
    have hsingle : ∀ a b : Fin 1 → F,
        mergeTuple e1 b (mergeTuple e0 a y) = x ↔ a = (fun _ ↦ x 0) ∧ b = (fun _ ↦ x 1) := by
      intro a b
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have hm0 : mergeTuple e1 b (mergeTuple e0 a y) 0 = a 0 := by
          rw [mergeTuple_apply_not_mem e1 b _ h0_not_e1]
          exact mergeTuple_apply_emb e0 a y 0
        have hm1 : mergeTuple e1 b (mergeTuple e0 a y) 1 = b 0 :=
          mergeTuple_apply_emb e1 b _ 0
        rw [hm0] at h0; rw [hm1] at h1
        exact ⟨by ext i; fin_cases i; exact h0, by ext i; fin_cases i; exact h1⟩
      · rintro ⟨rfl, rfl⟩
        ext j; fin_cases j
        · change mergeTuple e1 (fun _ ↦ x 1) (mergeTuple e0 (fun _ ↦ x 0) y) 0 = x 0
          rw [mergeTuple_apply_not_mem e1 _ _ h0_not_e1]
          exact mergeTuple_apply_emb e0 _ y 0
        · change mergeTuple e1 (fun _ ↦ x 1) (mergeTuple e0 (fun _ ↦ x 0) y) 1 = x 1
          exact mergeTuple_apply_emb e1 _ _ 0
    have hsum_eval :
        ∑ a : Fin 1 → F, (A (EuclideanSpace.single a 1)).ofLp (y ∘ e0) *
          ∑ b : Fin 1 → F, (B (EuclideanSpace.single b 1)).ofLp (fun _ ↦ y 1) *
            (EuclideanSpace.single x (1 : ℂ)).ofLp (mergeTuple e1 b (mergeTuple e0 a y)) =
        (A (EuclideanSpace.single (fun _ ↦ x 0) 1)).ofLp (y ∘ e0) *
          (B (EuclideanSpace.single (fun _ ↦ x 1) 1)).ofLp (fun _ ↦ y 1) := by
      rw [Finset.sum_eq_single (fun _ ↦ x 0)]
      · congr 1
        rw [Finset.sum_eq_single (fun _ ↦ x 1)]
        · have hm := (hsingle (fun _ ↦ x 0) (fun _ ↦ x 1)).mpr ⟨rfl, rfl⟩
          rw [hm]; simp [EuclideanSpace.single]
        · intro b _ hb
          have hne : mergeTuple e1 b (mergeTuple e0 (fun _ ↦ x 0) y) ≠ x :=
            fun h ↦ hb ((hsingle _ _).mp h).2
          simp [EuclideanSpace.single, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        have hz : ∑ b : Fin 1 → F, (B (EuclideanSpace.single b 1)).ofLp (fun _ ↦ y 1) *
            (EuclideanSpace.single x (1 : ℂ)).ofLp (mergeTuple e1 b (mergeTuple e0 a y)) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : mergeTuple e1 b (mergeTuple e0 a y) ≠ x :=
            fun h ↦ ha ((hsingle _ _).mp h).1
          simp [EuclideanSpace.single, hne]
        rw [hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eval, hA, hB]
    dsimp [e0, M', N']
    have hcancel : (s : ℂ) * M (y 0) (x 0) * ((s : ℂ)⁻¹ * N (y 1) (x 1)) =
        M (y 0) (x 0) * N (y 1) (x 1) := by
      field_simp [hs_ne]
    exact hcancel.symm
  apply LinearIsometryEquiv.ext; intro ψ
  have hdecomp : ψ = ∑ x : Fin 2 → F, ψ.ofLp x • EuclideanSpace.single x (1 : ℂ) := by
    ext y
    have h := map_sum (EuclideanSpace.projₗ y : QuditSpace F (Fin 2) →ₗ[ℂ] ℂ)
      (fun x ↦ ψ.ofLp x • EuclideanSpace.single x (1 : ℂ)) Finset.univ
    change ψ.ofLp y = (EuclideanSpace.projₗ y) _
    rw [h]
    simp [EuclideanSpace.projₗ, EuclideanSpace.single]
  rw [hdecomp, map_sum, map_sum]
  ext y
  have hL := map_sum (EuclideanSpace.projₗ y : QuditSpace F (Fin 2) →ₗ[ℂ] ℂ)
    (fun x ↦ G (ψ.ofLp x • EuclideanSpace.single x 1)) Finset.univ
  have hR := map_sum (EuclideanSpace.projₗ y : QuditSpace F (Fin 2) →ₗ[ℂ] ℂ)
    (fun x ↦ (compUnitary (placeUnitary e0 A) (placeUnitary e1 B))
      (ψ.ofLp x • EuclideanSpace.single x 1)) Finset.univ
  change (EuclideanSpace.projₗ y) _ = (EuclideanSpace.projₗ y) _
  rw [hL, hR]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (G (ψ.ofLp x • EuclideanSpace.single x 1)).ofLp y =
    ((compUnitary (placeUnitary e0 A) (placeUnitary e1 B))
      (ψ.ofLp x • EuclideanSpace.single x 1)).ofLp y
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hon_basis x y]

/-! ### 2. Parallel-placement matrix formula and matching non-collinearity -/

/-- Matrix-entry product formula for `placeDisjointTuples M G`: for any pairwise disjoint set `M`
of `2`-tuples and any computational basis vectors `x, y`, the entry
`⟨y | placeDisjointTuples M G | x⟩` factors over the tuples in `M` and the untouched coordinates. -/
theorem placeDisjointTuples_single_apply {F : Type*} [Fintype F] [DecidableEq F]
    {k : ℕ} (M : Finset (Fin 2 ↪ Fin k)) (hdisj : PairwiseDisjointTuples M)
    (G : UnitaryOp F (Fin 2)) (x y : Fin k → F) :
    (placeDisjointTuples M G (EuclideanSpace.single x (1 : ℂ))).ofLp y =
      (∏ t ∈ M, (G (EuclideanSpace.single (x ∘ t) (1 : ℂ))).ofLp (y ∘ t)) *
        if ∀ j : Fin k, j ∉ coveredQudits M → y j = x j then (1 : ℂ) else 0 := by
  classical
  induction M using Finset.induction_on generalizing y with
  | empty =>
    rw [placeDisjointTuples_empty, Finset.prod_empty, one_mul]
    have hcov : ∀ j : Fin k, j ∉ coveredQudits (∅ : Finset (Fin 2 ↪ Fin k)) := by
      intro j; simp [coveredQudits_empty]
    change (EuclideanSpace.single x (1 : ℂ)).ofLp y =
      if ∀ j : Fin k, j ∉ coveredQudits (∅ : Finset (Fin 2 ↪ Fin k)) → y j = x j then 1 else 0
    by_cases h : y = x
    · subst h
      simp [EuclideanSpace.single]
    · have hne : ¬ ∀ j : Fin k, j ∉ coveredQudits (∅ : Finset (Fin 2 ↪ Fin k)) → y j = x j :=
        fun hall ↦ h (funext fun j ↦ hall j (hcov j))
      simp [EuclideanSpace.single, h, hne]
  | @insert t s ht ih =>
    have hdisj_s : PairwiseDisjointTuples s :=
      fun t₁ ht₁ t₂ ht₂ hne ↦
        hdisj t₁ (Finset.mem_insert_of_mem ht₁) t₂ (Finset.mem_insert_of_mem ht₂) hne
    have hdisj_ts : Disjoint (Finset.univ.image t) (coveredQudits s) := by
      rw [disjoint_coveredQudits_right]
      intro t' ht'
      exact hdisj t (Finset.mem_insert_self t s) t' (Finset.mem_insert_of_mem ht')
        (fun heq ↦ ht (heq ▸ ht'))
    rw [placeDisjointTuples_insert ht hdisj G, compUnitary_apply, placeUnitary_apply_sum,
      Finset.prod_insert ht]
    simp_rw [ih hdisj_s]
    have hcomp_s : ∀ a : Fin 2 → F, ∀ t' ∈ s, mergeTuple t a y ∘ t' = y ∘ t' := by
      intro a t' ht'; ext i
      have hnot : t' i ∉ Finset.univ.image t :=
        Finset.disjoint_right.mp hdisj_ts
          (Finset.mem_biUnion.mpr ⟨t', ht', Finset.mem_image_of_mem t' (Finset.mem_univ i)⟩)
      exact mergeTuple_apply_not_mem t a y hnot
    have hcov_ins : coveredQudits (insert t s) = Finset.univ.image t ∪ coveredQudits s :=
      Finset.biUnion_insert
    have hcond : ∀ a : Fin 2 → F,
        (∀ j, j ∉ coveredQudits s → mergeTuple t a y j = x j) ↔
        (a = x ∘ t ∧ ∀ j, j ∉ coveredQudits (insert t s) → y j = x j) := by
      intro a
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · ext i
          have hnot : t i ∉ coveredQudits s :=
            Finset.disjoint_left.mp hdisj_ts (Finset.mem_image_of_mem t (Finset.mem_univ i))
          have := hall (t i) hnot
          rwa [mergeTuple_apply_emb] at this
        · intro j hj
          rw [hcov_ins, Finset.mem_union, not_or] at hj
          have := hall j hj.2
          rwa [mergeTuple_apply_not_mem t a y hj.1] at this
      · rintro ⟨rfl, hrest⟩ j hj
        by_cases hm : j ∈ Finset.univ.image t
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
          rw [mergeTuple_apply_emb]; rfl
        · rw [mergeTuple_apply_not_mem t _ y hm]
          exact hrest j (by rw [hcov_ins, Finset.mem_union]; exact not_or.mpr ⟨hm, hj⟩)
    by_cases hrest : ∀ j : Fin k, j ∉ coveredQudits (insert t s) → y j = x j
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hrest hn), mul_one]
      rw [Finset.sum_eq_single (x ∘ t)]
      · have htrue := (hcond (x ∘ t)).mpr ⟨rfl, hrest⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd htrue hn), mul_one]
        have hprod : ∏ t' ∈ s, (G (EuclideanSpace.single (x ∘ t') 1)).ofLp
            (mergeTuple t (x ∘ t) y ∘ t') =
          ∏ t' ∈ s, (G (EuclideanSpace.single (x ∘ t') 1)).ofLp (y ∘ t') :=
          Finset.prod_congr rfl fun t' ht' ↦ by rw [hcomp_s _ t' ht']
        rw [hprod]
      · intro a _ hne
        have hfalse : ¬ (∀ j, j ∉ coveredQudits s → mergeTuple t a y j = x j) :=
          fun h ↦ hne ((hcond a).mp h).1
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hfalse), mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hrest), mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hfalse : ¬ (∀ j, j ∉ coveredQudits s → mergeTuple t a y j = x j) :=
        fun h ↦ hrest ((hcond a).mp h).2
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hfalse), mul_zero, mul_zero]

/-- If `G` is a non-product 2-qudit unitary (`¬ IsProductTwoQuditUnitary G`), and `M₁, M₂` are
pairwise disjoint sets of `2`-tuples with some pair `t₀ ∈ M₁` whose unordered pair `{t₀ 0, t₀ 1}`
does NOT appear in `M₂`, then `placeDisjointTuples M₁ G` and `placeDisjointTuples M₂ G` are
non-collinear. -/
theorem placeDisjointTuples_nonCollinear_of_nonProduct {F : Type*}
    [Field F] [Fintype F] {k : ℕ}
    {G : UnitaryOp F (Fin 2)} (hG : IsNonProductTwoQuditUnitary G)
    {M₁ M₂ : Finset (Fin 2 ↪ Fin k)}
    (hdisj₁ : PairwiseDisjointTuples M₁) (hdisj₂ : PairwiseDisjointTuples M₂)
    {t₀ : Fin 2 ↪ Fin k} (ht₀ : t₀ ∈ M₁)
    (hnot : ∀ t ∈ M₂, ¬ (t₀ 0 ∈ Finset.univ.image t ∧ t₀ 1 ∈ Finset.univ.image t))
    (c : ℂ) (hc : ‖c‖ = 1) :
    placeDisjointTuples M₁ G ≠ smulUnitary c hc (placeDisjointTuples M₂ G) := by
  classical
  intro heq
  set a := t₀ 0
  set b := t₀ 1
  have hab : a ≠ b := t₀.injective.ne (by decide)
  have hG_ne : ∃ yStar : Fin 2 → F, (G (EuclideanSpace.single 0 (1 : ℂ))).ofLp yStar ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : G (EuclideanSpace.single (0 : Fin 2 → F) (1 : ℂ)) = 0 := by ext y; exact hall y
    have hnorm := G.norm_map (EuclideanSpace.single (0 : Fin 2 → F) (1 : ℂ))
    rw [hz, norm_zero, EuclideanSpace.orthonormal_single.1] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨yStar, hyStar⟩ := hG_ne
  let x0 : Fin k → F := 0
  let y0 : Fin k → F := fun j ↦
    if h : ∃ t ∈ M₁.erase t₀, j ∈ Finset.univ.image t then
      if j = h.choose 0 then yStar 0 else yStar 1
    else 0
  have hy0_on : ∀ t ∈ M₁.erase t₀, y0 ∘ t = yStar := by
    intro t ht
    ext i
    have hmem : ∃ t' ∈ M₁.erase t₀, t i ∈ Finset.univ.image t' :=
      ⟨t, ht, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
    have hchoose_eq : hmem.choose = t := by
      by_contra hne
      have hd := hdisj₁ hmem.choose (Finset.mem_of_mem_erase hmem.choose_spec.1)
        t (Finset.mem_of_mem_erase ht) hne
      exact Finset.disjoint_left.mp hd hmem.choose_spec.2
        (Finset.mem_image_of_mem t (Finset.mem_univ i))
    change (if h : ∃ t' ∈ M₁.erase t₀, t i ∈ Finset.univ.image t' then
      if t i = h.choose 0 then yStar 0 else yStar 1 else 0) = yStar i
    simp only [hmem, ↓reduceDIte, hchoose_eq]
    fin_cases i
    · simp
    · simp [t.injective.ne (by decide : (1 : Fin 2) ≠ 0)]
  have hy0_outside : ∀ j : Fin k, j ∉ coveredQudits M₁ → y0 j = 0 := by
    intro j hj
    have hnot_ex : ¬ ∃ t ∈ M₁.erase t₀, j ∈ Finset.univ.image t := by
      rintro ⟨t, ht, hmt⟩
      exact hj (Finset.mem_biUnion.mpr ⟨t, Finset.mem_of_mem_erase ht, hmt⟩)
    dsimp [y0]
    simp only [hnot_ex, ↓reduceDIte]
  let C₁ : ℂ := ∏ t ∈ M₁.erase t₀, (G (EuclideanSpace.single (x0 ∘ t) 1)).ofLp (y0 ∘ t)
  have hC₁_ne : C₁ ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    rw [hy0_on t ht]
    have hx0t : x0 ∘ t = 0 := rfl
    rw [hx0t]
    exact hyStar
  have heval_eq : ∀ u v : Fin 2 → F,
      C₁ * (G (EuclideanSpace.single u 1)).ofLp v =
        c * (placeDisjointTuples M₂ G (EuclideanSpace.single (mergeTuple t₀ u x0) 1)).ofLp
          (mergeTuple t₀ v y0) := by
    intro u v
    have h1 := congrArg
      (fun (U : UnitaryOp F (Fin k)) ↦
        (U (EuclideanSpace.single (mergeTuple t₀ u x0) (1 : ℂ))).ofLp (mergeTuple t₀ v y0))
      heq
    simp only [smulUnitary_apply, PiLp.smul_apply, smul_eq_mul] at h1
    rw [placeDisjointTuples_single_apply M₁ hdisj₁ G] at h1
    have houtside : ∀ j : Fin k, j ∉ coveredQudits M₁ →
        mergeTuple t₀ v y0 j = mergeTuple t₀ u x0 j := by
      intro j hj
      have hnot0 : j ∉ Finset.univ.image t₀ :=
        fun hm ↦ hj (Finset.mem_biUnion.mpr ⟨t₀, ht₀, hm⟩)
      rw [mergeTuple_apply_not_mem t₀ v y0 hnot0, mergeTuple_apply_not_mem t₀ u x0 hnot0,
        hy0_outside j hj]
      rfl
    have hif1 :
        (if ∀ j : Fin k, j ∉ coveredQudits M₁ → mergeTuple t₀ v y0 j = mergeTuple t₀ u x0 j
          then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd houtside h
    rw [hif1, mul_one] at h1
    rw [← Finset.mul_prod_erase M₁ _ ht₀, mergeTuple_comp_emb, mergeTuple_comp_emb] at h1
    have hprod_eq : ∏ t ∈ M₁.erase t₀,
        (G (EuclideanSpace.single (mergeTuple t₀ u x0 ∘ t) 1)).ofLp (mergeTuple t₀ v y0 ∘ t) =
        C₁ := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hd := hdisj₁ t₀ ht₀ t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht).symm
      have hu : mergeTuple t₀ u x0 ∘ t = x0 ∘ t := by
        ext i
        exact mergeTuple_apply_not_mem t₀ u x0
          (Finset.disjoint_right.mp hd (Finset.mem_image_of_mem t (Finset.mem_univ i)))
      have hv : mergeTuple t₀ v y0 ∘ t = y0 ∘ t := by
        ext i
        exact mergeTuple_apply_not_mem t₀ v y0
          (Finset.disjoint_right.mp hd (Finset.mem_image_of_mem t (Finset.mem_univ i)))
      rw [hu, hv]
    rw [hprod_eq, mul_comm] at h1
    exact h1
  let M₂a : Finset (Fin 2 ↪ Fin k) := M₂.filter (fun t ↦ a ∈ Finset.univ.image t)
  let M₂b : Finset (Fin 2 ↪ Fin k) := M₂.filter (fun t ↦ b ∈ Finset.univ.image t)
  let M₂r : Finset (Fin 2 ↪ Fin k) :=
    M₂.filter (fun t ↦ a ∉ Finset.univ.image t ∧ b ∉ Finset.univ.image t)
  have hdisj_ab : Disjoint M₂a M₂b := by
    rw [Finset.disjoint_left]
    intro t hta htb
    exact hnot t (Finset.mem_filter.mp hta).1
      ⟨(Finset.mem_filter.mp hta).2, (Finset.mem_filter.mp htb).2⟩
  have hpart : M₂ = M₂a ∪ M₂b ∪ M₂r := by
    ext t
    simp only [M₂a, M₂b, M₂r, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_abr : Disjoint (M₂a ∪ M₂b) M₂r := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [M₂a, M₂b, M₂r, Finset.mem_union, Finset.mem_filter] at ht1 ht2
    tauto
  let pairVec : F → F → (Fin 2 → F) := fun p₀ p₁ i ↦ if i = 0 then p₀ else p₁
  let fA : F → F → ℂ := fun v₀ u₀ ↦
    (∏ t ∈ M₂a, (G (EuclideanSpace.single (mergeTuple t₀ (pairVec u₀ 0) x0 ∘ t) 1)).ofLp
      (mergeTuple t₀ (pairVec v₀ 0) y0 ∘ t)) *
    (if a ∉ coveredQudits M₂ → v₀ = u₀ then (1 : ℂ) else 0)
  let fB : F → F → ℂ := fun v₁ u₁ ↦
    (∏ t ∈ M₂b, (G (EuclideanSpace.single (mergeTuple t₀ (pairVec 0 u₁) x0 ∘ t) 1)).ofLp
      (mergeTuple t₀ (pairVec 0 v₁) y0 ∘ t)) *
    (if b ∉ coveredQudits M₂ → v₁ = u₁ then (1 : ℂ) else 0)
  let C₂ : ℂ :=
    (∏ t ∈ M₂r, (G (EuclideanSpace.single (x0 ∘ t) 1)).ofLp (y0 ∘ t)) *
    (if ∀ j : Fin k, j ∉ coveredQudits M₂ → j ≠ a → j ≠ b → y0 j = x0 j then (1 : ℂ) else 0)
  apply hG
  refine isProductTwoQuditUnitary_of_matrix_factor
    (M := fun v₀ u₀ ↦ C₁⁻¹ * c * C₂ * fA v₀ u₀) (N := fB) ?_
  intro u v
  have hU := heval_eq u v
  rw [placeDisjointTuples_single_apply M₂ hdisj₂ G] at hU
  have hprod_split :
      ∏ t ∈ M₂, (G (EuclideanSpace.single (mergeTuple t₀ u x0 ∘ t) 1)).ofLp
        (mergeTuple t₀ v y0 ∘ t) =
      (∏ t ∈ M₂a, (G (EuclideanSpace.single (mergeTuple t₀ (pairVec (u 0) 0) x0 ∘ t) 1)).ofLp
        (mergeTuple t₀ (pairVec (v 0) 0) y0 ∘ t)) *
      (∏ t ∈ M₂b, (G (EuclideanSpace.single (mergeTuple t₀ (pairVec 0 (u 1)) x0 ∘ t) 1)).ofLp
        (mergeTuple t₀ (pairVec 0 (v 1)) y0 ∘ t)) *
      (∏ t ∈ M₂r, (G (EuclideanSpace.single (x0 ∘ t) 1)).ofLp (y0 ∘ t)) := by
    conv_lhs => rw [hpart]
    rw [Finset.prod_union hdisj_abr, Finset.prod_union hdisj_ab]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hnb : b ∉ Finset.univ.image t :=
          fun hb ↦ hnot t (Finset.mem_filter.mp ht).1 ⟨(Finset.mem_filter.mp ht).2, hb⟩
        have hEq : ∀ (w w' : Fin 2 → F) (z : Fin k → F), w 0 = w' 0 →
            mergeTuple t₀ w z ∘ t = mergeTuple t₀ w' z ∘ t := by
          intro w w' z h0; ext i
          dsimp only [Function.comp_apply]
          by_cases ha' : t i = a
          · rw [ha']; change mergeTuple t₀ w z (t₀ 0) = mergeTuple t₀ w' z (t₀ 0)
            rw [mergeTuple_apply_emb, mergeTuple_apply_emb, h0]
          · have hb' : t i ≠ b := fun h ↦ hnb (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
            have hnot0 : t i ∉ Finset.univ.image t₀ := by
              intro hm; obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
              fin_cases q
              · exact ha' hq.symm
              · exact hb' hq.symm
            rw [mergeTuple_apply_not_mem t₀ w z hnot0, mergeTuple_apply_not_mem t₀ w' z hnot0]
        rw [hEq u (pairVec (u 0) 0) x0 rfl, hEq v (pairVec (v 0) 0) y0 rfl]
      · refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hna : a ∉ Finset.univ.image t :=
          fun ha ↦ hnot t (Finset.mem_filter.mp ht).1 ⟨ha, (Finset.mem_filter.mp ht).2⟩
        have hEq : ∀ (w w' : Fin 2 → F) (z : Fin k → F), w 1 = w' 1 →
            mergeTuple t₀ w z ∘ t = mergeTuple t₀ w' z ∘ t := by
          intro w w' z h1; ext i
          dsimp only [Function.comp_apply]
          by_cases hb' : t i = b
          · rw [hb']; change mergeTuple t₀ w z (t₀ 1) = mergeTuple t₀ w' z (t₀ 1)
            rw [mergeTuple_apply_emb, mergeTuple_apply_emb, h1]
          · have ha' : t i ≠ a := fun h ↦ hna (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
            have hnot0 : t i ∉ Finset.univ.image t₀ := by
              intro hm; obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
              fin_cases q
              · exact ha' hq.symm
              · exact hb' hq.symm
            rw [mergeTuple_apply_not_mem t₀ w z hnot0, mergeTuple_apply_not_mem t₀ w' z hnot0]
        rw [hEq u (pairVec 0 (u 1)) x0 rfl, hEq v (pairVec 0 (v 1)) y0 rfl]
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hna := (Finset.mem_filter.mp ht).2.1
      have hnb := (Finset.mem_filter.mp ht).2.2
      have hEq : ∀ (w : Fin 2 → F) (z : Fin k → F), mergeTuple t₀ w z ∘ t = z ∘ t := by
        intro w z; ext i
        have hnot0 : t i ∉ Finset.univ.image t₀ := by
          intro hm; obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
          fin_cases q
          · have hqa : a = t i := hq
            exact hna (hqa ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
          · have hqb : b = t i := hq
            exact hnb (hqb ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
        exact mergeTuple_apply_not_mem t₀ w z hnot0
      rw [hEq u x0, hEq v y0]
  have hind_split :
      (if ∀ j : Fin k, j ∉ coveredQudits M₂ → mergeTuple t₀ v y0 j = mergeTuple t₀ u x0 j
        then (1 : ℂ) else 0) =
      (if a ∉ coveredQudits M₂ → v 0 = u 0 then (1 : ℂ) else 0) *
      (if b ∉ coveredQudits M₂ → v 1 = u 1 then (1 : ℂ) else 0) *
      (if ∀ j : Fin k, j ∉ coveredQudits M₂ → j ≠ a → j ≠ b → y0 j = x0 j
        then (1 : ℂ) else 0) := by
    have hiff : (∀ j : Fin k, j ∉ coveredQudits M₂ → mergeTuple t₀ v y0 j = mergeTuple t₀ u x0 j) ↔
        ((a ∉ coveredQudits M₂ → v 0 = u 0) ∧
         (b ∉ coveredQudits M₂ → v 1 = u 1) ∧
         (∀ j : Fin k, j ∉ coveredQudits M₂ → j ≠ a → j ≠ b → y0 j = x0 j)) := by
      constructor
      · intro h
        refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun j hj hja hjb ↦ ?_⟩
        · simpa [a, mergeTuple_apply_emb] using h a ha
        · simpa [b, mergeTuple_apply_emb] using h b hb
        · have hnot0 : j ∉ Finset.univ.image t₀ := by
            intro hm; obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
            fin_cases q
            · exact hja hq.symm
            · exact hjb hq.symm
          have := h j hj
          rwa [mergeTuple_apply_not_mem t₀ v y0 hnot0, mergeTuple_apply_not_mem t₀ u x0 hnot0]
            at this
      · rintro ⟨ha, hb, hr⟩ j hj
        by_cases hja : j = a
        · subst hja; simpa [a, mergeTuple_apply_emb] using ha hj
        · by_cases hjb : j = b
          · subst hjb; simpa [b, mergeTuple_apply_emb] using hb hj
          · have hnot0 : j ∉ Finset.univ.image t₀ := by
              intro hm; obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
              fin_cases q
              · exact hja hq.symm
              · exact hjb hq.symm
            rw [mergeTuple_apply_not_mem t₀ v y0 hnot0, mergeTuple_apply_not_mem t₀ u x0 hnot0]
            exact hr j hj hja hjb
    by_cases h : ∀ j : Fin k, j ∉ coveredQudits M₂ → mergeTuple t₀ v y0 j = mergeTuple t₀ u x0 j
    · obtain ⟨h1, h2, h3⟩ := hiff.mp h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn), mul_one, mul_one]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
      by_cases h1 : a ∉ coveredQudits M₂ → v 0 = u 0
      · by_cases h2 : b ∉ coveredQudits M₂ → v 1 = u 1
        · have h3 : ¬ (∀ j : Fin k, j ∉ coveredQudits M₂ → j ≠ a → j ≠ b → y0 j = x0 j) :=
            fun h3 ↦ h (hiff.mpr ⟨h1, h2, h3⟩)
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h3), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), zero_mul, zero_mul]
  rw [hprod_split, hind_split] at hU
  have hmul : C₁ * (G (EuclideanSpace.single u 1)).ofLp v =
      C₁ * (C₁⁻¹ * c * C₂ * fA (v 0) (u 0) * fB (v 1) (u 1)) := by
    rw [hU]
    dsimp [C₂, fA, fB]
    field_simp [hC₁_ne]
  exact mul_left_cancel₀ hC₁_ne hmul

/-! ### 3. Counting perfect matchings and Corollary `coro style`, bullet 2 -/

/-- The set of unordered perfect matchings of a finite set `s`: families `M` of 2-element
subsets of `s` that are pairwise disjoint and cover `s`. -/
private def perfectMatchings {k : ℕ} (s : Finset (Fin k)) : Finset (Finset (Finset (Fin k))) :=
  (s.powerset.filter (fun e ↦ e.card = 2)).powerset.filter (fun M ↦
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ M.biUnion id = s)

/-- The number of unordered perfect matchings of an even-cardinality finite set `s` of size
`2 * m` is `(2 * m - 1)‼` (with `(-1)‼ = 0‼ = 1` for `m = 0`). -/
private lemma card_perfectMatchings_even {k : ℕ} :
    ∀ m : ℕ, ∀ s : Finset (Fin k), s.card = 2 * m →
      (perfectMatchings s).card = (2 * m - 1).doubleFactorial := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    have hpm : perfectMatchings (∅ : Finset (Fin k)) = {∅} := by
      ext M
      simp only [perfectMatchings, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, _, _⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have he2 := (Finset.mem_filter.mp (hsub he)).2
        have he0 := Finset.subset_empty.mp
          (Finset.mem_powerset.mp (Finset.mem_filter.mp (hsub he)).1)
        subst he0; simp at he2
      · rintro rfl; simp
    rw [hpm]; simp
  | succ m ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let x : Fin k := s.min' hne
    have hx : x ∈ s := Finset.min'_mem s hne
    let f : (Σ y : {y // y ∈ s.erase x}, {M // M ∈ perfectMatchings ((s.erase x).erase y.1)}) →
        {M // M ∈ perfectMatchings s} := fun ⟨⟨y, hy⟩, ⟨M', hM'⟩⟩ ↦
      ⟨insert {x, y} M', by
        have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        have hys : y ∈ s := (Finset.mem_erase.mp hy).2
        have hM'f := Finset.mem_filter.mp hM'
        have hM'sub := Finset.mem_powerset.mp hM'f.1
        have hM'disj := hM'f.2.1
        have hM'cov := hM'f.2.2
        rw [perfectMatchings, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · have h1 := Finset.mem_filter.mp (hM'sub he')
            rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨(Finset.mem_powerset.mp h1.1).trans
              ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), h1.2⟩
        · intro e₁ he₁ e₂ he₂ hne'
          rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
            rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact absurd rfl hne'
          · rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            have hzs : z ∈ (s.erase x).erase y := by
              rw [← hM'cov]; exact Finset.mem_biUnion.mpr ⟨e₂, he₂', hz₂⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁
            rcases hz₁ with rfl | rfl
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzs).2).1 rfl
            · exact (Finset.mem_erase.mp hzs).1 rfl
          · rw [Finset.disjoint_right]
            intro z hz₂ hz₁
            have hzs : z ∈ (s.erase x).erase y := by
              rw [← hM'cov]; exact Finset.mem_biUnion.mpr ⟨e₁, he₁', hz₁⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂
            rcases hz₂ with rfl | rfl
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzs).2).1 rfl
            · exact (Finset.mem_erase.mp hzs).1 rfl
          · exact hM'disj e₁ he₁' e₂ he₂' hne'
        · rw [Finset.biUnion_insert, id_eq, hM'cov]
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase]
          constructor
          · rintro ((rfl | rfl) | ⟨_, _, hz⟩) <;> assumption
          · intro hz
            by_cases hzx : z = x
            · left; left; exact hzx
            · by_cases hzy : z = y
              · left; right; exact hzy
              · right; exact ⟨hzy, hzx, hz⟩⟩
    have hφ_bij : Function.Bijective f := by
      constructor
      · rintro ⟨⟨y₁, hy₁⟩, ⟨M₁, hM₁⟩⟩ ⟨⟨y₂, hy₂⟩, ⟨M₂, hM₂⟩⟩ heq
        have hM_eq : insert {x, y₁} M₁ = insert {x, y₂} M₂ := congrArg Subtype.val heq
        have hnot1 : ∀ e ∈ M₁, x ∉ e := by
          intro e he hxe
          have hcov := (Finset.mem_filter.mp hM₁).2.2
          have hx' : x ∈ (s.erase x).erase y₁ := hcov ▸ Finset.mem_biUnion.mpr ⟨e, he, hxe⟩
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1 rfl
        have hnot2 : ∀ e ∈ M₂, x ∉ e := by
          intro e he hxe
          have hcov := (Finset.mem_filter.mp hM₂).2.2
          have hx' : x ∈ (s.erase x).erase y₂ := hcov ▸ Finset.mem_biUnion.mpr ⟨e, he, hxe⟩
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1 rfl
        have hpair_eq : ({x, y₁} : Finset (Fin k)) = {x, y₂} := by
          have hmem : ({x, y₁} : Finset (Fin k)) ∈ insert {x, y₂} M₂ := by
            rw [← hM_eq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hmem with h | h
          · exact h
          · exact absurd (Finset.mem_insert_self x {y₁}) (hnot2 _ h)
        have hy_eq : y₁ = y₂ := by
          have hmem : y₁ ∈ ({x, y₂} : Finset (Fin k)) := by
            rw [← hpair_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact absurd h (Finset.mem_erase.mp hy₁).1
          · exact h
        subst hy_eq
        have hM1_not : ({x, y₁} : Finset (Fin k)) ∉ M₁ :=
          fun h ↦ hnot1 _ h (Finset.mem_insert_self x _)
        have hM2_not : ({x, y₁} : Finset (Fin k)) ∉ M₂ :=
          fun h ↦ hnot2 _ h (Finset.mem_insert_self x _)
        have hM12 : M₁ = M₂ := by
          have := congrArg (fun T ↦ T.erase ({x, y₁} : Finset (Fin k))) hM_eq
          simpa [Finset.erase_insert hM1_not, Finset.erase_insert hM2_not] using this
        subst hM12; rfl
      · rintro ⟨M, hM⟩
        have hMf := Finset.mem_filter.mp hM
        have hMsub := Finset.mem_powerset.mp hMf.1
        have hMdisj := hMf.2.1
        have hMcov := hMf.2.2
        have hx_cov : x ∈ M.biUnion id := hMcov.symm ▸ hx
        obtain ⟨e₀, he₀M, hxe₀⟩ := Finset.mem_biUnion.mp hx_cov
        change x ∈ e₀ at hxe₀
        have he₀_card : e₀.card = 2 := (Finset.mem_filter.mp (hMsub he₀M)).2
        have he₀_sub : e₀ ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp (hMsub he₀M)).1
        have hcard_erase : (e₀.erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hxe₀, he₀_card]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_erase
        have hye₀ : y ∈ e₀ :=
          Finset.mem_of_mem_erase (by rw [hy_eq]; exact Finset.mem_singleton_self y)
        have hxy : y ≠ x :=
          (Finset.mem_erase.mp (by rw [hy_eq]; exact Finset.mem_singleton_self y)).1
        have he₀_pair : e₀ = {x, y} := by
          ext z
          by_cases hzx : z = x
          · subst hzx; simp [hxe₀]
          · simp only [Finset.mem_insert, Finset.mem_singleton, hzx, false_or]
            rw [← Finset.mem_singleton, ← hy_eq, Finset.mem_erase]
            exact ⟨fun hz ↦ ⟨hzx, hz⟩, fun h ↦ h.2⟩
        have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy, he₀_sub hye₀⟩
        let M' := M.erase e₀
        have hM'_mem : M' ∈ perfectMatchings ((s.erase x).erase y) := by
          rw [perfectMatchings, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            have heM : e ∈ M := Finset.mem_of_mem_erase he
            have hne' : e ≠ e₀ := Finset.ne_of_mem_erase he
            have hd := hMdisj e heM e₀ he₀M hne'
            have h1 := Finset.mem_filter.mp (hMsub heM)
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨fun z hz ↦ ?_, h1.2⟩
            have hzs : z ∈ s := Finset.mem_powerset.mp h1.1 hz
            have hz_not : z ∉ e₀ := Finset.disjoint_left.mp hd hz
            rw [he₀_pair] at hz_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
            exact Finset.mem_erase.mpr ⟨hz_not.2, Finset.mem_erase.mpr ⟨hz_not.1, hzs⟩⟩
          · intro e₁ he₁ e₂ he₂ hne'
            exact hMdisj e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂) hne'
          · ext z
            simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase]
            constructor
            · rintro ⟨e, he, hze⟩
              have heM : e ∈ M := Finset.mem_of_mem_erase he
              have hd := hMdisj e heM e₀ he₀M (Finset.ne_of_mem_erase he)
              have hz_not : z ∉ e₀ := Finset.disjoint_left.mp hd hze
              rw [he₀_pair] at hz_not
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
              exact ⟨hz_not.2, hz_not.1, hMcov ▸ Finset.mem_biUnion.mpr ⟨e, heM, hze⟩⟩
            · rintro ⟨hzy, hzx, hzs⟩
              obtain ⟨e, heM, hze⟩ := Finset.mem_biUnion.mp (hMcov.symm ▸ hzs)
              change z ∈ e at hze
              have hne' : e ≠ e₀ := by
                rintro rfl; rw [he₀_pair] at hze
                simp only [Finset.mem_insert, Finset.mem_singleton] at hze
                rcases hze with rfl | rfl <;> contradiction
              exact ⟨e, Finset.mem_erase.mpr ⟨hne', heM⟩, hze⟩
        refine ⟨⟨⟨y, hy_er⟩, ⟨M', hM'_mem⟩⟩, ?_⟩
        apply Subtype.ext
        change insert {x, y} (M.erase e₀) = M
        rw [← he₀_pair, Finset.insert_erase he₀M]
    have hcard_eq : (perfectMatchings s).card =
        ∑ y ∈ s.erase x, (perfectMatchings ((s.erase x).erase y)).card := by
      have h1 := Fintype.card_of_bijective hφ_bij
      simp only [Fintype.card_coe, Fintype.card_sigma] at h1
      rw [← h1]
      exact Finset.sum_attach (s.erase x) (fun y ↦ (perfectMatchings ((s.erase x).erase y)).card)
    rw [hcard_eq]
    have hconst : ∀ y ∈ s.erase x,
        (perfectMatchings ((s.erase x).erase y)).card = (2 * m - 1).doubleFactorial := by
      intro y hy
      apply ih
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hs]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hx, hs]
    cases m with
    | zero => decide
    | succ m' =>
      have h1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      have h2 : 2 * (m' + 1 + 1) - 1 = (2 * m' + 1) + 2 := by omega
      rw [h1, h2, Nat.doubleFactorial_add_two]

/-- **Corollary `coro style`, bullet 2 (sharp version for non-product 2-qudit gates)**
(`main.tex:958-969`):
On any family of qudit CSS codes `Q n` of minimum distance `≥ 3` and asymptotic rate
`codeRate (Q n) ≥ 3/4 + ε` (`ε > 0`), for every non-product 2-qudit unitary `G`
(`¬ IsProductTwoQuditUnitary G`), `G` is eventually NOT `permUnitarySet`-addressable
(equivalently, not `permUnitarySet`-parallel-addressable). -/
theorem not_permAddressable_nonProduct_of_rate_gt_three_fourths {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {mX mZ : ℕ → Type*} [∀ n, Fintype (mX n)] [∀ n, Fintype (mZ n)]
    (Q : ∀ n : ℕ, CSSCode F (mX n) (mZ n) (Fin n))
    (G : UnitaryOp F (Fin 2)) (hG : IsNonProductTwoQuditUnitary G)
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd : ∀ n ≥ n₁, 3 ≤ (Q n).minDistance)
    (hrate : ∀ n ≥ n₁, (3 / 4 : ℝ) + ε ≤ codeRate (Q n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (Q n),
      ¬ IsAddressable B (permUnitarySet F (Fin n)) G := by
  classical
  let a : ℕ → ℕ := fun n ↦ (Q n).logicalDim
  let b : ℕ → ℕ := fun n ↦ max (Module.finrank F (Q n).xCode) (Module.finrank F (Q n).zCode)
  have hb_le : ∀ n ≥ n₁, b n ≤ n := by
    intro n _
    dsimp [b]
    refine max_le ?_ ?_
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q n).xCode
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q n).zCode
  have hrate_ab : ∀ n ≥ max n₁ 1,
      (1 : ℝ) + ε ≤ (1 / 2 : ℝ) * ((a n : ℝ) / (n : ℝ)) + (b n : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos_nat : 0 < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    have : Nonempty (Fin n) := ⟨⟨0, le_trans (le_max_right _ _) hn⟩⟩
    have hsum := css_codeRate_eq_add_sub_one (Q n)
    have hr := hrate n hn1
    have hcr : codeRate (Q n) = (a n : ℝ) / (n : ℝ) := by simp [codeRate_eq_div, a]
    have hmax_eq : max (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode) =
        (b n : ℝ) / (n : ℝ) := by
      simp only [classicalCodeRate_eq_div, Fintype.card_fin, b]
      rw [max_div_div_right (le_of_lt hn_pos), Nat.cast_max]
    have hmin_le : min (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode) ≤
        max (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode) := min_le_max
    have hmax_ge : (codeRate (Q n) + 1) / 2 ≤ (b n : ℝ) / (n : ℝ) := by
      rw [← hmax_eq]; linarith
    rw [← hcr]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_factorial_div_lt_matching_doubleFactorial hε (max n₁ 1)
    (fun n hn ↦ hb_le n (le_trans (le_max_left _ _) hn)) hrate_ab
  refine ⟨max (max n₀ n₁) 4, fun n hn B haddr ↦ ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left n₀ n₁) (le_max_left _ 4)) hn
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_right n₀ n₁) (le_max_left _ 4)) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ 4) hn
  set k := (Q n).logicalDim
  have hk_ge2 : 2 ≤ k := by
    have hr := hrate n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcr : (3 / 4 : ℝ) < (k : ℝ) / (n : ℝ) := by
      have : codeRate (Q n) = (k : ℝ) / (n : ℝ) := by simp [codeRate_eq_div, k]
      linarith
    rw [div_lt_div_iff₀ (by norm_num) hn_pos] at hcr
    have : (3 : ℝ) * (n : ℝ) < 4 * (k : ℝ) := by linarith
    have hnat : 3 * n < 4 * k := by exact_mod_cast this
    omega
  have hP : ∀ G₁ ∈ permUnitarySet F (Fin n), ∀ G₂ ∈ permUnitarySet F (Fin n),
      compUnitary G₁ G₂ ∈ permUnitarySet F (Fin n) := by
    rintro _ ⟨τ₁, rfl⟩ _ ⟨τ₂, rfl⟩
    exact ⟨τ₁ * τ₂, permUnitary_mul τ₁ τ₂⟩
  have hpar := (isAddressable_iff_isParallelAddressable B hP G).mp haddr
  let s₀ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.val < 2 * (k / 2))
  have hs₀_card : s₀.card = 2 * (k / 2) := by
    have hbij : s₀.card = (Finset.range (2 * (k / 2))).card := by
      refine Finset.card_bij (fun (i : Fin k) _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    simpa using hbij
  let pairToEmb : Finset (Fin k) → (Fin 2 ↪ Fin k) := fun e ↦
    if h : e.card = 2 then
      have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      have hlt : e.min' hne < e.max' hne := by
        have hle := Finset.min'_le e (e.max' hne) (Finset.max'_mem e hne)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hsub : e ⊆ {e.min' hne} := by
            intro z hz
            rw [Finset.mem_singleton]
            exact le_antisymm (heq ▸ Finset.le_max' e z hz) (Finset.min'_le e z hz)
          have := Finset.card_le_card hsub
          simp [h] at this
      ⟨fun i ↦ if i = 0 then e.min' hne else e.max' hne, by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ne_of_lt hlt, ne_of_gt hlt]⟩
    else ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hpairToEmb_img : ∀ e : Finset (Fin k), e.card = 2 →
      Finset.univ.image (pairToEmb e) = e := by
    intro e he
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : e.min' hne < e.max' hne := by
      have hle := Finset.min'_le e (e.max' hne) (Finset.max'_mem e hne)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hsub : e ⊆ {e.min' hne} := fun z hz ↦ Finset.mem_singleton.mpr
          (le_antisymm (heq ▸ Finset.le_max' e z hz) (Finset.min'_le e z hz))
        have := Finset.card_le_card hsub; simp [he] at this
    have h0 : pairToEmb e 0 = e.min' hne := by simp only [pairToEmb, he, ↓reduceDIte]; rfl
    have h1 : pairToEmb e 1 = e.max' hne := by simp only [pairToEmb, he, ↓reduceDIte]; rfl
    have himg : Finset.univ.image (pairToEmb e) = {e.min' hne, e.max' hne} := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · left; exact h0
        · right; exact h1
      · rintro (rfl | rfl)
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
    rw [himg]
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.min'_mem e hne
      · exact Finset.max'_mem e hne
    · rw [Finset.card_pair (ne_of_lt hlt), he]
  let toTuples : Finset (Finset (Fin k)) → Finset (Fin 2 ↪ Fin k) := fun M ↦ M.image pairToEmb
  have htoTuples_disj : ∀ M ∈ perfectMatchings s₀, PairwiseDisjointTuples (toTuples M) := by
    intro M hM t₁ ht₁ t₂ ht₂ hne
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp ht₂
    have hMf := Finset.mem_filter.mp hM
    have hMsub := Finset.mem_powerset.mp hMf.1
    rw [hpairToEmb_img e₁ (Finset.mem_filter.mp (hMsub he₁)).2,
      hpairToEmb_img e₂ (Finset.mem_filter.mp (hMsub he₂)).2]
    exact hMf.2.1 e₁ he₁ e₂ he₂ (fun h ↦ hne (congrArg pairToEmb h))
  have htoTuples_nonempty : ∀ M ∈ perfectMatchings s₀, (toTuples M).Nonempty := by
    intro M hM
    have hcov := (Finset.mem_filter.mp hM).2.2
    have h0mem : (⟨0, by omega⟩ : Fin k) ∈ M.biUnion id := by
      rw [hcov]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (0 : ℕ) < 2 * (k / 2); omega⟩
    obtain ⟨e, heM, _⟩ := Finset.mem_biUnion.mp h0mem
    exact ⟨pairToEmb e, Finset.mem_image_of_mem _ heM⟩
  have hnoncol_pair : ∀ M₁ ∈ perfectMatchings s₀, ∀ M₂ ∈ perfectMatchings s₀, M₁ ≠ M₂ →
      ∀ (c : ℂ) (hc : ‖c‖ = 1),
        placeDisjointTuples (toTuples M₁) G ≠
          smulUnitary c hc (placeDisjointTuples (toTuples M₂) G) := by
    intro M₁ hM₁ M₂ hM₂ hne c hc
    have hex_diff : ∃ e₀ ∈ M₁, e₀ ∉ M₂ := by
      by_contra hall
      push Not at hall
      have hsub : M₁ ⊆ M₂ := hall
      have hcard_eq : ∀ M ∈ perfectMatchings s₀, 2 * M.card = s₀.card := by
        intro M hM
        have hMf := Finset.mem_filter.mp hM
        have hMsub := Finset.mem_powerset.mp hMf.1
        have hcov := hMf.2.2
        have hdisjM : (M : Set (Finset (Fin k))).PairwiseDisjoint id :=
          fun e₁ he₁ e₂ he₂ hne' ↦ hMf.2.1 e₁ he₁ e₂ he₂ hne'
        have hc := Finset.card_biUnion hdisjM
        rw [hcov] at hc
        have h2 : ∀ e ∈ M, (id e).card = 2 := fun e he ↦ (Finset.mem_filter.mp (hMsub he)).2
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at hc
        exact hc.symm
      have hc12 : M₁.card = M₂.card := by
        have := (hcard_eq M₁ hM₁).trans (hcard_eq M₂ hM₂).symm; omega
      exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hc12.symm))
    obtain ⟨e₀, he₀₁, he₀₂⟩ := hex_diff
    have he₀_card : e₀.card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hM₁).1 he₀₁)).2
    have hnot : ∀ t ∈ toTuples M₂,
        ¬ ((pairToEmb e₀) 0 ∈ Finset.univ.image t ∧ (pairToEmb e₀) 1 ∈ Finset.univ.image t) := by
      intro t ht ⟨h0, h1⟩
      obtain ⟨e, he₂, rfl⟩ := Finset.mem_image.mp ht
      have he_card : e.card = 2 :=
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hM₂).1 he₂)).2
      rw [hpairToEmb_img e he_card] at h0 h1
      have he₀_sub : e₀ ⊆ e := by
        rw [← hpairToEmb_img e₀ he₀_card]
        intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        fin_cases i
        · exact h0
        · exact h1
      have heq : e₀ = e := Finset.eq_of_subset_of_card_le he₀_sub (by omega)
      exact he₀₂ (heq ▸ he₂)
    exact placeDisjointTuples_nonCollinear_of_nonProduct hG
      (htoTuples_disj M₁ hM₁) (htoTuples_disj M₂ hM₂)
      (Finset.mem_image_of_mem _ he₀₁) hnot c hc
  let S : Finset (UnitaryOp F (Fin k)) :=
    (perfectMatchings s₀).image (fun M ↦ placeDisjointTuples (toTuples M) G)
  have hcardS : S.card = (2 * (k / 2) - 1).doubleFactorial := by
    rw [Finset.card_image_of_injOn]
    · exact card_perfectMatchings_even (k / 2) s₀ hs₀_card
    · intro M₁ hM₁ M₂ hM₂ heq
      by_contra hne
      have h1 : smulUnitary (1 : ℂ) norm_one (placeDisjointTuples (toTuples M₂) G) =
          placeDisjointTuples (toTuples M₂) G := by
        ext ψ y; simp
      exact hnoncol_pair M₁ hM₁ M₂ hM₂ hne 1 norm_one (heq.trans h1.symm)
  have hnoncol : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ (c : ℂ) (hc : ‖c‖ = 1), U ≠ smulUnitary c hc V := by
    intro U hU V hV hne c hc
    obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨M₂, hM₂, rfl⟩ := Finset.mem_image.mp hV
    exact hnoncol_pair M₁ hM₁ M₂ hM₂
      (fun h ↦ hne (congrArg (fun M ↦ placeDisjointTuples (toTuples M) G) h)) c hc
  have himpl : ∀ U ∈ S, ∃ τ : Equiv.Perm (Fin n),
      HasLogicalActionUpToPhase B (permUnitary F τ) U := by
    intro U hU
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨P, ⟨τ, rfl⟩, hact⟩ :=
      hpar (toTuples M) (htoTuples_nonempty M hM) (htoTuples_disj M hM)
    exact ⟨τ, hact.toUpToPhase⟩
  have hle := card_basis_nonCollinear_perm_le (hd n hn1) B S hnoncol himpl
  rw [hcardS, Fintype.card_fin] at hle
  have hlt := hn₀ n hn0
  exact not_lt_of_ge hle hlt

end

end Papers.arxiv_2502_13889
