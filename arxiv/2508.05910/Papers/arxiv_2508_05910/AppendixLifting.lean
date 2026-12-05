module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2508_05910.TorusHomomorphisms
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Universal-Cover Lifting and Classification of Continuous Torus Homomorphisms

This file formalizes the Appendix (*Homomorphisms between Real Tori (Part 2)*) and the additive
group isomorphism of Section 2 of Aitken, Ayers, and Smith (*General Boyd--Lawton Theorems with
Multivariable Limits*, `arXiv:2508.05910v1`). Using covering-space path lifting from `ℝᵐ` to `ℝⁿ`
over the unit additive torus `(ℝ / ℤ)ⁿ`, connectedness of `ℝᵐ`, the `ℕ → ℚ → ℝ` scalar
homogeneity argument for continuous additive maps `ℝᵐ → ℝⁿ`, and integrality on standard basis
vectors, we prove that every continuous torus homomorphism `(Fin m → Circle) →ₜ* (Fin n → Circle)`
arises as `torusHom A` for a unique `n × m` integer matrix `A`.

## Main declarations

* `Papers.arxiv_2508_05910.existsUnique_continuous_lift`,
  `Papers.arxiv_2508_05910.map_add_of_continuous_lift`,
  `Papers.arxiv_2508_05910.liftContinuousAddMonoidHom`,
  `Papers.arxiv_2508_05910.coe_liftContinuousAddMonoidHom`, and
  `Papers.arxiv_2508_05910.eq_liftContinuousAddMonoidHom`: existence, uniqueness, and additivity
  of basepoint-preserving continuous lifts `(Fin m → ℝ) → (Fin n → ℝ)` over `UnitAddTorus`.
* `Papers.arxiv_2508_05910.map_real_smul_pi` and `Papers.arxiv_2508_05910.toLinearMapReal`:
  `ℝ`-homogeneity and `ℝ`-linearity of continuous additive homomorphisms `(Fin m → ℝ) → (Fin n → ℝ)`
  via `ℕ`-additivity, unit-fraction scaling, rational homogeneity, and sequential density of `ℚ`
  in `ℝ`.
* `Papers.arxiv_2508_05910.existsUnique_torusHom`, `Papers.arxiv_2508_05910.torusHom_injective`,
  `Papers.arxiv_2508_05910.torusHom_surjective`, and
  `Papers.arxiv_2508_05910.torusHomAddEquiv`: unique representation of continuous torus
  homomorphisms by integer matrices and the canonical additive group isomorphism
  `Matrix (Fin n) (Fin m) ℤ ≃+ Additive ((Fin m → Circle) →ₜ* (Fin n → Circle))`.

## Source correspondence

* Appendix (`Homomorphisms between Real Tori (Part 2)`, lines 1674--1792):
  * Covering-space lifting lemma (lines 1703--1711): `existsUnique_continuous_lift`.
  * Connectedness additivity lemma (lines 1714--1734): `map_add_of_continuous_lift`,
    `liftContinuousAddMonoidHom`, `coe_liftContinuousAddMonoidHom`,
    `eq_liftContinuousAddMonoidHom`.
  * Continuous homomorphism linearity lemma (lines 1738--1765): `map_real_smul_pi`,
    `toLinearMapReal`.
  * Classification proposition (lines 1767--1791) & Section 2 isomorphism (lines 686--719):
    `existsUnique_torusHom`, `torusHom_injective`, `torusHom_surjective`, `torusHomAddEquiv`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open scoped BigOperators Topology

/-! ### Covering-Space Lifting and Additivity on Euclidean Space -/

/-- Every basepoint-preserving continuous map `f : (Fin m → ℝ) → UnitAddTorus (Fin n)` lifts
uniquely to a continuous map `g : (Fin m → ℝ) → (Fin n → ℝ)` satisfying `g 0 = 0` and projecting
coordinatewise to `f`. -/
theorem existsUnique_continuous_lift {m n : ℕ} {f : (Fin m → ℝ) → UnitAddTorus (Fin n)}
    (hf : Continuous f) (hf0 : f 0 = 0) :
    ∃! g : (Fin m → ℝ) → (Fin n → ℝ),
      Continuous g ∧ g 0 = 0 ∧ (fun x i ↦ (g x i : UnitAddCircle)) = f := by
  have hcoord (i : Fin n) : ∃! F : C(Fin m → ℝ, ℝ),
      F 0 = 0 ∧ (((↑) : ℝ → UnitAddCircle) ∘ F) = fun x ↦ f x i :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      ⟨fun x ↦ f x i, (continuous_apply i).comp hf⟩ 0 0 (by simp [hf0])
  choose F hF hF_uniq using hcoord
  refine ⟨fun x i ↦ F i x, ⟨continuous_pi fun i ↦ (F i).continuous,
    funext fun i ↦ (hF i).1, funext fun x ↦ funext fun i ↦ congrFun (hF i).2 x⟩, ?_⟩
  rintro g' ⟨hg'_cont, hg'_zero, hg'_proj⟩
  funext x i
  exact DFunLike.congr_fun
    (hF_uniq i ⟨fun y ↦ g' y i, (continuous_apply i).comp hg'_cont⟩
      ⟨congrFun hg'_zero i, funext fun y ↦ congrFun (congrFun hg'_proj y) i⟩) x

/-- Any basepoint-preserving continuous lift `g : (Fin m → ℝ) → (Fin n → ℝ)` of the composition of
the canonical quotient projection `(Fin m → ℝ) → UnitAddTorus (Fin m)` with a continuous additive
homomorphism `ψ : UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n)` is additive. -/
theorem map_add_of_continuous_lift {m n : ℕ} (ψ : UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n))
    {g : (Fin m → ℝ) → (Fin n → ℝ)} (hg : Continuous g) (hg0 : g 0 = 0)
    (hgψ : (fun x i ↦ (g x i : UnitAddCircle)) = fun x ↦ ψ (fun j ↦ (x j : UnitAddCircle)))
    (x b : Fin m → ℝ) : g (x + b) = g x + g b := by
  funext i
  let δ : (Fin m → ℝ) → ℝ := fun y ↦ g (y + b) i - g y i - g b i
  have hδ_cont : Continuous δ := by dsimp only [δ]; fun_prop
  have hδ_mem (y : Fin m → ℝ) : δ y ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change (δ y : UnitAddCircle) = 0
    have hproj (z : Fin m → ℝ) : (g z i : UnitAddCircle) = ψ (fun j ↦ (z j : UnitAddCircle)) i :=
      congrFun (congrFun hgψ z) i
    have hadd_mk : (fun j : Fin m ↦ ((y + b) j : UnitAddCircle)) =
        (fun j ↦ (y j : UnitAddCircle)) + (fun j ↦ (b j : UnitAddCircle)) :=
      funext fun j ↦ AddCircle.coe_add (1 : ℝ) (y j) (b j)
    dsimp only [δ]
    rw [AddCircle.coe_sub (1 : ℝ), AddCircle.coe_sub (1 : ℝ), hproj (y + b), hproj y, hproj b,
      hadd_mk, map_add, Pi.add_apply]
    abel
  have hconst : (⟨δ x, hδ_mem x⟩ : AddSubgroup.zmultiples (1 : ℝ)) = ⟨δ 0, hδ_mem 0⟩ :=
    (hδ_cont.subtype_mk hδ_mem).isConst_of_preconnectedSpace x 0
  have hx : δ x = 0 := (congrArg Subtype.val hconst).trans (by simp [δ, hg0])
  dsimp only [δ, Pi.add_apply] at hx ⊢
  linarith

/-- The unique continuous additive homomorphism `(Fin m → ℝ) →ₜ+ (Fin n → ℝ)` lifting `ψ`. -/
noncomputable def liftContinuousAddMonoidHom {m n : ℕ}
    (ψ : UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n)) : (Fin m → ℝ) →ₜ+ (Fin n → ℝ) :=
  let h := existsUnique_continuous_lift (f := fun x ↦ ψ (fun j ↦ (x j : UnitAddCircle)))
    (by have := AddCircle.continuous_mk' (1 : ℝ); fun_prop) (by simp [← Pi.zero_def])
  { toFun := h.choose
    map_zero' := h.choose_spec.1.2.1
    map_add' := map_add_of_continuous_lift ψ h.choose_spec.1.1 h.choose_spec.1.2.1
      h.choose_spec.1.2.2
    continuous_toFun := h.choose_spec.1.1 }

/-- `liftContinuousAddMonoidHom ψ` projects modulo `ℤ` to `ψ` on every real vector. -/
theorem coe_liftContinuousAddMonoidHom {m n : ℕ}
    (ψ : UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n)) (x : Fin m → ℝ) :
    (fun i ↦ (liftContinuousAddMonoidHom ψ x i : UnitAddCircle)) =
      ψ (fun j ↦ (x j : UnitAddCircle)) :=
  congrFun (existsUnique_continuous_lift (f := fun y ↦ ψ (fun j ↦ (y j : UnitAddCircle)))
    (by have := AddCircle.continuous_mk' (1 : ℝ); fun_prop)
    (by simp [← Pi.zero_def])).choose_spec.1.2.2 x

/-- Any basepoint-preserving continuous lift of `x ↦ ψ (fun j ↦ (x j : UnitAddCircle))` coincides
with `liftContinuousAddMonoidHom ψ`. -/
theorem eq_liftContinuousAddMonoidHom {m n : ℕ}
    (ψ : UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n)) {g : (Fin m → ℝ) → (Fin n → ℝ)}
    (hg : Continuous g) (hg0 : g 0 = 0)
    (hgψ : (fun x i ↦ (g x i : UnitAddCircle)) = fun x ↦ ψ (fun j ↦ (x j : UnitAddCircle))) :
    g = ⇑(liftContinuousAddMonoidHom ψ) :=
  (existsUnique_continuous_lift (f := fun x ↦ ψ (fun j ↦ (x j : UnitAddCircle)))
    (by have := AddCircle.continuous_mk' (1 : ℝ); fun_prop)
    (by simp [← Pi.zero_def])).choose_spec.2 g ⟨hg, hg0, hgψ⟩

/-! ### Real Linearity of Continuous Additive Homomorphisms on Euclidean Space -/

/-- Every continuous additive homomorphism `(Fin m → ℝ) →+ (Fin n → ℝ)` is `ℝ`-homogeneous:
extending natural-number additivity to unit fractions `1 / p`, then to rational scalars, and
passing to real scalars along sequential rational approximations by continuity. -/
theorem map_real_smul_pi {m n : ℕ} (L : (Fin m → ℝ) →+ (Fin n → ℝ)) (hL : Continuous L)
    (r : ℝ) (x : Fin m → ℝ) : L (r • x) = r • L x := by
  have hnat (p : ℕ) (y : Fin m → ℝ) : L ((p : ℝ) • y) = (p : ℝ) • L y := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  have hinv_nat {p : ℕ} (hp : p ≠ 0) (y : Fin m → ℝ) :
      L ((p : ℝ)⁻¹ • y) = (p : ℝ)⁻¹ • L y := by
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hmul : (p : ℝ) • L ((p : ℝ)⁻¹ • y) = L y := by
      rw [← hnat p ((p : ℝ)⁻¹ • y), smul_smul, mul_inv_cancel₀ hpR, one_smul]
    calc
      L ((p : ℝ)⁻¹ • y) = ((p : ℝ)⁻¹ * (p : ℝ)) • L ((p : ℝ)⁻¹ • y) := by
        rw [inv_mul_cancel₀ hpR, one_smul]
      _ = (p : ℝ)⁻¹ • ((p : ℝ) • L ((p : ℝ)⁻¹ • y)) := mul_smul _ _ _
      _ = (p : ℝ)⁻¹ • L y := by rw [hmul]
  have hint (k : ℤ) (y : Fin m → ℝ) : L ((k : ℝ) • y) = (k : ℝ) • L y := by
    rw [Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]
  have hrat (q : ℚ) (y : Fin m → ℝ) : L ((q : ℝ) • y) = (q : ℝ) • L y := by
    have hqR : (q : ℝ) = (q.num : ℝ) * (q.den : ℝ)⁻¹ := by
      rw [Rat.cast_def, div_eq_mul_inv]
    rw [hqR, mul_smul, hint q.num ((q.den : ℝ)⁻¹ • y), hinv_nat q.den_nz y, smul_smul]
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast r)
  choose q hq using hs_mem
  have hq_lim : Filter.Tendsto (fun i : ℕ ↦ (q i : ℝ)) Filter.atTop (𝓝 r) := by
    simpa only [hq] using hs_lim
  have hlim_in : Filter.Tendsto (fun i : ℕ ↦ (q i : ℝ) • x) Filter.atTop (𝓝 (r • x)) :=
    ((continuous_id.smul continuous_const).tendsto r).comp hq_lim
  have hlim_lhs : Filter.Tendsto (fun i : ℕ ↦ L ((q i : ℝ) • x)) Filter.atTop (𝓝 (L (r • x))) :=
    (hL.tendsto (r • x)).comp hlim_in
  have hlim_rhs : Filter.Tendsto (fun i : ℕ ↦ (q i : ℝ) • L x) Filter.atTop (𝓝 (r • L x)) :=
    ((continuous_id.smul continuous_const).tendsto r).comp hq_lim
  have heq : (fun i : ℕ ↦ L ((q i : ℝ) • x)) = fun i : ℕ ↦ (q i : ℝ) • L x :=
    funext fun i ↦ hrat (q i) x
  exact tendsto_nhds_unique hlim_lhs (heq ▸ hlim_rhs)

/-- Any continuous additive homomorphism `(Fin m → ℝ) →ₜ+ (Fin n → ℝ)` is an `ℝ`-linear map. -/
def toLinearMapReal {m n : ℕ} (L : (Fin m → ℝ) →ₜ+ (Fin n → ℝ)) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toAddHom := L.toAddMonoidHom.toAddHom
  map_smul' := map_real_smul_pi L.toAddMonoidHom L.continuous

/-- Unfolding formula for `toLinearMapReal`. -/
theorem toLinearMapReal_def {m n : ℕ} (L : (Fin m → ℝ) →ₜ+ (Fin n → ℝ)) :
    ⇑(toLinearMapReal L) = ⇑L := rfl

@[simp, grind =]
theorem toLinearMapReal_apply {m n : ℕ} (L : (Fin m → ℝ) →ₜ+ (Fin n → ℝ)) (x : Fin m → ℝ) :
    toLinearMapReal L x = L x := rfl

/-! ### Classification of Continuous Torus Homomorphisms by Integer Matrices -/

/-- Every continuous homomorphism `φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` is of the form
`torusHom A` for a unique `n × m` integer matrix `A`. -/
theorem existsUnique_torusHom {n m : ℕ} (φ : (Fin m → Circle) →ₜ* (Fin n → Circle)) :
    ∃! A : Matrix (Fin n) (Fin m) ℤ, φ = torusHom A := by
  let ψ : UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n) :=
    { toFun := fun θ ↦ TauCeti.unitAddTorusEquivPiCircle.symm
        (Additive.ofMul (φ (TauCeti.unitAddTorusEquivPiCircle θ).toMul))
      map_zero' := by simp
      map_add' := fun θ₁ θ₂ ↦ by rw [map_add, toMul_add, map_mul, ofMul_mul, map_add]
      continuous_toFun :=
        TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp <| continuous_ofMul.comp <|
          φ.continuous.comp <| continuous_toMul.comp TauCeti.unitAddTorusEquivPiCircle.continuous }
  have hψ_apply (θ : UnitAddTorus (Fin m)) :
      (TauCeti.unitAddTorusEquivPiCircle (ψ θ)).toMul =
        φ (TauCeti.unitAddTorusEquivPiCircle θ).toMul := by
    change (TauCeti.unitAddTorusEquivPiCircle (TauCeti.unitAddTorusEquivPiCircle.symm
      (Additive.ofMul (φ (TauCeti.unitAddTorusEquivPiCircle θ).toMul)))).toMul = _
    rw [ContinuousAddEquiv.apply_symm_apply, toMul_ofMul]
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := toLinearMapReal (liftContinuousAddMonoidHom ψ)
  have hL_proj (x : Fin m → ℝ) :
      (fun i ↦ (L x i : UnitAddCircle)) = ψ (fun j ↦ (x j : UnitAddCircle)) :=
    coe_liftContinuousAddMonoidHom ψ x
  have hbasis_int (i : Fin n) (j : Fin m) : ∃ a : ℤ, (a : ℝ) = L (Pi.single j (1 : ℝ)) i := by
    have hsingle_zero :
        (fun k : Fin m ↦ (((Pi.single j (1 : ℝ) : Fin m → ℝ) k : ℝ) : UnitAddCircle)) = 0 := by
      funext k
      rcases eq_or_ne k j with rfl | hkj <;> simp [AddCircle.coe_period, Pi.single_eq_of_ne, *]
    have hzero : (L (Pi.single j (1 : ℝ)) i : UnitAddCircle) = 0 := by
      have hi := congrFun (hL_proj (Pi.single j (1 : ℝ))) i
      rwa [hsingle_zero, map_zero] at hi
    obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
    exact ⟨a, by simpa using ha⟩
  choose a ha using hbasis_int
  let A : Matrix (Fin n) (Fin m) ℤ := Matrix.of a
  have hL_eq_A (x : Fin m → ℝ) : L x = Matrix.mulVecLin (A.map (Int.castRingHom ℝ)) x := by
    funext i
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, A, Matrix.of_apply, ← ha]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hψ_eq : ψ = unitAddTorusHom A := by
    ext θ i
    choose x hx using fun j : Fin m ↦ QuotientAddGroup.mk_surjective (θ j)
    rw [← funext hx, ← hL_proj x, hL_eq_A x, unitAddTorusHom_coe A x]
  have hφA : φ = torusHom A := ContinuousMonoidHom.ext fun z ↦ by
    let θ := TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z)
    have hθ : (TauCeti.unitAddTorusEquivPiCircle θ).toMul = z := by simp [θ]
    rw [← hθ, ← hψ_apply θ, hψ_eq, toMul_unitAddTorusEquivPiCircle_unitAddTorusHom A]
  refine ⟨A, hφA, fun B hφB ↦ ?_⟩
  have hψB : ψ = unitAddTorusHom B := by
    ext θ i
    apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
    rw [← TauCeti.toMul_unitAddTorusEquivPiCircle_apply,
      ← TauCeti.toMul_unitAddTorusEquivPiCircle_apply,
      congrFun (hψ_apply θ) i, hφB, ← toMul_unitAddTorusEquivPiCircle_unitAddTorusHom B]
  have hlin_eq : (⇑(Matrix.mulVecLin (B.map (Int.castRingHom ℝ))) : (Fin m → ℝ) → (Fin n → ℝ)) =
      ⇑(Matrix.mulVecLin (A.map (Int.castRingHom ℝ))) :=
    (eq_liftContinuousAddMonoidHom ψ
      (LinearMap.continuous_of_finiteDimensional _) (map_zero _)
      (by funext x i; rw [hψB, unitAddTorusHom_coe B])).trans
    (eq_liftContinuousAddMonoidHom ψ
      (LinearMap.continuous_of_finiteDimensional _) (map_zero _)
      (by funext x i; rw [hψ_eq, unitAddTorusHom_coe A])).symm
  ext i j
  apply Int.cast_injective (α := ℝ)
  have hij := congrFun (congrFun hlin_eq (Pi.single j (1 : ℝ))) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using hij

/-- Distinct `n × m` integer matrices induce distinct continuous torus homomorphisms. -/
theorem torusHom_injective {n m : ℕ} : Function.Injective (torusHom (n := n) (m := m)) :=
  fun A _ hAB ↦ (existsUnique_torusHom (torusHom A)).unique rfl hAB

/-- Every continuous torus homomorphism lies in the image of `torusHom`. -/
theorem torusHom_surjective {n m : ℕ} : Function.Surjective (torusHom (n := n) (m := m)) :=
  fun φ ↦ ⟨(existsUnique_torusHom φ).choose, (existsUnique_torusHom φ).choose_spec.1.symm⟩

/-- The canonical additive group isomorphism between `n × m` integer matrices and the additive group
of continuous homomorphisms `(Fin m → Circle) →ₜ* (Fin n → Circle)`. -/
noncomputable def torusHomAddEquiv (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℤ ≃+ Additive ((Fin m → Circle) →ₜ* (Fin n → Circle)) :=
  AddEquiv.ofBijective
    ({ toFun := fun A ↦ Additive.ofMul (torusHom A)
       map_zero' := by simp [ofMul_one]
       map_add' := fun A B ↦ by rw [torusHom_add, ofMul_mul] } :
      Matrix (Fin n) (Fin m) ℤ →+ Additive ((Fin m → Circle) →ₜ* (Fin n → Circle)))
    ⟨fun _ _ h ↦ torusHom_injective (Additive.ofMul.injective h),
      fun φ ↦ by
        obtain ⟨A, hA⟩ := torusHom_surjective φ.toMul
        exact ⟨A, by change Additive.ofMul (torusHom A) = φ; rw [hA, ofMul_toMul]⟩⟩

/-- Unfolding formula for `torusHomAddEquiv`. -/
theorem torusHomAddEquiv_def (n m : ℕ) :
    ⇑(torusHomAddEquiv n m) = fun A ↦ Additive.ofMul (torusHom A) := rfl

@[simp, grind =]
theorem torusHomAddEquiv_apply (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ) :
    torusHomAddEquiv n m A = Additive.ofMul (torusHom A) := rfl

@[simp, grind =]
theorem torusHomAddEquiv_symm_apply (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ) :
    (torusHomAddEquiv n m).symm (Additive.ofMul (torusHom A)) = A :=
  (torusHomAddEquiv n m).symm_apply_apply A

@[simp, grind =]
theorem torusHom_torusHomAddEquiv_symm (n m : ℕ)
    (x : Additive ((Fin m → Circle) →ₜ* (Fin n → Circle))) :
    torusHom ((torusHomAddEquiv n m).symm x) = x.toMul := by
  simpa only [torusHomAddEquiv_apply, toMul_ofMul] using
    congrArg Additive.toMul ((torusHomAddEquiv n m).apply_symm_apply x)

end Papers.arxiv_2508_05910
